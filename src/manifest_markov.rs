//! Compile and solve finite-state discrete-time Markov chain declarations.
//!
//! Applies Tarjan (1972) Strongly Connected Component decomposition,
//! Grassmann-Taksar-Heyman (1985) subtraction-free exact elimination,
//! Dixon (1982) block-triangular exact linear solving, and O(n^3 log k)
//! binary matrix powering:
//! - Small reduced systems (`<= 16` active variables, or `n*(k+1) <= 24` for
//!   transient queries) lower to exact `Model` equations so Lean 4.37.1 proves
//!   every balance equation directly.
//! - Larger chains (up to `MAX_STATES = 128` and `MAX_TRANSIENT_STEPS = 10_000`)
//!   solve directly via exact SCC + GTH/Dixon/powering with full Bellman/balance
//!   verification, eliminating the old 8-constraint and `WIDTH = 63` cliffs.
use super::*;
use crate::{linear, Int, Rational as Q};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const MAX_STATES: usize = 128;
const MAX_TRANSIENT_STEPS: usize = 10_000;
const MODEL_STATE_LIMIT: usize = 16;
const MODEL_TRANSIENT_LIMIT: usize = 24;
const GTH_STATE_LIMIT: usize = 24;

fn parse_entry(c: &mut Compiler, e: &Entry) -> Result<Q> {
    let text = match e {
        Entry::Integer(n) => n.to_string(),
        Entry::Symbol(s) => s.clone(),
    };
    match c.tables.get_mut().closed(&text) {
        Some(v) => Ok(v?.exact()),
        None => Err(format!("expected an exact rational number, not {text}")),
    }
}

fn format_linear(terms: &[(Q, String)], constant: &Q) -> String {
    let mut parts = vec![];
    if !constant.is_zero() {
        parts.push(format!("({constant})"));
    }
    for (coef, var) in terms {
        if coef.is_zero() {
            continue;
        }
        if coef.is_one() {
            parts.push(var.clone());
        } else {
            parts.push(format!("({coef})*{var}"));
        }
    }
    if parts.is_empty() {
        "0".into()
    } else {
        parts.join("+")
    }
}

fn state_index(map: &BTreeMap<String, usize>, name: &str) -> Result<usize> {
    let name = name.trim();
    map.get(name)
        .copied()
        .ok_or_else(|| format!("unknown Markov state {name}"))
}

fn state_list(map: &BTreeMap<String, usize>, raw: &str) -> Result<BTreeSet<usize>> {
    let mut out = BTreeSet::new();
    for item in raw.split(',') {
        let item = item.trim();
        if item.is_empty() {
            return Err("expected a state name".into());
        }
        out.insert(state_index(map, item)?);
    }
    if out.is_empty() {
        return Err("expected at least one state".into());
    }
    Ok(out)
}

/// States reachable from `start` via positive-probability edges.
fn reachable_from(adj: &[Vec<usize>], start: usize) -> BTreeSet<usize> {
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([start]);
    while let Some(u) = queue.pop_front() {
        for &v in &adj[u] {
            if seen.insert(v) {
                queue.push_back(v);
            }
        }
    }
    seen
}

/// States that can reach `targets` via positive-probability edges without
/// passing through `avoid` (where `targets` take priority if overlapping).
fn can_reach(
    adj: &[Vec<usize>],
    targets: &BTreeSet<usize>,
    avoid: &BTreeSet<usize>,
) -> BTreeSet<usize> {
    let n = adj.len();
    let mut rev: Vec<Vec<usize>> = vec![vec![]; n];
    for (u, nbrs) in adj.iter().enumerate() {
        if avoid.contains(&u) && !targets.contains(&u) {
            continue;
        }
        for &v in nbrs {
            rev[v].push(u);
        }
    }
    let mut good: BTreeSet<usize> = targets.clone();
    let mut queue: VecDeque<usize> = targets.iter().copied().collect();
    while let Some(v) = queue.pop_front() {
        for &u in &rev[v] {
            if (!avoid.contains(&u) || targets.contains(&u)) && good.insert(u) {
                queue.push_back(u);
            }
        }
    }
    good
}

/// Replace state names in a linear expression with their model variable names
/// (or `"0"` for transient states eliminated from the stationary model).
fn rewrite_states(expr: &str, map: &BTreeMap<String, usize>, vars: &[String]) -> String {
    let mut out = String::with_capacity(expr.len() + 16);
    let bytes = expr.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &expr[start..i];
            if let Some(&idx) = map.get(word) {
                out.push_str(&vars[idx]);
            } else {
                out.push_str(word);
            }
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

/// Evaluate a linear combination of Markov state variables (e.g. `3*Sunny - Rainy`)
/// at a concrete stationary distribution `pi`.
fn eval_linear_expr(expr: &str, map: &BTreeMap<String, usize>, pi: &[Q]) -> Result<Q> {
    let s = expr.trim();
    if let Some(&idx) = map.get(s) {
        return Ok(pi[idx].clone());
    }
    // Simple exact recursive-descent parser for linear expressions over state names and rationals.
    let bytes = s.as_bytes();
    let mut pos = 0usize;

    fn skip_ws(b: &[u8], pos: &mut usize) {
        while *pos < b.len() && b[*pos].is_ascii_whitespace() {
            *pos += 1;
        }
    }

    fn parse_add(b: &[u8], pos: &mut usize, map: &BTreeMap<String, usize>, pi: &[Q]) -> Result<Q> {
        let mut acc = parse_mul(b, pos, map, pi)?;
        loop {
            skip_ws(b, pos);
            if *pos >= b.len() {
                break;
            }
            match b[*pos] {
                b'+' => {
                    *pos += 1;
                    acc += parse_mul(b, pos, map, pi)?;
                }
                b'-' => {
                    *pos += 1;
                    acc -= parse_mul(b, pos, map, pi)?;
                }
                _ => break,
            }
        }
        Ok(acc)
    }

    fn parse_mul(b: &[u8], pos: &mut usize, map: &BTreeMap<String, usize>, pi: &[Q]) -> Result<Q> {
        let mut acc = parse_unary(b, pos, map, pi)?;
        loop {
            skip_ws(b, pos);
            if *pos >= b.len() {
                break;
            }
            match b[*pos] {
                b'*' => {
                    *pos += 1;
                    acc *= parse_unary(b, pos, map, pi)?;
                }
                b'/' => {
                    *pos += 1;
                    let d = parse_unary(b, pos, map, pi)?;
                    if d.is_zero() {
                        return Err("division by zero in Markov expression".into());
                    }
                    acc /= d;
                }
                _ => break,
            }
        }
        Ok(acc)
    }

    fn parse_unary(
        b: &[u8],
        pos: &mut usize,
        map: &BTreeMap<String, usize>,
        pi: &[Q],
    ) -> Result<Q> {
        skip_ws(b, pos);
        if *pos < b.len() && b[*pos] == b'-' {
            *pos += 1;
            return Ok(-parse_unary(b, pos, map, pi)?);
        }
        if *pos < b.len() && b[*pos] == b'+' {
            *pos += 1;
            return parse_unary(b, pos, map, pi);
        }
        parse_atom(b, pos, map, pi)
    }

    fn parse_atom(b: &[u8], pos: &mut usize, map: &BTreeMap<String, usize>, pi: &[Q]) -> Result<Q> {
        skip_ws(b, pos);
        if *pos >= b.len() {
            return Err("unexpected end of Markov expression".into());
        }
        if b[*pos] == b'(' {
            *pos += 1;
            let v = parse_add(b, pos, map, pi)?;
            skip_ws(b, pos);
            if *pos >= b.len() || b[*pos] != b')' {
                return Err("missing closing parenthesis in Markov expression".into());
            }
            *pos += 1;
            return Ok(v);
        }
        if b[*pos].is_ascii_digit() {
            let start = *pos;
            while *pos < b.len() && b[*pos].is_ascii_digit() {
                *pos += 1;
            }
            let txt = std::str::from_utf8(&b[start..*pos]).map_err(|_| "invalid utf8")?;
            let n: Int = txt.parse().map_err(|_| "invalid integer")?;
            return Ok(Q::from_integer(n));
        }
        if b[*pos].is_ascii_alphabetic() || b[*pos] == b'_' {
            let start = *pos;
            while *pos < b.len() && (b[*pos].is_ascii_alphanumeric() || b[*pos] == b'_') {
                *pos += 1;
            }
            let word = std::str::from_utf8(&b[start..*pos]).map_err(|_| "invalid utf8")?;
            let idx = state_index(map, word)?;
            return Ok(pi[idx].clone());
        }
        Err("unsupported token in Markov stationary query".into())
    }

    let val = parse_add(bytes, &mut pos, map, pi)?;
    skip_ws(bytes, &mut pos);
    if pos != bytes.len() {
        return Err("unexpected trailing input in Markov stationary query".into());
    }
    Ok(val)
}

/// Grassmann-Taksar-Heyman (1985) strictly subtraction-free exact elimination
/// for an irreducible finite-state Markov chain `P` (`k x k`).
/// Falls back to Dixon p-adic lifting (`linear::solve_square_btf`) if intermediate
/// rationals grow large or `k > GTH_STATE_LIMIT`, and always verifies `pi * P == pi`.
fn solve_bscc_stationary(p_sub: &[Vec<Q>]) -> Result<Vec<Q>> {
    let k = p_sub.len();
    if k == 1 {
        return Ok(vec![Q::one()]);
    }
    if k <= GTH_STATE_LIMIT {
        if let Some(pi) = gth_stationary(p_sub) {
            if verify_stationary(p_sub, &pi) {
                return Ok(pi);
            }
        }
    }
    // Dixon p-adic exact linear solve on (P^T - I) with last row replaced by sum(pi) = 1.
    let mut mat = vec![vec![Q::zero(); k]; k];
    let mut rhs = vec![Q::zero(); k];
    for j in 0..(k - 1) {
        for i in 0..k {
            mat[j][i] = p_sub[i][j].clone();
        }
        mat[j][j] -= Q::one();
    }
    mat[k - 1].fill(Q::one());
    rhs[k - 1] = Q::one();
    let pi = linear::solve_square_btf(&mat, &rhs)
        .ok_or("failed to solve irreducible Markov stationary system")?;
    if !verify_stationary(p_sub, &pi) {
        return Err("stationary verification failed".into());
    }
    Ok(pi)
}

/// Strictly subtraction-free GTH (1985) elimination over Q (aborts to Dixon if
/// any intermediate denominator exceeds 512 bits).
fn gth_stationary(p_sub: &[Vec<Q>]) -> Option<Vec<Q>> {
    let k = p_sub.len();
    let mut a = p_sub.to_vec();
    for m in (1..k).rev() {
        let mut s = Q::zero();
        for val in a[m].iter().take(m) {
            s += val;
        }
        if !s.is_positive() {
            return None;
        }
        for row in a.iter_mut().take(m) {
            if !row[m].is_zero() {
                row[m] /= &s;
                if row[m].denom().bits() > 512 {
                    return None;
                }
            }
        }
        for i in 0..m {
            if a[i][m].is_zero() {
                continue;
            }
            let pim = a[i][m].clone();
            for j in 0..m {
                if !a[m][j].is_zero() {
                    let add = &pim * &a[m][j];
                    a[i][j] += add;
                    if a[i][j].denom().bits() > 512 {
                        return None;
                    }
                }
            }
        }
    }
    let mut v = vec![Q::zero(); k];
    v[0] = Q::one();
    let mut total = Q::one();
    for m in 1..k {
        let mut sum = Q::zero();
        for i in 0..m {
            if !a[i][m].is_zero() {
                sum += &v[i] * &a[i][m];
            }
        }
        total += &sum;
        v[m] = sum;
    }
    if !total.is_positive() {
        return None;
    }
    for x in &mut v {
        *x /= &total;
    }
    Some(v)
}

fn verify_stationary(p_sub: &[Vec<Q>], pi: &[Q]) -> bool {
    let k = p_sub.len();
    let mut sum = Q::zero();
    for x in pi {
        if x.is_negative() {
            return false;
        }
        sum += x;
    }
    if !sum.is_one() {
        return false;
    }
    for j in 0..k {
        let mut lhs = Q::zero();
        for i in 0..k {
            if !p_sub[i][j].is_zero() && !pi[i].is_zero() {
                lhs += &pi[i] * &p_sub[i][j];
            }
        }
        if lhs != pi[j] {
            return false;
        }
    }
    true
}

/// Solve Bellman equations `h[i] = r[i] + sum_j P[i][j] * h[j]` for all `i in active`
/// (with `h[j]` already fixed for `j not in active`) using Tarjan SCC reverse-
/// topological block-triangularization + Dixon p-adic lifting, then verify every equation.
fn solve_bellman_scc(
    p: &[Vec<Q>],
    adj: &[Vec<usize>],
    active: &[usize],
    rhs_const: &[Q],
    mut h: Vec<Q>,
) -> Result<Vec<Q>> {
    let m = active.len();
    if m == 0 {
        return Ok(h);
    }
    let mut pos = vec![None; p.len()];
    for (idx, &u) in active.iter().enumerate() {
        pos[u] = Some(idx);
    }
    let mut sub_adj = vec![Vec::new(); m];
    for (idx, &u) in active.iter().enumerate() {
        for &v in &adj[u] {
            if let Some(j) = pos[v] {
                if j != idx {
                    sub_adj[idx].push(j);
                }
            }
        }
    }
    let sccs = linear::tarjan_scc(m, &sub_adj);
    let mut known = vec![true; p.len()];
    for &u in active {
        known[u] = false;
    }
    for comp in sccs {
        let k = comp.len();
        let mut mat = vec![vec![Q::zero(); k]; k];
        let mut b = vec![Q::zero(); k];
        for (bi, &local_u) in comp.iter().enumerate() {
            let u = active[local_u];
            let mut rhs = rhs_const[u].clone();
            for (v, prob) in p[u].iter().enumerate() {
                if !prob.is_zero() && known[v] && !h[v].is_zero() {
                    rhs += prob * &h[v];
                }
            }
            b[bi] = rhs;
            mat[bi][bi] = Q::one() - &p[u][u];
            for (bj, &local_v) in comp.iter().enumerate() {
                if bi != bj {
                    let v = active[local_v];
                    if !p[u][v].is_zero() {
                        mat[bi][bj] = -&p[u][v];
                    }
                }
            }
        }
        let sol = if k == 1 {
            if mat[0][0].is_zero() {
                return Err("singular Markov Bellman block".into());
            }
            vec![&b[0] / &mat[0][0]]
        } else {
            linear::solve_square_btf(&mat, &b).ok_or("singular Markov Bellman block")?
        };
        for (&local_u, val) in comp.iter().zip(sol) {
            let u = active[local_u];
            h[u] = val;
            known[u] = true;
        }
    }
    // Deterministic exact verification of every active Bellman equation.
    for &u in active {
        let mut rhs = rhs_const[u].clone();
        for (v, prob) in p[u].iter().enumerate() {
            if !prob.is_zero() && !h[v].is_zero() {
                rhs += prob * &h[v];
            }
        }
        if h[u] != rhs {
            return Err("Markov Bellman verification failed".into());
        }
    }
    Ok(h)
}

/// Exact k-step state distribution `v_k = e_{start} * P^k` via sparse vector-matrix
/// iteration or O(n^3 log k) binary matrix exponentiation over exact rationals.
fn transient_distribution(p: &[Vec<Q>], start: usize, steps: usize) -> Result<Vec<Q>> {
    let n = p.len();
    let sparse: Vec<Vec<(usize, Q)>> = p
        .iter()
        .map(|row| {
            row.iter()
                .enumerate()
                .filter(|(_, q)| !q.is_zero())
                .map(|(j, q)| (j, q.clone()))
                .collect()
        })
        .collect();
    let nnz: usize = sparse.iter().map(Vec::len).sum();
    let log_k = (usize::BITS - steps.leading_zeros()) as usize;
    let use_vec_iter = steps <= 64 || steps.saturating_mul(nnz) <= n * n * n * log_k.max(1);
    if use_vec_iter {
        let mut v = vec![Q::zero(); n];
        v[start] = Q::one();
        for _ in 0..steps {
            let mut next = vec![Q::zero(); n];
            for (i, vi) in v.iter().enumerate() {
                if vi.is_zero() {
                    continue;
                }
                for (j, prob) in &sparse[i] {
                    next[*j] += vi * prob;
                }
            }
            if next.iter().any(|x| x.denom().bits() > 16_384) {
                return Err("transient Markov denominator limit".into());
            }
            v = next;
        }
        return Ok(v);
    }
    // Binary matrix powering on integer-cleared matrix + common denominator.
    let mut den = Int::one();
    for row in &sparse {
        for (_, q) in row {
            if !q.denom().is_one() {
                den = den.lcm(q.denom());
            }
        }
    }
    let mul_int_mat = |a: &[Vec<Int>], b: &[Vec<Int>]| -> Result<Vec<Vec<Int>>> {
        let mut out = vec![vec![Int::zero(); n]; n];
        for i in 0..n {
            for k in 0..n {
                if a[i][k].is_zero() {
                    continue;
                }
                for j in 0..n {
                    if !b[k][j].is_zero() {
                        out[i][j] += &a[i][k] * &b[k][j];
                    }
                }
            }
            if out[i].iter().any(|x| x.bits() > 16_384) {
                return Err("transient Markov denominator limit".into());
            }
        }
        Ok(out)
    };
    let mut base = vec![vec![Int::zero(); n]; n];
    for (i, row) in sparse.iter().enumerate() {
        for (j, q) in row {
            base[i][*j] = q.numer() * (&den / q.denom());
        }
    }
    let mut vec_cur = vec![Int::zero(); n];
    vec_cur[start] = Int::one();
    let mut total_den = Int::one();
    let mut cur_den = den;
    let mut rem = steps;
    while rem > 0 {
        if rem & 1 == 1 {
            let mut next = vec![Int::zero(); n];
            for (i, vi) in vec_cur.iter().enumerate() {
                if vi.is_zero() {
                    continue;
                }
                for (j, bij) in base[i].iter().enumerate() {
                    if !bij.is_zero() {
                        next[j] += vi * bij;
                    }
                }
            }
            total_den *= &cur_den;
            if total_den.bits() > 16_384 {
                return Err("transient Markov denominator limit".into());
            }
            vec_cur = next;
        }
        rem >>= 1;
        if rem > 0 {
            base = mul_int_mat(&base, &base)?;
            cur_den = &cur_den * &cur_den;
        }
    }
    Ok(vec_cur
        .into_iter()
        .map(|num| Q::new(num, total_den.clone()))
        .collect())
}

pub(super) fn compile(c: &mut Compiler, d: &Declaration) -> Result<String> {
    if d.unknowns.len() != 1
        || !d.constraints.is_empty()
        || !d.definitions.is_empty()
        || !d.alike.is_empty()
        || !d.assume.is_empty()
    {
        return Err(
            "a Markov chain declaration takes one markov unknown without extra constraints".into(),
        );
    }
    let (
        _,
        Unknown::Object(Object::Markov {
            states,
            transitions,
            matrix,
            start,
            rewards,
        }),
    ) = d.unknowns.first().unwrap()
    else {
        unreachable!()
    };
    let n = states.len();
    if n == 0 || n > MAX_STATES {
        return Err(format!("Markov chain requires 1 to {MAX_STATES} states"));
    }
    let mut state_map = BTreeMap::new();
    for (idx, s) in states.iter().enumerate() {
        let s = s.trim();
        if s.is_empty()
            || !s.starts_with(|ch: char| ch.is_ascii_alphabetic())
            || !s.chars().all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
            || state_map.insert(s.to_owned(), idx).is_some()
        {
            return Err(format!("invalid or duplicate Markov state name {s}"));
        }
    }
    let raw_matrix: Vec<Vec<Entry>> = match (transitions, matrix) {
        (Some(rows), None) => rows.clone(),
        (None, Some(name)) => match d.given.get(name) {
            Some(Given::Matrix { entries }) => entries.clone(),
            _ => return Err(format!("unknown given transition matrix {name}")),
        },
        _ => return Err("provide exactly one of transitions or matrix".into()),
    };
    if raw_matrix.len() != n || raw_matrix.iter().any(|r| r.len() != n) {
        return Err("transition matrix dimensions must match the number of states".into());
    }
    let mut p = vec![vec![Q::zero(); n]; n];
    let mut adj = vec![Vec::new(); n];
    for (i, row) in raw_matrix.iter().enumerate() {
        let mut sum = Q::zero();
        for (j, entry) in row.iter().enumerate() {
            let q = parse_entry(c, entry)?;
            if q.is_negative() {
                return Err(format!(
                    "negative transition probability at row {i}, col {j}"
                ));
            }
            if q.is_positive() {
                adj[i].push(j);
            }
            sum += &q;
            p[i][j] = q;
        }
        if !sum.is_one() {
            return Err(format!(
                "transition matrix row {i} sums to {sum}, expected 1"
            ));
        }
    }
    let reward_vec: Option<Vec<Q>> = match rewards {
        Some(list) => {
            if list.len() != n {
                return Err("rewards length must match the number of states".into());
            }
            Some(
                list.iter()
                    .map(|e| parse_entry(c, e))
                    .collect::<Result<Vec<_>>>()?,
            )
        }
        None => None,
    };
    let absorbing: BTreeSet<usize> = (0..n).filter(|&i| p[i][i].is_one()).collect();
    let vars: Vec<String> = (0..n).map(|i| format!("s{i}")).collect();
    let start_idx = |start: &Option<String>| -> Result<usize> {
        let s = start
            .as_deref()
            .ok_or("this Markov query requires a start state")?;
        state_index(&state_map, s)
    };

    match &d.goal {
        Goal::Probability(raw) => {
            let s0 = start_idx(start)?;
            let query = raw.trim();
            if let Some(inner) = query.strip_prefix("at(").and_then(|s| s.strip_suffix(')')) {
                let (k_str, target_str) =
                    inner.split_once(',').ok_or("expected at(steps, state)")?;
                let steps: usize = k_str
                    .trim()
                    .parse()
                    .map_err(|_| "expected a nonnegative integer step count")?;
                if steps > MAX_TRANSIENT_STEPS {
                    return Err(format!(
                        "transient Markov step count exceeds {MAX_TRANSIENT_STEPS}"
                    ));
                }
                let targets = state_list(&state_map, target_str)?;
                if n.saturating_mul(steps.saturating_add(1)) <= MODEL_TRANSIENT_LIMIT {
                    return compile_transient_model(n, &p, s0, steps, |row_vars| {
                        let terms: Vec<(Q, String)> = targets
                            .iter()
                            .map(|&idx| (Q::one(), row_vars[idx].clone()))
                            .collect();
                        format_linear(&terms, &Q::zero())
                    });
                }
                let dist = transient_distribution(&p, s0, steps)?;
                let ans: Q = targets.iter().map(|&idx| &dist[idx]).sum();
                return Ok(format!("Evaluate ({ans})"));
            }
            let (targets, mut avoid) = if let Some((left, right)) = query.split_once(" before ") {
                let left = left
                    .trim()
                    .strip_prefix("reach(")
                    .and_then(|s| s.strip_suffix(')'))
                    .unwrap_or(left.trim());
                (
                    state_list(&state_map, left)?,
                    state_list(&state_map, right)?,
                )
            } else {
                let inner = query
                    .strip_prefix("reach(")
                    .and_then(|s| s.strip_suffix(')'))
                    .unwrap_or(query);
                (state_list(&state_map, inner)?, BTreeSet::new())
            };
            for &a in &absorbing {
                if !targets.contains(&a) {
                    avoid.insert(a);
                }
            }
            let reach = reachable_from(&adj, s0);
            let can = can_reach(&adj, &targets, &avoid);
            let active: Vec<usize> = (0..n)
                .filter(|i| {
                    reach.contains(i)
                        && can.contains(i)
                        && !targets.contains(i)
                        && !avoid.contains(i)
                })
                .collect();
            if n <= MODEL_STATE_LIMIT && active.len() <= MODEL_STATE_LIMIT {
                let mut eqs = Vec::with_capacity(n);
                for i in 0..n {
                    if targets.contains(&i) {
                        eqs.push(format!("{}=1", vars[i]));
                    } else if avoid.contains(&i) || !can.contains(&i) {
                        eqs.push(format!("{}=0", vars[i]));
                    } else {
                        let terms: Vec<(Q, String)> = p[i]
                            .iter()
                            .enumerate()
                            .filter(|(_, q)| !q.is_zero())
                            .map(|(j, q)| (q.clone(), vars[j].clone()))
                            .collect();
                        eqs.push(format!("{}={}", vars[i], format_linear(&terms, &Q::zero())));
                    }
                }
                return Ok(format!(
                    "Model real {}; {}; find {}",
                    vars.join(","),
                    eqs.join("; "),
                    vars[s0]
                ));
            }
            let mut h_init = vec![Q::zero(); n];
            for &t in &targets {
                h_init[t] = Q::one();
            }
            let h = solve_bellman_scc(&p, &adj, &active, &vec![Q::zero(); n], h_init)?;
            Ok(format!("Evaluate ({})", h[s0]))
        }
        Goal::Expectation(raw) => {
            let s0 = start_idx(start)?;
            let query = raw.trim();
            if let Some(inner) = query.strip_prefix("at(").and_then(|s| s.strip_suffix(')')) {
                let (k_str, what) = inner.split_once(',').ok_or("expected at(steps, reward)")?;
                let steps: usize = k_str
                    .trim()
                    .parse()
                    .map_err(|_| "expected a nonnegative integer step count")?;
                if steps > MAX_TRANSIENT_STEPS {
                    return Err(format!(
                        "transient Markov step count exceeds {MAX_TRANSIENT_STEPS}"
                    ));
                }
                if what.trim() != "reward" {
                    return Err("at(steps, ...) expectation requires reward".into());
                }
                let r = reward_vec
                    .as_ref()
                    .ok_or("reward expectation requires rewards on the Markov chain")?;
                if n.saturating_mul(steps.saturating_add(1)) <= MODEL_TRANSIENT_LIMIT {
                    return compile_transient_model(n, &p, s0, steps, |row_vars| {
                        let terms: Vec<(Q, String)> = r
                            .iter()
                            .enumerate()
                            .map(|(j, q)| (q.clone(), row_vars[j].clone()))
                            .collect();
                        format_linear(&terms, &Q::zero())
                    });
                }
                let dist = transient_distribution(&p, s0, steps)?;
                let ans: Q = dist.iter().zip(r).map(|(d, rw)| d * rw).sum();
                return Ok(format!("Evaluate ({ans})"));
            }
            let (is_reward, target_spec) = if query == "steps" {
                (false, None)
            } else if let Some(inner) = query
                .strip_prefix("steps(")
                .and_then(|s| s.strip_suffix(')'))
            {
                (false, Some(inner))
            } else if query == "reward" {
                (true, None)
            } else if let Some(inner) = query
                .strip_prefix("reward(")
                .and_then(|s| s.strip_suffix(')'))
            {
                (true, Some(inner))
            } else {
                return Err(
                    "Markov expectation supports steps, steps(...), reward, reward(...), or at(k, reward)"
                        .into(),
                );
            };
            let targets = match target_spec {
                Some(spec) => state_list(&state_map, spec)?,
                None => {
                    if absorbing.is_empty() {
                        return Err("chain has no absorbing states; specify target states in steps(...) or reward(...)".into());
                    }
                    absorbing.clone()
                }
            };
            let r_vals = if is_reward {
                reward_vec.ok_or("reward expectation requires rewards on the Markov chain")?
            } else {
                vec![Q::one(); n]
            };
            let reach = reachable_from(&adj, s0);
            let can = can_reach(&adj, &targets, &BTreeSet::new());
            if reach.iter().any(|u| !can.contains(u)) {
                return Err(
                    "expected hitting time is infinite: a reachable state cannot reach any target"
                        .into(),
                );
            }
            let active: Vec<usize> = (0..n)
                .filter(|i| reach.contains(i) && !targets.contains(i))
                .collect();
            if n <= MODEL_STATE_LIMIT && active.len() <= MODEL_STATE_LIMIT {
                let mut eqs = Vec::with_capacity(n);
                for i in 0..n {
                    if targets.contains(&i) || !reach.contains(&i) {
                        eqs.push(format!("{}=0", vars[i]));
                    } else {
                        let terms: Vec<(Q, String)> = p[i]
                            .iter()
                            .enumerate()
                            .filter(|(_, q)| !q.is_zero())
                            .map(|(j, q)| (q.clone(), vars[j].clone()))
                            .collect();
                        eqs.push(format!("{}={}", vars[i], format_linear(&terms, &r_vals[i])));
                    }
                }
                return Ok(format!(
                    "Model real {}; {}; find {}",
                    vars.join(","),
                    eqs.join("; "),
                    vars[s0]
                ));
            }
            let h = solve_bellman_scc(&p, &adj, &active, &r_vals, vec![Q::zero(); n])?;
            Ok(format!("Evaluate ({})", h[s0]))
        }
        Goal::Find(raw) => {
            let query = raw.trim();
            // Decompose into Tarjan SCCs and locate all closed recurrent classes (BSCCs).
            let sccs = linear::tarjan_scc(n, &adj);
            let mut comp_of = vec![0usize; n];
            for (cid, comp) in sccs.iter().enumerate() {
                for &u in comp {
                    comp_of[u] = cid;
                }
            }
            let bsccs: Vec<Vec<usize>> = sccs
                .into_iter()
                .enumerate()
                .filter(|(cid, comp)| {
                    comp.iter()
                        .all(|&u| adj[u].iter().all(|&v| comp_of[v] == *cid))
                })
                .map(|(_, comp)| comp)
                .collect();

            if n <= MODEL_STATE_LIMIT {
                let target = if query == "reward" {
                    let r = reward_vec
                        .as_ref()
                        .ok_or("stationary reward requires rewards on the Markov chain")?;
                    let terms: Vec<(Q, String)> = r
                        .iter()
                        .enumerate()
                        .map(|(j, q)| (q.clone(), vars[j].clone()))
                        .collect();
                    format_linear(&terms, &Q::zero())
                } else if let Some(inner) = query
                    .strip_prefix("stationary(")
                    .and_then(|s| s.strip_suffix(')'))
                {
                    vars[state_index(&state_map, inner)?].clone()
                } else {
                    rewrite_states(query, &state_map, &vars)
                };
                // On an irreducible/single-BSCC chain, drop one redundant balance equation
                // so n <= 7 fits inside the fast 8-equation linear Model path.
                let drop_last = bsccs.len() == 1 && bsccs[0].len() == n;
                let keep = if drop_last { n - 1 } else { n };
                let mut eqs = Vec::with_capacity(keep + 1);
                for j in 0..keep {
                    let terms: Vec<(Q, String)> = (0..n)
                        .filter(|&i| !p[i][j].is_zero())
                        .map(|i| (p[i][j].clone(), vars[i].clone()))
                        .collect();
                    eqs.push(format!("{}={}", vars[j], format_linear(&terms, &Q::zero())));
                }
                eqs.push(format!("{}=1", vars.join("+")));
                return Ok(format!(
                    "Model nonnegative {}; {}; find {target}",
                    vars.join(","),
                    eqs.join("; ")
                ));
            }

            // Large chain (17..=128 states): solve every BSCC via GTH (1985) / Dixon p-adic.
            let eval_at = |pi: &[Q]| -> Result<Q> {
                if query == "reward" {
                    let r = reward_vec
                        .as_ref()
                        .ok_or("stationary reward requires rewards on the Markov chain")?;
                    Ok(pi.iter().zip(r).map(|(a, b)| a * b).sum())
                } else if let Some(inner) = query
                    .strip_prefix("stationary(")
                    .and_then(|s| s.strip_suffix(')'))
                {
                    Ok(pi[state_index(&state_map, inner)?].clone())
                } else {
                    eval_linear_expr(query, &state_map, pi)
                }
            };
            let mut value: Option<Q> = None;
            for bscc in &bsccs {
                let k = bscc.len();
                let mut p_sub = vec![vec![Q::zero(); k]; k];
                for (bi, &u) in bscc.iter().enumerate() {
                    for (bj, &v) in bscc.iter().enumerate() {
                        p_sub[bi][bj] = p[u][v].clone();
                    }
                }
                let pi_sub = solve_bscc_stationary(&p_sub)?;
                let mut full = vec![Q::zero(); n];
                for (&u, val) in bscc.iter().zip(pi_sub) {
                    full[u] = val;
                }
                let v = eval_at(&full)?;
                if let Some(prev) = &value {
                    if *prev != v {
                        return Err("stationary distribution is not unique".into());
                    }
                } else {
                    value = Some(v);
                }
            }
            let ans = value.ok_or("Markov chain has no closed recurrent class")?;
            Ok(format!("Evaluate ({ans})"))
        }
        _ => Err("Markov chains support probability, expectation, and find goals".into()),
    }
}

fn compile_transient_model(
    n: usize,
    p: &[Vec<Q>],
    start: usize,
    steps: usize,
    target_fn: impl FnOnce(&[String]) -> String,
) -> Result<String> {
    let mut all_vars = Vec::with_capacity(n * (steps + 1));
    let mut eqs = Vec::with_capacity(n * (steps + 1));
    let mut prev: Vec<String> = (0..n).map(|j| format!("p0_{j}")).collect();
    for (j, v) in prev.iter().enumerate() {
        all_vars.push(v.clone());
        eqs.push(format!("{v}={}", u8::from(j == start)));
    }
    for t in 1..=steps {
        let cur: Vec<String> = (0..n).map(|j| format!("p{t}_{j}")).collect();
        for (j, v) in cur.iter().enumerate() {
            all_vars.push(v.clone());
            let terms: Vec<(Q, String)> = (0..n)
                .filter(|&i| !p[i][j].is_zero())
                .map(|i| (p[i][j].clone(), prev[i].clone()))
                .collect();
            eqs.push(format!("{v}={}", format_linear(&terms, &Q::zero())));
        }
        prev = cur;
    }
    let target = target_fn(&prev);
    Ok(format!(
        "Model real {}; {}; find {target}",
        all_vars.join(","),
        eqs.join("; ")
    ))
}
