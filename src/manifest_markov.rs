//! Compile finite-state discrete-time Markov chain declarations into exact
//! rational linear `Model` systems. Native discovery solves them via exact
//! linear algebra, replay checks the equations directly, and `lean_source`
//! exports a standalone Lean 4.37.1 proof.
use super::*;
use crate::Rational as Q;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeSet, VecDeque};

const MAX_STATES: usize = 128;
const MAX_TRANSIENT_VARS: usize = 120;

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

fn state_index(states: &[String], name: &str) -> Result<usize> {
    let name = name.trim();
    states
        .iter()
        .position(|s| s == name)
        .ok_or_else(|| format!("unknown Markov state {name}"))
}

fn state_list(states: &[String], raw: &str) -> Result<BTreeSet<usize>> {
    let mut out = BTreeSet::new();
    for item in raw.split(',') {
        let item = item.trim();
        if item.is_empty() {
            return Err("expected a state name".into());
        }
        out.insert(state_index(states, item)?);
    }
    if out.is_empty() {
        return Err("expected at least one state".into());
    }
    Ok(out)
}

/// States reachable from `start` via positive-probability edges.
fn reachable_from(p: &[Vec<Q>], start: usize) -> BTreeSet<usize> {
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([start]);
    while let Some(u) = queue.pop_front() {
        for (v, prob) in p[u].iter().enumerate() {
            if prob.is_positive() && seen.insert(v) {
                queue.push_back(v);
            }
        }
    }
    seen
}

/// States that can reach `targets` via positive-probability edges without
/// passing through `avoid` (where `targets` take priority if overlapping).
fn can_reach(p: &[Vec<Q>], targets: &BTreeSet<usize>, avoid: &BTreeSet<usize>) -> BTreeSet<usize> {
    let n = p.len();
    let mut rev: Vec<Vec<usize>> = vec![vec![]; n];
    for (u, row) in p.iter().enumerate() {
        if avoid.contains(&u) && !targets.contains(&u) {
            continue;
        }
        for (v, prob) in row.iter().enumerate() {
            if prob.is_positive() {
                rev[v].push(u);
            }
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

/// Replace state names in a linear expression with their model variable names.
fn rewrite_states(expr: &str, states: &[String], vars: &[String]) -> String {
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
            if let Some(idx) = states.iter().position(|s| s == word) {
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
    let mut seen_states = BTreeSet::new();
    for s in states {
        let s = s.trim();
        if s.is_empty()
            || !s.starts_with(|ch: char| ch.is_ascii_alphabetic())
            || !s.chars().all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
            || !seen_states.insert(s.to_owned())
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
    for (i, row) in raw_matrix.iter().enumerate() {
        let mut sum = Q::zero();
        for (j, entry) in row.iter().enumerate() {
            let q = parse_entry(c, entry)?;
            if q.is_negative() {
                return Err(format!(
                    "negative transition probability at row {i}, col {j}"
                ));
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
        state_index(states, s)
    };

    match &d.goal {
        Goal::Probability(raw) => {
            let s0 = start_idx(start)?;
            let query = raw.trim();
            // Exact k-step transient probability: at(k, state)
            if let Some(inner) = query.strip_prefix("at(").and_then(|s| s.strip_suffix(')')) {
                let (k_str, target_str) =
                    inner.split_once(',').ok_or("expected at(steps, state)")?;
                let steps: usize = k_str
                    .trim()
                    .parse()
                    .map_err(|_| "expected a nonnegative integer step count")?;
                let targets = state_list(states, target_str)?;
                return compile_transient(n, &p, s0, steps, |row_vars| {
                    let terms: Vec<(Q, String)> = targets
                        .iter()
                        .map(|&idx| (Q::one(), row_vars[idx].clone()))
                        .collect();
                    format_linear(&terms, &Q::zero())
                });
            }
            // Hitting / absorption probability:
            //   "Win", "reach(Win, Bonus)", "Win before Lose", "reach(W1, W2) before L1, L2"
            let (targets, mut avoid) = if let Some((left, right)) = query.split_once(" before ") {
                let left = left
                    .trim()
                    .strip_prefix("reach(")
                    .and_then(|s| s.strip_suffix(')'))
                    .unwrap_or(left.trim());
                (state_list(states, left)?, state_list(states, right)?)
            } else {
                let inner = query
                    .strip_prefix("reach(")
                    .and_then(|s| s.strip_suffix(')'))
                    .unwrap_or(query);
                (state_list(states, inner)?, BTreeSet::new())
            };
            for &a in &absorbing {
                if !targets.contains(&a) {
                    avoid.insert(a);
                }
            }
            let can = can_reach(&p, &targets, &avoid);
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
            Ok(format!(
                "Model real {}; {}; find {}",
                vars.join(","),
                eqs.join("; "),
                vars[s0]
            ))
        }
        Goal::Expectation(raw) => {
            let s0 = start_idx(start)?;
            let query = raw.trim();
            // Exact k-step expected reward: at(k, reward)
            if let Some(inner) = query.strip_prefix("at(").and_then(|s| s.strip_suffix(')')) {
                let (k_str, what) = inner.split_once(',').ok_or("expected at(steps, reward)")?;
                let steps: usize = k_str
                    .trim()
                    .parse()
                    .map_err(|_| "expected a nonnegative integer step count")?;
                if what.trim() != "reward" {
                    return Err("at(steps, ...) expectation requires reward".into());
                }
                let r = reward_vec
                    .as_ref()
                    .ok_or("reward expectation requires rewards on the Markov chain")?;
                return compile_transient(n, &p, s0, steps, |row_vars| {
                    let terms: Vec<(Q, String)> = r
                        .iter()
                        .enumerate()
                        .map(|(j, q)| (q.clone(), row_vars[j].clone()))
                        .collect();
                    format_linear(&terms, &Q::zero())
                });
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
                Some(spec) => state_list(states, spec)?,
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
            let reach = reachable_from(&p, s0);
            let can = can_reach(&p, &targets, &BTreeSet::new());
            if reach.iter().any(|u| !can.contains(u)) {
                return Err(
                    "expected hitting time is infinite: a reachable state cannot reach any target"
                        .into(),
                );
            }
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
            Ok(format!(
                "Model real {}; {}; find {}",
                vars.join(","),
                eqs.join("; "),
                vars[s0]
            ))
        }
        Goal::Find(raw) => {
            let query = raw.trim();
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
                vars[state_index(states, inner)?].clone()
            } else {
                rewrite_states(query, states, &vars)
            };
            let mut eqs = Vec::with_capacity(n + 1);
            for j in 0..n {
                let terms: Vec<(Q, String)> = (0..n)
                    .filter(|&i| !p[i][j].is_zero())
                    .map(|i| (p[i][j].clone(), vars[i].clone()))
                    .collect();
                eqs.push(format!("{}={}", vars[j], format_linear(&terms, &Q::zero())));
            }
            eqs.push(format!("{}=1", vars.join("+")));
            Ok(format!(
                "Model nonnegative {}; {}; find {target}",
                vars.join(","),
                eqs.join("; ")
            ))
        }
        _ => Err("Markov chains support probability, expectation, and find goals".into()),
    }
}

fn compile_transient(
    n: usize,
    p: &[Vec<Q>],
    start: usize,
    steps: usize,
    target_fn: impl FnOnce(&[String]) -> String,
) -> Result<String> {
    if n.saturating_mul(steps.saturating_add(1)) > MAX_TRANSIENT_VARS {
        return Err(format!(
            "transient Markov query exceeds {MAX_TRANSIENT_VARS} step-state coordinates"
        ));
    }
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
