//! Exact proofs that one small piece is nonnegative. A piece may use the rows
//! that lie entirely inside it.
use super::{add, constant, spend, support, surd::Surd as Q, times, Poly, System};
use crate::{Int, Rational, Result};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, HashSet};

/// What is left of the constant, and the polynomial of each piece. Numbers
/// after the rows give each piece its share of the constant.
pub(super) fn apart(
    parts: &[usize],
    rest: Poly,
    shares: &[(usize, Q)],
) -> (Q, BTreeMap<usize, Poly>) {
    let mut spare = Q::zero();
    let mut pieces: BTreeMap<usize, Poly> = BTreeMap::new();
    for (m, c) in rest {
        match m.first() {
            None => spare = c,
            Some(&(v, _)) => {
                pieces.entry(parts[v]).or_default().insert(m, c);
            }
        }
    }
    for (part, c) in shares {
        spare -= c;
        add(pieces.entry(*part).or_default(), vec![], c.clone());
    }
    (spare, pieces)
}

pub(super) fn nonnegative(
    s: &System,
    rest: Poly,
    shares: &[(usize, Q)],
    left: &mut usize,
) -> Result<bool> {
    let parts = s.parts();
    let (spare, pieces) = apart(&parts, rest, shares);
    if spare.is_negative() {
        return Ok(false);
    }
    let mut known: Vec<Poly> = vec![];
    for (part, p) in pieces {
        // Copies of a piece, such as the coordinates of a point, need one proof.
        let inside = |q: &&Poly| {
            let v = support(q);
            !v.is_empty() && v.iter().all(|&v| parts[v] == part)
        };
        let ids: BTreeMap<usize, usize> = support(&p)
            .into_iter()
            .enumerate()
            .map(|(i, v)| (v, i))
            .collect();
        let shape: Poly = p
            .iter()
            .map(|(m, c)| (m.iter().map(|&(v, k)| (ids[&v], k)).collect(), c.clone()))
            .collect();
        if known.contains(&shape) {
            continue;
        }
        if quadratic(&p, left)? {
            known.push(shape);
            continue;
        }
        let piece = Piece {
            poly: p,
            equal: s.equal.iter().filter(inside).cloned().collect(),
            least: s.least.iter().filter(inside).cloned().collect(),
        };
        if !piece.holds(s, left, 0)? {
            return Ok(false);
        }
    }
    Ok(true)
}

// Complete squares one unknown at a time.
pub(super) fn quadratic(p: &Poly, left: &mut usize) -> Result<bool> {
    if super::degree(p) > 2 {
        return Ok(false);
    }
    let ids: BTreeMap<usize, usize> = support(p)
        .into_iter()
        .enumerate()
        .map(|(i, v)| (v, i + 1))
        .collect();
    let n = ids.len() + 1;
    let half = &Q::one() / &Q::int(2);
    let mut a = vec![vec![Q::zero(); n]; n];
    for (m, c) in p {
        let axes: Vec<_> = m
            .iter()
            .flat_map(|&(v, k)| std::iter::repeat_n(ids[&v], k as usize))
            .collect();
        let (i, j) = match axes[..] {
            [] => (0, 0),
            [i] => (0, i),
            [i, j] => (i, j),
            _ => return Ok(false),
        };
        if i == j {
            a[i][i] += c;
        } else {
            a[i][j] += c * &half;
            a[j][i] += c * &half;
        }
    }
    spend(left, n * n * n)?;
    for k in (0..n).rev() {
        if a[k][k].is_negative() {
            return Ok(false);
        }
        if a[k][k].is_zero() {
            if a[k][..k].iter().any(|x| !x.is_zero()) {
                return Ok(false);
            }
            continue;
        }
        let row = a[k].clone();
        for i in 0..k {
            if row[i].is_zero() {
                continue;
            }
            let f = &row[i] / &row[k];
            for j in 0..k {
                let d = &f * &row[j];
                a[i][j] -= d;
            }
        }
    }
    Ok(true)
}

struct Piece {
    poly: Poly,
    equal: Vec<Poly>,
    least: Vec<Poly>,
}

// Coefficients in one unknown, lowest power first.
pub(super) fn along(p: &Poly, v: usize) -> Vec<Poly> {
    let mut out: Vec<Poly> = vec![];
    for (m, c) in p {
        let k = m.iter().find(|x| x.0 == v).map_or(0, |x| x.1 as usize);
        let rest = m.iter().copied().filter(|x| x.0 != v).collect();
        if out.len() <= k {
            out.resize(k + 1, Poly::new());
        }
        add(&mut out[k], rest, c.clone());
    }
    out
}

// The sign of a polynomial whose terms all agree on the declared domain.
fn sign(s: &System, p: &Poly) -> Option<bool> {
    let strict = |p: &Poly| p.keys().any(|m| m.iter().all(|&(v, _)| s.positive[v]));
    let fixed = p
        .keys()
        .flatten()
        .all(|&(v, k)| s.nonnegative[v] || k % 2 == 0);
    (fixed && strict(p)).then_some(())?;
    if p.values().all(|c| c.is_positive()) {
        Some(true)
    } else if p.values().all(|c| c.is_negative()) {
        Some(false)
    } else {
        None
    }
}

/// A row that gives one unknown as a fraction with a positive divisor.
pub(super) struct Fraction {
    pub unknown: usize,
    pub num: Poly,
    pub den: Poly,
    /// The divisor times the unknown less the numerator is the row, or minus
    /// the row.
    pub plus: bool,
}

impl Fraction {
    pub fn new(s: &System, row: &Poly, unknown: usize) -> Option<Self> {
        let c = along(row, unknown);
        let [rest, by] = &c[..] else { return None };
        let plus = sign(s, by)?;
        let flip = |p: &Poly, on: bool| -> Poly {
            p.iter()
                .map(|(m, c)| (m.clone(), if on { -c } else { c.clone() }))
                .collect()
        };
        Some(Self {
            unknown,
            num: flip(rest, plus),
            den: flip(by, !plus),
            plus,
        })
    }

    /// The same without the unknown, times this power of the divisor.
    pub fn put(&self, p: &Poly, left: &mut usize) -> Result<(usize, Poly)> {
        let parts = along(p, self.unknown);
        let top = parts.len().saturating_sub(1);
        let den_is_one =
            self.den.len() == 1 && self.den.get(&vec![]).is_some_and(|c| *c == Q::one());
        let mut out = Poly::new();
        let mut n = constant(Q::one());
        for (k, part) in parts.iter().enumerate() {
            if !part.is_empty() {
                let mut t = if k == 0 {
                    spend(left, part.len() + 1)?;
                    part.clone()
                } else {
                    times(part, &n, left)?
                };
                if den_is_one {
                    spend(left, (top - k) * (t.len() + 1))?;
                } else {
                    for _ in k..top {
                        t = times(&t, &self.den, left)?;
                    }
                }
                super::combine(&mut out, &t, &Q::one());
            } else {
                spend(left, 1 + (top - k))?;
            }
            if k < top {
                n = if k == 0 {
                    spend(left, self.num.len() + 1)?;
                    self.num.clone()
                } else {
                    times(&n, &self.num, left)?
                };
            }
        }
        Ok((top, out))
    }
}

/// Verified 61-bit primes congruent to 3 (mod 4) for fast `sqrt(d) = d^((p+1)/4) mod p`.
const MOD34_PRIMES: [u64; 8] = [
    2_305_843_009_213_693_951,
    2_305_843_009_213_693_907,
    2_305_843_009_213_693_723,
    2_305_843_009_213_693_487,
    2_305_843_009_213_693_123,
    2_305_843_009_213_692_967,
    2_305_843_009_213_692_799,
    2_305_843_009_213_692_671,
];

#[inline]
fn fp_add(a: u64, b: u64, p: u64) -> u64 {
    let s = a + b;
    if s >= p {
        s - p
    } else {
        s
    }
}

#[inline]
fn fp_sub(a: u64, b: u64, p: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        a + p - b
    }
}

#[inline]
fn fp_mul(a: u64, b: u64, p: u64) -> u64 {
    ((u128::from(a) * u128::from(b)) % u128::from(p)) as u64
}

fn fp_pow(mut base: u64, mut exp: u64, p: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if exp & 1 != 0 {
            acc = fp_mul(acc, base, p);
        }
        base = fp_mul(base, base, p);
        exp >>= 1;
    }
    acc
}

fn fp_inv(a: u64, p: u64) -> u64 {
    fp_pow(a, p - 2, p)
}

fn int_mod_p(x: &Int, p: u64) -> u64 {
    let pm = Int::from(p);
    let mut r = x % &pm;
    if r.is_negative() {
        r += &pm;
    }
    r.to_u64().unwrap_or(0)
}

fn rat_mod_p(q: &Rational, p: u64) -> Option<u64> {
    let den = int_mod_p(q.denom(), p);
    if den == 0 {
        return None;
    }
    let num = int_mod_p(q.numer(), p);
    Some(fp_mul(num, fp_inv(den, p), p))
}

fn fp_poly_gcd(mut a: Vec<u64>, mut b: Vec<u64>, p: u64) -> Vec<u64> {
    while a.last() == Some(&0) {
        a.pop();
    }
    while b.last() == Some(&0) {
        b.pop();
    }
    while !b.is_empty() {
        let db = b.len() - 1;
        let inv_lb = fp_inv(b[db], p);
        while a.len() >= b.len() {
            let da = a.len() - 1;
            let coeff = fp_mul(a[da], inv_lb, p);
            let sh = da - db;
            for i in 0..=db {
                a[sh + i] = fp_sub(a[sh + i], fp_mul(coeff, b[i], p), p);
            }
            while a.last() == Some(&0) {
                a.pop();
            }
        }
        std::mem::swap(&mut a, &mut b);
    }
    a
}

/// Exact Tier 0 linear-subspace tangent obstruction over `F_{M61}`:
/// returns `true` ONLY when it is mathematically proved that `poly + const`
/// subject to all-linear equations `eq_in` cannot be reduced to a univariate
/// polynomial in any single coordinate by `Piece::holds`.
pub(super) fn linear_tangent_obstructed(
    s: &System,
    poly: &Poly,
    eq_in: &[&Poly],
    le_in: &[&Poly],
) -> bool {
    linear_tangent_obstructed_with_locked(s, poly, eq_in, le_in, None)
}

fn linear_tangent_obstructed_with_locked(
    s: &System,
    poly: &Poly,
    eq_in: &[&Poly],
    le_in: &[&Poly],
    extra_locked: Option<&Poly>,
) -> bool {
    if eq_in.is_empty() || !eq_in.iter().all(|e| super::degree(e) == 1) {
        return false;
    }
    let poly_vars = support(poly);
    if poly_vars.len() <= 1 {
        return false;
    }
    // Every variable in `poly` must be unable to become a free linear variable
    // after eliminating linear equations from `eq_in`. Any variable appearing in
    // an unused nonlinear equation `extra_locked` also stays non-free forever.
    let in_least = |v: usize| le_in.iter().any(|r| support(r).contains(&v));
    let locked_by_extra = extra_locked.map(support);
    let locked_by_eq = |v: usize| {
        locked_by_extra.as_ref().is_some_and(|sup| sup.contains(&v))
            || eq_in.iter().any(|e| {
                let sup = support(e);
                sup.len() >= 2
                    && sup.contains(&v)
                    && sup.iter().all(|&u| u == v || s.nonnegative[u])
            })
    };
    if !poly_vars
        .iter()
        .all(|&v| !s.nonnegative[v] || in_least(v) || locked_by_eq(v))
    {
        return false;
    }
    // Choose a 61-bit prime `p = 3 (mod 4)` splitting `Q(sqrt(d))` (or `M61`
    // when all coefficients are rational) so `Surd` coefficients map homomorphically
    // into `F_p` via `a + b*sqrt(d) -> (a + b*s) mod p`.
    let rad = poly
        .values()
        .chain(eq_in.iter().flat_map(|e| e.values()))
        .find_map(|c| {
            let r = c.root();
            (r > 0).then_some(r)
        });
    let Some((prime, sqrt_d)) = MOD34_PRIMES.iter().find_map(|&p| {
        if let Some(d_val) = rad {
            let dm = d_val % p;
            if dm == 0 || fp_pow(dm, (p - 1) / 2, p) != 1 {
                return None;
            }
            Some((p, fp_pow(dm, (p + 1) / 4, p)))
        } else {
            Some((p, 0u64))
        }
    }) else {
        return false;
    };
    let surd_mod_p = |c: &Q| -> Option<u64> {
        let (a, b, _) = c.parts();
        let am = rat_mod_p(a, prime)?;
        if b.is_zero() {
            return Some(am);
        }
        let bm = rat_mod_p(b, prime)?;
        Some(fp_add(am, fp_mul(bm, sqrt_d, prime), prime))
    };
    let mut vars_all = poly_vars.clone();
    for e in eq_in {
        vars_all.extend(support(e));
    }
    let k = vars_all.len();
    if k > 96 {
        return false;
    }
    let idx: BTreeMap<usize, usize> = vars_all.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    // Build augmented linear system L * x = rhs (mod prime) where each row is sum c_j x_j + c_0 = 0.
    let mut mat: Vec<Vec<u64>> = Vec::with_capacity(eq_in.len());
    for e in eq_in {
        let mut row = vec![0u64; k + 1];
        for (m, c) in *e {
            let Some(cm) = surd_mod_p(c) else {
                return false;
            };
            match m.as_slice() {
                [] => row[k] = fp_sub(row[k], cm, prime),
                &[(v, 1)] => {
                    let j = idx[&v];
                    row[j] = fp_add(row[j], cm, prime);
                }
                _ => return false,
            }
        }
        mat.push(row);
    }
    // Gauss-Jordan RREF over F_prime.
    let mut piv_cols = Vec::new();
    let mut r = 0usize;
    for col in 0..k {
        let Some(p_row) = (r..mat.len()).find(|&i| mat[i][col] != 0) else {
            continue;
        };
        mat.swap(r, p_row);
        let inv = fp_inv(mat[r][col], prime);
        for x in &mut mat[r][col..=k] {
            *x = fp_mul(*x, inv, prime);
        }
        for i in 0..mat.len() {
            if i != r && mat[i][col] != 0 {
                let f = mat[i][col];
                for j in col..=k {
                    let d = fp_mul(f, mat[r][j], prime);
                    mat[i][j] = fp_sub(mat[i][j], d, prime);
                }
            }
        }
        piv_cols.push((r, col));
        r += 1;
    }
    // If inconsistent mod prime, do not obstruct.
    if (r..mat.len()).any(|i| mat[i][k] != 0) {
        return false;
    }
    let mut is_piv = vec![false; k];
    for &(_, col) in &piv_cols {
        is_piv[col] = true;
    }
    let free_cols: Vec<usize> = (0..k).filter(|&c| !is_piv[c]).collect();
    let d = free_cols.len();
    if d < 2 {
        return false;
    }
    // Nullspace basis B (k x d) and particular solution x_p.
    let mut b_rows = vec![vec![0u64; d]; k];
    for (j, &fc) in free_cols.iter().enumerate() {
        b_rows[fc][j] = 1;
    }
    let mut xp = vec![0u64; k];
    for &(row, pc) in &piv_cols {
        xp[pc] = mat[row][k];
        for (j, &fc) in free_cols.iter().enumerate() {
            b_rows[pc][j] = fp_sub(0, mat[row][fc], prime);
        }
    }
    // Pre-extract polynomial terms mod prime.
    let mut terms: Vec<(u64, Vec<(usize, u32)>)> = Vec::with_capacity(poly.len());
    for (m, c) in poly {
        if m.is_empty() {
            continue;
        }
        let Some(cm) = surd_mod_p(c) else {
            return false;
        };
        if cm != 0 {
            terms.push((cm, m.iter().map(|&(v, e)| (idx[&v], e)).collect()));
        }
    }
    // Test 2 deterministic generic points on L x = rhs (mod prime).
    let mut x = vec![0u64; k];
    let mut g = vec![0u64; k];
    let mut w = vec![0u64; d];
    for trial in 0..2u64 {
        x.copy_from_slice(&xp);
        for (j, &fc) in free_cols.iter().enumerate() {
            let tj = (10_007 * (j as u64 + 1) + 31_337 * (trial + 1) + 97 * trial * (j as u64))
                % (prime - 1)
                + 1;
            x[fc] = fp_add(x[fc], tj, prime);
            for &(row, pc) in &piv_cols {
                let bval = b_rows[pc][j];
                if bval != 0 {
                    x[pc] = fp_add(x[pc], fp_mul(bval, tj, prime), prime);
                }
                let _ = row;
            }
        }
        g.fill(0);
        for (cm, ms) in &terms {
            for (pos, &(v, exp)) in ms.iter().enumerate() {
                let mut term = fp_mul(*cm, u64::from(exp), prime);
                if exp > 1 {
                    term = fp_mul(term, fp_pow(x[v], u64::from(exp - 1), prime), prime);
                }
                for (q, &(u, e)) in ms.iter().enumerate() {
                    if q != pos {
                        term = fp_mul(term, fp_pow(x[u], u64::from(e), prime), prime);
                    }
                }
                g[v] = fp_add(g[v], term, prime);
            }
        }
        // Project gradient onto ker(L): w = B^T g.
        w.fill(0);
        for (v, &gv) in g.iter().enumerate() {
            if gv == 0 {
                continue;
            }
            for j in 0..d {
                let bvj = b_rows[v][j];
                if bvj != 0 {
                    w[j] = fp_add(w[j], fp_mul(gv, bvj, prime), prime);
                }
            }
        }
        if w.iter().all(|&v| v == 0) {
            continue;
        }
        // If `w` is not collinear with ANY row `B[v]`, then `poly` on `L x = rhs`
        // cannot be a univariate polynomial `phi(x_v)` for any coordinate `x_v`.
        let any_collinear = b_rows.iter().any(|brow| {
            let Some(pivot) = brow.iter().position(|&v| v != 0) else {
                return false;
            };
            let scale = fp_mul(w[pivot], fp_inv(brow[pivot], prime), prime);
            (0..d).all(|j| w[j] == fp_mul(scale, brow[j], prime))
        });
        if !any_collinear {
            return true;
        }
    }
    false
}

impl Piece {
    fn holds(&self, s: &System, left: &mut usize, depth: usize) -> Result<bool> {
        let can_mask = self.equal.len() <= 128;
        let mut var_ids: BTreeMap<usize, u8> = BTreeMap::new();
        for v in support(&self.poly)
            .into_iter()
            .chain(self.equal.iter().flat_map(support))
        {
            let next = var_ids.len();
            if next < 128 {
                var_ids.entry(v).or_insert(next as u8);
            }
        }
        let can_mask = can_mask && var_ids.len() < 128;
        let eq_with_id: Vec<(usize, Poly)> = self.equal.iter().cloned().enumerate().collect();
        let mut visited: HashSet<(u128, u128, u16)> = HashSet::new();
        holds_inner(
            &self.poly,
            &eq_with_id,
            &self.least,
            s,
            left,
            depth,
            0,
            0,
            can_mask,
            &var_ids,
            &mut visited,
        )
    }
}

#[allow(clippy::too_many_arguments)]
fn holds_inner(
    poly: &Poly,
    equal: &[(usize, Poly)],
    least: &[Poly],
    s: &System,
    left: &mut usize,
    depth: usize,
    used_eq: u128,
    elim_var: u128,
    can_mask: bool,
    var_ids: &BTreeMap<usize, u8>,
    visited: &mut HashSet<(u128, u128, u16)>,
) -> Result<bool> {
    spend(left, poly.len() + 1)?;
    let vars = support(poly);
    if vars.is_empty() {
        return Ok(poly.values().all(|c| !c.is_negative()));
    }
    if depth > 8 {
        return Ok(false);
    }
    if vars.len() > 1 && !equal.is_empty() {
        let eq_refs: Vec<&Poly> = equal.iter().map(|(_, r)| r).collect();
        let le_refs: Vec<&Poly> = least.iter().collect();
        if linear_tangent_obstructed(s, poly, &eq_refs, &le_refs) {
            return Ok(false);
        }
    }
    if can_mask {
        let lin_least = least
            .iter()
            .filter(|r| super::degree(r) == 1)
            .count()
            .min(u16::MAX as usize) as u16;
        if !visited.insert((used_eq, elim_var, lin_least)) {
            return Ok(false);
        }
    }
    // Pigeonhole single-equation reduction: if a variable `v` has a term in
    // `poly` whose coefficient is nonzero constant or strictly sign-definite on
    // the declared domain (so substituting other variables can never cancel `v`
    // out of `poly`), and `v` appears in at most one `equal` row, then at most
    // one such variable may survive to `vars.len() <= 1`.
    let mut forced_elim: Vec<(usize, usize)> = Vec::new();
    let mut uneliminable = 0usize;
    let mut locked_nonvanishing = 0usize;
    let var_cannot_be_free = |u: usize| {
        !s.nonnegative[u]
            || least.iter().any(|r| support(r).contains(&u))
            || equal.iter().any(|(_, r)| {
                let sup = support(r);
                sup.len() >= 2
                    && sup.contains(&u)
                    && sup.iter().all(|&w| w == u || s.nonnegative[w])
            })
    };
    if vars.len() > 1 {
        for &v in &vars {
            let along_v = along(poly, v);
            let nonvanishing_coeff = along_v.iter().skip(1).find(|c| {
                !c.is_empty() && ((c.len() == 1 && c.contains_key(&vec![])) || sign(s, c).is_some())
            });
            let Some(coeff_poly) = nonvanishing_coeff else {
                continue;
            };
            if support(coeff_poly).into_iter().all(&var_cannot_be_free) {
                locked_nonvanishing += 1;
            }
            let eq_hits: Vec<usize> = equal
                .iter()
                .enumerate()
                .filter_map(|(i, (_, r))| support(r).contains(&v).then_some(i))
                .collect();
            let in_least = least.iter().any(|r| support(r).contains(&v));
            let is_free = eq_hits.is_empty() && !in_least && s.nonnegative[v] && along_v.len() == 2;
            if eq_hits.is_empty() && !is_free {
                uneliminable += 1;
                if uneliminable >= 2 {
                    return Ok(false);
                }
            } else if eq_hits.len() == 1 {
                let pos = eq_hits[0];
                if Fraction::new(s, &equal[pos].1, v).is_some() {
                    forced_elim.push((pos, v));
                }
            }
        }
        // Every locked nonvanishing variable must be explicitly eliminated one
        // per recursive step to reach `vars.len() <= 1` before `depth > 8`.
        if depth + locked_nonvanishing.saturating_sub(1) > 8 {
            return Ok(false);
        }
    }
    // Pairwise-independent single-equation variables: at least one of any pair
    // `(pos1, v1), (pos2, v2)` with distinct rows must be eliminated, and
    // eliminating either modifies no other equation or `least`.
    let mut forced_pair: Option<[(usize, usize); 2]> = None;
    if forced_elim.len() >= 2 {
        // Count distinct single-use equations among `forced_elim`.
        let mut distinct_pos: Vec<(usize, usize)> = Vec::new();
        for &(pos, v) in &forced_elim {
            if !distinct_pos.iter().any(|&(p, _)| p == pos) {
                distinct_pos.push((pos, v));
            }
        }
        if distinct_pos.len() >= 2 {
            if depth + (distinct_pos.len() - 1) > 8 {
                return Ok(false);
            }
            let (p0, v0) = distinct_pos[0];
            let (p1, v1) = distinct_pos[1];
            if !support(&equal[p0].1).contains(&v1) && !support(&equal[p1].1).contains(&v0) {
                forced_pair = Some([(p0, v0), (p1, v1)]);
            }
        }
    }
    let apply_step = |i: usize,
                      v: usize,
                      left: &mut usize,
                      visited: &mut HashSet<(u128, u128, u16)>|
     -> Result<bool> {
        let (orig_id, ref row) = equal[i];
        let Some(by) = Fraction::new(s, row, v) else {
            return Ok(false);
        };
        let next_poly = by.put(poly, left)?.1;
        let mut next_equal = Vec::with_capacity(equal.len() - 1);
        for (j, (id, r)) in equal.iter().enumerate() {
            if j != i {
                next_equal.push((*id, by.put(r, left)?.1));
            }
        }
        let mut next_least = Vec::with_capacity(least.len() + 1);
        for r in least {
            next_least.push(by.put(r, left)?.1);
        }
        if s.nonnegative[v] {
            next_least.push(by.num);
        }
        let next_used = if can_mask {
            used_eq | (1u128 << orig_id)
        } else {
            used_eq
        };
        let next_elim = if can_mask {
            var_ids
                .get(&v)
                .map_or(elim_var, |&b| elim_var | (1u128 << b))
        } else {
            elim_var
        };
        holds_inner(
            &next_poly,
            &next_equal,
            &next_least,
            s,
            left,
            depth + 1,
            next_used,
            next_elim,
            can_mask,
            var_ids,
            visited,
        )
    };
    if let Some([a, b]) = forced_pair {
        if apply_step(a.0, a.1, left, visited)? {
            return Ok(true);
        }
        return apply_step(b.0, b.1, left, visited);
    }
    // Single-nonlinear-equation forcing: if exactly one nonlinear equation `e_nl`
    // remains, every variable of `e_nl` already admits `Fraction::new`, and the
    // linear subset alone is tangent-obstructed, then any valid proof MUST use
    // `e_nl` — branching on `e_nl` first exposes the all-linear system immediately.
    if vars.len() > 1 && equal.len() >= 2 {
        let mut nl_pos = None;
        let mut nl_count = 0usize;
        for (i, (_, r)) in equal.iter().enumerate() {
            if super::degree(r) > 1 {
                nl_pos = Some(i);
                nl_count += 1;
                if nl_count > 1 {
                    break;
                }
            }
        }
        if nl_count == 1 {
            let i_nl = nl_pos.unwrap();
            let nl_row = &equal[i_nl].1;
            let nl_vars = support(nl_row);
            if !nl_vars.is_empty()
                && nl_vars
                    .iter()
                    .all(|&v| Fraction::new(s, nl_row, v).is_some())
            {
                let eq_lin: Vec<&Poly> = equal
                    .iter()
                    .enumerate()
                    .filter_map(|(i, (_, r))| (i != i_nl).then_some(r))
                    .collect();
                let le_refs: Vec<&Poly> = least.iter().collect();
                if linear_tangent_obstructed_with_locked(s, poly, &eq_lin, &le_refs, Some(nl_row)) {
                    for v in nl_vars {
                        if apply_step(i_nl, v, left, visited)? {
                            return Ok(true);
                        }
                    }
                    return Ok(false);
                }
            }
        }
    }
    // A rule that gives one unknown removes it. Try unknowns present in `poly` first.
    for pass in 0..2 {
        for (i, (_, row)) in equal.iter().enumerate() {
            for v in support(row) {
                if (pass == 0) != vars.contains(&v) {
                    continue;
                }
                if apply_step(i, v, left, visited)? {
                    return Ok(true);
                }
            }
        }
    }
    // An unknown of degree one with only a sign: check both ends.
    for &v in &vars {
        let c = along(poly, v);
        let free = equal
            .iter()
            .map(|(_, r)| r)
            .chain(least)
            .all(|r| !support(r).contains(&v));
        if c.len() != 2 || !free || !s.nonnegative[v] {
            continue;
        }
        for p in c {
            let mut sub_visited = HashSet::new();
            if !holds_inner(
                &p,
                equal,
                least,
                s,
                left,
                depth + 1,
                used_eq,
                elim_var,
                can_mask,
                var_ids,
                &mut sub_visited,
            )? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    if vars.len() == 1 {
        let piece = Piece {
            poly: poly.clone(),
            equal: equal.iter().map(|(_, r)| r.clone()).collect(),
            least: least.to_vec(),
        };
        return line(s, *vars.first().unwrap(), &piece, left);
    }
    Ok(false)
}

pub(super) type Line = Vec<Q>;
fn trim(mut p: Line) -> Line {
    while p.last().is_some_and(Q::is_zero) {
        p.pop();
    }
    p
}
pub(super) fn divide(a: &Line, b: &Line) -> (Line, Line) {
    let mut r = a.clone();
    let mut q = vec![Q::zero(); (a.len() + 1).saturating_sub(b.len())];
    if r.len() < b.len() || b.is_empty() {
        return (trim(q), trim(r));
    }
    let inv_lead = Q::one() / b.last().unwrap();
    while r.len() >= b.len() {
        let k = r.len() - b.len();
        let c = r.last().unwrap() * &inv_lead;
        for (i, x) in b.iter().enumerate() {
            r[k + i] -= &c * x;
        }
        r.pop();
        q[k] = c;
    }
    (trim(q), trim(r))
}
/// Scale a polynomial over `Q(sqrt(d))` by a strictly positive rational so all
/// coefficients are primitive integers in `Z[sqrt(d)]` (eliminating denominator
/// swell in Euclidean GCD and Sturm chains while preserving all real signs).
fn primitive_positive(p: Line) -> Line {
    if p.is_empty() {
        return p;
    }
    let mut den = Int::one();
    for c in &p {
        let (a, b, _) = c.parts();
        if !a.denom().is_one() {
            den = den.lcm(a.denom());
        }
        if !b.denom().is_one() {
            den = den.lcm(b.denom());
        }
    }
    let mut content = Int::zero();
    let mut scaled: Vec<(Int, Int, u64)> = Vec::with_capacity(p.len());
    for c in &p {
        let (a, b, d) = c.parts();
        let ai = a.numer() * (&den / a.denom());
        let bi = b.numer() * (&den / b.denom());
        if !ai.is_zero() {
            content = content.gcd(&ai.abs());
        }
        if !bi.is_zero() {
            content = content.gcd(&bi.abs());
        }
        scaled.push((ai, bi, d));
    }
    if content.is_zero() {
        return vec![];
    }
    scaled
        .into_iter()
        .map(|(ai, bi, d)| {
            let a = Rational::from_integer(if content.is_one() { ai } else { ai / &content });
            let b = Rational::from_integer(if content.is_one() { bi } else { bi / &content });
            Q::new(a, b, d)
        })
        .collect()
}

fn surd_to_f64(c: &Q) -> f64 {
    let (a, b, d) = c.parts();
    a.to_f64().unwrap_or(f64::NAN) + b.to_f64().unwrap_or(f64::NAN) * (d as f64).sqrt()
}

fn to_primitive_int_poly(p: &Line) -> Option<Vec<Int>> {
    if p.is_empty() || !p.iter().all(|c| c.rational().is_some()) {
        return None;
    }
    let mut den = Int::one();
    for c in p {
        let q = c.rational()?;
        if !q.denom().is_one() {
            den = den.lcm(q.denom());
        }
    }
    let mut content = Int::zero();
    let mut out = Vec::with_capacity(p.len());
    for c in p {
        let q = c.rational()?;
        let v = q.numer() * (&den / q.denom());
        if !v.is_zero() {
            content = content.gcd(&v.abs());
        }
        out.push(v);
    }
    if content > Int::one() {
        for v in &mut out {
            *v /= &content;
        }
    }
    Some(out)
}

fn gcd(a: &Line, b: &Line) -> Line {
    // Law 8 fast path: dispatch rational univariate GCD to HEUGCD/CRT.
    if let (Some(ai), Some(bi)) = (to_primitive_int_poly(a), to_primitive_int_poly(b)) {
        let mut budget = 1usize << 20;
        if let Ok(g) = crate::goal::factor::gcd_univariate(&ai, &bi, &mut budget) {
            let mut out: Line = g
                .into_iter()
                .map(|c| Q::from(Rational::from_integer(c)))
                .collect();
            out = trim(out);
            let lead = out.last().cloned().unwrap_or_else(Q::one);
            return out.into_iter().map(|x| x / &lead).collect();
        }
    }
    let (mut a, mut b) = (primitive_positive(a.clone()), primitive_positive(b.clone()));
    while !b.is_empty() {
        let r = primitive_positive(divide(&a, &b).1);
        a = b;
        b = r;
    }
    let c = a.last().cloned().unwrap_or_else(Q::one);
    a.into_iter().map(|x| x / &c).collect()
}
fn slope(p: &Line) -> Line {
    trim(
        p.iter()
            .enumerate()
            .skip(1)
            .map(|(k, c)| c * Q::int(k))
            .collect(),
    )
}
pub(super) fn at(p: &Line, x: &Q) -> Q {
    p.iter().rev().fold(Q::zero(), |a, c| a * x + c)
}

// The coefficients of a polynomial in this unknown only.
pub(super) fn read(p: &Poly, v: usize) -> Line {
    let one = |c: &Poly| c.get(&vec![]).cloned().unwrap_or_else(Q::zero);
    trim(along(p, v).iter().map(one).collect())
}

/// Exact Tier 0 modular squarefree certification over `Q(sqrt(d))`:
/// maps primitive `Z[sqrt(d)][x]` into `F_P[x]` via a 61-bit prime `P = 3 (mod 4)`
/// where `d` is a quadratic residue (`s = d^((P+1)/4) mod P`). If the leading
/// coefficient is nonzero mod `P` and `gcd(p, p') == 1` in `F_P[x]`, then `p` is
/// mathematically proved squarefree over `Q(sqrt(d))` without exact `Surd` GCD.
fn is_squarefree_surd_mod_p(p: &Line) -> bool {
    if p.len() <= 2 {
        return true;
    }
    let prim = primitive_positive(p.clone());
    if prim.len() <= 2 {
        return true;
    }
    let d = prim.iter().find_map(|c| {
        let r = c.root();
        (r > 0).then_some(r)
    });
    for &prime in &MOD34_PRIMES {
        let sqrt_d = if let Some(d_val) = d {
            let dm = d_val % prime;
            if dm == 0 {
                continue;
            }
            if fp_pow(dm, (prime - 1) / 2, prime) != 1 {
                continue;
            }
            fp_pow(dm, (prime + 1) / 4, prime)
        } else {
            0
        };
        let mut p_fp = Vec::with_capacity(prim.len());
        let mut ok = true;
        for c in &prim {
            let (a, b, _) = c.parts();
            let (Some(am), Some(bm)) = (rat_mod_p(a, prime), rat_mod_p(b, prime)) else {
                ok = false;
                break;
            };
            p_fp.push(fp_add(am, fp_mul(bm, sqrt_d, prime), prime));
        }
        if !ok || p_fp.last().copied().unwrap_or(0) == 0 {
            continue;
        }
        let dp_fp: Vec<u64> = p_fp
            .iter()
            .enumerate()
            .skip(1)
            .map(|(k, &c)| fp_mul(c, k as u64 % prime, prime))
            .collect();
        return fp_poly_gcd(p_fp, dp_fp, prime).len() == 1;
    }
    false
}

/// The factors of a polynomial that have no multiple root. The first one
/// takes the leading coefficient, and factor k counts k + 1 times.
pub(super) fn factors(mut rest: Line) -> Vec<Line> {
    if rest.len() >= 3 && is_squarefree_surd_mod_p(&rest) {
        return vec![rest];
    }
    let g = gcd(&rest, &slope(&rest));
    let mut free = divide(&rest, &g).0;
    rest = g;
    let mut out = vec![];
    while free.len() > 1 {
        let next = gcd(&free, &rest);
        out.push(divide(&free, &next).0);
        rest = divide(&rest, &next).0;
        free = next;
    }
    if out.is_empty() {
        out.push(free);
    }
    out
}

pub(super) fn product(a: &Line, b: &Line) -> Line {
    let mut out = vec![Q::zero(); (a.len() + b.len()).saturating_sub(1)];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out
}

// Is the polynomial nonnegative on the interval that the rows leave?
fn line(s: &System, v: usize, piece: &Piece, left: &mut usize) -> Result<bool> {
    let mut lo = s.nonnegative[v].then(Q::zero);
    let mut hi: Option<Q> = None;
    for r in &piece.least {
        if support(r).into_iter().ne([v]) || super::degree(r) != 1 {
            continue;
        }
        let r = read(r, v);
        let x = -&r[0] / &r[1];
        if r[1].is_positive() {
            lo = Some(lo.map_or(x.clone(), |l| l.max(x)));
        } else {
            hi = Some(hi.map_or(x.clone(), |h| h.min(x)));
        }
    }
    let mut p = read(&piece.poly, v);
    spend(left, p.len().pow(3) * 8 + 1)?;
    if p.is_empty() {
        return Ok(true);
    }
    if let (Some(l), Some(h)) = (&lo, &hi) {
        if l >= h {
            return Ok(l > h || !at(&p, l).is_negative());
        }
    }
    // Strip the ends, then keep the factors of odd multiplicity.
    let mut turn = false;
    for (end, upper) in [(&lo, false), (&hi, true)] {
        if let Some(e) = end {
            while p.len() > 1 && at(&p, e).is_zero() {
                p = divide(&p, &vec![-e, Q::one()]).0;
                turn ^= upper;
            }
        }
    }
    let sample = |k: i64| -> Q {
        let k = Q::int(k);
        match (&lo, &hi) {
            (Some(l), Some(h)) => l + (h - l) / (k + Q::int(2)),
            (Some(l), None) => l + k + Q::one(),
            (None, Some(h)) => h - k - Q::one(),
            (None, None) => k,
        }
    };
    let mut k = 0;
    while at(&p, &sample(k)).is_zero() {
        k += 1;
    }
    if at(&p, &sample(k)).is_negative() != turn {
        return Ok(false);
    }
    // Tier 0 / Law 4 cheap-before-expensive counterexample screen: sample `p`
    // and its derivative critical points (`p'(x) = 0`) in `f64` across `(lo, hi)`
    // and certify any sign violation in exact `Surd` arithmetic before entering
    // exact squarefree GCD / Sturm chains.
    if p.len() >= 3 {
        let pf: Vec<f64> = p.iter().map(surd_to_f64).collect();
        let dpf: Vec<f64> = pf
            .iter()
            .enumerate()
            .skip(1)
            .map(|(k, &c)| c * k as f64)
            .collect();
        let eval_f = |cs: &[f64], x: f64| cs.iter().rev().fold(0.0f64, |acc, &c| acc * x + c);
        if pf.iter().all(|v| v.is_finite()) {
            let lo_f = lo.as_ref().map(surd_to_f64);
            let hi_f = hi.as_ref().map(surd_to_f64);
            let grid: Vec<f64> = match (lo_f, hi_f) {
                (Some(l), Some(h)) if l.is_finite() && h.is_finite() && h > l => {
                    (0..=64).map(|i| l + (h - l) * (i as f64 / 64.0)).collect()
                }
                (Some(l), None) if l.is_finite() => [
                    0.0, 0.0625, 0.125, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 256.0,
                ]
                .into_iter()
                .map(|s| l + s)
                .collect(),
                (None, Some(h)) if h.is_finite() => [
                    256.0, 64.0, 32.0, 16.0, 8.0, 4.0, 2.0, 1.0, 0.5, 0.25, 0.125, 0.0625, 0.0,
                ]
                .into_iter()
                .map(|s| h - s)
                .collect(),
                (None, None) => vec![
                    -256.0, -64.0, -16.0, -8.0, -4.0, -2.0, -1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0,
                    2.0, 4.0, 8.0, 16.0, 64.0, 256.0,
                ],
                _ => vec![],
            };
            let mut suspects: Vec<f64> = Vec::new();
            for &x in grid.iter().skip(1).take(grid.len().saturating_sub(2)) {
                let vf = eval_f(&pf, x);
                if vf.is_finite() && (vf < 0.0) != turn {
                    suspects.push(x);
                }
            }
            for w in grid.windows(2) {
                let (mut a, mut b) = (w[0], w[1]);
                let mut da = eval_f(&dpf, a);
                let db = eval_f(&dpf, b);
                if da.is_finite()
                    && db.is_finite()
                    && ((da <= 0.0 && db >= 0.0) || (da >= 0.0 && db <= 0.0))
                {
                    for _ in 0..32 {
                        let m = 0.5 * (a + b);
                        let dm = eval_f(&dpf, m);
                        if !dm.is_finite() || dm == 0.0 {
                            a = m;
                            b = m;
                            break;
                        }
                        if (da < 0.0) == (dm < 0.0) {
                            a = m;
                            da = dm;
                        } else {
                            b = m;
                        }
                    }
                    let xm = 0.5 * (a + b);
                    let vm = eval_f(&pf, xm);
                    if vm.is_finite() && (vm < 0.0) != turn {
                        suspects.push(xm);
                    }
                }
            }
            for xf in suspects {
                for tol in [1e-3, 1e-6, 1e-10] {
                    let q = super::search::rational(xf, tol);
                    let cand = Q::from(q);
                    if lo.as_ref().is_some_and(|l| &cand <= l)
                        || hi.as_ref().is_some_and(|h| &cand >= h)
                    {
                        continue;
                    }
                    let exact = at(&p, &cand);
                    if !exact.is_zero() && exact.is_negative() != turn {
                        return Ok(false);
                    }
                }
            }
        }
    }
    let odd = primitive_positive(
        factors(p)
            .iter()
            .step_by(2)
            .fold(vec![Q::one()], |a, b| product(&a, b)),
    );
    // Exact integer pseudo-remainder Sturm fast path when `odd`, `lo`, `hi` are
    // pure rationals (`d == 0`), avoiding all per-coefficient `Ratio::reduce` GCDs.
    if let (Some(odd_int), true, true) = (
        to_primitive_int_poly(&odd),
        lo.as_ref().is_none_or(|x| x.rational().is_some()),
        hi.as_ref().is_none_or(|x| x.rational().is_some()),
    ) {
        let trim_int = |mut v: Vec<Int>| {
            while v.last().is_some_and(Zero::is_zero) {
                v.pop();
            }
            v
        };
        let prim_pos_int = |mut v: Vec<Int>| {
            v = trim_int(v);
            let mut g = Int::zero();
            for c in &v {
                if !c.is_zero() {
                    g = g.gcd(&c.abs());
                    if g.is_one() {
                        break;
                    }
                }
            }
            if g > Int::one() {
                for c in &mut v {
                    *c /= &g;
                }
            }
            v
        };
        let deriv_int: Vec<Int> = prim_pos_int(
            odd_int
                .iter()
                .enumerate()
                .skip(1)
                .map(|(k, c)| c * Int::from(k))
                .collect(),
        );
        let mut chain_int: Vec<Vec<Int>> = vec![odd_int, deriv_int];
        while chain_int.last().is_some_and(|v| !v.is_empty()) {
            let k = chain_int.len();
            let mut r = chain_int[k - 2].clone();
            let b = &chain_int[k - 1];
            let db = b.len() - 1;
            let lb = &b[db];
            let lb_abs = lb.abs();
            let lb_neg = lb.is_negative();
            while r.len() >= b.len() {
                let da = r.len() - 1;
                let sh = da - db;
                let factor = if lb_neg {
                    -r[da].clone()
                } else {
                    r[da].clone()
                };
                for c in &mut r {
                    *c *= &lb_abs;
                }
                for (i, bi) in b.iter().enumerate() {
                    r[sh + i] -= &factor * bi;
                }
                r.pop();
                while r.last().is_some_and(Zero::is_zero) {
                    r.pop();
                }
            }
            for c in &mut r {
                *c = -&*c;
            }
            chain_int.push(prim_pos_int(r));
        }
        chain_int.pop();
        let eval_sign_int = |poly: &[Int], q: &Rational| -> i8 {
            // Homogeneous evaluation of sum c_i * num^i * den^(deg - i) (den > 0).
            let num = q.numer();
            let den = q.denom();
            let mut acc = Int::zero();
            let mut den_pow = Int::one();
            for (i, c) in poly.iter().rev().enumerate() {
                if i > 0 {
                    acc *= num;
                    den_pow *= den;
                }
                if !c.is_zero() {
                    acc += c * &den_pow;
                }
            }
            if acc.is_zero() {
                0
            } else if acc.is_positive() {
                1
            } else {
                -1
            }
        };
        let changes = |signs: Vec<i8>| {
            let s: Vec<_> = signs.into_iter().filter(|x| *x != 0).collect();
            s.windows(2).filter(|w| w[0] != w[1]).count()
        };
        let count_int = |end: &Option<Q>, up: bool| {
            changes(
                chain_int
                    .iter()
                    .map(|p| match end {
                        Some(x) => eval_sign_int(p, x.rational().unwrap()),
                        None => {
                            let l = if p.last().unwrap().is_positive() {
                                1
                            } else {
                                -1
                            };
                            if up || p.len() % 2 == 1 {
                                l
                            } else {
                                -l
                            }
                        }
                    })
                    .collect(),
            )
        };
        return Ok(count_int(&lo, false) == count_int(&hi, true));
    }
    // Sturm: no sign change may lie strictly inside. Normalize each remainder
    // by a positive rational scalar to keep coefficients primitive and eliminate
    // denominator swell while preserving every real sign.
    let mut chain = vec![odd.clone(), primitive_positive(slope(&odd))];
    while chain.last().is_some_and(|p| !p.is_empty()) {
        let k = chain.len();
        let r = divide(&chain[k - 2], &chain[k - 1]).1;
        chain.push(primitive_positive(r.into_iter().map(|x| -x).collect()));
    }
    chain.pop();
    let changes = |signs: Vec<i8>| {
        let s: Vec<_> = signs.into_iter().filter(|x| *x != 0).collect();
        s.windows(2).filter(|w| w[0] != w[1]).count()
    };
    let sgn = |q: &Q| {
        if q.is_zero() {
            0
        } else if q.is_positive() {
            1i8
        } else {
            -1
        }
    };
    let count = |end: &Option<Q>, up: bool| {
        changes(
            chain
                .iter()
                .map(|p| match end {
                    Some(x) => sgn(&at(p, x)),
                    None => {
                        let l = sgn(p.last().unwrap());
                        if up || p.len() % 2 == 1 {
                            l
                        } else {
                            -l
                        }
                    }
                })
                .collect(),
        )
    };
    Ok(count(&lo, false) == count(&hi, true))
}
