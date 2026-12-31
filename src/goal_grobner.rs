//! Graded reverse lexicographic Gröbner basis with Gebauer-Möller criteria,
//! lazy exact cofactor reconstruction, and Rouillier Rational Univariate
//! Representation (RUR) for zero-dimensional multivariate polynomial ideals.
//!
//! Powers four exact capabilities under `Rule::Grobner`:
//! 1. Hilbert Nullstellensatz refutations (`1 = sum h_i g_i`) for `Impossible`
//!    and inconsistent `Solve`, exported as `Squares` refutations (including
//!    Lean 4.37.1 proofs via `Squares.lean`).
//! 2. Multivariate `Determine` beyond `DEPTH=2` with exact cofactor identities
//!    (`f - c = sum h_i g_i`) packaged as `Projection` certificates (including
//!    Lean 4.37.1 proofs).
//! 3. Zero-dimensional multivariate `Image` via quotient-ring minimal
//!    polynomials (`mu(h(x)) = sum h_i g_i`) and RUR witnesses.
//! 4. Zero-dimensional multivariate `Solve ... over the reals` via certified
//!    Rouillier RUR returning exact sorted rational/algebraic `RealPoints`,
//!    plus compact equality-constrained multivariate KKT `TurningPoint`
//!    critical-point systems.
use super::{
    input::{
        critical::{Quotient, Rule as SignRule},
        real::{self, Real},
    },
    projection::{self, image_lean, number, Projection, HEADER, ORDERED, ZEROS},
    rules::{may, Rule},
    squares::{self, price, Monomial, Poly, DEGREE, WIDTH},
    AlgebraicNumber, Answer, BoundIdentity, Goal, Problem,
};
use crate::{linear, questions, Int, Rational as Q, Result};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::{
    cmp::{Ordering, Reverse},
    collections::{BTreeMap, BTreeSet, BinaryHeap},
    fmt::Write,
};

const MAX_RULES: usize = 512;
const MAX_ACTIVE: usize = 128;
const MAX_QUOTIENT_DIM: usize = 48;
const MAX_COEFF_BITS: u64 = 1024;
const MAX_TERMS: usize = 4096;
const LIMIT: &str = "grobner limit";

type Sparse = Vec<(Vec<usize>, String)>;

fn spend(left: &mut usize, n: usize) -> Result<()> {
    *left = left.checked_sub(n).ok_or("budget exhausted")?;
    Ok(())
}

fn check_poly_limits(p: &Poly) -> Result<()> {
    if p.0.len() > MAX_TERMS {
        return Err(LIMIT.into());
    }
    for (m, c) in &p.0 {
        if m.degree() > DEGREE
            || c.numer().bits() > MAX_COEFF_BITS
            || c.denom().bits() > MAX_COEFF_BITS
        {
            return Err(LIMIT.into());
        }
    }
    Ok(())
}

fn toll(p: &Poly, by: &Q) -> usize {
    1 + (3 * (p.0.len() + 1) + price(p.0.values(), std::iter::once(by))) / 32
}

enum Source {
    Row(usize),
    Pair(usize, Monomial, usize, Monomial),
}

struct BasisRule {
    lead: Monomial,
    tail: Poly,
    source: Source,
    used: BTreeMap<usize, Poly>,
    scale: Q,
    sugar: u32,
    deactivated_at: usize,
}

/// A grevlex Gröbner basis with lazy exact cofactor backtracking.
pub(super) struct Basis {
    n: usize,
    rows: Vec<Poly>,
    rules: Vec<BasisRule>,
    active: Vec<usize>,
}

impl Basis {
    /// Compute a grevlex Gröbner basis for `rows` in `n` variables, using
    /// sugar selection and Gebauer-Möller product + chain criteria.
    pub(super) fn compute(n: usize, rows: Vec<Poly>, left: &mut usize) -> Result<Self> {
        if n == 0 || n > WIDTH {
            return Err(LIMIT.into());
        }
        let mut b = Self {
            n,
            rows: rows.clone(),
            rules: Vec::new(),
            active: Vec::new(),
        };
        let mut order: Vec<usize> = (0..rows.len()).filter(|&i| !rows[i].is_zero()).collect();
        order.sort_by_key(|&i| (rows[i].degree(), rows[i].0.len(), i));
        let mut order = order.into_iter();
        // Heap entries: Reverse((sugar, lcm_degree, i, j))
        let mut heap: BinaryHeap<Reverse<(u32, u32, usize, usize)>> = BinaryHeap::new();
        let mut pending: BTreeSet<(usize, usize)> = BTreeSet::new();

        loop {
            let (p, source, mut sugar) = if let Some(i) = order.next() {
                let d = rows[i].degree();
                (rows[i].clone(), Source::Row(i), d)
            } else if let Some(Reverse((s, _, i, j))) = heap.pop() {
                let pair = (i.min(j), i.max(j));
                if !pending.remove(&pair) {
                    continue;
                }
                let (fi, fj) = (&b.rules[i], &b.rules[j]);
                let l = fi.lead.join(fj.lead);
                // Transitive Buchberger chain criterion (Gebauer-Möller 1988):
                // a pair (a, c) is resolved iff either (min, max) was genuinely
                // paired while active and is no longer pending, or min was
                // superseded at m < max with (min, m) resolved and (m, max)
                // transitively resolved (since LM(m) | LM(min) | lcm).
                let resolved = |mut a: usize, mut c: usize| -> bool {
                    loop {
                        let (lo, hi) = (a.min(c), a.max(c));
                        if lo == hi {
                            return true;
                        }
                        let deact = b.rules[lo].deactivated_at;
                        if deact >= hi {
                            return !pending.contains(&(lo, hi));
                        }
                        if pending.contains(&(lo, deact)) {
                            return false;
                        }
                        a = deact;
                        c = hi;
                    }
                };
                let redundant = (0..b.rules.len()).any(|k| {
                    k != i
                        && k != j
                        && b.rules[k].lead.divides(l)
                        && resolved(i, k)
                        && resolved(j, k)
                });
                if redundant {
                    continue;
                }
                let (a, bm) = (l.over(fi.lead), l.over(fj.lead));
                spend(left, 1 + (fi.tail.0.len() + fj.tail.0.len()) / 4)?;
                let mut sp = Poly::default();
                sp.shifted(&fj.tail, bm, &Q::one());
                sp.shifted(&fi.tail, a, &-Q::one());
                check_poly_limits(&sp)?;
                (sp, Source::Pair(i, a, j, bm), s)
            } else {
                break;
            };

            let (rest, used, red_sugar) = b.divide_with_sugar(p, sugar, left)?;
            sugar = red_sugar;
            let Some((&lead, c)) = rest.0.last_key_value() else {
                continue;
            };
            let scale = c.recip();
            let mut tail = rest.scaled(&-&scale);
            tail.0.pop_last();
            check_poly_limits(&tail)?;

            let new_idx = b.rules.len();
            if lead == Monomial::ONE {
                for &idx in &b.active {
                    b.rules[idx].deactivated_at = new_idx;
                }
                b.active.clear();
                b.active.push(new_idx);
                b.rules.push(BasisRule {
                    lead,
                    tail: Poly::default(),
                    source,
                    used,
                    scale,
                    sugar,
                    deactivated_at: usize::MAX,
                });
                return Ok(b);
            }

            // Gebauer-Möller pair insertion with active generators.
            let mut candidates: Vec<(usize, Monomial)> = Vec::new();
            for &i in &b.active {
                let l = b.rules[i].lead.join(lead);
                candidates.push((i, l));
            }
            // Drop pairs whose lcm is strictly divisible by another candidate's lcm,
            // or that are coprime (product criterion).
            let mut keep = vec![true; candidates.len()];
            for a in 0..candidates.len() {
                if !keep[a] {
                    continue;
                }
                let (ia, la) = candidates[a];
                for c_idx in 0..candidates.len() {
                    if a == c_idx || !keep[c_idx] {
                        continue;
                    }
                    let (_, lc) = candidates[c_idx];
                    if lc.divides(la) && (lc != la || c_idx < a) {
                        keep[a] = false;
                        break;
                    }
                }
                if keep[a] && la.degree() == b.rules[ia].lead.degree() + lead.degree() {
                    // Product criterion: coprime leading monomials reduce to 0.
                    keep[a] = false;
                }
            }
            // Also prune old pending pairs (i, j) where lead strictly divides lcm(i, j)
            // and lcm(i, new) != lcm(i, j) and lcm(j, new) != lcm(i, j).
            let mut drop_old = Vec::new();
            for &(i, j) in &pending {
                let lij = b.rules[i].lead.join(b.rules[j].lead);
                if lead.divides(lij)
                    && b.rules[i].lead.join(lead) != lij
                    && b.rules[j].lead.join(lead) != lij
                {
                    drop_old.push((i, j));
                }
            }
            for pair in drop_old {
                pending.remove(&pair);
            }

            for (idx, &(i, l)) in candidates.iter().enumerate() {
                if !keep[idx] {
                    continue;
                }
                let pair_sugar = (b.rules[i].sugar + l.over(b.rules[i].lead).degree())
                    .max(sugar + l.over(lead).degree());
                if pending.insert((i, new_idx)) {
                    heap.push(Reverse((pair_sugar, l.degree(), i, new_idx)));
                }
            }

            b.active.retain(|&i| {
                if lead.divides(b.rules[i].lead) {
                    b.rules[i].deactivated_at = new_idx;
                    false
                } else {
                    true
                }
            });
            b.active.push(new_idx);
            b.rules.push(BasisRule {
                lead,
                tail,
                source,
                used,
                scale,
                sugar,
                deactivated_at: usize::MAX,
            });
            if b.rules.len() > MAX_RULES || b.active.len() > MAX_ACTIVE {
                return Err(LIMIT.into());
            }
        }
        Ok(b)
    }

    pub(super) fn has_one(&self) -> bool {
        self.active
            .iter()
            .any(|&i| self.rules[i].lead == Monomial::ONE)
    }

    fn find_rule(&self, m: Monomial) -> Option<usize> {
        // Prefer the earliest active divisor (shallowest cofactor backtracking DAG).
        self.active
            .iter()
            .copied()
            .find(|&i| self.rules[i].lead.divides(m))
    }

    fn divide_with_sugar(
        &self,
        mut p: Poly,
        mut sugar: u32,
        left: &mut usize,
    ) -> Result<(Poly, BTreeMap<usize, Poly>, u32)> {
        let mut rest = Poly::default();
        let mut used = BTreeMap::<usize, Poly>::new();
        while let Some((m, c)) = p.0.pop_last() {
            let Some(i) = self.find_rule(m) else {
                rest.0.insert(m, c);
                continue;
            };
            let r = &self.rules[i];
            spend(left, toll(&r.tail, &c))?;
            let t = m.over(r.lead);
            sugar = sugar.max(r.sugar + t.degree());
            p.shifted(&r.tail, t, &c);
            check_poly_limits(&p)?;
            used.entry(i).or_default().add(t, c);
        }
        Ok((rest, used, sugar))
    }

    pub(super) fn normal_form(&self, p: Poly, left: &mut usize) -> Result<Poly> {
        let (rest, _, _) = self.divide_with_sugar(p, 0, left)?;
        Ok(rest)
    }

    /// Reconstruct exact polynomial multipliers `w_k` such that `p == sum_k w_k * rows[k]`,
    /// or `Ok(None)` if `p` is not in the ideal.
    pub(super) fn multipliers(
        &self,
        p: &Poly,
        left: &mut usize,
    ) -> Result<Option<BTreeMap<usize, Poly>>> {
        let (rest, mut open, _) = self.divide_with_sugar(p.clone(), p.degree(), left)?;
        if !rest.is_zero() {
            return Ok(None);
        }
        let mut out = BTreeMap::<usize, Poly>::new();
        while let Some((i, w)) = open.pop_last() {
            let r = &self.rules[i];
            let w = w.scaled(&r.scale);
            check_poly_limits(&w)?;
            for (&j, u) in &r.used {
                spend(left, 1 + price(w.0.values(), u.0.values()) / 16)?;
                if w.degree() + u.degree() > DEGREE {
                    return Err(LIMIT.into());
                }
                let part = w.times(u);
                check_poly_limits(&part)?;
                let entry = open.entry(j).or_default();
                entry.combine(&part, &-Q::one());
                check_poly_limits(entry)?;
            }
            match r.source {
                Source::Row(k) => {
                    let entry = out.entry(k).or_default();
                    entry.combine(&w, &Q::one());
                    check_poly_limits(entry)?;
                }
                Source::Pair(ii, a, jj, bm) => {
                    let e1 = open.entry(ii).or_default();
                    e1.shifted(&w, a, &Q::one());
                    check_poly_limits(e1)?;
                    let e2 = open.entry(jj).or_default();
                    e2.shifted(&w, bm, &-Q::one());
                    check_poly_limits(e2)?;
                }
            }
        }
        out.retain(|_, w| !w.is_zero());
        Ok(Some(out))
    }

    /// Finite standard monomial basis of Q[x_0, ..., x_{n-1}] / I, if the ideal is
    /// zero-dimensional and its dimension is at most `MAX_QUOTIENT_DIM`.
    pub(super) fn quotient_basis(&self) -> Option<Vec<Monomial>> {
        if self.has_one() {
            return Some(vec![]);
        }
        // Zero-dimensional iff every variable has a pure power among active leads.
        for v in 0..self.n {
            let has_pure = self.active.iter().any(|&i| {
                let mut pw = self.rules[i].lead.powers();
                matches!(pw.next(), Some((var, d)) if var == v && d > 0) && pw.next().is_none()
            });
            if !has_pure {
                return None;
            }
        }
        let mut basis = vec![Monomial::ONE];
        let mut seen = BTreeSet::from([Monomial::ONE]);
        let mut idx = 0;
        while idx < basis.len() {
            let m = basis[idx];
            idx += 1;
            for v in 0..self.n {
                let next = m.times(Monomial::power(v, 1));
                if self.find_rule(next).is_none() && seen.insert(next) {
                    basis.push(next);
                    if basis.len() > MAX_QUOTIENT_DIM {
                        return None;
                    }
                }
            }
        }
        basis.sort();
        Some(basis)
    }

    /// Multiplication matrix M_f on the quotient basis `basis`:
    /// column `j` holds the coordinates of `NF(f * basis[j])` in `basis`.
    pub(super) fn mul_matrix(
        &self,
        basis: &[Monomial],
        f: &Poly,
        left: &mut usize,
    ) -> Result<Vec<Vec<Q>>> {
        let d = basis.len();
        let pos: BTreeMap<Monomial, usize> =
            basis.iter().enumerate().map(|(i, &m)| (m, i)).collect();
        let mut mat = vec![vec![Q::zero(); d]; d];
        for (j, &b) in basis.iter().enumerate() {
            let mut prod = Poly::default();
            prod.shifted(f, b, &Q::one());
            let nf = self.normal_form(prod, left)?;
            for (m, c) in nf.0 {
                let i = *pos.get(&m).ok_or(LIMIT)?;
                mat[i][j] = c;
            }
        }
        Ok(mat)
    }
}

// =========================================================================
// Exact univariate polynomial and linear algebra helpers over Q
// =========================================================================

fn uni_trim(p: &mut Vec<Q>) {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
}

fn uni_monic(mut p: Vec<Q>) -> Vec<Q> {
    uni_trim(&mut p);
    if let Some(lc) = p.last().cloned() {
        for c in &mut p {
            *c /= &lc;
        }
    }
    p
}

fn uni_add(a: &[Q], b: &[Q]) -> Vec<Q> {
    let n = a.len().max(b.len());
    let mut out = vec![Q::zero(); n];
    for (i, c) in a.iter().enumerate() {
        out[i] += c;
    }
    for (i, c) in b.iter().enumerate() {
        out[i] += c;
    }
    uni_trim(&mut out);
    out
}

fn uni_sub(a: &[Q], b: &[Q]) -> Vec<Q> {
    let n = a.len().max(b.len());
    let mut out = vec![Q::zero(); n];
    for (i, c) in a.iter().enumerate() {
        out[i] += c;
    }
    for (i, c) in b.iter().enumerate() {
        out[i] -= c;
    }
    uni_trim(&mut out);
    out
}

fn uni_mul(a: &[Q], b: &[Q], left: &mut usize) -> Result<Vec<Q>> {
    if a.is_empty() || b.is_empty() {
        return Ok(vec![]);
    }
    spend(left, 1 + (a.len() * b.len()) / 8)?;
    let mut out = vec![Q::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        if x.is_zero() {
            continue;
        }
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    uni_trim(&mut out);
    Ok(out)
}

fn uni_divmod(a: &[Q], b: &[Q], left: &mut usize) -> Result<(Vec<Q>, Vec<Q>)> {
    let mut r = a.to_vec();
    uni_trim(&mut r);
    if b.is_empty() {
        return Err(LIMIT.into());
    }
    let lb = b.last().unwrap();
    if r.len() < b.len() {
        return Ok((vec![], r));
    }
    let mut q = vec![Q::zero(); r.len() - b.len() + 1];
    while r.len() >= b.len() {
        spend(left, 1 + b.len() / 4)?;
        let s = r.len() - b.len();
        let c = r.last().unwrap() / lb;
        q[s] = c.clone();
        for (i, bc) in b.iter().enumerate() {
            r[s + i] -= &c * bc;
        }
        uni_trim(&mut r);
    }
    uni_trim(&mut q);
    Ok((q, r))
}

fn uni_rem(a: &[Q], b: &[Q], left: &mut usize) -> Result<Vec<Q>> {
    Ok(uni_divmod(a, b, left)?.1)
}

fn uni_gcd(mut a: Vec<Q>, mut b: Vec<Q>, left: &mut usize) -> Result<Vec<Q>> {
    uni_trim(&mut a);
    uni_trim(&mut b);
    if a.is_empty() {
        return Ok(uni_monic(b));
    }
    if b.is_empty() {
        return Ok(uni_monic(a));
    }
    let to_z = |p: &[Q]| -> Vec<Int> {
        let den = p.iter().fold(Int::one(), |acc, c| acc.lcm(c.denom()));
        p.iter().map(|c| (c * &den).to_integer()).collect()
    };
    let g = super::factor::gcd_univariate(&to_z(&a), &to_z(&b), left)?;
    Ok(uni_monic(g.into_iter().map(Q::from_integer).collect()))
}

fn uni_deriv(a: &[Q]) -> Vec<Q> {
    let mut out: Vec<Q> = a
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| c * Q::from_integer(Int::from(i)))
        .collect();
    uni_trim(&mut out);
    out
}

fn uni_sqfree(a: &[Q], left: &mut usize) -> Result<Vec<Q>> {
    let a = uni_monic(a.to_vec());
    if a.len() <= 2 {
        return Ok(a);
    }
    let g = uni_gcd(a.clone(), uni_deriv(&a), left)?;
    let (q, r) = uni_divmod(&a, &g, left)?;
    if !r.is_empty() {
        return Err(LIMIT.into());
    }
    Ok(uni_monic(q))
}

fn uni_integral(a: &[Q]) -> questions::Poly {
    let d = a.iter().fold(Int::one(), |acc, q| acc.lcm(q.denom()));
    let ints: Vec<Int> = a.iter().map(|q| (q * &d).to_integer()).collect();
    questions::primitive(ints)
}

fn mat_mul(a: &[Vec<Q>], b: &[Vec<Q>], left: &mut usize) -> Result<Vec<Vec<Q>>> {
    let d = a.len();
    spend(left, 1 + d * d * d / 16)?;
    let mut out = vec![vec![Q::zero(); d]; d];
    for i in 0..d {
        for k in 0..d {
            if a[i][k].is_zero() {
                continue;
            }
            for j in 0..d {
                if !b[k][j].is_zero() {
                    out[i][j] += &a[i][k] * &b[k][j];
                }
            }
        }
    }
    Ok(out)
}

fn mat_trace(a: &[Vec<Q>]) -> Q {
    a.iter().enumerate().map(|(i, r)| r[i].clone()).sum()
}

/// Direct O(d^2) trace `tr(A * B) = sum_{i,j} A[i][j] * B[j][i]` without
/// materializing the O(d^3) matrix product.
fn mat_mul_trace(a: &[Vec<Q>], b: &[Vec<Q>], left: &mut usize) -> Result<Q> {
    let d = a.len();
    spend(left, 1 + d * d / 8)?;
    let mut sum = Q::zero();
    for i in 0..d {
        for j in 0..d {
            if !a[i][j].is_zero() && !b[j][i].is_zero() {
                sum += &a[i][j] * &b[j][i];
            }
        }
    }
    Ok(sum)
}

// =========================================================================
// 61-bit Modular Hessenberg Characteristic Polynomial & CRT Exact Lifting
// =========================================================================

/// Verified 61-bit primes near 2^61 for deterministic CRT characteristic
/// polynomials and modular separating-form / Krylov pre-filtering.
const CHAR_PRIMES: &[u64] = &[
    2_305_843_009_213_693_951, // 2^61 - 1 (Mersenne)
    2_305_843_009_213_693_921, // 2^61 - 31
    2_305_843_009_213_693_907, // 2^61 - 45
    2_305_843_009_213_693_723, // 2^61 - 229
    2_305_843_009_213_693_693, // 2^61 - 259
    2_305_843_009_213_693_669, // 2^61 - 283
    2_305_843_009_213_693_613, // 2^61 - 339
    2_305_843_009_213_693_561, // 2^61 - 391
    2_305_843_009_213_693_549, // 2^61 - 403
    2_305_843_009_213_693_487, // 2^61 - 465
    2_305_843_009_213_693_421, // 2^61 - 531
    2_305_843_009_213_693_373, // 2^61 - 579
    2_305_843_009_213_693_277, // 2^61 - 675
    2_305_843_009_213_693_193, // 2^61 - 759
    2_305_843_009_213_693_153, // 2^61 - 799
    2_305_843_009_213_693_133, // 2^61 - 819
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
        if exp & 1 == 1 {
            acc = fp_mul(acc, base, p);
        }
        base = fp_mul(base, base, p);
        exp >>= 1;
    }
    acc
}

#[inline]
fn fp_inv(a: u64, p: u64) -> u64 {
    fp_pow(a, p - 2, p)
}

fn int_mod_p(v: &Int, p: u64) -> u64 {
    use num_traits::ToPrimitive;
    v.mod_floor(&Int::from(p)).to_u64().unwrap()
}

/// O(d^3) upper-Hessenberg characteristic polynomial `det(T*I - H) mod p` on a
/// contiguous row-major `d x d` flat buffer (eliminating `Vec<Vec<u64>>` indirection).
fn hessenberg_charpoly_mod_p(h: &mut [u64], d: usize, p: u64) -> Vec<u64> {
    if d == 0 {
        return vec![1];
    }
    // Similarity reduction to upper Hessenberg form in O(d^3).
    for m in 1..d {
        let Some(i) = (m..d).find(|&r| h[r * d + (m - 1)] != 0) else {
            continue;
        };
        if i != m {
            for c in 0..d {
                h.swap(m * d + c, i * d + c);
            }
            for r in 0..d {
                h.swap(r * d + m, r * d + i);
            }
        }
        let inv_piv = fp_inv(h[m * d + (m - 1)], p);
        for r in (m + 1)..d {
            let entry = h[r * d + (m - 1)];
            if entry == 0 {
                continue;
            }
            let u = fp_mul(entry, inv_piv, p);
            h[r * d + (m - 1)] = 0;
            for c in m..d {
                let sub = fp_mul(u, h[m * d + c], p);
                h[r * d + c] = fp_sub(h[r * d + c], sub, p);
            }
            for row in 0..d {
                let add = fp_mul(u, h[row * d + r], p);
                h[row * d + m] = fp_add(h[row * d + m], add, p);
            }
        }
    }
    // Recurrence for characteristic polynomial of upper Hessenberg matrix in O(d^3).
    let mut polys: Vec<Vec<u64>> = Vec::with_capacity(d + 1);
    polys.push(vec![1]);
    for k in 1..=d {
        let prev = &polys[k - 1];
        let diag = h[(k - 1) * d + (k - 1)];
        let mut cur = vec![0u64; k + 1];
        for (i, &c) in prev.iter().enumerate() {
            cur[i + 1] = fp_add(cur[i + 1], c, p);
            cur[i] = fp_sub(cur[i], fp_mul(diag, c, p), p);
        }
        let mut prod = 1u64;
        for i in (0..(k - 1)).rev() {
            prod = fp_mul(prod, h[(i + 1) * d + i], p);
            if prod == 0 {
                break;
            }
            let coeff = fp_mul(prod, h[i * d + (k - 1)], p);
            if coeff == 0 {
                continue;
            }
            for (deg, &c) in polys[i].iter().enumerate() {
                cur[deg] = fp_sub(cur[deg], fp_mul(coeff, c, p), p);
            }
        }
        polys.push(cur);
    }
    polys.pop().unwrap()
}

fn fp_poly_trim(a: &mut Vec<u64>) {
    while a.last().copied() == Some(0) {
        a.pop();
    }
}

fn fp_poly_gcd(mut a: Vec<u64>, mut b: Vec<u64>, p: u64) -> Vec<u64> {
    fp_poly_trim(&mut a);
    fp_poly_trim(&mut b);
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
            fp_poly_trim(&mut a);
        }
        std::mem::swap(&mut a, &mut b);
    }
    if let Some(&lc) = a.last() {
        let inv = fp_inv(lc, p);
        for c in &mut a {
            *c = fp_mul(*c, inv, p);
        }
    }
    a
}

fn fp_poly_sqfree_deg(chi: &[u64], p: u64) -> usize {
    if chi.len() <= 2 {
        return chi.len().saturating_sub(1);
    }
    let mut deriv: Vec<u64> = chi
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, &c)| fp_mul(c, i as u64 % p, p))
        .collect();
    fp_poly_trim(&mut deriv);
    let g = fp_poly_gcd(chi.to_vec(), deriv, p);
    chi.len().saturating_sub(g.len())
}

/// Exact characteristic polynomial det(T*I - A) over Q in O(d^3) via
/// 61-bit Hessenberg reduction + explicit Hadamard-bound CRT lifting
/// (with exact Faddeev-LeVerrier fallback only for extreme bit-lengths).
fn charpoly(a: &[Vec<Q>], left: &mut usize) -> Result<Vec<Q>> {
    let d = a.len();
    if d == 0 {
        return Ok(vec![Q::one()]);
    }
    let den = a
        .iter()
        .flatten()
        .fold(Int::one(), |acc, q| acc.lcm(q.denom()));
    let b_int: Vec<Vec<Int>> = a
        .iter()
        .map(|row| row.iter().map(|q| (q * &den).to_integer()).collect())
        .collect();
    // Explicit Hadamard bound on coefficients of det(T*I - D*A) in Z[T]:
    // every k x k principal minor is bounded by R^k where R = ceil(max_i ||row_i||_2),
    // so |c_{d-k}| <= C(d, k) * R^k <= (1 + R)^d.
    let mut max_row_sq = Int::zero();
    for row in &b_int {
        let sq: Int = row.iter().map(|v| v * v).sum();
        if sq > max_row_sq {
            max_row_sq = sq;
        }
    }
    let r_hi = num_integer::Roots::sqrt(&max_row_sq) + Int::one();
    let hadamard_bits = (r_hi.bits() + 1).saturating_mul(d as u64) + (d as u64) + 8;
    let need_primes = hadamard_bits.div_ceil(60) as usize;
    if need_primes <= CHAR_PRIMES.len() {
        let mut modulus = Int::one();
        let mut acc = vec![Int::zero(); d + 1];
        let mut h_buf = vec![0u64; d * d];
        for &p in &CHAR_PRIMES[..need_primes] {
            spend(left, 1 + d * d * d / 64)?;
            for (i, row) in b_int.iter().enumerate() {
                for (j, v) in row.iter().enumerate() {
                    h_buf[i * d + j] = int_mod_p(v, p);
                }
            }
            let cp = hessenberg_charpoly_mod_p(&mut h_buf, d, p);
            if modulus.is_one() {
                for (slot, &v) in acc.iter_mut().zip(&cp) {
                    *slot = Int::from(v);
                }
                modulus = Int::from(p);
            } else {
                let m_mod_p = int_mod_p(&modulus, p);
                let inv_m = fp_inv(m_mod_p, p);
                for (slot, &v) in acc.iter_mut().zip(&cp) {
                    let s_mod_p = int_mod_p(slot, p);
                    let diff = fp_sub(v, s_mod_p, p);
                    let k = fp_mul(diff, inv_m, p);
                    *slot += &modulus * Int::from(k);
                }
                modulus *= Int::from(p);
            }
        }
        let half = &modulus >> 1;
        let mut cs = Vec::with_capacity(d + 1);
        let mut den_pow = Int::one();
        // Scale back: chi_A[k] = chi_B[k] / D^{d - k}
        let mut den_pows = Vec::with_capacity(d + 1);
        for _ in 0..=d {
            den_pows.push(den_pow.clone());
            den_pow *= &den;
        }
        for (k, v) in acc.into_iter().enumerate() {
            let signed = if v > half { v - &modulus } else { v };
            cs.push(Q::new(signed, den_pows[d - k].clone()));
        }
        return Ok(cs);
    }
    // Fallback for huge coefficient bit-lengths (> 960 bits): exact Faddeev-LeVerrier.
    let mut b: Vec<Vec<Q>> = (0..d)
        .map(|i| {
            (0..d)
                .map(|j| if i == j { Q::one() } else { Q::zero() })
                .collect()
        })
        .collect();
    let mut cs = vec![Q::zero(); d + 1];
    cs[d] = Q::one();
    for k in 1..=d {
        let m = mat_mul(a, &b, left)?;
        let c = -mat_trace(&m) / Q::from_integer(Int::from(k));
        cs[d - k] = c.clone();
        b = m;
        for (i, row) in b.iter_mut().enumerate() {
            row[i] += &c;
        }
    }
    Ok(cs)
}

/// Exact minimal polynomial of M applied to the basis vector e_0 (= 1 in Q[x]/I).
/// Uses O(d^3) modular Krylov rank detection over F_p (p = 2^61 - 1) to jump
/// directly to the minimal degree k*, followed by one exact rational nullspace solve.
fn minpoly_of_one(m: &[Vec<Q>], basis: &[Monomial], left: &mut usize) -> Result<Vec<Q>> {
    let d = m.len();
    let one_idx = basis
        .iter()
        .position(|&b| b == Monomial::ONE)
        .ok_or(LIMIT)?;
    // Modular Krylov prediction of minimal degree k* in O(d^3) machine ops.
    let p = CHAR_PRIMES[0];
    let mut pred_k = 1usize;
    let den_all = m
        .iter()
        .flatten()
        .fold(Int::one(), |acc, q| acc.lcm(q.denom()));
    let den_mod = int_mod_p(&den_all, p);
    if den_mod != 0 {
        let inv_den = fp_inv(den_mod, p);
        let m_fp: Vec<Vec<u64>> = m
            .iter()
            .map(|row| {
                row.iter()
                    .map(|q| fp_mul(int_mod_p(&(q * &den_all).to_integer(), p), inv_den, p))
                    .collect()
            })
            .collect();
        let mut v_fp = vec![0u64; d];
        v_fp[one_idx] = 1;
        let mut pivots: Vec<(usize, Vec<u64>)> = Vec::with_capacity(d);
        for k in 0..=d {
            let mut w = v_fp.clone();
            for (pcol, prow) in &pivots {
                let f = w[*pcol];
                if f != 0 {
                    for (wj, &pj) in w.iter_mut().zip(prow) {
                        if pj != 0 {
                            *wj = fp_sub(*wj, fp_mul(f, pj, p), p);
                        }
                    }
                }
            }
            if let Some(pcol) = w.iter().position(|&x| x != 0) {
                let inv = fp_inv(w[pcol], p);
                for x in &mut w {
                    *x = fp_mul(*x, inv, p);
                }
                pivots.push((pcol, w));
                let mut nxt = vec![0u64; d];
                for i in 0..d {
                    let mut acc = 0u64;
                    for j in 0..d {
                        if m_fp[i][j] != 0 && v_fp[j] != 0 {
                            acc = fp_add(acc, fp_mul(m_fp[i][j], v_fp[j], p), p);
                        }
                    }
                    nxt[i] = acc;
                }
                v_fp = nxt;
            } else {
                pred_k = k.max(1);
                break;
            }
        }
    }
    let mut v = vec![Q::zero(); d];
    v[one_idx] = Q::one();
    let mut vecs = vec![v];
    // Generate Krylov iterates up to `pred_k` before calling exact nullspace once.
    for k in 1..=d {
        spend(left, 1 + d * d / 8)?;
        let prev = vecs.last().unwrap();
        let mut next = vec![Q::zero(); d];
        for i in 0..d {
            for j in 0..d {
                if !m[i][j].is_zero() && !prev[j].is_zero() {
                    next[i] += &m[i][j] * &prev[j];
                }
            }
        }
        if k >= pred_k {
            let rows: Vec<Vec<Q>> = (0..d)
                .map(|r| {
                    vecs.iter()
                        .map(|u| u[r].clone())
                        .chain(std::iter::once(next[r].clone()))
                        .collect()
                })
                .collect();
            let kern = crate::linear::nullspace(&rows)?;
            if let Some(rel) = kern.basis.first() {
                if !rel[k].is_zero() {
                    let lc = rel[k].clone();
                    let poly: Vec<Q> = rel.iter().map(|c| c / &lc).collect();
                    return Ok(poly);
                }
            }
        }
        vecs.push(next);
    }
    Err(LIMIT.into())
}

// =========================================================================
// Rouillier's Rational Univariate Representation (RUR) + Certified Replay
// =========================================================================

/// One independent connected component of a decoupled zero-dimensional system.
#[derive(Clone, Debug, Default, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct RurComponent {
    /// Sorted original variable indices belonging to this component.
    pub vars: Vec<usize>,
    /// Sorted original equation indices belonging to this component.
    pub rows: Vec<usize>,
    /// Standalone RUR certificate on the restricted subsystem.
    pub rur: RurProof,
}

/// Standalone, independently checkable Rational Univariate Representation
/// certificate for a zero-dimensional multivariate polynomial system.
#[derive(Clone, Debug, Default, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct RurProof {
    /// Coefficients of the separating linear form u = sum u[k] * x_k.
    pub u: Vec<i64>,
    /// Annihilating polynomial chi(T) of u on Q[x]/I (ascending rational coeffs).
    pub chi: Vec<String>,
    /// Squarefree part f(T) of chi(T) (ascending rational coeffs).
    pub f: Vec<String>,
    /// Denominator polynomial g_1(T) with gcd(g_1, f) = 1.
    pub g1: Vec<String>,
    /// Numerator polynomials g_{x_k}(T) giving x_k = g_{x_k}(T) / g_1(T).
    pub gxs: Vec<Vec<String>>,
    /// Polynomial cofactors proving chi(u(x)) = sum_i h_i(x) * p_i(x).
    pub chi_cofactors: Vec<Sparse>,
    /// Exponents e_k >= 1 such that (g_1(u) * x_k - g_{x_k}(u))^{e_k} in I.
    pub coord_powers: Vec<usize>,
    /// Polynomial cofactors proving (g_1(u) * x_k - g_{x_k}(u))^{e_k} = sum_i h_{k,i} * p_i.
    pub coord_cofactors: Vec<Vec<Sparse>>,
    /// Connected-component decomposition for decoupled multivariate systems.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub components: Vec<RurComponent>,
}

/// Evaluate a univariate polynomial `p(T)` at a multivariate `Poly` `arg`.
fn eval_uni_at_poly(uni: &[Q], arg: &Poly, left: &mut usize) -> Result<Poly> {
    let mut out = Poly::default();
    for c in uni.iter().rev() {
        if !out.is_zero() {
            out = out.product(arg, left)?;
        }
        if !c.is_zero() {
            out.add(Monomial::ONE, c.clone());
        }
        check_poly_limits(&out)?;
    }
    Ok(out)
}

/// Check that a multivariate polynomial `p(x_0, ..., x_{n-1})` vanishes modulo
/// `f(T)` after substituting `x_k = gxs[k](T) / g1(T)`.
fn poly_vanishes_on_rur(
    poly: &Poly,
    f: &[Q],
    g1: &[Q],
    gxs: &[Vec<Q>],
    left: &mut usize,
) -> Result<bool> {
    let max_deg = poly.degree() as usize;
    let mut g1_pows = vec![vec![Q::one()]];
    for _ in 0..max_deg {
        let next = uni_rem(&uni_mul(g1_pows.last().unwrap(), g1, left)?, f, left)?;
        g1_pows.push(next);
    }
    let mut acc: Vec<Q> = vec![];
    for (m, c) in &poly.0 {
        let mut term = vec![c.clone()];
        let deg = m.degree() as usize;
        for (var, exp) in m.powers() {
            for _ in 0..exp {
                term = uni_rem(&uni_mul(&term, &gxs[var], left)?, f, left)?;
            }
        }
        let pad = max_deg - deg;
        if pad > 0 {
            term = uni_rem(&uni_mul(&term, &g1_pows[pad], left)?, f, left)?;
        }
        acc = uni_add(&acc, &term);
    }
    let rem = uni_rem(&acc, f, left)?;
    Ok(rem.is_empty())
}

fn sparse_wire_nodes(s: &Sparse) -> usize {
    s.iter()
        .map(|(exps, c)| 3 + exps.len() + c.len() / 64)
        .sum()
}

fn poly_to_sparse_checked(p: &Poly, n: usize) -> Option<Sparse> {
    if check_poly_limits(p).is_err() {
        return None;
    }
    Some(poly_to_sparse(p, n))
}

fn poly_to_sparse(p: &Poly, n: usize) -> Sparse {
    let mut map: BTreeMap<Vec<usize>, Q> = BTreeMap::new();
    for (m, c) in &p.0 {
        let mut exps = vec![0usize; n];
        for (i, k) in m.powers() {
            exps[i] = k as usize;
        }
        map.insert(exps, c.clone());
    }
    map.into_iter().map(|(e, c)| (e, c.to_string())).collect()
}

fn sparse_to_poly(s: &Sparse, n: usize) -> Result<Poly> {
    if s.len() > MAX_TERMS {
        return Err(LIMIT.into());
    }
    let mut p = Poly::default();
    for (exps, c_str) in s {
        if exps.len() != n {
            return Err("invalid grobner cofactor".into());
        }
        let mut m = Monomial::ONE;
        let mut deg = 0u32;
        for (i, &k) in exps.iter().enumerate() {
            let k32 = u32::try_from(k).map_err(|_| LIMIT)?;
            deg = deg.saturating_add(k32);
            if deg > DEGREE {
                return Err(LIMIT.into());
            }
            if k32 > 0 {
                m = m.times(Monomial::power(i, k32));
            }
        }
        p.add(m, number(c_str)?);
    }
    check_poly_limits(&p)?;
    Ok(p)
}

fn problem_rows_as_polys(p: &Problem) -> Result<Vec<Poly>> {
    let n = p.vars.len();
    if n == 0 || n > WIDTH {
        return Err(LIMIT.into());
    }
    let mut out = Vec::with_capacity(p.rows.len());
    for (terms, den) in &p.rows {
        let mut poly = Poly::default();
        for (exps, c) in terms {
            let mut m = Monomial::ONE;
            let mut deg = 0u32;
            for (i, &k) in exps.iter().enumerate() {
                let k32 = u32::try_from(k).map_err(|_| LIMIT)?;
                deg = deg.saturating_add(k32);
                if deg > DEGREE {
                    return Err(LIMIT.into());
                }
                if k32 > 0 {
                    m = m.times(Monomial::power(i, k32));
                }
            }
            poly.add(m, Q::new(c.clone(), den.clone()));
        }
        check_poly_limits(&poly)?;
        out.push(poly);
    }
    Ok(out)
}

/// Rouillier's trace formula for a candidate linear form `u`.
fn build_rur(
    basis: &Basis,
    qbasis: &[Monomial],
    m_vars: &[Vec<Vec<Q>>],
    u_coeffs: &[i64],
    left: &mut usize,
) -> Result<Option<RurProof>> {
    let n = basis.n;
    let d_dim = qbasis.len();
    let mut mu = vec![vec![Q::zero(); d_dim]; d_dim];
    for (k, &ck) in u_coeffs.iter().enumerate() {
        if ck == 0 {
            continue;
        }
        let qk = Q::from_integer(Int::from(ck));
        for i in 0..d_dim {
            for j in 0..d_dim {
                if !m_vars[k][i][j].is_zero() {
                    mu[i][j] += &qk * &m_vars[k][i][j];
                }
            }
        }
    }
    let chi = charpoly(&mu, left)?;
    let f = uni_sqfree(&chi, left)?;
    let deg_f = f.len().saturating_sub(1);
    if deg_f == 0 {
        return Ok(None);
    }
    // Powers I, Mu, ..., Mu^{deg_f - 1} using sparse rows of Mu.
    let mu_sparse: Vec<Vec<(usize, Q)>> = mu
        .iter()
        .map(|row| {
            row.iter()
                .enumerate()
                .filter(|(_, c)| !c.is_zero())
                .map(|(j, c)| (j, c.clone()))
                .collect()
        })
        .collect();
    let eye: Vec<Vec<Q>> = (0..d_dim)
        .map(|i| {
            (0..d_dim)
                .map(|j| if i == j { Q::one() } else { Q::zero() })
                .collect()
        })
        .collect();
    let mut powers = vec![eye.clone()];
    for _ in 1..deg_f {
        spend(left, 1 + d_dim * d_dim * d_dim / 16)?;
        let prev = powers.last().unwrap();
        let mut next = vec![vec![Q::zero(); d_dim]; d_dim];
        for i in 0..d_dim {
            for k in 0..d_dim {
                if prev[i][k].is_zero() {
                    continue;
                }
                let pik = &prev[i][k];
                for (j, bkj) in &mu_sparse[k] {
                    next[i][*j] += pik * bkj;
                }
            }
        }
        powers.push(next);
    }
    let trace_poly = |mv: &[Vec<Q>], left: &mut usize| -> Result<Vec<Q>> {
        let mut traces = Vec::with_capacity(deg_f);
        for p in &powers {
            traces.push(mat_mul_trace(mv, p, left)?);
        }
        let mut out = vec![Q::zero(); deg_f];
        for r in 0..deg_f {
            let mut s = Q::zero();
            for m in 0..(deg_f - r) {
                s += &f[r + 1 + m] * &traces[m];
            }
            out[r] = s;
        }
        uni_trim(&mut out);
        Ok(out)
    };
    let g1 = trace_poly(&eye, left)?;
    if uni_gcd(g1.clone(), f.clone(), left)?.len() != 1 {
        return Ok(None);
    }
    let mut gxs = Vec::with_capacity(n);
    for mv in m_vars {
        gxs.push(trace_poly(mv, left)?);
    }
    // Check u(gxs) == T * g1 (mod f)
    let mut ug: Vec<Q> = vec![];
    for (k, &ck) in u_coeffs.iter().enumerate() {
        if ck == 0 {
            continue;
        }
        let qk = Q::from_integer(Int::from(ck));
        let scaled: Vec<Q> = gxs[k].iter().map(|c| c * &qk).collect();
        ug = uni_add(&ug, &scaled);
    }
    let mut tg1 = vec![Q::zero()];
    tg1.extend(g1.iter().cloned());
    if !uni_rem(&uni_sub(&ug, &tg1), &f, left)?.is_empty() {
        return Ok(None);
    }
    // Check all original equations vanish on the RUR parametrization mod f.
    for row in &basis.rows {
        if !poly_vanishes_on_rur(row, &f, &g1, &gxs, left)? {
            return Ok(None);
        }
    }
    // Build u_poly = sum u_coeffs[k] * x_k.
    let mut u_poly = Poly::default();
    for (k, &ck) in u_coeffs.iter().enumerate() {
        if ck != 0 {
            u_poly.add(Monomial::power(k, 1), Q::from_integer(Int::from(ck)));
        }
    }
    // Certify completeness: chi(u(x)) in I, with exact cofactors.
    let chi_at_u = eval_uni_at_poly(&chi, &u_poly, left)?;
    let Some(chi_mults) = basis.multipliers(&chi_at_u, left)? else {
        return Ok(None);
    };
    let mut chi_cofactors = vec![Vec::new(); basis.rows.len()];
    let mut wire_nodes = 256usize;
    for (idx, w) in chi_mults {
        let Some(sp) = poly_to_sparse_checked(&w, n) else {
            return Ok(None);
        };
        wire_nodes += sparse_wire_nodes(&sp);
        if wire_nodes > 48_000 {
            return Ok(None);
        }
        chi_cofactors[idx] = sp;
    }
    // Certify separation: for each variable k, (g1(u)*x_k - g_{x_k}(u))^{e_k} in I.
    let g1_u = eval_uni_at_poly(&g1, &u_poly, left)?;
    let mut coord_powers = Vec::with_capacity(n);
    let mut coord_cofactors = Vec::with_capacity(n);
    for (k, gxk) in gxs.iter().enumerate() {
        let gxk_u = eval_uni_at_poly(gxk, &u_poly, left)?;
        let mut rel = g1_u.product(&Poly::unknown(k), left)?;
        rel.combine(&gxk_u, &-Q::one());
        check_poly_limits(&rel)?;
        let mut pow_poly = rel.clone();
        let mut found = None;
        for e in 1..=d_dim.min(4) {
            if let Some(mults) = basis.multipliers(&pow_poly, left)? {
                let mut cofs = vec![Vec::new(); basis.rows.len()];
                let mut ok = true;
                let mut add_nodes = 0usize;
                for (idx, w) in mults {
                    let Some(sp) = poly_to_sparse_checked(&w, n) else {
                        ok = false;
                        break;
                    };
                    add_nodes += sparse_wire_nodes(&sp);
                    if wire_nodes + add_nodes > 48_000 {
                        ok = false;
                        break;
                    }
                    cofs[idx] = sp;
                }
                if ok {
                    wire_nodes += add_nodes;
                    found = Some((e, cofs));
                    break;
                }
            }
            if e < d_dim.min(4) {
                pow_poly = pow_poly.product(&rel, left)?;
            }
        }
        let Some((e, cofs)) = found else {
            return Ok(None);
        };
        coord_powers.push(e);
        coord_cofactors.push(cofs);
    }
    Ok(Some(RurProof {
        u: u_coeffs.to_vec(),
        chi: chi.iter().map(ToString::to_string).collect(),
        f: f.iter().map(ToString::to_string).collect(),
        g1: g1.iter().map(ToString::to_string).collect(),
        gxs: gxs
            .iter()
            .map(|p| p.iter().map(ToString::to_string).collect())
            .collect(),
        chi_cofactors,
        coord_powers,
        coord_cofactors,
        components: vec![],
    }))
}

/// Try candidate separating linear forms until one yields a certified RUR.
fn find_rur(basis: &Basis, qbasis: &[Monomial], left: &mut usize) -> Result<Option<RurProof>> {
    let n = basis.n;
    let mut m_vars = Vec::with_capacity(n);
    for v in 0..n {
        m_vars.push(basis.mul_matrix(qbasis, &Poly::unknown(v), left)?);
    }
    let mut forms: Vec<Vec<i64>> = Vec::new();
    for v in 0..n {
        let mut u = vec![0i64; n];
        u[v] = 1;
        forms.push(u);
    }
    // Pairwise sums & weighted sums
    for i in 0..n {
        for j in (i + 1)..n {
            for w in [1i64, -1, 2, -2, 3] {
                let mut u = vec![0i64; n];
                u[i] = 1;
                u[j] = w;
                forms.push(u);
            }
        }
    }
    // Generic linear forms across all variables
    for seed in 1i64..=12 {
        let mut u = Vec::with_capacity(n);
        let mut p = 1i64;
        for _ in 0..n {
            u.push(p);
            p = p.saturating_mul(seed).clamp(-17, 17);
        }
        forms.push(u);
    }
    // Pre-screen candidate linear forms modulo p = 2^61 - 1 via O(d^3) Hessenberg
    // squarefree degree so we try separating forms first and skip non-separating
    // forms without paying exact rational RUR + cofactor lifting.
    let p = CHAR_PRIMES[0];
    let d_dim = qbasis.len();
    let den_all = m_vars
        .iter()
        .flatten()
        .flatten()
        .fold(Int::one(), |acc, q| acc.lcm(q.denom()));
    let den_mod = int_mod_p(&den_all, p);
    if den_mod != 0 && d_dim > 1 {
        let inv_den = fp_inv(den_mod, p);
        let m_fp: Vec<Vec<u64>> = m_vars
            .iter()
            .map(|mat| {
                let mut flat = vec![0u64; d_dim * d_dim];
                for (i, row) in mat.iter().enumerate() {
                    for (j, q) in row.iter().enumerate() {
                        if !q.is_zero() {
                            flat[i * d_dim + j] =
                                fp_mul(int_mod_p(&(q * &den_all).to_integer(), p), inv_den, p);
                        }
                    }
                }
                flat
            })
            .collect();
        let mut mu_fp = vec![0u64; d_dim * d_dim];
        let mut scored: Vec<(usize, usize, Vec<i64>)> = Vec::with_capacity(forms.len());
        for (idx, u) in forms.into_iter().enumerate() {
            mu_fp.fill(0);
            for (k, &ck) in u.iter().enumerate() {
                if ck == 0 {
                    continue;
                }
                let c_mod = if ck >= 0 {
                    (ck as u64) % p
                } else {
                    p - (ck.unsigned_abs() % p)
                };
                for (dst, &mv) in mu_fp.iter_mut().zip(&m_fp[k]) {
                    if mv != 0 {
                        *dst = fp_add(*dst, fp_mul(c_mod, mv, p), p);
                    }
                }
            }
            let chi_fp = hessenberg_charpoly_mod_p(&mut mu_fp, d_dim, p);
            let sf_deg = fp_poly_sqfree_deg(&chi_fp, p);
            // Early exit on first separating form achieving maximal degree d_dim
            // (preserving exact simple-form priority without screening the rest).
            if sf_deg == d_dim {
                match build_rur(basis, qbasis, &m_vars, &u, left) {
                    Ok(Some(rur)) => return Ok(Some(rur)),
                    Ok(None) => continue,
                    Err(e) if e == "budget exhausted" => return Err(e),
                    Err(_) => continue,
                }
            }
            scored.push((sf_deg, idx, u));
        }
        // Try remaining forms achieving highest modular squarefree degree first.
        scored.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        for (_, _, u) in scored {
            match build_rur(basis, qbasis, &m_vars, &u, left) {
                Ok(Some(rur)) => return Ok(Some(rur)),
                Ok(None) => {}
                Err(e) if e == "budget exhausted" => return Err(e),
                Err(_) => {}
            }
        }
        return Ok(None);
    }
    for u in forms {
        match build_rur(basis, qbasis, &m_vars, &u, left) {
            Ok(Some(rur)) => return Ok(Some(rur)),
            Ok(None) => {}
            Err(e) if e == "budget exhausted" => return Err(e),
            Err(_) => {}
        }
    }
    Ok(None)
}

fn rur_eval_poly(
    poly: &Poly,
    f_q: &[Q],
    g1_q: &[Q],
    gxs_q: &[Vec<Q>],
    left: &mut usize,
) -> Result<(Vec<Q>, Vec<Q>)> {
    let max_deg = poly.degree() as usize;
    let mut g1_pows = vec![vec![Q::one()]];
    for _ in 0..max_deg {
        let next = uni_rem(&uni_mul(g1_pows.last().unwrap(), g1_q, left)?, f_q, left)?;
        g1_pows.push(next);
    }
    let mut num_q: Vec<Q> = vec![];
    for (m, c) in &poly.0 {
        let mut term = vec![c.clone()];
        for (var, exp) in m.powers() {
            for _ in 0..exp {
                term = uni_rem(&uni_mul(&term, &gxs_q[var], left)?, f_q, left)?;
            }
        }
        let pad = max_deg - m.degree() as usize;
        if pad > 0 {
            term = uni_rem(&uni_mul(&term, &g1_pows[pad], left)?, f_q, left)?;
        }
        num_q = uni_add(&num_q, &term);
    }
    Ok((num_q, g1_pows[max_deg].clone()))
}

fn quotient_from_q(num_q: &[Q], den_q: &[Q]) -> Quotient {
    let d = num_q
        .iter()
        .chain(den_q)
        .fold(Int::one(), |acc, c| acc.lcm(c.denom()));
    Quotient {
        num: real::trim(num_q.iter().map(|c| (c * &d).to_integer()).collect()),
        den: real::trim(den_q.iter().map(|c| (c * &d).to_integer()).collect()),
        divisors: vec![],
        rules: vec![],
        kind: Default::default(),
    }
}

/// Restrict `poly` to the variable subset described by `var_map[orig] = Some(local)`.
/// Returns `None` if `poly` mentions any variable outside the subset.
fn restrict_poly(poly: &Poly, var_map: &[Option<usize>]) -> Option<Poly> {
    let mut out = Poly::default();
    for (&m, c) in &poly.0 {
        let mut nm = Monomial::ONE;
        for (v, k) in m.powers() {
            let lv = (*var_map.get(v)?)?;
            nm = nm.times(Monomial::power(lv, k));
        }
        out.add(nm, c.clone());
    }
    Some(out)
}

fn lift_sparse(sp: &Sparse, vars: &[usize], total_n: usize) -> Sparse {
    sp.iter()
        .map(|(exps, c)| {
            let mut full = vec![0usize; total_n];
            for (k, &e) in exps.iter().enumerate() {
                if e != 0 {
                    full[vars[k]] = e;
                }
            }
            (full, c.clone())
        })
        .collect()
}

fn extract_guard_polys(p: &Problem) -> Result<Vec<(Poly, SignRule)>> {
    let mut out = Vec::with_capacity(p.guards.len());
    for guard in &p.guards {
        let Some((_, strict)) = guard.row() else {
            return Err("unsupported guard in RUR".into());
        };
        let sign_rule = match strict {
            Some(true) => SignRule::Positive,
            Some(false) => SignRule::Nonnegative,
            None => SignRule::Nonzero,
        };
        let (terms, den) = guard.finite();
        let mut gpoly = Poly::default();
        for (exps, c) in terms {
            let mut m = Monomial::ONE;
            for (i, &k) in exps.iter().enumerate() {
                if k > 0 {
                    m = m.times(Monomial::power(i, k as u32));
                }
            }
            gpoly.add(m, Q::new(c.clone(), den.clone()));
        }
        out.push((gpoly, sign_rule));
    }
    Ok(out)
}

fn rur_single_real_points(
    rur: &RurProof,
    n: usize,
    guards: &[(Poly, SignRule)],
    left: &mut usize,
) -> Result<Vec<Vec<Real>>> {
    if rur.is_nullstellensatz() {
        return Ok(vec![]);
    }
    let f_q: Vec<Q> = rur.f.iter().map(|s| number(s)).collect::<Result<_>>()?;
    let g1_q: Vec<Q> = rur.g1.iter().map(|s| number(s)).collect::<Result<_>>()?;
    let gxs_q: Vec<Vec<Q>> = rur
        .gxs
        .iter()
        .map(|g| g.iter().map(|s| number(s)).collect::<Result<Vec<_>>>())
        .collect::<Result<_>>()?;
    let f_int = uni_integral(&f_q);
    let quots: Vec<Quotient> = gxs_q
        .iter()
        .map(|gxk| quotient_from_q(gxk, &g1_q))
        .collect();
    let mut guard_quots = Vec::with_capacity(guards.len());
    for (gpoly, sign_rule) in guards {
        let (num_q, den_q) = rur_eval_poly(gpoly, &f_q, &g1_q, &gxs_q, left)?;
        guard_quots.push((quotient_from_q(&num_q, &den_q), *sign_rule));
    }
    let alphas = real::roots(&f_int, left)?;
    let mut known_per_guard: Vec<Vec<(questions::Poly, Vec<Real>)>> =
        vec![vec![]; guard_quots.len()];
    let mut known_per_coord: Vec<Vec<(questions::Poly, Vec<Real>)>> = vec![vec![]; n];
    let mut points: Vec<Vec<Real>> = Vec::new();
    for mut alpha in alphas {
        let mut admitted = true;
        for (g_idx, (q_guard, sign_rule)) in guard_quots.iter().enumerate() {
            let mut gval = q_guard.value(&mut alpha, &mut known_per_guard[g_idx], left)?;
            let mut zero = Real::from(Q::zero());
            let sgn = match gval.compare(&mut zero, left)? {
                Ordering::Less => -1,
                Ordering::Equal => 0,
                Ordering::Greater => 1,
            };
            let ok = match sign_rule {
                SignRule::Positive => sgn > 0,
                SignRule::Nonnegative => sgn >= 0,
                SignRule::Nonzero => sgn != 0,
                SignRule::Zero => sgn == 0,
            };
            if !ok {
                admitted = false;
                break;
            }
        }
        if !admitted {
            continue;
        }
        let mut pt = Vec::with_capacity(n);
        for k in 0..n {
            pt.push(quots[k].value(&mut alpha, &mut known_per_coord[k], left)?);
        }
        points.push(pt);
    }
    Ok(points)
}

fn sort_real_points(points: &mut [Vec<Real>], n: usize, left: &mut usize) -> Result<()> {
    for i in 1..points.len() {
        let mut j = i;
        while j > 0 {
            let (head, tail) = points.split_at_mut(j);
            let mut cmp = Ordering::Equal;
            for k in 0..n {
                cmp = head[j - 1][k].compare(&mut tail[0][k], left)?;
                if cmp != Ordering::Equal {
                    break;
                }
            }
            if cmp == Ordering::Greater {
                points.swap(j - 1, j);
                j -= 1;
            } else {
                break;
            }
        }
    }
    Ok(())
}

/// Extract all real points from a verified RUR parametrization, sorted
/// lexicographically by exact `Real::compare`.
fn rur_real_points(rur: &RurProof, p: &Problem, left: &mut usize) -> Result<Vec<Vec<Real>>> {
    let n = p.vars.len();
    let guards = extract_guard_polys(p)?;
    if rur.is_decomposed() {
        // Assign each guard to its unique containing component (if any).
        let mut var_owner = vec![usize::MAX; n];
        let mut var_local = vec![0usize; n];
        for (c_idx, comp) in rur.components.iter().enumerate() {
            for (loc, &v) in comp.vars.iter().enumerate() {
                var_owner[v] = c_idx;
                var_local[v] = loc;
            }
        }
        let mut comp_guards: Vec<Vec<(Poly, SignRule)>> = vec![vec![]; rur.components.len()];
        for (gpoly, rule) in &guards {
            let mut owner = None;
            let mut single = true;
            for m in gpoly.0.keys() {
                for (v, _) in m.powers() {
                    let c = var_owner[v];
                    if let Some(prev) = owner {
                        if prev != c {
                            single = false;
                            break;
                        }
                    } else {
                        owner = Some(c);
                    }
                }
                if !single {
                    break;
                }
            }
            if !single {
                return Err("cross-component guard unsupported in decomposed RUR".into());
            }
            if let Some(c) = owner {
                let mut vmap = vec![None; n];
                for (loc, &v) in rur.components[c].vars.iter().enumerate() {
                    vmap[v] = Some(loc);
                }
                let sub = restrict_poly(gpoly, &vmap)
                    .ok_or_else(|| "invalid guard in decomposed RUR".to_string())?;
                comp_guards[c].push((sub, *rule));
            } else {
                // Constant guard: check directly on component 0.
                comp_guards[0].push((gpoly.clone(), *rule));
            }
        }
        let mut per_comp = Vec::with_capacity(rur.components.len());
        let mut total = 1usize;
        for (c_idx, comp) in rur.components.iter().enumerate() {
            let pts =
                rur_single_real_points(&comp.rur, comp.vars.len(), &comp_guards[c_idx], left)?;
            if pts.is_empty() {
                return Ok(vec![]);
            }
            total = total.saturating_mul(pts.len());
            if total > 256 {
                return Err(LIMIT.into());
            }
            per_comp.push(pts);
        }
        // Cartesian product of component real points.
        let mut points: Vec<Vec<Real>> = vec![vec![Real::from(Q::zero()); n]];
        for (comp, cpts) in rur.components.iter().zip(&per_comp) {
            let mut next = Vec::with_capacity(points.len() * cpts.len());
            for base in &points {
                for cpt in cpts {
                    let mut combined = base.clone();
                    for (loc, &orig) in comp.vars.iter().enumerate() {
                        combined[orig] = cpt[loc].clone();
                    }
                    next.push(combined);
                }
            }
            points = next;
        }
        sort_real_points(&mut points, n, left)?;
        return Ok(points);
    }
    let mut points = rur_single_real_points(rur, n, &guards, left)?;
    sort_real_points(&mut points, n, left)?;
    Ok(points)
}

impl RurProof {
    fn is_decomposed(&self) -> bool {
        !self.components.is_empty()
    }

    fn is_nullstellensatz(&self) -> bool {
        self.components.is_empty()
            && self.f.as_slice() == ["1"]
            && self.chi.as_slice() == ["1"]
            && self.g1.as_slice() == ["1"]
            && self.gxs.is_empty()
            && self.coord_powers.is_empty()
            && self.coord_cofactors.is_empty()
    }

    fn verify_polys(&self, rows: &[Poly], n: usize, left: &mut usize) -> Result<()> {
        if self.is_decomposed() {
            if self.components.len() < 2
                || !self.u.is_empty()
                || !self.chi.is_empty()
                || !self.f.is_empty()
                || !self.g1.is_empty()
                || !self.gxs.is_empty()
                || !self.chi_cofactors.is_empty()
                || !self.coord_powers.is_empty()
                || !self.coord_cofactors.is_empty()
            {
                return Err("invalid decomposed RUR certificate".into());
            }
            let mut seen_vars = vec![false; n];
            let mut seen_rows = vec![false; rows.len()];
            for comp in &self.components {
                if comp.vars.is_empty()
                    || comp.rows.is_empty()
                    || comp.rur.is_decomposed()
                    || comp.rur.is_nullstellensatz()
                {
                    return Err("invalid RUR component".into());
                }
                let mut vmap = vec![None; n];
                for (loc, &v) in comp.vars.iter().enumerate() {
                    if v >= n || seen_vars[v] || (loc > 0 && comp.vars[loc - 1] >= v) {
                        return Err("invalid RUR component variables".into());
                    }
                    seen_vars[v] = true;
                    vmap[v] = Some(loc);
                }
                let mut sub_rows = Vec::with_capacity(comp.rows.len());
                for (k, &r) in comp.rows.iter().enumerate() {
                    if r >= rows.len() || seen_rows[r] || (k > 0 && comp.rows[k - 1] >= r) {
                        return Err("invalid RUR component equations".into());
                    }
                    seen_rows[r] = true;
                    let sub = restrict_poly(&rows[r], &vmap).ok_or_else(|| {
                        "RUR component equation leaks outside variables".to_string()
                    })?;
                    sub_rows.push(sub);
                }
                comp.rur.verify_polys(&sub_rows, comp.vars.len(), left)?;
            }
            if !seen_vars.iter().all(|&b| b) || !seen_rows.iter().all(|&b| b) {
                return Err("RUR components do not partition variables and equations".into());
            }
            return Ok(());
        }
        if self.is_nullstellensatz() {
            if !self.u.is_empty() || self.chi_cofactors.len() != rows.len() {
                return Err("invalid Nullstellensatz RUR certificate".into());
            }
            let mut sum = Poly::default();
            for (cof, row) in self.chi_cofactors.iter().zip(rows) {
                let w = sparse_to_poly(cof, n)?;
                if !w.is_zero() {
                    sum.combine(&w.product(row, left)?, &Q::one());
                }
            }
            if sum != Poly::constant(Q::one()) {
                return Err("invalid Nullstellensatz identity".into());
            }
            return Ok(());
        }
        if self.u.len() != n
            || self.gxs.len() != n
            || self.coord_powers.len() != n
            || self.coord_cofactors.len() != n
            || self.chi_cofactors.len() != rows.len()
        {
            return Err("invalid RUR certificate dimensions".into());
        }
        let chi: Vec<Q> = self.chi.iter().map(|s| number(s)).collect::<Result<_>>()?;
        let f: Vec<Q> = self.f.iter().map(|s| number(s)).collect::<Result<_>>()?;
        let g1: Vec<Q> = self.g1.iter().map(|s| number(s)).collect::<Result<_>>()?;
        let gxs: Vec<Vec<Q>> = self
            .gxs
            .iter()
            .map(|g| g.iter().map(|s| number(s)).collect::<Result<Vec<_>>>())
            .collect::<Result<_>>()?;
        if f.len() < 2 || chi.len() < f.len() {
            return Err("invalid RUR polynomial degrees".into());
        }
        // 1. Check f is squarefree and has the same roots as chi (f | chi and chi | f^deg(chi)).
        if uni_gcd(f.clone(), uni_deriv(&f), left)?.len() != 1 {
            return Err("RUR polynomial f is not squarefree".into());
        }
        if !uni_rem(&chi, &f, left)?.is_empty() {
            return Err("RUR polynomial f does not divide chi".into());
        }
        let mut rem_chi = chi.clone();
        let mut steps = 0;
        while rem_chi.len() > 1 && steps <= chi.len() {
            let g = uni_gcd(rem_chi.clone(), f.clone(), left)?;
            if g.len() <= 1 {
                return Err("RUR polynomial chi has a factor outside f".into());
            }
            let (q, r) = uni_divmod(&rem_chi, &g, left)?;
            if !r.is_empty() {
                return Err("RUR polynomial chi factorization error".into());
            }
            rem_chi = q;
            steps += 1;
        }
        if rem_chi.len() > 1 {
            return Err("RUR polynomial chi check failed".into());
        }
        // 2. Check gcd(g1, f) = 1.
        if uni_gcd(g1.clone(), f.clone(), left)?.len() != 1 {
            return Err("RUR denominator is not coprime to f".into());
        }
        // 3. Check u(gxs) == T * g1 (mod f).
        let mut ug: Vec<Q> = vec![];
        for (k, &ck) in self.u.iter().enumerate() {
            if ck != 0 {
                let qk = Q::from_integer(Int::from(ck));
                let scaled: Vec<Q> = gxs[k].iter().map(|c| c * &qk).collect();
                ug = uni_add(&ug, &scaled);
            }
        }
        let mut tg1 = vec![Q::zero()];
        tg1.extend(g1.iter().cloned());
        if !uni_rem(&uni_sub(&ug, &tg1), &f, left)?.is_empty() {
            return Err("RUR linear form mismatch".into());
        }
        // 4. Check all equations vanish on the RUR parametrization mod f.
        for row in rows {
            if !poly_vanishes_on_rur(row, &f, &g1, &gxs, left)? {
                return Err("RUR parametrization violates an equation".into());
            }
        }
        // 5. Check chi(u(x)) = sum_i chi_cofactors[i] * rows[i].
        let mut u_poly = Poly::default();
        for (k, &ck) in self.u.iter().enumerate() {
            if ck != 0 {
                u_poly.add(Monomial::power(k, 1), Q::from_integer(Int::from(ck)));
            }
        }
        let chi_u = eval_uni_at_poly(&chi, &u_poly, left)?;
        let mut sum = Poly::default();
        for (cof, row) in self.chi_cofactors.iter().zip(rows) {
            let w = sparse_to_poly(cof, n)?;
            if !w.is_zero() {
                sum.combine(&w.product(row, left)?, &Q::one());
            }
        }
        if sum != chi_u {
            return Err("invalid RUR completeness identity".into());
        }
        // 6. Check (g1(u)*x_k - gxs[k](u))^{e_k} = sum_i coord_cofactors[k][i] * rows[i].
        let g1_u = eval_uni_at_poly(&g1, &u_poly, left)?;
        for k in 0..n {
            let e = self.coord_powers[k];
            if e == 0 || e > MAX_QUOTIENT_DIM || self.coord_cofactors[k].len() != rows.len() {
                return Err("invalid RUR coordinate identity".into());
            }
            let gxk_u = eval_uni_at_poly(&gxs[k], &u_poly, left)?;
            let mut rel = g1_u.product(&Poly::unknown(k), left)?;
            rel.combine(&gxk_u, &-Q::one());
            let mut lhs = rel.clone();
            for _ in 1..e {
                lhs = lhs.product(&rel, left)?;
            }
            let mut rhs = Poly::default();
            for (cof, row) in self.coord_cofactors[k].iter().zip(rows) {
                let w = sparse_to_poly(cof, n)?;
                if !w.is_zero() {
                    rhs.combine(&w.product(row, left)?, &Q::one());
                }
            }
            if lhs != rhs {
                return Err("invalid RUR coordinate separation identity".into());
            }
        }
        Ok(())
    }

    /// Independently verify the RUR certificate without running Buchberger.
    pub(super) fn verify(&self, p: &Problem, answer: &Answer, left: &mut usize) -> Result<()> {
        if !matches!(p.task, Goal::Solutions | Goal::Impossible)
            || p.finite.is_some()
            || p.space.is_some()
            || p.quotient.is_some()
        {
            return Err("invalid RUR target problem".into());
        }
        let rows = problem_rows_as_polys(p)?;
        self.verify_polys(&rows, p.vars.len(), left)?;
        if self.is_nullstellensatz() {
            let ok = match answer {
                Answer::Empty => !p.real_coordinates || p.task == Goal::Impossible,
                Answer::RealPoints { variables, points } => {
                    p.real_coordinates
                        && p.task == Goal::Solutions
                        && variables == &p.vars
                        && points.is_empty()
                }
                _ => false,
            };
            if !ok {
                return Err("Nullstellensatz RUR answer mismatch".into());
            }
            return Ok(());
        }
        if p.task != Goal::Solutions || !p.real_coordinates {
            return Err("invalid RUR real problem".into());
        }
        let pts = rur_real_points(self, p, left)?;
        let expected = format_real_points(p, pts, left)?;
        if &expected != answer {
            return Err("RUR real points do not match answer".into());
        }
        Ok(())
    }

    /// Export a standalone Lean 4.37.1 proof for rational or empty RUR solutions.
    pub(super) fn lean(&self, p: &Problem, answer: &Answer, left: &mut usize) -> Result<String> {
        let n = p.vars.len();
        let vars = (0..n)
            .map(|i| format!("v{i}"))
            .collect::<Vec<_>>()
            .join(" ");
        let eqs: Vec<String> = p.original.iter().map(|e| e.lean()).collect();
        let eq_facts: Vec<String> = eqs.iter().map(|e| format!("{e} = 0")).collect();
        let has_guards = !p.guards.is_empty();
        let guards_claim = p.order_claim();
        let lhs = if has_guards {
            format!("{} ∧ ({guards_claim})", eq_facts.join(" ∧ "))
        } else {
            eq_facts.join(" ∧ ")
        };
        let eq_names: Vec<String> = (0..eqs.len()).map(|i| format!("h{i}")).collect();
        let mut hyp_names = eq_names.clone();
        if has_guards {
            hyp_names.push("hguard".into());
        }
        let split_hyps = if hyp_names.len() == 1 {
            format!("intro {}", hyp_names[0])
        } else {
            format!("rintro ⟨{}⟩", hyp_names.join(", "))
        };
        if self.is_nullstellensatz() {
            let mut scale = Int::one();
            for cof in &self.chi_cofactors {
                for (_, c) in cof {
                    if c.contains('/') {
                        scale = scale.lcm(number(c)?.denom());
                        if scale.bits() > 1024 {
                            scale = Int::one();
                            break;
                        }
                    }
                }
            }
            let sum = eqs
                .iter()
                .zip(&self.chi_cofactors)
                .map(|(f, w)| Ok(format!("({}) * ({f})", render_sparse(w, &scale)?)))
                .collect::<Result<Vec<_>>>()?
                .join(" + ");
            let order = if has_guards || p.real_coordinates {
                " [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]"
            } else {
                ""
            };
            let params = format!(
                " {{K : Type}} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]{order} ({vars} : K)"
            );
            let claim = format!("({lhs}) ↔ False");
            let proof = format!(
                "by
  constructor
  · {split_hyps}
    have ident : ({scale} : K) = {sum} := by grind (ringSteps := 500000)
    simp only [{}] at ident
    grind
  · intro h
    exact h.elim",
                eq_names.join(", ")
            );
            let theorem = p.theorem(&params, &claim, &proof);
            return Ok(format!("{HEADER}{theorem}\n#print axioms certified\n"));
        }
        if self.is_decomposed() {
            return self.lean_decomposed(p, answer, left);
        }
        let Answer::RealPoints { points, .. } = answer else {
            return Err("RUR certificate has no Lean export".into());
        };
        let mut rat_points: Vec<Vec<Q>> = Vec::with_capacity(points.len());
        for pt in points {
            let mut row = Vec::with_capacity(n);
            for coord in pt {
                if coord.polynomial.len() != 2 || coord.lower != coord.upper {
                    return Err("irrational multivariate real points have no Lean export".into());
                }
                row.push(number(&coord.lower)?);
            }
            rat_points.push(row);
        }
        let chi: Vec<Q> = self.chi.iter().map(|s| number(s)).collect::<Result<_>>()?;
        let g1: Vec<Q> = self.g1.iter().map(|s| number(s)).collect::<Result<_>>()?;
        let gxs: Vec<Vec<Q>> = self
            .gxs
            .iter()
            .map(|g| g.iter().map(|s| number(s)).collect::<Result<Vec<_>>>())
            .collect::<Result<_>>()?;
        let cand_roots = projection::candidates(&chi, left)?;
        let mut residual = projection::primitive(&chi);
        let mut root_factors: Vec<(Q, usize)> = Vec::new();
        for r in cand_roots {
            let mut pw = 0usize;
            while residual.len() > 1 {
                let Some(d) = questions::divide(&residual, &[-r.numer(), r.denom().clone()]) else {
                    break;
                };
                residual = d;
                pw += 1;
            }
            if pw > 0 {
                root_factors.push((r, pw));
            }
        }
        let mut lemma = String::new();
        let mut pos_factor_str = String::new();
        let has_pos = residual.len() > 1;
        if has_pos {
            if !real::roots(&residual, left)?.is_empty() {
                return Err("irrational multivariate real points have no Lean export".into());
            }
            let lead = residual.last().unwrap().clone();
            let pos_q: Vec<Q> = residual
                .iter()
                .map(|c| Q::new(c.clone(), lead.clone()))
                .collect();
            let (factor, apart_thm) = image_lean::apart(&pos_q, left)?;
            pos_factor_str = format!(" * ({factor})");
            lemma = apart_thm;
        }
        let lead_chi = chi.last().unwrap().clone();
        let mut scale = lead_chi.denom().clone();
        for (r, k) in &root_factors {
            scale = scale.lcm(&r.denom().pow(*k as u32));
        }
        for cof in &self.chi_cofactors {
            for (_, c) in cof {
                if c.contains('/') {
                    scale = scale.lcm(number(c)?.denom());
                }
            }
        }
        if scale.bits() > 1024 {
            scale = Int::one();
        }
        let u_expr = render_linear(&self.u);
        let chi_sum = eqs
            .iter()
            .zip(&self.chi_cofactors)
            .map(|(f, w)| Ok(format!("({}) * ({f})", render_sparse(w, &scale)?)))
            .collect::<Result<Vec<_>>>()?
            .join(" + ");
        let mut chi_prod = format!("({} : K)", &lead_chi * &scale);
        for (r, k) in &root_factors {
            write!(chi_prod, " * (t - ({r} : K)) ^ {k}").unwrap();
        }
        chi_prod += &pos_factor_str;
        let rhs = if rat_points.is_empty() {
            "False".to_string()
        } else {
            rat_points
                .iter()
                .map(|pt| {
                    let cs = pt
                        .iter()
                        .enumerate()
                        .map(|(i, c)| format!("v{i} = ({c} : K)"))
                        .collect::<Vec<_>>()
                        .join(" ∧ ");
                    format!("({cs})")
                })
                .collect::<Vec<_>>()
                .join(" ∨ ")
        };
        let mut fwd = String::new();
        writeln!(fwd, "    {split_hyps}").unwrap();
        writeln!(fwd, "    let t : K := {u_expr}").unwrap();
        writeln!(
            fwd,
            "    have hchi : {chi_prod} = {chi_sum} := by grind (ringSteps := 500000)"
        )
        .unwrap();
        writeln!(fwd, "    simp only [{}] at hchi", eq_names.join(", ")).unwrap();
        writeln!(
            fwd,
            "    replace hchi := hchi.trans (show _ = (0 : K) by grind only)"
        )
        .unwrap();
        if has_pos {
            writeln!(fwd, "    rcases split hchi with hchi | hpos").unwrap();
            writeln!(fwd, "    rotate_left").unwrap();
            writeln!(fwd, "    · exact absurd hpos (apart t)").unwrap();
        }
        // Prove each coordinate separation identity ONCE before splitting roots.
        for k in 0..n {
            let e = self.coord_powers[k];
            let g1_str = render_uni(&g1, "t");
            let gxk_str = render_uni(&gxs[k], "t");
            let mut cscale = Int::one();
            for cof in &self.coord_cofactors[k] {
                for (_, c) in cof {
                    if c.contains('/') {
                        cscale = cscale.lcm(number(c)?.denom());
                    }
                }
            }
            if cscale.bits() > 1024 {
                cscale = Int::one();
            }
            let csum = eqs
                .iter()
                .zip(&self.coord_cofactors[k])
                .map(|(f, w)| Ok(format!("({}) * ({f})", render_sparse(w, &cscale)?)))
                .collect::<Result<Vec<_>>>()?
                .join(" + ");
            writeln!(
                fwd,
                "    have hc{k} : ({cscale} : K) * (({g1_str}) * v{k} - ({gxk_str})) ^ {e} = {csum} := by grind (ringSteps := 500000)"
            )
            .unwrap();
            writeln!(fwd, "    simp only [{}] at hc{k}", eq_names.join(", ")).unwrap();
            writeln!(
                fwd,
                "    have hrel{k} : ({g1_str}) * v{k} - ({gxk_str}) = 0 := by"
            )
            .unwrap();
            writeln!(
                fwd,
                "      have hz : (({g1_str}) * v{k} - ({gxk_str})) ^ {e} = 0 := by grind"
            )
            .unwrap();
            writeln!(fwd, "      exact power hz").unwrap();
        }
        // Peel off each rational root factor from the right.
        for (r, _) in root_factors.iter().rev() {
            writeln!(fwd, "    rcases split hchi with hchi | hrt").unwrap();
            writeln!(fwd, "    rotate_left").unwrap();
            writeln!(
                fwd,
                "    · have hu : t = ({r} : K) := by have := power hrt; grind only"
            )
            .unwrap();
            // Evaluate coordinate values at t = r.
            let g1_val = eval_uni_at_q(&g1, r);
            if g1_val.is_zero() {
                return Err("RUR certificate has no Lean export".into());
            }
            let pt_q: Vec<Q> = gxs.iter().map(|g| eval_uni_at_q(g, r) / &g1_val).collect();
            for (k, val) in pt_q.iter().enumerate() {
                writeln!(
                    fwd,
                    "      have hv{k} : v{k} = ({val} : K) := by have hz := hrel{k}; rw [hu] at hz; grind"
                )
                .unwrap();
            }
            let hv_list = (0..n)
                .map(|k| format!("hv{k}"))
                .collect::<Vec<_>>()
                .join(", ");
            if let Some(pos) = rat_points.iter().position(|pt| pt == &pt_q) {
                let mut branch = if pos + 1 < rat_points.len() {
                    format!("Or.inl ⟨{hv_list}⟩")
                } else {
                    format!("⟨{hv_list}⟩")
                };
                for _ in 0..pos {
                    branch = format!("Or.inr ({branch})");
                }
                writeln!(fwd, "      exact {branch}").unwrap();
            } else {
                writeln!(fwd, "      simp only [{hv_list}] at hguard").unwrap();
                writeln!(fwd, "      grind").unwrap();
            }
        }
        writeln!(fwd, "    exact absurd hchi (by grind only)").unwrap();

        let bwd = if rat_points.is_empty() {
            "    intro h\n    exact h.elim".to_string()
        } else {
            let pat = (0..rat_points.len())
                .map(|_| format!("⟨{}⟩", vec!["rfl"; n].join(", ")))
                .collect::<Vec<_>>()
                .join(" | ");
            format!("    rintro ({pat})\n    all_goals grind")
        };
        let params = format!("{ORDERED} ({vars} : K)");
        let claim = format!("({lhs}) ↔ ({rhs})");
        let proof = format!("by\n  constructor\n  ·\n{fwd}  ·\n{bwd}");
        let theorem = p.theorem(&params, &claim, &proof);
        Ok(format!(
            "{HEADER}{ZEROS}{lemma}{theorem}\n#print axioms certified\n"
        ))
    }

    fn lean_decomposed(&self, p: &Problem, answer: &Answer, left: &mut usize) -> Result<String> {
        let Answer::RealPoints { points, .. } = answer else {
            return Err("RUR certificate has no Lean export".into());
        };
        let n = p.vars.len();
        let mut rat_points: Vec<Vec<Q>> = Vec::with_capacity(points.len());
        for pt in points {
            let mut row = Vec::with_capacity(n);
            for coord in pt {
                if coord.polynomial.len() != 2 || coord.lower != coord.upper {
                    return Err("irrational multivariate real points have no Lean export".into());
                }
                row.push(number(&coord.lower)?);
            }
            rat_points.push(row);
        }
        let eqs: Vec<String> = p.original.iter().map(|e| e.lean()).collect();
        let eq_facts: Vec<String> = eqs.iter().map(|e| format!("{e} = 0")).collect();
        let has_guards = !p.guards.is_empty();
        let guards_claim = p.order_claim();
        let lhs = if has_guards {
            format!("{} ∧ ({guards_claim})", eq_facts.join(" ∧ "))
        } else {
            eq_facts.join(" ∧ ")
        };
        let eq_names: Vec<String> = (0..eqs.len()).map(|i| format!("h{i}")).collect();
        let mut hyp_names = eq_names.clone();
        if has_guards {
            hyp_names.push("hguard".into());
        }
        let split_hyps = if hyp_names.len() == 1 {
            format!("intro {}", hyp_names[0])
        } else {
            format!("rintro ⟨{}⟩", hyp_names.join(", "))
        };
        let mut lemmas = String::new();
        let mut comp_rat_pts: Vec<Vec<Vec<Q>>> = Vec::with_capacity(self.components.len());
        for (c_idx, comp) in self.components.iter().enumerate() {
            let cn = comp.vars.len();
            let chi: Vec<Q> = comp
                .rur
                .chi
                .iter()
                .map(|s| number(s))
                .collect::<Result<_>>()?;
            let g1: Vec<Q> = comp
                .rur
                .g1
                .iter()
                .map(|s| number(s))
                .collect::<Result<_>>()?;
            let gxs: Vec<Vec<Q>> = comp
                .rur
                .gxs
                .iter()
                .map(|g| g.iter().map(|s| number(s)).collect::<Result<Vec<_>>>())
                .collect::<Result<_>>()?;
            let cand_roots = projection::candidates(&chi, left)?;
            let mut residual = projection::primitive(&chi);
            let mut root_factors: Vec<(Q, usize)> = Vec::new();
            for r in cand_roots {
                let mut pw = 0usize;
                while residual.len() > 1 {
                    let Some(d) = questions::divide(&residual, &[-r.numer(), r.denom().clone()])
                    else {
                        break;
                    };
                    residual = d;
                    pw += 1;
                }
                if pw > 0 {
                    root_factors.push((r, pw));
                }
            }
            let mut pos_factor_str = String::new();
            let has_pos = residual.len() > 1;
            let apart_name = format!("apart_{c_idx}");
            if has_pos {
                if !real::roots(&residual, left)?.is_empty() {
                    return Err("irrational multivariate real points have no Lean export".into());
                }
                let lead = residual.last().unwrap().clone();
                let pos_q: Vec<Q> = residual
                    .iter()
                    .map(|c| Q::new(c.clone(), lead.clone()))
                    .collect();
                let (factor, apart_thm) = image_lean::apart(&pos_q, left)?;
                pos_factor_str = format!(" * ({factor})");
                lemmas += &apart_thm.replace(
                    "private theorem apart ",
                    &format!("private theorem {apart_name} "),
                );
            }
            let mut cpts: Vec<Vec<Q>> = Vec::with_capacity(root_factors.len());
            for (r, _) in &root_factors {
                let g1_val = eval_uni_at_q(&g1, r);
                if g1_val.is_zero() {
                    return Err("RUR certificate has no Lean export".into());
                }
                cpts.push(gxs.iter().map(|g| eval_uni_at_q(g, r) / &g1_val).collect());
            }
            let lead_chi = chi.last().unwrap().clone();
            let mut scale = lead_chi.denom().clone();
            for (r, k) in &root_factors {
                scale = scale.lcm(&r.denom().pow(*k as u32));
            }
            for cof in &comp.rur.chi_cofactors {
                for (_, c) in cof {
                    if c.contains('/') {
                        scale = scale.lcm(number(c)?.denom());
                    }
                }
            }
            if scale.bits() > 1024 {
                scale = Int::one();
            }
            let u_expr = render_linear_mapped(&comp.rur.u, &comp.vars);
            let comp_eqs: Vec<&str> = comp.rows.iter().map(|&r| eqs[r].as_str()).collect();
            let comp_hnames: Vec<String> = (0..comp.rows.len()).map(|i| format!("h{i}")).collect();
            let chi_sum = comp_eqs
                .iter()
                .zip(&comp.rur.chi_cofactors)
                .map(|(f, w)| {
                    Ok(format!(
                        "({}) * ({f})",
                        render_sparse_mapped(w, &comp.vars, &scale)?
                    ))
                })
                .collect::<Result<Vec<_>>>()?
                .join(" + ");
            let mut chi_prod = format!("({} : K)", &lead_chi * &scale);
            for (r, k) in &root_factors {
                write!(chi_prod, " * (t - ({r} : K)) ^ {k}").unwrap();
            }
            chi_prod += &pos_factor_str;
            let cvars = comp
                .vars
                .iter()
                .map(|&v| format!("v{v}"))
                .collect::<Vec<_>>()
                .join(" ");
            let clhs = comp_eqs
                .iter()
                .map(|e| format!("{e} = 0"))
                .collect::<Vec<_>>()
                .join(" ∧ ");
            let crhs = if cpts.is_empty() {
                "False".to_string()
            } else {
                cpts.iter()
                    .map(|pt| {
                        let cs = pt
                            .iter()
                            .enumerate()
                            .map(|(k, val)| format!("v{} = ({val} : K)", comp.vars[k]))
                            .collect::<Vec<_>>()
                            .join(" ∧ ");
                        format!("({cs})")
                    })
                    .collect::<Vec<_>>()
                    .join(" ∨ ")
            };
            let csplit = if comp_hnames.len() == 1 {
                format!("intro {}", comp_hnames[0])
            } else {
                format!("rintro ⟨{}⟩", comp_hnames.join(", "))
            };
            writeln!(
                lemmas,
                "private theorem comp_{c_idx} {ORDERED} ({cvars} : K) : ({clhs}) → ({crhs}) := by"
            )
            .unwrap();
            writeln!(lemmas, "  {csplit}").unwrap();
            writeln!(lemmas, "  let t : K := {u_expr}").unwrap();
            writeln!(
                lemmas,
                "  have hchi : {chi_prod} = {chi_sum} := by grind (ringSteps := 500000)"
            )
            .unwrap();
            writeln!(lemmas, "  simp only [{}] at hchi", comp_hnames.join(", ")).unwrap();
            writeln!(
                lemmas,
                "  replace hchi := hchi.trans (show _ = (0 : K) by grind only)"
            )
            .unwrap();
            if has_pos {
                writeln!(lemmas, "  rcases split hchi with hchi | hpos").unwrap();
                writeln!(lemmas, "  rotate_left").unwrap();
                writeln!(lemmas, "  · exact absurd hpos ({apart_name} t)").unwrap();
            }
            for k in 0..cn {
                let orig_v = comp.vars[k];
                let e = comp.rur.coord_powers[k];
                let g1_str = render_uni(&g1, "t");
                let gxk_str = render_uni(&gxs[k], "t");
                let mut cscale = Int::one();
                for cof in &comp.rur.coord_cofactors[k] {
                    for (_, c) in cof {
                        if c.contains('/') {
                            cscale = cscale.lcm(number(c)?.denom());
                        }
                    }
                }
                if cscale.bits() > 1024 {
                    cscale = Int::one();
                }
                let csum = comp_eqs
                    .iter()
                    .zip(&comp.rur.coord_cofactors[k])
                    .map(|(f, w)| {
                        Ok(format!(
                            "({}) * ({f})",
                            render_sparse_mapped(w, &comp.vars, &cscale)?
                        ))
                    })
                    .collect::<Result<Vec<_>>>()?
                    .join(" + ");
                writeln!(
                    lemmas,
                    "  have hc{k} : ({cscale} : K) * (({g1_str}) * v{orig_v} - ({gxk_str})) ^ {e} = {csum} := by grind (ringSteps := 500000)"
                )
                .unwrap();
                writeln!(lemmas, "  simp only [{}] at hc{k}", comp_hnames.join(", ")).unwrap();
                writeln!(
                    lemmas,
                    "  have hrel{k} : ({g1_str}) * v{orig_v} - ({gxk_str}) = 0 := by"
                )
                .unwrap();
                writeln!(
                    lemmas,
                    "    have hz : (({g1_str}) * v{orig_v} - ({gxk_str})) ^ {e} = 0 := by grind"
                )
                .unwrap();
                writeln!(lemmas, "    exact power hz").unwrap();
            }
            for (pos, ((r, _), pt_q)) in root_factors.iter().zip(&cpts).enumerate().rev() {
                writeln!(lemmas, "  rcases split hchi with hchi | hrt").unwrap();
                writeln!(lemmas, "  rotate_left").unwrap();
                writeln!(
                    lemmas,
                    "  · have hu : t = ({r} : K) := by have := power hrt; grind only"
                )
                .unwrap();
                for (k, val) in pt_q.iter().enumerate() {
                    let orig_v = comp.vars[k];
                    writeln!(
                        lemmas,
                        "    have hv{k} : v{orig_v} = ({val} : K) := by have hz := hrel{k}; rw [hu] at hz; grind"
                    )
                    .unwrap();
                }
                let hv_list = (0..cn)
                    .map(|k| format!("hv{k}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let mut branch = if pos + 1 < cpts.len() {
                    format!("Or.inl ⟨{hv_list}⟩")
                } else {
                    format!("⟨{hv_list}⟩")
                };
                for _ in 0..pos {
                    branch = format!("Or.inr ({branch})");
                }
                writeln!(lemmas, "    exact {branch}").unwrap();
            }
            writeln!(lemmas, "  exact absurd hchi (by grind only)\n").unwrap();
            comp_rat_pts.push(cpts);
        }
        let vars = (0..n)
            .map(|i| format!("v{i}"))
            .collect::<Vec<_>>()
            .join(" ");
        let rhs = if rat_points.is_empty() {
            "False".to_string()
        } else {
            rat_points
                .iter()
                .map(|pt| {
                    let cs = pt
                        .iter()
                        .enumerate()
                        .map(|(i, c)| format!("v{i} = ({c} : K)"))
                        .collect::<Vec<_>>()
                        .join(" ∧ ");
                    format!("({cs})")
                })
                .collect::<Vec<_>>()
                .join(" ∨ ")
        };
        let mut fwd = String::new();
        writeln!(fwd, "    {split_hyps}").unwrap();
        for (c_idx, comp) in self.components.iter().enumerate() {
            let cvars = comp
                .vars
                .iter()
                .map(|&v| format!("v{v}"))
                .collect::<Vec<_>>()
                .join(" ");
            let args = if comp.rows.len() == 1 {
                format!("h{}", comp.rows[0])
            } else {
                format!(
                    "⟨{}⟩",
                    comp.rows
                        .iter()
                        .map(|r| format!("h{r}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            writeln!(fwd, "    have hcomp{c_idx} := comp_{c_idx} {cvars} {args}").unwrap();
        }
        if let Some(empty_c) = comp_rat_pts.iter().position(Vec::is_empty) {
            writeln!(fwd, "    exact hcomp{empty_c}").unwrap();
        } else {
            #[allow(clippy::too_many_arguments)]
            fn emit_cases(
                c_idx: usize,
                indent: usize,
                comps: &[RurComponent],
                comp_pts: &[Vec<Vec<Q>>],
                cur: &mut [Q],
                rat_points: &[Vec<Q>],
                has_guards: bool,
                out: &mut String,
            ) {
                let pad = " ".repeat(indent);
                if c_idx == comps.len() {
                    let hv_list = (0..cur.len())
                        .map(|k| format!("hv{k}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    if let Some(pos) = rat_points.iter().position(|pt| pt.as_slice() == cur) {
                        let mut branch = if pos + 1 < rat_points.len() {
                            format!("Or.inl ⟨{hv_list}⟩")
                        } else {
                            format!("⟨{hv_list}⟩")
                        };
                        for _ in 0..pos {
                            branch = format!("Or.inr ({branch})");
                        }
                        writeln!(out, "{pad}exact {branch}").unwrap();
                    } else if has_guards {
                        writeln!(out, "{pad}simp only [{hv_list}] at hguard").unwrap();
                        writeln!(out, "{pad}grind").unwrap();
                    }
                    return;
                }
                let bind = if comps[c_idx].vars.len() == 1 {
                    format!("hv{}", comps[c_idx].vars[0])
                } else {
                    format!(
                        "⟨{}⟩",
                        comps[c_idx]
                            .vars
                            .iter()
                            .map(|v| format!("hv{v}"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                };
                let pats = vec![bind; comp_pts[c_idx].len()].join(" | ");
                writeln!(out, "{pad}rcases hcomp{c_idx} with {pats}").unwrap();
                for pt in &comp_pts[c_idx] {
                    for (loc, &orig) in comps[c_idx].vars.iter().enumerate() {
                        cur[orig] = pt[loc].clone();
                    }
                    if comp_pts[c_idx].len() > 1 {
                        writeln!(out, "{pad}·").unwrap();
                        emit_cases(
                            c_idx + 1,
                            indent + 2,
                            comps,
                            comp_pts,
                            cur,
                            rat_points,
                            has_guards,
                            out,
                        );
                    } else {
                        emit_cases(
                            c_idx + 1,
                            indent,
                            comps,
                            comp_pts,
                            cur,
                            rat_points,
                            has_guards,
                            out,
                        );
                    }
                }
            }
            let mut cur = vec![Q::zero(); n];
            emit_cases(
                0,
                4,
                &self.components,
                &comp_rat_pts,
                &mut cur,
                &rat_points,
                has_guards,
                &mut fwd,
            );
        }
        let bwd = if rat_points.is_empty() {
            "    intro h\n    exact h.elim".to_string()
        } else {
            let pat = (0..rat_points.len())
                .map(|_| format!("⟨{}⟩", vec!["rfl"; n].join(", ")))
                .collect::<Vec<_>>()
                .join(" | ");
            format!("    rintro ({pat})\n    all_goals grind")
        };
        let params = format!("{ORDERED} ({vars} : K)");
        let claim = format!("({lhs}) ↔ ({rhs})");
        let proof = format!("by\n  constructor\n  ·\n{fwd}  ·\n{bwd}");
        let theorem = p.theorem(&params, &claim, &proof);
        Ok(format!(
            "{HEADER}{ZEROS}{lemmas}{theorem}\n#print axioms certified\n"
        ))
    }
}

fn render_sparse_mapped(poly: &Sparse, var_map: &[usize], scale: &Int) -> Result<String> {
    let mut s = String::from("(0 : K)");
    for (m, c) in poly {
        if scale.is_one() {
            write!(s, " + ({c} : K)").unwrap();
        } else {
            write!(s, " + ({} : K)", number(c)? * scale).unwrap();
        }
        for (i, &d) in m.iter().enumerate() {
            if d != 0 {
                write!(s, " * v{} ^ {d}", var_map[i]).unwrap();
            }
        }
    }
    Ok(s)
}

fn render_linear_mapped(u: &[i64], var_map: &[usize]) -> String {
    let mut parts = Vec::new();
    for (i, &c) in u.iter().enumerate() {
        if c != 0 {
            parts.push(format!("({c} : K) * v{}", var_map[i]));
        }
    }
    if parts.is_empty() {
        "(0 : K)".into()
    } else {
        parts.join(" + ")
    }
}

fn eval_uni_at_q(p: &[Q], x: &Q) -> Q {
    p.iter().rev().fold(Q::zero(), |acc, c| acc * x + c)
}

fn render_sparse(poly: &Sparse, scale: &Int) -> Result<String> {
    let mut s = String::from("(0 : K)");
    for (m, c) in poly {
        if scale.is_one() {
            write!(s, " + ({c} : K)").unwrap();
        } else {
            write!(s, " + ({} : K)", number(c)? * scale).unwrap();
        }
        for (i, &d) in m.iter().enumerate() {
            if d != 0 {
                write!(s, " * v{i} ^ {d}").unwrap();
            }
        }
    }
    Ok(s)
}

fn render_linear(u: &[i64]) -> String {
    let mut parts = Vec::new();
    for (i, &c) in u.iter().enumerate() {
        if c != 0 {
            parts.push(format!("({c} : K) * v{i}"));
        }
    }
    if parts.is_empty() {
        "(0 : K)".into()
    } else {
        parts.join(" + ")
    }
}

fn render_uni(cs: &[Q], var: &str) -> String {
    let parts: Vec<String> = cs
        .iter()
        .enumerate()
        .filter(|(_, c)| !c.is_zero())
        .map(|(i, c)| {
            if i == 0 {
                format!("({c} : K)")
            } else {
                format!("({c} : K) * {var} ^ {i}")
            }
        })
        .collect();
    if parts.is_empty() {
        "(0 : K)".into()
    } else {
        parts.join(" + ")
    }
}

fn format_real_points(p: &Problem, pts: Vec<Vec<Real>>, left: &mut usize) -> Result<Answer> {
    let mut formatted = Vec::with_capacity(pts.len());
    for pt in pts {
        let mut row = Vec::with_capacity(pt.len());
        for coord in pt {
            row.push(coord.number(left)?);
        }
        formatted.push(row);
    }
    Ok(Answer::RealPoints {
        variables: p.vars.clone(),
        points: formatted,
    })
}

/// Solve a zero-dimensional multivariate polynomial system via Gröbner + RUR,
/// or refute an inconsistent multivariate polynomial system via Hilbert Nullstellensatz.
pub(super) fn solve_real(p: &Problem, left: &mut usize) -> Result<Option<(Answer, Projection)>> {
    if p.task != Goal::Solutions
        || p.vars.len() < 2
        || p.rows.is_empty()
        || p.finite.is_some()
        || p.space.is_some()
        || p.quotient.is_some()
        || (!p.real_coordinates && !p.guards.is_empty())
        || !may(Rule::Grobner)
    {
        return Ok(None);
    }
    let rows = problem_rows_as_polys(p)?;
    // Tier 1 Connected-Component Decomposition: partition variables and
    // equations into independent variable components so a system with k
    // decoupled blocks solves k tiny O(d_i^3) RURs instead of one O((prod d_i)^3).
    if p.real_coordinates && p.vars.len() >= 2 && rows.len() >= 2 {
        let n = p.vars.len();
        let mut parent: Vec<usize> = (0..n).collect();
        let find = |parent: &mut [usize], mut x: usize| {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        };
        let mut row_vars: Vec<Vec<usize>> = Vec::with_capacity(rows.len());
        let mut all_nonconst = true;
        for row in &rows {
            let mut vs: Vec<usize> = row
                .0
                .keys()
                .flat_map(|m| m.powers().map(|(v, _)| v))
                .collect();
            vs.sort_unstable();
            vs.dedup();
            if vs.is_empty() {
                all_nonconst = false;
                break;
            }
            let r0 = find(&mut parent, vs[0]);
            for &v in &vs[1..] {
                let rv = find(&mut parent, v);
                if rv != r0 {
                    parent[rv.max(r0)] = rv.min(r0);
                }
            }
            row_vars.push(vs);
        }
        if all_nonconst {
            let mut comp_by_root: BTreeMap<usize, (Vec<usize>, Vec<usize>)> = BTreeMap::new();
            for v in 0..n {
                let r = find(&mut parent, v);
                comp_by_root.entry(r).or_default().0.push(v);
            }
            for (r_idx, vs) in row_vars.iter().enumerate() {
                let r = find(&mut parent, vs[0]);
                comp_by_root.entry(r).or_default().1.push(r_idx);
            }
            let guards_ok = extract_guard_polys(p).is_ok_and(|gs| {
                gs.iter().all(|(gp, _)| {
                    let mut root = None;
                    for m in gp.0.keys() {
                        for (v, _) in m.powers() {
                            let r = find(&mut parent, v);
                            if let Some(prev) = root {
                                if prev != r {
                                    return false;
                                }
                            } else {
                                root = Some(r);
                            }
                        }
                    }
                    true
                })
            });
            if comp_by_root.len() >= 2 && guards_ok {
                if comp_by_root.values().any(|(_, rs)| rs.is_empty()) {
                    // A component with free variables and no equations is positive-dimensional.
                    return Ok(None);
                }
                let mut components = Vec::with_capacity(comp_by_root.len());
                let mut all_ok = true;
                for (_, (cvars, crows)) in comp_by_root {
                    let mut vmap = vec![None; n];
                    for (loc, &v) in cvars.iter().enumerate() {
                        vmap[v] = Some(loc);
                    }
                    let sub_rows: Vec<Poly> = crows
                        .iter()
                        .map(|&r| restrict_poly(&rows[r], &vmap).unwrap())
                        .collect();
                    let sub_basis = match Basis::compute(cvars.len(), sub_rows, left) {
                        Ok(b) => b,
                        Err(e) if e == "budget exhausted" => return Err(e),
                        Err(_) => {
                            all_ok = false;
                            break;
                        }
                    };
                    if sub_basis.has_one() {
                        if let Some(mults) =
                            sub_basis.multipliers(&Poly::constant(Q::one()), left)?
                        {
                            let mut chi_cofactors = vec![Vec::new(); p.rows.len()];
                            let mut wire_nodes = 256usize;
                            let mut ok_ns = true;
                            for (sub_idx, w) in mults {
                                let Some(sp) = poly_to_sparse_checked(&w, cvars.len()) else {
                                    ok_ns = false;
                                    break;
                                };
                                let lifted = lift_sparse(&sp, &cvars, n);
                                wire_nodes += sparse_wire_nodes(&lifted);
                                if wire_nodes > 48_000 {
                                    ok_ns = false;
                                    break;
                                }
                                chi_cofactors[crows[sub_idx]] = lifted;
                            }
                            if ok_ns {
                                let rur = RurProof {
                                    u: vec![],
                                    chi: vec!["1".into()],
                                    f: vec!["1".into()],
                                    g1: vec!["1".into()],
                                    gxs: vec![],
                                    chi_cofactors,
                                    coord_powers: vec![],
                                    coord_cofactors: vec![],
                                    components: vec![],
                                };
                                let answer = Answer::RealPoints {
                                    variables: p.vars.clone(),
                                    points: vec![],
                                };
                                let proof = Projection {
                                    rur: Some(Box::new(rur)),
                                    ..Projection::default()
                                };
                                return Ok(Some((answer, proof)));
                            }
                        }
                        all_ok = false;
                        break;
                    }
                    let Some(sub_qbasis) = sub_basis.quotient_basis() else {
                        return Ok(None);
                    };
                    let Some(sub_rur) = find_rur(&sub_basis, &sub_qbasis, left)? else {
                        all_ok = false;
                        break;
                    };
                    components.push(RurComponent {
                        vars: cvars,
                        rows: crows,
                        rur: sub_rur,
                    });
                }
                if all_ok {
                    let rur = RurProof {
                        components,
                        ..RurProof::default()
                    };
                    if let Ok(pts) = rur_real_points(&rur, p, left) {
                        let answer = format_real_points(p, pts, left)?;
                        let proof = Projection {
                            rur: Some(Box::new(rur)),
                            ..Projection::default()
                        };
                        return Ok(Some((answer, proof)));
                    }
                }
            }
        }
    }
    let basis = match Basis::compute(p.vars.len(), rows, left) {
        Ok(b) => b,
        Err(e) if e == "budget exhausted" => return Err(e),
        Err(_) => return Ok(None),
    };
    if basis.has_one() {
        let Some(mults) = basis.multipliers(&Poly::constant(Q::one()), left)? else {
            return Ok(None);
        };
        let mut chi_cofactors = vec![Vec::new(); p.rows.len()];
        let mut wire_nodes = 256usize;
        for (idx, w) in mults {
            let Some(sp) = poly_to_sparse_checked(&w, p.vars.len()) else {
                return Ok(None);
            };
            wire_nodes += sparse_wire_nodes(&sp);
            if wire_nodes > 48_000 {
                return Ok(None);
            }
            chi_cofactors[idx] = sp;
        }
        let rur = RurProof {
            u: vec![],
            chi: vec!["1".into()],
            f: vec!["1".into()],
            g1: vec!["1".into()],
            gxs: vec![],
            chi_cofactors,
            coord_powers: vec![],
            coord_cofactors: vec![],
            components: vec![],
        };
        let answer = if p.real_coordinates {
            Answer::RealPoints {
                variables: p.vars.clone(),
                points: vec![],
            }
        } else {
            Answer::Empty
        };
        let proof = Projection {
            rur: Some(Box::new(rur)),
            ..Projection::default()
        };
        return Ok(Some((answer, proof)));
    }
    if !p.real_coordinates {
        return Ok(None);
    }
    let Some(qbasis) = basis.quotient_basis() else {
        return Ok(None);
    };
    let Some(rur) = find_rur(&basis, &qbasis, left)? else {
        return Ok(None);
    };
    let pts = rur_real_points(&rur, p, left)?;
    let answer = format_real_points(p, pts, left)?;
    let proof = Projection {
        rur: Some(Box::new(rur)),
        ..Projection::default()
    };
    Ok(Some((answer, proof)))
}

// =========================================================================
// Compact Smooth Equality-Constrained Multivariate KKT Optimization
// =========================================================================

/// Standalone, independently checkable KKT / Lagrange-multiplier critical-point
/// certificate for a smooth, compact, equality-constrained multivariate real
/// polynomial extremum.
#[derive(Clone, Debug, Default, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct KktProof {
    pub bound_half_degree: usize,
    pub bound_alpha: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bound_powers: Vec<(usize, usize, String)>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bound_eps: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bound_forms: Vec<(String, Vec<String>)>,
    pub smooth_eq: Vec<Sparse>,
    pub smooth_minor: Vec<Sparse>,
    pub rur: RurProof,
}

fn combinations(n: usize, m: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(m);
    fn rec(start: usize, n: usize, m: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == m {
            out.push(cur.clone());
            return;
        }
        for i in start..=(n - (m - cur.len())) {
            cur.push(i);
            rec(i + 1, n, m, cur, out);
            cur.pop();
        }
    }
    if m <= n {
        rec(0, n, m, &mut cur, &mut out);
    }
    out
}

/// Division-free polynomial matrix determinant (direct formulas for m <= 3,
/// Samuelson-Berkowitz O(m^4) over any commutative ring for m >= 4).
fn poly_det(mat: &[Vec<Poly>], left: &mut usize) -> Result<Poly> {
    let m = mat.len();
    match m {
        0 => Ok(Poly::constant(Q::one())),
        1 => Ok(mat[0][0].clone()),
        2 => {
            let mut d = mat[0][0].product(&mat[1][1], left)?;
            let b = mat[0][1].product(&mat[1][0], left)?;
            d.combine(&b, &-Q::one());
            check_poly_limits(&d)?;
            Ok(d)
        }
        3 => {
            let mut out = Poly::default();
            for col in 0..3 {
                if mat[0][col].is_zero() {
                    continue;
                }
                let (c1, c2) = match col {
                    0 => (1, 2),
                    1 => (0, 2),
                    _ => (0, 1),
                };
                let mut minor = mat[1][c1].product(&mat[2][c2], left)?;
                let b = mat[1][c2].product(&mat[2][c1], left)?;
                minor.combine(&b, &-Q::one());
                let term = mat[0][col].product(&minor, left)?;
                let sgn = if col % 2 == 0 { Q::one() } else { -Q::one() };
                out.combine(&term, &sgn);
                check_poly_limits(&out)?;
            }
            Ok(out)
        }
        _ => {
            // Samuelson-Berkowitz (1984): computes charpoly det(T*I - A) over Poly
            // without any divisions; det(A) = (-1)^m * c_0.
            let mut p = vec![Poly::constant(Q::one())];
            for k in (0..m).rev() {
                let sz = m - k - 1;
                // Toeplitz column entries c[0..=sz+1]: c[0] = 1, c[1] = -a_{k,k},
                // c[j+2] = -R * M^j * C where R = mat[k][k+1..], C = mat[k+1..][k], M = mat[k+1..][k+1..].
                let mut col_c = vec![Poly::default(); sz + 2];
                col_c[0] = Poly::constant(Q::one());
                col_c[1] = mat[k][k].scaled(&-Q::one());
                if sz > 0 {
                    let mut v: Vec<Poly> = (0..sz).map(|i| mat[k + 1 + i][k].clone()).collect();
                    for j in 0..sz {
                        let mut dot = Poly::default();
                        for i in 0..sz {
                            if !mat[k][k + 1 + i].is_zero() && !v[i].is_zero() {
                                let t = mat[k][k + 1 + i].product(&v[i], left)?;
                                dot.combine(&t, &-Q::one());
                            }
                        }
                        check_poly_limits(&dot)?;
                        col_c[j + 2] = dot;
                        if j + 1 < sz {
                            let mut next_v = vec![Poly::default(); sz];
                            for r in 0..sz {
                                for c in 0..sz {
                                    if !mat[k + 1 + r][k + 1 + c].is_zero() && !v[c].is_zero() {
                                        let t = mat[k + 1 + r][k + 1 + c].product(&v[c], left)?;
                                        next_v[r].combine(&t, &Q::one());
                                    }
                                }
                                check_poly_limits(&next_v[r])?;
                            }
                            v = next_v;
                        }
                    }
                }
                let mut next_p = vec![Poly::default(); p.len() + 1];
                for i in 0..next_p.len() {
                    for (j, pj) in p.iter().enumerate() {
                        if i >= j && i - j < col_c.len() && !col_c[i - j].is_zero() && !pj.is_zero()
                        {
                            let t = col_c[i - j].product(pj, left)?;
                            next_p[i].combine(&t, &Q::one());
                        }
                    }
                    check_poly_limits(&next_p[i])?;
                }
                p = next_p;
            }
            let det = if m % 2 == 0 {
                p[m].clone()
            } else {
                p[m].scaled(&-Q::one())
            };
            Ok(det)
        }
    }
}

fn jacobian_minors(rows: &[Poly], n: usize, left: &mut usize) -> Result<Vec<Poly>> {
    let m = rows.len();
    let jac: Vec<Vec<Poly>> = rows
        .iter()
        .map(|g| (0..n).map(|i| g.derivative(i)).collect())
        .collect();
    let mut minors = Vec::new();
    for cols in combinations(n, m) {
        let sub: Vec<Vec<Poly>> = (0..m)
            .map(|r| cols.iter().map(|&c| jac[r][c].clone()).collect())
            .collect();
        minors.push(poly_det(&sub, left)?);
    }
    Ok(minors)
}

fn kkt_system(obj: &Poly, rows: &[Poly], n: usize) -> Vec<Poly> {
    let m = rows.len();
    let mut out = Vec::with_capacity(m + n);
    out.extend(rows.iter().cloned());
    for i in 0..n {
        let mut eq = obj.derivative(i);
        for (j, g) in rows.iter().enumerate() {
            let dg = g.derivative(i);
            if !dg.is_zero() {
                eq.shifted(&dg, Monomial::power(n + j, 1), &-Q::one());
            }
        }
        out.push(eq);
    }
    out
}

fn poly_pow(base: &Poly, exp: usize, left: &mut usize) -> Result<Poly> {
    let mut out = Poly::constant(Q::one());
    for _ in 0..exp {
        out = out.product(base, left)?;
        check_poly_limits(&out)?;
    }
    Ok(out)
}

fn leading_form(p: &Poly, deg: u32) -> Poly {
    let mut out = Poly::default();
    for (&m, c) in &p.0 {
        if m.degree() == deg {
            out.0.insert(m, c.clone());
        }
    }
    out
}

fn target_as_poly(p: &Problem) -> Result<Poly> {
    let (_, terms, den) = p.target.as_ref().ok_or(LIMIT)?;
    let mut poly = Poly::default();
    for (exps, c) in terms {
        let mut m = Monomial::ONE;
        let mut deg = 0u32;
        for (i, &k) in exps.iter().enumerate() {
            let k32 = u32::try_from(k).map_err(|_| LIMIT)?;
            deg = deg.saturating_add(k32);
            if deg > DEGREE {
                return Err(LIMIT.into());
            }
            if k32 > 0 {
                m = m.times(Monomial::power(i, k32));
            }
        }
        poly.add(m, Q::new(c.clone(), den.clone()));
    }
    check_poly_limits(&poly)?;
    Ok(poly)
}

fn dedup_rows(rows: Vec<Poly>) -> Vec<Poly> {
    let mut out: Vec<Poly> = Vec::new();
    let mut seen: Vec<Poly> = Vec::new();
    for r in rows {
        let Some((_, lc)) = r.0.last_key_value() else {
            continue;
        };
        let norm = r.scaled(&lc.recip());
        if !seen.contains(&norm) {
            seen.push(norm);
            out.push(r);
        }
    }
    out
}

impl KktProof {
    pub(super) fn verify(&self, p: &Problem, answer: &Answer, left: &mut usize) -> Result<()> {
        if !matches!(p.task, Goal::Minimum | Goal::Maximum)
            || !p.real_coordinates
            || !p.guards.is_empty()
            || p.finite.is_some()
            || p.space.is_some()
            || p.quotient.is_some()
        {
            return Err("invalid KKT problem".into());
        }
        let n = p.vars.len();
        let rows = dedup_rows(problem_rows_as_polys(p)?);
        let m = rows.len();
        if m == 0
            || m >= n
            || n + m > WIDTH
            || self.bound_half_degree == 0
            || self.bound_half_degree > 4
        {
            return Err("invalid KKT dimensions".into());
        }
        let obj = target_as_poly(p)?;
        // 1. Verify compactness certificate: P(x) = sum alpha_j g_j + sum beta g_j^{2k}
        // has degree 2d and positive-definite / strictly coercive degree-2d leading form.
        if self.bound_alpha.len() != m {
            return Err("invalid KKT boundedness weights".into());
        }
        let mut coercive = Poly::default();
        for (a_str, g) in self.bound_alpha.iter().zip(&rows) {
            let a = number(a_str)?;
            if !a.is_zero() {
                coercive.combine(g, &a);
            }
        }
        for (idx, exp, b_str) in &self.bound_powers {
            if *idx >= m || *exp < 2 || *exp % 2 != 0 || *exp > 8 {
                return Err("invalid KKT power term".into());
            }
            let b = number(b_str)?;
            if !b.is_zero() {
                let gp = poly_pow(&rows[*idx], *exp, left)?;
                coercive.combine(&gp, &b);
            }
        }
        let deg2 = (2 * self.bound_half_degree) as u32;
        if coercive.degree() != deg2 {
            return Err("KKT boundedness polynomial has wrong degree".into());
        }
        let lead = leading_form(&coercive, deg2);
        if self.bound_half_degree == 1 {
            let eps = number(self.bound_eps.as_deref().ok_or("missing KKT margin")?)?;
            if !eps.is_positive() {
                return Err("non-positive KKT boundedness margin".into());
            }
            let two = Q::from_integer(Int::from(2));
            let mut mat = vec![vec![Q::zero(); n]; n];
            for (m_mon, c) in &lead.0 {
                let pw: Vec<(usize, u32)> = m_mon.powers().collect();
                match pw.as_slice() {
                    [(i, 2)] => mat[*i][*i] += c,
                    [(i, 1), (j, 1)] => {
                        let half = c / &two;
                        mat[*i][*j] += &half;
                        mat[*j][*i] += &half;
                    }
                    _ => return Err("invalid KKT quadratic form".into()),
                }
            }
            for (i, row) in mat.iter_mut().enumerate() {
                row[i] -= &eps;
            }
            if !squares::semidefinite(&mat, left)? {
                return Err("KKT quadratic form is not positive definite".into());
            }
        } else {
            if self.bound_forms.len() < n {
                return Err("insufficient KKT coercive forms".into());
            }
            let mut l_rows = Vec::with_capacity(self.bound_forms.len());
            let mut sum_forms = Poly::default();
            for (c_str, l_strs) in &self.bound_forms {
                let c = number(c_str)?;
                if !c.is_positive() || l_strs.len() != n {
                    return Err("invalid KKT coercive form".into());
                }
                let l_q: Vec<Q> = l_strs.iter().map(|s| number(s)).collect::<Result<_>>()?;
                let mut l_poly = Poly::default();
                for (i, coeff) in l_q.iter().enumerate() {
                    if !coeff.is_zero() {
                        l_poly.add(Monomial::power(i, 1), coeff.clone());
                    }
                }
                l_rows.push(l_q);
                let l_pow = poly_pow(&l_poly, deg2 as usize, left)?;
                sum_forms.combine(&l_pow, &c);
            }
            if !linear::nullspace(&l_rows)?.basis.is_empty() {
                return Err("KKT coercive forms do not span R^n".into());
            }
            if sum_forms != lead {
                return Err("KKT coercive leading form mismatch".into());
            }
        }
        // 2. Verify smoothness (LICQ): 1 = sum smooth_eq_j * g_j + sum smooth_minor_r * M_r.
        let minors = jacobian_minors(&rows, n, left)?;
        if self.smooth_eq.len() != m || self.smooth_minor.len() != minors.len() {
            return Err("invalid KKT smoothness certificate".into());
        }
        let mut one_sum = Poly::default();
        for (cof, g) in self.smooth_eq.iter().zip(&rows) {
            let w = sparse_to_poly(cof, n)?;
            if !w.is_zero() {
                one_sum.combine(&w.product(g, left)?, &Q::one());
            }
        }
        for (cof, minor) in self.smooth_minor.iter().zip(&minors) {
            let w = sparse_to_poly(cof, n)?;
            if !w.is_zero() {
                one_sum.combine(&w.product(minor, left)?, &Q::one());
            }
        }
        if one_sum != Poly::constant(Q::one()) {
            return Err("invalid KKT smoothness identity".into());
        }
        // 3. Verify complete RUR on KKT equations.
        let kkt_rows = kkt_system(&obj, &rows, n);
        if self.rur.is_nullstellensatz() {
            return Err("empty KKT critical set".into());
        }
        self.rur.verify_polys(&kkt_rows, n + m, left)?;
        // 4. Evaluate objective on every real KKT point and check answer.
        let (best_val, best_pts) = evaluate_kkt_extrema(&self.rur, &obj, n, p.task, left)?;
        let expected_val = best_val.number(left)?;
        match answer {
            Answer::AlgebraicExtremum { value, example } => {
                if value != &expected_val || example.len() != n {
                    return Err("KKT algebraic extremum value mismatch".into());
                }
                let matched = best_pts.iter().any(|pt| {
                    p.vars
                        .iter()
                        .zip(pt)
                        .all(|(name, coord)| example.get(name) == Some(coord))
                });
                if !matched {
                    return Err("KKT algebraic extremum witness mismatch".into());
                }
            }
            Answer::Extremum {
                value,
                example,
                identity: Some(BoundIdentity::Critical),
            } => {
                if expected_val.polynomial.len() != 2
                    || &expected_val.lower != value
                    || example.len() != n
                {
                    return Err("KKT rational extremum value mismatch".into());
                }
                let matched = best_pts.iter().any(|pt| {
                    p.vars.iter().zip(pt).all(|(name, coord)| {
                        coord.polynomial.len() == 2 && example.get(name) == Some(&coord.lower)
                    })
                });
                if !matched {
                    return Err("KKT rational extremum witness mismatch".into());
                }
            }
            _ => return Err("invalid KKT answer kind".into()),
        }
        Ok(())
    }

    pub(super) fn lean(&self, _p: &Problem, _a: &Answer, _left: &mut usize) -> Result<String> {
        Err("multivariate KKT critical points have no Lean export".into())
    }
}

fn evaluate_kkt_extrema(
    rur: &RurProof,
    obj: &Poly,
    n: usize,
    task: Goal,
    left: &mut usize,
) -> Result<(Real, Vec<Vec<AlgebraicNumber>>)> {
    let f_q: Vec<Q> = rur.f.iter().map(|s| number(s)).collect::<Result<_>>()?;
    let g1_q: Vec<Q> = rur.g1.iter().map(|s| number(s)).collect::<Result<_>>()?;
    let gxs_q: Vec<Vec<Q>> = rur
        .gxs
        .iter()
        .map(|g| g.iter().map(|s| number(s)).collect::<Result<Vec<_>>>())
        .collect::<Result<_>>()?;
    let f_int = uni_integral(&f_q);
    let quots: Vec<Quotient> = (0..n).map(|k| quotient_from_q(&gxs_q[k], &g1_q)).collect();
    let (obj_num, obj_den) = rur_eval_poly(obj, &f_q, &g1_q, &gxs_q, left)?;
    let obj_quot = quotient_from_q(&obj_num, &obj_den);
    let alphas = real::roots(&f_int, left)?;
    if alphas.is_empty() {
        return Err("no real KKT critical points".into());
    }
    let mut known_obj = vec![];
    let mut known_coord: Vec<Vec<(questions::Poly, Vec<Real>)>> = vec![vec![]; n];
    let mut best: Option<Real> = None;
    let mut winners: Vec<Vec<AlgebraicNumber>> = Vec::new();
    for mut alpha in alphas {
        let mut val = obj_quot.value(&mut alpha, &mut known_obj, left)?;
        let ord = match best.as_mut() {
            None => Ordering::Greater,
            Some(b) => {
                let c = val.compare(b, left)?;
                if task == Goal::Minimum {
                    c.reverse()
                } else {
                    c
                }
            }
        };
        if ord != Ordering::Less {
            let mut pt = Vec::with_capacity(n);
            for k in 0..n {
                pt.push(
                    quots[k]
                        .value(&mut alpha, &mut known_coord[k], left)?
                        .number(left)?,
                );
            }
            if ord == Ordering::Greater {
                best = Some(val);
                winners = vec![pt];
            } else {
                winners.push(pt);
            }
        }
    }
    Ok((best.unwrap(), winners))
}

struct CompactCert {
    half_degree: usize,
    alpha: Vec<String>,
    powers: Vec<(usize, usize, String)>,
    eps: Option<String>,
    forms: Vec<(String, Vec<String>)>,
}

fn find_compact_cert(rows: &[Poly], n: usize, left: &mut usize) -> Result<Option<CompactCert>> {
    let m = rows.len();
    // Strategy 1: Quadratic compactness (d = 1) using linear combination of deg<=2 rows
    // plus squares of linear rows.
    let deg2_rows: Vec<usize> = (0..m).filter(|&i| rows[i].degree() == 2).collect();
    let lin_rows: Vec<usize> = (0..m).filter(|&i| rows[i].degree() == 1).collect();
    if !deg2_rows.is_empty() && deg2_rows.len() <= 4 {
        let mut candidates: Vec<Vec<i64>> = Vec::new();
        for &i in &deg2_rows {
            for sgn in [1i64, -1] {
                let mut w = vec![0i64; m];
                w[i] = sgn;
                candidates.push(w);
            }
        }
        if deg2_rows.len() > 1 {
            for mask in 0..(1usize << deg2_rows.len()) {
                let mut w = vec![0i64; m];
                for (bit, &idx) in deg2_rows.iter().enumerate() {
                    w[idx] = if (mask >> bit) & 1 == 0 { 1 } else { -1 };
                }
                candidates.push(w);
            }
        }
        let two = Q::from_integer(Int::from(2));
        for w in candidates {
            for use_lin in [false, true] {
                if use_lin && lin_rows.is_empty() {
                    continue;
                }
                let mut p = Poly::default();
                for (i, &wi) in w.iter().enumerate() {
                    if wi != 0 {
                        p.combine(&rows[i], &Q::from_integer(Int::from(wi)));
                    }
                }
                let mut powers = Vec::new();
                if use_lin {
                    for &li in &lin_rows {
                        let gp = poly_pow(&rows[li], 2, left)?;
                        p.combine(&gp, &Q::one());
                        powers.push((li, 2, "1".into()));
                    }
                }
                if p.degree() != 2 {
                    continue;
                }
                let lead = leading_form(&p, 2);
                let mut mat = vec![vec![Q::zero(); n]; n];
                for (m_mon, c) in &lead.0 {
                    let pw: Vec<(usize, u32)> = m_mon.powers().collect();
                    match pw.as_slice() {
                        [(i, 2)] => mat[*i][*i] += c,
                        [(i, 1), (j, 1)] => {
                            let half = c / &two;
                            mat[*i][*j] += &half;
                            mat[*j][*i] += &half;
                        }
                        _ => {}
                    }
                }
                for denom in [2i64, 16, 1024] {
                    let eps = Q::new(Int::one(), Int::from(denom));
                    let mut shifted = mat.clone();
                    for (i, row) in shifted.iter_mut().enumerate() {
                        row[i] -= &eps;
                    }
                    if squares::semidefinite(&shifted, left)? {
                        return Ok(Some(CompactCert {
                            half_degree: 1,
                            alpha: w.iter().map(ToString::to_string).collect(),
                            powers,
                            eps: Some(eps.to_string()),
                            forms: vec![],
                        }));
                    }
                }
            }
        }
    }
    // Strategy 2: Higher even-degree diagonal + linear-slice compactness (d in 2..=4).
    for (idx, g) in rows.iter().enumerate() {
        let deg = g.degree() as usize;
        if !(4..=8).contains(&deg) || deg % 2 != 0 {
            continue;
        }
        let d = deg / 2;
        for sgn in [1i64, -1] {
            let lead = leading_form(g, deg as u32).scaled(&Q::from_integer(Int::from(sgn)));
            // Check if every term of `lead` is a pure x_i^{2d} with positive coefficient.
            let mut pure = Vec::new();
            let mut ok = true;
            for (m_mon, c) in &lead.0 {
                let pw: Vec<(usize, u32)> = m_mon.powers().collect();
                if let [(var, exp)] = pw.as_slice() {
                    if *exp == deg as u32 && c.is_positive() {
                        let mut v = vec![Q::zero(); n];
                        v[*var] = Q::one();
                        pure.push((c.clone(), v));
                        continue;
                    }
                }
                ok = false;
                break;
            }
            if !ok || pure.is_empty() {
                continue;
            }
            let mut powers = Vec::new();
            let mut forms = pure;
            if forms.len() < n {
                for &li in &lin_rows {
                    let lin = leading_form(&rows[li], 1);
                    let mut v = vec![Q::zero(); n];
                    for (m_mon, c) in &lin.0 {
                        if let Some((var, 1)) = m_mon.powers().next() {
                            v[var] = c.clone();
                        }
                    }
                    forms.push((Q::one(), v));
                    powers.push((li, deg, "1".into()));
                }
            }
            let l_rows: Vec<Vec<Q>> = forms.iter().map(|(_, v)| v.clone()).collect();
            if forms.len() >= n && linear::nullspace(&l_rows)?.basis.is_empty() {
                let mut alpha = vec!["0".to_string(); m];
                alpha[idx] = sgn.to_string();
                let forms_str = forms
                    .into_iter()
                    .map(|(c, v)| (c.to_string(), v.iter().map(ToString::to_string).collect()))
                    .collect();
                return Ok(Some(CompactCert {
                    half_degree: d,
                    alpha,
                    powers,
                    eps: None,
                    forms: forms_str,
                }));
            }
        }
    }
    Ok(None)
}

/// Attempt exact KKT / Lagrange-multiplier optimization on a smooth compact
/// equality-constrained multivariate real polynomial model.
pub(super) fn kkt_extremum(p: &Problem, left: &mut usize) -> Result<Option<(Answer, Projection)>> {
    if !matches!(p.task, Goal::Minimum | Goal::Maximum)
        || !p.real_coordinates
        || !p.guards.is_empty()
        || p.finite.is_some()
        || p.space.is_some()
        || p.quotient.is_some()
        || p.vars.len() < 2
        || p.vars.len() > 5
        || p.rows.is_empty()
        || !may(Rule::Grobner)
    {
        return Ok(None);
    }
    let n = p.vars.len();
    let rows = match problem_rows_as_polys(p) {
        Ok(r) => dedup_rows(r),
        Err(_) => return Ok(None),
    };
    let m = rows.len();
    if m == 0 || m >= n || m > 3 || n + m > WIDTH {
        return Ok(None);
    }
    let obj = match target_as_poly(p) {
        Ok(o) => o,
        Err(_) => return Ok(None),
    };
    // 1. Compactness certificate.
    let Some(compact) = find_compact_cert(&rows, n, left)? else {
        return Ok(None);
    };
    // 2. Smoothness (LICQ) certificate via Nullstellensatz on constraints + Jacobian minors.
    let minors = jacobian_minors(&rows, n, left)?;
    let mut smooth_sys = rows.clone();
    smooth_sys.extend(minors.iter().cloned());
    let smooth_basis = match Basis::compute(n, smooth_sys, left) {
        Ok(b) => b,
        Err(e) if e == "budget exhausted" => return Err(e),
        Err(_) => return Ok(None),
    };
    if !smooth_basis.has_one() {
        return Ok(None);
    }
    let Some(smooth_mults) = smooth_basis.multipliers(&Poly::constant(Q::one()), left)? else {
        return Ok(None);
    };
    let mut smooth_eq = vec![Vec::new(); m];
    let mut smooth_minor = vec![Vec::new(); minors.len()];
    let mut smooth_nodes = 256usize;
    for (idx, w) in smooth_mults {
        let Some(sp) = poly_to_sparse_checked(&w, n) else {
            return Ok(None);
        };
        smooth_nodes += sparse_wire_nodes(&sp);
        if smooth_nodes > 24_000 {
            return Ok(None);
        }
        if idx < m {
            smooth_eq[idx] = sp;
        } else {
            smooth_minor[idx - m] = sp;
        }
    }
    // 3. Solve KKT system via grevlex Gröbner basis + certified RUR.
    let kkt_rows = kkt_system(&obj, &rows, n);
    let kkt_basis = match Basis::compute(n + m, kkt_rows, left) {
        Ok(b) => b,
        Err(e) if e == "budget exhausted" => return Err(e),
        Err(_) => return Ok(None),
    };
    if kkt_basis.has_one() {
        return Ok(None);
    }
    let Some(qbasis) = kkt_basis.quotient_basis() else {
        return Ok(None);
    };
    let Some(rur) = find_rur(&kkt_basis, &qbasis, left)? else {
        return Ok(None);
    };
    let (best_val, best_pts) = match evaluate_kkt_extrema(&rur, &obj, n, p.task, left) {
        Ok(res) => res,
        Err(e) if e == "budget exhausted" => return Err(e),
        Err(_) => return Ok(None),
    };
    let val_num = best_val.number(left)?;
    let pt = &best_pts[0];
    let all_rational = val_num.polynomial.len() == 2 && pt.iter().all(|c| c.polynomial.len() == 2);
    let answer = if all_rational {
        Answer::Extremum {
            value: val_num.lower,
            example: p
                .vars
                .iter()
                .cloned()
                .zip(pt.iter().map(|c| c.lower.clone()))
                .collect(),
            identity: Some(BoundIdentity::Critical),
        }
    } else {
        Answer::AlgebraicExtremum {
            value: val_num,
            example: p.vars.iter().cloned().zip(pt.iter().cloned()).collect(),
        }
    };
    let kkt = KktProof {
        bound_half_degree: compact.half_degree,
        bound_alpha: compact.alpha,
        bound_powers: compact.powers,
        bound_eps: compact.eps,
        bound_forms: compact.forms,
        smooth_eq,
        smooth_minor,
        rur,
    };
    let proof = Projection {
        kkt: Some(Box::new(kkt)),
        ..Projection::default()
    };
    Ok(Some((answer, proof)))
}

/// Attempt multivariate `Determine` or `Image` via grevlex Gröbner normal form
/// and quotient-ring minimal polynomial, producing a standard `Projection`
/// certificate (verifiable natively and in Lean 4.37.1).
pub(super) fn project(p: &Problem, left: &mut usize) -> Result<Option<(Answer, Projection)>> {
    if !matches!(p.task, Goal::Determine | Goal::Image)
        || p.rows.is_empty()
        || p.finite.is_some()
        || p.space.is_some()
        || p.quotient.is_some()
        || !p.guards.is_empty()
        || !may(Rule::Grobner)
    {
        return Ok(None);
    }
    let Some((_, target_terms, target_den)) = p.target.as_ref() else {
        return Ok(None);
    };
    let n = p.vars.len();
    let rows = problem_rows_as_polys(p)?;
    let mut target_poly = Poly::default();
    for (exps, c) in target_terms {
        let mut m = Monomial::ONE;
        let mut deg = 0u32;
        for (i, &k) in exps.iter().enumerate() {
            let k32 = u32::try_from(k).map_err(|_| LIMIT)?;
            deg = deg.saturating_add(k32);
            if deg > DEGREE {
                return Ok(None);
            }
            if k32 > 0 {
                m = m.times(Monomial::power(i, k32));
            }
        }
        target_poly.add(m, Q::new(c.clone(), target_den.clone()));
    }
    let basis = match Basis::compute(n, rows, left) {
        Ok(b) => b,
        Err(e) if e == "budget exhausted" => return Err(e),
        Err(_) => return Ok(None),
    };
    if basis.has_one() {
        // Inconsistent system: Image is empty (with identity 1 = sum h_i g_i);
        // Determine requires a witness so inconsistent Determine stays None.
        if p.task == Goal::Image {
            let Some(mults) = basis.multipliers(&Poly::constant(Q::one()), left)? else {
                return Ok(None);
            };
            let mut multipliers = vec![Vec::new(); p.rows.len() + 1];
            for (idx, w) in mults {
                multipliers[idx] = poly_to_sparse_with_t(&w, n);
            }
            let proof = Projection {
                multipliers,
                ..Projection::default()
            };
            let answer = Answer::Image {
                values: vec![],
                examples: vec![],
            };
            proof.check(p, &answer, left)?;
            return Ok(Some((answer, proof)));
        }
        return Ok(None);
    }

    // Fast path for Determine: check if NF_G(target) is a rational constant `c`!
    let nf = basis.normal_form(target_poly.clone(), left)?;
    if nf.0.keys().all(|&m| m == Monomial::ONE) {
        let c = nf.get(Monomial::ONE);
        let mut diff = target_poly.clone();
        diff.add(Monomial::ONE, -&c);
        // diff = sum_i h_i * row_i => (t - c) = 1*(t - target) + sum_i h_i * row_i
        if let Some(mults) = basis.multipliers(&diff, left)? {
            // Find a witness point (rational via RUR or model_point, or quadratic if real_coordinates).
            let rur_pts = rur_rational_points(p, &basis, left)?;
            let example = find_witness_for_value(p, &rur_pts, &target_poly, &c, left)?;
            if let Some(example) = example {
                let mut multipliers = vec![Vec::new(); p.rows.len() + 1];
                for (idx, w) in mults {
                    multipliers[idx] = poly_to_sparse_with_t(&w, n);
                }
                multipliers[p.rows.len()] = vec![(vec![0; n + 1], "1".into())];
                let proof = Projection {
                    multipliers,
                    powers: vec![1],
                    ..Projection::default()
                };
                let answer = if p.task == Goal::Determine {
                    Answer::Determined {
                        value: c.to_string(),
                        example,
                    }
                } else {
                    Answer::Image {
                        values: vec![c.to_string()],
                        examples: vec![example],
                    }
                };
                proof.check(p, &answer, left)?;
                return Ok(Some((answer, proof)));
            }
        }
    }

    // Zero-dimensional Image via minimal polynomial of M_target!
    if p.task == Goal::Image {
        if let Some(qbasis) = basis.quotient_basis() {
            let m_target = basis.mul_matrix(&qbasis, &target_poly, left)?;
            let mu = minpoly_of_one(&m_target, &qbasis, left)?;
            // mu(target_poly) == 0 in Q[x]/I => mu(target_poly) = sum h_i g_i
            // And mu(t) - mu(target_poly) = q(t, x) * (t - target_poly)!
            let mu_at_target = eval_uni_at_poly(&mu, &target_poly, left)?;
            if let Some(mults) = basis.multipliers(&mu_at_target, left)? {
                // Compute exact quotient q(t, x) = (mu(t) - mu(target)) / (t - target)
                // = sum_{k>=1} mu[k] * sum_{j=0}^{k-1} t^j * target^{k-1-j}.
                let q_tx = diff_quotient_t(&mu, &target_poly, n, left)?;
                let mut multipliers = vec![Vec::new(); p.rows.len() + 1];
                for (idx, w) in mults {
                    multipliers[idx] = poly_to_sparse_with_t(&w, n);
                }
                multipliers[p.rows.len()] = q_tx;
                // Extract rational roots & check completeness using projection::propose_from_poly!
                let roots_q = projection::candidates(&mu, left)?;
                let mut residual = projection::primitive(&mu);
                let mut powers = vec![];
                let mut possible = vec![];
                for r in &roots_q {
                    let mut pw = 0;
                    while residual.len() > 1 {
                        let Some(d) =
                            questions::divide(&residual, &[-r.numer(), r.denom().clone()])
                        else {
                            break;
                        };
                        residual = d;
                        pw += 1;
                    }
                    if pw > 0 {
                        powers.push(pw);
                        possible.push(r.clone());
                    }
                }
                let mut positive_factor = vec![];
                if residual.len() > 1
                    && p.real_coordinates
                    && real::roots(&residual, left)?.is_empty()
                {
                    let lead = residual.last().unwrap().clone();
                    let monic: Vec<Q> = residual
                        .iter()
                        .map(|c| Q::new(c.clone(), lead.clone()))
                        .collect();
                    positive_factor = monic.iter().map(ToString::to_string).collect();
                    residual = vec![Int::one()];
                }
                if residual.len() == 1 && (!possible.is_empty() || !positive_factor.is_empty()) {
                    // Hoist RUR computation once outside the loop over all image values.
                    let rur_pts = rur_rational_points(p, &basis, left)?;
                    let mut examples = Vec::with_capacity(possible.len());
                    let mut all_found = true;
                    for val in &possible {
                        if let Some(ex) =
                            find_witness_for_value(p, &rur_pts, &target_poly, val, left)?
                        {
                            examples.push(ex);
                        } else {
                            all_found = false;
                            break;
                        }
                    }
                    if all_found {
                        let answer = Answer::Image {
                            values: possible.iter().map(ToString::to_string).collect(),
                            examples,
                        };
                        let proof = Projection {
                            multipliers,
                            powers,
                            positive_factor,
                            ..Projection::default()
                        };
                        proof.check(p, &answer, left)?;
                        return Ok(Some((answer, proof)));
                    }
                }
            }
        }
    }
    Ok(None)
}

fn poly_to_sparse_with_t(p: &Poly, n: usize) -> Sparse {
    let mut map: BTreeMap<Vec<usize>, Q> = BTreeMap::new();
    for (m, c) in &p.0 {
        let mut exps = vec![0usize; n + 1];
        for (i, k) in m.powers() {
            exps[i] = k as usize;
        }
        map.insert(exps, c.clone());
    }
    map.into_iter().map(|(e, c)| (e, c.to_string())).collect()
}

/// Sparse polynomial in `(x_0, ..., x_{n-1}, t)` equal to
/// `(mu(t) - mu(target)) / (t - target)`.
fn diff_quotient_t(mu: &[Q], target: &Poly, n: usize, left: &mut usize) -> Result<Sparse> {
    let deg = mu.len().saturating_sub(1);
    let mut target_pows = vec![Poly::constant(Q::one())];
    for _ in 1..deg {
        target_pows.push(target_pows.last().unwrap().product(target, left)?);
    }
    let mut acc: BTreeMap<Vec<usize>, Q> = BTreeMap::new();
    for k in 1..=deg {
        let c = &mu[k];
        if c.is_zero() {
            continue;
        }
        for j in 0..k {
            let p_pow = &target_pows[k - 1 - j];
            for (m, coeff) in &p_pow.0 {
                let mut exps = vec![0usize; n + 1];
                for (i, e) in m.powers() {
                    exps[i] = e as usize;
                }
                exps[n] = j;
                *acc.entry(exps).or_insert_with(Q::zero) += c * coeff;
            }
        }
    }
    acc.retain(|_, c| !c.is_zero());
    Ok(acc.into_iter().map(|(e, c)| (e, c.to_string())).collect())
}

/// Extract all exact rational solutions of a zero-dimensional basis once via RUR.
fn rur_rational_points(p: &Problem, basis: &Basis, left: &mut usize) -> Result<Vec<Vec<Q>>> {
    let mut out = Vec::new();
    if let Some(qbasis) = basis.quotient_basis() {
        if let Some(rur) = find_rur(basis, &qbasis, left)? {
            let pts = rur_real_points(&rur, p, left)?;
            for pt in pts {
                if let Some(qs) = pt
                    .iter()
                    .map(|r| r.exact().cloned())
                    .collect::<Option<Vec<_>>>()
                {
                    if p.satisfies(&qs) {
                        out.push(qs);
                    }
                }
            }
        }
    }
    Ok(out)
}

fn find_witness_for_value(
    p: &Problem,
    rur_pts: &[Vec<Q>],
    target_poly: &Poly,
    val: &Q,
    left: &mut usize,
) -> Result<Option<BTreeMap<String, String>>> {
    // 1. Match against precomputed exact rational RUR solutions in O(1) RUR solves.
    for qs in rur_pts {
        if eval_poly_at_q(target_poly, qs) == *val {
            return Ok(Some(
                p.vars
                    .iter()
                    .cloned()
                    .zip(qs.iter().map(ToString::to_string))
                    .collect(),
            ));
        }
    }
    // 2. Fallback: specialization on the original equations if target already constant.
    if let Some(pt) = projection::model_point(p, left)? {
        if eval_poly_at_q(target_poly, &pt) == *val {
            return Ok(Some(
                p.vars
                    .iter()
                    .cloned()
                    .zip(pt.into_iter().map(|q| q.to_string()))
                    .collect(),
            ));
        }
    }
    Ok(None)
}

fn eval_poly_at_q(poly: &Poly, pt: &[Q]) -> Q {
    let mut sum = Q::zero();
    for (m, c) in &poly.0 {
        let mut term = c.clone();
        for (i, k) in m.powers() {
            term *= pt[i].pow(k as i32);
        }
        sum += term;
    }
    sum
}
