//! Incremental projection and exact batch factorization share a column update.
//!
//! Batch exact rational factorization uses Steward / Dulmage-Mendelsohn
//! component decomposition, Mersenne-61 (`2^61 - 1`) modular pivot discovery,
//! Wang (1981) rational reconstruction, Dixon (1982) p-adic lifting for large
//! entries, and deterministic exact verification.
use crate::{Int, Nat, Rational, Result};
use indexmap::IndexMap;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::ops::{Mul, Sub};

const M61: u64 = (1u64 << 61) - 1;
/// `floor(sqrt((M61 - 1) / 2))` for Wang (1981) rational reconstruction mod M61.
const WANG_M61_BOUND: i128 = 1_073_741_823;

#[derive(Debug, Clone)]
pub struct Factor<T> {
    pub ports: Vec<usize>,
    pub weights: Vec<Vec<T>>,
    pub queries: Vec<Option<Vec<T>>>,
}

pub struct Kernel {
    pub pivots: Vec<usize>,
    pub free: Vec<usize>,
    pub basis: Vec<Vec<Rational>>,
}

trait Arithmetic {
    type T: Clone + Zero + Mul<Output = Self::T> + Sub<Output = Self::T>;
    fn reduce(&self, x: Self::T) -> Self::T;
    fn inverse(&self, x: &Self::T) -> Result<Self::T>;
}

pub(crate) struct Exact;
impl Arithmetic for Exact {
    type T = Rational;
    fn reduce(&self, x: Rational) -> Rational {
        x
    }
    fn inverse(&self, x: &Rational) -> Result<Rational> {
        Ok(x.recip())
    }
}

struct Modular<'a>(&'a Int);
impl Arithmetic for Modular<'_> {
    type T = Int;
    fn reduce(&self, x: Int) -> Int {
        x.mod_floor(self.0)
    }
    fn inverse(&self, x: &Int) -> Result<Int> {
        x.modinv(self.0)
            .ok_or_else(|| "non-invertible pivot".into())
    }
}

#[inline]
fn add_m61(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= M61 {
        s - M61
    } else {
        s
    }
}

#[inline]
fn sub_m61(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        M61 - (b - a)
    }
}

#[inline]
fn mul_m61(a: u64, b: u64) -> u64 {
    let prod = (a as u128) * (b as u128);
    let lo = (prod & (M61 as u128)) as u64;
    let hi = (prod >> 61) as u64;
    add_m61(lo, hi)
}

fn pow_m61(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_m61(acc, base);
        }
        base = mul_m61(base, base);
        exp >>= 1;
    }
    acc
}

fn inv_m61(a: u64) -> Option<u64> {
    (a != 0).then(|| pow_m61(a, M61 - 2))
}

fn int_mod_m61(x: &Int) -> u64 {
    if let Some(v) = x.to_i64() {
        let r = v.rem_euclid(M61 as i64);
        return r as u64;
    }
    let p = Int::from(M61);
    x.mod_floor(&p).to_u64().unwrap_or(0)
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Wang (1981) rational reconstruction modulo `2^61 - 1` using pure `i128` EEA.
fn wang_m61(u: u64) -> Option<Rational> {
    if u == 0 {
        return Some(Rational::zero());
    }
    if u == 1 {
        return Some(Rational::one());
    }
    if u == M61 - 1 {
        return Some(-Rational::one());
    }
    let (mut r0, mut r1) = (M61 as i128, u as i128);
    let (mut t0, mut t1) = (0i128, 1i128);
    while r1 > WANG_M61_BOUND {
        let q = r0 / r1;
        let r2 = r0 - q * r1;
        let t2 = t0 - q * t1;
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t1 = t2;
    }
    if t1 == 0 || t1.abs() > WANG_M61_BOUND {
        return None;
    }
    let (n, d) = if t1 < 0 { (-r1, -t1) } else { (r1, t1) };
    if gcd_i128(n.abs(), d) != 1 {
        return None;
    }
    if n.rem_euclid(M61 as i128) != ((u as i128) * d).rem_euclid(M61 as i128) {
        return None;
    }
    Some(Rational::new(Int::from(n as i64), Int::from(d as i64)))
}

/// Wang (1981) rational reconstruction modulo arbitrary `m` via extended Euclidean algorithm.
fn wang_big(u: &Int, m: &Int) -> Option<Rational> {
    if u.is_zero() {
        return Some(Rational::zero());
    }
    let bound = ((m - Int::one()) / Int::from(2)).sqrt();
    let (mut r0, mut r1) = (m.clone(), u.mod_floor(m));
    let (mut t0, mut t1) = (Int::zero(), Int::one());
    while r1 > bound {
        let (q, r2) = r0.div_rem(&r1);
        let t2 = &t0 - &q * &t1;
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t1 = t2;
    }
    if t1.is_zero() || t1.abs() > bound {
        return None;
    }
    let (n, d) = if t1.is_negative() {
        (-r1, -t1)
    } else {
        (r1, t1)
    };
    if !n.gcd(&d).is_one() {
        return None;
    }
    if n.mod_floor(m) != (u * &d).mod_floor(m) {
        return None;
    }
    Some(Rational::new(n, d))
}

fn invert_m61_matrix(mat: &[u64], n: usize) -> Option<Vec<u64>> {
    let mut a = mat.to_vec();
    let mut inv = vec![0u64; n * n];
    for i in 0..n {
        inv[i * n + i] = 1;
    }
    for col in 0..n {
        let piv = (col..n).find(|&r| a[r * n + col] != 0)?;
        if piv != col {
            for c in col..n {
                a.swap(col * n + c, piv * n + c);
            }
            for c in 0..n {
                inv.swap(col * n + c, piv * n + c);
            }
        }
        let inv_p = inv_m61(a[col * n + col])?;
        if inv_p != 1 {
            for c in col..n {
                a[col * n + c] = mul_m61(a[col * n + c], inv_p);
            }
            for c in 0..n {
                inv[col * n + c] = mul_m61(inv[col * n + c], inv_p);
            }
        }
        for r in 0..n {
            if r == col {
                continue;
            }
            let f = a[r * n + col];
            if f == 0 {
                continue;
            }
            a[r * n + col] = 0;
            for c in (col + 1)..n {
                let pc = a[col * n + c];
                if pc != 0 {
                    a[r * n + c] = sub_m61(a[r * n + c], mul_m61(f, pc));
                }
            }
            for c in 0..n {
                let ic = inv[col * n + c];
                if ic != 0 {
                    inv[r * n + c] = sub_m61(inv[r * n + c], mul_m61(f, ic));
                }
            }
        }
    }
    Some(inv)
}

/// Verify that `sum_k w[k] * int_rows[ports[k]][j] == target[j]` for every column `j`.
fn verify_integer_combo(
    w: &[Rational],
    ports: &[usize],
    int_rows: &[Vec<Int>],
    target: &[Int],
) -> bool {
    let mut common_den = Int::one();
    for x in w {
        if !x.is_zero() && !x.denom().is_one() {
            common_den = common_den.lcm(x.denom());
        }
    }
    let scaled: Vec<(usize, Int)> = w
        .iter()
        .enumerate()
        .filter(|(_, x)| !x.is_zero())
        .map(|(k, x)| {
            let num = if common_den.is_one() {
                x.numer().clone()
            } else {
                x.numer() * (&common_den / x.denom())
            };
            (ports[k], num)
        })
        .collect();
    let width = target.len();
    for j in 0..width {
        let mut lhs = Int::zero();
        for (row_idx, coeff) in &scaled {
            let v = &int_rows[*row_idx][j];
            if !v.is_zero() {
                lhs += coeff * v;
            }
        }
        let rhs = if common_den.is_one() {
            target[j].clone()
        } else {
            &common_den * &target[j]
        };
        if lhs != rhs {
            return false;
        }
    }
    true
}

/// Dixon (1982) p-adic lifting for a single left-solution `w * M = b` over `Q`,
/// verified across all `width` columns of `int_rows`.
fn dixon_lift_row(
    target_full: &[Int],
    pcols: &[usize],
    ports: &[usize],
    int_rows: &[Vec<Int>],
    inv_m: &[u64],
    max_steps: usize,
) -> Option<Vec<Rational>> {
    let r = ports.len();
    let mut rem: Vec<Int> = pcols.iter().map(|&c| target_full[c].clone()).collect();
    let mut x_acc = vec![Int::zero(); r];
    let p_big = Int::from(M61);
    let mut p_pow = Int::one();

    for step in 0..max_steps {
        let r_mod: Vec<u64> = rem.iter().map(int_mod_m61).collect();
        let mut d_mod = vec![0u64; r];
        for (j, &rv) in r_mod.iter().enumerate() {
            if rv == 0 {
                continue;
            }
            let row_slice = &inv_m[j * r..(j + 1) * r];
            for (c, &iv) in row_slice.iter().enumerate() {
                if iv != 0 {
                    d_mod[c] = add_m61(d_mod[c], mul_m61(rv, iv));
                }
            }
        }
        for (acc, &dv) in x_acc.iter_mut().zip(&d_mod) {
            if dv != 0 {
                *acc += &p_pow * Int::from(dv);
            }
        }
        p_pow *= &p_big;
        // Update residual: rem = (rem - d_mod * M) / p_big.
        for (c, &col) in pcols.iter().enumerate() {
            let mut sub = Int::zero();
            for (k, &dv) in d_mod.iter().enumerate() {
                if dv != 0 {
                    let mv = &int_rows[ports[k]][col];
                    if !mv.is_zero() {
                        sub += Int::from(dv) * mv;
                    }
                }
            }
            let diff = &rem[c] - sub;
            let (q, r_rem) = diff.div_rem(&p_big);
            if !r_rem.is_zero() {
                return None;
            }
            rem[c] = q;
        }
        // Attempt Wang reconstruction after step 0 (already handled by fast pass) and on powers of 2 or every step.
        if step >= 1 || rem.iter().all(Zero::is_zero) {
            if let Some(w) = x_acc
                .iter()
                .map(|x| wang_big(x, &p_pow))
                .collect::<Option<Vec<_>>>()
            {
                if verify_integer_combo(&w, ports, int_rows, target_full) {
                    return Some(w);
                }
            }
        }
    }
    None
}

/// Fast exact `linear::factor` via Mersenne-61 elimination, Wang (1981) rational
/// reconstruction, Dixon (1982) p-adic lifting, and deterministic exact verification.
/// Falls back to `None` if `M61` is an unlucky prime for any earliest minor.
fn factor_dixon(rows: &[Vec<Rational>], queries: &[Vec<Rational>]) -> Option<Factor<Rational>> {
    let m = rows.len();
    let k = queries.len();
    let width = rows.first().or_else(|| queries.first()).map_or(0, Vec::len);
    if m < 4 || width < 4 {
        return None;
    }

    // 1. Clear row denominators once into integer rows.
    let clear = |src: &[Vec<Rational>]| -> (Vec<Vec<Int>>, Vec<Int>) {
        let mut ints = Vec::with_capacity(src.len());
        let mut dens = Vec::with_capacity(src.len());
        for row in src {
            let mut d = Int::one();
            for x in row {
                if !x.denom().is_one() {
                    d = d.lcm(x.denom());
                }
            }
            let irow = if d.is_one() {
                row.iter().map(|x| x.numer().clone()).collect()
            } else {
                row.iter().map(|x| x.numer() * (&d / x.denom())).collect()
            };
            ints.push(irow);
            dens.push(d);
        }
        (ints, dens)
    };
    let (int_rows, den_rows) = clear(rows);
    let (int_queries, den_queries) = clear(queries);

    // 2. Column-by-column elimination modulo M61 (2^61 - 1).
    let total = m + k;
    let mut w_mod: Vec<Vec<u64>> = vec![Vec::new(); total];
    let mut ports: Vec<usize> = Vec::new();
    let mut pcols: Vec<usize> = Vec::new();
    let mut outside_mod = vec![false; k];
    let mut col_vals = vec![0u64; total];
    let mut residual = vec![0u64; total];

    for j in 0..width {
        if k == 0 && ports.len() == m {
            break;
        }
        for i in 0..m {
            col_vals[i] = int_mod_m61(&int_rows[i][j]);
        }
        for q in 0..k {
            col_vals[m + q] = int_mod_m61(&int_queries[q][j]);
        }
        for idx in 0..total {
            let mut v = col_vals[idx];
            for (&w, &p) in w_mod[idx].iter().zip(&ports) {
                let pv = col_vals[p];
                if w != 0 && pv != 0 {
                    v = sub_m61(v, mul_m61(w, pv));
                }
            }
            residual[idx] = v;
        }
        let Some(pivot) = residual[..m].iter().position(|&v| v != 0) else {
            for (miss, &r) in outside_mod.iter_mut().zip(&residual[m..]) {
                *miss |= r != 0;
            }
            continue;
        };
        let old: Vec<(usize, u64)> = w_mod[pivot]
            .iter()
            .copied()
            .enumerate()
            .filter(|(_, w)| *w != 0)
            .collect();
        let inv_piv = inv_m61(residual[pivot])?;
        for (row, &r) in w_mod.iter_mut().zip(&residual) {
            if r == 0 {
                row.push(0);
                continue;
            }
            let mult = mul_m61(r, inv_piv);
            for &(c, b) in &old {
                row[c] = sub_m61(row[c], mul_m61(mult, b));
            }
            row.push(mult);
        }
        ports.push(pivot);
        pcols.push(j);
    }

    let r = ports.len();
    let mut is_port = vec![None; m];
    for (slot, &p) in ports.iter().enumerate() {
        is_port[p] = Some(slot);
    }

    // Lazy M^{-1} mod M61: only computed if any row needs multi-step Dixon lifting (>10^9 entries).
    let mut inv_m_cache: Option<Vec<u64>> = None;
    let max_bits = int_rows
        .iter()
        .chain(&int_queries)
        .flat_map(|row| row.iter())
        .map(Int::bits)
        .max()
        .unwrap_or(1) as usize;
    let max_steps = (2 + (r * (max_bits + 16)) / 30).clamp(4, 64);

    let mut resolve_row =
        |target: &[Int], mod_weights: &[u64], row_limit: Option<usize>| -> Option<Vec<Rational>> {
            // Fast path: 1-prime Wang reconstruction on M61 weights + exact check.
            if let Some(w) = mod_weights
                .iter()
                .map(|&u| wang_m61(u))
                .collect::<Option<Vec<_>>>()
            {
                let early_ok = row_limit.is_none_or(|lim| {
                    w.iter()
                        .enumerate()
                        .all(|(slot, x)| x.is_zero() || ports[slot] < lim)
                });
                if early_ok && verify_integer_combo(&w, &ports, &int_rows, target) {
                    return Some(w);
                }
            }
            // Multi-step Dixon p-adic lifting for large numerators/denominators.
            if inv_m_cache.is_none() {
                let mut sub_m = Vec::with_capacity(r * r);
                for &p in &ports {
                    for &c in &pcols {
                        sub_m.push(int_mod_m61(&int_rows[p][c]));
                    }
                }
                inv_m_cache = Some(invert_m61_matrix(&sub_m, r)?);
            }
            let inv_m = inv_m_cache.as_deref().unwrap();
            let w = dixon_lift_row(target, &pcols, &ports, &int_rows, inv_m, max_steps)?;
            if let Some(lim) = row_limit {
                if w.iter()
                    .enumerate()
                    .any(|(slot, x)| !x.is_zero() && ports[slot] >= lim)
                {
                    return None;
                }
            }
            Some(w)
        };

    // 3. Reconstruct & deterministically verify every input row (proves rank == r and earliest ports!).
    let mut weights: Vec<Vec<Rational>> = Vec::with_capacity(m);
    for i in 0..m {
        if let Some(slot) = is_port[i] {
            let mut unit = vec![Rational::zero(); r];
            unit[slot] = Rational::one();
            weights.push(unit);
            continue;
        }
        let mut w = resolve_row(&int_rows[i], &w_mod[i], Some(i))?;
        for (slot, x) in w.iter_mut().enumerate() {
            if !x.is_zero() && den_rows[ports[slot]] != den_rows[i] {
                *x *= Rational::new(den_rows[ports[slot]].clone(), den_rows[i].clone());
            }
        }
        weights.push(w);
    }

    // 4. Reconstruct & verify every query row.
    // Since all input rows verified as combinations of `ports` and M is nonsingular mod M61,
    // rank(A) == r, so any query with `outside_mod[q] == true` is provably outside span(A).
    let mut q_out: Vec<Option<Vec<Rational>>> = Vec::with_capacity(k);
    for q in 0..k {
        if outside_mod[q] {
            q_out.push(None);
            continue;
        }
        let mut w = resolve_row(&int_queries[q], &w_mod[m + q], None)?;
        for (slot, x) in w.iter_mut().enumerate() {
            if !x.is_zero() && den_rows[ports[slot]] != den_queries[q] {
                *x *= Rational::new(den_rows[ports[slot]].clone(), den_queries[q].clone());
            }
        }
        q_out.push(Some(w));
    }

    // 5. Sort ports and permute columns identically to `factor_over`.
    if !ports.is_sorted() {
        let mut order: Vec<_> = (0..ports.len()).collect();
        order.sort_unstable_by_key(|i| ports[*i]);
        ports.sort_unstable();
        for row in &mut weights {
            *row = order.iter().map(|&i| row[i].clone()).collect();
        }
        for row in q_out.iter_mut().flatten() {
            *row = order.iter().map(|&i| row[i].clone()).collect();
        }
    }

    Some(Factor {
        ports,
        weights,
        queries: q_out,
    })
}

pub(crate) fn project(row: &[Rational], live: &[Rational]) -> Rational {
    row.iter()
        .zip(live)
        .filter(|(a, b)| !a.is_zero() && !b.is_zero())
        .map(|(a, b)| a * b)
        .sum()
}

fn extend<A: Arithmetic>(
    field: &A,
    weights: &mut [Vec<A::T>],
    ports: &mut Vec<usize>,
    values: &[A::T],
    sites: usize,
    outside: &mut [bool],
) -> Result<()> {
    let residual: Vec<_> = weights
        .iter()
        .zip(values)
        .map(|(row, value)| {
            let v = row
                .iter()
                .zip(ports.iter())
                .filter(|(w, i)| !w.is_zero() && !values[**i].is_zero())
                .fold(value.clone(), |sum, (w, &i)| {
                    sum - w.clone() * values[i].clone()
                });
            field.reduce(v)
        })
        .collect();
    let Some(pivot) = residual[..sites].iter().position(|v| !v.is_zero()) else {
        for (miss, r) in outside.iter_mut().zip(&residual[sites..]) {
            *miss |= !r.is_zero();
        }
        return Ok(());
    };
    // This correction vanishes on all previous columns.
    let old: Vec<_> = weights[pivot]
        .iter()
        .enumerate()
        .filter(|(_, w)| !w.is_zero())
        .map(|(j, w)| (j, w.clone()))
        .collect();
    let inverse = field.inverse(&residual[pivot])?;
    for (row, r) in weights.iter_mut().zip(residual) {
        if r.is_zero() {
            row.push(r);
            continue;
        }
        let k = field.reduce(r * inverse.clone());
        for (j, b) in &old {
            row[*j] = field.reduce(row[*j].clone() - k.clone() * b.clone());
        }
        row.push(k);
    }
    ports.push(pivot);
    Ok(())
}

pub(crate) fn observe(
    weights: &mut [Vec<Rational>],
    ports: &mut Vec<usize>,
    values: &[Rational],
) -> Result<()> {
    if ports.len() == weights.len() {
        return Ok(());
    }
    extend(&Exact, weights, ports, values, weights.len(), &mut [])
}

fn factor_over<A: Arithmetic>(
    field: A,
    rows: &[Vec<A::T>],
    queries: &[Vec<A::T>],
) -> Result<Factor<A::T>> {
    let width = rows.first().or_else(|| queries.first()).map_or(0, Vec::len);
    if !rows.iter().chain(queries).all(|row| row.len() == width) {
        return Err("inconsistent row widths".into());
    }
    let mut weights = vec![vec![]; rows.len() + queries.len()];
    let mut ports = Vec::new();
    let mut outside = vec![false; queries.len()];
    let mut values = Vec::with_capacity(weights.len());
    for j in 0..width {
        if queries.is_empty() && ports.len() == rows.len() {
            break;
        }
        values.clear();
        values.extend(rows.iter().chain(queries).map(|r| r[j].clone()));
        extend(
            &field,
            &mut weights,
            &mut ports,
            &values,
            rows.len(),
            &mut outside,
        )?;
    }
    if !ports.is_sorted() {
        let mut order: Vec<_> = (0..ports.len()).collect();
        order.sort_unstable_by_key(|i| ports[*i]);
        ports.sort_unstable();
        for row in &mut weights {
            *row = order.iter().map(|&i| row[i].clone()).collect();
        }
    }
    let queries = weights
        .split_off(rows.len())
        .into_iter()
        .zip(outside)
        .map(|(row, miss)| (!miss).then_some(row))
        .collect();
    Ok(Factor {
        ports,
        weights,
        queries,
    })
}

fn factor_exact_block(
    rows: &[Vec<Rational>],
    queries: &[Vec<Rational>],
) -> Result<Factor<Rational>> {
    let width = rows.first().or_else(|| queries.first()).map_or(0, Vec::len);
    if !rows.iter().chain(queries).all(|row| row.len() == width) {
        return Err("inconsistent row widths".into());
    }
    if let Some(exact) = factor_dixon(rows, queries) {
        return Ok(exact);
    }
    factor_over(Exact, rows, queries)
}

/// Express rows and optional queries using the earliest independent input rows.
pub fn factor(rows: &[Vec<Rational>], queries: &[Vec<Rational>]) -> Result<Factor<Rational>> {
    let n = rows.first().map_or(0, Vec::len);
    if n >= 4 && rows.len() >= 4 {
        if !rows.iter().chain(queries).all(|row| row.len() == n) {
            return Err("inconsistent row widths".into());
        }
        if let Some(blocks) = components(rows, n) {
            return factor_blocks(rows, queries, blocks);
        }
    }
    factor_exact_block(rows, queries)
}

#[derive(Default)]
struct Block {
    cols: Vec<usize>,
    rows: Vec<usize>,
}

// Each nonzero row connects its columns. Queries can span several
// components without coupling the choice of independent input rows.
fn components(rows: &[Vec<Rational>], n: usize) -> Option<Vec<Block>> {
    fn root(parent: &mut [usize], mut j: usize) -> usize {
        while parent[j] != j {
            parent[j] = parent[parent[j]];
            j = parent[j];
        }
        j
    }
    let mut parent: Vec<_> = (0..n).collect();
    let mut count = n;
    let mut active = Vec::new();
    for (i, row) in rows.iter().enumerate() {
        let mut cols = row
            .iter()
            .enumerate()
            .filter(|(_, x)| !x.is_zero())
            .map(|(j, _)| j);
        let Some(first) = cols.next() else { continue };
        active.push((i, first));
        let r = root(&mut parent, first);
        for j in cols {
            let other = root(&mut parent, j);
            if other != r {
                parent[other] = r;
                count -= 1;
                if count == 1 {
                    return None;
                }
            }
        }
    }
    let mut blocks = IndexMap::<usize, Block>::new();
    for (i, first) in active {
        blocks
            .entry(root(&mut parent, first))
            .or_default()
            .rows
            .push(i);
    }
    // Columns that vanish on every input need only one query check.
    for j in 0..n {
        let r = root(&mut parent, j);
        let key = if blocks.contains_key(&r) { r } else { n };
        blocks.entry(key).or_default().cols.push(j);
    }
    Some(blocks.into_values().collect())
}

fn factor_blocks(
    rows: &[Vec<Rational>],
    queries: &[Vec<Rational>],
    blocks: Vec<Block>,
) -> Result<Factor<Rational>> {
    let mut ports = vec![];
    let mut parts = vec![];
    for block in blocks {
        let restrict = |row: &Vec<Rational>| {
            block
                .cols
                .iter()
                .map(|&j| row[j].clone())
                .collect::<Vec<_>>()
        };
        let local = block
            .rows
            .iter()
            .map(|&i| restrict(&rows[i]))
            .collect::<Vec<_>>();
        let projected = queries.iter().map(restrict).collect::<Vec<_>>();
        let mut part = factor_exact_block(&local, &projected)?;
        for i in &mut part.ports {
            *i = block.rows[*i];
        }
        ports.extend_from_slice(&part.ports);
        parts.push((block.rows, part));
    }
    ports.sort_unstable();
    let mut weights = vec![vec![Rational::zero(); ports.len()]; rows.len()];
    let mut answers = vec![Some(vec![Rational::zero(); ports.len()]); queries.len()];
    for (indices, part) in parts {
        let slots = part
            .ports
            .iter()
            .map(|p| ports.binary_search(p).unwrap())
            .collect::<Vec<_>>();
        let scatter = |dst: &mut Vec<Rational>, src: Vec<Rational>| {
            for (&j, v) in slots.iter().zip(src) {
                dst[j] = v;
            }
        };
        for (i, row) in indices.into_iter().zip(part.weights) {
            scatter(&mut weights[i], row);
        }
        for (dst, src) in answers.iter_mut().zip(part.queries) {
            match (dst.as_mut(), src) {
                (Some(out), Some(row)) => scatter(out, row),
                _ => *dst = None,
            }
        }
    }
    Ok(Factor {
        ports,
        weights,
        queries: answers,
    })
}

/// Bareiss (1968) exact fraction-free integer determinant with sparse zero skipping.
#[allow(dead_code)]
pub(crate) fn bareiss_det(mat: &[Vec<Int>]) -> Int {
    let n = mat.len();
    if n == 0 {
        return Int::one();
    }
    let mut a = mat.to_vec();
    let mut sign = 1i8;
    let mut prev = Int::one();
    for k in 0..n {
        let Some(piv) = (k..n).find(|&r| !a[r][k].is_zero()) else {
            return Int::zero();
        };
        if piv != k {
            a.swap(k, piv);
            sign = -sign;
        }
        let diag = a[k][k].clone();
        for i in (k + 1)..n {
            let factor = a[i][k].clone();
            for j in (k + 1)..n {
                let mut val = &diag * &a[i][j];
                if !factor.is_zero() && !a[k][j].is_zero() {
                    val -= &factor * &a[k][j];
                }
                a[i][j] = if k == 0 { val } else { val / &prev };
            }
            a[i][k] = Int::zero();
        }
        prev = diag;
    }
    if sign < 0 {
        -a[n - 1][n - 1].clone()
    } else {
        a[n - 1][n - 1].clone()
    }
}

/// Tarjan (1972) linear-time Strongly Connected Components in reverse topological order
/// (sink components first, so solving sequentially resolves dependencies forward).
#[allow(dead_code)]
pub(crate) fn tarjan_scc(n: usize, adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct State<'a> {
        adj: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }
    fn strong(v: usize, s: &mut State<'_>) {
        let idx = s.index;
        s.indices[v] = Some(idx);
        s.lowlink[v] = idx;
        s.index += 1;
        s.stack.push(v);
        s.on_stack[v] = true;
        for &w in &s.adj[v] {
            if s.indices[w].is_none() {
                strong(w, s);
                s.lowlink[v] = s.lowlink[v].min(s.lowlink[w]);
            } else if s.on_stack[w] {
                s.lowlink[v] = s.lowlink[v].min(s.indices[w].unwrap());
            }
        }
        if s.lowlink[v] == idx {
            let mut comp = Vec::new();
            while let Some(w) = s.stack.pop() {
                s.on_stack[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            comp.sort_unstable();
            s.sccs.push(comp);
        }
    }
    let mut s = State {
        adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if s.indices[v].is_none() {
            strong(v, &mut s);
        }
    }
    s.sccs
}

/// Solve a square nonsingular system `A * x = b` over `Q` using Tarjan SCC
/// block-triangularization (Steward / Dulmage-Mendelsohn) + Dixon p-adic lifting.
#[allow(dead_code)]
pub(crate) fn solve_square_btf(a: &[Vec<Rational>], b: &[Rational]) -> Option<Vec<Rational>> {
    let n = a.len();
    if n == 0 {
        return Some(vec![]);
    }
    if b.len() != n || a.iter().any(|r| r.len() != n) {
        return None;
    }
    // Dependency graph: equation i depends on variable j when A[i][j] != 0.
    let mut adj = vec![Vec::new(); n];
    for (i, row) in a.iter().enumerate() {
        for (j, v) in row.iter().enumerate() {
            if i != j && !v.is_zero() {
                adj[i].push(j);
            }
        }
    }
    let sccs = tarjan_scc(n, &adj);
    let mut x = vec![Rational::zero(); n];
    let mut solved = vec![false; n];
    for comp in sccs {
        let k = comp.len();
        if k == 1 {
            let i = comp[0];
            let diag = &a[i][i];
            if diag.is_zero() {
                return solve_square_direct(a, b);
            }
            let mut rhs = b[i].clone();
            for (j, v) in a[i].iter().enumerate() {
                if j != i && !v.is_zero() {
                    rhs -= v * &x[j];
                }
            }
            x[i] = rhs / diag;
            solved[i] = true;
            continue;
        }
        // Build block system A_cc * x_c = b_c - sum_{j not in c} A_cj * x_j.
        let mut sub_a = vec![vec![Rational::zero(); k]; k];
        let mut sub_b = vec![Rational::zero(); k];
        for (bi, &row_i) in comp.iter().enumerate() {
            let mut rhs = b[row_i].clone();
            for (j, v) in a[row_i].iter().enumerate() {
                if !v.is_zero() && solved[j] {
                    rhs -= v * &x[j];
                }
            }
            sub_b[bi] = rhs;
            for (bj, &col_j) in comp.iter().enumerate() {
                sub_a[bi][bj] = a[row_i][col_j].clone();
            }
        }
        let sub_x = solve_square_direct(&sub_a, &sub_b)?;
        for (&idx, val) in comp.iter().zip(sub_x) {
            x[idx] = val;
            solved[idx] = true;
        }
    }
    Some(x)
}

fn solve_square_direct(a: &[Vec<Rational>], b: &[Rational]) -> Option<Vec<Rational>> {
    let n = a.len();
    // Solve A * x = b <=> x^T * A^T = b^T via exact `factor`.
    let cols: Vec<Vec<Rational>> = (0..n)
        .map(|j| (0..n).map(|i| a[i][j].clone()).collect())
        .collect();
    let res = factor(&cols, std::slice::from_ref(&b.to_vec())).ok()?;
    if res.ports.len() != n {
        return None;
    }
    res.queries.into_iter().next().flatten()
}

/// The caller supplies the field characteristic. A non-unit pivot is an error.
pub fn factor_mod(rows: &[Vec<Int>], queries: &[Vec<Int>], modulus: &Int) -> Result<Factor<Int>> {
    if modulus <= &Int::one() {
        return Err("expected a modulus of at least two".into());
    }
    factor_over(Modular(modulus), rows, queries)
}

pub fn nullspace(rows: &[Vec<Rational>]) -> Result<Kernel> {
    let n = rows.first().ok_or("expected at least one equation")?.len();
    if rows.iter().any(|r| r.len() != n) {
        return Err("inconsistent row widths".into());
    }
    let columns: Vec<_> = (0..n)
        .map(|i| rows.iter().map(|r| r[i].clone()).collect())
        .collect();
    let model = factor(&columns, &[])?;
    let mut free = Vec::new();
    let mut basis = Vec::new();
    for (i, row) in model.weights.into_iter().enumerate() {
        if model.ports.binary_search(&i).is_ok() {
            continue;
        }
        let mut v = vec![Rational::zero(); n];
        v[i] = Rational::one();
        for (&j, c) in model.ports.iter().zip(row) {
            v[j] = -c;
        }
        free.push(i);
        basis.push(v);
    }
    Ok(Kernel {
        pivots: model.ports,
        free,
        basis,
    })
}

/// Packed GF(2) elimination in insertion order, keyed by leading bit.
pub fn binary_span(rows: impl IntoIterator<Item = Nat>) -> IndexMap<u64, Nat> {
    let mut pivots = IndexMap::<u64, Nat>::new();
    for mut x in rows {
        while !x.is_zero() {
            let bit = x.bits() - 1;
            if let Some(y) = pivots.get(&bit) {
                x ^= y;
            } else {
                pivots.insert(bit, x);
                break;
            }
        }
    }
    pivots
}
