//! The best corner of a linear program: the least c*x with A*x = b and
//! x >= 0. Floats walk to a corner, and whole numbers prove that it is the
//! best one. So nothing depends on a rounding error.
use super::{spend, Result, Q};
use crate::{
    goal::squares::{Dice, FAST},
    Int,
};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// The base of the digits, a prime.
const P: u64 = (1 << 61) - 1;
/// Smaller entries of a scaled table count as zero.
const NEAR: f64 = 1e-9;

pub(super) enum Corner {
    /// The point, and the multipliers of the rows that prove it best.
    Best([Vec<Q>; 2]),
    /// Certified Farkas multipliers `w` proving `w^T A <= 0` and `w^T b > 0`.
    Infeasible(Vec<Q>),
    /// No least value (unbounded).
    Nothing,
    Unsure,
}

enum Walk {
    Optimal(Vec<usize>),
    Infeasible(Vec<usize>, Vec<i32>),
    Unbounded,
    Unsure,
}

/// Every row ends with its right side, which is not negative. The cost ends
/// with a zero.
pub(super) fn best(rows: &[Vec<Q>], cost: &[Q], left: &mut usize) -> Result<Corner> {
    match walk(rows, cost, left)? {
        Walk::Unsure => Ok(Corner::Unsure),
        Walk::Unbounded => Ok(Corner::Nothing),
        Walk::Infeasible(basic, row_exps) => {
            let found = proved_infeasible(rows, cost.len() - 1, &basic, &row_exps, left)?;
            Ok(found.map_or(Corner::Unsure, Corner::Infeasible))
        }
        Walk::Optimal(basic) => {
            let found = proved(rows, cost, &basic, left)?;
            Ok(found.map_or(Corner::Unsure, Corner::Best))
        }
    }
}

/// Scale a row by an exact power of two `2^(-exp)` so its largest entry lies in
/// `[1, 2)`. Returning `exp` keeps the Phase-I artificial weights exact.
fn scale_pow2(r: &[Q]) -> (Vec<f64>, i32) {
    let vals: Vec<f64> = r.iter().map(|q| q.to_f64().unwrap_or(f64::NAN)).collect();
    let top = vals.iter().fold(0.0f64, |a, x| a.max(x.abs()));
    if !top.is_finite() || top == 0.0 {
        return (vals, 0);
    }
    let exp = (top.log2().floor() as i32).clamp(-512, 512);
    let factor = 2.0f64.powi(-exp);
    (vals.into_iter().map(|x| x * factor).collect(), exp)
}

/// The columns where a walk with floats ends. The number n + i stands for a
/// row i that the others imply.
fn walk(rows: &[Vec<Q>], cost: &[Q], left: &mut usize) -> Result<Walk> {
    let (m, n) = (rows.len(), cost.len() - 1);
    let mut t: Vec<Vec<f64>> = Vec::with_capacity(m + 2);
    let mut row_exps: Vec<i32> = Vec::with_capacity(m);
    for r in rows {
        let (scaled_row, exp) = scale_pow2(r);
        t.push(scaled_row);
        row_exps.push(exp);
    }
    let sums: Vec<f64> = (0..=n)
        .map(|j| -t.iter().map(|r| r[j]).sum::<f64>())
        .collect();
    let (cost_row, _) = scale_pow2(cost);
    t.extend([sums, cost_row]);
    if t.iter().flatten().any(|x| !x.is_finite()) {
        return Ok(Walk::Unsure);
    }
    t.iter_mut().for_each(|r| r.push(0.0));
    let mut dice = Dice::new(1);
    let mut basic: Vec<usize> = (n..n + m).collect();
    let mut free: Vec<usize> = (0..n).collect();
    for goal in [m, m + 1] {
        // Where many corners share a place, a small push to every row keeps
        // the walk from going round in circles.
        t[..m].iter_mut().for_each(|r| r[n + 1] = 1.0 + dice.unit());
        let mut steps = 16 * (m + n);
        loop {
            spend(left, (m + 2) * (n + 2) / FAST + 1)?;
            let open = (0..n).filter(|&j| free[j] < n && t[goal][j] < -NEAR);
            let Some(j) = open.min_by(|&a, &b| t[goal][a].total_cmp(&t[goal][b])) else {
                break;
            };
            let ends = (0..m).filter(|&i| t[i][j] > NEAR);
            let step = |i: usize, k: usize| t[i][k].max(0.0) / t[i][j];
            let least = ends
                .clone()
                .map(|i| step(i, n))
                .fold(f64::INFINITY, f64::min);
            let ends = ends.filter(|&i| step(i, n) <= least + NEAR);
            let top = ends.clone().map(|i| t[i][j]).fold(0.0, f64::max);
            // Of the rows that end the step, the one that the push ends first,
            // without a division by a small number.
            let ends = ends.filter(|&i| t[i][j] > 0.01 * top);
            let first = |a: &usize, b: &usize| step(*a, n + 1).total_cmp(&step(*b, n + 1));
            let Some(i) = ends.min_by(first) else {
                // Phase I is bounded below by 0; an unbounded pivot there is numerical noise.
                return Ok(if goal == m {
                    Walk::Unsure
                } else {
                    Walk::Unbounded
                });
            };
            turn(&mut t, i, j);
            std::mem::swap(&mut basic[i], &mut free[j]);
            steps -= 1;
            if steps == 0 {
                return Ok(Walk::Unsure);
            }
        }
        if goal > m {
            break;
        }
        match t[m][n].abs() {
            x if x > 1e-6 => return Ok(Walk::Infeasible(basic, row_exps)),
            x if x > 1e-8 => return Ok(Walk::Unsure),
            _ => {}
        }
        for i in (0..m).filter(|&i| basic[i] >= n).collect::<Vec<_>>() {
            spend(left, (m + 2) * (n + 2) / FAST + 1)?;
            let open = (0..n).filter(|&j| free[j] < n && t[i][j].abs() > 1e-7);
            if let Some(j) = open.max_by(|&a, &b| t[i][a].abs().total_cmp(&t[i][b].abs())) {
                turn(&mut t, i, j);
                std::mem::swap(&mut basic[i], &mut free[j]);
            }
        }
    }
    Ok(Walk::Optimal(basic))
}

/// Exchange the unknown of row i for that of column j.
fn turn(t: &mut [Vec<f64>], i: usize, j: usize) {
    let by = std::mem::replace(&mut t[i][j], 1.0);
    t[i].iter_mut().for_each(|x| *x /= by);
    let own = std::mem::take(&mut t[i]);
    for r in t.iter_mut().filter(|r| r.get(j).is_some_and(|x| *x != 0.0)) {
        let by = std::mem::take(&mut r[j]);
        for (x, y) in r.iter_mut().zip(&own).filter(|p| *p.1 != 0.0) {
            let v = *x - by * y;
            *x = if v.abs() < 1e-13 { 0.0 } else { v };
        }
    }
    t[i] = own;
}

/// Exact Phase-I Farkas proof via Dixon p-adic lifting from the float Phase-I
/// basis: finds integer multipliers `w` with `w^T A <= 0` and `w^T b > 0`.
fn proved_infeasible(
    rows: &[Vec<Q>],
    n: usize,
    basic: &[usize],
    row_exps: &[i32],
    left: &mut usize,
) -> Result<Option<Vec<Q>>> {
    let m = rows.len();
    spend(left, (m + 1) * (n + 1))?;
    let whole = |r: &[Q]| -> (Vec<Int>, Int) {
        let by = r.iter().fold(Int::one(), |a, q| a.lcm(q.denom()));
        (
            r.iter().map(|q| q.numer() * (&by / q.denom())).collect(),
            by,
        )
    };
    let (rows_z, scale): (Vec<_>, Vec<_>) = rows.iter().map(|r| whole(r)).unzip();
    let columns: Vec<usize> = basic.iter().copied().filter(|&j| j < n).collect();
    let mut is_art = vec![false; m];
    for &b in basic {
        if b >= n && b - n < m {
            is_art[b - n] = true;
        }
    }
    let lines: Vec<usize> = (0..m).filter(|&i| !is_art[i]).collect();
    let art: Vec<usize> = (0..m).filter(|&i| is_art[i]).collect();
    if art.is_empty() || lines.len() != columns.len() {
        return Ok(None);
    }
    let max_exp = art.iter().map(|&i| row_exps[i]).max().unwrap();
    if art.iter().any(|&i| max_exp - row_exps[i] > 64) {
        return Ok(None);
    }
    let lcm_scale = art.iter().fold(Int::one(), |acc, &i| acc.lcm(&scale[i]));
    let z_art: Vec<Int> = art
        .iter()
        .map(|&i| (Int::one() << ((max_exp - row_exps[i]) as u32)) * (&lcm_scale / &scale[i]))
        .collect();
    let mut z_all = vec![Int::zero(); m];
    if lines.is_empty() {
        for (&i, z) in art.iter().zip(z_art) {
            z_all[i] = z;
        }
    } else {
        let a: Vec<Vec<Int>> = lines
            .iter()
            .map(|&i| columns.iter().map(|&j| rows_z[i][j].clone()).collect())
            .collect();
        let Some(back) = inverse(&a, left)? else {
            return Ok(None);
        };
        let rhs: Vec<Int> = columns
            .iter()
            .map(|&j| {
                -art.iter()
                    .zip(&z_art)
                    .map(|(&i, z)| z * &rows_z[i][j])
                    .sum::<Int>()
            })
            .collect();
        let k = lines.len();
        let (z_lines, dz) = solved(&turned(&a), &rhs, &turned_flat(&back, k), left)?;
        if !dz.is_positive() {
            return Ok(None);
        }
        for (&i, z) in lines.iter().zip(z_lines) {
            z_all[i] = z;
        }
        for (&i, z) in art.iter().zip(&z_art) {
            z_all[i] = z * &dz;
        }
    }
    spend(left, m * (n + 1))?;
    // Exact Farkas verification: `w^T A <= 0` for all columns and `w^T b > 0`.
    let rhs_sum: Int = (0..m).map(|i| &z_all[i] * &rows_z[i][n]).sum();
    if !rhs_sum.is_positive() {
        return Ok(None);
    }
    if (0..n).any(|j| {
        (0..m)
            .map(|i| &z_all[i] * &rows_z[i][j])
            .sum::<Int>()
            .is_positive()
    }) {
        return Ok(None);
    }
    // Emit primitive integer Farkas multipliers `w[i] = (z_all[i] * scale[i]) / gcd`.
    let w_int: Vec<Int> = (0..m).map(|i| &z_all[i] * &scale[i]).collect();
    let g = w_int.iter().fold(Int::zero(), |acc, v| acc.gcd(v));
    if g.is_zero() {
        return Ok(None);
    }
    Ok(Some(
        w_int.into_iter().map(|v| Q::from_integer(v / &g)).collect(),
    ))
}

/// The corner in exact numbers, if it is one and no other is better.
fn proved(
    rows: &[Vec<Q>],
    cost: &[Q],
    basic: &[usize],
    left: &mut usize,
) -> Result<Option<[Vec<Q>; 2]>> {
    let (m, n) = (rows.len(), cost.len() - 1);
    spend(left, (m + 1) * (n + 1))?;
    let whole = |r: &[Q]| -> (Vec<Int>, Int) {
        let by = r.iter().fold(Int::one(), |a, q| a.lcm(q.denom()));
        (
            r.iter().map(|q| q.numer() * (&by / q.denom())).collect(),
            by,
        )
    };
    let (rows, scale): (Vec<_>, Vec<_>) = rows.iter().map(|r| whole(r)).unzip();
    let (cost, price) = whole(cost);
    let columns: Vec<usize> = basic.iter().copied().filter(|&j| j < n).collect();
    let lines: Vec<usize> = (0..m).filter(|i| !basic.contains(&(n + i))).collect();
    let a: Vec<Vec<Int>> = lines
        .iter()
        .map(|&i| columns.iter().map(|&j| rows[i][j].clone()).collect())
        .collect();
    let Some(back) = inverse(&a, left)? else {
        return Ok(None);
    };
    let right: Vec<Int> = lines.iter().map(|&i| rows[i][n].clone()).collect();
    let (x, dx) = solved(&a, &right, &back, left)?;
    if x.iter().any(Signed::is_negative) {
        return Ok(None);
    }
    let right: Vec<Int> = columns.iter().map(|&j| cost[j].clone()).collect();
    let k = lines.len();
    let (y, dy) = solved(&turned(&a), &right, &turned_flat(&back, k), left)?;
    spend(left, (m + n) * lines.len())?;
    let sum = |i: usize| -> Int { columns.iter().zip(&x).map(|(&j, x)| &rows[i][j] * x).sum() };
    let reached = |j: usize| -> Int { lines.iter().zip(&y).map(|(&i, y)| &rows[i][j] * y).sum() };
    if (0..m).any(|i| sum(i) != &rows[i][n] * &dx) || (0..n).any(|j| reached(j) > &cost[j] * &dy) {
        return Ok(None);
    }
    let mut out = [vec![Q::zero(); n], vec![Q::zero(); m]];
    for (j, x) in columns.iter().zip(x) {
        out[0][*j] = Q::new(x, dx.clone());
    }
    for (i, y) in lines.iter().zip(y) {
        out[1][*i] = Q::new(y * &scale[*i], &dy * &price);
    }
    Ok(Some(out))
}

fn turned<T: Clone>(a: &[Vec<T>]) -> Vec<Vec<T>> {
    let row = |j: usize| a.iter().map(|r| r[j].clone()).collect();
    (0..a.len()).map(row).collect()
}

fn turned_flat(a: &[u64], n: usize) -> Vec<u64> {
    let mut out = vec![0u64; n * n];
    for i in 0..n {
        for j in 0..n {
            out[j * n + i] = a[i * n + j];
        }
    }
    out
}

#[inline]
fn add_m61(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P {
        s - P
    } else {
        s
    }
}

#[inline]
fn times(a: u64, b: u64) -> u64 {
    let v = u128::from(a) * u128::from(b);
    let v = (v as u64 & P) + (v >> 61) as u64;
    if v < P {
        v
    } else {
        v - P
    }
}

#[inline]
fn pow_m61(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = times(acc, base);
        }
        base = times(base, base);
        exp >>= 1;
    }
    acc
}

#[inline]
fn residue(v: &Int, p_big: &Int) -> u64 {
    if let Some(x) = v.to_i64() {
        return x.rem_euclid(P as i64) as u64;
    }
    v.mod_floor(p_big).to_u64().unwrap()
}

/// The inverse of a square table modulo P, stored row-major in a flat buffer.
fn inverse(a: &[Vec<Int>], left: &mut usize) -> Result<Option<Vec<u64>>> {
    let n = a.len();
    spend(left, n * n + n * n * n / 16)?;
    let p_big = Int::from(P);
    let mut t = vec![0u64; n * n];
    for (i, row) in a.iter().enumerate() {
        for (j, v) in row.iter().enumerate() {
            t[i * n + j] = residue(v, &p_big);
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    let mut own = vec![0u64; n];
    for k in 0..n {
        let Some(i) = (k..n).find(|&i| t[i * n + k] != 0) else {
            return Ok(None);
        };
        if i != k {
            for j in 0..n {
                t.swap(i * n + j, k * n + j);
            }
            order.swap(i, k);
        }
        let piv = std::mem::replace(&mut t[k * n + k], 1);
        let inv_piv = pow_m61(piv, P - 2);
        let row_k = &mut t[k * n..(k + 1) * n];
        for x in row_k.iter_mut() {
            *x = times(*x, inv_piv);
        }
        own.copy_from_slice(row_k);
        for r in 0..n {
            if r == k {
                continue;
            }
            let r_off = r * n;
            let entry = t[r_off + k];
            if entry == 0 {
                continue;
            }
            t[r_off + k] = 0;
            let by = P - entry;
            let row_r = &mut t[r_off..r_off + n];
            for (x, &y) in row_r.iter_mut().zip(&own) {
                if y != 0 {
                    *x = add_m61(*x, times(by, y));
                }
            }
        }
    }
    // Rows that changed places are columns of the inverse that do.
    let mut out = vec![0u64; n * n];
    for i in 0..n {
        let src = &t[i * n..(i + 1) * n];
        let dst = &mut out[i * n..(i + 1) * n];
        for (&j, &x) in order.iter().zip(src) {
            dst[j] = x;
        }
    }
    Ok(Some(out))
}

/// The only x with A*x = b, as whole numbers over a common divisor. `back` is
/// the flat row-major inverse of A modulo P, and each round gives one more digit.
fn solved(a: &[Vec<Int>], b: &[Int], back: &[u64], left: &mut usize) -> Result<(Vec<Int>, Int)> {
    let n = a.len();
    let p_big = Int::from(P);
    let mut rest = b.to_vec();
    let mut low = vec![0u64; n];
    let mut digit = vec![0u64; n];
    let (mut x, mut base) = (vec![Int::zero(); n], Int::one());
    loop {
        spend(left, 2 * n * n + n)?;
        for (dst, v) in low.iter_mut().zip(&rest) {
            *dst = residue(v, &p_big);
        }
        for i in 0..n {
            let row = &back[i * n..(i + 1) * n];
            let mut s = 0u64;
            for (&a, &b) in row.iter().zip(&low) {
                if a != 0 && b != 0 {
                    s = add_m61(s, times(a, b));
                }
            }
            digit[i] = s;
        }
        for (v, r) in rest.iter_mut().zip(a) {
            for (a, &d) in r.iter().zip(&digit) {
                if !a.is_zero() && d != 0 {
                    *v -= a * d;
                }
            }
            *v /= P;
        }
        for (x, &d) in x.iter_mut().zip(&digit) {
            if d != 0 {
                *x += &base * d;
            }
        }
        base *= P;
        let Some((x, by)) = short(&x, &base) else {
            continue;
        };
        let sum = |r: &Vec<Int>| -> Int { r.iter().zip(&x).map(|(a, x)| a * x).sum() };
        if a.iter().zip(b).all(|(r, b)| sum(r) == b * &by) {
            return Ok((x, by));
        }
    }
}

/// Whole numbers over a common divisor with these residues modulo `base`, if
/// they are so short that this is hardly chance.
fn short(x: &[Int], base: &Int) -> Option<(Vec<Int>, Int)> {
    let mut out: Vec<Int> = vec![];
    let mut by = Int::one();
    for v in x {
        let (mut a, mut b) = (base.clone(), (v * &by).mod_floor(base));
        let (mut s, mut t) = (Int::zero(), Int::one());
        while 2 * b.bits() > base.bits() {
            let (q, r) = a.div_rem(&b);
            (a, b) = (b, r);
            (s, t) = (t.clone(), s - q * t);
        }
        if b.bits() + t.bits() + 16 > base.bits() {
            return None;
        }
        if t.is_negative() {
            (b, t) = (-b, -t);
        }
        out.iter_mut().for_each(|x| *x *= &t);
        out.push(b);
        by *= t;
    }
    Some((out, by))
}
