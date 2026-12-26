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
    /// No point, or no least value.
    Nothing,
    Unsure,
}

/// Every row ends with its right side, which is not negative. The cost ends
/// with a zero.
pub(super) fn best(rows: &[Vec<Q>], cost: &[Q], left: &mut usize) -> Result<Corner> {
    let Some(basic) = walk(rows, cost, left)? else {
        return Ok(Corner::Unsure);
    };
    let Some(basic) = basic else {
        return Ok(Corner::Nothing);
    };
    let found = proved(rows, cost, &basic, left)?;
    Ok(found.map_or(Corner::Unsure, Corner::Best))
}

/// The columns where a walk with floats ends. The number n + i stands for a
/// row i that the others imply. The inner None says that there is no end.
fn walk(rows: &[Vec<Q>], cost: &[Q], left: &mut usize) -> Result<Option<Option<Vec<usize>>>> {
    let (m, n) = (rows.len(), cost.len() - 1);
    let scaled = |r: &[Q]| -> Vec<f64> {
        let r: Vec<f64> = r.iter().map(|q| q.to_f64().unwrap_or(f64::NAN)).collect();
        let top = r.iter().fold(f64::MIN_POSITIVE, |a, x| a.max(x.abs()));
        r.iter().map(|x| x / top).collect()
    };
    let mut t: Vec<Vec<f64>> = rows.iter().map(|r| scaled(r)).collect();
    let sums = (0..=n).map(|j| -t.iter().map(|r| r[j]).sum::<f64>());
    let sums = sums.collect();
    t.extend([sums, scaled(cost)]);
    if t.iter().flatten().any(|x| !x.is_finite()) {
        return Ok(None);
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
                return Ok(Some(None));
            };
            turn(&mut t, i, j);
            std::mem::swap(&mut basic[i], &mut free[j]);
            steps -= 1;
            if steps == 0 {
                return Ok(None);
            }
        }
        if goal > m {
            break;
        }
        match t[m][n].abs() {
            x if x > 1e-6 => return Ok(Some(None)),
            x if x > 1e-8 => return Ok(None),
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
    Ok(Some(Some(basic)))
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
    let (y, dy) = solved(&turned(&a), &right, &turned(&back), left)?;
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

fn times(a: u64, b: u64) -> u64 {
    let v = u128::from(a) * u128::from(b);
    let v = (v as u64 & P) + (v >> 61) as u64;
    if v < P {
        v
    } else {
        v - P
    }
}

fn residue(v: &Int) -> u64 {
    v.mod_floor(&Int::from(P)).to_u64().unwrap()
}

/// The inverse of a square table modulo P.
fn inverse(a: &[Vec<Int>], left: &mut usize) -> Result<Option<Vec<Vec<u64>>>> {
    let n = a.len();
    spend(left, n * n + n * n * n / 16)?;
    let mut t: Vec<Vec<u64>> = a.iter().map(|r| r.iter().map(residue).collect()).collect();
    let mut order: Vec<usize> = (0..n).collect();
    for k in 0..n {
        let Some(i) = (k..n).find(|&i| t[i][k] != 0) else {
            return Ok(None);
        };
        t.swap(i, k);
        order.swap(i, k);
        let by = std::mem::replace(&mut t[k][k], 1);
        let by = Int::from(by).modinv(&Int::from(P)).map(|v| residue(&v));
        let by = by.unwrap();
        t[k].iter_mut().for_each(|x| *x = times(*x, by));
        let own = std::mem::take(&mut t[k]);
        for r in t.iter_mut().filter(|r| r.get(k).is_some_and(|x| *x != 0)) {
            let by = P - std::mem::take(&mut r[k]);
            for (x, y) in r.iter_mut().zip(&own).filter(|p| *p.1 != 0) {
                *x = (*x + times(by, *y)) % P;
            }
        }
        t[k] = own;
    }
    // Rows that changed places are columns of the inverse that do.
    let mut out = vec![vec![0; n]; n];
    for (out, r) in out.iter_mut().zip(&t) {
        order.iter().zip(r).for_each(|(&j, x)| out[j] = *x);
    }
    Ok(Some(out))
}

/// The only x with A*x = b, as whole numbers over a common divisor. `back` is
/// the inverse of A modulo P, and each round gives one more digit.
fn solved(
    a: &[Vec<Int>],
    b: &[Int],
    back: &[Vec<u64>],
    left: &mut usize,
) -> Result<(Vec<Int>, Int)> {
    let n = a.len();
    let mut rest = b.to_vec();
    let (mut x, mut base) = (vec![Int::zero(); n], Int::one());
    loop {
        spend(left, 2 * n * n + n)?;
        let low: Vec<u64> = rest.iter().map(residue).collect();
        let sum = |r: &Vec<u64>| {
            r.iter()
                .zip(&low)
                .fold(0, |s, (a, b)| (s + times(*a, *b)) % P)
        };
        let digit: Vec<u64> = back.iter().map(sum).collect();
        for (v, r) in rest.iter_mut().zip(a) {
            for (a, d) in r.iter().zip(&digit).filter(|p| !p.0.is_zero()) {
                *v -= a * d;
            }
            *v /= P;
        }
        for (x, d) in x.iter_mut().zip(&digit) {
            *x += &base * d;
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
