//! Small tables of exact numbers.
use super::{
    number::Field,
    polynomial::{simplest, Poly},
    spend,
};
use crate::{Int, Rational as Q, Result};
use num_traits::{One, Zero};

pub(in crate::goal) type Table = Vec<Vec<Poly>>;

pub(super) fn turned(a: &Table) -> Table {
    let width = a.first().map_or(0, Vec::len);
    (0..width)
        .map(|j| a.iter().map(|r| r[j].clone()).collect())
        .collect()
}

pub(super) fn times(field: &Field, a: &Table, b: &Table, left: &mut usize) -> Result<Table> {
    let width = b.first().map_or(0, Vec::len);
    spend(left, 8 * a.len() * b.len() * width)?;
    let entry = |r: &Vec<Poly>, j: usize| {
        let mut sum = Poly::default();
        for (x, y) in r
            .iter()
            .zip(b)
            .filter(|(x, y)| !x.is_zero() && !y[j].is_zero())
        {
            sum.combine(&field.times(x, &y[j]), &Q::one());
        }
        field.reduce(sum)
    };
    Ok(a.iter()
        .map(|r| (0..width).map(|j| entry(r, j)).collect())
        .collect())
}

/// a + c * b
pub(super) fn plus(field: &Field, a: &Table, c: &Poly, b: &Table) -> Table {
    let entry = |(x, y): (&Poly, &Poly)| {
        let mut sum = x.clone();
        sum.combine(&field.times(c, y), &Q::one());
        field.reduce(sum)
    };
    a.iter()
        .zip(b)
        .map(|(r, s)| r.iter().zip(s).map(entry).collect())
        .collect()
}

pub(super) fn unit(n: usize) -> Table {
    let entry = |i, j| Poly::constant(if i == j { Q::one() } else { Q::zero() });
    (0..n)
        .map(|i| (0..n).map(|j| entry(i, j)).collect())
        .collect()
}

pub(super) fn vanishes(a: &Table) -> bool {
    a.iter().flatten().all(Poly::is_zero)
}

/// None if the table has no inverse.
pub(in crate::goal) fn inverse(
    field: &Field,
    a: &Table,
    left: &mut usize,
) -> Result<Option<Table>> {
    let n = a.len();
    spend(left, 16 * n * n * n)?;
    let mut rows: Table = a
        .iter()
        .zip(unit(n))
        .map(|(r, u)| r.iter().cloned().chain(u).collect())
        .collect();
    for k in 0..n {
        let Some(p) = (k..n).find(|&i| !rows[i][k].is_zero()) else {
            return Ok(None);
        };
        rows.swap(k, p);
        let Some(by) = field.inverse(&rows[k][k]) else {
            return Ok(None);
        };
        rows[k].iter_mut().for_each(|x| *x = field.times(x, &by));
        let pivot = rows[k].clone();
        for (_, row) in rows
            .iter_mut()
            .enumerate()
            .filter(|(i, r)| *i != k && !r[k].is_zero())
        {
            let c = row[k].scaled(&-Q::one());
            for (x, y) in row.iter_mut().zip(&pivot).filter(|(_, y)| !y.is_zero()) {
                x.combine(&field.times(&c, y), &Q::one());
                *x = field.reduce(std::mem::take(x));
            }
        }
    }
    Ok(Some(rows.into_iter().map(|mut r| r.split_off(n)).collect()))
}

/// The exact number behind a computed one: a fraction, or a root of a short
/// quadratic equation. Callers check what they build from it.
pub(super) fn number(field: &mut Field, v: f64) -> Option<Poly> {
    let near = 1e-10 * v.abs().max(1.0);
    let short = simplest(v - near, v + near).filter(|q| q.denom() < &Int::from(1 << 16));
    short
        .map(Poly::constant)
        .or_else(|| super::place::read(field, v))
}
