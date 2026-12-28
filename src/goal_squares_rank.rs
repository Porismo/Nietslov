//! Fits by a table of low rank. For points v and w in r dimensions the
//! objective is
//!   scale * sum over i and j of (v(i) . w(j) - table(i, j))^2 + rest.
//! The products v(i) . w(j) fill exactly the tables of rank at most r. The
//! nearest of these keeps the r widest directions of the given table, so the
//! least sum is that of the other squared widths.
use super::{
    number::Field,
    numeric::spectrum,
    polynomial::{simplest, Poly, Ring, Term},
    spend,
    table::{inverse, number, plus, times, turned, unit, vanishes, Table},
    wide::Wide,
    Statement,
};
use crate::{Rational as Q, Result};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(super) struct Fit {
    pub scale: Q,
    pub rest: Q,
    /// No more rows than columns.
    pub table: Vec<Vec<Q>>,
    /// The unknowns that hold the coordinates of each point.
    pub rows: Vec<Vec<usize>>,
    pub columns: Vec<Vec<usize>>,
}

fn product(a: usize, b: usize) -> Term {
    if a < b {
        vec![(a, 1), (b, 1)]
    } else {
        vec![(b, 1), (a, 1)]
    }
}

impl Fit {
    pub fn read(s: &Statement<Wide>, left: &mut usize) -> Result<Option<Self>> {
        if !(s.equal.is_empty() && s.least.is_empty() && s.apart.is_empty()) {
            return Ok(None);
        }
        let all = &s.objective;
        spend(left, all.0.len())?;
        // The squares of v(i, k) * w(j, k) tell the coordinates k apart.
        let mut near: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        let mut scale: Option<&Q> = None;
        for (m, c) in &all.0 {
            if let [(a, 2), (b, 2)] = m[..] {
                scale = Some(c);
                near.entry(a).or_default().insert(b);
                near.entry(b).or_default().insert(a);
            }
        }
        let Some(scale) = scale.filter(|c| c.is_positive()).cloned() else {
            return Ok(None);
        };
        let mut coordinates: Vec<[Vec<usize>; 2]> = vec![];
        let mut class: HashMap<usize, usize> = HashMap::new();
        for (a, others) in &near {
            if !class.contains_key(a) {
                let own = &near[others.first().unwrap()];
                let sides = [own, others].map(|s| s.iter().copied().collect::<Vec<_>>());
                sides.iter().flatten().for_each(|i| {
                    class.insert(*i, coordinates.len());
                });
                coordinates.push(sides);
            }
        }
        if class.len() != s.names.len() || coordinates[0].iter().any(|s| s.len() < 2) {
            return Ok(None);
        }
        // A product of four belongs to one pair of points. The first
        // coordinate names the points, and what all pairs of a point share
        // are its other coordinates.
        let mut shared: HashMap<usize, BTreeSet<usize>> = HashMap::new();
        for m in all.0.keys().filter(|m| m.len() == 4) {
            let (own, other): (Vec<usize>, Vec<usize>) =
                m.iter().map(|x| x.0).partition(|i| class[i] == 0);
            let ([a, b], [x, y]) = (&own[..], &other[..]) else {
                continue;
            };
            for (i, j) in [(*a, *b), (*b, *a)] {
                let pair = shared.entry(i * s.names.len() + j).or_default();
                pair.extend([*x, *y]);
            }
        }
        let point = |i: usize, partners: &[usize]| {
            let mut sets = partners.iter().map(|j| {
                shared
                    .get(&(i * s.names.len() + j))
                    .cloned()
                    .unwrap_or_default()
            });
            let first = sets.next().unwrap_or_default();
            let mut list: Vec<usize> = sets.fold(first, |a, b| &a & &b).into_iter().collect();
            list.push(i);
            list.sort_by_key(|i| class[i]);
            list
        };
        let [mut a, mut b] = coordinates[0].clone();
        if a.len() > b.len() {
            std::mem::swap(&mut a, &mut b);
        }
        let rows: Vec<Vec<usize>> = a.iter().map(|&i| point(i, &b)).collect();
        let columns: Vec<Vec<usize>> = b.iter().map(|&j| point(j, &a)).collect();
        if rows
            .iter()
            .chain(&columns)
            .any(|p| p.len() != coordinates.len())
        {
            return Ok(None);
        }
        // Expand this reading again: it has to be the whole objective.
        let half = (&scale * Q::from_integer((-2).into())).recip();
        let entry = |i: &usize, j: &usize| {
            all.0
                .get(&product(*i, *j))
                .map_or_else(Q::zero, |c| c * &half)
        };
        let table: Vec<Vec<Q>> = a
            .iter()
            .map(|i| b.iter().map(|j| entry(i, j)).collect())
            .collect();
        let mut sum = Wide::default();
        for (v, r) in rows.iter().zip(&table) {
            for (w, t) in columns.iter().zip(r) {
                let mut miss = Wide::constant(-t);
                v.iter()
                    .zip(w)
                    .for_each(|(i, j)| miss.add(product(*i, *j), Q::one()));
                sum.combine(&miss.product(&miss, left)?, &scale);
            }
        }
        let mut rest = all.clone();
        rest.combine(&sum, &-Q::one());
        Ok(rest.rational().map(|rest| Self {
            scale,
            rest,
            table,
            rows,
            columns,
        }))
    }

    /// The value at a point, if `cut` shows that none is better. The product
    /// has r directions, all at least as wide as the root of `cut`. What it
    /// misses lies at right angles to them and is nowhere wider than that.
    pub fn best(
        &self,
        field: &Field,
        x: &[Poly],
        cut: &Poly,
        left: &mut usize,
    ) -> Result<Option<Poly>> {
        let (v, w) = (at(x, &self.rows), at(x, &self.columns));
        let minus = Poly::constant(-Q::one());
        let miss = plus(
            field,
            &self.exact(),
            &minus,
            &times(field, &v, &turned(&w), left)?,
        );
        let mut value = Poly::constant(self.rest.clone());
        miss.iter()
            .flatten()
            .for_each(|m| value.combine(&field.times(m, m), &self.scale));
        let value = field.reduce(value);
        if vanishes(&miss) {
            return Ok(Some(value));
        }
        if !vanishes(&times(field, &turned(&miss), &v, left)?)
            || !vanishes(&times(field, &miss, &w, left)?)
        {
            return Ok(None);
        }
        let Some(turn) = inverse(field, &times(field, &turned(&v), &v, left)?, left)? else {
            return Ok(None);
        };
        let wide = plus(
            field,
            &times(field, &turned(&w), &w, left)?,
            &field.times(&minus, cut),
            &turn,
        );
        let square = times(field, &miss, &turned(&miss), left)?;
        let zero = vec![vec![Poly::default(); miss.len()]; miss.len()];
        let narrow = plus(
            field,
            &plus(field, &zero, cut, &unit(miss.len())),
            &minus,
            &square,
        );
        Ok((field.positive(&wide, left)? && field.positive(&narrow, left)?).then_some(value))
    }

    /// Why no other point is better: with the square S = A * A^T of the given
    /// table, neither this matrix `kept` nor `cut` + `kept` - S is negative
    /// along any direction. So along r directions S adds up to at most r * `cut`
    /// and the sum of the diagonal of `kept`. A table that is a product itself
    /// keeps all of S.
    pub fn weights(
        &self,
        field: &Field,
        x: &[Poly],
        cut: &Poly,
        left: &mut usize,
    ) -> Result<(Poly, Table)> {
        let (v, w) = (at(x, &self.rows), at(x, &self.columns));
        let (table, minus) = (self.exact(), Poly::constant(-Q::one()));
        let product = times(field, &v, &turned(&w), left)?;
        if vanishes(&plus(field, &table, &minus, &product)) {
            let square = times(field, &table, &turned(&table), left)?;
            return Ok((Poly::default(), square));
        }
        let turn = inverse(field, &times(field, &turned(&v), &v, left)?, left)?;
        let turn = turn.ok_or("invalid rank certificate")?;
        let wide = times(field, &turned(&w), &w, left)?;
        let wide = plus(field, &wide, &field.times(&minus, cut), &turn);
        let kept = times(field, &times(field, &v, &wide, left)?, &turned(&v), left)?;
        Ok((cut.clone(), kept))
    }

    fn exact(&self) -> Table {
        self.table
            .iter()
            .map(|r| r.iter().cloned().map(Poly::constant).collect())
            .collect()
    }

    /// Propose a best point and the cut between the kept and the lost widths.
    pub fn find(&self, field: &mut Field, left: &mut usize) -> Result<Option<(Vec<Poly>, Poly)>> {
        let (n, r) = (self.rows.len(), self.rows[0].len());
        let table = self.exact();
        let square = times(field, &table, &turned(&table), left)?;
        let near: Vec<f64> = square.iter().flatten().map(|p| field.float(p)).collect();
        spend(left, 64 * n * n * n)?;
        let mut widths = spectrum(&near, n);
        widths.reverse();
        let tie = 1e-9 * widths[0].0;
        let level = widths.get(r.min(n) - 1).map_or(0.0, |w| w.0);
        let (above, rest) =
            widths.split_at(widths.iter().position(|w| w.0 <= level + tie).unwrap_or(n));
        let level_set = &rest[..rest
            .iter()
            .position(|w| w.0 < level - tie)
            .unwrap_or(rest.len())];
        // Directions of equal width can be exchanged, so any of them will do.
        let mut kept = vec![];
        if !above.is_empty() {
            let Some(own) = basis(field, above) else {
                return Ok(None);
            };
            kept.extend(own);
        }
        if level > tie {
            let Some(own) = basis(field, level_set) else {
                return Ok(None);
            };
            kept.extend(own);
        }
        kept.truncate(r);
        let mut x = vec![Poly::default(); r * (n + self.columns.len())];
        if !kept.is_empty() {
            let v = turned(&kept);
            let Some(turn) = inverse(field, &times(field, &kept, &v, left)?, left)? else {
                return Ok(None);
            };
            let w = times(
                field,
                &times(field, &turned(&table), &v, left)?,
                &turn,
                left,
            )?;
            for (points, own) in [(&self.rows, &v), (&self.columns, &w)] {
                for (p, o) in points.iter().zip(own) {
                    p.iter().zip(o).for_each(|(i, y)| x[*i] = y.clone());
                }
            }
        }
        let next = widths.get(r).map_or(0.0, |w| w.0);
        let cut = if level - next <= tie {
            number(field, level)
        } else {
            simplest(next + (level - next) / 4.0, level - (level - next) / 4.0).map(Poly::constant)
        };
        Ok(cut.map(|cut| (x, cut)))
    }
}

/// The coordinates of some points.
fn at(x: &[Poly], points: &[Vec<usize>]) -> Table {
    let own = |p: &Vec<usize>| p.iter().map(|&i| x[i].clone()).collect();
    points.iter().map(own).collect()
}

/// Exact vectors that span the same directions as the computed ones, each one
/// alone at a place of its own.
fn basis(field: &mut Field, space: &[(f64, Vec<f64>)]) -> Option<Table> {
    let n = space[0].1.len();
    let mut rows: Vec<Vec<f64>> = space.iter().map(|s| s.1.clone()).collect();
    let mut taken = vec![];
    for k in 0..rows.len() {
        // The place where the open directions reach furthest.
        let reach = |j: usize| rows[k..].iter().map(|r| r[j] * r[j]).sum::<f64>();
        let most = (0..n)
            .filter(|j| !taken.contains(j))
            .map(reach)
            .fold(0.0, f64::max);
        let j = (0..n).find(|&j| !taken.contains(&j) && reach(j) >= most * (1.0 - 1e-6))?;
        taken.push(j);
        let p = (k..rows.len()).max_by(|a, b| rows[*a][j].abs().total_cmp(&rows[*b][j].abs()))?;
        rows.swap(k, p);
        let by = rows[k][j];
        rows[k].iter_mut().for_each(|x| *x /= by);
        let pivot = rows[k].clone();
        for (_, row) in rows.iter_mut().enumerate().filter(|(i, _)| *i != k) {
            let c = row[j];
            row.iter_mut().zip(&pivot).for_each(|(x, y)| *x -= c * y);
        }
    }
    rows.iter()
        .map(|r| r.iter().map(|&v| number(field, v)).collect())
        .collect()
}
