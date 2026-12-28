//! Sums of powers of positive unknowns. Such a sum is convex in the logarithms
//! of the unknowns, and a row that keeps one term above a sum of others leaves
//! a convex set there. So the objective is least wherever its slope is a
//! combination of the slopes of such rows. Floating point finds that point,
//! exact numbers check it.
#[path = "goal_squares_powers_lean.rs"]
pub(super) mod lean;

use super::{
    example_point, long,
    number::Field,
    numeric::cholesky,
    point::{triangular, Finder},
    polynomial::{bounded, Poly, Ring, Term},
    sign, spend,
    wide::Wide,
    Statement, BAD, FAST, GRAIN,
};
use crate::{
    goal::{
        input::{self, cheapest},
        Answer, BoundProof, Certificate, Goal, Problem,
    },
    Int, Rational as Q, Result,
};
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Work for one search. It does not depend on the budget, so the work that an
/// answer reports finds it again.
const SHARE: usize = 1 << 13;
const STEPS: usize = 200;

/// The slope of the objective at the best point is the sum of these multiples
/// of the slopes of rows. Row numbers run over the equations, then over the
/// inequalities.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Balance {
    /// Values of the unknowns that stand for inverses and largest values.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hidden: Vec<String>,
    /// Inequalities of degree one that take the place of as many unknowns.
    /// The powers are powers of their distances from zero.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub turned: Vec<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub weights: Vec<(usize, String)>,
}

/// One term that is at least the sum of the others.
struct Side<'a> {
    one: (&'a Term, &'a Q),
    rest: Vec<(&'a Term, &'a Q)>,
}

fn sided(p: &Wide, turned: bool) -> Option<Side<'_>> {
    let one = |t: &(&Term, &Q)| t.1.is_positive() != turned;
    let (own, rest): (Vec<_>, Vec<_>) = p.0.iter().partition(one);
    let [one] = own[..] else { return None };
    Some(Side { one, rest })
}

/// The terms of an objective that grow or fall with the unknowns, if it is a
/// sum of positive terms, or less a single one.
fn aims(p: &Wide) -> Option<Vec<(&Term, &Q)>> {
    let all: Vec<_> = p.0.iter().filter(|t| !t.0.is_empty()).collect();
    let fits = all.len() == 1 || all.iter().all(|t| t.1.is_positive());
    (fits && !all.is_empty()).then_some(all)
}

fn logarithm(q: &Q) -> f64 {
    let one = |n: &Int| {
        let bits = n.bits().saturating_sub(60);
        (n.abs() >> bits).to_f64().unwrap_or(1.0).ln() + bits as f64 * std::f64::consts::LN_2
    };
    one(q.numer()) - one(q.denom())
}

/// Exponents, and the logarithm of the number in front.
type Power = (Vec<(usize, f64)>, f64);

fn power((m, c): (&Term, &Q), over: Option<(&Term, &Q)>) -> Power {
    let mut all: BTreeMap<usize, f64> = m.iter().map(|&(i, k)| (i, k.into())).collect();
    let mut by = logarithm(c);
    if let Some((m, c)) = over {
        for &(i, k) in m {
            *all.entry(i).or_default() -= f64::from(k);
        }
        by -= logarithm(c);
    }
    all.retain(|_, k| *k != 0.0);
    (all.into_iter().collect(), by)
}

/// The logarithm of a sum of powers and its slope. Its curvature, times a
/// weight, goes into a matrix.
fn bend(terms: &[Power], y: &[f64], by: f64, matrix: &mut [f64]) -> (f64, Vec<f64>) {
    let n = y.len();
    let one = |(e, c): &Power| c + e.iter().map(|&(i, k)| k * y[i]).sum::<f64>();
    let all: Vec<f64> = terms.iter().map(one).collect();
    let top = all.iter().fold(f64::MIN, |a, b| a.max(*b));
    let all: Vec<f64> = all.iter().map(|v| (v - top).exp()).collect();
    let total: f64 = all.iter().sum();
    let mut slope = vec![0.0; n];
    for ((e, _), v) in terms.iter().zip(&all) {
        e.iter().for_each(|&(i, k)| slope[i] += k * v / total);
    }
    if terms.len() > 1 {
        for ((e, _), v) in terms.iter().zip(&all) {
            for &(i, a) in e {
                for &(j, b) in e {
                    matrix[i * n + j] += by * a * b * v / total;
                }
            }
        }
        press(matrix, &slope, -by);
    }
    (top + total.ln(), slope)
}

/// Add a multiple of the product of a line with itself.
fn press(matrix: &mut [f64], line: &[f64], by: f64) {
    let n = line.len();
    for (i, a) in line.iter().enumerate().filter(|x| *x.1 != 0.0) {
        for (j, b) in line.iter().enumerate() {
            matrix[i * n + j] += by * a * b;
        }
    }
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// The question in the logarithms of its unknowns. With each row comes its
/// number.
struct Plan {
    width: usize,
    aim: Vec<Power>,
    /// Whether the objective is a single product that has to be large.
    large: bool,
    /// Sums that are at most one.
    least: Vec<(usize, Vec<Power>)>,
    /// Products that are one.
    equal: Vec<(usize, Power)>,
}

impl Plan {
    fn powers(&mut self) -> impl Iterator<Item = &mut Power> {
        let least = self.least.iter_mut().flat_map(|r| &mut r.1);
        let equal = self.equal.iter_mut().map(|r| &mut r.1);
        self.aim.iter_mut().chain(least).chain(equal)
    }

    /// Some directions change nothing. Moving along them makes one unknown
    /// after another equal to one, and those can be left out.
    fn fix(&mut self, left: &mut usize) -> Result<()> {
        let n = self.width;
        let mut rows: Vec<Vec<f64>> = (self.powers())
            .map(|(e, _)| {
                let mut row = vec![0.0; n];
                e.iter().for_each(|&(i, k)| row[i] = k);
                row
            })
            .collect();
        let mut rank = 0;
        let mut free = vec![false; n];
        for (v, free) in free.iter_mut().enumerate() {
            let size = |k: &usize| rows[*k][v].abs();
            let best = (rank..rows.len()).max_by(|a, b| size(a).total_cmp(&size(b)));
            let Some(p) = best.filter(|p| size(p) > 1e-9) else {
                *free = true;
                continue;
            };
            rows.swap(rank, p);
            let (head, rest) = rows[rank..].split_first_mut().unwrap();
            spend(left, rest.len() * (n - v) / FAST + 1)?;
            for row in rest.iter_mut().filter(|r| r[v] != 0.0) {
                let by = row[v] / head[v];
                let pairs = row[v..].iter_mut().zip(&head[v..]);
                pairs.for_each(|(x, h)| *x -= by * h);
            }
            rank += 1;
        }
        for (e, _) in self.powers() {
            e.retain(|x| !free[x.0]);
        }
        Ok(())
    }

    /// Whether an unknown can move without end and only improves the objective.
    fn endless(&self) -> bool {
        let mut signs = vec![[false; 2]; self.width];
        let mut aims = vec![false; self.width];
        let least = self.least.iter().flat_map(|r| &r.1).map(|p| (p, false));
        let aim = self.aim.iter().map(|p| (p, self.large));
        for ((e, _), turned) in least.chain(aim) {
            e.iter()
                .for_each(|&(i, k)| signs[i][usize::from((k > 0.0) != turned)] = true);
        }
        for (_, (e, _)) in &self.equal {
            e.iter().for_each(|x| signs[x.0] = [true; 2]);
        }
        let own = self.aim.iter().flat_map(|p| &p.0);
        own.for_each(|x| aims[x.0] = true);
        signs.iter().zip(aims).any(|(s, aim)| aim && s[0] != s[1])
    }

    /// The best logarithms, and how hard the rows press there. The steps go
    /// through the inside of the inequalities.
    fn settle(&self, left: &mut usize) -> Result<Option<(Vec<f64>, Vec<f64>)>> {
        let (n, m, e) = (self.width, self.least.len(), self.equal.len());
        let mut lines = vec![vec![0.0; n]; e];
        for (line, (_, (own, _))) in lines.iter_mut().zip(&self.equal) {
            own.iter().for_each(|&(i, k)| line[i] = k);
        }
        let all = self.least.iter().flat_map(|r| &r.1).chain(&self.aim);
        let numbers = all.chain(self.equal.iter().map(|r| &r.1)).map(|p| p.1);
        // Beyond this the steps run away.
        let far = 40.0 + 2.0 * numbers.fold(0.0, |a: f64, c| a.max(c.abs()));
        let terms: usize = self.least.iter().map(|r| r.1.len()).sum();
        let price = n.pow(3) + e * n * (n + e) + e.pow(3) + (terms + m) * n * n;
        let (mut y, mut slack, mut force) = (vec![0.0; n], vec![1.0; m], vec![1.0; m]);
        for _ in 0..STEPS {
            spend(left, price / FAST + 1)?;
            let mut matrix = vec![0.0; n * n];
            let (_, slope) = bend(&self.aim, &y, 1.0, &mut matrix);
            let by = if self.large { 1.0 } else { -1.0 };
            let mut down: Vec<f64> = slope.iter().map(|v| by * v).collect();
            let gap = dot(&slack, &force) / m.max(1) as f64;
            let aim = 0.1 * gap;
            let mut slopes = vec![];
            for (r, (_, terms)) in self.least.iter().enumerate() {
                let (v, slope) = bend(terms, &y, force[r], &mut matrix);
                press(&mut matrix, &slope, force[r] / slack[r]);
                let by = force[r] + (aim + force[r] * v) / slack[r];
                down.iter_mut().zip(&slope).for_each(|(d, s)| *d -= by * s);
                slopes.push((v, slope));
            }
            let miss = |(line, (_, (_, c))): (&Vec<f64>, &(usize, Power))| -c - dot(line, &y);
            let miss: Vec<f64> = lines.iter().zip(&self.equal).map(miss).collect();
            let Some(step) = level(matrix, &lines, down, &miss) else {
                return Ok(None);
            };
            let last = step.iter().fold(0.0f64, |a, x| a.max(x.abs()));
            let mut part = 2.0 / last.max(2.0);
            let mut moves = vec![];
            for (r, (v, slope)) in slopes.iter().enumerate() {
                let along = dot(slope, &step);
                let wide = -(v + slack[r]) - along;
                let hard = (aim + force[r] * (v + along)) / slack[r];
                for (now, by) in [(slack[r], wide), (force[r], hard)] {
                    if by < 0.0 {
                        part = part.min(-0.95 * now / by);
                    }
                }
                moves.push((wide, hard));
            }
            y.iter_mut().zip(&step).for_each(|(y, s)| *y += part * s);
            for (r, (wide, hard)) in moves.into_iter().enumerate() {
                slack[r] += part * wide;
                force[r] += part * hard;
            }
            if !last.is_finite() || y.iter().any(|v| v.abs() > far) {
                return Ok(None);
            }
            if last < 1e-9 && gap < 1e-11 {
                return Ok(Some((y, force)));
            }
        }
        Ok(None)
    }
}

/// The step that the curvature asks for, along the lines that stay equal.
fn level(
    mut a: Vec<f64>,
    lines: &[Vec<f64>],
    mut down: Vec<f64>,
    miss: &[f64],
) -> Option<Vec<f64>> {
    let (n, e) = (down.len(), lines.len());
    // Curvature across the lines changes nothing along them.
    for (line, miss) in lines.iter().zip(miss) {
        press(&mut a, line, 1.0);
        down.iter_mut().zip(line).for_each(|(d, x)| *d += miss * x);
    }
    // Unknowns that are left out have none.
    (0..n).for_each(|i| a[i * n + i] += if a[i * n + i] == 0.0 { 1.0 } else { 1e-13 });
    let l = cholesky(&a, n)?;
    let back: Vec<Vec<f64>> = lines.iter().map(|r| triangular(&l, r, n)).collect();
    let mut step = triangular(&l, &down, n);
    if e > 0 {
        let entry = |k: usize| dot(&lines[k / e], &back[k % e]);
        let mut s: Vec<f64> = (0..e * e).map(entry).collect();
        let top = (0..e).map(|i| s[i * e + i]).fold(0.0, f64::max);
        (0..e).for_each(|i| s[i * e + i] += 1e-13 * top);
        let l = cholesky(&s, e)?;
        for _ in 0..3 {
            let open = lines.iter().zip(miss).map(|(r, m)| m - dot(r, &step));
            let by = triangular(&l, &open.collect::<Vec<_>>(), e);
            for (row, by) in back.iter().zip(&by) {
                step.iter_mut().zip(row).for_each(|(x, r)| *x += by * r);
            }
        }
    }
    Some(step)
}

/// A point and the weights of rows.
type Balanced = (Field, Vec<Poly>, Vec<(usize, Poly)>);

/// What some unknowns are in terms of others.
type Turn = BTreeMap<usize, Wide>;

fn composed(p: &Wide, by: &Turn, left: &mut usize) -> Result<Wide> {
    let mut out = Wide::default();
    for (m, c) in &p.0 {
        let (moved, kept): (Term, Term) = m.iter().partition(|x| by.contains_key(&x.0));
        let mut part = Wide([(kept, c.clone())].into());
        for (i, k) in moved {
            for _ in 0..k {
                part = part.product(&by[&i], left)?;
            }
        }
        out.combine(&part, &Q::one());
        bounded(out.0.len())?;
    }
    Ok(out)
}

impl Statement<Wide> {
    /// Rows of degree one that imply all the others, if there are as many as
    /// unknowns in them.
    fn corner(&self, left: &mut usize) -> Result<Option<Vec<usize>>> {
        const MOST: usize = 64;
        let flat = |p: &Wide| p.0.keys().all(|m| m.iter().map(|x| x.1).sum::<u32>() < 2);
        let mut rows: Vec<usize> = (0..self.least.len())
            .filter(|&k| flat(&self.least[k]))
            .collect();
        let own: BTreeSet<usize> = rows.iter().flat_map(|&k| self.least[k].uses()).collect();
        // The signs of the unknowns are what they were read with.
        let alone = rows.iter().all(|&k| self.least[k].0.len() < 2);
        if rows.len() > MOST || own.len() > rows.len() || alone {
            return Ok(None);
        }
        let mut names: Vec<Term> = own.iter().map(|&i| vec![(i, 1)]).collect();
        names.push(vec![]);
        for k in rows.clone() {
            // Is this one a sum of the others and a positive number?
            let others: Vec<&Wide> = (rows.iter().filter(|r| **r != k))
                .map(|r| &self.least[*r])
                .collect();
            let entry = |p: &Wide, m: &Term| p.0.get(m).cloned().unwrap_or_else(Q::zero);
            let line = |m: &Term| {
                let more = Q::from_integer(u8::from(m.is_empty()).into());
                let own = others.iter().map(|p| entry(p, m));
                own.chain([more, entry(&self.least[k], m)]).collect()
            };
            let table: Vec<Vec<Q>> = names.iter().map(line).collect();
            let cost = vec![Q::zero(); others.len() + 2];
            if cheapest(table, cost, left)?.is_some() {
                rows.retain(|r| *r != k);
            }
        }
        Ok((rows.len() == own.len()).then_some(rows))
    }

    /// The same question with these rows for as many unknowns.
    fn turned(&self, rows: &[usize], left: &mut usize) -> Result<Option<(Self, Turn)>> {
        let rows = rows.iter().map(|k| self.least.get(*k));
        let Some(rows) = rows.collect::<Option<Vec<&Wide>>>() else {
            return Ok(None);
        };
        let own: BTreeSet<usize> = rows.iter().flat_map(|p| p.uses()).collect();
        let (own, n) = (Vec::from_iter(own), rows.len());
        if own.len() != n {
            return Ok(None);
        }
        // Each line holds a row, the new unknown and the number to add.
        spend(left, 16 * n * n * n)?;
        let mut table = vec![];
        for (j, p) in rows.iter().enumerate() {
            let mut line = vec![Q::zero(); 2 * n + 1];
            for (m, c) in &p.0 {
                match m[..] {
                    [] => line[2 * n] = -c,
                    [(i, 1)] => line[own.binary_search(&i).map_err(|_| BAD)?] = c.clone(),
                    _ => return Ok(None),
                }
            }
            line[n + j] = Q::one();
            table.push(line);
        }
        for k in 0..n {
            let Some(p) = (k..n).find(|&i| !table[i][k].is_zero()) else {
                return Ok(None);
            };
            table.swap(k, p);
            let by = table[k][k].recip();
            table[k].iter_mut().for_each(|x| *x *= &by);
            let head = table[k].clone();
            for (_, line) in table.iter_mut().enumerate().filter(|x| x.0 != k) {
                let by = line[k].clone();
                if !by.is_zero() {
                    line.iter_mut().zip(&head).for_each(|(x, h)| *x -= &by * h);
                }
            }
        }
        let read = |(i, line): (&usize, Vec<Q>)| {
            let mut p = Wide::default();
            for (j, c) in line[n..2 * n].iter().enumerate() {
                p.add(vec![(own[j], 1)], c.clone());
            }
            p.add(vec![], line[2 * n].clone());
            (*i, p)
        };
        let by: Turn = own.iter().zip(table).map(read).collect();
        let mut s = self.clone();
        s.exact.clear();
        for p in (s.equal.iter_mut())
            .chain(&mut s.least)
            .chain(&mut s.apart)
            .chain([&mut s.objective])
        {
            *p = composed(p, &by, left)?;
        }
        Ok(Some((s, by)))
    }

    fn row(&self, k: usize) -> Option<&Wide> {
        let least = || self.least.get(k.checked_sub(self.equal.len())?);
        self.equal.get(k).or_else(least)
    }

    /// Unknowns that the rows keep above zero.
    fn positive(&self, left: &mut usize) -> Result<Vec<bool>> {
        let n = self.names.len();
        // Above zero, and at least not below.
        let (mut above, mut plus) = (vec![false; n], vec![false; n]);
        let least = self.least.iter().zip(&self.strict);
        let rows = least.map(|(p, strict)| (p, false, *strict));
        let equal = |turned: bool| self.equal.iter().map(move |p| (p, turned, false));
        let rows: Vec<_> = (rows.chain(equal(false)).chain(equal(true)))
            .filter_map(|(p, turned, strict)| Some((sided(p, turned)?, strict)))
            .collect();
        loop {
            let before = (above.clone(), plus.clone());
            for (side, strict) in &rows {
                spend(left, side.rest.len() + 1)?;
                let known = |m: &Term| m.iter().all(|&(i, k)| plus[i] || k % 2 == 0);
                if !side.rest.iter().all(|t| known(t.0)) {
                    continue;
                }
                // The one term is at least zero, and above if one of these is.
                let more = |t: &(&Term, &Q)| t.0.iter().all(|x| above[x.0]);
                let over = *strict || side.rest.iter().any(more);
                let one = side.one.0;
                if over {
                    one.iter().for_each(|x| above[x.0] |= plus[x.0]);
                }
                let mut open = one.iter().filter(|x| !above[x.0]);
                if let (Some(&(i, k)), None) = (open.next(), open.next()) {
                    if k % 2 == 1 {
                        plus[i] = true;
                        above[i] = over;
                    }
                }
            }
            if (&above, &plus) == (&before.0, &before.1) {
                return Ok(above);
            }
        }
    }

    /// The question in logarithms. Rows of another form are left out, the
    /// point is checked against them later.
    fn plan(&self, left: &mut usize) -> Result<Option<Plan>> {
        let Some(aim) = aims(&self.objective) else {
            return Ok(None);
        };
        let above = self.positive(left)?;
        let known = |t: &(&Term, &Q)| t.0.iter().all(|x| above[x.0]);
        if !aim.iter().all(known) {
            return Ok(None);
        }
        let mut plan = Plan {
            width: self.names.len(),
            large: aim[0].1.is_negative(),
            aim: aim.into_iter().map(|t| power(t, None)).collect(),
            least: vec![],
            equal: vec![],
        };
        let count = self.equal.len();
        for (k, p) in self.equal.iter().chain(&self.least).enumerate() {
            spend(left, p.0.len())?;
            let side = sided(p, false).or_else(|| sided(p, true).filter(|_| k < count));
            let Some(side) = side.filter(|s| known(&s.one) && s.rest.iter().all(known)) else {
                continue;
            };
            let over = |t: &(&Term, &Q)| power(*t, Some(side.one));
            match &side.rest[..] {
                [] => {}
                [t] if k < count => plan.equal.push((k, over(t))),
                rest => plan.least.push((k, rest.iter().map(over).collect())),
            }
        }
        Ok(Some(plan))
    }

    /// How every unknown changes a polynomial at a point, each times the
    /// unknown itself.
    fn slopes(
        &self,
        p: &Wide,
        field: &Field,
        x: &[Poly],
        left: &mut usize,
    ) -> Result<BTreeMap<usize, Poly>> {
        let mut out = BTreeMap::<usize, Poly>::new();
        for (m, c) in p.0.iter().filter(|t| !t.0.is_empty()) {
            let term = Wide([(m.clone(), c.clone())].into());
            let v = field.value(&term, x, left)?;
            for &(i, k) in m {
                let to = out.entry(i).or_default();
                to.combine(&v, &Q::from_integer(k.into()));
            }
        }
        out.retain(|_, v| !v.is_zero());
        Ok(out)
    }

    /// Multiples of the slopes of these rows that add up to the slope of the
    /// objective. Rows that depend on earlier ones get none.
    fn weigh(
        &self,
        rows: &[usize],
        field: &Field,
        x: &[Poly],
        left: &mut usize,
    ) -> Result<Option<Vec<(usize, Poly)>>> {
        // Columns with a pivot, each with the rows that it is made of.
        type Line = (BTreeMap<usize, Poly>, BTreeMap<usize, Poly>);
        let mut done: Vec<(usize, Line)> = vec![];
        let reduce = |line: &mut Line, done: &[(usize, Line)], left: &mut usize| -> Result<()> {
            for (at, (own, from)) in done {
                let Some(by) = line.0.get(at).map(|v| v.scaled(&-Q::one())) else {
                    continue;
                };
                for (to, add) in [(&mut line.0, own), (&mut line.1, from)] {
                    for (i, v) in add {
                        let v = field.product(v, &by, left)?;
                        to.entry(*i).or_default().combine(&v, &Q::one());
                    }
                    to.retain(|_, v| !v.is_zero());
                }
            }
            Ok(())
        };
        for &k in rows {
            let p = self.row(k).ok_or(BAD)?;
            let own = self.slopes(p, field, x, left)?;
            let mut line = (own, [(k, Poly::constant(Q::one()))].into());
            reduce(&mut line, &done, left)?;
            let Some((&at, v)) = line.0.iter().next() else {
                continue;
            };
            let Some(by) = field.inverted(v, left)? else {
                return Ok(None);
            };
            for part in [&mut line.0, &mut line.1] {
                for v in part.values_mut() {
                    *v = field.product(v, &by, left)?;
                }
            }
            done.push((at, line));
        }
        let own = self.slopes(&self.objective, field, x, left)?;
        let mut line = (own, BTreeMap::new());
        reduce(&mut line, &done, left)?;
        let weights = line.1.into_iter().map(|(k, v)| (k, v.scaled(&-Q::one())));
        Ok(line.0.is_empty().then(|| weights.collect()))
    }

    /// A balanced point and the weights of the rows there. The point may still
    /// break a row that is not a sum of powers.
    fn balance(&self, left: &mut usize) -> Result<Option<Balanced>> {
        let Some(mut plan) = self.plan(left)? else {
            return Ok(None);
        };
        plan.fix(left)?;
        if plan.endless() {
            return Ok(None);
        }
        let Some((y, force)) = plan.settle(left)? else {
            return Ok(None);
        };
        let x: Vec<f64> = y.iter().map(|y| y.exp()).collect();
        let mut finder = Finder::plain(self);
        finder.slack = 1e-10;
        let Some((field, x)) = finder.exact(&x, finder.value(&x), left)? else {
            return Ok(None);
        };
        // The rows that press the hardest come first.
        let mut rows: Vec<(f64, usize)> = plan.equal.iter().map(|r| (f64::MAX, r.0)).collect();
        for ((k, _), force) in plan.least.iter().zip(force) {
            let p = self.row(*k).ok_or(BAD)?;
            if field.value(p, &x, left)?.is_zero() {
                rows.push((force, *k));
            }
        }
        rows.sort_by(|a, b| b.0.total_cmp(&a.0));
        let mut rows: Vec<usize> = rows.into_iter().map(|r| r.1).collect();
        // A row that depends on others may have to stay out.
        let weights = loop {
            let Some(weights) = self.weigh(&rows, &field, &x, left)? else {
                return Ok(None);
            };
            let pulls = |w: &&(usize, Poly)| {
                w.0 >= self.equal.len() && field.sign(&w.1).is_none_or(|sign| sign.is_lt())
            };
            let Some(&(k, _)) = weights.iter().rfind(pulls) else {
                break weights;
            };
            rows.retain(|r| *r != k);
        };
        let fits = self.balances(&field, &x, &weights, left)?;
        Ok(fits.then_some((field, x, weights)))
    }

    /// Whether the slopes balance at a point that meets every row.
    fn balances(
        &self,
        field: &Field,
        x: &[Poly],
        weights: &[(usize, Poly)],
        left: &mut usize,
    ) -> Result<bool> {
        let Some(aim) = aims(&self.objective) else {
            return Ok(false);
        };
        let above = self.positive(left)?;
        let known = |t: &(&Term, &Q)| t.0.iter().all(|x| above[x.0]);
        if !aim.iter().all(known) {
            return Ok(false);
        }
        let mut rest = self.slopes(&self.objective, field, x, left)?;
        let mut last = None;
        for (k, by) in weights {
            let p = self.row(*k).filter(|_| last < Some(*k)).ok_or(BAD)?;
            last = Some(*k);
            let equal = *k < self.equal.len();
            // The row has to say that one term is at least the others. If it
            // says that two terms are equal, it holds in both directions.
            let turned = by.is_zero() || field.sign(by).is_none_or(|s| s.is_lt());
            let Some(side) = sided(p, equal && turned) else {
                return Ok(false);
            };
            let fits = !turned || equal;
            if !fits || !known(&side.one) || !side.rest.iter().all(known) {
                return Ok(false);
            }
            if !equal && !field.value(p, x, left)?.is_zero() {
                return Ok(false);
            }
            for (i, v) in self.slopes(p, field, x, left)? {
                let v = field.product(&v, by, left)?;
                rest.entry(i).or_default().combine(&v, &-Q::one());
            }
        }
        Ok(rest.values().all(Poly::is_zero))
    }
}

/// The best value of a sum of powers, or of one product, with its proof.
pub(super) fn answer(
    text: &str,
    p: &Problem,
    s: &Statement<Wide>,
    left: &mut usize,
) -> Result<Option<Certificate>> {
    let share = (SHARE * GRAIN).min(*left);
    let mut own = share;
    let found = search(text, p, s, &mut own);
    *left -= share - own;
    found
}

/// Whether the equations leave one unknown free. Its turning points say more.
fn alone(text: &str, p: &Problem, s: &Statement<Wide>, left: &mut usize) -> bool {
    p.vars.len() < 2
        || s.names.len() < s.equal.len() + 2
            && input::parse(text).is_ok_and(|p| matches!(p.parameter(left), Ok(Some(_))))
}

fn search(
    text: &str,
    p: &Problem,
    s: &Statement<Wide>,
    left: &mut usize,
) -> Result<Option<Certificate>> {
    if !matches!(p.task, Goal::Minimum | Goal::Maximum) || alone(text, p, s, left) {
        return Ok(None);
    }
    let mut turned = vec![];
    let mut found = s.balance(left)?;
    if found.is_none() {
        // Sums and differences may be the better unknowns.
        turned = s.corner(left)?.unwrap_or_default();
        if let Some((new, by)) = (!turned.is_empty())
            .then(|| s.turned(&turned, left))
            .transpose()?
            .flatten()
        {
            found = new.balance(left)?;
            if let Some((field, x, _)) = &mut found {
                let mut old = x.clone();
                for (i, p) in &by {
                    old[*i] = field.value(p, x, left)?;
                }
                *x = old;
            }
        }
    }
    let Some((field, x, weights)) = found else {
        return Ok(None);
    };
    if !s.attained(&field, &x, left)? {
        return Ok(None);
    }
    let value = field.value(&s.objective, &x, left)?;
    let value = field.write(&value.scaled(&sign(p.task)));
    let mut texts = x.iter().map(|x| field.write(x));
    let example = p.vars.iter().cloned().zip(texts.by_ref()).collect();
    let proof = BoundProof::Powers(Balance {
        hidden: texts.collect(),
        turned,
        weights: (weights.iter().map(|(k, w)| (*k, field.write(w)))).collect(),
    });
    let answer = Answer::Bound {
        value,
        example,
        points: vec![],
        proof,
    };
    Ok(Some(Certificate::direct(text, answer)))
}

/// Check the point and the balance again. Nothing is searched.
pub(super) fn check(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    proof: &Balance,
    left: &mut usize,
) -> Result<Problem> {
    let (p, s) = long(text, left)?.ok_or(BAD)?;
    let mut field = Field::default();
    let mut x = example_point(&p, example, &proof.hidden, &mut field)?;
    let value = field.read(value)?.scaled(&sign(p.task));
    let one = |(k, w): &(usize, String)| Ok((*k, field.read(w)?));
    let weights = proof.weights.iter().map(one).collect::<Result<Vec<_>>>()?;
    let mut valid = matches!(p.task, Goal::Minimum | Goal::Maximum)
        && x.len() == s.names.len()
        && s.attained(&field, &x, left)?
        && field.value(&s.objective, &x, left)? == value;
    if valid && proof.turned.is_empty() {
        valid = s.balances(&field, &x, &weights, left)?;
    } else if valid {
        let (new, by) = s.turned(&proof.turned, left)?.ok_or(BAD)?;
        let rows = proof
            .turned
            .iter()
            .map(|k| field.value(&s.least[*k], &x, left));
        let rows = rows.collect::<Result<Vec<_>>>()?;
        by.keys().zip(rows).for_each(|(i, v)| x[*i] = v);
        valid = new.balances(&field, &x, &weights, left)?;
    }
    valid.then_some(p).ok_or_else(|| BAD.into())
}
