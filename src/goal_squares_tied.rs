//! Rows that a crowd of points obeys although the question does not name them.
//!
//! More than d + 1 points in d dimensions satisfy a linear relation: there are
//! weights x1, x2, ..., not all zero, whose sum is zero and for which the sum
//! of x_i * p_i is zero too. Their squares may add up to any positive number,
//! and as all signs may change, the sum of their cubes is not negative.
//!
//! A sum of one polynomial over all elements may be nonnegative because of the
//! rows over all elements. That is a question of its own about unknowns that
//! can change places, so a few different values decide it.
use super::{
    crowd::{Crowd, Mean},
    ideal::Ideal,
    levels::{CaseBound, Levels},
    number::{rational, Field},
    place::Placed,
    point::Dice,
    polynomial::{float, simplest, Monomial, Poly, Ring},
    search::{Block, Table},
    spend,
    typical::Solved,
    wide::Wide,
    Squares, Statement, BAD, WIDTH,
};
use crate::{Int, Rational as Q, Result};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// A polynomial in the number of one element. Its sum over all elements is
/// nonnegative, as it is in every case with few different numbers.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CrowdSum {
    pub polynomial: String,
    pub cases: Vec<CaseBound>,
}

/// The place of an unordered pair among the pairs of different elements.
fn place(i: usize, j: usize) -> usize {
    let (i, j) = (i.min(j), i.max(j));
    j * (j - 1) / 2 + i
}

/// Solve a small linear system. None if it is singular.
fn linear(mut a: Vec<Vec<f64>>) -> Option<Vec<f64>> {
    let n = a.len();
    for k in 0..n {
        let p = (k..n).max_by(|i, j| a[*i][k].abs().total_cmp(&a[*j][k].abs()))?;
        a.swap(k, p);
        let by = a[k][k];
        if by.abs() < 1e-13 {
            return None;
        }
        a[k].iter_mut().for_each(|v| *v /= by);
        let row = a[k].clone();
        for (i, own) in a.iter_mut().enumerate().filter(|x| x.0 != k) {
            let c = own[k];
            debug_assert!(i < n);
            own.iter_mut().zip(&row).for_each(|(v, w)| *v -= c * w);
        }
    }
    Some(a.into_iter().map(|r| r[n]).collect())
}

/// A sum over all elements that a program asks for: coefficients by power.
type Mixed = Vec<(u32, f64)>;

/// A crowd whose points have weights.
pub(super) struct Tied {
    crowd: Crowd,
    size: Q,
    x: Vec<Q>,
    placed: Placed,
    tuples: Vec<Vec<f64>>,
    plain: Vec<f64>,
}

impl Tied {
    /// None if the best points do not fix their weights.
    pub fn new(
        c: &Crowd,
        placed: &Placed,
        dice: &mut Dice,
        left: &mut usize,
    ) -> Result<Option<Self>> {
        let Some(x) = c.relation(placed, left)? else {
            return Ok(None);
        };
        let size = x.iter().map(|x| x * x).sum::<Q>();
        let Some(crowd) = c.weighted(&size) else {
            return Ok(None);
        };
        let plain = crowd.sizes(dice, left)?;
        let placed = c.with(placed, &x);
        Ok(Some(Self {
            crowd,
            size,
            x,
            placed,
            tuples: vec![],
            plain,
        }))
    }

    /// Ask a program which sum over the weights would close the gap, prove
    /// that this sum is nonnegative and use it as a row.
    pub fn prove(
        &mut self,
        c: &Crowd,
        reach: (u32, usize),
        value: &Poly,
        goal: f64,
        left: &mut usize,
    ) -> Result<Option<Squares>> {
        let degree = reach.0;
        let mut dice = Dice::new(1);
        self.tuples = self.crowd.tuples(degree, &mut dice, left)?;
        self.tuples.push(self.x.iter().map(float).collect());
        let Some(p) = self
            .crowd
            .program(reach, &self.plain, goal, &self.tuples, left)?
        else {
            return Ok(None);
        };
        let Some(m) = self.crowd.mixed(&p, degree, &self.tuples, left)? else {
            return Ok(None);
        };
        let mut sums = vec![];
        for corner in self.crowd.corners(&m, &self.x, &self.tuples) {
            let mut found = None;
            for p in &corner {
                found = self.crowd.settled(p, left)?;
                if found.is_some() {
                    break;
                }
            }
            let Some(found) = found else { return Ok(None) };
            sums.push(found);
        }
        let next = c.tied(Some(&self.size), &sums, left)?;
        let Some(p) = next.program(reach, &self.plain, goal, &[], left)? else {
            return Ok(None);
        };
        let Some(mut proof) = next.prove(&p, degree, &self.placed, value, left)? else {
            return Ok(None);
        };
        if let Some(a) = &mut proof.averages {
            (a.weights, a.sums) = (Some(self.size.to_string()), sums);
        }
        Ok(Some(proof))
    }
}

impl Crowd {
    /// Give every point a weight. The squares of the weights add up to `size`.
    fn weighted(&self, size: &Q) -> Option<Self> {
        let [kind] = &self.kinds[..] else { return None };
        let dot = self.dots.get(&(0, 0))?.0?;
        let (n, at) = (kind.size, self.s.names.len());
        let fixed = kind
            .norm
            .iter()
            .all(|p| p.as_ref().is_some_and(|p| p.degree() == 0));
        if !fixed
            || !kind.own[0].is_empty()
            || n < self.dimension + 2
            || !size.is_positive()
            || at + 2 > WIDTH
        {
            return None;
        }
        let mut out = Self {
            dimension: self.dimension,
            kinds: self.kinds.clone(),
            s: self.s.clone(),
            globals: self.globals.clone(),
            dots: self.dots.clone(),
            means: self.means.clone(),
            whole: None,
        };
        out.s
            .names
            .extend([format!("~{at}"), format!("~{}", at + 1)]);
        out.kinds[0].own = [vec![at], vec![at + 1]];
        let (x, y) = (Poly::unknown(at), Poly::unknown(at + 1));
        let sum = |equal: bool, constant: Q, k: u32| Mean {
            equal,
            constant: Poly::constant(constant),
            single: vec![Poly::term(Monomial::power(at, k), Q::one())],
            ..Mean::default()
        };
        out.means.extend([
            sum(true, Q::zero(), 1),
            sum(true, -size, 2),
            sum(false, Q::zero(), 3),
        ]);
        // The dot product of the relation with every single point.
        out.means.push(Mean {
            equal: true,
            each: Some(0),
            single: vec![x.times(kind.norm[0].as_ref()?)],
            double: BTreeMap::from([((0, 0), y.times(&Poly::unknown(dot)))]),
            ..Mean::default()
        });
        // The others have the sum -(x + y), so their squares are not small.
        let mut rest = Poly::constant(size.clone());
        rest.combine(&x.times(&x), &-Q::one());
        rest.combine(&y.times(&y), &-Q::one());
        let mut both = x;
        both.combine(&y, &Q::one());
        let row = rest.scaled(&Self::number(n - 2)).minus(&both.times(&both));
        out.s.least.push(row);
        out.s.strict.push(false);
        Some(out)
    }

    /// The weights of known points, if they are rational and the points have
    /// only one such relation.
    fn relation(&self, placed: &Placed, left: &mut usize) -> Result<Option<Vec<Q>>> {
        let [kind] = &self.kinds[..] else {
            return Ok(None);
        };
        let (Some((Some(dot), _)), Some(norm)) = (self.dots.get(&(0, 0)), &kind.norm[0]) else {
            return Ok(None);
        };
        let n = kind.size;
        if n != self.dimension + 2 || norm.degree() > 0 || placed.pairs.len() < n * (n - 1) / 2 {
            return Ok(None);
        }
        let mut rows = vec![vec![Q::one(); n]];
        for i in 0..n {
            let entry = |j: usize| {
                if i == j {
                    return Some(norm.get(Monomial::ONE));
                }
                rational(&placed.points[placed.pairs[place(i, j)]].0[*dot])
            };
            let Some(row) = (0..n).map(entry).collect() else {
                return Ok(None);
            };
            rows.push(row);
        }
        spend(left, 8 * n * n * n)?;
        let mut pivots = vec![];
        for k in 0..n {
            let Some(p) = (pivots.len()..rows.len()).find(|&i| !rows[i][k].is_zero()) else {
                continue;
            };
            let at = pivots.len();
            rows.swap(at, p);
            let by = rows[at][k].recip();
            rows[at].iter_mut().for_each(|v| *v *= &by);
            let pivot = rows[at].clone();
            for (_, row) in rows.iter_mut().enumerate().filter(|x| x.0 != at) {
                let c = row[k].clone();
                row.iter_mut().zip(&pivot).for_each(|(v, w)| *v -= &c * w);
            }
            pivots.push(k);
        }
        let open: Vec<usize> = (0..n).filter(|k| !pivots.contains(k)).collect();
        let [free] = open[..] else { return Ok(None) };
        let mut x = vec![Q::zero(); n];
        x[free] = Q::one();
        pivots
            .iter()
            .enumerate()
            .for_each(|(i, k)| x[*k] = -&rows[i][free]);
        // Small integers, with cubes that add up to no negative number.
        let by = x.iter().fold(Int::one(), |l, q| l.lcm(q.denom()));
        let common = x
            .iter()
            .fold(Int::zero(), |g, q| g.gcd(&(q.numer() * (&by / q.denom()))));
        let mut by = Q::new(by, common);
        if x.iter().map(|q| q * q * q).sum::<Q>().is_negative() {
            by = -by;
        }
        Ok(Some(x.iter().map(|q| q * &by).collect()))
    }

    /// The same points with these weights.
    fn with(&self, placed: &Placed, x: &[Q]) -> Placed {
        let mut points: Vec<(Vec<Poly>, usize)> = vec![];
        for i in 0..x.len() {
            for j in (0..x.len()).filter(|j| *j != i) {
                let mut own = placed.points[placed.pairs[place(i, j)]].0.clone();
                own.extend([&x[i], &x[j]].map(|q| Poly::constant(q.clone())));
                match points.iter_mut().find(|p| p.0 == own) {
                    Some(p) => p.1 += 1,
                    None => points.push((own, 1)),
                }
            }
        }
        Placed {
            field: placed.field.clone(),
            points,
            pairs: vec![],
        }
    }

    /// The question whether a sum over all elements is nonnegative, if only
    /// one number of each element matters.
    fn alone_question(&self, p: &Poly) -> Option<Statement<Wide>> {
        let [kind] = &self.kinds[..] else { return None };
        let [own] = kind.own[0][..] else { return None };
        let sum = |c: &Poly, p: &Poly| -> Option<Wide> {
            let mut out = Wide::constant(c.0.is_empty().then(Q::zero).or_else(|| rational(c))?);
            for (m, c) in &p.0 {
                let k = m.get(own);
                if m.degree() != k {
                    return None;
                }
                for i in 0..kind.size {
                    out.add(if k > 0 { vec![(i, k)] } else { vec![] }, c.clone());
                }
            }
            Some(out)
        };
        let mut s = Statement::<Wide> {
            names: (0..kind.size).map(|i| format!("x{i}")).collect(),
            objective: sum(&Poly::default(), p)?,
            ..Statement::default()
        };
        for m in self
            .means
            .iter()
            .filter(|m| m.each.is_none() && m.double.is_empty())
        {
            let Some(row) = sum(&m.constant, &m.single[0]) else {
                continue;
            };
            if m.equal {
                s.equal.push(row);
            } else {
                s.least.push(row);
                s.strict.push(false);
            }
        }
        Some(s)
    }

    /// Numbers of all elements that meet the rows and have few values.
    fn tuples(&self, degree: u32, dice: &mut Dice, left: &mut usize) -> Result<Vec<Vec<f64>>> {
        let own = self.kinds[0].own[0].first().copied();
        let Some(own) = own.filter(|_| self.globals.is_empty()) else {
            return Ok(vec![]);
        };
        let p = Poly::term(Monomial::power(own, degree), Q::one());
        let Some(s) = self.alone_question(&p) else {
            return Ok(vec![]);
        };
        let Some(l) = Levels::read(s, left)? else {
            return Ok(vec![]);
        };
        l.samples(dice, left)
    }

    /// The averages over one element come from a mixture of tuples: products
    /// of two new unknowns stand for the share of each.
    pub fn mixture(
        &self,
        ideal: &mut Ideal,
        degree: u32,
        tuples: &[Vec<f64>],
        left: &mut usize,
    ) -> Result<Vec<Block>> {
        let own = self.kinds[0].own[0][0];
        let size = self.kinds[0].size;
        let first = self.s.names.len();
        let shares: Vec<Poly> = (first..WIDTH)
            .flat_map(|i| (first..=i).map(move |j| Poly::unknown(i).times(&Poly::unknown(j))))
            .take(tuples.len())
            .collect();
        if shares.len() < tuples.len() {
            return Err("too many tuples".into());
        }
        let mut rows = vec![];
        for k in 0..=degree {
            let mut row = Poly::term(Monomial::power(own, k), Self::number(size));
            if k > 0 && ideal.reduce(&row, left)?.degree() == 0 {
                continue;
            }
            for (x, t) in tuples.iter().zip(&shares) {
                let v: f64 = x.iter().map(|x| x.powi(k as i32)).sum();
                let near = 1e-10 * v.abs().max(1e-6);
                row.combine(t, &-simplest(v - near, v + near).ok_or("no number")?);
            }
            rows.push(row);
        }
        ideal.link(rows, left)?;
        let block = |(k, t): (usize, Poly)| Block {
            rows: vec![],
            factor: Poly::constant(Q::one()),
            basis: vec![Monomial::ONE],
            products: vec![t],
            table: Some(Table {
                zone: 0,
                mean: Some(self.means.len() + k),
                kinds: vec![0],
                heavy: vec![1.0],
            }),
        };
        Ok(shares.into_iter().enumerate().map(block).collect())
    }

    /// The sum behind the shares of the tuples, from its values there.
    fn mixed(
        &self,
        Solved { r, n, .. }: &Solved,
        degree: u32,
        tuples: &[Vec<f64>],
        left: &mut usize,
    ) -> Result<Option<Mixed>> {
        let own = self.kinds[0].own[0][0];
        let Some((mut ideal, _)) = self.rules(&self.s, degree, left)? else {
            return Ok(None);
        };
        let mut powers = vec![0];
        for k in 1..=degree {
            let p = Poly::term(Monomial::power(own, k), Q::one());
            if ideal.reduce(&p, left)?.degree() > 0 {
                powers.push(k);
            }
        }
        let mut value = vec![0.0; tuples.len()];
        for (k, b) in r.blocks.iter().enumerate() {
            let at = b
                .table
                .as_ref()
                .and_then(|t| t.mean)
                .and_then(|m| m.checked_sub(self.means.len()));
            if let Some(at) = at {
                value[at] = n.outcome.x[k][0] / n.scale[k][0].powi(2);
            }
        }
        let columns: Vec<Vec<f64>> = powers
            .iter()
            .map(|k| {
                tuples
                    .iter()
                    .map(|x| x.iter().map(|x| x.powi(*k as i32)).sum())
                    .collect()
            })
            .collect();
        let large: Vec<f64> = columns
            .iter()
            .map(|c: &Vec<f64>| c.iter().fold(1e-9f64, |a, v| a.max(v.abs())))
            .collect();
        let dot = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(a, b)| a * b).sum::<f64>();
        let normal = (0..powers.len())
            .map(|i| {
                let row =
                    (0..powers.len()).map(|j| dot(&columns[i], &columns[j]) / large[i] / large[j]);
                row.chain([dot(&columns[i], &value) / large[i]]).collect()
            })
            .collect();
        let Some(c) = linear(normal) else {
            return Ok(None);
        };
        Ok(Some(
            powers
                .into_iter()
                .zip(c.iter().zip(&large).map(|(c, l)| c / l))
                .collect(),
        ))
    }

    /// Rational sums that vanish for these weights and have this one inside
    /// the cone between them: its exact coefficients may be irrational. They
    /// share the coefficient of the largest power, the others point to the
    /// corners of a simplex. Each corner has a list of sums. The first goes
    /// almost as far as these tuples allow, the next ones stay closer.
    fn corners(&self, m: &Mixed, x: &[Q], tuples: &[Vec<f64>]) -> Vec<Vec<Poly>> {
        let own = self.kinds[0].own[0][0];
        let known: Vec<f64> = x.iter().map(float).collect();
        let total = |x: &[f64], k: u32| x.iter().map(|x| x.powi(k as i32)).sum::<f64>();
        let reach = |k: u32| known.iter().map(|x| x.abs().powi(k as i32)).sum::<f64>();
        let mut large: Vec<(u32, f64, f64)> = m
            .iter()
            .filter(|p| p.0 > 0)
            .map(|(k, c)| (*k, *c, c.abs() * reach(*k)))
            .collect();
        large.sort_by(|a, b| b.2.total_cmp(&a.2));
        let Some(&(first, lead, top)) = large.first() else {
            return vec![];
        };
        large.retain(|p| p.2 > 1e-4 * top);
        let near = |c: f64, by: f64| simplest(c - by, c + by);
        let Some(whole) = near(lead, lead.abs() / 50.0) else {
            return vec![];
        };
        let by = float(&whole) / lead;
        let start: Vec<(u32, f64)> = large.iter().map(|(k, c, _)| (*k, c * by)).collect();
        // What a sum gains between the known weights and others.
        let gain = |p: &[(u32, f64)], y: &[f64]| -> f64 {
            p.iter()
                .map(|(k, c)| c * (total(y, *k) - total(&known, *k)))
                .sum()
        };
        let corner = |at: usize| -> Vec<Poly> {
            let step = |i: usize| match at {
                0 => -1.0,
                _ => f64::from(u8::from(at == i)),
            };
            let way: Vec<(u32, f64)> = (start.iter().enumerate().skip(1))
                .map(|(i, (k, _))| (*k, step(i) * top * by / reach(*k)))
                .collect();
            let limit = |y: &Vec<f64>| {
                Some(gain(&way, y))
                    .filter(|d| *d < -1e-9 * top)
                    .map(|d| gain(&start, y) / -d)
            };
            let far = tuples
                .iter()
                .filter_map(limit)
                .fold(1.0, f64::min)
                .max(1e-3);
            let one = |part: &f64| {
                let mut out = Poly::term(Monomial::power(own, first), whole.clone());
                for ((k, c), (_, w)) in start[1..].iter().zip(&way) {
                    let fine = far * part * top * by / reach(*k) / (20 * start.len()) as f64;
                    out.add(Monomial::power(own, *k), near(c + far * part * w, fine)?);
                }
                let sum = |(m, c): (&Monomial, &Q)| {
                    x.iter()
                        .map(|x| num_traits::Pow::pow(x, m.degree()))
                        .sum::<Q>()
                        * c
                };
                let sum = out.0.iter().map(sum).sum::<Q>();
                out.add(Monomial::ONE, -sum / Self::number(x.len()));
                Some(out)
            };
            [0.9, 0.6, 0.3, 0.1, 0.03].iter().filter_map(one).collect()
        };
        (0..start.len()).map(corner).collect()
    }

    /// Prove that a sum over all elements is nonnegative.
    fn settled(&self, p: &Poly, left: &mut usize) -> Result<Option<CrowdSum>> {
        let Some(s) = self.alone_question(p) else {
            return Ok(None);
        };
        let Some(l) = Levels::read(s, left)? else {
            return Ok(None);
        };
        let Some(cases) = l.above(&Q::zero(), left)? else {
            return Ok(None);
        };
        let sum = CrowdSum {
            polynomial: p.write(&self.s.names),
            cases,
        };
        Ok(self.holds(&sum, left)?.is_some().then_some(sum))
    }

    /// The row that such a sum gives, if its proof is right.
    fn holds(&self, sum: &CrowdSum, left: &mut usize) -> Result<Option<Mean>> {
        let p = Poly::read(&sum.polynomial, &self.s.names)?;
        let Some(s) = self.alone_question(&p) else {
            return Ok(None);
        };
        let Some(l) = Levels::read(s, left)? else {
            return Ok(None);
        };
        let proved = l.proves(&Field::default(), &Poly::default(), &sum.cases, left)?;
        Ok(proved.then(|| Mean {
            single: vec![p],
            ..Mean::default()
        }))
    }

    /// The crowd with the rows that a proof adds.
    pub fn tied(&self, size: Option<&Q>, sums: &[CrowdSum], left: &mut usize) -> Result<Self> {
        let size = size.ok_or(BAD)?;
        let mut out = self.weighted(size).ok_or(BAD)?;
        let mut rows = vec![];
        for s in sums {
            rows.push(out.holds(s, left)?.ok_or(BAD)?);
        }
        out.means.extend(rows);
        Ok(out)
    }
}
