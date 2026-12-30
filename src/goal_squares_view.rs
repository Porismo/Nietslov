//! Coordinates for one relaxation. A shift brings the points near zero, and
//! merged monomials lower the degree. A certificate is written after the
//! shift, but without merged monomials.
use super::{
    ideal::Ideal,
    number::Field,
    point::{Finder, Region, Tie},
    polynomial::{float, simplest, Monomial, Poly},
    round::{Certificate, Piece},
    search::Relaxation,
    steps::{Stage, Step},
    symmetry::{orbit, Permutation},
    SquareBlock, Squares, Statement,
};
use crate::{Rational as Q, Result};
use num_traits::{One, Zero};
use std::collections::BTreeMap;

/// The size of one relaxation.
#[derive(Clone, Copy)]
pub(super) struct Reach {
    pub degree: u32,
    pub level: usize,
    pub power: u32,
}

#[derive(Clone)]
enum Origin {
    Row(usize),
    Sign(Monomial),
}

#[derive(Clone)]
enum Map {
    Shift(Vec<Q>),
    /// The monomial for each new unknown, and for each inequality the one
    /// that it comes from or the monomial that is nonnegative.
    Merge(Vec<Monomial>, Vec<Origin>),
}

pub(super) struct View {
    pub stage: Stage,
    /// The statement in these coordinates.
    pub s: Statement,
    pub size: Vec<f64>,
    map: Map,
    groups: Vec<Vec<usize>>,
}

impl View {
    pub fn shifted(
        stage: Stage,
        groups: Vec<Vec<usize>>,
        mut centre: Vec<Q>,
        size: Vec<f64>,
        left: &mut usize,
    ) -> Result<Self> {
        centre.resize(stage.s.names.len(), Q::zero());
        let mut s = stage.s.clone();
        for (i, c) in centre.iter().enumerate().filter(|c| !c.1.is_zero()) {
            s.shift(i, c, left)?;
        }
        Ok(Self {
            stage,
            s,
            size,
            map: Map::Shift(centre),
            groups,
        })
    }

    /// If all rows and the objective are polynomials in fewer or simpler
    /// independent monomials, these can stand in for the unknowns.
    pub fn merged(stage: Stage, samples: &[Vec<f64>]) -> Option<Self> {
        let s = &stage.s;
        let roots: Vec<usize> = stage.named.values().copied().collect();
        let sign = |i: usize| s.least.iter().position(|p| *p == Poly::unknown(i));
        // A single unknown with a sign needs no row of its own.
        let alone = |p: &Poly| p.0.len() == 1 && p.degree() == 1;
        let rows = s.equal.iter().filter(|p| !roots.iter().any(|r| p.uses(*r)));
        let least = s.least.iter().filter(|p| !alone(p));
        let mut all: Vec<Monomial> = (rows.chain(least).chain([&s.objective]))
            .flat_map(|p| p.0.keys().copied())
            .filter(|m| *m != Monomial::ONE)
            .collect();
        all.sort();
        all.dedup();
        let mut base: Vec<Monomial> = vec![];
        for m in &all {
            if express(*m, &base).is_none() {
                base.push(*m);
            }
            if base.len() > s.names.len() {
                return None;
            }
        }
        if !independent(&base) || base.iter().all(|m| m.degree() == 1) {
            return None;
        }
        let count = base.len();
        base.extend(roots.iter().map(|r| Monomial::power(*r, 1)));
        let change = |p: &Poly| -> Option<Poly> {
            let mut out = Poly::default();
            for (m, c) in &p.0 {
                out.add(express(*m, &base)?, c.clone());
            }
            Some(out)
        };
        let mut least = vec![];
        let mut from = vec![];
        for (j, m) in base[..count].iter().enumerate() {
            if m.powers().all(|(i, k)| k % 2 == 0 || sign(i).is_some()) {
                least.push(Poly::unknown(j));
                from.push(Origin::Sign(*m));
            }
        }
        for (k, p) in s.least.iter().enumerate().filter(|x| !alone(x.1)) {
            least.push(change(p)?);
            from.push(Origin::Row(k));
        }
        let typical = |m: &Monomial| {
            let v =
                samples.iter().map(|x| m.at(x).powi(2)).sum::<f64>() / samples.len().max(1) as f64;
            safe(v.sqrt())
        };
        let own = Statement {
            names: base.iter().map(|m| format!("{m:?}")).collect(),
            equal: s.equal.iter().map(change).collect::<Option<_>>()?,
            strict: vec![false; least.len()],
            least,
            apart: vec![],
            objective: change(&s.objective)?,
            open: vec![],
            exact: vec![],
            ..Statement::default()
        };
        Some(Self {
            size: base[..count].iter().map(typical).collect(),
            groups: vec![(0..count).collect()],
            s: own,
            map: Map::Merge(base, from),
            stage,
        })
    }

    /// The same coordinates after more steps.
    pub fn again(&self, stage: Stage, left: &mut usize) -> Result<Option<Self>> {
        Ok(match &self.map {
            Map::Shift(c) => {
                let (groups, size) = (self.groups.clone(), self.size.clone());
                Some(Self::shifted(stage, groups, c.clone(), size, left)?)
            }
            Map::Merge(..) => Self::merged(stage, &[]),
        })
    }

    /// Without merged monomials.
    fn outward(&self, p: &Poly, left: &mut usize) -> Result<Poly> {
        let Map::Merge(base, _) = &self.map else {
            return Ok(p.clone());
        };
        let mut out = Poly::default();
        for (m, c) in &p.0 {
            let mut q = Poly::constant(c.clone());
            for (j, k) in m.powers() {
                for _ in 0..k {
                    q = q.product(&Poly::term(base[j], Q::one()), left)?;
                }
            }
            out.combine(&q, &Q::one());
        }
        Ok(out)
    }

    /// The steps before the identity.
    fn steps(&self) -> Vec<Step> {
        let mut steps = self.stage.steps.clone();
        if let Map::Shift(centre) = &self.map {
            let s = &self.stage.s;
            let all = s.live().into_iter().filter(|i| !centre[*i].is_zero());
            let from: BTreeMap<_, _> = all
                .map(|i| (s.names[i].clone(), centre[i].to_string()))
                .collect();
            if !from.is_empty() {
                steps.push(Step::Shift { from });
            }
        }
        steps
    }

    /// A point of the stage in these coordinates.
    pub fn inward(&self, field: &Field, x: &[Poly], left: &mut usize) -> Result<Vec<Poly>> {
        match &self.map {
            Map::Shift(centre) => {
                let mut x = x.to_vec();
                for (x, c) in x.iter_mut().zip(centre) {
                    x.add(Monomial::ONE, -c);
                }
                Ok(x)
            }
            Map::Merge(base, _) => base
                .iter()
                .map(|m| field.value(&Poly::term(*m, Q::one()), x, left))
                .collect(),
        }
    }

    /// These coordinates in terms of the stage.
    pub fn places(&self) -> Vec<Poly> {
        match &self.map {
            Map::Shift(centre) => {
                let all = centre.iter().enumerate();
                all.map(|(i, c)| Poly::unknown(i).minus(&Poly::constant(c.clone())))
                    .collect()
            }
            Map::Merge(base, _) => base.iter().map(|m| Poly::term(*m, Q::one())).collect(),
        }
    }

    /// Where optimal points may lie, in the coordinates of the stage.
    pub fn region(
        &self,
        moments: &BTreeMap<Monomial, f64>,
        samples: &[Vec<f64>],
        ideal: &mut Ideal,
        left: &mut usize,
    ) -> Result<Region> {
        let n = self.stage.s.names.len();
        let mut joint = vec![0.0; n * n];
        let Map::Shift(centre) = &self.map else {
            let mean = |f: &dyn Fn(&Vec<f64>) -> f64| {
                samples.iter().map(f).sum::<f64>() / samples.len().max(1) as f64
            };
            let middle: Vec<f64> = (0..n).map(|i| mean(&|x| x[i])).collect();
            for i in 0..n {
                for k in 0..n {
                    joint[i * n + k] = mean(&|x| (x[i] - middle[i]) * (x[k] - middle[k]));
                }
            }
            let ties = Tie::all(&self.stage.s, &[], left)?;
            return Ok(Region::new(middle, joint, ties));
        };
        // The equations may have replaced a product by other ones.
        let mut of = |m: Monomial, left: &mut usize| -> Result<Option<f64>> {
            let p = ideal.form(m, left)?;
            Ok(p.0
                .iter()
                .map(|(m, c)| Some(float(c) * moments.get(m)?))
                .sum())
        };
        let (mut own, mut open) = (vec![], vec![]);
        for i in 0..n {
            let v = of(Monomial::power(i, 1), left)?;
            open.extend(v.is_none().then_some(i));
            own.push(v.unwrap_or(0.0));
        }
        for i in 0..n {
            for k in 0..=i {
                let m = Monomial::power(i, 1).times(Monomial::power(k, 1));
                let v = of(m, left)?.map_or(f64::from(u8::from(i == k)), |v| v - own[i] * own[k]);
                joint[i * n + k] = v;
                joint[k * n + i] = v;
            }
        }
        let middle = own.iter().zip(centre).map(|(m, c)| m + float(c)).collect();
        let ties = Tie::all(&self.stage.s, &open, left)?;
        Ok(Region::new(middle, joint, ties))
    }

    /// Whether a point satisfies the equations.
    pub fn meets(&self, field: &Field, x: &[Poly], left: &mut usize) -> Result<bool> {
        for p in &self.s.equal {
            if !field.value(p, x, left)?.is_zero() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The rows that are zero at a best point. With each of them comes whether
    /// the slope of the objective is a combination of the slopes of tight rows
    /// and equations only without it.
    pub fn tight(
        &self,
        field: &Field,
        x: &[Poly],
        left: &mut usize,
    ) -> Result<BTreeMap<usize, bool>> {
        let s = &self.s;
        let mut rows = vec![];
        for (i, p) in s.least.iter().enumerate() {
            if field.value(p, x, left)?.is_zero() {
                rows.push(i);
            }
        }
        let mut out: BTreeMap<usize, bool> = rows.iter().map(|i| (*i, false)).collect();
        // One line for each unknown.
        let mut lines = vec![];
        for i in s.live() {
            let all = rows.iter().map(|r| &s.least[*r]).chain(&s.equal);
            let slope = |p: &Poly| field.value(&p.derivative(i), x, left);
            let line: Result<Vec<Poly>> = all.chain([&s.objective]).map(slope).collect();
            lines.push(line?);
        }
        let mut at = 0;
        for c in 0..rows.len() + s.equal.len() {
            let Some(k) = (at..lines.len()).find(|&k| !lines[k][c].is_zero()) else {
                continue;
            };
            lines.swap(at, k);
            let Some(by) = field.inverted(&lines[at][c], left)? else {
                return Ok(out);
            };
            let own = lines[at].iter().map(|v| field.product(v, &by, left));
            let own: Vec<Poly> = own.collect::<Result<_>>()?;
            for line in &mut lines {
                let by = line[c].clone();
                if !by.is_zero() {
                    for (v, o) in line.iter_mut().zip(&own) {
                        *v = v.minus(&field.product(&by, o, left)?);
                    }
                }
            }
            lines[at] = own;
            at += 1;
        }
        // A row whose multiplier can only be zero has a line of its own.
        for line in &lines[..at] {
            let mut own = (0..line.len()).filter(|c| !line[*c].is_zero());
            if let (Some(c), None) = (own.next(), own.next()) {
                if let Some(r) = rows.get(c) {
                    out.insert(*r, true);
                }
            }
        }
        Ok(out)
    }

    /// The unknowns that stand for roots, in the order of the roots.
    pub fn roots(&self) -> Vec<usize> {
        let last = |i: &usize| match &self.map {
            Map::Shift(_) => *i,
            Map::Merge(base, _) => base
                .iter()
                .position(|m| *m == Monomial::power(*i, 1))
                .unwrap_or(*i),
        };
        self.stage.named.values().map(last).collect()
    }

    /// Rows inside one group get polynomial multipliers.
    fn local(&self, i: usize) -> bool {
        let (p, roots) = (&self.s.equal[i], self.roots());
        let own = |g: &Vec<usize>| {
            let mut all = (0..self.s.names.len()).filter(|k| p.uses(*k));
            all.all(|k| g.contains(&k) || roots.contains(&k))
        };
        self.groups.len() == 1 || self.groups.iter().any(own)
    }

    pub fn ideal(&self, degree: u32, left: &mut usize) -> Result<Ideal> {
        Ideal::new(&self.s.equal, |i| self.local(i), degree, left)
    }

    pub fn relax(
        &self,
        reach: Reach,
        ideal: &mut Ideal,
        left: &mut usize,
    ) -> Result<Option<Relaxation>> {
        let Reach {
            degree,
            level,
            power,
        } = reach;
        Relaxation::new(
            &self.s,
            &self.groups,
            &super::search::sign_changes(&self.s, &self.s.live()),
            vec![],
            ideal,
            degree,
            level,
            power,
            left,
        )
    }

    /// Relaxations of growing size.
    pub fn reaches(&self) -> Vec<Reach> {
        let s = &self.s;
        let equations = s.equal.iter().any(|p| !p.is_zero());
        let own = s.objective.degree().next_multiple_of(2);
        let rows = s.equal.iter().chain(&s.least);
        let top = rows
            .map(Poly::degree)
            .chain([own])
            .max()
            .unwrap_or(0)
            .next_multiple_of(2);
        let count = s.least.iter().filter(|p| p.degree() > 0).count();
        let levels = match (equations, count) {
            (_, 0) => 0..=0,
            (true, 1) => 0..=1,
            (false, 1) => 1..=1,
            (true, _) => 0..=3,
            (false, _) => 1..=3,
        };
        let mut out = vec![];
        for degree in (own..=(top + 4).min(super::DEGREE)).step_by(2) {
            out.extend(levels.clone().map(|level| Reach {
                degree,
                level,
                power: 0,
            }));
        }
        if count == 0 && !equations {
            let more = (1..=2).map(|power| Reach {
                degree: own + 2 * power,
                level: 0,
                power,
            });
            out.extend(more.filter(|r| r.degree <= super::DEGREE));
        }
        out
    }

    /// The certificate in text, with the multipliers of the equations.
    pub fn write(
        &self,
        value: &Poly,
        blocks: Certificate,
        power: u32,
        ideal: &Ideal,
        left: &mut usize,
    ) -> Result<Option<Squares>> {
        let s = &self.s;
        let names = &self.stage.s.names;
        let mut rest = s.objective.minus(value).times(&s.weight(power));
        let mut squares = vec![];
        for Piece {
            rows: own,
            basis,
            gram,
            ..
        } in blocks
        {
            let basis: Vec<Poly> = basis
                .into_iter()
                .map(|mut b| b.remove(&0).unwrap_or_default())
                .collect();
            let mut sum = super::weave(&basis, &gram, left)?;
            for r in &own {
                sum = sum.product(&s.least[*r], left)?;
            }
            rest = rest.minus(&sum);
            let Some((rows, factor)) = self.origin(&own) else {
                return Ok(None);
            };
            let mut lines = vec![];
            for p in &basis {
                lines.push(self.outward(p, left)?.product(&factor, left)?.write(names));
            }
            let mut entries = vec![];
            for (i, row) in gram.iter().enumerate() {
                let line = row[..=i]
                    .iter()
                    .map(|p| Ok(self.outward(p, left)?.write(names)));
                entries.push(line.collect::<Result<_>>()?);
            }
            squares.push(SquareBlock {
                rows,
                basis: lines,
                gram: entries,
            });
        }
        let Some(multipliers) = ideal.multipliers(&rest, left)? else {
            return Ok(None);
        };
        let mut equations = vec![];
        for (i, p) in multipliers {
            equations.push((i, self.outward(&p, left)?.write(names)));
        }
        Ok(Some(Squares {
            hidden: vec![],
            steps: self.steps(),
            power,
            squares,
            equations,
            divisors: vec![],
            averages: None,
        }))
    }

    /// The rows of the stage behind a product of rows, and a square root of
    /// what they leave over.
    fn origin(&self, own: &[usize]) -> Option<(Vec<usize>, Poly)> {
        let Map::Merge(_, from) = &self.map else {
            return Some((own.to_vec(), Poly::constant(Q::one())));
        };
        let mut rows = vec![];
        let mut all = Monomial::ONE;
        for r in own {
            match &from[*r] {
                Origin::Row(k) => rows.push(*k),
                Origin::Sign(m) => all = all.times(*m),
            }
        }
        let mut half = Monomial::ONE;
        for (i, k) in all.powers() {
            half = half.times(Monomial::power(i, k / 2));
            if k % 2 == 1 {
                rows.push(
                    self.stage
                        .s
                        .least
                        .iter()
                        .position(|p| *p == Poly::unknown(i))?,
                );
            }
        }
        Some((rows, Poly::term(half, Q::one())))
    }
}

/// The monomial as a product of the others, in terms of their places.
fn express(m: Monomial, base: &[Monomial]) -> Option<Monomial> {
    if m == Monomial::ONE {
        return Some(m);
    }
    base.iter().enumerate().find_map(|(j, b)| {
        let rest = express(m.over(b.divides(m).then_some(*b)?), base)?;
        (rest.get(j) < super::DEGREE).then(|| rest.times(Monomial::power(j, 1)))
    })
}

/// Whether no product of powers of the monomials is one.
fn independent(base: &[Monomial]) -> bool {
    let mut done: Vec<(usize, Vec<Q>)> = vec![];
    base.iter().all(|m| {
        let mut row: Vec<Q> = (0..super::WIDTH)
            .map(|i| Q::from_integer(m.get(i).into()))
            .collect();
        for (p, other) in &done {
            let c = &row[*p] / &other[*p];
            row.iter_mut().zip(other).for_each(|(x, y)| *x -= &c * y);
        }
        let Some(p) = row.iter().position(|x| !x.is_zero()) else {
            return false;
        };
        done.push((p, row));
        true
    })
}

fn safe(v: f64) -> f64 {
    if v.is_finite() && v > 1e-3 {
        v.min(1e4)
    } else {
        1.0
    }
}

/// A short centre of some points, and typical sizes around zero and around
/// that centre. Unknowns that can change places share a centre.
pub(super) fn layout(
    samples: &[Vec<f64>],
    n: usize,
    group: &[Permutation],
) -> (Vec<Q>, Vec<f64>, Vec<f64>) {
    let (mut centre, mut plain, mut inner) = (vec![], vec![], vec![]);
    for i in 0..n {
        let orbit = orbit(group, i);
        let count = ((samples.len() * orbit.len()) as f64).max(1.0);
        let mean = |f: &dyn Fn(f64) -> f64| -> f64 {
            samples
                .iter()
                .map(|x| orbit.iter().map(|&i| f(x[i])).sum::<f64>())
                .sum::<f64>()
                / count
        };
        let m = mean(&|x| x);
        let second = mean(&|x| x * x).sqrt();
        let spread = (second * second - m * m).max(0.0).sqrt();
        let near = |t: f64| simplest(m - t, m + t).unwrap_or_else(Q::zero);
        let c = if m.abs() > 0.7 * spread && m.abs() > 1e-6 {
            near((0.2 * spread).max(1e-6 * m.abs()))
        } else {
            Q::zero()
        };
        let off = float(&c);
        plain.push(safe(second));
        inner.push(safe(mean(&|x| (x - off) * (x - off)).sqrt()));
        centre.push(c);
    }
    (centre, plain, inner)
}

impl Finder {
    /// Points that meet all rows. Later rounds start around the middle of
    /// the earlier points, so that no side of the domain is preferred.
    pub fn samples(
        &self,
        dice: &mut super::point::Dice,
        left: &mut usize,
    ) -> Result<Vec<Vec<f64>>> {
        let n = self.width();
        let mut all: Vec<Vec<f64>> = vec![];
        for round in 0..3 {
            let count = all.len().max(1) as f64;
            let middle: Vec<f64> = (0..n)
                .map(|i| all.iter().map(|x| x[i]).sum::<f64>() / count)
                .collect();
            let square = |x: &Vec<f64>| {
                x.iter()
                    .zip(&middle)
                    .map(|(a, b)| (a - b).powi(2))
                    .sum::<f64>()
            };
            let total = all.iter().map(square).sum::<f64>() / count / n.max(1) as f64;
            let spread = if round == 0 {
                1.0
            } else {
                total.sqrt().clamp(0.1, 100.0)
            };
            let mut next = vec![];
            for k in 0..20 {
                let far = [0.5, 1.0, 2.0, 4.0][k % 4] * spread;
                next.extend(self.meet(
                    middle.iter().map(|m| m + far * dice.normal()).collect(),
                    left,
                )?);
            }
            if next.len() > 4 {
                all = next;
            }
        }
        Ok(all)
    }
}
