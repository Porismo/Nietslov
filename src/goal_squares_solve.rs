//! Try relaxations of growing size until one of them proves a value.
use super::{
    ideal::Ideal,
    number::{rational, Field},
    point::{Dice, Finder},
    polynomial::{simplest, Monomial, Poly},
    round::Certificate,
    scalar::{Extension, Rationals, Scalars},
    search::{cliques, Numeric, Relaxation},
    steps::{Stage, Step},
    symmetry::{orbit, Permutation},
    SquareBlock, Squares, Statement,
};
use crate::{Rational as Q, Result};
use num_traits::Zero;

/// A proved value. Without a point it is only a bound.
pub(in crate::goal) struct Found {
    pub value: Poly,
    pub field: Field,
    pub point: Option<Vec<Poly>>,
    pub proof: Squares,
}

/// The size of one relaxation.
#[derive(Clone, Copy)]
struct Reach {
    degree: u32,
    level: usize,
    power: u32,
}

/// A stage in coordinates around a centre, with typical sizes.
struct View {
    stage: Stage,
    s: Statement,
    centre: Vec<Q>,
    size: Vec<f64>,
    groups: Vec<Vec<usize>>,
}

impl View {
    fn new(stage: &Stage, groups: &[Vec<usize>], centre: Vec<Q>, size: Vec<f64>, left: &mut usize) -> Result<Self> {
        let mut s = stage.s.clone();
        for (i, c) in centre.iter().enumerate().filter(|c| !c.1.is_zero()) {
            let mut by = Poly::unknown(i);
            by.add(Monomial::ONE, c.clone());
            for p in s.rows_mut() {
                *p = p.substitute(i, &by, left)?;
            }
        }
        Ok(Self {
            stage: stage.clone(),
            s,
            centre,
            size,
            groups: groups.to_vec(),
        })
    }

    /// Back to the coordinates of the stage.
    fn outward(&self, p: &Poly, left: &mut usize) -> Result<Poly> {
        let mut p = p.clone();
        for (i, c) in self.centre.iter().enumerate().filter(|c| !c.1.is_zero()) {
            let mut by = Poly::unknown(i);
            by.add(Monomial::ONE, -c);
            p = p.substitute(i, &by, left)?;
        }
        Ok(p)
    }

    /// All declared unknowns from the coordinates of this view.
    fn unfold(&self, field: &Field, x: &[Poly], count: usize, left: &mut usize) -> Result<Vec<Poly>> {
        let mut x = x.to_vec();
        for (x, c) in x.iter_mut().zip(&self.centre) {
            x.add(Monomial::ONE, c.clone());
        }
        self.stage.complete(field, &mut x, left)?;
        x.truncate(count);
        Ok(x)
    }

    fn fold(&self, x: &[Poly]) -> Vec<Poly> {
        let mut x = x.to_vec();
        for (x, c) in x.iter_mut().zip(&self.centre) {
            x.add(Monomial::ONE, -c);
        }
        x
    }

    /// Whether a point satisfies the equations of this view.
    fn meets(&self, field: &Field, x: &[Poly], left: &mut usize) -> Result<bool> {
        for p in &self.s.equal {
            if !field.value(p, x, left)?.is_zero() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Rows inside one group get polynomial multipliers.
    fn local(&self, i: usize) -> bool {
        let root = |k| self.stage.named.values().any(|r| *r == k);
        let all = 0..self.s.names.len();
        let own = |g: &Vec<usize>| all.clone().all(|k| !self.s.equal[i].uses(k) || g.contains(&k) || root(k));
        self.groups.len() == 1 || self.groups.iter().any(own)
    }

    fn ideal(&self, degree: u32, left: &mut usize) -> Result<Ideal> {
        Ideal::new(&self.s.equal, |i| self.local(i), degree, left)
    }

    fn relax(&self, reach: Reach, ideal: &mut Ideal, left: &mut usize) -> Result<Option<Relaxation>> {
        let Reach { degree, level, power } = reach;
        Relaxation::new(&self.s, &self.groups, ideal, degree, level, power, left)
    }

    /// The certificate in text, with the multipliers of the equations.
    fn write(&self, value: &Poly, blocks: Certificate, power: u32, ideal: &Ideal, left: &mut usize) -> Result<Option<Squares>> {
        let s = &self.s;
        let mut rest = s.objective.minus(value).times(&s.weight(power));
        let mut squares = vec![];
        for (rows, basis, gram) in blocks {
            let mut sum = super::weave(&basis, &gram, left)?;
            for r in &rows {
                sum = sum.product(&s.least[*r], left)?;
            }
            rest = rest.minus(&sum);
            let mut lines = vec![];
            for p in &basis {
                lines.push(self.outward(p, left)?.write(&s.names));
            }
            squares.push(SquareBlock {
                rows,
                basis: lines,
                gram: (gram.iter().enumerate())
                    .map(|(i, r)| r[..=i].iter().map(|p| p.write(&s.names)).collect())
                    .collect(),
            });
        }
        let Some(multipliers) = ideal.multipliers(&rest, left)? else {
            return Ok(None);
        };
        let mut equations = vec![];
        for (i, p) in multipliers {
            equations.push((i, self.outward(&p, left)?.write(&s.names)));
        }
        Ok(Some(Squares {
            steps: self.stage.steps.clone(),
            power,
            squares,
            equations,
        }))
    }
}

impl Statement {
    pub fn solve(&self, left: &mut usize) -> Result<Option<Found>> {
        let group = self.symmetries(left)?;
        let mut stage = Stage::new(self.clone(), Field::default());
        stage.settle(true, left)?;
        let groups = cliques(&stage.s);
        let largest = groups.iter().map(Vec::len).max().unwrap_or(0);
        stage.show();
        trace!("cliques {groups:?}");
        if groups.len() > 1 && largest <= 4 {
            if let Some(f) = self.climb(&stage, &groups, &group, left)? {
                return Ok(Some(f));
            }
        }
        // Solved rows hide motions, so look for motions first.
        stage.turn(left)?;
        stage.settle(false, left)?;
        stage.scale(left)?;
        stage.settle(false, left)?;
        stage.show();
        let live = stage.s.live();
        self.climb(&stage, &[live], &group, left)
    }

    fn climb(&self, stage: &Stage, groups: &[Vec<usize>], group: &[Permutation], left: &mut usize) -> Result<Option<Found>> {
        let s = &stage.s;
        let mut dice = Dice::new(1);
        let (centre, size) = Finder::new(s).layout(&s.symmetries(left)?, &mut dice);
        trace!("symmetries {} centre {} size {size:.1?}", group.len(), centre.iter().map(Q::to_string).collect::<Vec<_>>().join(" "));
        if s.objective.degree() == 0 {
            return self.constant(stage, left);
        }
        let plain = centre.iter().all(Q::is_zero);
        let zero = vec![Q::zero(); centre.len()];
        let mut views = vec![View::new(stage, groups, zero, size.0, left)?];
        if !plain {
            views.push(View::new(stage, groups, centre, size.1, left)?);
        }
        let equations = s.equal.iter().any(|p| !p.is_zero());
        let own = s.objective.degree();
        let rows = s.equal.iter().chain(&s.least);
        let first = rows.map(Poly::degree).chain([own]).max().unwrap_or(0).next_multiple_of(2);
        let count = s.least.iter().filter(|p| p.degree() > 0).count();
        for degree in (own.next_multiple_of(2)..=(first + 4).min(super::DEGREE)).step_by(2) {
            let mut ideals = vec![];
            for v in &views {
                ideals.push(v.ideal(degree, left)?);
            }
            let levels: &[usize] = match (equations, count) {
                (_, 0) => &[0],
                (true, 1) => &[0, 1],
                (false, 1) => &[1],
                (true, _) => &[0, 1, 2, 3],
                (false, _) => &[1, 2, 3],
            };
            for &level in levels {
                for (v, ideal) in views.iter().zip(&mut ideals) {
                    let reach = Reach { degree, level, power: 0 };
                    if let Some(f) = self.attempt(v, group, ideal, reach, &mut dice, left)? {
                        return Ok(Some(f));
                    }
                }
            }
        }
        if count == 0 && !equations {
            for power in 1..=2 {
                let degree = own.next_multiple_of(2) + 2 * power;
                if degree <= super::DEGREE {
                    let mut ideal = views[0].ideal(degree, left)?;
                    let reach = Reach { degree, level: 0, power };
                    if let Some(f) = self.attempt(&views[0], group, &mut ideal, reach, &mut dice, left)? {
                        return Ok(Some(f));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Any point is optimal if the equations fix the objective.
    fn constant(&self, stage: &Stage, left: &mut usize) -> Result<Option<Found>> {
        let finder = Finder::new(&stage.s);
        let mut dice = Dice::new(2);
        let value = stage.s.objective.get(Monomial::ONE);
        let near = super::polynomial::float(&value);
        for _ in 0..60 {
            let start = (0..stage.s.names.len()).map(|_| dice.normal()).collect();
            let Some(x) = finder.approach(start, near) else { continue };
            if let Some((field, mut x)) = finder.exact(&x, near, left)? {
                stage.complete(&field, &mut x, left)?;
                if self.attained(&field, &x, left)? {
                    return Ok(Some(Found {
                        value: Poly::constant(value),
                        field,
                        point: Some(x),
                        proof: Squares {
                            steps: stage.steps.clone(),
                            ..Squares::default()
                        },
                    }));
                }
            }
        }
        Ok(None)
    }

    fn attempt(&self, v: &View, group: &[Permutation], ideal: &mut Ideal, reach: Reach, dice: &mut Dice, left: &mut usize) -> Result<Option<Found>> {
        let s = &v.s;
        let start = std::time::Instant::now();
        let Reach { degree, level, power } = reach;
        let Some(r) = v.relax(reach, ideal, left)? else {
            trace!("degree {degree} level {level} power {power}: no relaxation");
            return Ok(None);
        };
        trace!("degree {degree} level {level} power {power}: blocks {:?} rows {} built {:?}", r.sizes(), r.rows(), start.elapsed());
        let mut size = v.size.clone();
        let Some(mut n) = r.numeric(&size, left)? else {
            trace!("  no numeric result");
            return Ok(None);
        };
        trace!("  bound {} other {} converged {} {:?}", n.bound, n.other, n.converged, start.elapsed());
        let better = n.typical(&size);
        if better.iter().zip(&size).any(|(a, b)| !(0.4..2.5).contains(&(a / b))) {
            if let Some(m) = r.numeric(&better, left)? {
                trace!("  rescaled bound {} other {} converged {} {:?}", m.bound, m.other, m.converged, start.elapsed());
                if m.converged || !n.converged {
                    (n, size) = (m, better);
                }
            }
        }
        if !n.converged {
            return Ok(None);
        }
        // A point whose value meets the bound shows that the bound is tight.
        let mut hunt = Hunt {
            question: self,
            v,
            r: &r,
            finder: Finder::new(s),
            bound: n.bound,
            around: s.starts(&n.moments),
            tries: 0,
        };
        let Some((field, x, point)) = hunt.first(dice, left)? else {
            trace!("  point None {:?}", start.elapsed());
            return Ok(None);
        };
        let value = field.value(&s.objective, &x, left)?;
        trace!("  point {:?} value {} {:?}", point.iter().map(|x| field.write(x)).collect::<Vec<_>>(), field.write(&value), start.elapsed());
        let first = (&field, x.as_slice());
        let proof = if let Some(q) = rational(&value) {
            let c = hunt.certificate(&Rationals, &q, first, &n, &size, group, dice, left)?;
            let level = Poly::constant(q);
            c.map(|c| v.write(&level, c, power, ideal, left)).transpose()?.flatten()
        } else {
            // The certificate needs the roots in the value. They get names.
            let mut stage = v.stage.clone();
            stage.field = Field::default();
            for number in field.roots_of(&value) {
                stage.apply(Step::Root { number }, left)?;
            }
            let named = stage.named.values().copied().collect();
            let numbers = Extension::new(stage.field.clone(), named);
            let own = numbers.as_ref().and_then(|k| k.split(&field, &value));
            let own = own.filter(|v| v.len() == 1).and_then(|mut v| v.remove(&Monomial::ONE));
            match (numbers, own) {
                (Some(k), Some(q)) => {
                    let c = hunt.certificate(&k, &q, first, &n, &size, group, dice, left)?;
                    let mut centre = v.centre.clone();
                    centre.resize(stage.s.names.len(), Q::zero());
                    let next = View::new(&stage, &v.groups, centre, size.clone(), left)?;
                    let write = |c| {
                        let ideal = next.ideal(degree, left)?;
                        next.write(&k.level(&q), c, power, &ideal, left)
                    };
                    c.map(write).transpose()?.flatten()
                }
                _ => None,
            }
        };
        trace!("  certificate {} {:?}", proof.is_some(), start.elapsed());
        let Some(proof) = proof else { return Ok(None) };
        let ok = self.proves(field.clone(), &value, &proof, left)?;
        trace!("  proved {ok} {:?}", start.elapsed());
        Ok(ok.then_some(Found { value, field, point: Some(point), proof }))
    }
}

/// Exact points whose value is the numerical bound.
struct Hunt<'a> {
    question: &'a Statement,
    v: &'a View,
    r: &'a Relaxation,
    finder: Finder<'a>,
    bound: f64,
    around: Vec<(f64, f64)>,
    tries: u32,
}

impl Hunt<'_> {
    /// Start near the moments, later farther away.
    fn next(&mut self, dice: &mut Dice, left: &mut usize) -> Result<Option<(Field, Vec<Poly>)>> {
        let spread = (0.05 * f64::from(self.tries)).min(1.0);
        self.tries += 1;
        let start = self.around.iter().map(|(m, d)| m + spread * (d + 0.02) * dice.normal());
        let Some(x) = self.finder.approach(start.collect(), self.bound) else {
            return Ok(None);
        };
        self.finder.exact(&x, self.bound, left)
    }

    /// The first point, and all of its declared unknowns.
    fn first(&mut self, dice: &mut Dice, left: &mut usize) -> Result<Option<(Field, Vec<Poly>, Vec<Poly>)>> {
        for _ in 0..60 {
            if let Some((field, x)) = self.next(dice, left)? {
                let full = self.v.unfold(&field, &x, self.question.names.len(), left)?;
                if self.question.attained(&field, &full, left)? {
                    return Ok(Some((field, x, full)));
                }
            }
        }
        Ok(None)
    }

    /// Every square vanishes at every optimal point. Together they give the
    /// face that holds the certificates.
    #[allow(clippy::too_many_arguments)]
    fn certificate<S: Scalars>(
        &mut self,
        scalars: &S,
        value: &S::N,
        first: (&Field, &[Poly]),
        n: &Numeric,
        size: &[f64],
        group: &[Permutation],
        dice: &mut Dice,
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let mut faces = self.r.faces();
        let mut near = Some((first.0.clone(), first.1.to_vec()));
        let mut idle = 0;
        while idle < 8 && self.tries < 200 {
            idle += 1;
            if let Some((field, x)) = near {
                let own = field.value(&self.v.s.objective, &x, left)?;
                let mut own = scalars.split(&field, &own).unwrap_or_default();
                let at = own.remove(&Monomial::ONE);
                // Every symmetry of the question moves optimal points to
                // optimal points.
                let mut open = vec![];
                if own.is_empty() && at.unwrap_or_else(|| scalars.number(&Q::zero())) == *value {
                    open.push(self.v.unfold(&field, &x, self.question.names.len(), left)?);
                }
                while let Some(full) = open.pop() {
                    let x = self.v.fold(&full);
                    if self.v.meets(&field, &x, left)? && self.r.touch(scalars, &mut faces, &field, &x, left)? {
                        idle = 0;
                        for g in group {
                            let mut next = full.clone();
                            full.iter().zip(g).for_each(|(x, i)| next[*i] = x.clone());
                            open.push(next);
                        }
                    }
                }
            }
            near = self.next(dice, left)?;
        }
        if let Some(c) = self.r.within(scalars, value, &faces, size, left)? {
            return Ok(Some(c));
        }
        self.r.exact(scalars, value, n, size, left)
    }
}

impl Numeric {
    /// Sizes of the unknowns under the moments.
    fn typical(&self, size: &[f64]) -> Vec<f64> {
        let one = |(i, old): (usize, &f64)| {
            let second = self.moments.get(&Monomial::power(i, 2)).copied();
            let first = self.moments.get(&Monomial::power(i, 1)).copied();
            let v = second.map_or_else(|| first.map(f64::abs), |s| Some(s.max(0.0).sqrt()));
            v.filter(|v| v.is_finite() && *v > 1e-3).map_or(*old, |v| v.min(1e4))
        };
        size.iter().enumerate().map(one).collect()
    }
}

impl Finder<'_> {
    /// A short centre of the points that meet all rows, and typical sizes
    /// around zero and around that centre.
    fn layout(&self, group: &[Permutation], dice: &mut Dice) -> (Vec<Q>, (Vec<f64>, Vec<f64>)) {
        let n = self.width();
        // Later rounds start around the middle of the earlier points, so
        // that no side of the domain is preferred.
        let mut all: Vec<Vec<f64>> = vec![];
        for round in 0..3 {
            let middle = |i: usize| all.iter().map(|x| x[i]).sum::<f64>() / all.len().max(1) as f64;
            let middle: Vec<f64> = (0..n).map(middle).collect();
            let square = |x: &Vec<f64>| x.iter().zip(&middle).map(|(a, b)| (a - b).powi(2)).sum::<f64>();
            let total = all.iter().map(square).sum::<f64>() / (all.len().max(1) * n.max(1)) as f64;
            let spread = if round == 0 { 1.0 } else { total.sqrt().clamp(0.1, 100.0) };
            let next = (0..20).filter_map(|k| {
                let far = [0.5, 1.0, 2.0, 4.0][k % 4] * spread;
                self.meet(middle.iter().map(|m| m + far * dice.normal()).collect())
            });
            let next: Vec<_> = next.collect();
            if next.len() > 4 {
                all = next;
            }
        }
        let mut centre = vec![];
        let (mut plain, mut inner) = (vec![], vec![]);
        for i in 0..n {
            // Unknowns that can change places share a centre.
            let orbit = orbit(group, i);
            let count = ((all.len() * orbit.len()) as f64).max(1.0);
            let mean = |f: &dyn Fn(f64) -> f64| -> f64 {
                all.iter().map(|x| orbit.iter().map(|&i| f(x[i])).sum::<f64>()).sum::<f64>() / count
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
            let off = super::polynomial::float(&c);
            let own = mean(&|x| (x - off) * (x - off)).sqrt();
            let safe = |v: f64| if v.is_finite() && v > 1e-3 { v.min(1e4) } else { 1.0 };
            plain.push(safe(second));
            inner.push(safe(own));
            centre.push(c);
        }
        (centre, (plain, inner))
    }
}

impl Stage {
    fn show(&self) {
        let s = &self.s;
        trace!("unknowns {:?} steps {}", s.live().len(), self.steps.len());
        for step in &self.steps { trace!("  {step:?}"); }
        for p in s.equal.iter().filter(|p| !p.is_zero()) { trace!("  0 = {}", p.write(&s.names)); }
        for p in &s.least { trace!("  0 <= {}", p.write(&s.names)); }
        trace!("  least {}", s.objective.write(&s.names));
    }
}
