//! Try relaxations of growing size until one of them proves a value.
use super::{
    ideal::Ideal,
    number::{rational, Field},
    point::{Dice, Finder},
    polynomial::{simplest, Monomial, Poly},
    search::{cliques, Certificate, Numeric, Relaxation},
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
        let own = |g: &Vec<usize>| (0..self.s.names.len()).all(|k| !self.s.equal[i].uses(k) || g.contains(&k));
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
                    .map(|(i, r)| r[..=i].iter().map(Q::to_string).collect())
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
        stage.settle(false, left)?;
        stage.turn(left)?;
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
        // All of them together give the face that holds every certificate.
        let finder = Finder::new(s);
        let around = s.starts(&n.moments);
        let mut faces = r.faces();
        let mut best: Option<(Field, Vec<Poly>, Poly)> = None;
        let mut all: Vec<(Field, Vec<Poly>)> = vec![];
        let mut idle = 0;
        for k in 0..200 {
            let spread = (0.05 * f64::from(k)).min(1.0);
            let start = around.iter().map(|(m, d)| m + spread * (d + 0.02) * dice.normal());
            let near = finder.approach(start.collect(), n.bound);
            let near = near.map(|x| finder.exact(&x, n.bound, left)).transpose()?.flatten();
            idle += 1;
            if let Some((field, x)) = near {
                let value = field.value(&s.objective, &x, left)?;
                let same = best.as_ref().is_none_or(|b| match (rational(&value), rational(&b.2)) {
                    (Some(a), Some(b)) => a == b,
                    (None, None) => field.write(&value) == b.0.write(&b.2),
                    _ => false,
                });
                // Every symmetry of the question moves optimal points to
                // optimal points.
                let mut open = if same { vec![v.unfold(&field, &x, self.names.len(), left)?] } else { vec![] };
                while let Some(full) = open.pop() {
                    let x = v.fold(&full);
                    let fits = best.is_none() || v.meets(&field, &x, left)?;
                    if !fits || best.is_none() && !self.attained(&field, &full, left)? {
                        continue;
                    }
                    let new = r.touch(&mut faces, &field, &x, left)?;
                    if best.is_none() {
                        best = Some((field.clone(), full.clone(), value.clone()));
                    }
                    if new {
                        idle = 0;
                        all.push((field.clone(), x));
                        for g in group {
                            let mut next = full.clone();
                            full.iter().zip(g).for_each(|(x, i)| next[*i] = x.clone());
                            open.push(next);
                        }
                    }
                }
            }
            if idle > if best.is_some() { 8 } else { 60 } {
                break;
            }
        }
        trace!("  point {:?} {:?}", best.as_ref().map(|(f, x, _)| x.iter().map(|x| f.write(x)).collect::<Vec<_>>()), start.elapsed());
        let Some((field, point, value)) = best else {
            return Ok(None);
        };
        let proof = if let Some(q) = rational(&value) {
            let mut c = r.within(&q, &faces, &size, left)?;
            trace!("  certificate {} {:?}", c.is_some(), start.elapsed());
            if c.is_none() {
                c = r.exact(&n, &[q], &size, left)?.map(|x| x.1);
                trace!("  certificate {} {:?}", c.is_some(), start.elapsed());
            }
            let Some(c) = c else { return Ok(None) };
            v.write(&value, c, power, ideal, left)?
        } else {
            trace!("  value {}", field.write(&value));
            let mut proof = None;
            for degree in [degree, degree + 2] {
                if proof.is_none() && degree <= super::DEGREE {
                    let reach = Reach { degree, ..reach };
                    proof = self.irrational(v, &field, &value, &all, reach, left)?;
                }
            }
            proof
        };
        let Some(proof) = proof else { return Ok(None) };
        let ok = self.proves(field.clone(), &value, &proof, left)?;
        trace!("  proved {ok} {:?}", start.elapsed());
        Ok(ok.then_some(Found { value, field, point: Some(point), proof }))
    }

    /// Name the roots in the value. Then the identity is rational again.
    fn irrational(
        &self,
        v: &View,
        field: &Field,
        value: &Poly,
        points: &[(Field, Vec<Poly>)],
        reach: Reach,
        left: &mut usize,
    ) -> Result<Option<Squares>> {
        let mut stage = v.stage.clone();
        stage.field = field.clone();
        let reach = Reach { level: reach.level.max(1), ..reach };
        for number in field.roots_of(value) {
            stage.apply(Step::Root { number }, left)?;
        }
        let Some(level) = stage.level(value) else {
            return Ok(None);
        };
        let new: Vec<usize> = (v.stage.s.names.len()..stage.s.names.len()).collect();
        let (mut centre, mut size, mut groups) = (v.centre.clone(), v.size.clone(), v.groups.clone());
        for i in &new {
            centre.push(Q::zero());
            size.push(1.0);
            groups.iter_mut().for_each(|g| g.push(*i));
        }
        let mut next = View::new(&stage, &groups, centre, size, left)?;
        next.s.objective = next.s.objective.minus(&level);
        let mut ideal = next.ideal(reach.degree, left)?;
        let Some(r) = next.relax(reach, &mut ideal, left)? else {
            return Ok(None);
        };
        trace!("  with roots: blocks {:?} rows {}", r.sizes(), r.rows());
        let mut faces = r.faces();
        for (own, x) in points {
            let mut x = x.clone();
            for (r, _) in &stage.named {
                // The same root, as this point spells it.
                let Some(i) = own.find(field, *r) else { return Ok(None) };
                x.push(Poly::unknown(i));
            }
            r.touch(&mut faces, own, &x, left)?;
        }
        let zero = Q::zero();
        let mut c = r.within(&zero, &faces, &next.size, left)?;
        if c.is_none() {
            if let Some(n) = r.numeric(&next.size, left)? {
                trace!("  with roots: bound {} other {}", n.bound, n.other);
                c = r.exact(&n, &[zero], &next.size, left)?.map(|x| x.1);
            }
        }
        trace!("  certificate {}", c.is_some());
        let Some(c) = c else { return Ok(None) };
        next.write(&Poly::default(), c, reach.power, &ideal, left)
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
