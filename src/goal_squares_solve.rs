//! Try relaxations of growing size until one of them proves a value.
use super::{
    ideal::Ideal,
    number::Field,
    point::{Dice, Finder},
    polynomial::{Monomial, Poly},
    search::{cliques, Numeric, Relaxation},
    steps::Stage,
    SquareBlock, Squares, Statement,
};
use crate::{Rational as Q, Result};

/// A proved value. Without a point it is only a bound.
pub(in crate::goal) struct Found {
    pub value: Poly,
    pub field: Field,
    pub point: Option<Vec<Poly>>,
    pub proof: Squares,
}


impl Statement {
    pub fn solve(&self, left: &mut usize) -> Result<Option<Found>> {
        let mut stage = Stage::new(self.clone(), Field::default());
        stage.settle(true, left)?;
        let groups = cliques(&stage.s);
        let largest = groups.iter().map(Vec::len).max().unwrap_or(0);
        stage.show();
        trace!("cliques {groups:?}");
        if groups.len() > 1 && largest <= 4 {
            if let Some(f) = self.climb(&stage, &groups, left)? {
                return Ok(Some(f));
            }
        }
        stage.settle(false, left)?;
        stage.turn(left)?;
        stage.scale(left)?;
        stage.settle(false, left)?;
        stage.show();
        let live = stage.s.live();
        self.climb(&stage, &[live], left)
    }

    fn climb(&self, stage: &Stage, groups: &[Vec<usize>], left: &mut usize) -> Result<Option<Found>> {
        let s = &stage.s;
        if s.objective.degree() == 0 {
            return Ok(None);
        }
        let local = |i: usize| {
            groups.len() == 1 || groups.iter().any(|g| (0..s.names.len()).all(|k| !s.equal[i].uses(k) || g.contains(&k)))
        };
        let rows = || s.equal.iter().chain(&s.least);
        let equations = s.equal.iter().any(|p| !p.is_zero());
        let own = s.objective.degree();
        let first = rows().map(Poly::degree).chain([own]).max().unwrap_or(0).next_multiple_of(2);
        let count = s.least.iter().filter(|p| p.degree() > 0).count();
        for degree in (own.next_multiple_of(2)..=(first + 4).min(super::DEGREE)).step_by(2) {
            let mut ideal = Ideal::new(&s.equal, local, degree, left)?;
            let levels: &[usize] = match (equations, count) {
                (_, 0) => &[0],
                (true, 1) => &[0, 1],
                (false, 1) => &[1],
                (true, _) => &[0, 1, 2, 3],
                (false, _) => &[1, 2, 3],
            };
            for &level in levels {
                if let Some(f) = self.attempt(stage, groups, &mut ideal, degree, level, 0, left)? {
                    return Ok(Some(f));
                }
            }
        }
        if count == 0 && !equations {
            for power in 1..=2 {
                let degree = own.next_multiple_of(2) + 2 * power;
                if degree <= super::DEGREE {
                    let mut ideal = Ideal::new(&[], local, degree, left)?;
                    if let Some(f) = self.attempt(stage, groups, &mut ideal, degree, 0, power, left)? {
                        return Ok(Some(f));
                    }
                }
            }
        }
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    fn attempt(
        &self,
        stage: &Stage,
        groups: &[Vec<usize>],
        ideal: &mut Ideal,
        degree: u32,
        level: usize,
        power: u32,
        left: &mut usize,
    ) -> Result<Option<Found>> {
        let s = &stage.s;
        let start = std::time::Instant::now();
        let Some(r) = Relaxation::new(s, groups, ideal, degree, level, power, left)? else {
            trace!("degree {degree} level {level} power {power}: no relaxation");
            return Ok(None);
        };
        trace!("degree {degree} level {level} power {power}: blocks {:?} rows {} built {:?}", r.sizes(), r.rows(), start.elapsed());
        let mut size = vec![1.0; s.names.len()];
        let Some(mut n) = r.numeric(&size, left)? else {
            trace!("  no numeric result");
            return Ok(None);
        };
        trace!("  bound {} other {} converged {} {:?}", n.bound, n.other, n.converged, start.elapsed());
        let typical = |n: &Numeric| -> Vec<f64> {
            let one = |i: usize| {
                let second = n.moments.get(&Monomial::power(i, 2)).copied();
                let first = n.moments.get(&Monomial::power(i, 1)).copied().unwrap_or(0.0);
                let v = second.map_or(first.abs(), |s| s.max(0.0).sqrt());
                if v.is_finite() && v > 1e-3 { v.min(1e4) } else { 1.0 }
            };
            (0..s.names.len()).map(one).collect()
        };
        let better = typical(&n);
        if better.iter().any(|v| !(0.4..2.5).contains(v)) {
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
        let mut dice = Dice::new(1);
        let around = s.starts(&n.moments);
        let mut faces = r.faces();
        let mut best: Option<(Field, Vec<Poly>, Poly)> = None;
        let mut idle = 0;
        for k in 0..200 {
            let spread = (0.05 * f64::from(k)).min(1.0);
            let start = around.iter().map(|(m, d)| m + spread * (d + 0.02) * dice.normal());
            let near = finder.approach(start.collect(), n.bound);
            let near = near.map(|x| finder.exact(&x, n.bound, left)).transpose()?.flatten();
            let mut new = false;
            if let Some((field, x)) = near {
                let mut x = x;
                stage.complete(&field, &mut x, left)?;
                let value = field.value(&self.objective, &x, left)?;
                let same = best.as_ref().is_none_or(|b| {
                    let both = super::number::rational(&value);
                    both.is_some() && both == super::number::rational(&b.2)
                });
                if same && self.attained(&field, &x, left)? {
                    new = r.touch(&mut faces, &field, &x, left)?;
                    if best.is_none() {
                        best = Some((field, x, value));
                    }
                }
            }
            idle = if new { 0 } else { idle + 1 };
            if idle > if best.is_some() { 12 } else { 60 } {
                break;
            }
        }
        trace!("  point {:?} {:?}", best.as_ref().map(|(f, x, _)| x.iter().map(|x| f.write(x)).collect::<Vec<_>>()), start.elapsed());
        let Some((field, mut x, value)) = best else {
            return Ok(None);
        };
        let Some(v) = super::number::rational(&value) else {
            trace!("  irrational value {}", field.write(&value));
            return Ok(None);
        };
        let mut c = r.within(&v, &faces, &size, left)?;
        trace!("  certificate {} {:?}", c.is_some(), start.elapsed());
        if c.is_none() {
            c = r.exact(&n, &[v.clone()], &size, left)?.map(|x| x.1);
            trace!("  certificate {} {:?}", c.is_some(), start.elapsed());
        }
        let Some(c) = c else { return Ok(None) };
        let proof = s.write(&v, c, power, ideal, left)?;
        let Some(proof) = proof else { return Ok(None) };
        let mut proof = proof;
        proof.steps = stage.steps.clone();
        x.truncate(self.names.len());
        let ok = self.proves(field.clone(), &value, &proof, left)?;
        trace!("  proved {ok} {:?}", start.elapsed());
        Ok(ok.then_some(Found { value, field, point: Some(x), proof }))
    }

    /// The certificate in text, with the multipliers of the equations.
    fn write(
        &self,
        value: &Q,
        blocks: super::search::Certificate,
        power: u32,
        ideal: &Ideal,
        left: &mut usize,
    ) -> Result<Option<Squares>> {
        let mut rest = self.objective.minus(&Poly::constant(value.clone()));
        rest = rest.times(&self.weight(power));
        let mut squares = vec![];
        for (rows, basis, gram) in blocks {
            let mut sum = super::weave(&basis, &gram, left)?;
            for r in &rows {
                sum = sum.product(&self.least[*r], left)?;
            }
            rest = rest.minus(&sum);
            squares.push(SquareBlock {
                rows,
                basis: basis.iter().map(|p| p.write(&self.names)).collect(),
                gram: (gram.iter().enumerate())
                    .map(|(i, r)| r[..=i].iter().map(Q::to_string).collect())
                    .collect(),
            });
        }
        let Some(equations) = ideal.multipliers(&rest, left)? else {
            return Ok(None);
        };
        Ok(Some(Squares {
            steps: vec![],
            power,
            squares,
            equations: (equations.into_iter())
                .map(|(i, p)| (i, p.write(&self.names)))
                .collect(),
        }))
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
