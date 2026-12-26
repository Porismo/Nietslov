//! Try relaxations of growing size until one of them proves a value.
use super::{
    number::{rational, Field},
    point::{Dice, Finder, Region},
    polynomial::{float, Monomial, Poly},
    round::Certificate,
    scalar::{Extension, Rationals, Scalars},
    search::{cliques, Numeric, Relaxation},
    steps::{Stage, Step},
    symmetry::Permutation,
    view::{layout, Reach, View},
    Squares, Statement,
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

impl Statement {
    /// Show that the equations fix the objective.
    pub fn determine(&self, left: &mut usize) -> Result<Option<Found>> {
        let mut stage = Stage::new(self.clone(), Field::default());
        if !stage.express(left)? {
            return Ok(None);
        }
        let mut climb = Climb {
            question: self,
            group: vec![],
            dice: Dice::new(1),
        };
        climb.constant(&stage, left)
    }

    pub fn solve(&self, left: &mut usize) -> Result<Option<Found>> {
        let mut climb = Climb {
            question: self,
            group: self.symmetries(left)?,
            dice: Dice::new(1),
        };
        let mut stage = Stage::new(self.clone(), Field::default());
        stage.settle(true, left)?;
        let groups = cliques(&stage.s);
        let largest = groups.iter().map(Vec::len).max().unwrap_or(0);
        trace!("cliques {groups:?}");
        if groups.len() > 1 && largest <= 4 {
            if let Some(f) = climb.run(&stage, groups, left)? {
                return Ok(Some(f));
            }
        }
        // Solved rows hide motions, so look for motions first.
        stage.turn(left)?;
        stage.settle(false, left)?;
        stage.scale(left)?;
        stage.settle(false, left)?;
        let live = stage.s.live();
        climb.run(&stage, vec![live], left)
    }
}

/// The search for one question.
struct Climb<'a> {
    question: &'a Statement,
    /// Permutations that keep the question.
    group: Vec<Permutation>,
    dice: Dice,
}

impl Climb<'_> {
    fn run(&mut self, stage: &Stage, groups: Vec<Vec<usize>>, left: &mut usize) -> Result<Option<Found>> {
        let s = &stage.s;
        stage.show();
        if s.objective.degree() == 0 {
            return self.constant(stage, left);
        }
        let samples = Finder::new(s).samples(&mut self.dice);
        let (centre, plain, inner) = layout(&samples, s.names.len(), &s.symmetries(left)?);
        trace!("centre {} size {plain:.1?} {inner:.1?}", centre.iter().map(Q::to_string).collect::<Vec<_>>().join(" "));
        let mut views = vec![];
        if groups.len() == 1 {
            views.extend(View::merged(stage.clone(), &samples));
        }
        views.push(View::shifted(stage.clone(), groups.clone(), vec![], plain, left)?);
        if !centre.iter().all(Q::is_zero) {
            views.push(View::shifted(stage.clone(), groups, centre, inner, left)?);
        }
        let reaches: Vec<Vec<Reach>> = views.iter().map(View::reaches).collect();
        for step in 0..reaches.iter().map(Vec::len).max().unwrap_or(0) {
            for (v, reaches) in views.iter().zip(&reaches) {
                if let Some(reach) = reaches.get(step) {
                    if let Some(f) = self.attempt(v, *reach, &samples, left)? {
                        return Ok(Some(f));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Any point is optimal if the equations fix the objective.
    fn constant(&mut self, stage: &Stage, left: &mut usize) -> Result<Option<Found>> {
        let value = stage.s.objective.get(Monomial::ONE);
        let mut hunt = Hunt {
            question: self.question,
            stage,
            finder: Finder::new(&stage.s),
            bound: float(&value),
            around: Region::even(stage.s.names.len()),
            tries: 20,
        };
        let point = hunt.first(&mut self.dice, left)?;
        Ok(point.map(|(field, _, x)| Found {
            value: Poly::constant(value),
            field,
            point: Some(x),
            proof: Squares {
                steps: stage.steps.clone(),
                ..Squares::default()
            },
        }))
    }

    fn attempt(&mut self, v: &View, reach: Reach, samples: &[Vec<f64>], left: &mut usize) -> Result<Option<Found>> {
        let Reach { degree, level, power } = reach;
        let start = std::time::Instant::now();
        let mut ideal = v.ideal(degree, left)?;
        let Some(r) = v.relax(reach, &mut ideal, left)? else {
            return Ok(None);
        };
        trace!("degree {degree} level {level} power {power}: blocks {:?} rows {} built {:?}", r.sizes(), r.rows(), start.elapsed());
        let mut size = v.size.clone();
        let Some(mut n) = r.numeric(&size, left)? else {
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
            question: self.question,
            stage: &v.stage,
            finder: Finder::new(&v.stage.s),
            bound: n.bound,
            around: v.region(&n.moments, samples, &mut ideal, left)?,
            tries: 0,
        };
        let Some((field, x, point)) = hunt.first(&mut self.dice, left)? else {
            trace!("  point None {:?}", start.elapsed());
            return Ok(None);
        };
        let value = field.value(&v.stage.s.objective, &x, left)?;
        trace!("  point {:?} value {} {:?}", point.iter().map(|x| field.write(x)).collect::<Vec<_>>(), field.write(&value), start.elapsed());
        let first = (&field, x.as_slice());
        let proof = if let Some(q) = rational(&value) {
            let c = self.certificate(&Rationals, &q, first, &mut hunt, v, &r, &n, &size, left)?;
            let level = Poly::constant(q);
            c.map(|c| v.write(&level, c, power, &ideal, left)).transpose()?.flatten()
        } else {
            // The certificate needs the roots in the value. They get names.
            let mut stage = v.stage.clone();
            stage.field = Field::default();
            for number in field.roots_of(&value) {
                stage.apply(Step::Root { number }, left)?;
            }
            let roots = stage.field.clone();
            let next = v.again(stage, left)?;
            let numbers = next.as_ref().and_then(|n| Extension::new(roots, n.roots()));
            let own = numbers.as_ref().and_then(|k| k.split(&field, &value));
            let own = own.filter(|v| v.len() == 1).and_then(|mut v| v.remove(&Monomial::ONE));
            match (next, numbers, own) {
                (Some(next), Some(k), Some(q)) => {
                    let c = self.certificate(&k, &q, first, &mut hunt, v, &r, &n, &size, left)?;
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
        let ok = self.question.proves(field.clone(), &value, &proof, left)?;
        trace!("  proved {ok} {:?}", start.elapsed());
        let point = Some(point);
        Ok(ok.then_some(Found { value, field, point, proof }))
    }

    /// Every square vanishes at every optimal point. Together they give the
    /// face that holds the certificates.
    #[allow(clippy::too_many_arguments)]
    fn certificate<S: Scalars>(
        &mut self,
        scalars: &S,
        value: &S::N,
        first: (&Field, &[Poly]),
        hunt: &mut Hunt,
        v: &View,
        r: &Relaxation,
        n: &Numeric,
        size: &[f64],
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let mut faces = r.faces();
        let mut near = Some((first.0.clone(), first.1.to_vec()));
        let mut idle = 0;
        while idle < 8 && hunt.tries < 200 {
            idle += 1;
            if let Some((field, x)) = near {
                let own = field.value(&v.stage.s.objective, &x, left)?;
                let mut own = scalars.split(&field, &own).unwrap_or_default();
                let at = own.remove(&Monomial::ONE);
                // Every symmetry of the question moves optimal points to
                // optimal points.
                let mut open = vec![];
                if own.is_empty() && at.unwrap_or_else(|| scalars.number(&Q::zero())) == *value {
                    open.push(hunt.whole(&field, &x, left)?);
                }
                while let Some(full) = open.pop() {
                    let x = v.inward(&field, &full, left)?;
                    if v.meets(&field, &x, left)? && r.touch(scalars, &mut faces, &field, &x, left)? {
                        idle = 0;
                        for g in &self.group {
                            let mut next = full.clone();
                            full.iter().zip(g).for_each(|(x, i)| next[*i] = x.clone());
                            open.push(next);
                        }
                    }
                }
            }
            near = hunt.next(&mut self.dice, left)?;
        }
        if let Some(c) = r.within(scalars, value, &faces, size, left)? {
            return Ok(Some(c));
        }
        r.exact(scalars, value, n, size, left)
    }
}

/// Exact points whose value is the numerical bound.
struct Hunt<'a> {
    question: &'a Statement,
    stage: &'a Stage,
    finder: Finder<'a>,
    bound: f64,
    around: Region,
    tries: u32,
}

impl Hunt<'_> {
    /// Start near the middle, later farther away, and in every second round
    /// where the unknowns fit together.
    fn next(&mut self, dice: &mut Dice, left: &mut usize) -> Result<Option<(Field, Vec<Poly>)>> {
        let start = if self.tries % 2 == 1 {
            self.around.together(dice)
        } else {
            self.around.apart((0.05 * f64::from(self.tries)).min(1.0), dice)
        };
        self.tries += 1;
        let Some(x) = self.finder.approach(start, self.bound) else {
            return Ok(None);
        };
        self.finder.exact(&x, self.bound, left)
    }

    /// All unknowns of the stage, also those that were solved for.
    fn whole(&self, field: &Field, x: &[Poly], left: &mut usize) -> Result<Vec<Poly>> {
        let mut x = x.to_vec();
        self.stage.complete(field, &mut x, left)?;
        Ok(x)
    }

    /// The first point, and all of its declared unknowns.
    fn first(&mut self, dice: &mut Dice, left: &mut usize) -> Result<Option<(Field, Vec<Poly>, Vec<Poly>)>> {
        for _ in 0..60 {
            if let Some((field, x)) = self.next(dice, left)? {
                let mut full = self.whole(&field, &x, left)?;
                full.truncate(self.question.names.len());
                if self.question.attained(&field, &full, left)? {
                    return Ok(Some((field, x, full)));
                }
            }
        }
        Ok(None)
    }
}

impl Numeric {
    /// Sizes of the unknowns under the moments.
    pub fn typical(&self, size: &[f64]) -> Vec<f64> {
        let one = |(i, old): (usize, &f64)| {
            let second = self.moments.get(&Monomial::power(i, 2)).copied();
            let first = self.moments.get(&Monomial::power(i, 1)).copied();
            let v = second.map_or_else(|| first.map(f64::abs), |s| Some(s.max(0.0).sqrt()));
            v.filter(|v| v.is_finite() && *v > 1e-3).map_or(*old, |v| v.min(1e4))
        };
        size.iter().enumerate().map(one).collect()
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
