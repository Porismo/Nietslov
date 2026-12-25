//! Try relaxations of growing size until one of them proves a value.
use super::{
    ideal::Ideal,
    number::Field,
    point::{Dice, Finder},
    polynomial::{Monomial, Poly},
    search::{Numeric, Relaxation},
    Settled, SquareBlock, Squares, Statement, Step,
};
use crate::{Rational as Q, Result};
use num_traits::One;

/// A proved value. Without a point it is only a bound.
pub(in crate::goal) struct Found {
    pub value: Poly,
    pub field: Field,
    pub point: Option<Vec<Poly>>,
    pub proof: Squares,
}

macro_rules! trace {
    ($($t:tt)*) => { if std::env::var_os("SQUARES_TRACE").is_some() { eprintln!($($t)*) } };
}

impl Statement {
    pub fn solve(&self, left: &mut usize) -> Result<Option<Found>> {
        let settled = self.clone().settle(left)?;
        let s = &settled.statement;
        trace!("unknowns {:?} equal {} least {} apart {}", s.live().len(), s.equal.len(), s.least.len(), s.apart.len());
        for p in &s.equal { trace!("  0 = {}", p.write(&s.names)); }
        for p in &s.least { trace!("  0 <= {}", p.write(&s.names)); }
        trace!("  least {}", s.objective.write(&s.names));
        if s.objective.degree() == 0 {
            return self.constant(&settled, left);
        }
        let rows = || s.equal.iter().chain(&s.least);
        let equations = s.equal.iter().any(|p| !p.is_zero());
        let own = s.objective.degree();
        let first = rows().map(Poly::degree).chain([own]).max().unwrap_or(0).next_multiple_of(2);
        let count = s.least.iter().filter(|p| p.degree() > 0).count();
        for degree in (own.next_multiple_of(2)..=(first + 4).min(super::DEGREE)).step_by(2) {
            let mut ideal = Ideal::new(&s.equal, degree, left)?;
            let levels: &[usize] = match (equations, count) {
                (_, 0) => &[0],
                (true, 1) => &[0, 1],
                (false, 1) => &[1],
                (true, _) => &[0, 1, 2],
                (false, _) => &[1, 2],
            };
            for &level in levels {
                if let Some(f) = self.attempt(&settled, &mut ideal, degree, level, 0, left)? {
                    return Ok(Some(f));
                }
            }
        }
        if count == 0 && !equations {
            for power in 1..=2 {
                let degree = own.next_multiple_of(2) + 2 * power;
                if degree <= super::DEGREE {
                    let mut ideal = Ideal::new(&[], degree, left)?;
                    if let Some(f) = self.attempt(&settled, &mut ideal, degree, 0, power, left)? {
                        return Ok(Some(f));
                    }
                }
            }
        }
        Ok(None)
    }

    fn constant(&self, _settled: &Settled, _left: &mut usize) -> Result<Option<Found>> {
        Ok(None)
    }

    fn attempt(
        &self,
        settled: &Settled,
        ideal: &mut Ideal,
        degree: u32,
        level: usize,
        power: u32,
        left: &mut usize,
    ) -> Result<Option<Found>> {
        let s = &settled.statement;
        let start = std::time::Instant::now();
        let Some(r) = Relaxation::new(s, ideal, degree, level, power, left)? else {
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
        let finder = Finder::new(s);
        let mut dice = Dice::new(1);
        let around = s.starts(&n.moments);
        let mut point = None;
        for k in 0..60 {
            let spread = 0.05 * f64::from(k);
            let start = around.iter().map(|(m, d)| m + (spread.min(1.0) * d + 0.02 * spread) * dice.normal());
            let Some(x) = finder.approach(start.collect(), n.bound) else {
                continue;
            };
            if let Some((field, x)) = finder.exact(&x, n.bound, left)? {
                if let Some(x) = settled.complete(&field, x, left)? {
                    if self.attained(&field, &x, left)? {
                        point = Some((field, x));
                        break;
                    }
                }
            }
        }
        trace!("  point {:?} {:?}", point.as_ref().map(|(f, x)| x.iter().map(|x| f.write(x)).collect::<Vec<_>>()), start.elapsed());
        if let Some((mut field, x)) = point {
            let value = self.value(&field, &self.objective, &x, left)?;
            let Some(v) = super::number::rational(&value) else {
                trace!("  irrational value {}", field.write(&value));
                return Ok(None);
            };
            let c = r.exact(&n, &[v.clone()], &size, left)?;
            trace!("  certificate {} {:?}", c.is_some(), start.elapsed());
            let Some((_, c)) = c else { return Ok(None) };
            let proof = s.write(&v, c, power, ideal, left)?;
            let Some(proof) = proof else { return Ok(None) };
            let ok = self.proves(&mut field, &value, &proof, left)?;
            trace!("  proved {ok} {:?}", start.elapsed());
            return Ok(ok.then_some(Found { value, field, point: Some(x), proof }));
        }
        Ok(None)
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
            steps: Vec::<Step>::new(),
            power,
            squares,
            equations: (equations.into_iter())
                .map(|(i, p)| (i, p.write(&self.names)))
                .collect(),
        }))
    }
}

impl Settled {
    /// Give the unknowns that were solved for their values.
    fn complete(&self, field: &Field, mut x: Vec<Poly>, left: &mut usize) -> Result<Option<Vec<Poly>>> {
        for (i, by) in &self.solved {
            x[*i] = self.statement.value(field, by, &x, left)?;
        }
        Ok(Some(x))
    }
}

#[allow(dead_code)]
fn one() -> Q {
    Q::one()
}
