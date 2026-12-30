//! Divisors that no allowed point makes zero. Where linear rows and signs do
//! not say it, the equations or a bound of the divisor itself do.
use super::{
    ideal::Ideal,
    lend,
    number::Field,
    point::{Dice, Finder},
    spend, Poly, Squares, Statement, BAD, GRAIN, SPENT,
};
use crate::{
    goal::rules::{may, Rule},
    Rational as Q, Result,
};
use num_traits::One;
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;

/// Work for the equations of one divisor. It does not depend on the budget,
/// so search and replay agree.
const SHARE: usize = 64 * GRAIN;

/// A divisor is at least this positive value, or at most this negative one.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Divisor {
    pub value: String,
    pub proof: Squares,
}

/// A divisor, or minus a divisor, as an objective that is at least this
/// positive value — or a refutation statement with `d = 0` added.
pub(super) struct Kept<'a> {
    pub s: Statement,
    pub field: Field,
    pub value: Poly,
    pub proof: &'a Squares,
    pub refuted: bool,
}

impl Statement {
    /// Another objective under the rows that need no quotient.
    fn about(&self, objective: Poly) -> Self {
        let drop_from = if self.lifted.is_empty() {
            self.names
                .iter()
                .position(|n| n.starts_with('~'))
                .unwrap_or(self.names.len())
        } else {
            self.names.len()
        };
        let keep = |p: &&Poly| {
            let uses_quotient = self.quotient_vars.iter().any(|&i| p.uses(i));
            let uses_dropped = (drop_from..self.names.len()).any(|i| p.uses(i));
            !uses_quotient && !uses_dropped
        };
        let least = self.least.iter().zip(&self.strict).filter(|x| keep(&x.0));
        let (least, strict) = least.map(|(p, s)| (p.clone(), *s)).unzip();
        Self {
            names: self.names[..drop_from].to_vec(),
            equal: self.equal.iter().filter(keep).cloned().collect(),
            least,
            strict,
            apart: self.apart.iter().filter(keep).cloned().collect(),
            objective,
            open: vec![],
            exact: vec![],
            lifted: vec![],
            quotient_vars: vec![],
        }
    }

    /// Forget the divisors that the equations keep from zero: with the divisor
    /// as one more equation, 1 or a row that is not zero becomes zero.
    pub fn exclude(&mut self, left: &mut usize) -> Result<()> {
        let mut open = vec![];
        for d in std::mem::take(&mut self.open) {
            let s = self.about(Poly::constant(Q::one()));
            let all = SHARE.min(*left);
            let mut own = all;
            let gone = s.contradicts(&d, &mut own);
            spend(left, all - own)?;
            if gone.is_err() && all < SHARE {
                return Err(SPENT.into());
            }
            if gone != Ok(true) {
                open.push(d);
            }
        }
        self.open = open;
        Ok(())
    }

    fn contradicts(&self, d: &Poly, left: &mut usize) -> Result<bool> {
        let mut rows = self.equal.clone();
        rows.push(d.clone());
        let strict = self.least.iter().zip(&self.strict);
        let strict = strict.filter_map(|(p, strict)| strict.then_some(p));
        let apart: Vec<&Poly> = strict.chain(&self.apart).chain([&self.objective]).collect();
        let all = rows.iter().chain(apart.iter().copied());
        let top = all.map(Poly::degree).max().unwrap_or(0);
        let mut ideal = Ideal::new(&rows, |_| true, top + 2, left)?;
        for p in apart {
            if ideal.reduce(p, left)?.is_zero() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The questions whose least values keep the open divisors from zero. None
    /// if some points show that a divisor has both signs.
    pub fn sides(&self, left: &mut usize) -> Result<Option<Vec<(Q, Self)>>> {
        let mut out = vec![];
        for d in &self.open {
            let mut s = self.about(d.clone());
            let points = Finder::plain(&s).samples(&mut Dice::new(1), left)?;
            let below = points.iter().filter(|x| d.at(x) < 0.0).count();
            let sign = match below {
                _ if points.is_empty() => return Ok(None),
                0 => Q::one(),
                n if n == points.len() => -Q::one(),
                _ => return Ok(None),
            };
            s.objective = d.scaled(&sign);
            out.push((sign, s));
        }
        Ok(Some(out))
    }

    /// Prove that no open divisor is ever zero.
    pub fn divisors(&mut self, left: &mut usize) -> Result<Option<Vec<Divisor>>> {
        let mut out = vec![];
        for d in &self.open {
            let mut proved = None;
            let mut s = self.about(d.clone());
            let points = Finder::plain(&s).samples(&mut Dice::new(1), left)?;
            let below = points.iter().filter(|x| d.at(x) < 0.0).count();
            let sign = match below {
                _ if points.is_empty() => None,
                0 => Some(Q::one()),
                n if n == points.len() => Some(-Q::one()),
                _ => None,
            };
            if let Some(sign) = sign {
                s.objective = d.scaled(&sign);
                if let Some(f) = lend(left, 2, |left| s.solve(left))? {
                    if f.field.sign(&f.value) == Some(Ordering::Greater) {
                        proved = Some(Divisor {
                            value: f.field.write(&f.value.scaled(&sign)),
                            proof: f.proof,
                        });
                    }
                }
            }
            if proved.is_none() && may(Rule::Refutation) {
                let mut r = self.about(Poly::default());
                r.equal.push(d.clone());
                if let Some(proof) = lend(left, 2, |left| r.refute(left))? {
                    proved = Some(Divisor {
                        value: "0".into(),
                        proof,
                    });
                }
            }
            let Some(div) = proved else {
                return Ok(None);
            };
            out.push(div);
        }
        self.open.clear();
        Ok(Some(out))
    }

    /// What these proofs say, one for each open divisor.
    pub(super) fn kept<'a>(&self, proofs: &'a [Divisor]) -> Result<Vec<Kept<'a>>> {
        if self.open.len() != proofs.len() {
            return Err(BAD.into());
        }
        let own = |(d, by): (&Poly, &'a Divisor)| {
            let mut field = Field::default();
            let value = field.read(&by.value)?;
            if value.is_zero() {
                let mut s = self.about(Poly::default());
                s.equal.push(d.clone());
                return Ok(Kept {
                    s,
                    field,
                    value: Poly::constant(Q::one()),
                    proof: &by.proof,
                    refuted: true,
                });
            }
            let sign = match field.sign(&value) {
                Some(Ordering::Greater) => Q::one(),
                Some(Ordering::Less) => -Q::one(),
                _ => return Err(BAD.into()),
            };
            Ok(Kept {
                s: self.about(d.scaled(&sign)),
                field,
                value: value.scaled(&sign),
                proof: &by.proof,
                refuted: false,
            })
        };
        self.open.iter().zip(proofs).map(own).collect()
    }

    /// Replay these proofs.
    pub fn divides(&mut self, proofs: &[Divisor], left: &mut usize) -> Result<bool> {
        for own in self.kept(proofs)? {
            let proof = own.proof;
            if !proof.hidden.is_empty()
                || !proof.divisors.is_empty()
                || proof.averages.is_some()
                || !own.s.proves(own.field, &own.value, proof, left)?
            {
                return Ok(false);
            }
        }
        self.open.clear();
        Ok(true)
    }
}
