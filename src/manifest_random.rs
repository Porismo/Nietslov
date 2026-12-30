//! Averages over independent random unknowns. A polynomial needs only the
//! moments of each unknown, so its average is an exact number.
use super::*;
use crate::Rational as Q;
use num_traits::{One, Signed, Zero};
#[path = "manifest_random_lean.rs"]
mod lean;
pub(super) use lean::Average;

impl Compiler {
    pub(super) fn exact(&mut self, x: &Entry) -> Result<Q> {
        let text = match x {
            Entry::Integer(n) => n.to_string(),
            Entry::Symbol(s) => s.clone(),
        };
        match self.tables.get_mut().closed(&text) {
            Some(v) => Ok(v?.exact()),
            None => Err(format!("expected an exact number, not {text}")),
        }
    }

    // The averages of 1, x, x^2, ... up to the given power.
    fn moments(&mut self, law: &Law, top: usize) -> Result<Vec<Q>> {
        let mut out = vec![Q::one()];
        match law {
            Law::Normal { mean, variance } => {
                let (m, v) = (self.exact(mean)?, self.exact(variance)?);
                if v.is_negative() {
                    return Err("a variance cannot be negative".into());
                }
                for k in 1..=top {
                    let mut next = &m * &out[k - 1];
                    if k > 1 {
                        next += &v * &out[k - 2] * Q::from_integer((k - 1).into());
                    }
                    out.push(next);
                }
            }
            Law::Uniform([a, b]) => {
                let (a, b) = (self.exact(a)?, self.exact(b)?);
                if a >= b {
                    return Err("expected increasing endpoints".into());
                }
                let (mut low, mut high) = (a.clone(), b.clone());
                for k in 1..=top {
                    low *= &a;
                    high *= &b;
                    out.push((&high - &low) / ((&b - &a) * Q::from_integer((k + 1).into())));
                }
            }
            Law::Moments(table) => {
                for k in 0..=top {
                    let v = self.entry(table, &[k as i64])?;
                    let v = v.ok_or_else(|| format!("unknown table {table}"))?.exact();
                    if k > 0 {
                        out.push(v)
                    } else if !v.is_one() {
                        return Err(format!("{table}(0) must be 1"));
                    }
                }
            }
            Law::Discrete(pairs) => {
                if pairs.is_empty() {
                    return Err("discrete law requires at least one value and weight".into());
                }
                let mut items = Vec::with_capacity(pairs.len());
                let mut total = Q::zero();
                for [x, w] in pairs {
                    let (xv, wv) = (self.exact(x)?, self.exact(w)?);
                    if !wv.is_positive() {
                        return Err("discrete weights must be positive".into());
                    }
                    total += &wv;
                    items.push((xv, wv));
                }
                let mut powers: Vec<Q> = items.iter().map(|(_, w)| w.clone()).collect();
                for _ in 1..=top {
                    let mut sum = Q::zero();
                    for (p, (x, _)) in powers.iter_mut().zip(&items) {
                        *p *= x;
                        sum += &*p;
                    }
                    out.push(sum / &total);
                }
            }
        }
        Ok(out)
    }

    pub(super) fn average(&mut self, body: &str, depth: usize) -> Result<String> {
        let expanded = self.expr(body, depth)?;
        let names = bindings::identifiers(&expanded)
            .filter(|s| self.laws.contains_key(*s))
            .map(str::to_owned)
            .collect::<IndexSet<_>>();
        let names = names.into_iter().collect::<Vec<_>>();
        let (terms, den) = self.tables.get_mut().terms(&expanded, &names)?;
        self.charge(terms.len() * (names.len() + 1))?;
        let mut moments = vec![];
        for (i, name) in names.iter().enumerate() {
            let top = terms.iter().map(|(m, _)| m[i]).max().unwrap_or(0);
            let law = self.laws[name].clone();
            moments.push(self.moments(&law, top)?);
        }
        let mut total = Q::zero();
        for (m, c) in &terms {
            let weights = m.iter().zip(&moments).map(|(&k, w)| &w[k]);
            total += weights.fold(Q::from_integer(c.clone()), |v, w| v * w);
        }
        let value = total / &den;
        let Some(kept) = &mut self.averages else {
            return Ok(format!("({value})"));
        };
        let known = kept.iter().position(|a| a.body == expanded);
        let at = known.unwrap_or(kept.len());
        if known.is_none() {
            kept.push(Average {
                body: expanded,
                names,
                terms,
                den,
                value,
            });
        }
        Ok(format!("({})", lean::name(at)))
    }

    /// An average leaves no random unknown behind.
    pub(super) fn settled(&self, request: &str) -> Result<()> {
        match bindings::identifiers(request).find(|s| self.laws.contains_key(*s)) {
            Some(_) => Err("random unknowns belong inside expectation(...)".into()),
            None => Ok(()),
        }
    }
}
