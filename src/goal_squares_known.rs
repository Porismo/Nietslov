//! Typical pairs of points whose coordinates are known.
use super::{crowd::Crowd, number::Field, place::Placed, polynomial::Poly, spend};
use crate::Result;
use num_traits::One;
use std::collections::BTreeMap;

impl Crowd {
    /// Read the points of an example. None if they have different lengths or
    /// if the question needs numbers that the example does not name.
    pub fn known(
        &self,
        example: &BTreeMap<String, String>,
        left: &mut usize,
    ) -> Result<Option<Placed>> {
        let (Some(w), [kind]) = (&self.whole, &self.kinds[..]) else {
            return Ok(None);
        };
        let fixed = kind
            .norm
            .iter()
            .all(|p| p.as_ref().is_some_and(|p| p.degree() == 0));
        let Some(p) = w
            .points
            .as_ref()
            .filter(|_| fixed && kind.own[0].is_empty())
        else {
            return Ok(None);
        };
        let mut field = Field::default();
        let mut x = vec![];
        for n in &w.s.names {
            let Some(v) = example.get(n) else {
                return Ok(None);
            };
            x.push(field.read(v)?);
        }
        let n = kind.size;
        spend(left, 8 * n * n * self.dimension)?;
        // Elements by their place in the kind.
        let mut at = vec![0; n];
        w.place.iter().enumerate().for_each(|(i, p)| at[p.1] = i);
        let mut start = vec![Poly::default(); self.s.names.len()];
        for g in &self.globals {
            let Some(i) = w.s.names.iter().position(|n| *n == self.s.names[*g]) else {
                return Ok(None);
            };
            start[*g] = x[i].clone();
        }
        let (dot, open) = &self.dots[&(0, 0)];
        let mut points: Vec<(Vec<Poly>, usize)> = vec![];
        let mut pairs = vec![];
        for j in 0..n {
            for i in 0..j {
                let mut own = start.clone();
                let (a, b) = (at[i].min(at[j]), at[i].max(at[j]));
                if let Some(t) = dot {
                    let mut sum = Poly::default();
                    for (y, z) in p.0[a].iter().zip(&p.0[b]) {
                        sum.combine(&field.times(&x[*y], &x[*z]), &crate::Rational::one());
                    }
                    own[*t] = field.reduce(sum);
                }
                for (id, k) in w.shared.get(&(a, b)).into_iter().flatten().zip(open) {
                    own[*k] = x[*id].clone();
                }
                let place = points.iter().position(|q| q.0 == own).unwrap_or_else(|| {
                    points.push((own, 0));
                    points.len() - 1
                });
                points[place].1 += 1;
                pairs.push(place);
            }
        }
        Ok(Some(Placed {
            field,
            points,
            pairs,
        }))
    }
}
