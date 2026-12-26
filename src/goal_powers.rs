//! Reduce the powers of the observation by the equations until they depend on
//! each other. The dependence holds at every solution, so its roots are the
//! only possible values. It appears also where a full elimination of the
//! hidden variables is lost in long rows.
use super::{
    add, generators, locate, propose, spend, Answer, Located, Poly, Problem, Projection, Row,
    LENGTH, UNKNOWN,
};
use crate::{
    goal::squares::{metered, price, Ideal, Monomial, Poly as Graded, DEGREE, WIDTH},
    polynomial::Terms,
    Int, Rational as Q, Result,
};
use num_traits::{One, Zero};
use std::collections::BTreeMap;

fn graded(terms: &Terms, den: &Int) -> Result<Graded> {
    let mut out = Graded::default();
    for (m, c) in terms {
        if m.iter().sum::<usize>() > DEGREE as usize {
            return Err(UNKNOWN.into());
        }
        let powers = m.iter().enumerate();
        let m = powers.fold(Monomial::ONE, |a, (i, &k)| {
            a.times(Monomial::power(i, k as u32))
        });
        out.add(m, Q::new(c.clone(), den.clone()));
    }
    Ok(out)
}

/// What the equations leave of `start` times the powers of a polynomial, and
/// the first dependence among them, lowest power first and monic.
struct Chain {
    forms: Vec<Graded>,
    relation: Vec<Q>,
}

fn chain(ideal: &mut Ideal, start: &Graded, t: &Graded, left: &mut usize) -> Result<Option<Chain>> {
    let mut forms = vec![ideal.reduce(start, left)?];
    // The leading monomial of a dependence is the one of the start times a
    // power of this one.
    let lead = |f: &Graded| f.0.last_key_value().map_or(Monomial::ONE, |(m, _)| *m);
    let step = lead(&ideal.reduce(t, left)?);
    if step != Monomial::ONE && !ideal.limits(step, lead(&forms[0])) {
        return Ok(None);
    }
    let mut known = BTreeMap::<Monomial, (Graded, Vec<Q>)>::new();
    loop {
        let last = forms.last().unwrap();
        let mut rest = last.clone();
        let mut by = vec![Q::zero(); forms.len()];
        *by.last_mut().unwrap() = Q::one();
        while let Some(m) = rest.0.keys().rev().find(|m| known.contains_key(m)) {
            let (row, own) = &known[m];
            let c = -rest.get(*m);
            spend(left, price(row.0.values().chain(own), std::iter::once(&c)))?;
            rest.combine(row, &c);
            by.iter_mut().zip(own).for_each(|(a, b)| *a += b * &c);
        }
        let Some((&m, c)) = rest.0.last_key_value() else {
            let relation = by;
            return Ok(Some(Chain { forms, relation }));
        };
        if forms.len() > LENGTH || last.degree() + t.degree() > DEGREE {
            return Ok(None);
        }
        let c = c.recip();
        by.iter_mut().for_each(|a| *a *= &c);
        known.insert(m, (rest.scaled(&c), by));
        let next = t.product(last, left)?;
        forms.push(ideal.reduce(&next, left)?);
    }
}

/// The caller checks the result.
pub(super) fn image(p: &Problem, left: &mut usize) -> Result<(Answer, Projection)> {
    let mut system = metered(left, |left| System::new(p, left))?;
    let cover = metered(left, |left| system.cover(left))?;
    propose(p, &cover, |x, left| system.locate(p, x, left), left)
}

struct System {
    ideal: Ideal,
    target: Graded,
    chain: Chain,
    /// The unknowns of the question. The observation comes after them.
    n: usize,
    generators: Vec<Poly>,
}

impl System {
    fn new(p: &Problem, left: &mut usize) -> Result<Self> {
        let n = p.vars.len();
        if p.quotient.is_some() || n > WIDTH {
            return Err(UNKNOWN.into());
        }
        let (_, terms, den) = p.target.as_ref().ok_or(UNKNOWN)?;
        let target = graded(terms, den)?;
        let rows = p.rows.iter().map(|(s, d)| graded(s, d));
        let rows = rows.collect::<Result<Vec<_>>>()?;
        let mut ideal = Ideal::new(&rows, |_| true, DEGREE, left)?;
        let one = Graded::constant(Q::one());
        let chain = chain(&mut ideal, &one, &target, left)?.ok_or(UNKNOWN)?;
        let generators = generators(p)?;
        Ok(Self {
            ideal,
            target,
            chain,
            n,
            generators,
        })
    }

    // Add a multiple of a polynomial times a power of the observation.
    fn lift(&self, out: &mut Poly, f: &Graded, power: usize, by: &Q) -> Result<()> {
        for (m, c) in &f.0 {
            let mut k = vec![0; self.n + 1];
            m.powers().for_each(|(i, e)| k[i] = e as usize);
            k[self.n] = power;
            add(out, k, c * by)?;
        }
        Ok(())
    }

    fn single(&self, column: usize, relation: &[Q]) -> Result<Poly> {
        let mut f = Poly::new();
        for (k, c) in relation.iter().enumerate() {
            let mut m = vec![0; self.n + 1];
            m[column] = k;
            add(&mut f, m, c.clone())?;
        }
        Ok(f)
    }

    /// The dependence with its multipliers. With s for the observation and T
    /// for its polynomial,
    ///   s^k - form(k) = s (s^(k-1) - form(k-1)) + (s - T) form(k-1)
    ///                   + (T form(k-1) - form(k)).
    fn cover(&self, left: &mut usize) -> Result<Row> {
        let Chain { forms, relation } = &self.chain;
        let last = self.generators.len() - 1;
        let mut weights = vec![Poly::new(); last + 1];
        for (j, form) in forms.iter().enumerate() {
            let mut step = Graded::constant(Q::one());
            if j > 0 {
                step = self.target.product(&forms[j - 1], left)?;
            }
            step.combine(form, &-Q::one());
            let parts = self.ideal.multipliers(&step, left)?.ok_or(UNKNOWN)?;
            for (k, c) in relation[j..].iter().enumerate() {
                for (i, w) in &parts {
                    self.lift(&mut weights[*i], w, k, c)?;
                }
                if j > 0 {
                    self.lift(&mut weights[last], &forms[j - 1], k, c)?;
                }
            }
        }
        Ok(Row {
            f: self.single(self.n, relation)?,
            weights,
        })
    }

    /// A point with one value of the observation. Without the factor of this
    /// value the dependence is zero at all other points, so times the powers
    /// of a coordinate it depends only on the values that belong to this one.
    fn locate(&mut self, p: &Problem, value: &Q, left: &mut usize) -> Result<Located> {
        metered(left, |left| {
            let mut rest = self.chain.relation.clone();
            loop {
                spend(left, price(rest.iter(), std::iter::once(value)))?;
                let mut next = rest.clone();
                for k in (0..rest.len() - 1).rev() {
                    let c = value * &next[k + 1];
                    next[k] += c;
                }
                if !next.remove(0).is_zero() {
                    break;
                }
                rest = next;
            }
            let mut start = Graded::default();
            for (form, c) in self.chain.forms.iter().zip(&rest) {
                spend(left, price(form.0.values(), std::iter::once(c)))?;
                start.combine(form, c);
            }
            let mut own = vec![];
            for i in 0..self.n {
                let c = chain(&mut self.ideal, &start, &Graded::unknown(i), left)?;
                if let Some(c) = c {
                    own.push(self.single(i, &c.relation)?);
                }
            }
            own.extend(self.generators.iter().cloned());
            let basis = own.into_iter().map(|f| Row { f, weights: vec![] });
            locate(p, &basis.collect::<Vec<_>>(), value, left)
        })
    }
}
