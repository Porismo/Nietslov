//! Best values of polynomials over real unknowns. A bound is one identity,
//!   objective - value = squares + squares * inequality rows
//!                       + polynomials * equation rows.
//! Floating point proposes it, exact arithmetic checks it.
use super::{input, Answer, BoundProof, Goal, Problem, Resources};
use crate::{Rational as Q, Result};
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::{cmp::Ordering, collections::BTreeMap};

#[path = "goal_squares_ideal.rs"]
mod ideal;
#[path = "goal_squares_number.rs"]
mod number;
#[path = "goal_squares_numeric.rs"]
mod numeric;
#[path = "goal_squares_point.rs"]
mod point;
#[path = "goal_squares_polynomial.rs"]
mod polynomial;
#[path = "goal_squares_search.rs"]
mod search;
#[path = "goal_squares_solve.rs"]
mod solve;
pub(in crate::goal) use number::{rational, Field};
pub(in crate::goal) use polynomial::{Monomial, Poly, DEGREE, WIDTH};

const BAD: &str = "invalid sum of squares";
/// One unit of work stands for this many operations on coefficients.
const GRAIN: usize = 1024;
/// Work for a replay without limits.
const REPLAY: usize = 1 << 20;

fn spend(left: &mut usize, n: usize) -> Result<()> {
    *left = left.checked_sub(n).ok_or("budget exhausted")?;
    Ok(())
}

/// Run with a meter that counts single operations.
pub(in crate::goal) fn metered<T>(left: &mut usize, run: impl FnOnce(&mut usize) -> T) -> T {
    let all = left.saturating_mul(GRAIN);
    let mut small = all;
    let out = run(&mut small);
    *left -= (all - small).div_ceil(GRAIN).min(*left);
    out
}

/// Minimise `objective` where each `equal` is zero, each `least` is
/// nonnegative, or positive if `strict`, and no `apart` is zero.
#[derive(Clone, Debug, Default)]
pub(in crate::goal) struct Statement {
    pub names: Vec<String>,
    pub equal: Vec<Poly>,
    pub least: Vec<Poly>,
    pub strict: Vec<bool>,
    pub apart: Vec<Poly>,
    pub objective: Poly,
}

/// Read a model. Search and replay share this reading.
pub(in crate::goal) fn read(text: &str, left: &mut usize) -> Result<Option<(Problem, Statement)>> {
    if let Ok(p) = input::factored_model(text.trim()) {
        if let Some(input::Space::Factored(g)) = &p.space {
            if let Some(s) = g.statement(&p, left)? {
                return Ok(Some((p, s)));
            }
        }
    }
    let p = input::parse(text)?;
    Ok(p.statement().map(|s| (p, s)))
}

/// Search for the best value of a model and prove it.
pub(in crate::goal) fn discover(text: &str, left: &mut usize) -> Result<Option<Answer>> {
    metered(left, |left| {
        let Some((p, s)) = read(text, left)? else {
            return Ok(None);
        };
        let Some(f) = s.solve(left)? else {
            return Ok(None);
        };
        let Some(x) = f.point else { return Ok(None) };
        let sign = if p.task == Goal::Minimum { Q::one() } else { -Q::one() };
        Ok(Some(Answer::Bound {
            value: f.field.write(&f.value.scaled(&sign)),
            example: p.vars.iter().zip(&x).map(|(n, x)| (n.clone(), f.field.write(x))).collect(),
            points: vec![],
            proof: BoundProof::Squares(Box::new(f.proof)),
        }))
    })
}

/// Expand a recorded proof and evaluate its example.
pub(super) fn check(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    proof: &Squares,
    limits: Option<Resources>,
) -> Result<Problem> {
    let mut left = limits.map_or(REPLAY, |l| l.work);
    metered(&mut left, |left| {
        let (p, s) = read(text, left)?.ok_or(BAD)?;
        let mut field = Field::default();
        let mut x = vec![];
        for n in &p.vars {
            x.push(field.read(example.get(n).ok_or(BAD)?)?);
        }
        let sign = if p.task == Goal::Minimum { Q::one() } else { -Q::one() };
        let value = field.read(value)?.scaled(&sign);
        let valid = example.len() == p.vars.len()
            && s.attained(&field, &x, left)?
            && s.value(&field, &s.objective, &x, left)? == value
            && s.proves(&mut field, &value, proof, left)?;
        valid.then_some(p).ok_or_else(|| BAD.into())
    })
}

/// A step that adds rows but keeps the best value.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Step {
    /// A new unknown is the inverse of a row that is never zero.
    Inverse { row: usize },
    /// A new unknown is this irrational number.
    Root { number: String },
}

/// Squares times the product of some inequality rows. The basis polynomials
/// b and the rows of the lower half of a positive semidefinite matrix G give
/// the sum of G[i][j] * b[i] * b[j].
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SquareBlock {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub rows: Vec<usize>,
    pub basis: Vec<String>,
    pub gram: Vec<Vec<String>>,
}

#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Squares {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub steps: Vec<Step>,
    /// The identity is multiplied by this power of one plus all squares.
    #[serde(default, skip_serializing_if = "Zero::is_zero")]
    pub power: u32,
    pub squares: Vec<SquareBlock>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub equations: Vec<(usize, String)>,
}

/// A statement without the unknowns that its own equations give.
pub(super) struct Settled {
    pub statement: Statement,
    /// In this order, each unknown in terms of those that remain.
    pub solved: Vec<(usize, Poly)>,
}

impl Statement {
    fn rows(&self) -> impl Iterator<Item = &Poly> {
        self.equal
            .iter()
            .chain(&self.least)
            .chain(&self.apart)
            .chain([&self.objective])
    }

    fn rows_mut(&mut self) -> impl Iterator<Item = &mut Poly> {
        self.equal
            .iter_mut()
            .chain(&mut self.least)
            .chain(&mut self.apart)
            .chain([&mut self.objective])
    }

    /// Unknowns that some row mentions.
    pub fn live(&self) -> Vec<usize> {
        let mut seen = vec![false; self.names.len()];
        for (i, _) in self.rows().flat_map(|p| p.0.keys()).flat_map(|m| m.powers()) {
            seen[i] = true;
        }
        (0..seen.len()).filter(|&i| seen[i]).collect()
    }

    fn fresh(&mut self) -> Result<usize> {
        if self.names.len() == WIDTH {
            return Err("unknown limit".into());
        }
        // Declared names start with a letter.
        self.names.push(format!("~{}", self.names.len()));
        Ok(self.names.len() - 1)
    }

    /// `named` lists the roots of the field that already are unknowns.
    pub fn step(&mut self, step: &Step, field: &mut Field, named: &mut BTreeMap<usize, usize>, left: &mut usize) -> Result<()> {
        match step {
            Step::Inverse { row } => {
                let p = self.apart.get(*row).ok_or(BAD)?.clone();
                let i = self.fresh()?;
                let mut q = p.product(&Poly::unknown(i), left)?;
                q.add(Monomial::ONE, -Q::one());
                self.equal.push(q);
            }
            Step::Root { number } => {
                let x = field.read(number)?;
                let r = field.index(&x).ok_or(BAD)?;
                let i = self.fresh()?;
                let (polynomial, [lower, upper]) = field.equation(r);
                let mut p = Poly::default();
                for (k, c) in polynomial.iter().enumerate() {
                    let c = renamed(c, named).ok_or(BAD)?;
                    p.combine(&c.product(&Poly::term(Monomial::power(i, k as u32), Q::one()), left)?, &Q::one());
                }
                self.equal.push(p);
                // Only this root lies between the ends.
                let mut p = Poly::term(Monomial::power(i, 2), -Q::one());
                p.add(Monomial::power(i, 1), lower + upper);
                p.add(Monomial::ONE, -(lower * upper));
                self.least.push(p);
                self.strict.push(false);
                named.insert(r, i);
            }
        }
        Ok(())
    }

    /// Two opposite inequalities are an equation, and an equation can give
    /// one unknown in terms of the others. Both sides of a proof repeat this.
    pub fn settle(mut self, left: &mut usize) -> Result<Settled> {
        for i in 0..self.least.len() {
            let p = self.least[i].primitive();
            spend(left, self.least.len())?;
            let opposite = |q: &Poly| q.primitive() == p.scaled(&-Q::one());
            if !p.is_zero() && self.least[..i].iter().any(opposite) {
                self.equal.push(p);
            }
        }
        let top = self.rows().map(Poly::degree).max().unwrap_or(0);
        let mut solved: Vec<(usize, Poly)> = vec![];
        let mut at = 0;
        while at < self.equal.len() {
            let Some((i, by)) = self.explicit(at) else {
                at += 1;
                continue;
            };
            let mut next = self.clone();
            let mut fits = by.degree() == 1;
            let mut change = || -> Result<()> {
                for p in next.rows_mut() {
                    *p = p.substitute(i, &by, left)?;
                }
                Ok(())
            };
            match change() {
                Ok(()) => fits |= next.rows().all(|p| p.degree() <= top),
                Err(e) if e == "budget exhausted" => return Err(e),
                Err(_) => fits = false,
            }
            if !fits {
                at += 1;
                continue;
            }
            for (_, p) in &mut solved {
                *p = p.substitute(i, &by, left)?;
            }
            solved.push((i, by));
            self = next;
            at = 0;
        }
        Ok(Settled {
            statement: self,
            solved,
        })
    }

    // The last unknown that this equation gives as a polynomial.
    fn explicit(&self, at: usize) -> Option<(usize, Poly)> {
        let p = &self.equal[at];
        let single = |m: &Monomial| m.degree() == 1;
        let own = p.0.iter().filter(|(m, _)| single(m));
        let choice = own
            .map(|(m, c)| (m.powers().next().unwrap().0, c))
            .filter(|(i, _)| p.0.keys().filter(|m| m.get(*i) > 0).count() == 1)
            .max_by_key(|(i, _)| *i)?;
        let mut by = p.scaled(&-choice.1.recip());
        by.add(Monomial::power(choice.0, 1), Q::one());
        Some((choice.0, by))
    }

    /// 1 + the sum of the squares of all live unknowns, to a power.
    fn weight(&self, power: u32) -> Poly {
        let mut p = Poly::constant(Q::one());
        for i in self.live() {
            p.add(Monomial::power(i, 2), Q::one());
        }
        (0..power).fold(Poly::constant(Q::one()), |w, _| w.times(&p))
    }

    /// The value of a polynomial at a point.
    fn value(&self, field: &Field, p: &Poly, x: &[Poly], left: &mut usize) -> Result<Poly> {
        let mut sum = Poly::default();
        for (m, c) in &p.0 {
            spend(left, 16)?;
            let mut y = Poly::constant(c.clone());
            for (i, k) in m.powers() {
                y = field.times(&y, &field.power(&x[i], k));
            }
            sum.combine(&y, &Q::one());
        }
        Ok(sum)
    }

    /// Whether a point meets every row.
    pub fn attained(&self, field: &Field, x: &[Poly], left: &mut usize) -> Result<bool> {
        for p in &self.equal {
            if !self.value(field, p, x, left)?.is_zero() {
                return Ok(false);
            }
        }
        for (p, strict) in self.least.iter().zip(&self.strict) {
            match field.sign(&self.value(field, p, x, left)?) {
                Some(Ordering::Greater) => {}
                Some(Ordering::Equal) if !strict => {}
                _ => return Ok(false),
            }
        }
        for p in &self.apart {
            let sign = field.sign(&self.value(field, p, x, left)?);
            if matches!(sign, None | Some(Ordering::Equal)) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Expand the identity. Nothing is searched.
    pub fn proves(&self, field: &mut Field, value: &Poly, proof: &Squares, left: &mut usize) -> Result<bool> {
        let mut s = self.clone();
        let mut named = BTreeMap::new();
        for step in &proof.steps {
            s.step(step, field, &mut named, left)?;
        }
        let s = s.settle(left)?.statement;
        let Some(level) = renamed(value, &named) else {
            return Ok(false);
        };
        let top = s.weight(1).degree() * proof.power;
        if top + s.objective.degree().max(level.degree()) > DEGREE {
            return Ok(false);
        }
        let mut rest = s.objective.minus(&level).times(&s.weight(proof.power));
        for block in &proof.squares {
            let n = block.basis.len();
            let mut factor = Poly::constant(Q::one());
            for r in &block.rows {
                factor = factor.product(s.least.get(*r).ok_or(BAD)?, left)?;
            }
            let basis = (block.basis.iter())
                .map(|b| Poly::read(b, &s.names))
                .collect::<Result<Vec<_>>>()?;
            if block.gram.len() != n || block.gram.iter().enumerate().any(|(i, r)| r.len() != i + 1) {
                return Ok(false);
            }
            let mut gram = vec![vec![Q::zero(); n]; n];
            for (i, row) in block.gram.iter().enumerate() {
                for (j, c) in row.iter().enumerate() {
                    gram[i][j] = crate::goal::projection::number(c)?;
                    gram[j][i] = gram[i][j].clone();
                }
            }
            spend(left, n * n * n)?;
            if !semidefinite(&gram) {
                return Ok(false);
            }
            let sum = weave(&basis, &gram, left)?;
            rest = rest.minus(&sum.product(&factor, left)?);
        }
        for (i, w) in &proof.equations {
            let w = Poly::read(w, &s.names)?;
            rest = rest.minus(&w.product(s.equal.get(*i).ok_or(BAD)?, left)?);
        }
        Ok(rest.is_zero())
    }
}

/// A number with an unknown for every root that it uses.
fn renamed(p: &Poly, named: &BTreeMap<usize, usize>) -> Option<Poly> {
    let mut out = Poly::default();
    for (m, c) in &p.0 {
        let mut n = Monomial::ONE;
        for (i, k) in m.powers() {
            n = n.times(Monomial::power(*named.get(&i)?, k));
        }
        out.add(n, c.clone());
    }
    Some(out)
}

/// The sum of gram[i][j] * basis[i] * basis[j].
fn weave(basis: &[Poly], gram: &[Vec<Q>], left: &mut usize) -> Result<Poly> {
    let mut sum = Poly::default();
    for (b, row) in basis.iter().zip(gram) {
        let mut r = Poly::default();
        for (c, q) in basis.iter().zip(row) {
            spend(left, c.0.len())?;
            r.combine(c, q);
        }
        sum.combine(&b.product(&r, left)?, &Q::one());
    }
    Ok(sum)
}

/// Decide exactly whether a symmetric matrix is positive semidefinite.
pub(super) fn semidefinite(a: &[Vec<Q>]) -> bool {
    dominated(a) || eliminated(a)
}

// Subtract the product of a rounded triangular factor with itself. What is
// left is positive if every diagonal entry outweighs the rest of its row.
fn dominated(a: &[Vec<Q>]) -> bool {
    const BITS: i32 = 40;
    let n = a.len();
    let size: Vec<f64> = (0..n).map(|i| polynomial::float(&a[i][i])).collect();
    if size.iter().any(|&d| !(d > 1e-280 && d < 1e280)) {
        return false;
    }
    // Powers of two bring the diagonal between one and four.
    let shift: Vec<i32> = size.iter().map(|d| (d.log2() / 2.0).floor() as i32).collect();
    let power = |k: i32| {
        let two = Q::from_integer(2.into());
        if k >= 0 {
            num_traits::Pow::pow(two, k as u32)
        } else {
            num_traits::Pow::pow(two, k.unsigned_abs()).recip()
        }
    };
    let mut exact = vec![vec![0i128; n]; n];
    for i in 0..n {
        for j in 0..=i {
            let v = &a[i][j] * power(2 * BITS - shift[i] - shift[j]);
            let Some(v) = num_traits::ToPrimitive::to_i128(&v.floor().to_integer()) else {
                return false;
            };
            if v.abs() > 1 << 100 {
                return false;
            }
            exact[i][j] = v;
            exact[j][i] = v;
        }
    }
    let one = f64::from(BITS).exp2();
    'margin: for margin in [1e-3, 1e-5, 1e-7, 1e-9, 1e-11] {
        let near: Vec<f64> = (0..n * n)
            .map(|k| exact[k / n][k % n] as f64 / one / one - if k % (n + 1) == 0 { margin } else { 0.0 })
            .collect();
        let Some(l) = numeric::cholesky(&near, n) else {
            continue;
        };
        let l: Vec<i128> = l.iter().map(|v| (v * one).round() as i128).collect();
        for i in 0..n {
            let mut spare = 0i128;
            for j in 0..n {
                let k = i.min(j) + 1;
                let sum: i128 = (0..k).map(|k| l[i * n + k] * l[j * n + k]).sum();
                let rest = exact[i][j] - sum;
                // Every entry was rounded down by less than one.
                spare += if i == j { rest } else { -rest.abs() - 1 };
            }
            if spare < 0 {
                continue 'margin;
            }
        }
        return true;
    }
    false
}

fn eliminated(a: &[Vec<Q>]) -> bool {
    let n = a.len();
    let mut a = a.to_vec();
    for k in 0..n {
        if a[k][k].is_negative() || a[k][k].is_zero() && a[k][k + 1..].iter().any(|v| !v.is_zero()) {
            return false;
        }
        if a[k][k].is_zero() {
            continue;
        }
        let (head, tail) = a.split_at_mut(k + 1);
        let top = &head[k];
        for row in tail.iter_mut() {
            if row[k].is_zero() {
                continue;
            }
            let t = &row[k] / &top[k];
            for j in k..n {
                let v = &t * &top[j];
                row[j] -= v;
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    fn matrix(rows: &[&[i64]]) -> Vec<Vec<Q>> {
        rows.iter()
            .map(|r| r.iter().map(|&v| Q::new(v.into(), 7.into())).collect())
            .collect()
    }
    #[test]
    fn exact_positivity() {
        for (rows, yes) in [
            (matrix(&[&[2, 1], &[1, 2]]), true),
            (matrix(&[&[1, 1], &[1, 1]]), true),
            (matrix(&[&[1, 2], &[2, 1]]), false),
            (matrix(&[&[0, 1], &[1, 9]]), false),
            (matrix(&[&[0, 0], &[0, 9]]), true),
            (matrix(&[&[1_000_000, 999_999], &[999_999, 999_998]]), false),
        ] {
            assert_eq!(semidefinite(&rows), yes, "{rows:?}");
            assert_eq!(eliminated(&rows), yes, "{rows:?}");
        }
        assert!(dominated(&matrix(&[&[2, 1], &[1, 2]])));
        assert!(!dominated(&matrix(&[&[1, 2], &[2, 1]])));
    }
}
