//! Best values of polynomials over real unknowns. A bound is one identity,
//!   objective - value = squares + squares * inequality rows
//!                       + polynomials * equation rows.
//! Floating point proposes it, exact arithmetic checks it.
use super::{input, Answer, BoundProof, Certificate, Goal, Problem, Projection};
use crate::{Rational as Q, Result};
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::{cmp::Ordering, collections::BTreeMap};

macro_rules! trace {
    ($($t:tt)*) => { if std::env::var_os("SQUARES_TRACE").is_some() { eprintln!($($t)*) } };
}
#[path = "goal_squares_crowd.rs"]
mod crowd;
#[path = "goal_squares_exchange.rs"]
mod exchange;
#[path = "goal_squares_frame.rs"]
mod frame;
#[path = "goal_squares_ideal.rs"]
mod ideal;
#[path = "goal_squares_known.rs"]
mod known;
#[path = "goal_squares_number.rs"]
mod number;
#[path = "goal_squares_numeric.rs"]
mod numeric;
#[path = "goal_squares_place.rs"]
mod place;
#[path = "goal_squares_point.rs"]
mod point;
#[path = "goal_squares_points.rs"]
mod points;
#[path = "goal_squares_polynomial.rs"]
mod polynomial;
#[path = "goal_squares_rank.rs"]
mod rank;
#[path = "goal_squares_round.rs"]
mod round;
#[path = "goal_squares_scalar.rs"]
mod scalar;
#[path = "goal_squares_search.rs"]
mod search;
#[path = "goal_squares_solve.rs"]
mod solve;
#[path = "goal_squares_steps.rs"]
mod steps;
#[path = "goal_squares_symmetry.rs"]
mod symmetry;
#[path = "goal_squares_table.rs"]
mod table;
#[path = "goal_squares_typical.rs"]
mod typical;
#[path = "goal_squares_view.rs"]
mod view;
#[path = "goal_squares_wide.rs"]
mod wide;
use steps::Stage;
pub use steps::{Move, Step};
pub use typical::{AverageTable, Averages};
pub(in crate::goal) use frame::{recognise, settle};
pub(in crate::goal) use number::{rational, Field};
pub(in crate::goal) use polynomial::{Monomial, Poly, Ring, DEGREE, WIDTH};
pub(in crate::goal) use table::inverse;

const BAD: &str = "invalid sum of squares";
/// One unit of work stands for this many operations on coefficients.
const GRAIN: usize = 1024;
/// Work for a replay without limits.
pub(super) const REPLAY: usize = 1 << 20;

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
pub(in crate::goal) struct Statement<P = Poly> {
    /// The declared unknowns, then hidden ones that the reading added.
    pub names: Vec<String>,
    pub equal: Vec<P>,
    pub least: Vec<P>,
    pub strict: Vec<bool>,
    pub apart: Vec<P>,
    pub objective: P,
}

impl<P: Ring> Statement<P> {
    /// An unknown that the question does not name.
    pub fn fresh(&mut self) -> Result<P> {
        if self.names.len() == P::WIDTH {
            return Err("unknown limit".into());
        }
        // Declared names start with a letter.
        self.names.push(format!("~{}", self.names.len()));
        Ok(P::unknown(self.names.len() - 1))
    }

    /// The inverse of a divisor. Its row also says that it is not zero.
    pub fn inverse(&mut self, p: &P, left: &mut usize) -> Result<P> {
        if let Some(q) = p.rational() {
            return if q.is_zero() { Err(BAD.into()) } else { Ok(P::constant(q.recip())) };
        }
        let x = self.fresh()?;
        let mut row = x.product(p, left)?;
        row.combine(&P::constant(Q::one()), &-Q::one());
        self.equal.push(row);
        Ok(x)
    }
}

/// Read a model. Search and replay share this reading.
pub(in crate::goal) fn read(text: &str, left: &mut usize) -> Result<Option<(Problem, Statement)>> {
    if let Ok(p) = input::algebra(text.trim()) {
        if let Some(input::Space::Factored(g)) = &p.space {
            if let Some(s) = g.statement(&p, left)? {
                return Ok(Some((p, s)));
            }
        }
    }
    let p = input::parse(text)?;
    Ok(p.statement().map(|s| (p, s)))
}

/// Whether a question has such a reading, before any search.
pub(in crate::goal) fn reads(text: &str) -> bool {
    let left = &mut REPLAY.clone();
    text.trim_start().starts_with("Model ")
        && (matches!(read(text, left), Ok(Some(_)))
            || matches!(many(text, left), Ok(Some(_)))
            || matches!(fit(text, left), Ok(Some(_)))
            || matches!(exchange(text, left), Ok(Some(_))))
}

/// A maximum is the negative of the least value of the negative objective.
pub(in crate::goal) fn sign(task: Goal) -> Q {
    if task == Goal::Maximum {
        -Q::one()
    } else {
        Q::one()
    }
}

/// Search for the best value of a model and prove it. For `find`, prove that
/// the expression has one value.
pub(in crate::goal) fn discover(text: &str, left: &mut usize) -> Result<Option<Certificate>> {
    metered(left, |left| {
        let typical = |text: &str, left: &mut usize| typical_answer(text, None, left);
        for method in [exchanged_answer, fitted_answer, typical] {
            let mut own = *left / 2;
            let all = own;
            let found = method(text, &mut own);
            *left -= all - own;
            if let Ok(Some(c)) = found {
                return Ok(Some(c));
            }
        }
        let Some((p, s)) = read(text, left)? else {
            return Ok(None);
        };
        let fixed = p.task == Goal::Determine;
        let found = if fixed { s.determine(left)? } else { s.solve(left)? };
        let Some(f) = found else { return Ok(None) };
        let Some(x) = f.point else { return Ok(None) };
        let value = f.field.write(&f.value.scaled(&sign(p.task)));
        let example = p.vars.iter().zip(&x).map(|(n, x)| (n.clone(), f.field.write(x))).collect();
        let mut proof = Box::new(f.proof);
        proof.hidden = x[p.vars.len()..].iter().map(|x| f.field.write(x)).collect();
        let (answer, projection) = if fixed {
            let proof = Projection {
                identity: Some(proof),
                ..Projection::default()
            };
            (Answer::Determined { value, example }, Some(proof))
        } else {
            let answer = Answer::Bound {
                value,
                example,
                points: vec![],
                proof: BoundProof::Squares(proof),
            };
            (answer, None)
        };
        Ok(Some(Certificate { projection, ..Certificate::direct(text, answer) }))
    })
}

/// A question about many alike elements.
struct Many {
    problem: Problem,
    crowd: crowd::Crowd,
    /// Asked for this number times the product of all terms, not their sum.
    product: Option<Q>,
}

impl Many {
    /// The answer that belongs to an average. A product of nonnegative terms
    /// is at most the power of their average, and equal if they are alike.
    fn value(&self, average: &Poly) -> Option<Poly> {
        let value = average.scaled(&sign(self.problem.task));
        let Some(by) = &self.product else { return Some(value) };
        let (q, n) = (rational(&value)?, self.crowd.amount());
        let bits = q.numer().bits() + q.denom().bits();
        let small = u32::try_from(n).ok().filter(|n| bits * u64::from(*n) < 1 << 16)?;
        Some(Poly::constant(num_traits::Pow::pow(q, small) * by))
    }
}

fn many(text: &str, left: &mut usize) -> Result<Option<Many>> {
    if let Some(q) = points::read(text, left)? {
        return Ok(Some(q));
    }
    let Some((problem, s)) = wide(text, left)? else {
        return Ok(None);
    };
    let crowd = crowd::Crowd::read(s, left)?;
    Ok(crowd.map(|crowd| Many { problem, crowd, product: None }))
}

/// Read a model with any number of unknowns.
fn wide(text: &str, left: &mut usize) -> Result<Option<(Problem, Statement<wide::Wide>)>> {
    let Ok(problem) = input::algebra(text.trim()) else {
        return Ok(None);
    };
    let Some(input::Space::Factored(g)) = &problem.space else {
        return Ok(None);
    };
    let s = g.statement::<wide::Wide>(&problem, left)?;
    Ok(s.map(|s| (problem, s)))
}

fn fit(text: &str, left: &mut usize) -> Result<Option<(Problem, rank::Fit)>> {
    let Some((p, s)) = wide(text, left)? else { return Ok(None) };
    let fit = if p.task == Goal::Determine { None } else { rank::Fit::read(&s, left)? };
    Ok(fit.map(|fit| (p, fit)))
}

fn fitted_answer(text: &str, left: &mut usize) -> Result<Option<Certificate>> {
    let Some((p, fit)) = fit(text, left)? else { return Ok(None) };
    let mut field = Field::default();
    let Some((x, cut)) = fit.find(&mut field, left)? else { return Ok(None) };
    let Some(value) = fit.best(&field, &x, &cut, left)? else { return Ok(None) };
    let example = p.vars.iter().zip(&x).map(|(n, x)| (n.clone(), field.write(x))).collect();
    let cut = field.write(&cut);
    Ok(Some(bound(text, field.write(&value.scaled(&sign(p.task))), example, vec![], BoundProof::Rank { cut })))
}

fn bound(
    text: &str,
    value: String,
    example: BTreeMap<String, String>,
    points: Vec<super::PointTable>,
    proof: BoundProof,
) -> Certificate {
    Certificate::direct(text, Answer::Bound { value, example, points, proof })
}

/// Prove that a known example of a question about alike points is best.
pub(in crate::goal) fn meets(
    text: &str,
    known: &BTreeMap<String, String>,
    left: &mut usize,
) -> Result<Option<Certificate>> {
    metered(left, |left| typical_answer(text, Some(known), left))
}

fn typical_answer(
    text: &str,
    known: Option<&BTreeMap<String, String>>,
    left: &mut usize,
) -> Result<Option<Certificate>> {
    let Some(q) = many(text, left)? else {
        return Ok(None);
    };
    if q.problem.task == Goal::Determine {
        return Ok(None);
    }
    let c = &q.crowd;
    let placed = match known {
        Some(x) => {
            let Some(p) = c.known(x, left)? else { return Ok(None) };
            Some(p)
        }
        None => None,
    };
    let Some(k) = c.best(q.product.is_some(), placed, left)? else { return Ok(None) };
    let Some(value) = q.value(&k.value) else { return Ok(None) };
    let (example, hidden, points) = c.example(&k.placed);
    let proof = Box::new(Squares { hidden, ..k.proof });
    let value = k.placed.field.write(&value);
    // The points came from typical pairs. Some row may ask more of them.
    if inspect(text, &value, &example, &points, &proof, left).is_err() {
        return Ok(None);
    }
    Ok(Some(bound(text, value, example, points, BoundProof::Squares(proof))))
}

type Exchanged = (Problem, Statement<wide::Wide>, exchange::Exchange);

fn exchange(text: &str, left: &mut usize) -> Result<Option<Exchanged>> {
    let Some((p, s)) = wide(text, left)? else { return Ok(None) };
    if p.task == Goal::Determine || s.names.len() != p.vars.len() {
        return Ok(None);
    }
    let own = exchange::Exchange::read(s.clone(), left)?;
    Ok(own.map(|own| (p, s, own)))
}

fn exchanged_answer(text: &str, left: &mut usize) -> Result<Option<Certificate>> {
    let Some((p, s, own)) = exchange(text, left)? else { return Ok(None) };
    let Some((value, x)) = own.best(left)? else { return Ok(None) };
    // A strict row can exclude the best point.
    if s.at(&x).as_ref() != Some(&value) {
        return Ok(None);
    }
    let example = p.vars.iter().zip(&x).map(|(n, x)| (n.clone(), x.to_string())).collect();
    let value = (value * sign(p.task)).to_string();
    Ok(Some(bound(text, value, example, vec![], BoundProof::Exchange)))
}

/// Compare the points again that an exchange of unknowns leaves.
pub(super) fn check_exchange(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    left: &mut usize,
) -> Result<Problem> {
    metered(left, |left| {
        let (p, s, own) = exchange(text, left)?.ok_or(BAD)?;
        let (best, _) = own.best(left)?.ok_or(BAD)?;
        let mut x = vec![];
        for n in &p.vars {
            x.push(super::projection::number(example.get(n).ok_or(BAD)?)?);
        }
        let same = super::projection::number(value)? * sign(p.task) == best;
        let valid = same && example.len() == x.len() && s.at(&x) == Some(best);
        valid.then_some(p).ok_or_else(|| BAD.into())
    })
}

/// Check the example of a fit and that no other one comes closer.
pub(super) fn check_fit(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    cut: &str,
    left: &mut usize,
) -> Result<Problem> {
    metered(left, |left| {
        let (p, fit) = fit(text, left)?.ok_or(BAD)?;
        let mut field = Field::default();
        let cut = field.read(cut)?;
        let value = field.read(value)?.scaled(&sign(p.task));
        let mut x = vec![];
        for n in &p.vars {
            x.push(field.read(example.get(n).ok_or(BAD)?)?);
        }
        let valid = example.len() == x.len() && fit.best(&field, &x, &cut, left)? == Some(value);
        valid.then_some(p).ok_or_else(|| BAD.into())
    })
}

/// Expand a recorded proof and evaluate its example.
pub(super) fn check(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    points: &[super::PointTable],
    proof: &Squares,
    left: &mut usize,
) -> Result<Problem> {
    metered(left, |left| inspect(text, value, example, points, proof, left))
}

fn inspect(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    points: &[super::PointTable],
    proof: &Squares,
    left: &mut usize,
) -> Result<Problem> {
    {
        if proof.averages.is_some() {
            let q = many(text, left)?.ok_or(BAD)?;
            let mut field = Field::default();
            let value = field.read(value)?;
            let found = q.crowd.attains(&mut field, example, &proof.hidden, points, left)?;
            let (average, alike) = found.ok_or(BAD)?;
            let valid = q.problem.task != Goal::Determine
                && (alike || q.product.is_none())
                && q.value(&average) == Some(value)
                && q.crowd.proves(field, &average, proof, left)?;
            return valid.then_some(q.problem).ok_or_else(|| BAD.into());
        }
        if !points.is_empty() {
            return Err(BAD.into());
        }
        let (p, s) = read(text, left)?.ok_or(BAD)?;
        let mut field = Field::default();
        let mut x = vec![];
        for n in &p.vars {
            x.push(field.read(example.get(n).ok_or(BAD)?)?);
        }
        for v in &proof.hidden {
            x.push(field.read(v)?);
        }
        let value = field.read(value)?.scaled(&sign(p.task));
        // An identity without squares bounds the expression on both sides.
        let one_value = p.task != Goal::Determine || proof.squares.is_empty();
        let valid = example.len() == p.vars.len()
            && x.len() == s.names.len()
            && one_value
            && s.attained(&field, &x, left)?
            && field.value(&s.objective, &x, left)? == value
            && s.proves(field, &value, proof, left)?;
        valid.then_some(p).ok_or_else(|| BAD.into())
    }
}

/// Squares times the product of some inequality rows. The basis polynomials
/// b and the rows of the lower half of a positive semidefinite matrix G give
/// the sum of G[i][j] * b[i] * b[j]. Unknowns that stand for roots may occur
/// in G.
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
    /// Values of the unknowns that stand for inverses and largest values.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hidden: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub steps: Vec<Step>,
    /// The identity is multiplied by this power of one plus all squares.
    #[serde(default, skip_serializing_if = "Zero::is_zero")]
    pub power: u32,
    pub squares: Vec<SquareBlock>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub equations: Vec<(usize, String)>,
    /// If present, the identity speaks of typical pairs of alike elements and
    /// holds on average over all of them.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub averages: Option<Averages>,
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

    /// 1 + the sum of the squares of all live unknowns, to a power.
    fn weight(&self, power: u32) -> Poly {
        let mut p = Poly::constant(Q::one());
        for i in self.live() {
            p.add(Monomial::power(i, 2), Q::one());
        }
        (0..power).fold(Poly::constant(Q::one()), |w, _| w.times(&p))
    }

    /// Whether a point meets every row.
    pub fn attained(&self, field: &Field, x: &[Poly], left: &mut usize) -> Result<bool> {
        for p in &self.equal {
            if !field.value(p, x, left)?.is_zero() {
                return Ok(false);
            }
        }
        for (p, strict) in self.least.iter().zip(&self.strict) {
            match field.sign(&field.value(p, x, left)?) {
                Some(Ordering::Greater) => {}
                Some(Ordering::Equal) if !strict => {}
                _ => return Ok(false),
            }
        }
        for p in &self.apart {
            let sign = field.sign(&field.value(p, x, left)?);
            if matches!(sign, None | Some(Ordering::Equal)) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Repeat the steps and expand the identity. Nothing is searched.
    pub fn proves(&self, field: Field, value: &Poly, proof: &Squares, left: &mut usize) -> Result<bool> {
        let mut stage = Stage::new(self.clone(), field);
        for step in &proof.steps {
            stage.apply(step.clone(), left)?;
        }
        let Some(level) = stage.level(value) else {
            return Ok(false);
        };
        let s = &stage.s;
        let top = s.weight(1).degree() * proof.power;
        if top + s.objective.degree().max(level.degree()) > DEGREE {
            return Ok(false);
        }
        let mut rest = s.objective.minus(&level).times(&s.weight(proof.power));
        for block in &proof.squares {
            let Some(sum) = stage.block(block, left)? else {
                return Ok(false);
            };
            rest = rest.minus(&sum);
        }
        for (i, w) in &proof.equations {
            let w = Poly::read(w, &s.names)?;
            rest = rest.minus(&w.product(s.equal.get(*i).ok_or(BAD)?, left)?);
        }
        Ok(rest.is_zero())
    }
}

impl Stage {
    /// Expand squares times rows. None if their matrix is not positive.
    fn block(&self, block: &SquareBlock, left: &mut usize) -> Result<Option<Poly>> {
        let s = &self.s;
        let n = block.basis.len();
        let mut factor = Poly::constant(Q::one());
        for r in &block.rows {
            factor = factor.product(s.least.get(*r).ok_or(BAD)?, left)?;
        }
        let basis = (block.basis.iter())
            .map(|b| Poly::read(b, &s.names))
            .collect::<Result<Vec<_>>>()?;
        let gram = typical::symmetric(&block.gram, n, &s.names)?;
        spend(left, n * n * n)?;
        if !self.positive(&gram) {
            return Ok(None);
        }
        weave(&basis, &gram, left)?.product(&factor, left).map(Some)
    }
}

/// The sum of gram[i][j] * basis[i] * basis[j].
fn weave(basis: &[Poly], gram: &[Vec<Poly>], left: &mut usize) -> Result<Poly> {
    let mut sum = Poly::default();
    for (b, row) in basis.iter().zip(gram) {
        let mut r = Poly::default();
        for (c, q) in basis.iter().zip(row) {
            spend(left, c.0.len() * q.0.len())?;
            q.0.iter().for_each(|(m, q)| r.shifted(c, *m, q));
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
