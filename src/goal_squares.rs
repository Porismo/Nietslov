//! Best values of polynomials over real unknowns. A bound is one identity,
//!   objective - value = squares + squares * inequality rows
//!                       + polynomials * equation rows.
//! Floating point proposes it, exact arithmetic checks it.
use super::{
    input, Answer, BoundProof, Certificate, Goal, PartialBound, Problem, Projection, Resources,
    SCHEMA,
};
use crate::{Rational as Q, Result};
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::{cmp::Ordering, collections::BTreeMap};

#[path = "goal_squares_added.rs"]
mod added;
#[path = "goal_squares_chosen.rs"]
mod chosen;
#[path = "goal_squares_crowd.rs"]
mod crowd;
#[path = "goal_squares_guide.rs"]
mod guide;
#[path = "goal_squares_ideal.rs"]
mod ideal;
#[path = "goal_squares_lean.rs"]
pub(super) mod lean;
#[path = "goal_squares_number.rs"]
mod number;
#[path = "goal_squares_numeric.rs"]
mod numeric;
#[path = "goal_squares_place.rs"]
mod place;
#[path = "goal_squares_point.rs"]
mod point;
#[path = "goal_squares_points.rs"]
pub(super) mod points;
#[path = "goal_squares_polynomial.rs"]
mod polynomial;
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
#[path = "goal_squares_tight.rs"]
mod tight;
#[path = "goal_squares_typical.rs"]
mod typical;
#[path = "goal_squares_view.rs"]
mod view;
#[path = "goal_squares_wide.rs"]
mod wide;
pub use chosen::Choose;
pub(in crate::goal) use number::{rational, Field};
use polynomial::{bounded, price, Terms};
pub(in crate::goal) use polynomial::{Monomial, Poly, Ring, DEGREE, WIDTH};
use steps::Stage;
pub use steps::{Move, Step};
pub use typical::{AverageTable, Averages};

const BAD: &str = "invalid sum of squares";
/// One unit of work stands for this many operations on coefficients.
const GRAIN: usize = 1024;
/// Work for a replay without limits.
const REPLAY: usize = 1 << 20;

fn spend(left: &mut usize, n: usize) -> Result<()> {
    *left = left.checked_sub(n).ok_or("budget exhausted")?;
    Ok(())
}

/// Give a try one part of the work that is left. A little work is not divided,
/// so the work that a short search reports finds the same answer again.
fn lend<T>(left: &mut usize, part: usize, run: impl FnOnce(&mut usize) -> T) -> T {
    let all = (*left / part).max(2048 * GRAIN).min(*left);
    let mut own = all;
    let out = run(&mut own);
    *left -= all - own;
    out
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
            return if q.is_zero() {
                Err(BAD.into())
            } else {
                Ok(P::constant(q.recip()))
            };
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
    // Every unknown of a model is a real number.
    let real = p.real_coordinates || text.trim_start().starts_with("Model ");
    Ok(p.statement().filter(|_| real).map(|s| (p, s)))
}

/// Whether a question has such a reading, before any search.
pub(in crate::goal) fn reads(text: &str, left: &mut usize) -> bool {
    let all = left.saturating_mul(GRAIN);
    let mut own = all;
    let yes = text.trim_start().starts_with("Model ")
        && (matches!(long(text, &mut own), Ok(Some(_)))
            || matches!(read(text, &mut own), Ok(Some(_))));
    *left -= (all - own) / GRAIN;
    yes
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
/// the expression has one value. `partial` takes a bound without a point.
pub(in crate::goal) fn discover(
    text: &str,
    partial: &mut Option<PartialBound>,
    left: &mut usize,
) -> Result<Option<Certificate>> {
    metered(left, |left| {
        if points::goal(text).is_some() {
            return typical_answer(text, left);
        }
        // Given rows may add up to the answer.
        if let Ok(Some((p, f))) = lend(left, 2, |left| added(text, left)) {
            if f.point.is_some() {
                return Ok(certificate(text, &p, f, None));
            }
            offer(text, &p, f, partial);
        }
        if let Ok(Some(c)) = lend(left, 2, |left| typical_answer(text, left)) {
            return Ok(Some(c));
        }
        let Some((p, s)) = read(text, left)? else {
            return Ok(None);
        };
        let fixed = p.task == Goal::Determine;
        let mut found = if fixed {
            s.determine(left)?
        } else {
            s.solve(left)?
        };
        let mut other = None;
        if fixed && found.is_none() {
            (found, other) = s.between(left)?.unzip();
        }
        match found {
            Some(f) if f.point.is_none() => {
                offer(text, &p, f, partial);
                Ok(None)
            }
            Some(f) => Ok(certificate(text, &p, f, other)),
            None => Ok(None),
        }
    })
}

/// Keep the better one of two bounds.
fn offer(text: &str, p: &Problem, f: solve::Found, best: &mut Option<PartialBound>) {
    let Some(value) = rational(&f.value).filter(|_| p.task != Goal::Determine) else {
        return;
    };
    let old = best
        .as_ref()
        .and_then(|b| super::projection::number(&b.value).ok());
    let by = sign(p.task);
    if old.is_none_or(|old| value > old * &by) {
        *best = Some(PartialBound::squares(
            text,
            p.task,
            (value * by).to_string(),
            f.proof,
        ));
    }
}

/// Replay a bound without a point.
pub(in crate::goal) fn bounds(
    text: &str,
    task: Goal,
    value: &str,
    proof: &Squares,
    work: usize,
) -> Result<bool> {
    let value = super::projection::number(value)? * sign(task);
    metered(&mut { work }, |left| {
        if proof.averages.is_some() || !proof.hidden.is_empty() {
            return Ok(false);
        }
        let short = |left: &mut usize| match read(text, left)? {
            Some((p, s)) if p.task == task => s.proves(
                Field::default(),
                &Poly::constant(value.clone()),
                proof,
                left,
            ),
            _ => Ok(false),
        };
        if short(left).unwrap_or(false) {
            return Ok(true);
        }
        match long(text, left)? {
            Some((p, s)) if p.task == task => s.proves(&value, proof, left),
            _ => Ok(false),
        }
    })
}

/// A value with its point as an answer. `other` proves the opposite bound.
fn certificate(
    text: &str,
    p: &Problem,
    f: solve::Found,
    other: Option<Squares>,
) -> Option<Certificate> {
    let x = f.point?;
    let value = f.field.write(&f.value.scaled(&sign(p.task)));
    let example = p
        .vars
        .iter()
        .zip(&x)
        .map(|(n, x)| (n.clone(), f.field.write(x)))
        .collect();
    let mut proof = Box::new(f.proof);
    proof.hidden = x[p.vars.len()..].iter().map(|x| f.field.write(x)).collect();
    let (answer, projection) = if p.task == Goal::Determine {
        let proof = Projection {
            identity: [*proof].into_iter().chain(other).collect(),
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
    Some(Certificate {
        schema: SCHEMA.into(),
        problem: text.into(),
        depth: 0,
        answer,
        projection,
        composition: None,
    })
}

/// A model with any number of unknowns.
fn long(text: &str, left: &mut usize) -> Result<Option<(Problem, Statement<wide::Wide>)>> {
    let Ok(p) = input::algebra(text.trim()) else {
        return Ok(None);
    };
    let Some(input::Space::Factored(g)) = &p.space else {
        return Ok(None);
    };
    Ok(g.statement(&p, left)?.map(|s| (p, s)))
}

fn added(text: &str, left: &mut usize) -> Result<Option<(Problem, solve::Found)>> {
    let Some((p, s)) = long(text, left)? else {
        return Ok(None);
    };
    let Some(f) = s.added(left)? else {
        return Ok(None);
    };
    let fits = p.task != Goal::Determine || f.proof.squares.is_empty();
    Ok(fits.then_some((p, f)))
}

/// A question about many alike elements.
struct Many {
    problem: Problem,
    crowd: crowd::Crowd,
    /// Asked for this number times the product of all terms, not their sum.
    product: Option<Q>,
    /// The weights of chosen elements. The crowd then counts them alike.
    chosen: Option<chosen::Choice>,
    /// Unknowns that rows fix at a number, left out of the reading.
    pins: Vec<(String, Q)>,
}

impl Many {
    /// Whether a recorded proof of averages and its example hold for this
    /// reading of the question.
    fn replays(
        &self,
        value: &str,
        example: &BTreeMap<String, String>,
        points: &[super::PointTable],
        proof: &Squares,
        other: &[Squares],
        left: &mut usize,
    ) -> Result<bool> {
        let Some(a) = &proof.averages else {
            return Ok(false);
        };
        let task = self.problem.task;
        if task == Goal::Determine || !other.is_empty() || !self.holds(example, points)? {
            return Ok(false);
        }
        let mut field = Field::default();
        let value = field.read(value)?;
        if let Some(choice) = &self.chosen {
            let Some(value) = rational(&value) else {
                return Ok(false);
            };
            let value = value * sign(task);
            let hidden = &proof.hidden;
            return choice.check(&self.crowd, &value, example, hidden, points, proof, left);
        }
        let found = (self.crowd).attains(&mut field, example, &proof.hidden, points, left)?;
        let Some((average, alike)) = found else {
            return Ok(false);
        };
        Ok(a.chosen.is_none()
            && (alike || self.product.is_none())
            && self.value(&average) == Some(value)
            && self.crowd.proves(field, &average, proof, left)?)
    }

    /// Whether an example meets the rows that fix one unknown. Points may
    /// turn about the origin, so one coordinate of one point can take any
    /// value that the length of the point allows.
    fn holds(
        &self,
        example: &BTreeMap<String, String>,
        tables: &[super::PointTable],
    ) -> Result<bool> {
        let mut turned = false;
        for (name, value) in &self.pins {
            if let Some(text) = example.get(name) {
                if rational(&Field::default().read(text)?).as_ref() != Some(value) {
                    return Ok(false);
                }
                continue;
            }
            let place = tables.iter().find_map(|t| {
                let mut at = t.coordinates.iter();
                at.find_map(|c| c.iter().position(|n| n == name))
                    .map(|i| (t, i))
            });
            let Some((t, i)) = place else {
                return Ok(false);
            };
            let Some(length) = t.products.get(i).and_then(|r| r.get(i)) else {
                return Ok(false);
            };
            let length = rational(&Field::default().read(length)?);
            let fits = value.is_zero() || length.is_some_and(|l| value * value <= l);
            if turned || t.coordinates.len() < 2 || !fits {
                return Ok(false);
            }
            turned = true;
        }
        Ok(true)
    }

    /// The answer that belongs to an average. A product of nonnegative terms
    /// is at most the power of their average, and equal if they are alike.
    fn value(&self, average: &Poly) -> Option<Poly> {
        let value = average.scaled(&sign(self.problem.task));
        let Some(by) = &self.product else {
            return Some(value);
        };
        let (q, n) = (rational(&value)?, self.crowd.amount());
        let bits = q.numer().bits() + q.denom().bits();
        let small = u32::try_from(n)
            .ok()
            .filter(|n| bits * u64::from(*n) < 1 << 16)?;
        Some(Poly::constant(num_traits::Pow::pow(q, small) * by))
    }
}

/// Read a question as alike elements, as chosen ones if `chosen` and the
/// question allows it. If `apart`, leave out the rows that fix one unknown,
/// which set its element apart, and read strict rows as not strict if others
/// are not. The bound holds without them, and an example that meets the rows
/// as they are attains it. A question without such rows has no reading apart.
fn many(text: &str, chosen: bool, apart: bool, left: &mut usize) -> Result<Option<Many>> {
    if !apart {
        if let Some(q) = points::read(text, left)? {
            return Ok(Some(q));
        }
    }
    let Some((problem, mut s)) = long(text, left)? else {
        return Ok(None);
    };
    // A row that every real point meets tells nothing about the elements.
    let rows = std::mem::take(&mut s.least).into_iter();
    (s.least, s.strict) = rows
        .zip(std::mem::take(&mut s.strict))
        .filter(|(p, strict)| !always(p, *strict))
        .unzip();
    let (mut pins, mut strict) = (vec![], None);
    if apart {
        let mut kept = vec![];
        for p in std::mem::take(&mut s.equal) {
            match pin(&p).filter(|(i, _)| !s.names[*i].starts_with('~')) {
                Some((i, value)) => pins.push((s.names[i].clone(), value)),
                None => kept.push(p),
            }
        }
        s.equal = kept;
        if s.strict.contains(&true) && s.strict.contains(&false) {
            strict = Some(std::mem::replace(&mut s.strict, vec![false; s.least.len()]));
        }
        if pins.is_empty() && strict.is_none() {
            return Ok(None);
        }
    }
    let found = match strict {
        Some(_) => crowd::Crowd::read(s, left)?.map(|crowd| (crowd, None)),
        None => alike(s, chosen, left)?,
    };
    let Some((mut crowd, chosen)) = found else {
        return Ok(None);
    };
    if let Some(strict) = strict {
        if !crowd.strict(strict) {
            return Ok(None);
        }
    }
    Ok(Some(Many {
        problem,
        crowd,
        product: None,
        chosen,
        pins,
    }))
}

/// The alike elements of a question, and which of them may be chosen.
fn alike(
    s: Statement<wide::Wide>,
    chosen: bool,
    left: &mut usize,
) -> Result<Option<(crowd::Crowd, Option<chosen::Choice>)>> {
    if chosen {
        if let Some((crowd, choice)) = chosen::read(s.clone(), left)? {
            return Ok(Some((crowd, Some(choice))));
        }
    }
    Ok(crowd::Crowd::read(s, left)?.map(|crowd| (crowd, None)))
}

/// The unknown that a row `a*x + b = 0` fixes, and its value.
fn pin(p: &wide::Wide) -> Option<(usize, Q)> {
    let (mut constant, mut one) = (Q::zero(), None);
    for (m, c) in &p.0 {
        match m[..] {
            [] => constant = c.clone(),
            [(i, 1)] if one.is_none() => one = Some((i, c)),
            _ => return None,
        }
    }
    let (i, c) = one?;
    Some((i, -constant / c))
}

/// Whether `p` is at least zero, or above zero if `strict`, for all real
/// numbers: every term but the constant is an even power with a positive
/// factor, and the constant is large enough.
fn always(p: &wide::Wide, strict: bool) -> bool {
    let mut constant = Q::zero();
    for (m, c) in &p.0 {
        if m.is_empty() {
            constant = c.clone();
        } else if !c.is_positive() || m.iter().any(|(_, k)| k % 2 == 1) {
            return false;
        }
    }
    constant.is_positive() || !strict && constant.is_zero()
}

/// The best weights of as many elements as can be chosen together.
fn chosen_answer(text: &str, q: &Many, left: &mut usize) -> Result<Option<Certificate>> {
    let Some(choice) = &q.chosen else {
        return Ok(None);
    };
    let Some(p) = choice.best(&q.crowd, &q.pins, left)? else {
        return Ok(None);
    };
    if !q.holds(&p.example, &p.points)? {
        return Ok(None);
    }
    let value = p.value * sign(q.problem.task);
    Ok(Some(Certificate {
        schema: SCHEMA.into(),
        problem: text.into(),
        depth: 0,
        answer: Answer::Bound {
            value: value.to_string(),
            example: p.example,
            points: p.points,
            proof: BoundProof::Squares(Box::new(p.proof)),
        },
        projection: None,
        composition: None,
    }))
}

fn typical_answer(text: &str, left: &mut usize) -> Result<Option<Certificate>> {
    // First apart from the rows that fix one unknown, then with them.
    for apart in [true, false] {
        let Some(q) = many(text, true, apart, left)? else {
            continue;
        };
        if q.problem.task == Goal::Determine {
            return Ok(None);
        }
        if q.chosen.is_some() {
            if let Some(c) = chosen_answer(text, &q, left)? {
                return Ok(Some(c));
            }
            let Some(plain) = many(text, false, apart, left)? else {
                continue;
            };
            if let Some(c) = averages_answer(text, &plain, left)? {
                return Ok(Some(c));
            }
            continue;
        }
        if let Some(c) = averages_answer(text, &q, left)? {
            return Ok(Some(c));
        }
    }
    Ok(None)
}

/// The best value of an average over alike elements.
fn averages_answer(text: &str, q: &Many, left: &mut usize) -> Result<Option<Certificate>> {
    let c = &q.crowd;
    let Some(k) = c.best(q.product.is_some(), left)? else {
        return Ok(None);
    };
    let Some(value) = q.value(&k.value) else {
        return Ok(None);
    };
    let (example, hidden, points) = c.example(&k.placed);
    if !q.holds(&example, &points)? {
        return Ok(None);
    }
    let proof = Squares { hidden, ..k.proof };
    Ok(Some(Certificate {
        schema: SCHEMA.into(),
        problem: text.into(),
        depth: 0,
        answer: Answer::Bound {
            value: k.placed.field.write(&value),
            example,
            points,
            proof: BoundProof::Squares(Box::new(proof)),
        },
        projection: None,
        composition: None,
    }))
}

/// Expand a recorded proof and evaluate its example.
pub(super) fn check(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    points: &[super::PointTable],
    proofs: &[Squares],
    limits: Option<Resources>,
) -> Result<Problem> {
    let mut left = limits.map_or(REPLAY, |l| l.work);
    let (proof, other) = proofs.split_first().ok_or(BAD)?;
    metered(&mut left, |left| {
        if let Some(a) = &proof.averages {
            // As the search reads it: apart from the rows that fix one
            // unknown, then with them.
            for apart in [true, false] {
                let Some(q) = many(text, a.chosen.is_some(), apart, left)? else {
                    continue;
                };
                match q.replays(value, example, points, proof, other, left) {
                    Ok(true) => return Ok(q.problem),
                    Err(e) if !apart => return Err(e),
                    _ => {}
                }
            }
            return Err(BAD.into());
        }
        if !points.is_empty() {
            return Err(BAD.into());
        }
        // The two readings may differ in the order of the rows.
        check_short(text, value, example, proofs, left)
            .or_else(|_| check_long(text, value, example, proofs, left))
    })
}

fn check_short(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    proofs: &[Squares],
    left: &mut usize,
) -> Result<Problem> {
    let (p, mut s) = read(text, left)?.ok_or(BAD)?;
    let (proof, other) = proofs.split_first().ok_or(BAD)?;
    let mut field = Field::default();
    let x = example_point(&p, example, proof, &mut field)?;
    let value = field.read(value)?.scaled(&sign(p.task));
    // An identity without squares bounds the expression on both sides.
    let enough = match other {
        [] => p.task != Goal::Determine || proof.squares.is_empty(),
        [_] => p.task == Goal::Determine,
        _ => false,
    };
    let mut valid = enough
        && x.len() == s.names.len()
        && s.attained(&field, &x, left)?
        && field.value(&s.objective, &x, left)? == value
        && s.proves(field.clone(), &value, proof, left)?;
    if let (true, [other]) = (valid, other) {
        s.objective = s.objective.scaled(&-Q::one());
        valid = s.proves(field, &value.scaled(&-Q::one()), other, left)?;
    }
    valid.then_some(p).ok_or_else(|| BAD.into())
}

/// The values of all unknowns, the hidden ones last.
fn example_point(
    p: &Problem,
    example: &BTreeMap<String, String>,
    proof: &Squares,
    field: &mut Field,
) -> Result<Vec<Poly>> {
    let named = p.vars.iter().map(|n| example.get(n));
    if example.len() != p.vars.len() {
        return Err(BAD.into());
    }
    named
        .chain(proof.hidden.iter().map(Some))
        .map(|v| field.read(v.ok_or(BAD)?))
        .collect()
}

fn check_long(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    proofs: &[Squares],
    left: &mut usize,
) -> Result<Problem> {
    let (p, s) = long(text, left)?.ok_or(BAD)?;
    let [proof] = proofs else {
        return Err(BAD.into());
    };
    let mut field = Field::default();
    let x = example_point(&p, example, proof, &mut field)?;
    let value = super::projection::number(value)? * sign(p.task);
    let valid = (p.task != Goal::Determine || proof.squares.is_empty())
        && x.len() == s.names.len()
        && s.attained(&field, &x, left)?
        && field.value(&s.objective, &x, left)? == Poly::constant(value.clone())
        && s.proves(&value, proof, left)?;
    valid.then_some(p).ok_or_else(|| BAD.into())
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

impl<P: Terms> Statement<P> {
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

    /// Measure an unknown from another origin.
    fn shift(&mut self, i: usize, from: &Q, left: &mut usize) -> Result<()> {
        let mut by = Poly::unknown(i);
        by.add(Monomial::ONE, from.clone());
        for p in self.rows_mut() {
            *p = p.substitute(i, &by, left)?;
        }
        Ok(())
    }

    /// Unknowns that some row mentions.
    pub fn live(&self) -> Vec<usize> {
        let mut seen = vec![false; self.names.len()];
        for (i, _) in self
            .rows()
            .flat_map(|p| p.0.keys())
            .flat_map(|m| m.powers())
        {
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

    /// Repeat the steps and expand the identity. Nothing is searched.
    pub fn proves(
        &self,
        field: Field,
        value: &Poly,
        proof: &Squares,
        left: &mut usize,
    ) -> Result<bool> {
        let mut stage = Stage::new(self.clone(), field);
        for step in &proof.steps {
            stage.apply(step.clone(), left)?;
        }
        let Some(level) = stage.level(&stage.value(value)) else {
            return Ok(false);
        };
        let s = &stage.s;
        if proof.power > DEGREE
            || s.weight(1).degree() * proof.power + s.objective.degree().max(level.degree())
                > DEGREE
        {
            return Ok(false);
        }
        let mut rest = s.objective.minus(&level).times(&s.weight(proof.power));
        for block in &proof.squares {
            let Some(sum) = stage.block(block, left)? else {
                return Ok(false);
            };
            rest.combine(&sum, &-Q::one());
            bounded(rest.0.len())?;
        }
        for (i, w) in &proof.equations {
            let w = Poly::read(w, &s.names)?.product(s.equal.get(*i).ok_or(BAD)?, left)?;
            rest.combine(&w, &-Q::one());
            bounded(rest.0.len())?;
        }
        Ok(rest.is_zero())
    }
}

/// The product of rows, the basis and the matrix of a block.
type Parts = (Poly, Vec<Poly>, Vec<Vec<Poly>>);

impl Stage {
    /// Expand squares times rows. None if their matrix is not positive.
    fn block(&self, block: &SquareBlock, left: &mut usize) -> Result<Option<Poly>> {
        let Some((factor, basis, gram)) = self.parts(block, left)? else {
            return Ok(None);
        };
        weave(&basis, &gram, left)?.product(&factor, left).map(Some)
    }

    fn parts(&self, block: &SquareBlock, left: &mut usize) -> Result<Option<Parts>> {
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
        let positive = self.positive(&gram, left)?;
        Ok(positive.then_some((factor, basis, gram)))
    }
}

/// The sum of gram[i][j] * basis[i] * basis[j].
fn weave(basis: &[Poly], gram: &[Vec<Poly>], left: &mut usize) -> Result<Poly> {
    let mut sum = Poly::default();
    for (b, row) in basis.iter().zip(gram) {
        let mut r = Poly::default();
        for (c, q) in basis.iter().zip(row) {
            spend(left, price(c.0.values(), q.0.values()))?;
            q.0.iter().for_each(|(m, q)| r.shifted(c, *m, q));
            bounded(r.0.len())?;
        }
        sum.combine(&b.product(&r, left)?, &Q::one());
        bounded(sum.0.len())?;
    }
    Ok(sum)
}

/// Decide exactly whether a symmetric matrix is positive semidefinite.
pub(super) fn semidefinite(a: &[Vec<Q>], left: &mut usize) -> Result<bool> {
    spend(left, a.len().saturating_pow(3))?;
    Ok(dominated(a) || eliminated(a, left)?)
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
    let shift: Vec<i32> = size
        .iter()
        .map(|d| (d.log2() / 2.0).floor() as i32)
        .collect();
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
            .map(|k| {
                exact[k / n][k % n] as f64 / one / one - if k % (n + 1) == 0 { margin } else { 0.0 }
            })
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

fn eliminated(a: &[Vec<Q>], left: &mut usize) -> Result<bool> {
    let n = a.len();
    let mut a = a.to_vec();
    for k in 0..n {
        if a[k][k].is_negative() || a[k][k].is_zero() && a[k][k + 1..].iter().any(|v| !v.is_zero())
        {
            return Ok(false);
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
            // The numbers grow with every step.
            spend(left, price([&t].into_iter(), top[k..].iter()))?;
            for j in k..n {
                let v = &t * &top[j];
                row[j] -= v;
            }
        }
    }
    Ok(true)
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
    fn long_texts_are_read_in_pieces() {
        let objective = |e: &str| {
            let text = format!("Model real x,y,z; minimum {e}");
            read(&text, &mut { 1 << 24 })
                .unwrap_or_else(|e| panic!("{text}: {e}"))
                .unwrap()
                .1
                .objective
        };
        let wrap = |e: &str, zeros: usize| {
            let long = |x: &str| format!("({x}{})", "+0".repeat(zeros));
            ["x", "y", "z"]
                .iter()
                .fold(e.to_string(), |e, x| e.replace(x, &long(x)))
        };
        for e in [
            "x-y+z-x*y",
            "-x^2*y+z",
            "-(x-y)^2-(-z)",
            "x/2*y-3*z/4/5",
            "2*(x-(y-z))*(x+y)^3/7",
            "x*(-y)*(-(-z))-(-x)^3",
            "(x+y)*(x-y)-(x+y)^2-1/3",
        ] {
            assert_eq!(objective(e), objective(&wrap(e, 60)), "{e}");
        }
        assert!(
            input::algebra(&format!("Model real x,y,z; minimum {}", wrap("x^(y)", 60))).is_err()
        );
        let deep = format!(
            "Model real x; minimum {}x{}",
            "(".repeat(20_000),
            ")".repeat(20_000)
        );
        assert!(input::algebra(&deep).is_err());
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
            assert_eq!(semidefinite(&rows, &mut 999), Ok(yes), "{rows:?}");
            assert_eq!(eliminated(&rows, &mut 999), Ok(yes), "{rows:?}");
        }
        assert!(dominated(&matrix(&[&[2, 1], &[1, 2]])));
        assert!(!dominated(&matrix(&[&[1, 2], &[2, 1]])));
    }

    fn p(terms: &[(&[(usize, u32)], i64)]) -> wide::Wide {
        wide::Wide(
            terms
                .iter()
                .map(|(m, c)| (m.to_vec(), Q::from_integer((*c).into())))
                .collect(),
        )
    }

    #[test]
    fn rows_that_fix_one_unknown() {
        let half = Q::new(1.into(), 2.into());
        assert_eq!(pin(&p(&[(&[(3, 1)], 2), (&[], -1)])), Some((3, half)));
        assert_eq!(pin(&p(&[(&[(3, 1)], -1)])), Some((3, Q::zero())));
        assert_eq!(pin(&p(&[(&[(3, 2)], 1), (&[], -1)])), None);
        assert_eq!(pin(&p(&[(&[(3, 1)], 1), (&[(4, 1)], 1)])), None);
        assert_eq!(pin(&p(&[(&[(3, 1), (4, 1)], 1)])), None);
        assert_eq!(pin(&p(&[(&[], 1)])), None);
    }

    #[test]
    fn rows_that_every_point_meets() {
        let (x2, y4, xy) = (&[(0, 2)][..], &[(0, 2), (1, 4)][..], &[(0, 1), (1, 1)][..]);
        for (row, strict, holds) in [
            (p(&[(x2, 1), (&[], 1)]), true, true),
            (p(&[(y4, 2)]), false, true),
            (p(&[(y4, 2)]), true, false),
            (p(&[(&[], 3)]), true, true),
            (p(&[]), false, true),
            (p(&[]), true, false),
            (p(&[(x2, 1), (&[], -1)]), false, false),
            (p(&[(x2, -1), (&[], 1)]), false, false),
            (p(&[(xy, 1), (&[], 1)]), false, false),
            (p(&[(&[(0, 3)], 1), (&[], 1)]), false, false),
        ] {
            assert_eq!(always(&row, strict), holds, "{row:?} {strict}");
        }
    }
}
