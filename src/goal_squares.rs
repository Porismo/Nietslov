//! Best values of polynomials over real unknowns. A bound is one identity,
//!   objective - value = squares + squares * inequality rows
//!                       + polynomials * equation rows.
//! Floating point proposes it, exact arithmetic checks it.
use super::{
    input,
    rules::{may, Rule},
    Answer, BoundProof, Certificate, Goal, PartialBound, Problem, Projection, DEFAULT_BUDGET,
    GRAIN,
};
use crate::{Int, Rational as Q, Result};
use num_traits::{FromPrimitive, One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::{cmp::Ordering, collections::BTreeMap};

#[path = "goal_squares_added.rs"]
mod added;
#[path = "goal_squares_chosen.rs"]
mod chosen;
#[path = "goal_squares_crowd.rs"]
mod crowd;
#[path = "goal_squares_divisors.rs"]
mod divisors;
#[path = "goal_squares_frame.rs"]
mod frame;
#[path = "goal_squares_guide.rs"]
mod guide;
#[path = "goal_squares_ideal.rs"]
mod ideal;
#[path = "goal_squares_known.rs"]
mod known;
#[path = "goal_squares_lean.rs"]
pub(super) mod lean;
#[path = "goal_squares_levels.rs"]
mod levels;
#[path = "goal_squares_long.rs"]
mod long;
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
#[path = "goal_squares_powers.rs"]
mod powers;
#[path = "goal_squares_rank.rs"]
mod rank;
#[path = "goal_squares_rise.rs"]
mod rise;
#[path = "goal_squares_round.rs"]
mod round;
#[path = "goal_squares_rows.rs"]
pub(super) mod rows;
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
#[path = "goal_squares_tied.rs"]
mod tied;
#[path = "goal_squares_tight.rs"]
mod tight;
#[path = "goal_squares_typical.rs"]
mod typical;
#[path = "goal_squares_view.rs"]
mod view;
#[path = "goal_squares_wide.rs"]
mod wide;
pub use chosen::Choose;
pub use divisors::Divisor;
use divisors::Kept;
pub(in crate::goal) use frame::{recognise, settle};
pub(in crate::goal) use ideal::Ideal;
pub use levels::CaseBound;
pub(in crate::goal) use number::{rational, Field};
pub(in crate::goal) use point::Dice;
use polynomial::bounded;
pub(in crate::goal) use polynomial::{price, Monomial, Poly, Ring, Terms, DEGREE, WIDTH};
pub use powers::Balance;
use steps::Stage;
pub use steps::{Move, Step};
pub(in crate::goal) use table::inverse;
pub use tied::CrowdSum;
pub use typical::{AverageTable, Averages};

const BAD: &str = "invalid sum of squares";
/// Steps in floating point for one operation on exact coefficients.
pub(in crate::goal) const FAST: usize = 128;
/// A question with at most this many unknowns looks for a direct proof first.
const SMALL: usize = 6;
/// Work to read a question before any search. Most take less than a hundredth
/// of it. A long product is only read as far as a search needs it.
const READING: usize = 1 << 10;
/// Work for a replay without limits.
pub(super) const REPLAY: usize = 1 << 20;

pub(super) const SPENT: &str = "budget exhausted";

fn spend(left: &mut usize, n: usize) -> Result<()> {
    *left = left.checked_sub(n).ok_or(SPENT)?;
    Ok(())
}

/// One part of the work that is left. A little work is not divided, so the
/// work that a short search reports finds the same answer again.
pub(in crate::goal) fn share(left: usize, of: usize) -> usize {
    (left / of).max(2048).min(left)
}

/// The same for single operations.
fn part(left: usize, of: usize) -> usize {
    (left / of).max(2048 * GRAIN).min(left)
}

/// Give a try one part of the work that is left.
fn lend<T>(left: &mut usize, of: usize, run: impl FnOnce(&mut usize) -> T) -> T {
    let all = part(*left, of);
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

/// The reverse: run what counts whole units inside such a meter.
pub(in crate::goal) fn coarse<T>(left: &mut usize, run: impl FnOnce(&mut usize) -> T) -> T {
    let all = *left / GRAIN;
    let mut own = all;
    let out = run(&mut own);
    *left -= (all - own) * GRAIN;
    out
}

/// A declared variable that was lifted into algebraic coordinates.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::goal) enum Lifted {
    /// Pure angle variable `var` with hidden `(sin, cos)` on the unit circle.
    Trig { var: usize, sin: usize, cos: usize },
    /// Pure exponential variable `var` with hidden `exp > 0`.
    Exp { var: usize, exp: usize },
}

impl Lifted {
    pub fn var(&self) -> usize {
        match *self {
            Self::Trig { var, .. } | Self::Exp { var, .. } => var,
        }
    }

    /// Format the exact declared variable value from the hidden coordinates.
    pub fn format(&self, field: &Field, x: &[Poly]) -> String {
        match *self {
            Self::Trig { sin, cos, .. } => {
                if x[sin].is_zero() && x[cos] == Poly::constant(Q::one()) {
                    "0".into()
                } else {
                    format!("atan2({}, {})", field.write(&x[sin]), field.write(&x[cos]))
                }
            }
            Self::Exp { exp, .. } => {
                if x[exp] == Poly::constant(Q::one()) {
                    "0".into()
                } else {
                    format!("ln({})", field.write(&x[exp]))
                }
            }
        }
    }

    /// Validate a declared witness string against the hidden coordinates.
    pub fn check(&self, text: &str, field: &mut Field, x: &[Poly]) -> Result<bool> {
        let text = text.trim();
        match *self {
            Self::Trig { sin, cos, .. } => {
                if text == "0" {
                    return Ok(x[sin].is_zero() && x[cos] == Poly::constant(Q::one()));
                }
                let Some(inner) = text
                    .strip_prefix("atan2(")
                    .and_then(|s| s.strip_suffix(')'))
                else {
                    return Ok(false);
                };
                let parts = split_top_level(inner);
                if parts.len() != 2 {
                    return Ok(false);
                }
                let (s, c) = (field.read(parts[0].trim())?, field.read(parts[1].trim())?);
                Ok(s == x[sin] && c == x[cos])
            }
            Self::Exp { exp, .. } => {
                if text == "0" {
                    return Ok(x[exp] == Poly::constant(Q::one()));
                }
                let Some(inner) = text.strip_prefix("ln(").and_then(|s| s.strip_suffix(')')) else {
                    return Ok(false);
                };
                Ok(field.read(inner.trim())? == x[exp])
            }
        }
    }
}

fn split_top_level(s: &str) -> Vec<&str> {
    let mut out = vec![];
    let (mut depth, mut start) = (0i32, 0);
    for (i, c) in s.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&s[start..]);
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
    /// Divisors that still need a proof that they are never zero. Until then
    /// nothing can be proved.
    pub open: Vec<P>,
    /// Unknowns that have to be fractions, or whole numbers if marked. Bounds
    /// hold for all real numbers, only a point has to obey this.
    pub exact: Vec<(usize, bool)>,
    /// Declared variables replaced by lifted trig/exp hidden coordinates.
    pub lifted: Vec<Lifted>,
    /// Hidden variable indices introduced specifically as quotient inverses.
    pub quotient_vars: Vec<usize>,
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
        self.quotient_vars.push(self.names.len() - 1);
        let mut row = x.product(p, left)?;
        row.combine(&P::constant(Q::one()), &-Q::one());
        self.equal.push(row);
        Ok(x)
    }

    pub fn example_map(&self, p: &Problem, field: &Field, x: &[Poly]) -> BTreeMap<String, String> {
        p.vars
            .iter()
            .enumerate()
            .map(|(i, n)| {
                let text = match self.lifted.iter().find(|l| l.var() == i) {
                    Some(l) => l.format(field, x),
                    None => field.write(&x[i]),
                };
                (n.clone(), text)
            })
            .collect()
    }
}

/// Read a model. Search and replay share this reading.
fn draft(text: &str, left: &mut usize) -> Result<Option<(Problem, Statement)>> {
    if let Ok(p) = input::algebra(text.trim()) {
        if let Some(input::Space::Factored(g)) = &p.space {
            if let Some(mut s) = g.draft::<Poly>(&p, left)? {
                s.exclude(left)?;
                return Ok(Some((p, s)));
            }
        }
    }
    let p = input::parse(text)?;
    // Every unknown of a model is a real number.
    let real = p.real_coordinates || text.trim_start().starts_with("Model ");
    Ok(p.statement().filter(|_| real).map(|s| (p, s)))
}

/// Whether a question has such a reading, before any search. If so, whether
/// all of its unknowns are any real numbers. A sum of powers is answered at
/// once, which costs little, or it does not fit.
pub(in crate::goal) fn reads(text: &str, left: &mut usize) -> (Option<bool>, Option<Certificate>) {
    if !text.trim_start().starts_with("Model ") {
        return (None, None);
    }
    let all = (*left).min(READING) * GRAIN;
    let mut own = all;
    let short = |left: &mut usize| {
        let (_, s) = draft(text, left).ok()??;
        let ok = s.open.is_empty()
            || matches!(s.sides(left), Ok(Some(_)))
            || !s.equal.is_empty()
            || !s.least.is_empty()
            || !s.apart.is_empty();
        ok.then_some(s.exact.is_empty())
    };
    let read = long(text, &mut own);
    let real = match &read {
        Ok(Some((_, s))) => Some(s.exact.is_empty()),
        // Only the length of its products is in the way.
        Err(e) if e == SPENT => {
            let p = input::algebra(text.trim()).ok();
            p.and_then(|p| match &p.space {
                Some(input::Space::Factored(g)) => Some(g.real()),
                _ => None,
            })
        }
        _ => short(&mut own),
    };
    *left -= (all - own) / GRAIN;
    let found = read.ok().flatten().filter(|_| may(Rule::Powers));
    let found = found.and_then(|(p, s)| {
        metered(left, |left| {
            powers::answer(text, &p, &s, left).ok().flatten()
        })
    });
    (real, found)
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
            return crowded(text, left);
        }
        // Lean checks a direct proof, so a small question looks for one first.
        // Its share does not depend on a small budget, so the work that such a
        // proof reports finds it again.
        let mut again = true;
        if small(text) {
            let share = part(*left, 2).max(DEFAULT_BUDGET / 2 * GRAIN).min(*left);
            let mut own = share;
            let found = direct(text, partial, &mut own);
            *left -= share - own;
            if let Ok(Some(c)) = found {
                return Ok(Some(c));
            }
            again = share - own > share / 4;
        }
        type Method = fn(&str, &mut usize) -> Result<Option<Certificate>>;
        let special: [(Rule, Method); 2] =
            [(Rule::FewValues, alike_answer), (Rule::Rank, fitted_answer)];
        for (_, method) in special.into_iter().filter(|m| may(m.0)) {
            if let Ok(Some(c)) = lend(left, 2, |left| method(text, left)) {
                return Ok(Some(c));
            }
        }
        // Given rows may add up to the answer.
        if may(Rule::Rows) {
            if let Ok(Some((p, s, f))) = lend(left, 2, |left| added(text, left)) {
                if f.point.is_some() {
                    return Ok(certificate(text, &p, &s.lifted, f, None));
                }
                offer(text, &p, f, partial);
            }
        }
        if let Ok(Some(c)) = lend(left, 2, |left| crowded(text, left)) {
            return Ok(Some(c));
        }
        if again {
            direct(text, partial, left)
        } else {
            Ok(None)
        }
    })
}

/// Whether a question has so few unknowns that a direct proof is no great
/// effort.
pub(in crate::goal) fn small(text: &str) -> bool {
    input::algebra(text.trim()).is_ok_and(|p| p.vars.len() <= SMALL)
}

/// The best value of a linear program over the reals, which is always a sum
/// of rows.
pub(in crate::goal) fn program(text: &str, left: &mut usize) -> Result<Option<Certificate>> {
    if !may(Rule::Rows) {
        return Ok(None);
    }
    metered(left, |left| {
        let found = added(text, left)?.filter(|(_, _, f)| f.point.is_some());
        Ok(found.and_then(|(p, s, f)| certificate(text, &p, &s.lifted, f, None)))
    })
}

/// Check that a sum of powers is best at a point.
pub(super) fn check_powers(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    proof: &Balance,
    left: &mut usize,
) -> Result<Problem> {
    metered(left, |left| {
        powers::check(text, value, example, proof, left)
    })
}

/// A short search for a proof that Lean may check, by rows or by squares.
pub(in crate::goal) fn plain(text: &str, left: &mut usize) -> Result<Option<Certificate>> {
    metered(left, |left| {
        if may(Rule::Rows) {
            if let Ok(Some((p, s, f))) = lend(left, 2, |left| added(text, left)) {
                if f.point.is_some() {
                    return Ok(certificate(text, &p, &s.lifted, f, None));
                }
            }
        }
        direct(text, &mut None, left)
    })
}

/// Look for squares that add up to the distance from the best value, or
/// refute an impossible real model via a Positivstellensatz identity.
fn direct(
    text: &str,
    partial: &mut Option<PartialBound>,
    left: &mut usize,
) -> Result<Option<Certificate>> {
    let Some((p, mut s)) = draft(text, left)? else {
        return Ok(None);
    };
    if p.task == Goal::Impossible {
        let Some(divisors) = lend(left, 2, |left| s.divisors(left))? else {
            return Ok(None);
        };
        if let Some(mut proof) = s.farkas_only(left)? {
            proof.divisors = divisors;
            return Ok(Some(Certificate {
                projection: Some(Projection {
                    identity: vec![proof],
                    ..Projection::default()
                }),
                ..Certificate::direct(text, Answer::Empty)
            }));
        }
        if let Some((field, x)) = lend(left, 4, |left| s.witness(p.vars.len(), left))? {
            let values = s.example_map(&p, &field, &x);
            return Ok(Some(Certificate::direct(text, Answer::Witness { values })));
        }
        if let Some(mut proof) = lend(left, 2, |left| s.nullstellensatz(left))? {
            proof.divisors = divisors;
            return Ok(Some(Certificate {
                projection: Some(Projection {
                    identity: vec![proof],
                    ..Projection::default()
                }),
                ..Certificate::direct(text, Answer::Empty)
            }));
        }
        if !may(Rule::Refutation) {
            return Ok(None);
        }
        let Some(mut proof) = s.refute(left)? else {
            return Ok(None);
        };
        proof.divisors = divisors;
        return Ok(Some(Certificate {
            projection: Some(Projection {
                identity: vec![proof],
                ..Projection::default()
            }),
            ..Certificate::direct(text, Answer::Empty)
        }));
    }
    if !may(Rule::Squares) {
        return Ok(None);
    }
    let Some(divisors) = lend(left, 2, |left| s.divisors(left))? else {
        return Ok(None);
    };
    let fixed = p.task == Goal::Determine;
    let exact = std::mem::take(&mut s.exact);
    let mut found = if fixed {
        s.determine(left)?
    } else {
        s.solve(left)?
    };
    let mut other = None;
    if fixed && found.is_none() {
        (found, other) = s.between(left)?.unzip();
    }
    if let Some(f) = &mut found {
        f.proof.divisors = divisors;
        s.exact = exact;
        s.keep(f, left)?;
    }
    match found {
        Some(f) if f.point.is_none() => {
            offer(text, &p, f, partial);
            Ok(None)
        }
        Some(f) => Ok(certificate(text, &p, &s.lifted, f, other)),
        None => Ok(None),
    }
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
        let short = |left: &mut usize| -> Result<bool> {
            let Some((_, mut s)) = draft(text, left)?.filter(|x| x.0.task == task) else {
                return Ok(false);
            };
            let value = Poly::constant(value.clone());
            Ok(s.divides(&proof.divisors, left)?
                && s.proves(Field::default(), &value, proof, left)?)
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
    lifted: &[Lifted],
    f: solve::Found,
    other: Option<Squares>,
) -> Option<Certificate> {
    let x = f.point?;
    let value = f.field.write(&f.value.scaled(&sign(p.task)));
    let example = p
        .vars
        .iter()
        .enumerate()
        .map(|(i, n)| {
            let v = match lifted.iter().find(|l| l.var() == i) {
                Some(l) => l.format(&f.field, &x),
                None => f.field.write(&x[i]),
            };
            (n.clone(), v)
        })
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
        projection,
        ..Certificate::direct(text, answer)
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

fn added(
    text: &str,
    left: &mut usize,
) -> Result<Option<(Problem, Statement<wide::Wide>, solve::Found)>> {
    let Some((p, mut s)) = long(text, left)? else {
        return Ok(None);
    };
    if p.task == Goal::Impossible {
        return Ok(None);
    }
    let exact = std::mem::take(&mut s.exact);
    let Some(mut f) = s.added(left)? else {
        return Ok(None);
    };
    s.exact = exact;
    s.keep(&mut f, left)?;
    let fits = p.task != Goal::Determine || f.proof.squares.is_empty();
    Ok(fits.then_some((p, s, f)))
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
        let mut field = named([proof])?;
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
    let Some((problem, mut s)) = long(text, left)?.filter(|x| x.1.exact.is_empty()) else {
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
    let Some((mut crowd, chosen)) = read_crowd(s, chosen, left)? else {
        return Ok(None);
    };
    // Chosen elements are not read apart from their strict rows.
    if let Some(strict) = strict {
        if chosen.is_some() || !crowd.strict(strict) {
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
fn read_crowd(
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
    let value = (p.value * sign(q.problem.task)).to_string();
    let proof = BoundProof::Squares(Box::new(p.proof));
    Ok(Some(bound(text, value, p.example, p.points, proof)))
}

/// Prove that a known example of a question about alike points is best.
pub(in crate::goal) fn meets(
    text: &str,
    known: &BTreeMap<String, String>,
    left: &mut usize,
) -> Result<Option<Certificate>> {
    if !may(Rule::Crowd) {
        return Ok(None);
    }
    metered(left, |left| typical_answer(text, Some(known), left))
}

fn crowded(text: &str, left: &mut usize) -> Result<Option<Certificate>> {
    if !may(Rule::Crowd) {
        return Ok(None);
    }
    typical_answer(text, None, left)
}

fn typical_answer(
    text: &str,
    known: Option<&BTreeMap<String, String>>,
    left: &mut usize,
) -> Result<Option<Certificate>> {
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
            if let Some(c) = averages_answer(text, &plain, known, left)? {
                return Ok(Some(c));
            }
            continue;
        }
        if let Some(c) = averages_answer(text, &q, known, left)? {
            return Ok(Some(c));
        }
    }
    Ok(None)
}

/// The best value of an average over alike elements.
fn averages_answer(
    text: &str,
    q: &Many,
    known: Option<&BTreeMap<String, String>>,
    left: &mut usize,
) -> Result<Option<Certificate>> {
    let c = &q.crowd;
    let placed = match known {
        Some(x) => match c.known(x, left)? {
            Some(p) => Some(p),
            None => return Ok(None),
        },
        None => None,
    };
    let Some(k) = c.best(q.product.is_some(), placed, left)? else {
        return Ok(None);
    };
    let Some(value) = q.value(&k.value) else {
        return Ok(None);
    };
    let (example, hidden, points) = c.example(&k.placed);
    if !q.holds(&example, &points)? {
        return Ok(None);
    }
    let value = k.placed.field.write(&value);
    let proof = BoundProof::Squares(Box::new(Squares { hidden, ..k.proof }));
    Ok(Some(bound(text, value, example, points, proof)))
}

fn bound(
    text: &str,
    value: String,
    example: BTreeMap<String, String>,
    points: Vec<super::PointTable>,
    proof: BoundProof,
) -> Certificate {
    let answer = Answer::Bound {
        value,
        example,
        points,
        proof,
    };
    Certificate::direct(text, answer)
}

fn fit(text: &str, left: &mut usize) -> Result<Option<(Problem, rank::Fit)>> {
    let fits = |x: &(Problem, Statement<_>)| x.0.task != Goal::Determine && x.1.exact.is_empty();
    let Some((p, s)) = long(text, left)?.filter(fits) else {
        return Ok(None);
    };
    Ok(rank::Fit::read(&s, left)?.map(|fit| (p, fit)))
}

fn fitted_answer(text: &str, left: &mut usize) -> Result<Option<Certificate>> {
    let Some((p, fit)) = fit(text, left)? else {
        return Ok(None);
    };
    let mut field = Field::default();
    let Some((x, cut)) = fit.find(&mut field, left)? else {
        return Ok(None);
    };
    let Some(value) = fit.best(&field, &x, &cut, left)? else {
        return Ok(None);
    };
    let example = p.vars.iter().zip(&x);
    let example = example.map(|(n, x)| (n.clone(), field.write(x))).collect();
    let value = field.write(&value.scaled(&sign(p.task)));
    let cut = field.write(&cut);
    let proof = BoundProof::Rank { cut };
    Ok(Some(bound(text, value, example, vec![], proof)))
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
        let x = example_point(&p, example, &[], &mut field)?;
        let valid = fit.best(&field, &x, &cut, left)? == Some(value);
        valid.then_some(p).ok_or_else(|| BAD.into())
    })
}

type Alike = (Problem, Statement<wide::Wide>, levels::Levels);

fn alike(text: &str, left: &mut usize) -> Result<Option<Alike>> {
    let Some((p, s)) = long(text, left)?.filter(|x| x.0.task != Goal::Determine) else {
        return Ok(None);
    };
    if s.names.len() != p.vars.len() {
        return Ok(None);
    }
    let own = levels::Levels::read(s.clone(), left)?;
    Ok(own.map(|own| (p, s, own)))
}

fn alike_answer(text: &str, left: &mut usize) -> Result<Option<Certificate>> {
    let Some((p, s, own)) = alike(text, left)? else {
        return Ok(None);
    };
    let Some(levels::Best {
        value,
        field,
        point,
        cases,
    }) = own.best(left)?
    else {
        return Ok(None);
    };
    // A strict row can exclude the best point.
    if !s.attained(&field, &point, left)? || !own.proves(&field, &value, &cases, left)? {
        return Ok(None);
    }
    let example = p.vars.iter().zip(&point);
    let example = example.map(|(n, x)| (n.clone(), field.write(x))).collect();
    let value = field.write(&value.scaled(&sign(p.task)));
    let proof = BoundProof::Levels { cases };
    Ok(Some(bound(text, value, example, vec![], proof)))
}

/// List the cases with few different values again and check their bounds.
pub(super) fn check_levels(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    cases: &[CaseBound],
    left: &mut usize,
) -> Result<Problem> {
    metered(left, |left| {
        let (p, s, own) = alike(text, left)?.ok_or(BAD)?;
        let mut field = Field::default();
        let x = example_point(&p, example, &[], &mut field)?;
        let value = field.read(value)?.scaled(&sign(p.task));
        let valid = s.attained(&field, &x, left)?
            && field.value(&s.objective, &x, left)? == value
            && own.proves(&field, &value, cases, left)?;
        valid.then_some(p).ok_or_else(|| BAD.into())
    })
}

/// Expand a recorded proof and evaluate its example.
pub(super) fn check(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    points: &[super::PointTable],
    proofs: &[Squares],
    left: &mut usize,
) -> Result<Problem> {
    metered(left, |left| {
        inspect(text, value, example, points, proofs, left)
    })
}

fn inspect(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    points: &[super::PointTable],
    proofs: &[Squares],
    left: &mut usize,
) -> Result<Problem> {
    let (proof, other) = proofs.split_first().ok_or(BAD)?;
    if let Some(a) = &proof.averages {
        // As the search reads it: apart from the rows that fix one unknown,
        // then with them.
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
}

/// Replay a Positivstellensatz refutation of an impossible real model.
pub(super) fn check_refutation(text: &str, proof: &Squares, left: &mut usize) -> Result<Problem> {
    metered(left, |left| {
        if !proof.hidden.is_empty() || proof.averages.is_some() {
            return Err(BAD.into());
        }
        let (p, mut s) = draft(text, left)?.ok_or(BAD)?;
        let valid = p.task == Goal::Impossible
            && s.divides(&proof.divisors, left)?
            && s.proves(Field::default(), &Poly::constant(Q::one()), proof, left)?;
        valid.then_some(p).ok_or_else(|| BAD.into())
    })
}

/// Replay a feasible point witness for an impossible real/algebraic model.
pub(super) fn check_witness(
    text: &str,
    values: &BTreeMap<String, String>,
    left: &mut usize,
) -> Result<Problem> {
    metered(left, |left| {
        let (p, s) = draft(text, left)?.ok_or(BAD)?;
        if p.task != Goal::Impossible || values.len() != p.vars.len() {
            return Err(BAD.into());
        }
        let mut field = Field::default();
        let mut x = vec![Poly::default(); s.names.len()];
        for (i, n) in p.vars.iter().enumerate() {
            let text = values.get(n).ok_or(BAD)?;
            if let Some(l) = s.lifted.iter().find(|l| l.var() == i) {
                match l {
                    Lifted::Trig { sin, cos, .. } => {
                        if text.trim() == "0" {
                            x[*sin] = Poly::default();
                            x[*cos] = Poly::constant(Q::one());
                        } else if let Some(inner) = text
                            .trim()
                            .strip_prefix("atan2(")
                            .and_then(|s| s.strip_suffix(')'))
                        {
                            let parts = split_top_level(inner);
                            if parts.len() != 2 {
                                return Err(BAD.into());
                            }
                            x[*sin] = field.read(parts[0].trim())?;
                            x[*cos] = field.read(parts[1].trim())?;
                        } else {
                            return Err(BAD.into());
                        }
                    }
                    Lifted::Exp { exp, .. } => {
                        if text.trim() == "0" {
                            x[*exp] = Poly::constant(Q::one());
                        } else if let Some(inner) = text
                            .trim()
                            .strip_prefix("ln(")
                            .and_then(|s| s.strip_suffix(')'))
                        {
                            x[*exp] = field.read(inner.trim())?;
                        } else {
                            return Err(BAD.into());
                        }
                    }
                }
            } else {
                let q: Q = text.parse().map_err(|_| BAD)?;
                x[i] = Poly::constant(q);
            }
        }
        s.complete(&field, &mut x, left)?;
        s.attained(&field, &x, left)?
            .then_some(p)
            .ok_or_else(|| BAD.into())
    })
}

fn check_short(
    text: &str,
    value: &str,
    example: &BTreeMap<String, String>,
    proofs: &[Squares],
    left: &mut usize,
) -> Result<Problem> {
    let (p, mut s) = draft(text, left)?.ok_or(BAD)?;
    let (proof, other) = proofs.split_first().ok_or(BAD)?;
    let mut field = named(proofs)?;
    let x = example_point_lifted(&p, &s.lifted, example, &proof.hidden, &mut field)?;
    let value = field.read(value)?.scaled(&sign(p.task));
    // An identity without squares bounds the expression on both sides.
    let enough = match other {
        [] => p.task != Goal::Determine || proof.squares.is_empty(),
        [_] => p.task == Goal::Determine,
        _ => false,
    };
    let mut valid = enough
        && x.len() == s.names.len()
        && s.divides(&proof.divisors, left)?
        && s.attained(&field, &x, left)?
        && field.value(&s.objective, &x, left)? == value
        && s.proves(field.clone(), &value, proof, left)?;
    if let (true, [other]) = (valid, other) {
        // The first proof holds the divisors.
        if !other.divisors.is_empty() {
            return Err(BAD.into());
        }
        s.objective = s.objective.scaled(&-Q::one());
        valid = s.proves(field, &value.scaled(&-Q::one()), other, left)?;
    }
    valid.then_some(p).ok_or_else(|| BAD.into())
}

/// The roots that some proofs name, in this order. They come before those of
/// a value or an example, which would else be products of these.
fn named<'a>(proofs: impl IntoIterator<Item = &'a Squares>) -> Result<Field> {
    let mut field = Field::default();
    for step in proofs.into_iter().flat_map(|p| &p.steps) {
        if let Step::Root { number } = step {
            field.read(number)?;
        }
    }
    Ok(field)
}

/// The values of all unknowns, the hidden ones last.
fn example_point(
    p: &Problem,
    example: &BTreeMap<String, String>,
    hidden: &[String],
    field: &mut Field,
) -> Result<Vec<Poly>> {
    example_point_lifted(p, &[], example, hidden, field)
}

fn example_point_lifted(
    p: &Problem,
    lifted: &[Lifted],
    example: &BTreeMap<String, String>,
    hidden: &[String],
    field: &mut Field,
) -> Result<Vec<Poly>> {
    if example.len() != p.vars.len() {
        return Err(BAD.into());
    }
    if lifted.is_empty() {
        let named = p.vars.iter().map(|n| example.get(n));
        return named
            .chain(hidden.iter().map(Some))
            .map(|v| field.read(v.ok_or(BAD)?))
            .collect();
    }
    let mut x = vec![Poly::default(); p.vars.len() + hidden.len()];
    for (k, v) in hidden.iter().enumerate() {
        x[p.vars.len() + k] = field.read(v)?;
    }
    for (i, n) in p.vars.iter().enumerate() {
        let text = example.get(n).ok_or(BAD)?;
        if let Some(l) = lifted.iter().find(|l| l.var() == i) {
            if !l.check(text, field, &x)? {
                return Err(BAD.into());
            }
            x[i] = Poly::default();
        } else {
            x[i] = field.read(text)?;
        }
    }
    Ok(x)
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
    let x = example_point_lifted(&p, &s.lifted, example, &proof.hidden, &mut field)?;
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
    /// Bounds that keep divisors from zero, for those that need one.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub divisors: Vec<Divisor>,
    /// If present, the identity speaks of typical pairs of alike elements and
    /// holds on average over all of them.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub averages: Option<Averages>,
}

impl<P: Terms> Statement<P> {
    /// Whether a point meets every row.
    pub fn attained(&self, field: &Field, x: &[Poly], left: &mut usize) -> Result<bool> {
        Ok(self.meets(field, x, left)? == Some(true))
    }

    /// Leave out the point of an answer for all real numbers if it is not one
    /// of the question. The nearest whole numbers may do as well.
    fn keep(&self, f: &mut solve::Found, left: &mut usize) -> Result<()> {
        let Some(x) = f.point.take_if(|_| !self.exact.is_empty()) else {
            return Ok(());
        };
        let mut near = x.clone();
        for (i, _) in self.exact.iter().filter(|e| e.1) {
            if let Some(v) = Int::from_f64(f.field.float(&x[*i]).round()) {
                near[*i] = Poly::constant(Q::from_integer(v));
            }
        }
        self.complete(&f.field, &mut near, left)?;
        for x in [x, near] {
            if self.attained(&f.field, &x, left)?
                && f.field.value(&self.objective, &x, left)? == f.value
            {
                f.point = Some(x);
                break;
            }
        }
        Ok(())
    }

    /// Give the unknowns that stand for inverses or square roots the values
    /// that their rows demand.
    fn complete(&self, field: &Field, x: &mut [Poly], left: &mut usize) -> Result<()> {
        for i in (0..x.len()).filter(|i| self.names[*i].starts_with('~')) {
            if self.lifted.iter().any(|l| match *l {
                Lifted::Trig { sin, cos, .. } => i == sin || i == cos,
                Lifted::Exp { exp, .. } => i == exp,
            }) {
                continue;
            }
            let last = |p: &&P| p.terms().flat_map(|t| t.0).map(|u| u.0).max() == Some(i);
            let Some(row) = self.equal.iter().find(last) else {
                continue;
            };
            let max_deg = row
                .terms()
                .flat_map(|(m, _)| m)
                .filter(|(u, _)| *u == i)
                .map(|(_, k)| k)
                .max()
                .unwrap_or(0);
            if max_deg == 1 {
                x[i] = Poly::default();
                let none = field.value(row, x, left)?;
                x[i] = Poly::constant(Q::one());
                let by = none.minus(&field.value(row, x, left)?);
                if let Some(by) = rational(&by).filter(|q| !q.is_zero()) {
                    x[i] = none.scaled(&by.recip());
                }
            } else if max_deg == 2 {
                x[i] = Poly::default();
                let c0 = field.value(row, x, left)?;
                x[i] = Poly::constant(Q::one());
                let c1 = field.value(row, x, left)?;
                x[i] = Poly::constant(-Q::one());
                let cm1 = field.value(row, x, left)?;
                // Pure quadratic `a * u^2 + c0 = 0` when `c1 == cm1`.
                if c1 == cm1 {
                    let a = c1.minus(&c0);
                    if let (Some(a), Some(c0)) = (rational(&a), rational(&c0)) {
                        if !a.is_zero() {
                            let rad = -c0 / a;
                            if !rad.is_negative() {
                                let r = Q::new(rad.numer().sqrt(), rad.denom().sqrt());
                                if &r * &r == rad {
                                    x[i] = Poly::constant(r);
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether a point meets every row. It is `Some(false)` if it only lies on
    /// the edge that a strict row excludes, or is not made of whole numbers or
    /// fractions where it has to be.
    fn meets(&self, field: &Field, x: &[Poly], left: &mut usize) -> Result<Option<bool>> {
        let mut inside = true;
        for p in &self.equal {
            if !field.value(p, x, left)?.is_zero() {
                return Ok(None);
            }
        }
        for (p, strict) in self.least.iter().zip(&self.strict) {
            match field.sign(&field.value(p, x, left)?) {
                Some(Ordering::Greater) => {}
                Some(Ordering::Equal) => inside &= !strict,
                _ => return Ok(None),
            }
        }
        for p in &self.apart {
            match field.sign(&field.value(p, x, left)?) {
                None => return Ok(None),
                Some(sign) => inside &= sign.is_ne(),
            }
        }
        for (i, whole) in &self.exact {
            inside &= rational(&x[*i]).is_some_and(|q| !whole || q.is_integer());
        }
        Ok(Some(inside))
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
        if !self.open.is_empty() {
            return Ok(false);
        }
        let mut stage = Stage::new(self.clone(), field);
        for step in &proof.steps {
            stage.apply(step.clone(), left)?;
        }
        let Some(level) = stage.level(&stage.value(value, left)?) else {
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
    let n = basis.len();
    let two = Q::from_integer(Int::from(2));
    let mut sum = Poly::default();
    for i in 0..n {
        let b = &basis[i];
        let mut r = Poly::default();
        // Exploit Gram symmetry: diagonal once, off-diagonal upper triangle doubled.
        let diag = &gram[i][i];
        if !diag.is_zero() {
            spend(left, price(b.0.values(), diag.0.values()))?;
            diag.0.iter().for_each(|(m, q)| r.shifted(b, *m, q));
            bounded(r.0.len())?;
        }
        for j in (i + 1)..n {
            let q = &gram[i][j];
            if q.is_zero() {
                continue;
            }
            let c = &basis[j];
            spend(left, price(c.0.values(), q.0.values()))?;
            q.0.iter()
                .for_each(|(m, coeff)| r.shifted(c, *m, &(coeff * &two)));
            bounded(r.0.len())?;
        }
        if !r.is_zero() {
            sum.combine(&b.product(&r, left)?, &Q::one());
            bounded(sum.0.len())?;
        }
    }
    Ok(sum)
}

/// Decide exactly whether a symmetric matrix is positive semidefinite.
pub(in crate::goal) fn semidefinite(a: &[Vec<Q>], left: &mut usize) -> Result<bool> {
    spend(left, a.len().saturating_pow(3))?;
    glance(a).map_or_else(|| eliminated(a, left), Ok)
}

// The same from rounded numbers, if they decide it.
fn glance(a: &[Vec<Q>]) -> Option<bool> {
    const BITS: i32 = 40;
    let n = a.len();
    let size: Vec<f64> = (0..n).map(|i| polynomial::float(&a[i][i])).collect();
    if size.iter().any(|&d| !(d > 1e-280 && d < 1e280)) {
        return None;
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
            let v = num_traits::ToPrimitive::to_i128(&v.floor().to_integer())?;
            if v.abs() > 1 << 100 {
                return None;
            }
            exact[i][j] = v;
            exact[j][i] = v;
        }
    }
    let one = f64::from(BITS).exp2();
    let near: Vec<f64> = (0..n * n)
        .map(|k| exact[k / n][k % n] as f64 / one / one)
        .collect();
    // Subtract the product of a rounded triangular factor with itself. What
    // is left is positive if every diagonal entry outweighs the rest of its
    // row.
    'margin: for margin in [1e-3, 1e-5, 1e-7, 1e-9, 1e-11] {
        let mut less = near.clone();
        (0..n).for_each(|i| less[i * n + i] -= margin);
        let Some(l) = numeric::cholesky(&less, n) else {
            continue;
        };
        if !l.iter().all(|v| v.is_finite() && v.abs() <= 4.0) {
            continue;
        }
        let l: Vec<i128> = l.iter().map(|v| (v * one).round() as i128).collect();
        for i in 0..n {
            let mut spare = 0i128;
            for j in 0..n {
                let k = i.min(j) + 1;
                let Some(sum) = (0..k).try_fold(0i128, |acc, k| {
                    l[i * n + k]
                        .checked_mul(l[j * n + k])
                        .and_then(|p| acc.checked_add(p))
                }) else {
                    continue 'margin;
                };
                let Some(rest) = exact[i][j].checked_sub(sum) else {
                    continue 'margin;
                };
                // Every entry was rounded down by less than one.
                let delta = if i == j {
                    Some(rest)
                } else {
                    rest.checked_abs()
                        .and_then(i128::checked_neg)
                        .and_then(|v| v.checked_sub(1))
                };
                let Some(next) = delta.and_then(|d| spare.checked_add(d)) else {
                    continue 'margin;
                };
                spare = next;
            }
            if spare < 0 {
                continue 'margin;
            }
        }
        return Some(true);
    }
    // One direction in which it is negative refutes it.
    let (low, v) = numeric::spectrum(&near, n).into_iter().next()?;
    let v: Vec<Int> = v.iter().map(|v| ((v * one) as i64).into()).collect();
    let mut top = Int::zero();
    for i in 0..n {
        for j in 0..n {
            let w = &v[i] * &v[j];
            top += &w * exact[i][j] + if w.is_positive() { w } else { Int::zero() };
        }
    }
    (low < 0.0 && top.is_negative()).then_some(false)
}

/// Bareiss (1968) fraction-free exact symmetric PSD test over `Z` after clearing
/// the common denominator once (eliminates rational GCD & denominator swell on
/// rank-deficient PSD Gram matrices).
fn eliminated(a: &[Vec<Q>], left: &mut usize) -> Result<bool> {
    use num_integer::Integer;
    let n = a.len();
    if n == 0 {
        return Ok(true);
    }
    let mut scale = Int::one();
    for row in a {
        for v in row {
            if !v.denom().is_one() {
                scale = scale.lcm(v.denom());
            }
        }
    }
    let mut m: Vec<Vec<Int>> = a
        .iter()
        .map(|row| {
            row.iter()
                .map(|v| {
                    if scale.is_one() {
                        v.numer().clone()
                    } else {
                        v.numer() * (&scale / v.denom())
                    }
                })
                .collect()
        })
        .collect();
    let mut prev = Int::one();
    for k in 0..n {
        if m[k][k].is_negative()
            || (m[k][k].is_zero() && m[k][k + 1..].iter().any(|v| !v.is_zero()))
        {
            return Ok(false);
        }
        if m[k][k].is_zero() {
            continue;
        }
        let diag = m[k][k].clone();
        let top_words = (diag.bits() as usize / 64) + 1;
        for i in (k + 1)..n {
            let pivot_col = m[i][k].clone();
            let col_words = (pivot_col.bits() as usize / 64) + 1;
            spend(left, (n - k) * top_words.max(col_words))?;
            for j in i..n {
                let mut val = &diag * &m[i][j];
                if !pivot_col.is_zero() && !m[k][j].is_zero() {
                    val -= &pivot_col * &m[k][j];
                }
                let next = if prev.is_one() { val } else { val / &prev };
                m[i][j] = next.clone();
                m[j][i] = next;
            }
            m[i][k] = Int::zero();
            m[k][i] = Int::zero();
        }
        prev = diag;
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
            draft(&text, &mut { 1 << 24 })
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
    fn the_bound_of_the_lowest_degree_is_a_floor() {
        // 28 lines in 7 dimensions, 5 points in 4 and 6 in 3: the relative
        // bound, the simplex and the axes.
        let sphere = |n: usize, d: usize, rest: &str| {
            format!("Model points v[{n}] in {d}; all i: norm2(v(i))=1; {rest}")
        };
        let lines = "all i<j: dot(v(i),v(j))^2<1; minimum max(i<j: dot(v(i),v(j))^2)";
        let points = "all i<j: dot(v(i),v(j))<1; minimum max(i<j: dot(v(i),v(j)))";
        for (text, floor) in [
            (sphere(28, 7, lines), 1.0 / 9.0),
            (sphere(5, 4, points), -0.25),
            (sphere(6, 3, points), 0.0),
        ] {
            let left = &mut (1 << 24);
            let q = many(&text, true, false, left).unwrap().unwrap();
            let plain = q.crowd.sizes(&mut point::Dice::new(1), left).unwrap();
            let found = q.crowd.floor(2, &plain, left).unwrap().unwrap();
            assert!((found - floor).abs() < 1e-6, "{text}: {found}");
        }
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
        assert_eq!(glance(&matrix(&[&[2, 1], &[1, 2]])), Some(true));
        assert_eq!(glance(&matrix(&[&[1, 2], &[2, 1]])), Some(false));
        assert_eq!(glance(&matrix(&[&[1, 1], &[1, 1]])), None);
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
