//! One method for finite questions: how many choices meet every condition,
//! what a weight adds up to over them, or what the cheapest one costs.
//! 1. Remove impossible values and conditions that always hold.
//! 2. Split what is left into parts that share no condition.
//! 3. Remember each part by its shape, whatever its labels are.
use super::{Answer, BoundDirection, ResourceUsage};
use crate::{
    goal::rules::{may, Rule},
    Int, Nat, Result,
};
use bound::Floor;
use line::Track;
use num_integer::Integer;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::{cell::Cell, rc::Rc, sync::Arc};

#[path = "goal_parts_blocks.rs"]
mod blocks;
#[path = "goal_parts_bound.rs"]
mod bound;
#[path = "goal_parts_det.rs"]
mod det;
#[path = "goal_parts_form.rs"]
mod form;
#[path = "goal_parts_line.rs"]
mod line;
#[path = "goal_parts_links.rs"]
mod links;
#[path = "goal_parts_map.rs"]
mod map;
#[path = "goal_parts_name.rs"]
mod name;
#[path = "goal_parts_order.rs"]
mod order;
#[path = "goal_parts_plan.rs"]
mod plan;
use map::Map;
#[path = "goal_parts_setup.rs"]
mod setup;
#[path = "goal_parts_share.rs"]
mod share;
#[path = "goal_parts_spare.rs"]
mod spare;
#[path = "goal_parts_thin.rs"]
mod thin;
pub(super) use det::{reach, value};
pub(super) use form::{Form, Look, Step};
pub(super) use links::{Link, Links};
pub(super) use setup::{BigTerm, Factor, Question, BASE};

/// A set of positions in the value list of one unknown.
pub(super) type Mask = u128;
/// What each position is worth in one condition, put in order so that the ends
/// and the numbers between two bounds are found without reading all of it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct List {
    worth: Arc<[i64]>,
    order: Order,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Order {
    Rises,
    Falls,
    /// Too few numbers to be worth it.
    Few,
    /// Each number once, with all positions up to it.
    Upto(Arc<[(i64, Mask)]>),
}
impl From<&[i64]> for List {
    fn from(worth: &[i64]) -> Self {
        let order = if worth.is_sorted() {
            Order::Rises
        } else if worth.is_sorted_by(|x, y| x >= y) {
            Order::Falls
        } else if worth.len() <= 8 {
            Order::Few
        } else {
            let mut all: Vec<(i64, Mask)> =
                (worth.iter().zip(0..)).map(|(&x, i)| (x, 1 << i)).collect();
            all.sort_unstable();
            let mut upto = 0;
            for e in &mut all {
                upto |= e.1;
                e.1 = upto;
            }
            // The last of equal numbers has the positions of all of them.
            all.reverse();
            all.dedup_by_key(|e| e.0);
            all.reverse();
            Order::Upto(all.into())
        };
        let worth = worth.into();
        Self { worth, order }
    }
}
impl From<Vec<i64>> for List {
    fn from(worth: Vec<i64>) -> Self {
        worth[..].into()
    }
}
impl FromIterator<i64> for List {
    fn from_iter<I: IntoIterator<Item = i64>>(worth: I) -> Self {
        Vec::from_iter(worth).into()
    }
}
impl std::ops::Deref for List {
    type Target = [i64];
    fn deref(&self) -> &[i64] {
        &self.worth
    }
}
impl List {
    /// The least and the greatest number at these positions.
    #[inline]
    fn ends(&self, m: Mask) -> (i64, i64) {
        if m == 0 {
            return (i64::MAX, i64::MIN);
        }
        let last = 127 - m.leading_zeros() as usize;
        match &self.order {
            Order::Rises => (self[first(m)], self[last]),
            Order::Falls => (self[last], self[first(m)]),
            Order::Few => bits(m).fold((i64::MAX, i64::MIN), |(a, b), i| {
                (a.min(self[i]), b.max(self[i]))
            }),
            Order::Upto(all) => {
                let low = all.partition_point(|e| e.1 & m == 0);
                let high = all.partition_point(|e| m & !e.1 != 0);
                (all[low].0, all[high].0)
            }
        }
    }
    /// Those of these positions with a number up to `x`, or below it.
    #[inline]
    fn upto(&self, m: Mask, x: i64, below: bool) -> Mask {
        let good = |y: i64| y < x || !below && y == x;
        let start = |k: usize| if k > 127 { !0 } else { (1 << k) - 1 };
        match &self.order {
            Order::Rises => m & start(self.partition_point(|&y| good(y))),
            Order::Falls => m & !start(self.partition_point(|&y| !good(y))),
            Order::Few => bits(m).fold(0, |s, i| s | Mask::from(good(self[i])) << i),
            Order::Upto(all) => match all.partition_point(|e| good(e.0)) {
                0 => 0,
                k => m & all[k - 1].1,
            },
        }
    }
}
/// Every number met on the way stays below this, so sums cannot overflow.
pub(super) const BOUND: i64 = 1 << 52;
/// Is it below? The least number of all has no absolute value.
pub(super) fn small(n: i64) -> bool {
    n.unsigned_abs() < BOUND as u64
}
/// The first turn of a way to go on.
const SLICE: usize = 1 << 12;
/// So far into the first one a short look along a line is worth it.
const LOOK: usize = 1 << 8;
/// So many bytes a part that is remembered takes besides its name.
const KEPT: usize = 96;
/// More choices than this are not listed to find the sums they have.
const MEET: i64 = 1 << 20;
/// So often the prices of conditions are improved.
const ROUNDS: usize = 24;
const EXHAUSTED: &str = "budget exhausted";
/// Not an error: the next rule of choice takes over.
const TURN: &str = "turn";
pub(super) const BAD_PLAN: &str = "invalid finite replay plan";
const MAX_FINITE_STEPS: usize = 4096;
const MAX_FINITE_PARTS: usize = 4096;
const MAX_FINITE_ORDER_VARS: usize = 65_536;

/// Recorded strategy decisions that guide native replay of a finite search
/// without repeating exploratory turns, ordering searches, cap raising, or
/// optimizer witness reconstruction.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FinitePlan {
    pub steps: Vec<FiniteStep>,
}

/// One strategy decision in a finite search replay plan.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "way", rename_all = "snake_case", deny_unknown_fields)]
pub enum FiniteStep {
    /// Constraint propagation alone settled the search state.
    Direct,
    /// Case splitting with canonical component memoization.
    Cases,
    /// Symmetry-based share bounding followed by case splitting.
    Share,
    /// Component-wise dynamic programming along recorded orders or blocks.
    Line {
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        parts: Vec<LinePart>,
    },
    /// Choice between whole-target totals and factored product sums.
    Added { apart: bool },
}

/// How one connected component is solved along a line.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum LinePart {
    /// Variable elimination order by internal variable index.
    Order { vars: Vec<u32> },
    /// Label-symmetry block decomposition with its cut search cap.
    Blocks { cap: usize },
}

/// Cursor over a validated `FinitePlan` during native certificate replay.
#[derive(Debug)]
pub(in crate::goal) struct FiniteReplay {
    steps: Vec<FiniteStep>,
    next: usize,
    answer: Answer,
}

impl FiniteReplay {
    pub(in crate::goal) fn new(plan: &FinitePlan, answer: &Answer) -> Result<Self> {
        if plan.steps.is_empty() || plan.steps.len() > MAX_FINITE_STEPS {
            return Err(BAD_PLAN.into());
        }
        let (mut total_parts, mut total_vars) = (0usize, 0usize);
        for step in &plan.steps {
            if let FiniteStep::Line { parts } = step {
                total_parts = total_parts.saturating_add(parts.len());
                if total_parts > MAX_FINITE_PARTS {
                    return Err(BAD_PLAN.into());
                }
                for part in parts {
                    if let LinePart::Order { vars } = part {
                        if vars.is_empty() {
                            return Err(BAD_PLAN.into());
                        }
                        total_vars = total_vars.saturating_add(vars.len());
                        if total_vars > MAX_FINITE_ORDER_VARS {
                            return Err(BAD_PLAN.into());
                        }
                    }
                }
            }
        }
        Ok(Self {
            steps: plan.steps.clone(),
            next: 0,
            answer: answer.clone(),
        })
    }

    pub(in crate::goal) fn take(&mut self) -> Result<FiniteStep> {
        let step = self.steps.get(self.next).ok_or(BAD_PLAN)?.clone();
        self.next += 1;
        Ok(step)
    }

    pub(in crate::goal) fn answer(&self) -> &Answer {
        &self.answer
    }

    pub(in crate::goal) fn finish(&self) -> Result<()> {
        if self.next == self.steps.len() {
            Ok(())
        } else {
            Err(BAD_PLAN.into())
        }
    }
}

/// The positions in a mask, taken from one half of it after the other.
struct Bits(u64, u64);
impl Iterator for Bits {
    type Item = usize;
    #[inline]
    fn next(&mut self) -> Option<usize> {
        if self.0 != 0 {
            let i = self.0.trailing_zeros() as usize;
            self.0 &= self.0 - 1;
            Some(i)
        } else if self.1 != 0 {
            let i = self.1.trailing_zeros() as usize;
            self.1 &= self.1 - 1;
            Some(64 + i)
        } else {
            None
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = (self.0.count_ones() + self.1.count_ones()) as usize;
        (n, Some(n))
    }
}
fn bits(m: Mask) -> Bits {
    Bits(m as u64, (m >> 64) as u64)
}
fn single(m: Mask) -> bool {
    m & m.wrapping_sub(1) == 0
}
fn first(m: Mask) -> usize {
    m.trailing_zeros() as usize
}
fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}

/// How separate choices add up and separate parts multiply.
pub(super) trait Weight: Clone + Eq + Sized {
    /// Look only for something cheaper than what is known.
    const LEAST: bool = false;
    /// True for minimization weights (`Cost` and `BigCost`) where multiplicity
    /// of zero-cost intermediate witnesses does not affect the optimal value.
    const IS_OPT: bool = false;
    /// The target matters.
    const PRICED: bool = true;
    fn unit() -> Self;
    fn none() -> Self;
    fn is_none(&self) -> bool;
    fn add(&mut self, other: &Self);
    fn times(&self, other: &Self) -> Self;
    /// So many separate choices that all weigh the same.
    fn repeat(&self, n: u32) -> Self;
    /// The weight of a choice worth this much in the target.
    fn worth(x: i64) -> Self;
    /// Take out what all the weights of one unknown have in common.
    fn level(xs: &mut [Self]) -> Self;
    fn words(&self, out: &mut Vec<u64>);
    fn cost(&self) -> Option<i64> {
        None
    }
    fn big_cost(&self) -> Option<&Int> {
        None
    }
}

impl Weight for Nat {
    const PRICED: bool = false;
    fn unit() -> Self {
        One::one()
    }
    fn none() -> Self {
        Zero::zero()
    }
    fn is_none(&self) -> bool {
        self.is_zero()
    }
    fn add(&mut self, other: &Self) {
        *self += other;
    }
    fn times(&self, other: &Self) -> Self {
        if other.is_one() {
            self.clone()
        } else {
            self * other
        }
    }
    fn repeat(&self, n: u32) -> Self {
        self * n
    }
    fn worth(_: i64) -> Self {
        One::one()
    }
    fn level(xs: &mut [Self]) -> Self {
        let mut g = xs[0].clone();
        for x in xs[1..].iter() {
            if g.is_one() {
                return g;
            }
            if *x != g {
                g = g.gcd(x);
            }
        }
        if !g.is_one() {
            xs.iter_mut().for_each(|x| *x /= &g);
        }
        g
    }
    fn words(&self, out: &mut Vec<u64>) {
        out.extend(self.iter_u64_digits());
    }
}

/// How many choices there are and what they add up to.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Total(pub Nat, pub Int);
impl Weight for Total {
    fn unit() -> Self {
        Self(One::one(), Zero::zero())
    }
    fn none() -> Self {
        Self(Zero::zero(), Zero::zero())
    }
    fn is_none(&self) -> bool {
        self.0.is_zero()
    }
    fn add(&mut self, other: &Self) {
        self.0 += &other.0;
        self.1 += &other.1;
    }
    fn times(&self, other: &Self) -> Self {
        let (n, m) = (Int::from(self.0.clone()), Int::from(other.0.clone()));
        Self(&self.0 * &other.0, &self.1 * m + &other.1 * n)
    }
    fn repeat(&self, n: u32) -> Self {
        Self(&self.0 * n, &self.1 * n)
    }
    fn worth(x: i64) -> Self {
        Self(One::one(), x.into())
    }
    fn level(xs: &mut [Self]) -> Self {
        let whole = |x: &Self| Int::from(x.0.clone());
        let shift = xs.iter().map(|x| x.1.div_floor(&whole(x))).min().unwrap();
        for x in xs.iter_mut() {
            x.1 -= &shift * whole(x);
        }
        let mut g = Nat::zero();
        for x in xs.iter() {
            g = g.gcd(&x.0).gcd(x.1.magnitude());
        }
        if !g.is_one() {
            for x in xs.iter_mut() {
                x.0 /= &g;
                x.1 /= Int::from(g.clone());
            }
        }
        let sum = shift * Int::from(g.clone());
        Self(g, sum)
    }
    fn words(&self, out: &mut Vec<u64>) {
        let digits = self.0.iter_u64_digits();
        out.push(digits.len() as u64 * 2 + u64::from(self.1 < Int::zero()));
        out.extend(digits);
        out.extend(self.1.iter_u64_digits());
    }
}

/// What all choices are worth together, if each is worth the product of its
/// weights.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Product(pub Int);
impl Weight for Product {
    const PRICED: bool = false;
    fn unit() -> Self {
        Self(One::one())
    }
    fn none() -> Self {
        Self(Zero::zero())
    }
    fn is_none(&self) -> bool {
        self.0.is_zero()
    }
    fn add(&mut self, other: &Self) {
        self.0 += &other.0;
    }
    fn times(&self, other: &Self) -> Self {
        Self(&self.0 * &other.0)
    }
    fn repeat(&self, n: u32) -> Self {
        Self(&self.0 * n)
    }
    fn worth(x: i64) -> Self {
        Self(x.into())
    }
    fn level(xs: &mut [Self]) -> Self {
        let mut g = xs.iter().fold(Int::zero(), |g, x| g.gcd(&x.0));
        if xs
            .iter()
            .find(|x| !x.is_none())
            .is_some_and(|x| x.0 < Int::zero())
        {
            g = -g;
        }
        for x in xs.iter_mut() {
            *x = if g.is_zero() {
                Self::unit()
            } else {
                Self(&x.0 / &g)
            };
        }
        Self(g)
    }
    fn words(&self, out: &mut Vec<u64>) {
        out.push(u64::from(self.0 < Int::zero()));
        out.extend(self.0.iter_u64_digits());
    }
}

/// Canonical vector semiring for computing multiple product-sums in a single
/// traversal of the decomposed finite solver (avoids `T` separate solves).
/// Invariant: `Vec(v)` is non-empty and never has all entries equal (constant
/// vectors collapse canonically to `Scalar(c)`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) enum ProductVec {
    Scalar(Int),
    Vec(Vec<Int>),
}

impl ProductVec {
    pub(super) fn from_vec(v: Vec<Int>) -> Self {
        if v.is_empty() {
            return Self::Scalar(Int::zero());
        }
        if v.windows(2).all(|w| w[0] == w[1]) {
            Self::Scalar(v.into_iter().next().unwrap())
        } else {
            Self::Vec(v)
        }
    }

    pub(super) fn into_vec(self, len: usize) -> Vec<Int> {
        match self {
            Self::Scalar(c) => vec![c; len],
            Self::Vec(v) => v,
        }
    }
}

impl Weight for ProductVec {
    const PRICED: bool = false;
    fn unit() -> Self {
        Self::Scalar(One::one())
    }
    fn none() -> Self {
        Self::Scalar(Zero::zero())
    }
    fn is_none(&self) -> bool {
        match self {
            Self::Scalar(c) => c.is_zero(),
            Self::Vec(_) => false,
        }
    }
    fn add(&mut self, other: &Self) {
        match (self, other) {
            (Self::Scalar(a), Self::Scalar(b)) => *a += b,
            (this @ Self::Scalar(_), Self::Vec(b)) => {
                let Self::Scalar(a) = this else {
                    unreachable!()
                };
                if a.is_zero() {
                    *this = Self::Vec(b.clone());
                } else {
                    let v: Vec<Int> = b.iter().map(|x| &*a + x).collect();
                    *this = Self::from_vec(v);
                }
            }
            (this @ Self::Vec(_), Self::Scalar(b)) => {
                if !b.is_zero() {
                    let Self::Vec(a) = this else { unreachable!() };
                    for x in a.iter_mut() {
                        *x += b;
                    }
                    if a.windows(2).all(|w| w[0] == w[1]) {
                        *this = Self::Scalar(a[0].clone());
                    }
                }
            }
            (this @ Self::Vec(_), Self::Vec(b)) => {
                let Self::Vec(a) = this else { unreachable!() };
                for (x, y) in a.iter_mut().zip(b) {
                    *x += y;
                }
                if a.windows(2).all(|w| w[0] == w[1]) {
                    *this = Self::Scalar(a[0].clone());
                }
            }
        }
    }
    fn times(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Scalar(a), Self::Scalar(b)) => Self::Scalar(a * b),
            (Self::Scalar(a), Self::Vec(b)) | (Self::Vec(b), Self::Scalar(a)) => {
                if a.is_zero() {
                    Self::Scalar(Int::zero())
                } else if a.is_one() {
                    Self::Vec(b.clone())
                } else {
                    Self::from_vec(b.iter().map(|x| x * a).collect())
                }
            }
            (Self::Vec(a), Self::Vec(b)) => {
                Self::from_vec(a.iter().zip(b).map(|(x, y)| x * y).collect())
            }
        }
    }
    fn repeat(&self, n: u32) -> Self {
        if n == 0 {
            return Self::Scalar(Int::zero());
        }
        if n == 1 {
            return self.clone();
        }
        match self {
            Self::Scalar(a) => Self::Scalar(a * n),
            Self::Vec(a) => Self::from_vec(a.iter().map(|x| x * n).collect()),
        }
    }
    fn worth(x: i64) -> Self {
        Self::Scalar(x.into())
    }
    fn level(xs: &mut [Self]) -> Self {
        let mut g = Int::zero();
        let mut first_neg = None;
        for x in xs.iter() {
            match x {
                Self::Scalar(c) => {
                    if first_neg.is_none() && !c.is_zero() {
                        first_neg = Some(c < &Int::zero());
                    }
                    g = g.gcd(c);
                }
                Self::Vec(v) => {
                    for c in v {
                        if first_neg.is_none() && !c.is_zero() {
                            first_neg = Some(c < &Int::zero());
                        }
                        g = g.gcd(c);
                    }
                }
            }
            if g.is_one() && first_neg.is_some() {
                break;
            }
        }
        if g.is_zero() {
            for x in xs.iter_mut() {
                *x = Self::unit();
            }
            return Self::Scalar(Int::zero());
        }
        if first_neg == Some(true) {
            g = -g;
        }
        if !g.is_one() {
            for x in xs.iter_mut() {
                match x {
                    Self::Scalar(c) => *c = &*c / &g,
                    Self::Vec(v) => {
                        for c in v.iter_mut() {
                            *c = &*c / &g;
                        }
                    }
                }
            }
        }
        Self::Scalar(g)
    }
    fn words(&self, out: &mut Vec<u64>) {
        match self {
            Self::Scalar(c) => {
                out.push(0);
                out.push(u64::from(c < &Int::zero()));
                out.extend(c.iter_u64_digits());
            }
            Self::Vec(v) => {
                out.push(v.len() as u64);
                for c in v {
                    let digits = c.iter_u64_digits();
                    out.push(((digits.len() as u64) << 1) | u64::from(c < &Int::zero()));
                    out.extend(digits);
                }
            }
        }
    }
}

/// The cheapest choice. Nothing at all costs more than any number.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct Cost(pub Option<i64>);
impl Weight for Cost {
    const LEAST: bool = true;
    const IS_OPT: bool = true;
    fn unit() -> Self {
        Self(Some(0))
    }
    fn none() -> Self {
        Self(None)
    }
    fn is_none(&self) -> bool {
        self.0.is_none()
    }
    fn add(&mut self, other: &Self) {
        self.0 = match (self.0, other.0) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
    }
    fn times(&self, other: &Self) -> Self {
        Self(self.0.zip(other.0).map(|(a, b)| a + b))
    }
    fn repeat(&self, _: u32) -> Self {
        self.clone()
    }
    fn worth(x: i64) -> Self {
        Self(Some(x))
    }
    fn level(xs: &mut [Self]) -> Self {
        let low = xs.iter().filter_map(|x| x.0).min();
        for x in xs.iter_mut() {
            x.0 = x.0.map(|v| v - low.unwrap());
        }
        Self(low)
    }
    fn words(&self, out: &mut Vec<u64>) {
        out.push(self.0.unwrap_or(-1) as u64);
    }
    fn cost(&self) -> Option<i64> {
        self.0
    }
}

/// Arbitrary-precision least cost for objectives whose weights exceed `BOUND` (`2^52`).
/// Uses the full finite CSP/DP engine (`Line`, `Cases`, `Split`, `Memory`, `Gather`,
/// `Twins`, `Links`, `Blocks`, `Ranks`) without any `i64` arithmetic cap.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct BigCost(pub Option<Int>);
impl Weight for BigCost {
    const LEAST: bool = false;
    const IS_OPT: bool = true;
    fn unit() -> Self {
        Self(Some(Int::zero()))
    }
    fn none() -> Self {
        Self(None)
    }
    fn is_none(&self) -> bool {
        self.0.is_none()
    }
    fn add(&mut self, other: &Self) {
        self.0 = match (&self.0, &other.0) {
            (Some(a), Some(b)) => Some(a.min(b).clone()),
            (Some(a), None) => Some(a.clone()),
            (None, Some(b)) => Some(b.clone()),
            (None, None) => None,
        };
    }
    fn times(&self, other: &Self) -> Self {
        Self(self.0.as_ref().zip(other.0.as_ref()).map(|(a, b)| a + b))
    }
    fn repeat(&self, _: u32) -> Self {
        self.clone()
    }
    fn worth(x: i64) -> Self {
        Self(Some(Int::from(x)))
    }
    fn level(xs: &mut [Self]) -> Self {
        let low = xs.iter().filter_map(|x| x.0.as_ref()).min().cloned();
        if let Some(l) = &low {
            for x in xs.iter_mut() {
                if let Some(v) = &mut x.0 {
                    *v -= l;
                }
            }
        }
        Self(low)
    }
    fn words(&self, out: &mut Vec<u64>) {
        match &self.0 {
            None => out.push(0),
            Some(v) => {
                let digits = v.iter_u64_digits();
                out.push(1 + u64::from(v < &Int::zero()) + 2 * digits.len() as u64);
                out.extend(digits);
            }
        }
    }
    fn big_cost(&self) -> Option<&Int> {
        self.0.as_ref()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Op {
    AtMost,
    Equal,
    Differ,
}
impl Op {
    fn holds(self, a: i64, b: i64) -> bool {
        match self {
            Op::AtMost => a <= b,
            Op::Equal => a == b,
            Op::Differ => a != b,
        }
    }
    /// The positions among these where the comparison holds.
    fn within(self, xs: &List, m: Mask, rhs: i64) -> Mask {
        match self {
            Op::AtMost => xs.upto(m, rhs, false),
            Op::Equal => xs.upto(m, rhs, false) & !xs.upto(m, rhs, true),
            Op::Differ => m & !Op::Equal.within(xs, m, rhs),
        }
    }
}

/// The weights of the chosen values add up to at most, exactly or
/// anything but the right side.
#[derive(Clone, Debug)]
pub(super) struct Row {
    op: Op,
    /// The others say it already. It only helps to prune.
    implied: bool,
    /// The others say it together with parts that have been split off. If one
    /// of those has no solution, this row can be news here, so it belongs to
    /// the description of the part.
    apart: bool,
    rhs: i64,
    terms: Vec<(u32, List)>,
    /// What breaking it by one costs when a floor is looked for. It proves
    /// nothing, a good start only saves time.
    price: Cell<i64>,
}
/// The allowed positions of `b` for each position of `a`.
#[derive(Clone, PartialEq)]
struct Pair {
    a: u32,
    b: u32,
    ok: Vec<Mask>,
}
/// Labels that are all different.
struct Group {
    terms: Vec<(u32, Rc<[u16]>)>,
    labels: usize,
    /// Warm-started Lagrangian multipliers for each label row in `Floor`.
    price: Box<[Cell<i64>]>,
}

impl Group {
    fn new(terms: Vec<(u32, Rc<[u16]>)>, labels: usize) -> Self {
        Self {
            terms,
            labels,
            price: vec![Cell::new(0); labels].into_boxed_slice(),
        }
    }
}
/// A function given by its table. Its value is one more unknown.
struct Fun {
    id: u32,
    sizes: Vec<usize>,
    to: Vec<u8>,
    commutes: bool,
}
/// A function applied to unknowns. A slot whose unknown is gone keeps the
/// positions it may still take.
#[derive(Clone)]
struct Table {
    fun: Rc<Fun>,
    slots: Vec<(u32, Mask)>,
}
const GONE: u32 = u32::MAX;

#[derive(Clone)]
enum Con {
    /// Only at the start. The search keeps pairs apart.
    Pair(Rc<Pair>),
    Row(Rc<Row>),
    Group(Rc<Group>),
    Table(Rc<Table>),
    Form(Rc<Form>),
    Links(Rc<Links>),
}
impl Con {
    fn any(&self, mut see: impl FnMut(u32) -> bool) -> bool {
        match self {
            Con::Pair(p) => see(p.a) || see(p.b),
            Con::Row(r) => r.terms.iter().any(|t| see(t.0)),
            Con::Group(g) => g.terms.iter().any(|t| see(t.0)),
            Con::Table(t) => t.slots.iter().any(|s| s.0 != GONE && see(s.0)),
            Con::Form(f) => f.scope.iter().any(|&v| see(v)),
            Con::Links(l) => l.pairs.iter().any(|p| see(p.by)),
        }
    }
    fn each(&self, mut see: impl FnMut(u32)) {
        self.any(|v| {
            see(v);
            false
        });
    }
    fn implied(&self) -> bool {
        matches!(self, Con::Row(r) if r.implied)
    }
    fn is_det(&self) -> bool {
        matches!(self, Con::Form(f) if f.steps.iter().any(Step::is_det))
    }
    fn size(&self) -> usize {
        match self {
            Con::Pair(_) => 1,
            Con::Row(r) => r.terms.len(),
            Con::Group(g) => g.terms.len(),
            Con::Table(t) => t.slots.len(),
            Con::Form(f) => f.steps.len(),
            Con::Links(l) => l.pairs.len() + l.fixed.len(),
        }
    }
}

/// The open unknowns of one part, with everything that ties them.
#[derive(Clone)]
struct State<W> {
    vars: Vec<u32>,
    dom: Vec<Mask>,
    gain: Vec<Option<Rc<Vec<W>>>>,
    cons: Vec<Con>,
    pairs: Vec<Rc<Pair>>,
}
impl<W> Default for State<W> {
    fn default() -> Self {
        Self {
            vars: vec![],
            dom: vec![],
            gain: vec![],
            cons: vec![],
            pairs: vec![],
        }
    }
}

/// The domains while conditions act on them. The clock tells which
/// conditions have to look again.
struct Field<'a> {
    place: &'a [u32],
    dom: &'a mut [Mask],
    when: &'a mut [u32],
    clock: u32,
}
impl Field<'_> {
    fn get(&self, v: u32) -> Mask {
        self.dom[self.place[v as usize] as usize]
    }
    fn open(&self, v: u32) -> bool {
        !single(self.get(v))
    }
    fn keep(&mut self, v: u32, m: Mask) -> bool {
        let i = self.place[v as usize] as usize;
        let n = self.dom[i] & m;
        if n != self.dom[i] {
            self.dom[i] = n;
            self.clock += 1;
            self.when[i] = self.clock;
        }
        n != 0
    }
}

/// Conditions that take the place of the one just looked at.
#[derive(Default)]
struct Out {
    cons: Vec<Con>,
    pairs: Vec<Pair>,
    toil: usize,
    takers: Takers,
}

impl Row {
    /// The terms name every unknown once.
    fn new(op: Op, implied: bool, rhs: i64, terms: Vec<(u32, List)>) -> Self {
        let once = |i: usize| terms[..i].iter().all(|t| t.0 != terms[i].0);
        debug_assert!((0..terms.len()).all(once));
        let price = Cell::new(0);
        Self {
            op,
            implied,
            apart: false,
            rhs,
            terms,
            price,
        }
    }

    fn revise(self: &Rc<Self>, f: &mut Field, out: &mut Out) -> bool {
        let mut rhs = self.rhs;
        let (mut lo, mut hi) = (0, 0);
        let mut open = Vec::with_capacity(self.terms.len());
        for (at, (v, xs)) in self.terms.iter().enumerate() {
            let m = f.get(*v);
            if single(m) {
                rhs -= xs[first(m)];
                continue;
            }
            let (a, b) = xs.ends(m);
            if a == b {
                rhs -= a;
                continue;
            }
            lo += a;
            hi += b;
            open.push((at, a, b));
        }
        match self.op {
            Op::AtMost if lo > rhs => return false,
            Op::AtMost if hi <= rhs => return true,
            Op::Equal if lo > rhs || hi < rhs => return false,
            Op::Equal if open.is_empty() => return true,
            Op::Differ if lo == hi && lo == rhs => return false,
            Op::Differ if lo > rhs || hi < rhs || lo == hi => return true,
            _ => {}
        }
        if self.op != Op::Differ {
            for &(at, a, b) in &open {
                let (v, xs) = &self.terms[at];
                let (below, above) = (lo - a, hi - b);
                if below + b <= rhs && (self.op == Op::AtMost || above + a >= rhs) {
                    continue;
                }
                let mut keep = xs.upto(f.get(*v), rhs - below, false);
                if self.op == Op::Equal {
                    keep &= !xs.upto(keep, rhs - above, true);
                }
                if !f.keep(*v, keep) {
                    return false;
                }
            }
        }
        if self.op == Op::Equal && open.len() > 2 && !self.meet(&open, rhs, f, out) {
            return false;
        }
        match open[..] {
            [(at, _, _)] => {
                let (v, xs) = &self.terms[at];
                f.keep(*v, self.op.within(xs, f.get(*v), rhs))
            }
            [(i, _, _), (j, _, _)] => {
                let ((a, xs), (b, ys)) = (&self.terms[i], &self.terms[j]);
                let db = f.get(*b);
                let mut ok = vec![0; xs.len()];
                for i in bits(f.get(*a)) {
                    ok[i] = self.op.within(ys, db, rhs - xs[i]);
                }
                out.pairs.push(Pair { a: *a, b: *b, ok });
                true
            }
            _ => {
                out.cons.push(Con::Row(if open.len() == self.terms.len() {
                    self.clone()
                } else {
                    Rc::new(Row {
                        op: self.op,
                        implied: self.implied,
                        apart: self.apart,
                        rhs,
                        terms: open.iter().map(|o| self.terms[o.0].clone()).collect(),
                        price: self.price.clone(),
                    })
                }));
                true
            }
        }
    }

    /// Fewer choices than sums between the ends: most sums do not occur. List
    /// the sums of either half and keep the values that some pair needs.
    fn meet(&self, open: &[(usize, i64, i64)], rhs: i64, f: &mut Field, out: &mut Out) -> bool {
        let count = |o: &(usize, i64, i64)| f.get(self.terms[o.0].0).count_ones();
        let ways = (open.iter()).fold(1i64, |n, o| n.saturating_mul(count(o).into()));
        let few = ways <= MEET && ways < open.iter().map(|o| o.2 - o.1).sum();
        if !few || !may(Rule::Halves) {
            return true;
        }
        let mut order: Vec<_> = open.iter().map(|o| (count(o), o.0)).collect();
        order.sort_unstable();
        // The terms of either half and how many sums the earlier ones have.
        let mut halves = [vec![], vec![]];
        let mut sums = [vec![0i64], vec![0]];
        for (_, t) in order.into_iter().rev() {
            let h = usize::from(sums[1].len() < sums[0].len());
            let (v, xs) = &self.terms[t];
            let old = std::mem::take(&mut sums[h]);
            halves[h].push((t, old.len()));
            sums[h].extend(bits(f.get(*v)).flat_map(|p| old.iter().map(move |s| s + xs[p])));
        }
        out.toil += (sums[0].len() + sums[1].len()) >> 10;
        let [a, b] = sums.map(|xs| {
            let mut xs: Vec<(i64, usize)> = xs.into_iter().zip(0..).collect();
            xs.sort_unstable();
            xs
        });
        let mut used = [vec![], vec![]];
        let mut end = b.len();
        for (i, &(x, at)) in a.iter().enumerate() {
            while end > 0 && b[end - 1].0 > rhs - x {
                end -= 1;
            }
            if end > 0 && b[end - 1].0 == rhs - x {
                used[0].push(at);
                if i == 0 || a[i - 1].0 != x {
                    let same = b[..end].iter().rev().take_while(|y| y.0 == rhs - x);
                    used[1].extend(same.map(|y| y.1));
                }
            }
        }
        halves.iter().zip(used).all(|(terms, mut used)| {
            terms.iter().rev().all(|&(t, stride)| {
                let v = self.terms[t].0;
                let mut hit = 0u128;
                for at in &mut used {
                    hit |= 1 << (*at / stride);
                    *at %= stride;
                }
                let keep = bits(f.get(v)).zip(0..).filter(|(_, i)| hit >> i & 1 == 1);
                f.keep(v, keep.fold(0, |s, (p, _)| s | 1 << p))
            })
        })
    }

    /// Write the row so that equal conditions look equal: weights start at
    /// zero, share no divisor and exceed no slack. False if it says nothing.
    /// `get` tells what an unknown can take and the first of its events.
    fn shape(&self, get: impl Fn(u32) -> (Mask, u32), s: &mut Shape) -> bool {
        let (mut rhs, mut top) = (self.rhs, 0);
        s.worth.clear();
        s.ends.clear();
        for (v, xs) in &self.terms {
            let (m, e) = get(*v);
            let (lo, hi) = xs.ends(m);
            rhs -= lo;
            top += hi - lo;
            s.worth
                .extend(bits(m).zip(e..).map(|(p, e)| (e, xs[p] - lo)));
            s.ends.push((s.worth.len() as u32, hi - lo));
        }
        loop {
            if self.op == Op::AtMost {
                if top <= rhs {
                    return false;
                }
                let slack = top - rhs;
                let mut from = 0;
                for (end, most) in &mut s.ends {
                    let floor = *most - slack;
                    if floor > 0 {
                        for x in &mut s.worth[from..*end as usize] {
                            x.1 = x.1.max(floor) - floor;
                        }
                        *most = slack;
                        rhs -= floor;
                        top -= floor;
                    }
                    from = *end as usize;
                }
            }
            let g = s
                .worth
                .iter()
                .try_fold(0, |g, x| Some(gcd(g, x.1)).filter(|&g| g != 1));
            let g = g.unwrap_or(1);
            if g <= 1 || self.op != Op::AtMost && rhs % g != 0 {
                break;
            }
            rhs = rhs.div_euclid(g);
            top /= g;
            s.worth.iter_mut().for_each(|x| x.1 /= g);
            s.ends.iter_mut().for_each(|x| x.1 /= g);
        }
        if self.op != Op::AtMost && rhs > top - rhs {
            rhs = top - rhs;
            let mut from = 0;
            for &(end, most) in &s.ends {
                let own = &mut s.worth[from..end as usize];
                own.iter_mut().for_each(|x| x.1 = most - x.1);
                from = end as usize;
            }
        }
        s.rhs = rhs;
        true
    }
}

/// A row in its plain form.
#[derive(Default)]
struct Shape {
    rhs: i64,
    /// What each event adds, one unknown after the other.
    worth: Vec<(u32, i64)>,
    /// Where the events of each unknown end, and the most they add.
    ends: Vec<(u32, i64)>,
}

impl Pair {
    /// Positions of `b` that go with position `i` of `a`.
    fn with(&self, i: usize) -> Mask {
        self.ok.get(i).copied().unwrap_or(0)
    }
    /// None: impossible. True: it always holds from now on.
    fn revise(&self, f: &mut Field) -> Option<bool> {
        let (da, db) = (f.get(self.a), f.get(self.b));
        let (mut keep, mut reach) = (0, 0);
        for i in bits(da) {
            let m = self.with(i) & db;
            if m != 0 {
                keep |= 1 << i;
                reach |= m;
            }
        }
        if !f.keep(self.a, keep) || !f.keep(self.b, reach) {
            return None;
        }
        Some(bits(keep).all(|i| self.with(i) & reach == reach))
    }
    fn turned(self) -> Self {
        if self.a < self.b {
            return self;
        }
        Pair {
            a: self.b,
            b: self.a,
            ok: self.back(),
        }
    }
    fn back(&self) -> Vec<Mask> {
        let most = self.ok.iter().fold(0, |s, m| s | m);
        let mut ok = vec![0; 128 - most.leading_zeros() as usize];
        for (i, &m) in self.ok.iter().enumerate() {
            for j in bits(m) {
                ok[j] |= 1 << i;
            }
        }
        ok
    }
}

impl Group {
    fn revise(self: &Rc<Self>, f: &mut Field, out: &mut Out) -> bool {
        let g = &mut out.takers;
        g.open.clear();
        g.open.extend(0..self.terms.len() as u32);
        g.taken.clear();
        g.taken.resize(self.labels, false);
        // A label that is taken leaves the others.
        loop {
            let (before, mut clash) = (g.open.len(), false);
            g.open.retain(|&t| {
                let (v, xs) = &self.terms[t as usize];
                let m = f.get(*v);
                let l = xs[first(m)];
                let sure = single(m) || bits(m).all(|i| xs[i] == l);
                if sure {
                    clash |= std::mem::replace(&mut g.taken[l as usize], true);
                }
                !sure
            });
            if clash {
                return false;
            }
            if g.open.len() == before {
                break;
            }
            for &t in &g.open {
                let (v, xs) = &self.terms[t as usize];
                let free = bits(f.get(*v)).filter(|&i| !g.taken[xs[i] as usize]);
                if !f.keep(*v, free.fold(0, |s, i| s | 1 << i)) {
                    return false;
                }
            }
        }
        let n = g.open.len();
        if n < 2 {
            return true;
        }
        if !may(Rule::Matching) {
            g.part.clear();
            g.part.resize(n, 0);
        } else if !g.matched(&self.terms, self.labels, f) {
            return false;
        }
        // Only a shared label ties two unknowns.
        for p in 0..n {
            let mut some = (0..n).filter(|&i| g.part[i] as usize == p);
            let count = some.clone().count();
            if count < 2 {
                continue;
            }
            if count == self.terms.len() {
                out.cons.push(Con::Group(self.clone()));
                continue;
            }
            let mut some = some.by_ref().map(|i| &self.terms[g.open[i] as usize]);
            if count > 2 {
                let terms = some.cloned().collect();
                let labels = self.labels;
                out.cons
                    .push(Con::Group(Rc::new(Group::new(terms, labels))));
                continue;
            }
            let ((a, xs), (b, ys)) = (some.next().unwrap(), some.next().unwrap());
            if a == b {
                // One unknown gives both labels.
                let other = bits(f.get(*a)).filter(|&i| xs[i] != ys[i]);
                if !f.keep(*a, other.fold(0, |s, i| s | 1 << i)) {
                    return false;
                }
                continue;
            }
            let db = f.get(*b);
            let mut ok = vec![0; xs.len()];
            for i in bits(f.get(*a)) {
                let other = bits(db).filter(|&j| xs[i] != ys[j]);
                ok[i] = other.fold(0, |s, j| s | 1 << j);
            }
            out.pairs.push(Pair { a: *a, b: *b, ok });
        }
        true
    }
}

/// The open unknowns of a group and the labels they can take. The lists are
/// kept from one group to the next.
#[derive(Default)]
struct Takers {
    open: Vec<u32>,
    taken: Vec<bool>,
    /// The labels of number `i` are `near[from[i]..from[i + 1]]`.
    from: Vec<u32>,
    near: Vec<u32>,
    /// The same the other way round.
    back: Vec<u32>,
    wants: Vec<u32>,
    /// Who takes each label, and which one each unknown takes.
    owner: Vec<u32>,
    mine: Vec<u32>,
    seen: Vec<bool>,
    last: Vec<u32>,
    stack: Vec<u32>,
    /// Numbers that share labels are in the same part.
    part: Vec<u32>,
}

fn fill<T: Clone>(list: &mut Vec<T>, n: usize, x: T) {
    list.clear();
    list.resize(n, x);
}

impl Takers {
    fn labels(&self, i: usize) -> std::ops::Range<usize> {
        self.from[i] as usize..self.from[i + 1] as usize
    }

    /// Give every unknown a label of its own, then drop the labels that fit no
    /// complete assignment. False if there is none.
    fn matched(&mut self, terms: &[(u32, Rc<[u16]>)], labels: usize, f: &mut Field) -> bool {
        let n = self.open.len();
        fill(&mut self.last, labels, GONE);
        fill(&mut self.back, labels + 1, 0);
        self.near.clear();
        self.from.clear();
        self.from.push(0);
        for (i, &t) in (0..).zip(&self.open) {
            let (v, xs) = &terms[t as usize];
            for p in bits(f.get(*v)) {
                let l = xs[p] as usize;
                if std::mem::replace(&mut self.last[l], i) != i {
                    self.near.push(l as u32);
                    self.back[l] += 1;
                }
            }
            self.from.push(self.near.len() as u32);
        }
        if self.back.iter().filter(|&&k| k > 0).count() < n {
            return false;
        }
        // Whoever has a label that no one else can take leaves all others to
        // the rest. If all do, every label fits.
        let own = |i| {
            self.near[self.labels(i)]
                .iter()
                .any(|&l| self.back[l as usize] == 1)
        };
        let mut cut = false;
        if !(0..n).all(own) {
            if !self.assign(n, labels) {
                return false;
            }
            self.free(labels);
            let loops = self.loops(n);
            for i in 0..n {
                let (v, xs) = &terms[self.open[i] as usize];
                let m = f.get(*v);
                let fits = |p: &usize| {
                    let l = u32::from(xs[*p]);
                    let owner = self.owner[l as usize];
                    l == self.mine[i] || self.seen[l as usize] || loops[owner as usize] == loops[i]
                };
                let keep = bits(m).filter(fits).fold(0, |s, p| s | 1 << p);
                if keep != m {
                    // One unknown can stand for two labels of the group.
                    if !f.keep(*v, keep) {
                        return false;
                    }
                    cut = true;
                }
            }
        }
        self.part.clear();
        self.part.extend(0..n as u32);
        fill(&mut self.last, labels, GONE);
        for i in 0..n {
            let (v, xs) = &terms[self.open[i] as usize];
            for k in self.labels(i) {
                let l = self.near[k];
                if cut && !bits(f.get(*v)).any(|p| u32::from(xs[p]) == l) {
                    continue;
                }
                let j = std::mem::replace(&mut self.last[l as usize], i as u32);
                if j != GONE && self.part[i] != self.part[j as usize] {
                    let (a, b) = (self.part[i], self.part[j as usize]);
                    self.part[..=i]
                        .iter_mut()
                        .filter(|p| **p == a)
                        .for_each(|p| *p = b);
                }
            }
        }
        true
    }

    fn assign(&mut self, n: usize, labels: usize) -> bool {
        fill(&mut self.owner, labels, GONE);
        fill(&mut self.mine, n, GONE);
        for i in 0..n {
            let mut own = self.near[self.labels(i)].iter();
            if let Some(&l) = own.find(|&&l| self.owner[l as usize] == GONE) {
                (self.owner[l as usize], self.mine[i]) = (i as u32, l);
                continue;
            }
            fill(&mut self.seen, labels, false);
            if !self.place(i) {
                return false;
            }
        }
        true
    }
    fn place(&mut self, i: usize) -> bool {
        for k in self.labels(i) {
            let l = self.near[k];
            if std::mem::replace(&mut self.seen[l as usize], true) {
                continue;
            }
            let owner = self.owner[l as usize];
            if owner == GONE || self.place(owner as usize) {
                (self.owner[l as usize], self.mine[i]) = (i as u32, l);
                return true;
            }
        }
        false
    }

    /// An unknown can take another label if it lies on an alternating walk
    /// that ends in a free label or closes. These are the labels on walks to
    /// a free one, left in `seen`.
    fn free(&mut self, labels: usize) {
        let mut sum = 0;
        for b in &mut self.back {
            sum += *b;
            *b = sum;
        }
        fill(&mut self.wants, self.near.len(), 0);
        for i in 0..self.mine.len() {
            for k in self.labels(i) {
                let b = &mut self.back[self.near[k] as usize];
                *b -= 1;
                self.wants[*b as usize] = i as u32;
            }
        }
        fill(&mut self.seen, labels, false);
        self.stack.clear();
        for l in 0..labels {
            if self.owner[l] == GONE {
                self.seen[l] = true;
                self.stack.push(l as u32);
            }
        }
        while let Some(l) = self.stack.pop() {
            for k in self.back[l as usize]..self.back[l as usize + 1] {
                let l = self.mine[self.wants[k as usize] as usize];
                if !std::mem::replace(&mut self.seen[l as usize], true) {
                    self.stack.push(l);
                }
            }
        }
    }

    /// Number the unknowns that could all pass their labels around.
    fn loops(&self, n: usize) -> Vec<usize> {
        cycles(n, |i| {
            let owners = self.near[self.labels(i)].iter();
            let owners = owners.map(|&l| self.owner[l as usize] as usize);
            owners.filter(|&j| j < n)
        })
    }
}

/// Number the groups of nodes that can all reach each other.
fn cycles<I: Iterator<Item = usize>>(n: usize, next: impl Fn(usize) -> I) -> Vec<usize> {
    let mut group = vec![usize::MAX; n];
    let (mut order, mut low) = (vec![0usize; n], vec![0usize; n]);
    let (mut time, mut found) = (0, 0);
    let mut path = vec![];
    for s in 0..n {
        if order[s] > 0 {
            continue;
        }
        time += 1;
        (order[s], low[s]) = (time, time);
        path.push(s);
        let mut stack = vec![(s, next(s))];
        while let Some((v, iter)) = stack.last_mut() {
            let v = *v;
            if let Some(w) = iter.next() {
                if order[w] == 0 {
                    time += 1;
                    (order[w], low[w]) = (time, time);
                    path.push(w);
                    stack.push((w, next(w)));
                } else if group[w] == usize::MAX {
                    low[v] = low[v].min(order[w]);
                }
                continue;
            }
            stack.pop();
            if let Some((u, _)) = stack.last() {
                low[*u] = low[*u].min(low[v]);
            }
            if low[v] == order[v] {
                while let Some(w) = path.pop() {
                    group[w] = found;
                    if w == v {
                        break;
                    }
                }
                found += 1;
            }
        }
    }
    group
}

impl Table {
    /// Visit every choice of arguments. Calls back with positions.
    fn combos(&self, get: impl Fn(u32) -> Mask, mut see: impl FnMut(&[usize], usize)) {
        let n = self.slots.len() - 1;
        let lists: Vec<Vec<usize>> = self.slots[..n]
            .iter()
            .map(|&(v, m)| bits(if v == GONE { m } else { get(v) }).collect())
            .collect();
        let mut at = vec![0; n];
        let mut pick: Vec<usize> = lists.iter().map(|l| l[0]).collect();
        loop {
            let (mut index, mut stride) = (0, 1);
            for (p, s) in pick.iter().zip(&self.fun.sizes) {
                index += p * stride;
                stride *= s;
            }
            see(&pick, self.fun.to[index] as usize);
            let mut i = 0;
            loop {
                if i == n {
                    return;
                }
                at[i] += 1;
                if at[i] < lists[i].len() {
                    pick[i] = lists[i][at[i]];
                    break;
                }
                at[i] = 0;
                pick[i] = lists[i][0];
                i += 1;
            }
        }
    }
    fn ways(&self, get: impl Fn(u32) -> Mask) -> usize {
        self.slots[..self.slots.len() - 1]
            .iter()
            .filter(|s| s.0 != GONE)
            .fold(1, |n, s| n.saturating_mul(get(s.0).count_ones() as usize))
    }

    fn revise(self: &Rc<Self>, f: &mut Field, out: &mut Out) -> bool {
        let n = self.slots.len() - 1;
        let mut t = self.clone();
        if self.slots.iter().any(|s| s.0 != GONE && !f.open(s.0)) {
            let mut new = (**self).clone();
            for s in &mut new.slots {
                if s.0 != GONE && !f.open(s.0) {
                    *s = (GONE, f.get(s.0));
                }
            }
            t = Rc::new(new);
        }
        if t.ways(|v| f.get(v)) > 1 << 14 {
            out.cons.push(Con::Table(t));
            return true;
        }
        let (to, allowed) = t.slots[n];
        let allowed = if to == GONE { allowed } else { f.get(to) };
        let mut seen = vec![0; n];
        let (mut reach, mut full) = (0, true);
        t.combos(
            |v| f.get(v),
            |pick, o| {
                if allowed >> o & 1 == 1 {
                    reach |= 1 << o;
                    seen.iter_mut().zip(pick).for_each(|(s, &p)| *s |= 1 << p);
                } else {
                    full = false;
                }
            },
        );
        if reach == 0 {
            return false;
        }
        for (&(v, _), &s) in t.slots.iter().zip(&seen) {
            if v != GONE && !f.keep(v, s) {
                return false;
            }
        }
        if to != GONE && !f.keep(to, reach) {
            return false;
        }
        if to == GONE && full {
            return true;
        }
        let open: Vec<usize> = (0..=n).filter(|&i| t.slots[i].0 != GONE).collect();
        if let [i, j] = open[..] {
            // Both unknowns can be arguments, or one is the value.
            let mut ok = vec![0; self.fun.size(i)];
            t.combos(
                |v| f.get(v),
                |pick, o| {
                    if allowed >> o & 1 == 1 {
                        ok[pick[i]] |= 1 << if j == n { o } else { pick[j] };
                    }
                },
            );
            let (a, b) = (t.slots[i].0, t.slots[j].0);
            out.pairs.push(Pair { a, b, ok });
        } else if open.len() > 2 {
            out.cons.push(Con::Table(t));
        }
        true
    }
}
impl Fun {
    fn size(&self, slot: usize) -> usize {
        self.sizes[slot]
    }
}

/// What was found out about a part. A bound says that nothing is cheaper.
struct Known<W> {
    value: W,
    exact: bool,
    steps: usize,
}

/// A question, what it may cost, and how far it is along a line.
type Along<W> = Box<(State<W>, Option<i64>, Track<W>)>;

/// Explicit resumable frame for `Cases` and `Share` search turns across
/// `slice *= 2` rounds, eliminating scratch restarts while preserving
/// exact `FinitePlan` replay semantics.
enum CaseFrame<W> {
    Split {
        parts: Vec<State<W>>,
        lows: Vec<i64>,
        index: usize,
        later: i64,
        total: W,
        cap: Option<i64>,
    },
    Branch {
        st: State<W>,
        key: Option<Rc<[u8]>>,
        before: usize,
        kinds: Vec<(u32, Mask, u32)>,
        index: usize,
        total: W,
        cap: Option<i64>,
        room: Option<i64>,
    },
}

enum CasePending<W> {
    Solve(State<W>, Option<i64>, Option<usize>),
    Part(State<W>, Option<i64>),
}

enum CaseTrack<W> {
    Init(State<W>, Option<i64>),
    Open {
        frames: Vec<CaseFrame<W>>,
        pending: Option<CasePending<W>>,
    },
    Done,
}

pub(super) struct Solver<'a, W> {
    left: &'a mut usize,
    usage: &'a mut ResourceUsage,
    place: Vec<u32>,
    /// Which unknowns come first when shares are set.
    first: Vec<u32>,
    /// The question with conditions on few unknowns left whole.
    whole: Option<State<W>>,
    line: Option<Along<W>>,
    /// When the search by cases pauses for a look along it, and what that has
    /// found.
    pause: usize,
    found: Option<W>,
    won_line: bool,
    memo: Map<Rc<[u8]>, Known<W>>,
    drawn: name::Drawn,
    net: name::Net,
    classes: name::Classes,
    floor: Floor,
    out: Out,
    live: usize,
    /// The bytes of what goes along a line.
    held: usize,
    steps: usize,
    pub(super) hits: usize,
    /// Which way of going on has its turn, and until when.
    way: u8,
    stop: usize,
    /// Work that is still to be charged.
    toil: usize,
    /// Nothing at all is cheaper.
    pub(super) least: Option<i64>,
    /// Optional strict upper bound for arbitrary-precision `BigCost` queries,
    /// enabling conservative right-shift `Floor` Lagrangian pruning and trimming.
    pub(super) big_cap: Option<Int>,
}

impl<'a, W: Weight> Solver<'a, W> {
    pub(super) fn new(count: usize, left: &'a mut usize, usage: &'a mut ResourceUsage) -> Self {
        Self {
            left,
            usage,
            place: vec![GONE; count],
            first: vec![],
            whole: None,
            line: None,
            pause: usize::MAX,
            found: None,
            won_line: false,
            memo: Map::default(),
            drawn: name::Drawn::default(),
            net: name::Net::default(),
            classes: name::Classes::default(),
            floor: Floor::default(),
            out: Out::default(),
            live: 0,
            held: 0,
            steps: 0,
            hits: 0,
            way: name::CASES,
            stop: usize::MAX,
            toil: 0,
            least: None,
            big_cap: None,
        }
    }

    /// Tell what an interrupted search has ruled out.
    pub(super) fn leave(self, base: Option<i64>) {
        let low = self.least.zip(base).map(|(a, b)| Int::from(a + b));
        self.usage.proved = low.map(|v| (BoundDirection::Lower, v.into()));
    }

    /// What does not suffice is used up too. Units that stay behind mean that
    /// the search came to its end.
    fn spend(&mut self, n: usize) -> Result<()> {
        *self.left = std::mem::take(self.left).checked_sub(n).ok_or(EXHAUSTED)?;
        self.steps += n;
        if self.steps > self.stop {
            return Err(TURN.into());
        }
        Ok(())
    }

    /// Deduct work without throwing `TURN`, so resumable frames can pause
    /// cleanly at frame boundaries without repeating work.
    fn spend_budget(&mut self, n: usize) -> Result<()> {
        *self.left = std::mem::take(self.left).checked_sub(n).ok_or(EXHAUSTED)?;
        self.steps += n;
        Ok(())
    }

    /// Apply every condition until none removes a value any more. False if
    /// nothing is possible. If only one unknown has changed since the last
    /// time, only its conditions have to look again.
    fn tidy(&mut self, st: &mut State<W>, cap: Option<i64>, changed: Option<usize>) -> bool {
        for (i, &v) in st.vars.iter().enumerate() {
            self.place[v as usize] = i as u32;
        }
        let n = st.vars.len();
        let mut when = vec![0u32; n];
        let mut clock = 1;
        let done = u32::from(changed.is_some());
        if let Some(i) = changed {
            clock = 2;
            when[i] = 2;
        }
        let mut old: Vec<(Con, u32)> = st.cons.drain(..).map(|c| (c, done)).collect();
        let mut pairs: Vec<(Rc<Pair>, u32)> = st.pairs.drain(..).map(|p| (p, done)).collect();
        self.out.cons.clear();
        self.out.pairs.clear();
        loop {
            let out = &mut self.out;
            let mut f = Field {
                place: &self.place,
                dom: &mut st.dom,
                when: &mut when,
                clock,
            };
            loop {
                let mut idle = true;
                let mut next = Vec::with_capacity(old.len());
                for (con, done) in old {
                    if done > 0 && !con.any(|v| f.when[f.place[v as usize] as usize] > done) {
                        next.push((con, done));
                        continue;
                    }
                    idle = false;
                    let now = f.clock;
                    let sound = match &con {
                        Con::Pair(p) => {
                            out.pairs.push((**p).clone());
                            true
                        }
                        Con::Row(r) => r.revise(&mut f, out),
                        Con::Group(g) => g.revise(&mut f, out),
                        Con::Table(t) => t.revise(&mut f, out),
                        Con::Form(x) => x.revise(&mut f, out),
                        Con::Links(l) => l.revise(&mut f, out),
                    };
                    self.toil += std::mem::take(&mut out.toil);
                    if !sound {
                        return false;
                    }
                    next.extend(out.cons.drain(..).map(|c| (c, now)));
                }
                old = next;
                for p in out.pairs.drain(..) {
                    insert(&mut pairs, p);
                }
                let mut sound = true;
                pairs.retain_mut(|(p, done)| {
                    let last = |v: u32| f.when[f.place[v as usize] as usize];
                    if !sound || *done > 0 && last(p.a) <= *done && last(p.b) <= *done {
                        return true;
                    }
                    idle = false;
                    *done = f.clock;
                    match p.revise(&mut f) {
                        None => {
                            sound = false;
                            true
                        }
                        Some(gone) => !gone,
                    }
                });
                if !sound {
                    return false;
                }
                if idle {
                    break;
                }
            }
            clock = f.clock;
            if self.gather(st, &old, &mut pairs) {
                continue;
            }
            let mut f = Field {
                place: &self.place,
                dom: &mut st.dom,
                when: &mut when,
                clock,
            };
            let floor = match cap {
                Some(cap) => {
                    let b = &mut self.floor;
                    Self::floor(b, &st.vars, &st.gain, &old, &pairs, &mut f, cap)
                }
                None => match &self.big_cap {
                    Some(bc) => {
                        let b = &mut self.floor;
                        Self::floor_big(b, &st.vars, &st.gain, &old, &pairs, &mut f, bc)
                    }
                    None => Some((false, 0)),
                },
            };
            clock = f.clock;
            let Some((less, toil)) = floor else {
                return false;
            };
            self.toil += toil;
            if !less {
                break;
            }
        }
        st.cons = old.into_iter().map(|c| c.0).collect();
        st.pairs = pairs.into_iter().map(|p| p.0).collect();
        true
    }

    /// Drop values that cost too much with all conditions priced. None: nothing
    /// is cheap enough.
    fn floor(
        b: &mut Floor,
        vars: &[u32],
        gain: &[Option<Rc<Vec<W>>>],
        cons: &[(Con, u32)],
        pairs: &[(Rc<Pair>, u32)],
        f: &mut Field,
        cap: i64,
    ) -> Option<(bool, usize)> {
        if !may(Rule::Prices) {
            return Some((false, 0));
        }
        let (place, cons) = (f.place, || cons.iter().map(|c| &c.0));
        let at = |v: u32| place[v as usize] as usize;
        let pairs = pairs.iter().map(|p| &p.0);
        if b.read(f.dom, gain, cons(), pairs, at).is_none() {
            return Some((false, 0));
        }
        let goal = b.goal(cap - 1);
        let (low, rounds) = b.climb(goal, ROUNDS, true);
        b.keep(cons());
        let toil = (b.size() * rounds) >> 14;
        (low <= goal).then(|| (b.trim(low, goal, vars, f), toil))
    }

    /// Conservative right-shifted Lagrangian floor for arbitrary-precision `BigCost`.
    fn floor_big(
        b: &mut Floor,
        vars: &[u32],
        gain: &[Option<Rc<Vec<W>>>],
        cons: &[(Con, u32)],
        pairs: &[(Rc<Pair>, u32)],
        f: &mut Field,
        big_cap: &Int,
    ) -> Option<(bool, usize)> {
        if !may(Rule::Prices) {
            return Some((false, 0));
        }
        let (place, cons) = (f.place, || cons.iter().map(|c| &c.0));
        let at = |v: u32| place[v as usize] as usize;
        let pairs = pairs.iter().map(|p| &p.0);
        if b.read(f.dom, gain, cons(), pairs, at).is_none() {
            return Some((false, 0));
        }
        let spare = big_cap - Int::one();
        let Some(goal) = b.goal_big(&spare) else {
            return Some((false, 0));
        };
        let (low, rounds) = b.climb(goal, ROUNDS, true);
        b.keep(cons());
        let toil = (b.size() * rounds) >> 14;
        (low <= goal).then(|| (b.trim(low, goal, vars, f), toil))
    }

    /// Sum out every unknown that only one pair speaks of (degree-1 leaf
    /// elimination), plus degree-2 series-parallel contraction (Duffin 1965 /
    /// Valdes-Tarjan-Lawler 1979) for zero-gain relay variables whose two
    /// incident pairs compose exactly.
    fn gather(
        &self,
        st: &mut State<W>,
        cons: &[(Con, u32)],
        pairs: &mut Vec<(Rc<Pair>, u32)>,
    ) -> bool {
        if !may(Rule::Gather) {
            return false;
        }
        let at = |v: u32| self.place[v as usize] as usize;
        let n = st.vars.len();
        let mut con_uses = vec![0u32; n];
        for (c, _) in cons {
            c.each(|v| con_uses[at(v)] += 1);
        }
        let mut uses = con_uses.clone();
        for (p, _) in pairs.iter() {
            uses[at(p.a)] += 1;
            uses[at(p.b)] += 1;
        }
        let mut skipped_deg2 = vec![false; n];
        let mut contracted = false;
        let mut moved = true;
        while std::mem::take(&mut moved) {
            // 1. Degree-1 leaf elimination.
            pairs.retain(|(p, _)| {
                let (a, b) = (at(p.a), at(p.b));
                let (from, to) = match (uses[a], uses[b]) {
                    (1, _) => (a, b),
                    (_, 1) => (b, a),
                    _ => return true,
                };
                let back = if from == a { p.back() } else { vec![] };
                let ok = if from == a { &back } else { &p.ok };
                let mut sum = vec![W::unit(); 128 - st.dom[to].leading_zeros() as usize];
                for j in bits(st.dom[to]) {
                    let allowed = ok.get(j).copied().unwrap_or(0) & st.dom[from];
                    let w = st.weigh(from, allowed);
                    sum[j] = match &st.gain[to] {
                        Some(g) => w.times(&g[j]),
                        None => w,
                    };
                }
                st.gain[to] = Some(Rc::new(sum));
                st.gain[from] = None;
                st.dom[from] = 0;
                uses[from] = 0;
                uses[to] -= 1;
                moved = true;
                false
            });
            // 2. Degree-2 series-parallel contraction for zero-gain relay variables:
            //    exact for minimization (`W::IS_OPT`) and whenever every allowed `(i, j)`
            //    has a unique witness `k` (functional relay) for counting / expectations.
            for v in 0..n {
                if con_uses[v] != 0
                    || uses[v] != 2
                    || st.dom[v] == 0
                    || st.gain[v].is_some()
                    || skipped_deg2[v]
                {
                    continue;
                }
                let mut hit = [usize::MAX; 2];
                let mut h = 0;
                for (idx, (p, _)) in pairs.iter().enumerate() {
                    if at(p.a) == v || at(p.b) == v {
                        if h < 2 {
                            hit[h] = idx;
                        }
                        h += 1;
                    }
                }
                if h != 2 {
                    skipped_deg2[v] = true;
                    continue;
                }
                let (p1, p2) = (&pairs[hit[0]].0, &pairs[hit[1]].0);
                let (a_var, ok_av) = if at(p1.a) == v {
                    (p1.b, p1.back())
                } else {
                    (p1.a, p1.ok.clone())
                };
                let (b_var, ok_bv) = if at(p2.a) == v {
                    (p2.b, p2.back())
                } else {
                    (p2.a, p2.ok.clone())
                };
                if a_var == b_var {
                    skipped_deg2[v] = true;
                    continue;
                }
                let (a, b) = (at(a_var), at(b_var));
                let (da, db, dv) = (st.dom[a], st.dom[b], st.dom[v]);
                if da == 0 || db == 0 {
                    skipped_deg2[v] = true;
                    continue;
                }
                let len_a = 128 - da.leading_zeros() as usize;
                let mut ok_ab = vec![0u128; len_a];
                let mut exact = true;
                'compose: for i in bits(da) {
                    let av = ok_av.get(i).copied().unwrap_or(0) & dv;
                    if av == 0 {
                        continue;
                    }
                    let mut mask = 0u128;
                    for j in bits(db) {
                        let bv = ok_bv.get(j).copied().unwrap_or(0) & av;
                        if bv != 0 {
                            if !W::IS_OPT && bv.count_ones() > 1 {
                                exact = false;
                                break 'compose;
                            }
                            mask |= 1 << j;
                        }
                    }
                    ok_ab[i] = mask;
                }
                if !exact {
                    skipped_deg2[v] = true;
                    continue;
                }
                pairs.remove(hit[1]);
                pairs.remove(hit[0]);
                st.dom[v] = 0;
                uses[v] = 0;
                let before_len = pairs.len();
                insert(
                    pairs,
                    Pair {
                        a: a_var,
                        b: b_var,
                        ok: ok_ab,
                    },
                );
                if pairs.len() == before_len {
                    // Intersected into an existing `(a, b)` pair: degree of `a` and `b` dropped!
                    uses[a] = uses[a].saturating_sub(1);
                    uses[b] = uses[b].saturating_sub(1);
                    skipped_deg2[a] = false;
                    skipped_deg2[b] = false;
                }
                contracted = true;
                moved = true;
                break;
            }
        }
        contracted
    }

    /// Tidy a whole question once before the search.
    fn start(&mut self, mut st: State<W>, cap: Option<i64>) -> Result<W> {
        if self.usage.replay.is_some() {
            return self.replay_start(st, cap);
        }
        if !self.tidy(&mut st, cap, None) {
            self.record(FiniteStep::Direct);
            return Ok(W::none());
        }
        if may(Rule::Spare) && self.spare(&mut st) && !self.tidy(&mut st, cap, None) {
            self.record(FiniteStep::Direct);
            return Ok(W::none());
        }
        if W::LEAST && cap.is_none() && may(Rule::Raise) {
            self.cheapest(st)
        } else {
            self.turns(st, cap)
        }
    }

    fn record(&mut self, step: FiniteStep) {
        if let Some(steps) = &mut self.usage.record {
            steps.push(step);
        }
    }

    fn line_step(&mut self) -> FiniteStep {
        let parts = match self.line.as_mut().map(|line| &mut line.2) {
            Some(Track::Open(q)) => std::mem::take(&mut q.done),
            _ => vec![],
        };
        FiniteStep::Line { parts }
    }

    /// Replay a single recorded strategy directly, without exploratory turns
    /// or cap-raising iterations.
    fn replay_start(&mut self, mut st: State<W>, cap: Option<i64>) -> Result<W> {
        let step = self.usage.replay.as_mut().ok_or(BAD_PLAN)?.take()?;
        if matches!(step, FiniteStep::Added { .. }) {
            return Err(BAD_PLAN.into());
        }
        if let FiniteStep::Line { parts } = &step {
            self.validate_line_parts(parts)?;
        }
        self.stop = usize::MAX;
        self.pause = usize::MAX;
        self.held = 0;
        self.found = None;
        self.won_line = false;
        if !self.tidy(&mut st, None, None) {
            return Ok(W::none());
        }
        if may(Rule::Spare) && self.spare(&mut st) && !self.tidy(&mut st, None, None) {
            return Ok(W::none());
        }
        if matches!(step, FiniteStep::Direct) {
            if let Some(c) = cap {
                if !self.tidy(&mut st, Some(c), None) {
                    let toil = std::mem::take(&mut self.toil);
                    self.spend(toil)?;
                    return Ok(W::none());
                }
            }
            return Err(BAD_PLAN.into());
        }
        let cap = if W::LEAST {
            let effective = match cap {
                Some(c) => Some(c),
                None => {
                    let worst = |(i, m): (usize, &Mask)| {
                        let g = st.gain[i].as_ref()?;
                        bits(*m).filter_map(|p| g[p].cost()).max()
                    };
                    st.dom
                        .iter()
                        .enumerate()
                        .filter_map(worst)
                        .try_fold(0i64, |acc, v| acc.checked_add(v))
                        .and_then(|top| top.checked_add(1))
                }
            };
            let low = self.low(&st, 8 * ROUNDS);
            if effective.is_some_and(|c| low >= c) {
                let toil = std::mem::take(&mut self.toil);
                self.spend(toil)?;
                return Ok(W::none());
            }
            effective
        } else {
            cap
        };
        match step {
            FiniteStep::Direct | FiniteStep::Added { .. } => unreachable!(),
            FiniteStep::Cases => {
                self.way = name::CASES;
                self.solve(st, cap, None)
            }
            FiniteStep::Share => {
                if !W::LEAST || !may(Rule::Share) {
                    return Err(BAD_PLAN.into());
                }
                self.way = name::SHARE;
                let st = self.shared(&st)?.ok_or(BAD_PLAN)?;
                self.solve(st, cap, None)
            }
            FiniteStep::Line { parts } => self.replay_along(&st, cap, &parts),
        }
    }

    /// Nothing in this part costs less.
    fn low(&mut self, p: &State<W>, rounds: usize) -> i64 {
        for (i, &v) in p.vars.iter().enumerate() {
            self.place[v as usize] = i as u32;
        }
        let at = |v: u32| self.place[v as usize] as usize;
        let least = || (0..p.vars.len()).filter_map(|i| p.weigh(i, p.dom[i]).cost());
        let b = &mut self.floor;
        let read = b.read(&p.dom, &p.gain, p.cons.iter(), p.pairs.iter(), at);
        if read.is_none() || !may(Rule::Prices) {
            return least().sum();
        }
        let (low, rounds) = b.climb(b.goal(b.top), rounds, false);
        b.keep(p.cons.iter());
        self.toil += (b.size() * rounds) >> 14;
        b.up(low)
    }

    /// Look for something that hardly costs more than the floor, then for
    /// more and more. Knowing how much may be spent rules out a lot.
    fn cheapest(&mut self, st: State<W>) -> Result<W> {
        let mut low = self.low(&st, 8 * ROUNDS);
        self.least = Some(low);
        let worst = |(i, m): (usize, &Mask)| {
            let g = st.gain[i].as_ref()?;
            bits(*m).filter_map(|p| g[p].cost()).max()
        };
        let top: i64 = st.dom.iter().enumerate().filter_map(worst).sum();
        let (mut gap, mut slice) = (1, SLICE);
        let mut shared = None;
        let mut cases_capped: Option<(i64, CaseTrack<W>)> = None;
        let mut cases_free = CaseTrack::Init(st.clone(), None);
        let mut share_free: Option<CaseTrack<W>> = None;
        self.set_out(&st, None);
        loop {
            for (way, free) in name::TURNS {
                if way == name::LINE {
                    match self.line(slice / 3 * 2)? {
                        None => continue,
                        Some(w) => {
                            let step = self.line_step();
                            self.record(step);
                            return Ok(w);
                        }
                    }
                }
                let found = if !free {
                    self.way = way;
                    self.stop = self.steps + slice;
                    self.won_line = false;
                    let res = loop {
                        let cap = low + gap;
                        let track = match &mut cases_capped {
                            Some((c, t)) if *c == cap => t,
                            slot => {
                                *slot = Some((cap, CaseTrack::Init(st.clone(), Some(cap))));
                                &mut slot.as_mut().unwrap().1
                            }
                        };
                        match self.run_case(track) {
                            Ok(Some(w)) if w.is_none() && cap <= top => {
                                low += gap;
                                gap *= 2;
                                self.least = Some(low);
                                cases_capped = None;
                            }
                            Ok(w) => break Ok(w),
                            Err(e) if e == TURN => {
                                let found = self.found.take();
                                self.won_line = found.is_some();
                                break Ok(found);
                            }
                            Err(e) => break Err(e),
                        }
                    };
                    self.stop = usize::MAX;
                    res?
                } else if way == name::CASES {
                    self.way = name::CASES;
                    self.stop = self.steps + slice;
                    self.run_case_turn(&mut cases_free)?
                } else {
                    if !W::LEAST || !may(Rule::Share) {
                        continue;
                    }
                    if shared.is_none() {
                        self.stop = usize::MAX;
                        shared = Some(self.shared(&st)?);
                        if let Some(sh) = shared.as_ref().unwrap() {
                            share_free = Some(CaseTrack::Init(sh.clone(), None));
                        }
                    }
                    let Some(track) = share_free.as_mut() else {
                        continue;
                    };
                    self.way = name::SHARE;
                    self.stop = self.steps + if slice > SLICE { 8 * slice } else { slice };
                    self.run_case_turn(track)?
                };
                if let Some(w) = found {
                    let step = if self.won_line {
                        self.line_step()
                    } else if way == name::SHARE {
                        FiniteStep::Share
                    } else {
                        FiniteStep::Cases
                    };
                    self.record(step);
                    return Ok(w);
                }
            }
            slice *= 2;
        }
    }

    /// No way of going on suits every question. They take turns, each longer
    /// than the last. What one has found out about a part stays true.
    fn turns(&mut self, st: State<W>, cap: Option<i64>) -> Result<W> {
        let (mut slice, mut shared) = (SLICE, None);
        let mut cases_track = CaseTrack::Init(st.clone(), cap);
        let mut share_track: Option<CaseTrack<W>> = None;
        self.set_out(&st, cap);
        let mut ways = [name::CASES, name::LINE, name::SHARE];
        loop {
            for way in ways {
                if way == name::LINE {
                    match self.line(slice / 3 * 2)? {
                        None => continue,
                        Some(w) => {
                            let step = self.line_step();
                            self.record(step);
                            return Ok(w);
                        }
                    }
                }
                let found = if way == name::CASES {
                    self.way = name::CASES;
                    self.stop = self.steps + slice;
                    self.run_case_turn(&mut cases_track)?
                } else {
                    if !W::LEAST || !may(Rule::Share) {
                        continue;
                    }
                    if shared.is_none() {
                        self.stop = usize::MAX;
                        shared = Some(self.shared(&st)?);
                        if let Some(sh) = shared.as_ref().unwrap() {
                            share_track = Some(CaseTrack::Init(sh.clone(), cap));
                        }
                    }
                    let Some(track) = share_track.as_mut() else {
                        continue;
                    };
                    self.way = name::SHARE;
                    self.stop = self.steps + if slice > SLICE { 8 * slice } else { slice };
                    self.run_case_turn(track)?
                };
                if let Some(w) = found {
                    let step = if self.won_line {
                        self.line_step()
                    } else if way == name::SHARE {
                        FiniteStep::Share
                    } else {
                        FiniteStep::Cases
                    };
                    self.record(step);
                    return Ok(w);
                }
            }
            ways.reverse();
            slice *= 2;
        }
    }

    /// Run one turn of a resumable `CaseTrack`, translating a winning `line`
    /// probe into `self.won_line = true` and resetting `self.stop`.
    fn run_case_turn(&mut self, track: &mut CaseTrack<W>) -> Result<Option<W>> {
        self.won_line = false;
        let out = match self.run_case(track) {
            Err(e) if e == TURN => {
                let found = self.found.take();
                self.won_line = found.is_some();
                Ok(found)
            }
            other => other,
        };
        self.stop = usize::MAX;
        out
    }

    /// Get ready to go along a line.
    fn set_out(&mut self, st: &State<W>, cap: Option<i64>) {
        let ready = || Box::new((st.clone(), cap, Track::New));
        self.line = may(Rule::Line).then(ready);
        (self.held, self.pause, self.won_line) = (0, self.steps + LOOK, false);
    }

    /// Go along the line for a turn of this length.
    fn line(&mut self, slice: usize) -> Result<Option<W>> {
        let Some(mut line) = self.line.take() else {
            return Ok(None);
        };
        let found = self.along(&line.0, line.1, &mut line.2, slice);
        self.line = Some(line);
        found
    }

    fn solve(&mut self, st: State<W>, cap: Option<i64>, changed: Option<usize>) -> Result<W> {
        let mut track = CaseTrack::Open {
            frames: vec![],
            pending: Some(CasePending::Solve(st, cap, changed)),
        };
        self.run_case(&mut track)?.ok_or_else(|| TURN.into())
    }

    /// Execute or resume a `Cases`/`Share` search iteratively up to `self.stop`.
    /// Returns `Ok(None)` when paused at a turn boundary so the next `slice *= 2`
    /// round continues from the exact saved frame without restarting from scratch.
    fn run_case(&mut self, track: &mut CaseTrack<W>) -> Result<Option<W>> {
        if matches!(track, CaseTrack::Init(..)) {
            let CaseTrack::Init(st, cap) = std::mem::replace(track, CaseTrack::Done) else {
                unreachable!()
            };
            *track = CaseTrack::Open {
                frames: vec![],
                pending: Some(CasePending::Solve(st, cap, None)),
            };
        } else if matches!(track, CaseTrack::Done) {
            return Ok(None);
        }
        let CaseTrack::Open { frames, pending } = track else {
            unreachable!()
        };
        let mut delivered: Option<W> = None;
        loop {
            // Propagate a completed child value up through parent frames first.
            if let Some(w) = delivered.take() {
                match frames.last_mut() {
                    None => {
                        *track = CaseTrack::Done;
                        return Ok(Some(w));
                    }
                    Some(CaseFrame::Split { total, .. }) => {
                        if w.is_none() {
                            frames.pop();
                            delivered = Some(W::none());
                        } else {
                            *total = total.times(&w);
                        }
                        continue;
                    }
                    Some(CaseFrame::Branch {
                        kinds,
                        index,
                        total,
                        room,
                        ..
                    }) => {
                        let n = kinds[*index - 1].2;
                        total.add(&if n > 1 { w.repeat(n) } else { w });
                        if W::LEAST {
                            if let Some(v) = total.cost() {
                                *room = Some(room.map_or(v, |r| r.min(v)));
                                if v == 0 {
                                    *index = kinds.len();
                                }
                            }
                        }
                        continue;
                    }
                }
            }
            // Pause cleanly between frames when the turn slice is reached.
            if self.steps > self.stop {
                return Ok(None);
            }
            // Process a pending `Solve` or `Part` entry.
            if let Some(item) = pending.take() {
                match item {
                    CasePending::Solve(mut st, cap, changed) => {
                        let size: usize =
                            st.cons.iter().map(Con::size).sum::<usize>() + st.pairs.len();
                        self.spend_budget(1 + size / 256)?;
                        if self.steps > self.pause {
                            let (before, stop) = (self.steps, self.stop);
                            self.pause = usize::MAX;
                            self.found = self.line(LOOK / 3 * 2)?;
                            if self.found.is_some() {
                                *pending = Some(CasePending::Solve(st, cap, changed));
                                return Err(TURN.into());
                            }
                            self.stop = stop.saturating_add(self.steps - before);
                        }
                        let sound = self.tidy(&mut st, cap, changed);
                        let toil = std::mem::take(&mut self.toil);
                        self.spend_budget(toil)?;
                        if !sound {
                            delivered = Some(W::none());
                            continue;
                        }
                        let mut total = W::unit();
                        let mut parts = self.split(st, &mut total);
                        parts.sort_by_key(|p| p.vars.len());
                        let lows: Vec<i64> = match cap {
                            Some(_) if parts.len() > 1 => {
                                parts.iter().map(|p| self.low(p, 1)).collect()
                            }
                            _ => vec![0; parts.len()],
                        };
                        let later: i64 = lows.iter().sum();
                        frames.push(CaseFrame::Split {
                            parts,
                            lows,
                            index: 0,
                            later,
                            total,
                            cap,
                        });
                    }
                    CasePending::Part(mut st, cap) => {
                        for (i, &v) in st.vars.iter().enumerate() {
                            self.place[v as usize] = i as u32;
                        }
                        if W::LEAST && st.cons.iter().any(Con::is_det) {
                            if may(Rule::Volume) {
                                match self.spread(&st, cap) {
                                    Ok(Some(w)) => {
                                        delivered = Some(w);
                                        continue;
                                    }
                                    Ok(None) => {}
                                    Err(e) if e == TURN => {
                                        *pending = Some(CasePending::Part(st, cap));
                                        return Ok(None);
                                    }
                                    Err(e) => return Err(e),
                                }
                            }
                            for c in &mut st.cons {
                                if let Con::Form(f) = c {
                                    let get = |v: u32| st.dom[self.place[v as usize] as usize];
                                    let steps = form::known(&f.steps, get, true);
                                    let steps =
                                        steps.unwrap_or_else(|n| vec![Step::Sum(n, vec![])]);
                                    *f = Rc::new(Form::new(f.op, f.rhs, steps));
                                }
                            }
                            *pending = Some(CasePending::Solve(st, cap, None));
                            continue;
                        }
                        self.net.draw(&st, &self.place);
                        let small = st.dom.iter().try_fold(1u32, |n, m| {
                            n.checked_mul(m.count_ones()).filter(|&n| n < 64)
                        });
                        let key: Option<Rc<[u8]>> = if small.is_some() || !may(Rule::Memory) {
                            self.classes.rank.clear();
                            None
                        } else {
                            self.spend_budget(self.net.size() / 1024)?;
                            let old = self.drawn.find(&self.net);
                            if let Some(w) = old.as_ref().and_then(|key| self.known(key, cap)) {
                                delivered = Some(w);
                                continue;
                            }
                            self.net.name(&mut self.classes, None, &[]);
                            match old {
                                None => {
                                    let key: Rc<[u8]> = self.classes.key[..].into();
                                    let all = self.usage.limits.table_bytes;
                                    let free = all.saturating_sub(self.live + self.held);
                                    self.drawn.keep(key.clone(), free.min(all / 16));
                                    if let Some(w) = self.known(&key, cap) {
                                        delivered = Some(w);
                                        continue;
                                    }
                                    Some(key)
                                }
                                old => old,
                            }
                        };
                        let before = self.steps;
                        let step = |i: u32| self.first[st.vars[i as usize] as usize];
                        let now = match self.way {
                            name::SHARE => (0..st.vars.len() as u32).map(step).min(),
                            _ => None,
                        };
                        let net = &self.net;
                        // Tarjan (1972) articulation-point (1-separator) priority:
                        // when a small-domain cut vertex splits the constraint graph into
                        // balanced subcomponents, branching on it triggers immediate
                        // multiplicative decomposition in `self.split`.
                        let ways = if self.way == name::CASES && now.is_none() {
                            if let Some(cut_v) = articulation_branch(&st, &self.place) {
                                bits(st.dom[cut_v])
                                    .map(|p| (cut_v as u32, 1u128 << p))
                                    .collect()
                            } else {
                                net.choose(&self.classes.rank, |_| true)
                            }
                        } else {
                            net.choose(&self.classes.rank, |i| now.is_none_or(|n| step(i) == n))
                        };
                        let mut kinds: Vec<(u32, Mask, u32)> = vec![];
                        for (i, m) in ways {
                            let twin = |k: &&mut (u32, Mask, u32)| {
                                k.1 == m
                                    && k.0 != i
                                    && net.twin(k.0, i)
                                    && may(Rule::Twins)
                                    && self.alike(&st, k.0, i)
                            };
                            match kinds.iter_mut().find(twin) {
                                Some(k) => k.2 += 1,
                                None => kinds.push((i, m, 1)),
                            }
                        }
                        let price = |&(i, m, _): &(u32, Mask, u32)| {
                            let g = st.gain[i as usize].as_ref();
                            g.and_then(|g| g[first(m)].cost()).unwrap_or(0)
                        };
                        if W::LEAST {
                            kinds.sort_by_key(price);
                        }
                        frames.push(CaseFrame::Branch {
                            st,
                            key,
                            before,
                            kinds,
                            index: 0,
                            total: W::none(),
                            cap,
                            room: cap,
                        });
                    }
                }
                continue;
            }
            // Advance the top frame on the stack.
            match frames.last_mut() {
                None => {
                    *track = CaseTrack::Done;
                    return Ok(Some(W::none()));
                }
                Some(CaseFrame::Split {
                    parts,
                    lows,
                    index,
                    later,
                    total,
                    cap,
                }) => {
                    if *index < parts.len() {
                        let i = *index;
                        *index += 1;
                        *later -= lows[i];
                        let room = cap.zip(total.cost()).map(|(c, t)| c - t - *later);
                        if room.is_some_and(|r| r <= 0) {
                            frames.pop();
                            delivered = Some(W::none());
                        } else {
                            let p = std::mem::take(&mut parts[i]);
                            *pending = Some(CasePending::Part(p, room));
                        }
                    } else {
                        let total = std::mem::replace(total, W::none());
                        let cap = *cap;
                        frames.pop();
                        if cap.zip(total.cost()).is_some_and(|(c, t)| t >= c) {
                            delivered = Some(W::none());
                        } else {
                            delivered = Some(total);
                        }
                    }
                }
                Some(CaseFrame::Branch {
                    st,
                    kinds,
                    index,
                    room,
                    ..
                }) => {
                    if *index < kinds.len() {
                        let (i, m, _) = kinds[*index];
                        *index += 1;
                        let mut next = st.clone();
                        next.dom[i as usize] &= m;
                        *pending = Some(CasePending::Solve(next, *room, Some(i as usize)));
                    } else {
                        let Some(CaseFrame::Branch {
                            key,
                            before,
                            total,
                            cap,
                            ..
                        }) = frames.pop()
                        else {
                            unreachable!()
                        };
                        if let Some(key) = key {
                            if self.big_cap.is_none() || !total.is_none() {
                                let exact = !W::LEAST || cap.is_none() || !total.is_none();
                                let value = if exact {
                                    total.clone()
                                } else {
                                    W::worth(cap.unwrap())
                                };
                                self.store(key, value, exact, self.steps.saturating_sub(before));
                            }
                        }
                        delivered = Some(total);
                    }
                }
            }
        }
    }

    /// Unknowns without conditions leave through `total`. The others fall
    /// into parts that share no condition.
    fn split(&mut self, st: State<W>, total: &mut W) -> Vec<State<W>> {
        let n = st.vars.len();
        let mut root: Vec<u32> = (0..n as u32).collect();
        let mut used = vec![false; n];
        for c in st.cons.iter().filter(|c| !c.implied()) {
            let mut head = None;
            c.each(|v| {
                let i = self.place[v as usize];
                used[i as usize] = true;
                let r = find(&mut root, i);
                let h = *head.get_or_insert(r);
                root[r as usize] = h;
            });
        }
        for p in &st.pairs {
            let (a, b) = (self.place[p.a as usize], self.place[p.b as usize]);
            used[a as usize] = true;
            used[b as usize] = true;
            let (x, y) = (find(&mut root, a), find(&mut root, b));
            root[x as usize] = y;
        }
        let mut parts: Vec<State<W>> = vec![];
        let mut which = vec![GONE; n];
        for (i, &v) in st.vars.iter().enumerate() {
            let m = st.dom[i];
            if m == 0 {
                continue;
            }
            let mut gain = st.gain[i].clone();
            if !used[i] {
                let w = st.weigh(i, m);
                *total = total.times(&w);
                continue;
            }
            if let Some(g) = &gain {
                let mut xs: Vec<W> = bits(m).map(|p| g[p].clone()).collect();
                let common = W::level(&mut xs);
                if common != W::unit() {
                    *total = total.times(&common);
                }
                gain = if xs.iter().all(|x| *x == W::unit()) {
                    None
                } else if common == W::unit() {
                    gain
                } else {
                    let mut new = vec![W::unit(); g.len()];
                    bits(m).zip(xs).for_each(|(p, x)| new[p] = x);
                    Some(Rc::new(new))
                };
            }
            let r = find(&mut root, i as u32) as usize;
            if which[r] == GONE {
                which[r] = parts.len() as u32;
                parts.push(State {
                    vars: vec![],
                    dom: vec![],
                    gain: vec![],
                    cons: vec![],
                    pairs: vec![],
                });
            }
            let part = &mut parts[which[r] as usize];
            part.vars.push(v);
            part.dom.push(m);
            part.gain.push(gain);
        }
        for c in st.cons {
            let mut v = 0;
            c.any(|u| {
                v = u;
                true
            });
            let r = find(&mut root, self.place[v as usize]);
            // What is implied anyway must not tie parts together.
            let apart = |u: u32| {
                let i = self.place[u as usize];
                !used[i as usize] || find(&mut root, i) != r
            };
            if !c.implied() || !c.any(apart) {
                parts[which[r as usize] as usize].cons.push(c);
            }
        }
        for p in st.pairs {
            let r = find(&mut root, self.place[p.a as usize]) as usize;
            parts[which[r] as usize].pairs.push(p);
        }
        if parts.len() > 1 {
            for c in parts.iter_mut().flat_map(|p| &mut p.cons) {
                if let Con::Row(r) = c {
                    if r.implied && !r.apart {
                        Rc::make_mut(r).apart = true;
                    }
                }
            }
        }
        parts
    }

    /// What was found out about the part with this name, if that is enough.
    fn known(&mut self, key: &[u8], cap: Option<i64>) -> Option<W> {
        let k = self.memo.get(key)?;
        let past = cap.zip(k.value.cost()).is_some_and(|(c, v)| v >= c);
        if !k.exact && !past {
            return None;
        }
        self.hits += 1;
        Some(if past { W::none() } else { k.value.clone() })
    }

    /// Does every condition stay the same when the two change places?
    fn alike(&self, st: &State<W>, i: u32, j: u32) -> bool {
        let (i, j) = (i as usize, j as usize);
        let (a, b, m) = (st.vars[i], st.vars[j], st.dom[i]);
        fn same<T: PartialEq>(x: Option<&T>, y: Option<&T>, eq: impl Fn(&T, &T) -> bool) -> bool {
            match (x, y) {
                (None, None) => true,
                (Some(x), Some(y)) => eq(x, y),
                _ => false,
            }
        }
        if m != st.dom[j] || st.gain[i] != st.gain[j] {
            return false;
        }
        let mut near: Vec<(u32, Vec<Mask>)> = vec![];
        let mut far = near.clone();
        for p in &st.pairs {
            for (v, near) in [(a, &mut near), (b, &mut far)] {
                if p.a == v || p.b == v {
                    let turn = if p.a == v { p.ok.clone() } else { p.back() };
                    let at = |i: usize| turn.get(i).copied().unwrap_or(0);
                    let to = if p.a == v { p.b } else { p.a };
                    let d = st.dom[self.place[to as usize] as usize];
                    near.push((to, bits(m).map(|i| at(i) & d).collect()));
                }
            }
        }
        near == far
            && st.cons.iter().all(|c| match c {
                Con::Row(r) => {
                    let find = |v: u32| r.terms.iter().find(|t| t.0 == v).map(|t| &t.1);
                    same(find(a), find(b), |x, y| bits(m).all(|p| x[p] == y[p]))
                }
                Con::Group(g) => {
                    let find = |v: u32| g.terms.iter().find(|t| t.0 == v).map(|t| &t.1);
                    same(find(a), find(b), |x, y| bits(m).all(|p| x[p] == y[p]))
                }
                c => !c.any(|v| v == a || v == b),
            })
    }

    /// Forget the parts that took the least work until the others fit.
    fn shrink(&mut self, limit: usize) {
        while self.live > limit {
            let mut costs: Vec<usize> = self.memo.values().map(|k| k.steps).collect();
            let mid = costs.len() / 2;
            let (_, &mut line, _) = costs.select_nth_unstable(mid);
            self.memo.retain(|_, k| k.steps > line);
            self.live = self.memo.keys().map(|k| k.len() + KEPT).sum();
        }
    }

    // The table is a memory aid. When it is full, forget what was cheapest
    // to find.
    fn store(&mut self, key: Rc<[u8]>, value: W, exact: bool, steps: usize) {
        let size = key.len() + KEPT;
        let limit = self.usage.limits.table_bytes - self.held - self.drawn.bytes;
        if size > limit / 4 {
            return;
        }
        if self.live + size > limit {
            self.shrink(limit / 2);
        }
        let known = Known {
            value,
            exact,
            steps,
        };
        if self.memo.insert(key, known).is_none() {
            self.live += size;
        }
        let _ = self.usage.table(self.live + self.held + self.drawn.bytes);
    }
}

/// Tarjan (1972) O(n + m) articulation-point (1-separator) detector on the primal
/// constraint graph. Returns a small-domain cut vertex (`2 <= |dom(v)| <= 4`) whose
/// removal splits the component into balanced subcomponents (`max_part <= 3/4 * n`).
fn articulation_branch<W>(st: &State<W>, place: &[u32]) -> Option<usize> {
    let n = st.vars.len();
    if n < 8 {
        return None;
    }
    let at = |v: u32| place[v as usize] as usize;
    let mut adj: Vec<Vec<usize>> = vec![vec![]; n];
    for p in &st.pairs {
        let (a, b) = (at(p.a), at(p.b));
        if a != b {
            adj[a].push(b);
            adj[b].push(a);
        }
    }
    let mut scope = Vec::new();
    for c in st.cons.iter().filter(|c| !c.implied()) {
        scope.clear();
        c.each(|v| scope.push(at(v)));
        scope.sort_unstable();
        scope.dedup();
        if scope.len() > 8 {
            // A wide global constraint already couples too many variables as a clique.
            return None;
        }
        for i in 0..scope.len() {
            for j in (i + 1)..scope.len() {
                adj[scope[i]].push(scope[j]);
                adj[scope[j]].push(scope[i]);
            }
        }
    }
    for row in &mut adj {
        row.sort_unstable();
        row.dedup();
    }
    // Iterative Tarjan DFS tracking subtree sizes to compute exact max-component size
    // when each articulation point is removed.
    let mut disc = vec![0usize; n];
    let mut low = vec![0usize; n];
    let mut sub = vec![1usize; n];
    let mut max_cut = vec![0usize; n];
    let mut cut_sum = vec![0usize; n];
    let mut is_art = vec![false; n];
    let mut root_children = vec![0usize; n];
    let mut time = 1usize;
    let mut stack: Vec<(usize, usize, usize)> = Vec::with_capacity(n);
    disc[0] = 1;
    low[0] = 1;
    stack.push((0, usize::MAX, 0));
    while let Some((u, parent, idx)) = stack.last_mut() {
        let (u, parent) = (*u, *parent);
        if *idx < adj[u].len() {
            let w = adj[u][*idx];
            *idx += 1;
            if w == parent {
                continue;
            }
            if disc[w] == 0 {
                time += 1;
                disc[w] = time;
                low[w] = time;
                if parent == usize::MAX {
                    root_children[u] += 1;
                }
                stack.push((w, u, 0));
            } else if disc[w] < disc[u] {
                low[u] = low[u].min(disc[w]);
            }
        } else {
            stack.pop();
            if parent != usize::MAX {
                sub[parent] += sub[u];
                low[parent] = low[parent].min(low[u]);
                if low[u] >= disc[parent] {
                    if parent != 0 {
                        is_art[parent] = true;
                    }
                    max_cut[parent] = max_cut[parent].max(sub[u]);
                    cut_sum[parent] += sub[u];
                }
            }
        }
    }
    if time < n {
        return None;
    }
    if root_children[0] >= 2 {
        is_art[0] = true;
    }
    let mut best: Option<((u32, usize, usize), usize)> = None;
    for v in 0..n {
        if !is_art[v] {
            continue;
        }
        let deg_dom = st.dom[v].count_ones();
        if !(2..=4).contains(&deg_dom) {
            continue;
        }
        let rest = n.saturating_sub(1 + cut_sum[v]);
        let largest = max_cut[v].max(rest);
        if largest * 4 > 3 * n {
            continue;
        }
        let score = (deg_dom, largest, v);
        if best.is_none_or(|(b, _)| score < b) {
            best = Some((score, v));
        }
    }
    best.map(|(_, v)| v)
}

/// The one that stands for all that are tied to this one.
fn find(root: &mut [u32], mut i: u32) -> u32 {
    while root[i as usize] != i {
        root[i as usize] = root[root[i as usize] as usize];
        i = root[i as usize];
    }
    i
}

/// Put a pair in its place. Two about the same unknowns become one.
fn insert(pairs: &mut Vec<(Rc<Pair>, u32)>, p: Pair) {
    let p = p.turned();
    match pairs.binary_search_by_key(&(p.a, p.b), |q| (q.0.a, q.0.b)) {
        Ok(i) => {
            let ok = pairs[i]
                .0
                .ok
                .iter()
                .zip(&p.ok)
                .map(|(x, y)| x & y)
                .collect();
            pairs[i] = (Rc::new(Pair { ok, ..p }), 0);
        }
        Err(i) => pairs.insert(i, (Rc::new(p), 0)),
    }
}

impl<W: Weight> State<W> {
    /// What some positions of one unknown weigh together.
    fn weigh(&self, i: usize, m: Mask) -> W {
        let mut w = W::none();
        for p in bits(m) {
            match &self.gain[i] {
                None => w.add(&W::unit()),
                Some(g) => w.add(&g[p]),
            }
        }
        w
    }
}

/// Add a term. Two terms of the same unknown become one.
fn add(terms: &mut Vec<(u32, List)>, v: u32, xs: List) {
    match terms.iter_mut().find(|t| t.0 == v) {
        Some(t) => {
            let n = t.1.len().max(xs.len());
            let get = |l: &List, i: usize| l.get(i).copied().unwrap_or(0);
            t.1 = (0..n).map(|i| get(&t.1, i) + get(&xs, i)).collect();
        }
        None => terms.push((v, xs)),
    }
}
