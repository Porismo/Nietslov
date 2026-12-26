//! The best value over whole numbers. Ranges carried through every row bound
//! each unknown once the value is bounded, so each bound on the value leaves
//! a finite question, and the first one with an answer holds the best value.
//! A product that has to be zero splits the question in two, and so does a
//! factor that can be zero while its product is bounded. Where a box cannot
//! be listed, the unknowns that one row fixes are taken from it instead.
use super::{Answer, Domain, Goal, Graph, Id, Node, Problem, Result, EXHAUSTED};
use crate::{
    goal::{
        rules::{may, Rule},
        squares::metered,
        BoundDirection, BoundIdentity, ResourceUsage,
    },
    Rational,
};
use indexmap::IndexSet;
use num_bigint::BigInt;
use num_integer::{Integer, Roots};

#[path = "goal_join.rs"]
mod join;

/// The least and the greatest value, as far as they are known.
type Span = (Option<i128>, Option<i128>);
type Row = (Id, &'static str, Id);

/// The first bound on the value lies this far from the best value the rows
/// allow. Each next one lies eight times as far.
const FIRST: i128 = 7;
/// The most values of one unknown that a finite question lists.
const WIDEST: i128 = 1 << 16;
/// A box is listed row by row at once if that takes at most so many choices.
const QUICK: i128 = 1 << 14;
const ROUNDS: usize = 64;
/// So many products that have to be zero split one question at most.
const SPLITS: usize = 8;

impl Graph {
    /// Whole unknowns and a best value: the search below applies.
    pub(in crate::goal) fn closed(&self, goal: Goal) -> bool {
        matches!(goal, Goal::Minimum | Goal::Maximum)
            && !self.domains.is_empty()
            && (self.domains.iter()).all(|d| matches!(d, Domain::Natural | Domain::Integer))
    }

    pub(super) fn boxed(
        &self,
        p: &Problem,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<Option<Answer>> {
        if !self.closed(p.task) {
            return Ok(None);
        }
        let mut nodes = self.nodes.clone();
        let answer = self.settle(p, &mut nodes, self.rows.clone(), SPLITS, left, usage)?;
        Ok(answer.map(|a| match a {
            Answer::Extremum { value, example, .. } => Answer::Extremum {
                value,
                example,
                weights: vec![],
                identity: Some(BoundIdentity::Sublevel),
            },
            a => a,
        }))
    }

    /// The best value under these rows, Empty if no point meets them, or
    /// None if the search cannot tell.
    fn settle(
        &self,
        p: &Problem,
        nodes: &mut IndexSet<Node>,
        rows: Vec<Row>,
        splits: usize,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<Option<Answer>> {
        let max = p.task == Goal::Maximum;
        let Some(all) = metered(left, |left| self.spans(nodes, &rows, &[], left))? else {
            return Ok(Some(Answer::Empty));
        };
        if self.bounded(&all) {
            return self.searched(p, nodes, &rows, &all, left, usage).map(Some);
        }
        if let Some((a, b)) = zero_product(nodes, &all).filter(|_| splits > 0) {
            let zero = nodes.insert_full(Node::Num(0)).0;
            let cases = [a, b].map(|f| with(&rows, (f, "=", zero))).into();
            return self.either(p, nodes, cases, splits, left, usage);
        }
        let side = if max {
            all[self.target].1
        } else {
            all[self.target].0
        };
        let (op, toward) = if max { (">=", -1) } else { ("<=", 1) };
        // Every value beyond this one is ruled out.
        let mut past = None;
        // A factor that can be zero, of a product with both ends whose other
        // factor has an end missing.
        let mut free = None;
        // Where the box could not be listed, and the last one listed.
        let (mut stuck, mut searched) = (None, 0);
        let mut reach = FIRST;
        while let Some(cap) = side.unwrap_or(0).checked_add(toward * reach) {
            let end = nodes.insert_full(Node::Num(cap)).0;
            let mut capped = rows.clone();
            capped.push((self.target, op, end));
            match metered(left, |left| self.spans(nodes, &capped, &[], left)) {
                Ok(Some(s)) if !self.bounded(&s) => {
                    free = free_factor(nodes, &s).map(|f| (f, s[f]));
                    stuck = Some(reach);
                    break;
                }
                Ok(Some(s)) => match self.searched(p, nodes, &capped, &s, left, usage) {
                    Ok(a @ Answer::Extremum { .. }) => return Ok(Some(a)),
                    Ok(_) => {}
                    Err(e) => return Err(stopped(e, max, cap, past, usage)),
                },
                Ok(None) => {}
                Err(e) => return Err(stopped(e, max, cap, past, usage)),
            }
            past = Some(cap);
            searched = reach;
            if !max && splits == SPLITS {
                usage.excluded_through = Some(cap.to_string());
            }
            reach = match grow(reach) {
                Some(r) => r,
                None => break,
            };
        }
        // When the rows fix the best value, one point that reaches it is
        // enough. Look for one in ever larger boxes.
        if let Some(best) = side {
            let end = nodes.insert_full(Node::Num(best)).0;
            let fixed = with(&rows, (self.target, "=", end));
            let mut reach = FIRST;
            while reach < WIDEST {
                let clip: Vec<_> = (self.unknowns(nodes).iter())
                    .map(|&i| (i, around(all[i], reach)))
                    .collect();
                if let Some(s) = metered(left, |left| self.spans(nodes, &fixed, &clip, left))? {
                    if !self.bounded(&s) {
                        break;
                    }
                    if let a @ Answer::Extremum { .. } =
                        self.searched(p, nodes, &fixed, &s, left, usage)?
                    {
                        return Ok(Some(a));
                    }
                }
                reach = 8 * reach + 7;
            }
        }
        // Where that factor is not zero, the product bounds the other one.
        if let Some((f, span)) = free.filter(|_| splits > 0) {
            let zero = nodes.insert_full(Node::Num(0)).0;
            let one = nodes.insert_full(Node::Num(1)).0;
            let mut cases = vec![with(&rows, (f, "=", zero)), with(&rows, (f, ">=", one))];
            if span.0.is_none_or(|a| a < 0) {
                let minus = nodes.insert_full(Node::Num(-1)).0;
                cases.push(with(&rows, (f, "<=", minus)));
            }
            if let Some(a) = self.either(p, nodes, cases, splits, left, usage)? {
                return Ok(Some(a));
            }
        }
        match stuck {
            Some(stuck) if may(Rule::Join) => {
                let from = (searched, stuck, past);
                metered(left, |left| {
                    self.joined(p, nodes, &rows, side, from, splits, left, usage)
                })
            }
            _ => Ok(None),
        }
    }

    /// The bound on the value grows on from the box that could not be listed,
    /// with the unknowns that one row fixes taken from it. Where even then a
    /// box is too large, the bound grows in finer steps.
    #[allow(clippy::too_many_arguments)]
    fn joined(
        &self,
        p: &Problem,
        nodes: &mut IndexSet<Node>,
        rows: &[Row],
        side: Option<i128>,
        (mut last, mut reach, mut past): (i128, i128, Option<i128>),
        splits: usize,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<Option<Answer>> {
        let max = p.task == Goal::Maximum;
        let (op, toward) = if max { (">=", -1) } else { ("<=", 1) };
        while let Some(cap) = side.unwrap_or(0).checked_add(toward * reach) {
            let end = nodes.insert_full(Node::Num(cap)).0;
            let capped = with(rows, (self.target, op, end));
            let found = match self.spans(nodes, &capped, &[], left) {
                Ok(Some(s)) => match self.plan(nodes, &capped, &s) {
                    join::Planned::Never => return Ok(None),
                    join::Planned::Large => {
                        // Half as far beyond the last box that was listed.
                        let finer = last + (reach - last) / 2;
                        if finer <= last {
                            return Ok(None);
                        }
                        reach = finer;
                        continue;
                    }
                    join::Planned::Ready(plan) => self.join(p, nodes, &plan, left, usage),
                },
                Ok(None) => Ok(Some(Answer::Empty)),
                Err(e) => Err(e),
            };
            match found {
                Ok(Some(a @ Answer::Extremum { .. })) => return Ok(Some(a)),
                Ok(Some(_)) => {}
                Ok(None) => return Ok(None),
                Err(e) => return Err(stopped(e, max, cap, past, usage)),
            }
            past = Some(cap);
            if !max && splits == SPLITS {
                usage.excluded_through = Some(cap.to_string());
            }
            last = reach;
            reach = match grow(reach) {
                Some(r) => r,
                None => return Ok(None),
            };
        }
        Ok(None)
    }

    /// The best value over cases that together hold every point.
    fn either(
        &self,
        p: &Problem,
        nodes: &mut IndexSet<Node>,
        cases: Vec<Vec<Row>>,
        splits: usize,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<Option<Answer>> {
        let max = p.task == Goal::Maximum;
        let mut best = Answer::Empty;
        for rows in cases {
            match self.settle(p, nodes, rows, splits - 1, left, usage) {
                Ok(Some(a)) => best = better(max, best, a),
                Ok(None) => return Ok(None),
                // A bound inside one case says nothing about the others.
                Err(e) => {
                    usage.proved = None;
                    return Err(e);
                }
            }
        }
        Ok(Some(best))
    }

    /// The node of each unknown, in order.
    fn unknowns(&self, nodes: &IndexSet<Node>) -> Vec<Id> {
        (0..self.domains.len())
            .map(|j| nodes.get_index_of(&Node::Var(j)).unwrap_or(usize::MAX))
            .collect()
    }

    /// Does every unknown have both ends close enough to list?
    fn bounded(&self, span: &[Span]) -> bool {
        self.unknowns_in(span).iter().all(|s| {
            matches!(*s, Some((Some(a), Some(b)))
                if b - a < WIDEST && a >= i32::MIN.into() && b <= i32::MAX.into())
        })
    }

    fn unknowns_in(&self, span: &[Span]) -> Vec<Option<Span>> {
        (0..self.domains.len())
            .map(|j| {
                (span.iter().zip(&self.nodes)).find_map(|(s, n)| (*n == Node::Var(j)).then_some(*s))
            })
            .collect()
    }

    /// The best value in a box, or Empty. An unknown that a row gives, such as
    /// n in n = a^4 + b^4, need not be listed, so a short list of the others
    /// goes first.
    fn searched(
        &self,
        p: &Problem,
        nodes: &IndexSet<Node>,
        rows: &[Row],
        span: &[Span],
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<Answer> {
        if may(Rule::Join) {
            let plan = match self.plan(nodes, rows, span) {
                join::Planned::Ready(plan) if plan.size() <= QUICK => Some(plan),
                _ => None,
            };
            if let Some(plan) = plan {
                // It usually takes a third of this, whatever is left.
                let mut own = (2 + plan.size() as usize / 32).min(*left);
                *left -= own;
                let found = metered(&mut own, |own| self.join(p, nodes, &plan, own, usage));
                *left += own;
                if let Ok(Some(a)) = found {
                    return Ok(a);
                }
            }
        }
        self.finite(p, nodes, rows, span, left, usage)
    }

    /// The same as one finite question.
    fn finite(
        &self,
        p: &Problem,
        nodes: &IndexSet<Node>,
        rows: &[Row],
        span: &[Span],
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<Answer> {
        let domains = (self.unknowns(nodes).iter())
            .map(|&i| match span[i] {
                (Some(a), Some(b)) => Domain::Finite((a as i64..=b as i64).collect()),
                _ => unreachable!("a listed unknown has both ends"),
            })
            .collect();
        let g = Self {
            nodes: nodes.clone(),
            domains,
            rows: rows.to_vec(),
            distinct: self.distinct.clone(),
            target: self.target,
            witness: true,
            ..Self::default()
        };
        g.choices(p, left, usage)
    }

    /// The range of every node under the rows and the given ranges, or None
    /// if they rule out every point. It counts single operations.
    fn spans(
        &self,
        nodes: &IndexSet<Node>,
        rows: &[Row],
        clip: &[(Id, Span)],
        left: &mut usize,
    ) -> Result<Option<Vec<Span>>> {
        // An unknown that nothing reads can stay at its least value.
        let mut read = vec![false; nodes.len()];
        (nodes.iter()).for_each(|n| n.args(|i| read[i] = true));
        let ends = rows.iter().flat_map(|r| [r.0, r.2]);
        let ends = ends.chain(self.distinct.iter().copied());
        ends.chain([self.target]).for_each(|i| read[i] = true);
        let mut span: Vec<Span> = (nodes.iter().enumerate())
            .map(|(i, n)| match n {
                Node::Var(j) => {
                    let least = (self.domains[*j] == Domain::Natural).then_some(0);
                    match read[i] {
                        true => (least, None),
                        false => (Some(0), Some(0)),
                    }
                }
                Node::Num(a) => (Some(*a), Some(*a)),
                _ => (None, None),
            })
            .collect();
        for &(i, s) in clip {
            meet(&mut span, i, s);
        }
        for _ in 0..ROUNDS {
            *left = left
                .checked_sub(nodes.len() + rows.len())
                .ok_or(EXHAUSTED)?;
            let before = span.clone();
            for (i, n) in nodes.iter().enumerate() {
                let s = n.span(&span);
                meet(&mut span, i, s);
            }
            for &(a, op, b) in rows {
                let (x, y, step) = match op {
                    "<" => (a, b, 1),
                    "<=" => (a, b, 0),
                    ">" => (b, a, 1),
                    ">=" => (b, a, 0),
                    "=" => {
                        let (s, t) = (span[a], span[b]);
                        meet(&mut span, a, t);
                        meet(&mut span, b, s);
                        continue;
                    }
                    _ => continue,
                };
                let (low, high) = (sum(span[x].0, Some(step)), less(span[y].1, Some(step)));
                meet(&mut span, x, (None, high));
                meet(&mut span, y, (low, None));
            }
            for (i, n) in nodes.iter().enumerate().rev() {
                n.back(i, &mut span);
            }
            if (span.iter()).any(|s| matches!(s, (Some(a), Some(b)) if a > b)) {
                return Ok(None);
            }
            if span == before {
                break;
            }
        }
        Ok(Some(span))
    }
}

/// The bound that a stopped search still proves, beyond the last value
/// ruled out in full and the one ruled out inside the box.
fn stopped(
    e: String,
    max: bool,
    cap: i128,
    past: Option<i128>,
    usage: &mut ResourceUsage,
) -> String {
    // Exact, so that no end wraps around.
    let q = |v: i128, by: i8| Rational::from_integer(BigInt::from(v) + by);
    let inside = usage.proved.take().map(|(_, v)| v);
    usage.proved = if max {
        let inside = inside.map(|v| v.max(q(cap, -1)));
        let past = past.map(|v| q(v, -1));
        match (inside, past) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        }
        .map(|v| (BoundDirection::Upper, v))
    } else {
        let inside = inside.map(|v| v.min(q(cap, 1)));
        inside
            .max(past.map(|v| q(v, 1)))
            .map(|v| (BoundDirection::Lower, v))
    };
    e
}

/// The next distance of the bound on the value: eight times as far.
fn grow(reach: i128) -> Option<i128> {
    Some(reach.checked_mul(8)?.checked_add(7)?).filter(|&r| r <= i32::MAX.into())
}

/// The rows and one more.
fn with(rows: &[Row], row: Row) -> Vec<Row> {
    let mut rows = rows.to_vec();
    rows.push(row);
    rows
}

/// Can be zero and something else.
fn open(s: Span) -> bool {
    s != (Some(0), Some(0)) && s.0 <= Some(0) && s.1.is_none_or(|b| b >= 0)
}

/// A factor that can be zero of a product with both ends, whose other
/// factor has an end missing.
fn free_factor(nodes: &IndexSet<Node>, span: &[Span]) -> Option<Id> {
    let ends = |s: Span| s.0.is_some() && s.1.is_some();
    nodes.iter().enumerate().find_map(|(i, n)| match *n {
        Node::Binary('*', a, b) if ends(span[i]) => [(a, b), (b, a)]
            .into_iter()
            .find(|&(f, g)| open(span[f]) && !ends(span[g]))
            .map(|(f, _)| f),
        _ => None,
    })
}

/// A product that has to be zero, with each factor able to be zero and
/// something else.
fn zero_product(nodes: &IndexSet<Node>, span: &[Span]) -> Option<(Id, Id)> {
    nodes.iter().enumerate().find_map(|(i, n)| match *n {
        Node::Binary('*', a, b)
            if span[i] == (Some(0), Some(0)) && open(span[a]) && open(span[b]) =>
        {
            Some((a, b))
        }
        _ => None,
    })
}

/// The better answer for the goal. A point beats none.
fn better(max: bool, a: Answer, b: Answer) -> Answer {
    let value = |a: &Answer| match a {
        Answer::Extremum { value, .. } => value.parse::<Rational>().ok(),
        _ => None,
    };
    match (value(&a), value(&b)) {
        (Some(x), Some(y)) if (y > x) == max && y != x => b,
        (None, _) => b,
        _ => a,
    }
}

/// So far around a known end, or around zero if there is none.
fn around((a, b): Span, reach: i128) -> Span {
    match (a, b) {
        (Some(a), _) => (Some(a), Some(a.saturating_add(reach))),
        (None, Some(b)) => (Some(b.saturating_sub(reach)), Some(b)),
        (None, None) => (Some(-reach), Some(reach)),
    }
}

/// Both ranges hold.
fn meet(span: &mut [Span], i: Id, s: Span) {
    let old = &mut span[i];
    old.0 = old.0.max(s.0);
    old.1 = match (old.1, s.1) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    };
}

fn sum(a: Option<i128>, b: Option<i128>) -> Option<i128> {
    a?.checked_add(b?)
}
fn less(a: Option<i128>, b: Option<i128>) -> Option<i128> {
    a?.checked_sub(b?)
}

/// An end of a range: no lower end lies below every number, no upper end
/// above every number.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum End {
    Below,
    At(i128),
    Above,
}

fn lower(x: Option<i128>) -> End {
    x.map_or(End::Below, End::At)
}
fn upper(x: Option<i128>) -> End {
    x.map_or(End::Above, End::At)
}
fn number(e: End) -> Option<i128> {
    match e {
        End::At(x) => Some(x),
        _ => None,
    }
}

/// Zero times any number is zero. A product too large to hold has no end.
fn times(a: End, b: End) -> End {
    use End::*;
    match (a, b) {
        (At(0), _) | (_, At(0)) => At(0),
        (At(x), At(y)) => x
            .checked_mul(y)
            .map_or(if (x < 0) == (y < 0) { Above } else { Below }, At),
        (At(x), e) | (e, At(x)) => {
            if (x > 0) == (e == Above) {
                Above
            } else {
                Below
            }
        }
        (x, y) => {
            if x == y {
                Above
            } else {
                Below
            }
        }
    }
}

fn product(a: Span, b: Span) -> Span {
    let ends = [lower(a.0), upper(a.1)]
        .into_iter()
        .flat_map(|x| [times(x, lower(b.0)), times(x, upper(b.1))]);
    let (low, high) = ends.fold((End::Above, End::Below), |(l, h), e| (l.min(e), h.max(e)));
    (number(low), number(high))
}

fn power((a, b): Span, k: u32) -> Span {
    let raise = |e: End| match e {
        End::At(x) => x.checked_pow(k).map_or(
            if x < 0 && k % 2 == 1 {
                End::Below
            } else {
                End::Above
            },
            End::At,
        ),
        End::Below if k % 2 == 1 => End::Below,
        _ => End::Above,
    };
    let (low, high) = (raise(lower(a)), raise(upper(b)));
    if k == 0 {
        (Some(1), Some(1))
    } else if k % 2 == 1 || a.is_some_and(|x| x >= 0) {
        (number(low), number(high))
    } else if b.is_some_and(|x| x <= 0) {
        (number(high), number(low))
    } else {
        (Some(0), number(low.max(high)))
    }
}

/// The greatest whole number whose kth power is at most n, for odd k also
/// below zero.
fn floor_root(n: i128, k: u32) -> Option<i128> {
    if n >= 0 {
        Some(n.nth_root(k))
    } else if k % 2 == 1 {
        ceil_root(n.checked_neg()?, k).map(|r| -r)
    } else {
        None
    }
}
fn ceil_root(n: i128, k: u32) -> Option<i128> {
    if n >= 0 {
        let r = n.nth_root(k);
        Some(if r.checked_pow(k) == Some(n) {
            r
        } else {
            r + 1
        })
    } else if k % 2 == 1 {
        floor_root(n.checked_neg()?, k).map(|r| -r)
    } else {
        None
    }
}

impl Node {
    /// The range that the arguments allow.
    fn span(&self, span: &[Span]) -> Span {
        match *self {
            Node::Binary('+', a, b) => (sum(span[a].0, span[b].0), sum(span[a].1, span[b].1)),
            Node::Binary('-', a, b) => (less(span[a].0, span[b].1), less(span[a].1, span[b].0)),
            Node::Binary('*', a, b) => product(span[a], span[b]),
            Node::Power(a, k) => power(span[a], k),
            Node::Binary('>', a, b) => (
                span[a].0.max(span[b].0),
                span[a].1.zip(span[b].1).map(|(x, y)| x.max(y)),
            ),
            Node::Binary('<', a, b) => {
                let high = [span[a].1, span[b].1].into_iter().flatten().min();
                (span[a].0.zip(span[b].0).map(|(x, y)| x.min(y)), high)
            }
            _ => (None, None),
        }
    }

    /// The range of the arguments that the value allows.
    fn back(&self, i: Id, span: &mut [Span]) {
        let (low, high) = span[i];
        match *self {
            Node::Binary('+', a, b) => {
                for (x, y) in [(a, b), (b, a)] {
                    let s = (less(low, span[y].1), less(high, span[y].0));
                    meet(span, x, s);
                }
            }
            Node::Binary('-', a, b) => {
                let s = (sum(low, span[b].0), sum(high, span[b].1));
                meet(span, a, s);
                let s = (less(span[a].0, high), less(span[a].1, low));
                meet(span, b, s);
            }
            Node::Binary('*', a, b) => {
                for (x, y) in [(a, b), (b, a)] {
                    divide(span, x, y, (low, high));
                }
            }
            Node::Power(a, k @ 1..) => {
                if k % 2 == 1 {
                    let s = (
                        low.and_then(|l| ceil_root(l, k)),
                        high.and_then(|h| floor_root(h, k)),
                    );
                    meet(span, a, s);
                    return;
                }
                if let Some(r) = high.and_then(|h| floor_root(h, k)) {
                    meet(span, a, (Some(-r), Some(r)));
                }
                // A positive power keeps a root of known sign away from zero.
                if let Some(r) = low.filter(|&l| l > 0).and_then(|l| ceil_root(l, k)) {
                    match span[a] {
                        (Some(0..), _) => meet(span, a, (Some(r), None)),
                        (_, Some(..=0)) => meet(span, a, (None, Some(-r))),
                        _ => {}
                    }
                }
            }
            Node::Binary('>', a, b) => {
                meet(span, a, (None, high));
                meet(span, b, (None, high));
            }
            Node::Binary('<', a, b) => {
                meet(span, a, (low, None));
                meet(span, b, (low, None));
            }
            _ => {}
        }
    }
}

/// The range of x where x times y lies between low and high.
fn divide(span: &mut [Span], x: Id, y: Id, (low, high): Span) {
    // A product that cannot be zero has no factor zero.
    if low.is_some_and(|l| l > 0) || high.is_some_and(|h| h < 0) {
        match span[x] {
            (Some(0), _) => meet(span, x, (Some(1), None)),
            (_, Some(0)) => meet(span, x, (None, Some(-1))),
            _ => {}
        }
    }
    let (c, d) = span[y];
    // Division by a known number is exact.
    if let (Some(c), true) = (c, c == d && c != Some(0)) {
        let (l, h) = if c > 0 { (low, high) } else { (high, low) };
        let s = (
            l.and_then(|v| ceil_div(v, c)),
            h.and_then(|v| floor_div(v, c)),
        );
        meet(span, x, s);
        return;
    }
    // Away from zero, x is at most as large as the product over the least y.
    let least = match (c, d) {
        (Some(c @ 1..), _) => c,
        (_, Some(d @ ..=-1)) => d.checked_neg().unwrap_or(i128::MAX),
        _ => return,
    };
    if let (Some(l), Some(h)) = (low, high) {
        if let Ok(size) = i128::try_from(l.unsigned_abs().max(h.unsigned_abs())) {
            let r = size / least;
            meet(span, x, (Some(-r), Some(r)));
        }
    }
    if span[x].0.is_some_and(|v| v >= 0) && c.is_some_and(|c| c > 0) {
        if let Some(h @ 0..) = high {
            meet(span, x, (None, Some(h / least)));
        }
        // A positive product of known signs needs x large enough.
        if let (Some(l @ 1..), Some(t @ 1..)) = (low, d) {
            meet(span, x, (ceil_div(l, t), None));
        }
    }
}

fn floor_div(a: i128, b: i128) -> Option<i128> {
    (b != 0).then(|| Integer::div_floor(&a, &b))
}
fn ceil_div(a: i128, b: i128) -> Option<i128> {
    floor_div(a.checked_neg()?, b)?.checked_neg()
}
