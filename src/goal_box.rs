//! The least value over all natural numbers. If the conditions keep every
//! unknown below some number once the value is small, each small value leaves
//! a finite question. The first one with an answer has the least.
use super::{Answer, Domain, Goal, Graph, Id, Node, Problem, Result};
use crate::{
    goal::{BoundDirection, BoundIdentity, ResourceUsage},
    Rational,
};
use num_integer::Roots;

/// The least and the greatest value, as far as they are known.
type Span = (Option<i128>, Option<i128>);

/// The first tries end here. Each next one goes eight times as far.
const FIRST: i128 = 7;
const WIDEST: i128 = 4096;
const ROUNDS: usize = 64;

impl Graph {
    /// Does a bound on the value bound every unknown?
    pub(super) fn closed(&self, goal: Goal) -> bool {
        goal == Goal::Minimum && self.under(FIRST).is_some()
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
        let mut top = FIRST;
        // Everything up to here is ruled out.
        let mut past = None;
        while let Some(spans) = self.under(top) {
            if let Some(spans) = spans {
                if spans
                    .iter()
                    .any(|(a, b)| b - a >= WIDEST || *b > i32::MAX.into())
                {
                    break;
                }
                let mut g = Self {
                    nodes: self.nodes.clone(),
                    domains: (spans.iter())
                        .map(|&(a, b)| Domain::Finite((a as i32..=b as i32).collect()))
                        .collect(),
                    rows: self.rows.clone(),
                    distinct: self.distinct.clone(),
                    target: self.target,
                    witness: true,
                    ..Self::default()
                };
                let cap = g.nodes.insert_full(Node::Num(top)).0;
                g.rows.push((g.target, "<=", cap));
                match g.choices(p, left, usage) {
                    Ok(Answer::Extremum { value, example, .. }) => {
                        return Ok(Some(Answer::Extremum {
                            value,
                            example,
                            weights: vec![],
                            identity: Some(BoundIdentity::Sublevel),
                        }))
                    }
                    Ok(_) => {}
                    Err(e) => {
                        let outside = Rational::from_integer((top + 1).into());
                        let inside = usage.proved.take().map(|(_, v)| v.min(outside));
                        usage.proved = inside.max(past).map(|v| (BoundDirection::Lower, v));
                        return Err(e);
                    }
                }
            }
            past = Some(Rational::from_integer((top + 1).into()));
            top = 8 * top + 7;
        }
        Ok(None)
    }

    /// The range of every unknown if the target is at most `top`. Outer None:
    /// some unknown has no end. Inner None: the conditions rule it out.
    #[allow(clippy::type_complexity)]
    fn under(&self, top: i128) -> Option<Option<Vec<(i128, i128)>>> {
        if self.domains.is_empty() || self.domains.iter().any(|d| *d != Domain::Natural) {
            return None;
        }
        // An unknown that nothing reads can stay zero.
        let mut read = vec![false; self.nodes.len()];
        (self.nodes.iter()).for_each(|n| n.args(|i| read[i] = true));
        let ends = self.rows.iter().flat_map(|r| [r.0, r.2]);
        let ends = ends.chain(self.distinct.iter().copied());
        ends.chain([self.target]).for_each(|i| read[i] = true);
        let mut span: Vec<Span> = (self.nodes.iter())
            .enumerate()
            .map(|(i, n)| match n {
                Node::Var(_) if !read[i] => (Some(0), Some(0)),
                Node::Var(_) => (Some(0), None),
                Node::Num(a) => (Some(*a), Some(*a)),
                _ => (None, None),
            })
            .collect();
        span[self.target].1 = Some(top);
        for _ in 0..ROUNDS {
            let before = span.clone();
            for (i, n) in self.nodes.iter().enumerate() {
                let s = n.span(&span);
                meet(&mut span, i, s);
            }
            for &(a, op, b) in &self.rows {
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
            for (i, n) in self.nodes.iter().enumerate().rev() {
                n.back(i, &mut span);
            }
            if span
                .iter()
                .any(|s| matches!(s, (Some(a), Some(b)) if a > b))
            {
                return Some(None);
            }
            if span == before {
                break;
            }
        }
        (0..self.domains.len())
            .map(|i| span[i].0.zip(span[i].1))
            .collect::<Option<Vec<_>>>()
            .map(Some)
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

impl Node {
    /// The range that the arguments allow.
    fn span(&self, span: &[Span]) -> Span {
        let natural = |i: Id| span[i].0.is_some_and(|x| x >= 0);
        match *self {
            Node::Binary('+', a, b) => (sum(span[a].0, span[b].0), sum(span[a].1, span[b].1)),
            Node::Binary('-', a, b) => (less(span[a].0, span[b].1), less(span[a].1, span[b].0)),
            Node::Binary('*', a, b) if natural(a) && natural(b) => {
                let times = |x: Option<i128>, y: Option<i128>| x?.checked_mul(y?);
                (times(span[a].0, span[b].0), times(span[a].1, span[b].1))
            }
            Node::Power(a, k) if natural(a) => {
                let power = |x: Option<i128>| x?.checked_pow(k);
                (power(span[a].0), power(span[a].1))
            }
            Node::Power(_, k) if k % 2 == 0 => (Some(0), None),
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
                    if let ((Some(0..), _), Some(least @ 1..), Some(h @ 0..)) =
                        (span[x], span[y].0, high)
                    {
                        meet(span, x, (None, Some(h / least)));
                    }
                }
            }
            Node::Power(a, k @ 1..) => {
                if let (Some(0..), Some(h @ 0..)) = (span[a].0, high) {
                    meet(span, a, (None, Some(h.nth_root(k))));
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
