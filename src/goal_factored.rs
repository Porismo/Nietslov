//! Preserve the observation when expanding every named expression into
//! polynomial coordinates would exceed the dense reader's limits.
use super::{model, space, Expr, Goal, Problem, ReadMode, LIMIT, SYNTAX};
use crate::{
    goal::{
        rules::{may, Rule},
        squares::{self, Ring, Statement, Terms},
        Answer, IndexTrial, ResourceUsage, Trial,
    },
    Int, Rational as Q, Result,
};
use indexmap::IndexSet;
use num_traits::{One, ToPrimitive, Zero};
use serde::Serialize;
use std::collections::{BTreeSet, HashSet};

#[path = "goal_affine_program.rs"]
mod affine_program;
#[path = "goal_alike.rs"]
mod alike;
pub(in crate::goal) use affine_program::{cheapest, corner_solve, CornerOutcome};
#[path = "goal_box.rs"]
mod boxes;
#[path = "goal_choices.rs"]
mod choices;
#[path = "goal_inner.rs"]
pub(in crate::goal) mod inner;
#[path = "goal_listing.rs"]
mod listing;
#[path = "goal_multipliers.rs"]
mod multipliers;
pub(in crate::goal) use multipliers::{Above, Parts, Poly as SurdPoly, Shown, Sum};
#[path = "goal_partial.rs"]
mod partial;
pub use partial::{Bound as PartialBound, Direction as BoundDirection, SCHEMA as BOUND_SCHEMA};
#[path = "goal_paths.rs"]
mod paths;
#[path = "goal_products.rs"]
mod products;
#[path = "goal_ranges.rs"]
mod ranges;
#[path = "goal_rows_lean.rs"]
mod rows_lean;
pub(in crate::goal) use rows_lean::{Divided, Tree};
#[path = "goal_signs.rs"]
mod signs;
#[path = "goal_table_lean.rs"]
mod table;

#[derive(Debug, Serialize)]
pub struct Factorization {
    pub variables: usize,
    pub nodes: usize,
    pub constraints: usize,
    pub all_different: usize,
}

/// The highest power that is written down.
const POWER: usize = 32;

type Id = usize;
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Node {
    Var(usize),
    Num(i128),
    Binary(char, Id, Id),
    Power(Id, u32),
    Det(Vec<Id>),
    /// Any other function of a few numbers.
    Call(String, Vec<Id>),
}

#[derive(Clone, PartialEq)]
enum Domain {
    Natural,
    Integer,
    Real,
    Nonnegative,
    Positive,
    Finite(Vec<i64>),
    /// More whole numbers than a list holds, from the first to the last.
    Long(i64, i64),
}

/// What a question over finite lists adds up, if it is not a best value.
#[derive(Clone, Copy)]
enum Measure {
    Sum,
    Expectation,
    /// The first row of the event, after the conditions.
    Probability(usize),
    /// Every choice has to give the same value.
    Same,
}

/// Unknowns that take different places of one list, in order or not.
#[derive(Clone)]
struct Drawn {
    axes: Vec<usize>,
    ordered: bool,
}

#[derive(Default)]
pub(in crate::goal) struct Graph {
    nodes: IndexSet<Node>,
    domains: Vec<Domain>,
    /// Optional positive rational weights per finite variable (same length as its domain list).
    weights: Vec<Option<Vec<Q>>>,
    rows: Vec<(Id, &'static str, Id)>,
    distinct: Vec<Id>,
    drawn: Vec<Drawn>,
    paths: Vec<paths::Paths>,
    alike: alike::Alike,
    target: Id,
    witness: bool,
    measure: Option<Measure>,
    /// Real algebra only: quotients and traces are welcome.
    algebra: bool,
}

impl Domain {
    /// `[1, 5, 2]`, `[0:1/3, 1:2/3]`, or `1..9`.
    fn read_weighted(s: &str) -> Result<(Self, Option<Vec<Q>>)> {
        let trimmed = s.trim();
        if let Some(inner) = trimmed.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
            if inner.contains(':') {
                let mut vals = vec![];
                let mut ws = vec![];
                for part in inner.split(',') {
                    let (v, w) = part
                        .split_once(':')
                        .ok_or("expected value:weight in weighted list")?;
                    let v: i64 = v
                        .trim()
                        .parse()
                        .map_err(|_| "invalid value in weighted list")?;
                    let w: Q = w
                        .trim()
                        .parse()
                        .map_err(|_| "invalid rational weight in weighted list")?;
                    if !num_traits::Signed::is_positive(&w) {
                        return Err("weights must be positive".into());
                    }
                    vals.push(v);
                    ws.push(w);
                    if vals.len() > ranges::LIST {
                        return Err(LIMIT.into());
                    }
                }
                if vals.is_empty() {
                    return Err(SYNTAX.into());
                }
                return Ok((Self::Finite(vals), Some(ws)));
            }
        }
        let whole = |s: &str| s.trim().parse::<i64>().ok();
        let ends = s.split_once("..").and_then(|(a, b)| whole(a).zip(whole(b)));
        let dom = match ends {
            Some((a, b)) if i128::from(b) - i128::from(a) >= ranges::LIST as i128 => {
                Self::Long(a, b)
            }
            _ => Self::Finite(space::values_with_limit(s, ranges::LIST)?),
        };
        Ok((dom, None))
    }
}

impl Graph {
    fn intern(&mut self, e: &Expr, axes: bool) -> Result<Id> {
        let n = match e {
            // Scalar symbols, including let definitions, point into this arena.
            Expr::Variable(i) => return Ok(*i),
            Expr::Number(q) if q.is_integer() => Node::Num(q.numer().to_i128().ok_or(LIMIT)?),
            Expr::Number(q) if axes || self.algebra => {
                let part = |n: &Int| n.to_i128().ok_or(LIMIT);
                let a = self.nodes.insert_full(Node::Num(part(q.numer())?)).0;
                let b = self.nodes.insert_full(Node::Num(part(q.denom())?)).0;
                Node::Binary('/', a, b)
            }
            Expr::Apply('/', a, b) if axes || self.algebra => {
                Node::Binary('/', self.intern(a, axes)?, self.intern(b, axes)?)
            }
            Expr::Apply(op @ ('+' | '-' | '*'), a, b) => {
                Node::Binary(*op, self.intern(a, axes)?, self.intern(b, axes)?)
            }
            Expr::Power(_, k) if *k > POWER => return Err(LIMIT.into()),
            Expr::Power(x, k) => Node::Power(self.intern(x, axes)?, *k as u32),
            Expr::Scalar(op, xs) if op == "max" || (axes || self.algebra) && op == "min" => {
                let op = if op == "max" { '>' } else { '<' };
                let mut args = xs.iter();
                let mut a = self.intern(args.next().ok_or(SYNTAX)?, axes)?;
                for b in args {
                    let b = self.intern(b, axes)?;
                    a = self.nodes.insert_full(Node::Binary(op, a, b)).0;
                }
                return Ok(a);
            }
            // Only the axes compiler proves the operand bounds below.
            Expr::Scalar(op, xs) if (axes || self.algebra) && op == "abs" => {
                let a = self.intern(&xs[0], axes)?;
                let zero = self.nodes.insert_full(Node::Num(0)).0;
                let b = self.nodes.insert_full(Node::Binary('-', zero, a)).0;
                Node::Binary('>', a, b)
            }
            Expr::Scalar(op, xs) if axes && op == "mod" => {
                let by = self.intern(&xs[1], true)?;
                Node::Binary('%', self.reduced(&xs[0], by)?, by)
            }
            Expr::Scalar(op, xs) if op == "det" => Node::Det(
                xs.iter()
                    .map(|x| self.intern(x, axes))
                    .collect::<Result<_>>()?,
            ),
            Expr::Scalar(op, xs) if (axes || self.algebra) && op == "trace" => {
                let Some((Expr::Number(k), xs)) = xs.split_first() else {
                    return Err(SYNTAX.into());
                };
                let ids = xs
                    .iter()
                    .map(|x| self.intern(x, axes))
                    .collect::<Result<Vec<_>>>()?;
                return self.trace_power(&ids, k.to_integer().to_u32().ok_or(LIMIT)?);
            }
            Expr::Scalar(op, xs)
                if self.algebra
                    && matches!(op.as_str(), "sqrt" | "sin" | "cos" | "tan" | "exp")
                    && xs.len() == 1 =>
            {
                let arg = self.intern(&xs[0], axes)?;
                Node::Call(op.clone(), vec![arg])
            }
            Expr::Scalar(op, xs) if axes => {
                let ids = xs.iter().map(|x| self.intern(x, axes));
                Node::Call(op.clone(), ids.collect::<Result<_>>()?)
            }
            // For n numbers: n times the sum of the squares, less the square of
            // the sum, divided by n * n or by n * (n - 1).
            Expr::Variance { values, sample } if axes || self.algebra => {
                let ids = values.iter().map(|x| self.intern(x, axes));
                let ids = ids.collect::<Result<Vec<_>>>()?;
                let n = ids.len() as i128;
                let squares: Vec<_> = ids.iter().map(|x| self.put(Node::Power(*x, 2))).collect();
                let squares = self.sum(squares).ok_or(SYNTAX)?;
                let all = self.sum(ids).ok_or(SYNTAX)?;
                let count = self.put(Node::Num(n));
                let squares = self.put(Node::Binary('*', count, squares));
                let all = self.put(Node::Power(all, 2));
                let by = self.put(Node::Num(n * (n - i128::from(*sample))));
                Node::Binary('/', self.put(Node::Binary('-', squares, all)), by)
            }
            _ => return Err(SYNTAX.into()),
        };
        Ok(self.nodes.insert_full(n).0)
    }

    /// The expression, or one with the same remainder if it has a power that
    /// is too high to write down.
    fn reduced(&mut self, e: &Expr, by: Id) -> Result<Id> {
        let natural = |q: &Q| q.is_integer() && *q >= Q::zero();
        match e {
            e if e.exponent() <= POWER => self.intern(e, true),
            // Remainders of negative numbers are not defined here.
            Expr::Apply(op @ ('+' | '*'), a, b) => {
                let node = Node::Binary(*op, self.reduced(a, by)?, self.reduced(b, by)?);
                Ok(self.nodes.insert_full(node).0)
            }
            Expr::Number(q) if natural(q) => self.intern(e, true),
            Expr::Power(x, k) => {
                let x = self.reduced(x, by)?;
                let mut rest = |a: Id, b: Option<Id>| {
                    let a = b.map_or(a, |b| self.nodes.insert_full(Node::Binary('*', a, b)).0);
                    self.nodes.insert_full(Node::Binary('%', a, by)).0
                };
                let mut square = rest(x, None);
                let mut all = None;
                for i in 0..=k.ilog2() {
                    if k >> i & 1 == 1 {
                        all = Some(all.map_or(square, |all| rest(all, Some(square))));
                    }
                    square = rest(square, Some(square));
                }
                all.ok_or_else(|| SYNTAX.into())
            }
            _ => Err(LIMIT.into()),
        }
    }

    pub(in crate::goal) fn finite_axes(&self) -> bool {
        matches!(
            self.domains.first(),
            Some(Domain::Finite(_) | Domain::Long(..))
        )
    }

    pub(in crate::goal) fn has_weights(&self) -> bool {
        self.weights.iter().any(Option::is_some)
    }

    fn put(&mut self, node: Node) -> Id {
        self.nodes.insert_full(node).0
    }

    fn sum(&mut self, ids: impl IntoIterator<Item = Id>) -> Option<Id> {
        ids.into_iter()
            .reduce(|a, b| self.put(Node::Binary('+', a, b)))
    }

    /// The trace of a power of a square matrix, from products of its lower
    /// powers.
    fn trace_power(&mut self, a: &[Id], k: u32) -> Result<Id> {
        let n = a.len().isqrt();
        let entry = |g: &mut Self, a: &[Id], b: &[Id], i: usize, j: usize| {
            let terms: Vec<Id> = (0..n)
                .map(|r| {
                    g.nodes
                        .insert_full(Node::Binary('*', a[i * n + r], b[r * n + j]))
                        .0
                })
                .collect();
            g.sum(terms).ok_or_else(|| SYNTAX.to_string())
        };
        let mut powers = vec![a.to_vec()];
        for _ in 1..k.div_ceil(2) {
            let last = powers.last().unwrap().clone();
            let next = (0..n * n).map(|c| entry(self, &last, a, c / n, c % n));
            powers.push(next.collect::<Result<_>>()?);
            if self.nodes.len() > 65536 {
                return Err(LIMIT.into());
            }
        }
        let half = powers.last().unwrap().clone();
        let diagonal: Vec<Id> = match k as usize - powers.len() {
            0 => (0..n).map(|i| a[i * n + i]).collect(),
            rest => (0..n)
                .map(|i| entry(self, &half, &powers[rest - 1], i, i))
                .collect::<Result<_>>()?,
        };
        self.sum(diagonal).ok_or_else(|| SYNTAX.into())
    }

    fn expr(&mut self, s: &str, symbols: &model::Symbols) -> Result<Id> {
        self.pieces(s, symbols, 0)
    }

    // A long text need not create a deeply nested syntax tree. It is taken
    // apart at its outermost operations, and each piece keeps the normal
    // depth and atom limits.
    fn pieces(&mut self, s: &str, symbols: &model::Symbols, depth: usize) -> Result<Id> {
        let whole = self.summand(s, symbols);
        if !whole.as_ref().is_err_and(|e| e == LIMIT) || s.contains(['{', '}']) || depth > 32 {
            return whole;
        }
        self.apart(s.trim(), symbols, depth + 1)?.map_or(whole, Ok)
    }

    fn apart(&mut self, s: &str, symbols: &model::Symbols, depth: usize) -> Result<Option<Id>> {
        for ops in [['+', '-'], ['*', '/']] {
            let parts = outermost(s, ops);
            if parts.iter().any(|p| p.0 == '/') && !self.algebra && !self.finite_axes() {
                return Ok(None);
            }
            if parts.len() > 1 {
                let mut all = self.pieces(parts[0].1, symbols, depth)?;
                for (op, part) in &parts[1..] {
                    let next = self.pieces(part, symbols, depth)?;
                    all = self.nodes.insert_full(Node::Binary(*op, all, next)).0;
                }
                return Ok(Some(all));
            }
        }
        if let Some(rest) = s.strip_prefix('-') {
            let zero = self.nodes.insert_full(Node::Num(0)).0;
            let rest = self.pieces(rest, symbols, depth)?;
            return Ok(Some(
                self.nodes.insert_full(Node::Binary('-', zero, rest)).0,
            ));
        }
        let (base, power) = match outermost(s, ['^', '^'])[..] {
            [(_, a)] => (a, None),
            [(_, a), (_, k)] => match k.trim().parse::<u32>() {
                Ok(k) if k <= 32 => (a, Some(k)),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let Some(inner) = base
            .trim()
            .strip_prefix('(')
            .and_then(|t| t.strip_suffix(')'))
        else {
            return Ok(None);
        };
        let inner = self.pieces(inner, symbols, depth)?;
        Ok(Some(power.map_or(inner, |k| {
            self.nodes.insert_full(Node::Power(inner, k)).0
        })))
    }

    fn summand(&mut self, s: &str, symbols: &model::Symbols) -> Result<Id> {
        let e = self.read_expression(s, symbols)?;
        self.intern(&e, self.finite_axes())
    }

    fn read_expression(&self, s: &str, symbols: &model::Symbols) -> Result<Expr> {
        // Bound stack use independently of the size of the whole graph.
        if s.bytes().filter(|b| matches!(b, b'(' | b'{')).count() > 48 || self.nodes.len() > 65536 {
            return Err(LIMIT.into());
        }
        model::read_expr(s, symbols, &mut vec![], ReadMode::Shared)
    }

    fn comparisons(&mut self, row: &str, symbols: &model::Symbols) -> Result<()> {
        let event = matches!(self.measure, Some(Measure::Probability(_)));
        let special = |s: &str| s.contains("joined(") || s.contains("loop_free(");
        if self.finite_axes() && special(row) {
            if space::parts(row, '|')?.len() > 1 {
                return Err("joined and loop_free cannot be an alternative".into());
            }
            let mut rest = vec![];
            for item in space::parts(row, '&')? {
                match self.paths(item, symbols)? {
                    Some(paths) => self.paths.push(paths::Paths { event, ..paths }),
                    None => rest.push(item),
                }
            }
            for item in rest {
                let (condition, atoms) = self.predicate(item, symbols)?;
                self.conjunction(&condition, &atoms)?;
            }
            return Ok(());
        }
        let (condition, atoms) = self.predicate(row, symbols)?;
        self.conjunction(&condition, &atoms)
    }

    fn predicate(
        &mut self,
        row: &str,
        symbols: &model::Symbols,
    ) -> Result<(space::Predicate, Vec<(Id, Id)>)> {
        let mut atoms = vec![];
        let condition = space::Predicate::read(row, 0, &mut |a, b, op| {
            if self.rows.len() + atoms.len() >= 65536 {
                return Err(LIMIT.into());
            }
            let x = self.expr(a, symbols)?;
            let y = self.expr(b, symbols)?;
            atoms.push((x, y));
            Ok(space::Predicate::Atom(atoms.len() - 1, op))
        })?;
        Ok((condition, atoms))
    }

    /// The node that is one where a condition holds and zero elsewhere.
    fn test(&mut self, s: &str, symbols: &model::Symbols) -> Result<Id> {
        let (condition, atoms) = self.predicate(s, symbols)?;
        self.indicator(&condition, &atoms)
    }

    fn conjunction(&mut self, pred: &space::Predicate, atoms: &[(Id, Id)]) -> Result<()> {
        use space::Predicate::*;
        match pred {
            Atom(i, op) => self.rows.push((atoms[*i].0, op, atoms[*i].1)),
            All(children) => {
                for item in children {
                    self.conjunction(item, atoms)?;
                }
            }
            Any(children) => {
                // A positive sum of indicators is an inclusive union.
                let zero = self.nodes.insert_full(Node::Num(0)).0;
                let mut sum = zero;
                for child in children {
                    let test = self.indicator(child, atoms)?;
                    sum = self.nodes.insert_full(Node::Binary('+', sum, test)).0;
                }
                self.rows.push((sum, ">", zero));
            }
        }
        Ok(())
    }

    // One where the condition holds and zero elsewhere, exactly because all
    // values are integers.
    fn indicator(&mut self, pred: &space::Predicate, atoms: &[(Id, Id)]) -> Result<Id> {
        use space::Predicate::*;
        if self.nodes.len() + 8 > 65536 {
            return Err(LIMIT.into());
        }
        let mut put = |n| self.nodes.insert_full(n).0;
        let (zero, one) = (put(Node::Num(0)), put(Node::Num(1)));
        Ok(match pred {
            Atom(i, op) => {
                let (mut a, mut b) = atoms[*i];
                if matches!(*op, ">" | ">=") {
                    (a, b) = (b, a);
                }
                match *op {
                    "=" | "!=" => {
                        let (up, down) = (Node::Binary('-', a, b), Node::Binary('-', b, a));
                        let (up, down) = (put(up), put(down));
                        let apart = put(Node::Binary('>', up, down));
                        if *op == "=" {
                            let test = put(Node::Binary('-', one, apart));
                            put(Node::Binary('>', zero, test))
                        } else {
                            put(Node::Binary('<', one, apart))
                        }
                    }
                    _ => {
                        let mut room = put(Node::Binary('-', b, a));
                        if matches!(*op, "<=" | ">=") {
                            room = put(Node::Binary('+', room, one));
                        }
                        let test = put(Node::Binary('<', one, room));
                        put(Node::Binary('>', zero, test))
                    }
                }
            }
            All(children) | Any(children) => {
                let all = matches!(pred, All(_));
                let mut out = if all { one } else { zero };
                for child in children {
                    let test = self.indicator(child, atoms)?;
                    let op = if all { '<' } else { '>' };
                    out = self.nodes.insert_full(Node::Binary(op, out, test)).0;
                }
                out
            }
        })
    }

    // Reuse the validated expressions. No second grammar or conversion
    // through text is involved, and every comparison keeps its own sign.
    pub(super) fn from_axes(
        domains: &[&[i32]],
        drawn: Vec<(Vec<usize>, bool)>,
        guards: &[model::Guard],
        (fixed, tests, filters): (&[Expr], &[Expr], &[space::Predicate]),
        fold: &space::Fold,
        target: &Expr,
    ) -> Option<(Self, Goal)> {
        use space::Fold;
        let mut g = Self::default();
        for (i, xs) in domains.iter().enumerate() {
            g.nodes.insert(Node::Var(i));
            g.domains
                .push(Domain::Finite(xs.iter().map(|&x| x.into()).collect()));
            g.weights.push(None);
        }
        g.drawn.extend(
            (drawn.into_iter().filter(|(axes, _)| axes.len() > 1))
                .map(|(axes, ordered)| Drawn { axes, ordered }),
        );
        let zero = g.nodes.insert_full(Node::Num(0)).0;
        for e in fixed {
            let e = g.intern(e, true).ok()?;
            g.rows.push((e, "=", zero));
        }
        for guard in guards {
            let (e, op) = guard.stated();
            let e = g.intern(e, true).ok()?;
            let other = match op {
                "whole" => g.nodes.insert_full(Node::Call("floor".into(), vec![e])).0,
                _ => zero,
            };
            let op = if op == "whole" { "=" } else { op };
            g.rows.push((e, op, other));
        }
        let atoms = tests
            .iter()
            .map(|e| Some((g.intern(e, true).ok()?, zero)))
            .collect::<Option<Vec<_>>>()?;
        for pred in filters {
            g.conjunction(pred, &atoms).ok()?;
        }
        let (goal, measure) = match fold {
            Fold::Count => return Some((g, Goal::Count)),
            Fold::Probability(event) => {
                g.measure = Some(Measure::Probability(g.rows.len()));
                g.conjunction(event, &atoms).ok()?;
                return Some((g, Goal::Measure));
            }
            Fold::Sum => (Goal::Measure, Some(Measure::Sum)),
            Fold::Expectation => (Goal::Measure, Some(Measure::Expectation)),
            Fold::Find => (Goal::Measure, Some(Measure::Same)),
            Fold::Minimum => (Goal::Minimum, None),
            Fold::Maximum => (Goal::Maximum, None),
        };
        g.target = g.intern(target, true).ok()?;
        g.measure = measure;
        Some((g, goal))
    }

    /// Whether the question is a linear program: all unknowns are real, and
    /// no row multiplies two of them.
    pub(in crate::goal) fn linear(&self) -> bool {
        let real = |d: &Domain| matches!(d, Domain::Real | Domain::Nonnegative | Domain::Positive);
        let mut degrees: Vec<u32> = vec![];
        for n in &self.nodes {
            let at = |i: &Id| degrees[*i];
            degrees.push(match n {
                Node::Num(_) => 0,
                Node::Var(_) => 1,
                Node::Binary('+' | '-', a, b) => at(a).max(at(b)),
                Node::Binary('*', a, b) => (at(a) + at(b)).min(2),
                Node::Binary('/', a, b) if at(b) == 0 => at(a),
                Node::Power(a, k) => (at(a) * (*k).min(2)).min(2),
                _ => 2,
            });
        }
        let used = self.rows.iter().flat_map(|r| [r.0, r.2]);
        self.domains.iter().all(real) && used.chain([self.target]).all(|i| degrees[i] < 2)
    }

    // Only collapse a complete simple graph. Repeated or reversed edges
    // must never stand in for a missing comparison.
    fn compress(&mut self) {
        let mut edges = HashSet::new();
        let mut ids = IndexSet::new();
        for &(a, op, b) in &self.rows {
            if op != "!=" {
                continue;
            }
            if a == b {
                return;
            }
            edges.insert((a.min(b), a.max(b)));
            ids.extend([a, b]);
        }
        let n = ids.len();
        if n >= 3 && edges.len() == n * (n - 1) / 2 {
            self.distinct = ids.into_iter().collect();
            self.rows.retain(|&(_, op, _)| op != "!=");
        }
    }

    pub(in crate::goal) fn summary(&self) -> Factorization {
        Factorization {
            variables: self.domains.len(),
            nodes: self.nodes.len(),
            constraints: self.rows.len()
                + self.paths.len()
                + usize::from(!self.distinct.is_empty()),
            all_different: self.distinct.len(),
        }
    }

    pub(in crate::goal) fn solve(
        &self,
        p: &Problem,
        left: &mut usize,
        trace: &mut Vec<Trial>,
        usage: &mut ResourceUsage,
    ) -> Result<Answer> {
        let f = self.summary();
        trace.push(Trial {
            depth: 0,
            equations: f.constraints,
            coordinates: f.variables,
            parameters: None,
            index: None,
        });
        if self.finite_axes() {
            let answer = if self.is_long() {
                let (answer, states) = self.ranges(p, left, usage)?;
                let count = match &answer {
                    Answer::Count { count } => Some(count.clone()),
                    _ => None,
                };
                trace.last_mut().unwrap().index = Some(IndexTrial {
                    bounds: vec![],
                    states,
                    count,
                });
                answer
            } else {
                self.choices(p, left, usage)?
            };
            self.check_example(p, &answer)?;
            return Ok(answer);
        }
        // Leave most of the work for the other methods if this one fails.
        let share = squares::share(*left, 4);
        let mut own = share;
        let found = squares::metered(&mut own, |own| self.multipliers(p, None, own));
        spend(left, share - own)?;
        match found {
            Ok(None) => {}
            Err(e) if e == EXHAUSTED => {}
            found => return Ok(found?.unwrap()),
        }
        if may(Rule::Sublevel) {
            if let Some(a) = self.boxed(p, left, usage)? {
                return Ok(a);
            }
        }
        Err(if self.domains.iter().all(|d| *d == Domain::Natural) {
            "no bounded integer factorization"
        } else {
            "no certified attainable bound"
        }
        .into())
    }
}

pub(in crate::goal) fn sublevel(s: &str) -> Result<Problem> {
    let p = read(s.trim())?;
    if matches!(&p.space, Some(space::Plan::Factored(g)) if g.closed(p.task)) {
        Ok(p)
    } else {
        Err("no sublevel representation".into())
    }
}

pub(in crate::goal) fn read(s: &str) -> Result<Problem> {
    read_as(s, false)
}

/// A model over the reals. Fractions, quotients and traces may occur, and
/// `find` may ask for any expression.
pub(in crate::goal) fn algebra(s: &str) -> Result<Problem> {
    read_as(s, true)
}

fn read_as(s: &str, algebra: bool) -> Result<Problem> {
    if s.len() > 2_097_152 || s.contains('@') || (s.contains('|') && !s.starts_with("Space ")) {
        return Err(LIMIT.into());
    }
    let (kind, body) = s.split_once(' ').ok_or(SYNTAX)?;
    let finite = match kind {
        "Model" => false,
        "Space" if !algebra => true,
        _ => return Err(SYNTAX.into()),
    };
    let (facts, query) = body.rsplit_once(';').ok_or(SYNTAX)?;
    let mut names = vec![];
    let mut symbols = model::Symbols::new();
    let mut g = Graph {
        algebra,
        ..Graph::default()
    };
    let register = |symbols: &mut model::Symbols, key: &str, id| -> Result<()> {
        if symbols.len() >= 4096
            || symbols
                .insert(
                    model::name(key)?.into(),
                    model::Object::Scalar(Expr::Variable(id)),
                )
                .is_some()
        {
            return Err(SYNTAX.into());
        }
        Ok(())
    };
    let mut changed = None;
    for part in facts.split(';').map(str::trim) {
        if let Some(def) = part.strip_prefix("let ") {
            let (key, rhs) = def.split_once('=').ok_or(SYNTAX)?;
            let id = g.expr(rhs, &symbols)?;
            register(&mut symbols, key, id)?;
            continue;
        }
        let drawn = finite
            .then(|| {
                let ordered = part.starts_with("pick ");
                let rest = part.strip_prefix(if ordered { "pick " } else { "draw " })?;
                Some((ordered, rest.split_once(" from ")?))
            })
            .flatten();
        let first = names.len();
        let declaration = if let Some((_, (ids, range))) = drawn {
            let (dom, w) = Domain::read_weighted(range.trim())?;
            if w.is_some() {
                return Err("draw and pick do not support weighted lists".into());
            }
            Some((ids, dom, None))
        } else if finite {
            match part.split_once(" in ") {
                Some((ids, range)) => {
                    let (dom, w) = Domain::read_weighted(range.trim())?;
                    Some((ids, dom, w))
                }
                None => None,
            }
        } else {
            part.split_once(' ').and_then(|(d, ids)| {
                Some((
                    ids,
                    match d {
                        "real" => Domain::Real,
                        "positive" => Domain::Positive,
                        "nonnegative" => Domain::Nonnegative,
                        "integer" => Domain::Integer,
                        "natural" => Domain::Natural,
                        _ => return None,
                    },
                    None,
                ))
            })
        };
        if let Some((ids, domain, weight)) = declaration {
            for id in ids.split(',') {
                let var = g.nodes.insert_full(Node::Var(names.len())).0;
                register(&mut symbols, id, var)?;
                names.push(id.trim().to_owned());
                g.domains.push(domain.clone());
                g.weights.push(weight.clone());
            }
            if let Some((ordered, _)) = drawn.filter(|_| names.len() > first + 1) {
                let axes: Vec<_> = (first..names.len()).collect();
                if matches!(domain, Domain::Long(..)) {
                    // The places of a range are its values.
                    let at: Vec<Id> = (axes.iter())
                        .map(|&i| g.nodes.get_index_of(&Node::Var(i)).unwrap())
                        .collect();
                    for (k, &b) in at.iter().enumerate() {
                        let before = &at[if ordered { k.max(1) - 1 } else { 0 }..k];
                        let op = if ordered { "<" } else { "!=" };
                        g.rows.extend(before.iter().map(|&a| (a, op, b)));
                    }
                } else {
                    g.drawn.push(Drawn { axes, ordered });
                }
            }
            continue;
        }
        if let Some(changes) = part.strip_prefix("alike ").filter(|_| finite) {
            if changed.replace((changes, names.len())).is_some() {
                return Err("declare all changes in one place".into());
            }
            continue;
        }
        let row = if finite {
            part.strip_prefix("where ").ok_or(SYNTAX)?
        } else {
            part
        };
        g.comparisons(row, &symbols)?;
    }
    if names.is_empty() {
        return Err(SYNTAX.into());
    }
    let task = if finite && query.trim() == "count" {
        Goal::Count
    } else if !finite && algebra && query.trim() == "impossible" {
        g.target = g.nodes.insert_full(Node::Num(0)).0;
        Goal::Impossible
    } else {
        let (op, target) = query.trim().split_once(' ').ok_or(SYNTAX)?;
        if finite && op == "probability" {
            g.measure = Some(Measure::Probability(g.rows.len()));
            g.comparisons(target, &symbols)?;
            Goal::Measure
        } else {
            // Keep a determinant scale on the root. Do not pull a
            // denominator out of a sum or permit integer division.
            g.target = if op == "maximum"
                && !algebra
                && target.contains('/')
                && g.domains.iter().all(|d| *d == Domain::Real)
            {
                let Expr::Apply('/', a, b) = g.read_expression(target, &symbols)? else {
                    return Err(SYNTAX.into());
                };
                let (u, v) = (g.intern(&a, false)?, g.intern(&b, false)?);
                let det = match g.nodes[u] {
                    Node::Power(x, 2) => x,
                    _ => u,
                };
                if !matches!(g.nodes[det], Node::Det(_)) || !matches!(g.nodes[v], Node::Num(1..)) {
                    return Err(SYNTAX.into());
                }
                g.nodes.insert_full(Node::Binary('/', u, v)).0
            } else {
                g.expr(target, &symbols)?
            };
            match op {
                "minimizer" | "maximizer" if finite => {
                    g.witness = true;
                    if op == "minimizer" {
                        Goal::Minimum
                    } else {
                        Goal::Maximum
                    }
                }
                "minimum" => Goal::Minimum,
                "maximum" => Goal::Maximum,
                "find" if algebra => Goal::Determine,
                "sum" | "expectation" | "find" if finite => {
                    g.measure = Some(match op {
                        "sum" => Measure::Sum,
                        "find" => Measure::Same,
                        _ => Measure::Expectation,
                    });
                    Goal::Measure
                }
                _ => return Err(SYNTAX.into()),
            }
        }
    };
    if g.has_weights() && (task == Goal::Count || matches!(g.measure, Some(Measure::Sum))) {
        return Err(
            "weighted spaces support probability, expectation, find, and extrema, not count or sum"
                .into(),
        );
    }
    if g.has_weights() && changed.is_some() {
        return Err("weighted spaces do not support alike".into());
    }
    if let Some((changes, declared)) = changed {
        if task != Goal::Count {
            return Err("alike needs the goal count".into());
        }
        if declared < names.len() {
            return Err("declare the unknowns before the changes".into());
        }
        g.alike = alike::Alike::read(changes, &names, &g.domains)?;
    }
    if (s.len() > 16384 || g.rows.len() > 512) && !finite && task == Goal::Measure {
        return Err(LIMIT.into());
    }
    if g.measure.is_none() {
        g.compress();
    }
    let mut p = Problem::observation(task, names);
    p.space = Some(space::Plan::Factored(Box::new(g)));
    Ok(p)
}

pub(super) const OVERFLOW: &str = "integer evaluation limit";
const EXHAUSTED: &str = "budget exhausted";

fn spend(left: &mut usize, n: usize) -> Result<()> {
    *left = left.checked_sub(n).ok_or(EXHAUSTED)?;
    Ok(())
}

impl Node {
    fn args(&self, mut see: impl FnMut(Id)) {
        match self {
            Node::Var(_) | Node::Num(_) => {}
            Node::Power(a, _) => see(*a),
            Node::Binary(_, a, b) => [*a, *b].into_iter().for_each(see),
            Node::Det(ids) | Node::Call(_, ids) => ids.iter().copied().for_each(see),
        }
    }

    fn value(&self, x: &[i128], out: &[i128]) -> Result<i128> {
        Ok(match *self {
            Node::Var(j) => x[j],
            Node::Num(n) => n,
            Node::Power(a, k) => out[a].checked_pow(k).ok_or(OVERFLOW)?,
            Node::Binary(op, a, b) => match op {
                '+' => out[a].checked_add(out[b]),
                '-' => out[a].checked_sub(out[b]),
                '*' => out[a].checked_mul(out[b]),
                '>' => Some(out[a].max(out[b])),
                '<' => Some(out[a].min(out[b])),
                // Only natural numbers have a remainder here.
                '%' if out[a] >= 0 && out[b] > 0 => Some(out[a] % out[b]),
                _ => return Err(OVERFLOW.into()),
            }
            .ok_or(OVERFLOW)?,
            Node::Det(ref ids) => determinant(ids, out)?,
            Node::Call(..) => return Err(OVERFLOW.into()),
        })
    }
}

/// Every node at one choice, fractions included.
fn exact(nodes: &IndexSet<Node>, x: &[i128]) -> Result<Vec<Q>> {
    let mut out: Vec<Q> = Vec::with_capacity(nodes.len());
    for node in nodes {
        let v = match node {
            Node::Power(a, k) => out[*a].pow(*k as i32),
            Node::Binary('+', a, b) => &out[*a] + &out[*b],
            Node::Binary('-', a, b) => &out[*a] - &out[*b],
            Node::Binary('*', a, b) => &out[*a] * &out[*b],
            Node::Binary('/', _, b) if out[*b].is_zero() => return Err("zero divisor".into()),
            Node::Binary('/', a, b) => &out[*a] / &out[*b],
            Node::Binary('>', a, b) => out[*a].clone().max(out[*b].clone()),
            Node::Binary('<', a, b) => out[*a].clone().min(out[*b].clone()),
            Node::Binary('%', a, b) => {
                super::scalar_value("mod", vec![out[*a].clone(), out[*b].clone()])?
            }
            Node::Call(name, ids) => {
                super::scalar_value(name, ids.iter().map(|&i| out[i].clone()).collect())?
            }
            Node::Det(ids) => minors(ids, Q::one(), |value, id, minor, positive| {
                let term = &out[id] * minor;
                if positive {
                    *value += term;
                } else {
                    *value -= term;
                }
                Some(())
            })
            .ok_or(OVERFLOW)?,
            node => Q::from_integer(node.value(x, &[])?.into()),
        };
        out.push(v);
    }
    Ok(out)
}

fn determinant(ids: &[Id], values: &[i128]) -> Result<i128> {
    minors(ids, 1i128, |value, id, minor, positive| {
        let term = values[id].checked_mul(*minor)?;
        *value = if positive {
            value.checked_add(term)?
        } else {
            value.checked_sub(term)?
        };
        Some(())
    })
    .ok_or_else(|| OVERFLOW.into())
}

impl Graph {
    /// Whether no unknown has to be a whole number.
    pub(in crate::goal) fn real(&self) -> bool {
        let real = |d: &Domain| matches!(d, Domain::Real | Domain::Nonnegative | Domain::Positive);
        self.domains.iter().all(real)
    }

    /// The question as polynomials over the reals, if it is one and no divisor
    /// needs a proof that it is never zero.
    pub(in crate::goal) fn statement<P: Ring + Terms>(
        &self,
        p: &Problem,
        left: &mut usize,
    ) -> Result<Option<Statement<P>>> {
        let s = self.draft(p, left)?;
        Ok(s.filter(|s| s.open.is_empty()))
    }

    /// Whether `id` is an integer linear combination of declared variables
    /// with total absolute weight at most 6 and zero constant term.
    fn linear_int_comb(&self, id: Id) -> Option<std::collections::BTreeMap<usize, i32>> {
        use std::collections::BTreeMap;
        fn walk(nodes: &IndexSet<Node>, id: Id) -> Option<(BTreeMap<usize, i32>, i32)> {
            match &nodes[id] {
                Node::Num(0) => Some((BTreeMap::new(), 0)),
                Node::Num(n) => i32::try_from(*n).ok().map(|v| (BTreeMap::new(), v)),
                Node::Var(i) => Some((BTreeMap::from([(*i, 1)]), 0)),
                Node::Binary(op @ ('+' | '-'), a, b) => {
                    let (mut ma, ca) = walk(nodes, *a)?;
                    let (mb, cb) = walk(nodes, *b)?;
                    let sign = if *op == '+' { 1 } else { -1 };
                    let c = ca.checked_add(cb.checked_mul(sign)?)?;
                    for (k, v) in mb {
                        let next = ma
                            .get(&k)
                            .copied()
                            .unwrap_or(0)
                            .checked_add(v.checked_mul(sign)?)?;
                        if next == 0 {
                            ma.remove(&k);
                        } else {
                            ma.insert(k, next);
                        }
                    }
                    Some((ma, c))
                }
                Node::Binary('*', a, b) => {
                    let (ma, ca) = walk(nodes, *a)?;
                    let (mb, cb) = walk(nodes, *b)?;
                    let (mut m, scale) = if ma.is_empty() {
                        (mb, ca)
                    } else if mb.is_empty() {
                        (ma, cb)
                    } else {
                        return None;
                    };
                    let c = ca.checked_mul(cb)?;
                    if scale == 0 {
                        m.clear();
                    } else {
                        for v in m.values_mut() {
                            *v = v.checked_mul(scale)?;
                        }
                    }
                    Some((m, c))
                }
                _ => None,
            }
        }
        let (m, c) = walk(&self.nodes, id)?;
        let weight: i32 = m
            .values()
            .try_fold(0i32, |acc, v| acc.checked_add(v.checked_abs()?))?;
        (c == 0 && weight <= 6).then_some(m)
    }

    /// Whether a subgraph contains any non-polynomial node (`Call`, `/`, `>`, `<`).
    fn has_special(&self, id: Id) -> bool {
        let mut stack = vec![id];
        let mut seen = BTreeSet::new();
        while let Some(i) = stack.pop() {
            if !seen.insert(i) {
                continue;
            }
            match &self.nodes[i] {
                Node::Call(..) | Node::Binary('/' | '>' | '<', ..) => return true,
                node => node.args(|c| stack.push(c)),
            }
        }
        false
    }

    /// Evaluate a pure polynomial subgraph into `P` (without lifting).
    fn pure_poly<P: Ring>(&self, id: Id, left: &mut usize) -> Result<Option<P>> {
        let mut memo = std::collections::HashMap::<Id, P>::new();
        fn eval<P: Ring>(
            nodes: &IndexSet<Node>,
            id: Id,
            memo: &mut std::collections::HashMap<Id, P>,
            left: &mut usize,
        ) -> Result<Option<P>> {
            if let Some(p) = memo.get(&id) {
                return Ok(Some(p.clone()));
            }
            let out = match &nodes[id] {
                Node::Var(i) => Some(P::unknown(*i)),
                Node::Num(n) => Some(P::constant(Q::from_integer((*n).into()))),
                Node::Binary(op @ ('+' | '-'), a, b) => {
                    match (eval(nodes, *a, memo, left)?, eval(nodes, *b, memo, left)?) {
                        (Some(mut a), Some(b)) => {
                            let one = Q::one();
                            a.combine(&b, &if *op == '+' { one } else { -one });
                            Some(a)
                        }
                        _ => None,
                    }
                }
                Node::Binary('*', a, b) => {
                    match (eval(nodes, *a, memo, left)?, eval(nodes, *b, memo, left)?) {
                        (Some(a), Some(b)) => fit(a.product(&b, left))?,
                        _ => None,
                    }
                }
                Node::Power(a, k) => match eval(nodes, *a, memo, left)? {
                    Some(a) => {
                        let one = P::constant(Q::one());
                        fit((0..*k).try_fold(one, |p, _| p.product(&a, left)))?
                    }
                    None => None,
                },
                _ => None,
            };
            if let Some(ref p) = out {
                memo.insert(id, p.clone());
            }
            Ok(out)
        }
        eval(&self.nodes, id, &mut memo, left)
    }

    /// Whether a pure polynomial row holds identically for all real numbers.
    fn is_tautology_row<P: Ring + Terms>(
        &self,
        a: Id,
        op: &str,
        b: Id,
        left: &mut usize,
    ) -> Result<bool> {
        if self.has_special(a) || self.has_special(b) {
            return Ok(false);
        }
        let (Some(mut pa), Some(pb)) =
            (self.pure_poly::<P>(a, left)?, self.pure_poly::<P>(b, left)?)
        else {
            return Ok(false);
        };
        pa.combine(&pb, &-Q::one());
        Ok(match op {
            "=" => pa == P::default(),
            ">=" | ">" => squares::rows::nonnegative(&pa, op.len() == 1),
            "<=" | "<" => {
                let mut neg = P::default();
                neg.combine(&pa, &-Q::one());
                squares::rows::nonnegative(&neg, op.len() == 1)
            }
            "!=" => {
                let mut neg = P::default();
                neg.combine(&pa, &-Q::one());
                squares::rows::nonnegative(&pa, true) || squares::rows::nonnegative(&neg, true)
            }
            _ => false,
        })
    }

    /// The question where such divisors are listed. An unknown stands for the
    /// inverse of a divisor, and one for a largest value that has to be small.
    pub(in crate::goal) fn draft<P: Ring + Terms>(
        &self,
        p: &Problem,
        left: &mut usize,
    ) -> Result<Option<Statement<P>>> {
        use crate::Rational as Q;
        use num_traits::One;
        use std::collections::BTreeMap;
        let known = matches!(
            p.task,
            Goal::Minimum | Goal::Maximum | Goal::Determine | Goal::Impossible
        );
        if !known || !self.distinct.is_empty() || self.domains.len() > P::WIDTH {
            return Ok(None);
        }
        // Check for pure trigonometric (`sin`, `cos`, `tan`) or exponential (`exp`) calls.
        let has_transcendental = self.nodes.iter().any(|n| {
            matches!(n, Node::Call(name, _) if matches!(name.as_str(), "sin" | "cos" | "tan" | "exp"))
        });
        let mut trig_vars: BTreeSet<usize> = BTreeSet::new();
        let mut exp_vars: BTreeSet<usize> = BTreeSet::new();
        if has_transcendental {
            if !may(Rule::Lift) {
                return Ok(None);
            }
            let mut bare_vars: BTreeSet<usize> = BTreeSet::new();
            let mut roots_to_walk: Vec<Id> = vec![];
            if p.task != Goal::Impossible {
                roots_to_walk.push(self.target);
            }
            for &(a, op, b) in &self.rows {
                if !self.is_tautology_row::<P>(a, op, b, left)? {
                    roots_to_walk.extend([a, b]);
                }
            }
            let mut stack: Vec<Id> = roots_to_walk;
            let mut visited: BTreeSet<Id> = BTreeSet::new();
            while let Some(id) = stack.pop() {
                if !visited.insert(id) {
                    continue;
                }
                match &self.nodes[id] {
                    Node::Var(i) => {
                        bare_vars.insert(*i);
                    }
                    Node::Call(name, args)
                        if matches!(name.as_str(), "sin" | "cos" | "tan") && args.len() == 1 =>
                    {
                        let Some(comb) = self.linear_int_comb(args[0]) else {
                            return Ok(None);
                        };
                        trig_vars.extend(comb.keys().copied());
                    }
                    Node::Call(name, args) if name == "exp" && args.len() == 1 => {
                        let Some(comb) = self.linear_int_comb(args[0]) else {
                            return Ok(None);
                        };
                        exp_vars.extend(comb.keys().copied());
                    }
                    node => node.args(|c| stack.push(c)),
                }
            }
            // Soundness: trig variables must be pure Real and never bare or exp;
            // exp variables must be pure Real/Nonnegative/Positive and never bare or trig.
            if trig_vars.iter().any(|v| {
                bare_vars.contains(v) || exp_vars.contains(v) || self.domains[*v] != Domain::Real
            }) {
                return Ok(None);
            }
            if exp_vars.iter().any(|v| {
                bare_vars.contains(v)
                    || trig_vars.contains(v)
                    || !matches!(
                        self.domains[*v],
                        Domain::Real | Domain::Nonnegative | Domain::Positive
                    )
            }) {
                return Ok(None);
            }
        }
        let constant = |n: i128| P::constant(Q::from_integer(n.into()));
        let mut s = Statement::<P> {
            names: p.vars.clone(),
            ..Statement::default()
        };
        for (i, d) in self.domains.iter().enumerate() {
            if exp_vars.contains(&i) {
                continue;
            }
            let x = P::unknown(i);
            match d {
                Domain::Real => {}
                Domain::Nonnegative | Domain::Positive => {
                    s.least.push(x);
                    s.strict.push(*d == Domain::Positive);
                }
                Domain::Natural | Domain::Integer if may(Rule::Relaxation) => {
                    if *d == Domain::Natural {
                        s.least.push(x);
                        s.strict.push(false);
                    }
                    s.exact.push((i, true));
                }
                _ => return Ok(None),
            }
        }
        let mut trig_map: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
        for &v in &trig_vars {
            let Some(sv) = fit(s.fresh())? else {
                return Ok(None);
            };
            let si = s.names.len() - 1;
            let Some(cv) = fit(s.fresh())? else {
                return Ok(None);
            };
            let ci = s.names.len() - 1;
            let Some(s2) = fit(sv.product(&sv, left))? else {
                return Ok(None);
            };
            let Some(c2) = fit(cv.product(&cv, left))? else {
                return Ok(None);
            };
            let mut circle = s2;
            circle.combine(&c2, &Q::one());
            circle.combine(&P::constant(Q::one()), &-Q::one());
            s.equal.push(circle);
            s.lifted.push(squares::Lifted::Trig {
                var: v,
                sin: si,
                cos: ci,
            });
            trig_map.insert(v, (si, ci));
        }
        let mut exp_map: BTreeMap<usize, usize> = BTreeMap::new();
        let mut exp_inv_map: BTreeMap<usize, P> = BTreeMap::new();
        for &v in &exp_vars {
            let Some(ev) = fit(s.fresh())? else {
                return Ok(None);
            };
            let ei = s.names.len() - 1;
            match self.domains[v] {
                Domain::Real => {
                    s.least.push(ev);
                    s.strict.push(true);
                }
                Domain::Nonnegative | Domain::Positive => {
                    let mut row = ev;
                    row.combine(&P::constant(Q::one()), &-Q::one());
                    s.least.push(row);
                    s.strict.push(self.domains[v] == Domain::Positive);
                }
                _ => return Ok(None),
            }
            s.lifted.push(squares::Lifted::Exp { var: v, exp: ei });
            exp_map.insert(v, ei);
        }
        // A largest or smallest value is only read at the top of the objective
        // when it avoids introducing a quadratic absolute-value relation.
        let end = if p.task == Goal::Maximum { '<' } else { '>' };
        let mut ends = if p.task == Goal::Impossible {
            vec![]
        } else {
            vec![self.target]
        };
        if matches!(p.task, Goal::Minimum | Goal::Maximum) {
            while let Some(at) = ends
                .iter()
                .position(|i| matches!(self.nodes[*i], Node::Binary(op, ..) if op == end))
            {
                let Node::Binary(_, a, b) = self.nodes[ends.swap_remove(at)] else {
                    unreachable!()
                };
                ends.extend([a, b]);
            }
            ends.sort_unstable();
            ends.dedup();
        }
        let mut done: Vec<Option<P>> = vec![];
        let mut divisors = vec![];
        let mut extra_divisors: Vec<P> = vec![];
        let mut radicands: Vec<(Id, P)> = vec![];
        let mut value = |s: &mut Statement<P>, id: Id, left: &mut usize| -> Result<Option<P>> {
            while done.len() <= id {
                let get = |i: Id| done[i].as_ref();
                let next = match &self.nodes[done.len()] {
                    Node::Var(i) => Some(P::unknown(*i)),
                    Node::Num(n) => Some(constant(*n)),
                    Node::Binary(op, a, b_id) => match (get(*a), op, get(*b_id)) {
                        (Some(a), '+' | '-', Some(b)) => {
                            let mut p = a.clone();
                            let one = Q::one();
                            p.combine(b, &if *op == '+' { one } else { -one });
                            Some(p)
                        }
                        (Some(a), '*', Some(b)) => fit(a.product(b, left))?,
                        (Some(a), '/', Some(_)) => {
                            divisors.push(*b_id);
                            let mut open = vec![(*b_id, 1)];
                            let mut out = Some(a.clone());
                            while let (Some((i, k)), Some(p)) = (open.pop(), &out) {
                                match &self.nodes[i] {
                                    Node::Binary('*', x, y) => open.extend([(*x, k), (*y, k)]),
                                    Node::Power(x, j) => open.push((*x, k * j)),
                                    _ => {
                                        let by = get(i)
                                            .map(|b| s.inverse(b, left))
                                            .map_or(Ok(None), fit)?;
                                        let all = by.map(|by| {
                                            (0..k).try_fold(p.clone(), |p, _| p.product(&by, left))
                                        });
                                        out = all.map_or(Ok(None), fit)?;
                                    }
                                }
                            }
                            out
                        }
                        (Some(a), '>' | '<', Some(b)) if may(Rule::Lift) => {
                            let mut sum = a.clone();
                            sum.combine(b, &Q::one());
                            (|| -> Result<Option<P>> {
                                let Some(u) = fit(s.fresh())? else {
                                    return Ok(None);
                                };
                                let (diff, exact_abs) = if sum == P::default() {
                                    (a.clone(), true)
                                } else {
                                    let mut d = a.clone();
                                    d.combine(b, &-Q::one());
                                    (d, false)
                                };
                                let Some(mut u2) = fit(u.product(&u, left))? else {
                                    return Ok(None);
                                };
                                let Some(d2) = fit(diff.product(&diff, left))? else {
                                    return Ok(None);
                                };
                                u2.combine(&d2, &-Q::one());
                                s.equal.push(u2);
                                s.least.push(u.clone());
                                s.strict.push(false);
                                let mut g1 = u.clone();
                                g1.combine(&diff, &-Q::one());
                                s.least.push(g1);
                                s.strict.push(false);
                                let mut g2 = u.clone();
                                g2.combine(&diff, &Q::one());
                                s.least.push(g2);
                                s.strict.push(false);
                                if exact_abs {
                                    Ok(Some(if *op == '>' {
                                        u
                                    } else {
                                        let mut neg = P::default();
                                        neg.combine(&u, &-Q::one());
                                        neg
                                    }))
                                } else {
                                    let half = Q::new(Int::one(), Int::from(2));
                                    let mut out = P::default();
                                    out.combine(&sum, &half);
                                    out.combine(&u, &if *op == '>' { half } else { -half });
                                    Ok(Some(out))
                                }
                            })()?
                        }
                        _ => None,
                    },
                    Node::Power(a, k) => {
                        let one = P::constant(Q::one());
                        let all = get(*a).map(|a| (0..*k).try_fold(one, |p, _| p.product(a, left)));
                        all.map_or(Ok(None), fit)?
                    }
                    Node::Det(ids) => {
                        let one = P::constant(Q::one());
                        let mut last = Ok(None);
                        let all = minors(ids, one, |sum: &mut P, i, minor, plus| {
                            last = fit(get(i)?.product(minor, left));
                            let part = last.as_ref().ok()?.as_ref()?;
                            sum.combine(part, &if plus { Q::one() } else { -Q::one() });
                            Some(())
                        });
                        last?;
                        all
                    }
                    Node::Call(name, args)
                        if name == "sqrt" && args.len() == 1 && may(Rule::Lift) =>
                    {
                        match get(args[0]).cloned() {
                            Some(rad) => {
                                radicands.push((args[0], rad.clone()));
                                match fit(s.fresh())? {
                                    Some(u) => match fit(u.product(&u, left))? {
                                        Some(mut u2) => {
                                            u2.combine(&rad, &-Q::one());
                                            s.equal.push(u2);
                                            s.least.push(u.clone());
                                            s.strict.push(false);
                                            Some(u)
                                        }
                                        None => None,
                                    },
                                    None => None,
                                }
                            }
                            None => None,
                        }
                    }
                    Node::Call(name, args)
                        if matches!(name.as_str(), "sin" | "cos" | "tan")
                            && args.len() == 1
                            && has_transcendental =>
                    {
                        let comb = self.linear_int_comb(args[0]);
                        match comb {
                            Some(comb) => {
                                let trig_pair = (|| -> Result<Option<(P, P)>> {
                                    let mut sa = P::default();
                                    let mut ca = P::constant(Q::one());
                                    for (v, k) in comb {
                                        let Some(&(si, ci)) = trig_map.get(&v) else {
                                            return Ok(None);
                                        };
                                        let mut sv = P::unknown(si);
                                        if k < 0 {
                                            let mut neg = P::default();
                                            neg.combine(&sv, &-Q::one());
                                            sv = neg;
                                        }
                                        let cv = P::unknown(ci);
                                        for _ in 0..k.unsigned_abs() {
                                            let Some(t1) = fit(sa.product(&cv, left))? else {
                                                return Ok(None);
                                            };
                                            let Some(t2) = fit(ca.product(&sv, left))? else {
                                                return Ok(None);
                                            };
                                            let Some(t3) = fit(ca.product(&cv, left))? else {
                                                return Ok(None);
                                            };
                                            let Some(t4) = fit(sa.product(&sv, left))? else {
                                                return Ok(None);
                                            };
                                            let mut ns = t1;
                                            ns.combine(&t2, &Q::one());
                                            let mut nc = t3;
                                            nc.combine(&t4, &-Q::one());
                                            (sa, ca) = (ns, nc);
                                        }
                                    }
                                    Ok(Some((sa, ca)))
                                })()?;
                                match trig_pair {
                                    Some((sa, _)) if name == "sin" => Some(sa),
                                    Some((_, ca)) if name == "cos" => Some(ca),
                                    Some((sa, ca)) => {
                                        if ca == P::default() {
                                            None
                                        } else {
                                            extra_divisors.push(ca.clone());
                                            match fit(s.inverse(&ca, left))? {
                                                Some(inv) => fit(sa.product(&inv, left))?,
                                                None => None,
                                            }
                                        }
                                    }
                                    None => None,
                                }
                            }
                            None => None,
                        }
                    }
                    Node::Call(name, args)
                        if name == "exp" && args.len() == 1 && has_transcendental =>
                    {
                        match self.linear_int_comb(args[0]) {
                            Some(comb) => (|| -> Result<Option<P>> {
                                let mut acc = P::constant(Q::one());
                                for (v, k) in comb {
                                    let Some(&ei) = exp_map.get(&v) else {
                                        return Ok(None);
                                    };
                                    let base = if k >= 0 {
                                        P::unknown(ei)
                                    } else {
                                        if let Some(inv) = exp_inv_map.get(&v) {
                                            inv.clone()
                                        } else {
                                            let ev = P::unknown(ei);
                                            let Some(inv) = fit(s.inverse(&ev, left))? else {
                                                return Ok(None);
                                            };
                                            // `exp(v) > 0` guarantees `1/exp(v) > 0`.
                                            s.least.push(inv.clone());
                                            s.strict.push(true);
                                            exp_inv_map.insert(v, inv.clone());
                                            inv
                                        }
                                    };
                                    for _ in 0..k.unsigned_abs() {
                                        let Some(next) = fit(acc.product(&base, left))? else {
                                            return Ok(None);
                                        };
                                        acc = next;
                                    }
                                }
                                Ok(Some(acc))
                            })()?,
                            None => None,
                        }
                    }
                    Node::Call(..) => None,
                };
                done.push(next);
            }
            Ok(done[id].clone())
        };
        if p.task != Goal::Impossible {
            let sign = squares::sign(p.task);
            let mut all = vec![];
            for id in ends {
                let Some(v) = value(&mut s, id, left)? else {
                    return Ok(None);
                };
                let mut p = P::default();
                p.combine(&v, &sign);
                all.push(p);
            }
            if all.len() == 1 {
                s.objective = all.remove(0);
            } else {
                let Some(obj) = fit(s.fresh())? else {
                    return Ok(None);
                };
                s.objective = obj;
                for v in all {
                    let mut row = s.objective.clone();
                    row.combine(&v, &-Q::one());
                    s.least.push(row);
                    s.strict.push(false);
                }
            }
        }
        for &(a, op, b) in &self.rows {
            if has_transcendental && self.is_tautology_row::<P>(a, op, b, left)? {
                continue;
            }
            let (Some(a), Some(b)) = (value(&mut s, a, left)?, value(&mut s, b, left)?) else {
                return Ok(None);
            };
            let mut row = a;
            row.combine(&b, &-Q::one());
            match op {
                "=" => s.equal.push(row),
                "!=" => s.apart.push(row),
                ">=" | ">" | "<=" | "<" => {
                    let mut p = P::default();
                    p.combine(
                        &row,
                        &if op.starts_with('>') {
                            Q::one()
                        } else {
                            -Q::one()
                        },
                    );
                    s.least.push(p);
                    s.strict.push(op.len() == 1);
                }
                _ => return Ok(None),
            }
        }
        for (rad_id, rad_p) in &radicands {
            if !self.nonnegative(*rad_id, rad_p, &done, &s, left)? {
                return Ok(None);
            }
        }
        let Some(mut open) = self.uncertain(&divisors, &done, &s, left)? else {
            return Ok(None);
        };
        for d in extra_divisors {
            if d.rational().is_some() {
                continue;
            }
            let mut neg = P::default();
            neg.combine(&d, &-Q::one());
            if !squares::rows::nonnegative(&d, true)
                && !squares::rows::nonnegative(&neg, true)
                && !open.contains(&d)
            {
                open.push(d);
            }
        }
        Ok(Some(Statement { open, ..s }.trimmed()))
    }
}

// The parts between two-sided operations outside all brackets, each with the
// operation before it.
fn outermost(s: &str, ops: [char; 2]) -> Vec<(char, &str)> {
    let mut out = vec![];
    let (mut from, mut op, mut depth, mut last) = (0, ' ', 0i32, None);
    for (i, c) in s.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            // A sign after another operation belongs to its number.
            _ if depth == 0 && ops.contains(&c) && last.is_some_and(|l| !"+-*/^,".contains(l)) => {
                out.push((op, &s[from..i]));
                (from, op) = (i + 1, c);
            }
            _ => {}
        }
        if !c.is_whitespace() {
            last = Some(c);
        }
    }
    out.push((op, &s[from..]));
    out
}

// A value that is too large is left out. Without work nothing is known.
fn fit<T>(value: Result<T>) -> Result<Option<T>> {
    match value {
        Err(e) if e == EXHAUSTED => Err(e),
        value => Ok(value.ok()),
    }
}

// The same signed cofactor recurrence applies to scalars and polynomials.
fn minors<T: Default>(
    ids: &[Id],
    one: T,
    mut accumulate: impl FnMut(&mut T, Id, &T, bool) -> Option<()>,
) -> Option<T> {
    let n = ids.len().isqrt();
    let mut minors = Vec::with_capacity(1 << n);
    minors.push(one);
    for mask in 1usize..1 << n {
        let row = n - mask.count_ones() as usize;
        let mut cols = mask;
        let mut positive = true;
        let mut value = T::default();
        while cols != 0 {
            let j = cols.trailing_zeros() as usize;
            accumulate(
                &mut value,
                ids[row * n + j],
                &minors[mask ^ (1 << j)],
                positive,
            )?;
            cols &= cols - 1;
            positive = !positive;
        }
        minors.push(value);
    }
    minors.pop()
}

fn assignment(
    p: &Problem,
    value: String,
    x: &[i128],
    identity: Option<crate::goal::BoundIdentity>,
) -> Answer {
    Answer::Extremum {
        value,
        example: p
            .vars
            .iter()
            .cloned()
            .zip(x.iter().map(i128::to_string))
            .collect(),
        identity,
    }
}

impl Graph {
    // Re-evaluate the original DAG independently of the projected tables.
    // Reject malformed or infeasible witnesses before expensive replay.
    pub(in crate::goal) fn check_example(&self, p: &Problem, a: &Answer) -> Result<()> {
        // An empty optimizer set has no point to check. Replay still
        // recomputes the complete finite result against the declaration.
        if (self.witness || self.closed(p.task)) && matches!(a, Answer::Empty) {
            return Ok(());
        }
        let least = matches!(
            a,
            Answer::Extremum {
                identity: Some(crate::goal::BoundIdentity::Sublevel),
                ..
            }
        );
        if !self.witness && !least {
            return Ok(());
        }
        let bad = if self.witness {
            "invalid finite witness"
        } else {
            "invalid sublevel witness"
        };
        let Answer::Extremum {
            value,
            example,
            identity,
        } = a
        else {
            return Err(bad.into());
        };
        let expected = (!self.witness).then_some(crate::goal::BoundIdentity::Sublevel);
        if *identity != expected || example.len() != p.vars.len() {
            return Err(bad.into());
        }
        let x = p
            .vars
            .iter()
            .zip(&self.domains)
            .map(|(name, domain)| {
                let v = example.get(name)?.parse::<i128>().ok()?;
                match domain {
                    Domain::Finite(values) => values.contains(&i64::try_from(v).ok()?).then_some(v),
                    Domain::Long(a, b) => ((*a).into()..=(*b).into()).contains(&v).then_some(v),
                    Domain::Integer => Some(v),
                    _ => (v >= 0).then_some(v),
                }
            })
            .collect::<Option<Vec<_>>>()
            .ok_or(bad)?;
        let out = exact(&self.nodes, &x)?;
        let places = self.drawn.iter().all(|d| match &self.domains[d.axes[0]] {
            Domain::Finite(list) => d.hold(list, &x),
            _ => false,
        });
        let holds = places && self.holds(&out) && self.paths.iter().all(|p| p.hold(&out));
        if out[self.target].to_string() != *value || !holds {
            return Err(bad.into());
        }
        Ok(())
    }

    fn holds<T: Ord>(&self, out: &[T]) -> bool {
        (self.rows.iter()).all(|&(i, op, j)| compare(op, &out[i], &out[j])) && self.differ(out)
    }

    /// Do all values differ that have to?
    fn differ<T: Ord>(&self, out: &[T]) -> bool {
        let mut seen = BTreeSet::new();
        self.distinct.iter().all(|&i| seen.insert(&out[i]))
    }
}

fn compare<T: Ord>(op: &str, a: &T, b: &T) -> bool {
    match op {
        "=" => a == b,
        "!=" => a != b,
        ">" => a > b,
        "<" => a < b,
        ">=" => a >= b,
        "<=" => a <= b,
        _ => unreachable!(),
    }
}
