//! Preserve the observation when expanding every named expression into
//! polynomial coordinates would exceed the dense reader's limits.
use super::{model, space, Expr, Goal, Problem, ReadMode, LIMIT, SYNTAX};
use crate::{
    goal::{
        squares::{self, Ring, Statement},
        Answer, ResourceUsage, Trial,
    },
    Result,
};
use indexmap::IndexSet;
use num_traits::ToPrimitive;
use serde::Serialize;
use std::collections::HashSet;

#[path = "goal_attainment.rs"]
mod attainment;
pub(in crate::goal) use attainment::cheapest;
#[path = "goal_consequence.rs"]
mod consequence;
pub use consequence::{
    Bound as PartialBound, Direction as BoundDirection, Step as BoundStep, SCHEMA as BOUND_SCHEMA,
};
#[path = "goal_cube.rs"]
mod cube;
#[path = "goal_frontier.rs"]
mod frontier;
#[path = "goal_images.rs"]
mod images;
#[path = "goal_implications.rs"]
mod implications;
#[path = "goal_orbit_intervals.rs"]
mod intervals;
#[path = "goal_orders.rs"]
mod orders;
#[path = "goal_posets.rs"]
mod posets;
#[path = "goal_rectangles.rs"]
mod rectangles;
#[path = "goal_rows_lean.rs"]
mod rows_lean;
pub(in crate::goal) use rows_lean::Tree;
#[path = "goal_signs.rs"]
mod signs;
#[path = "goal_sublevel.rs"]
mod sublevel;
#[path = "goal_table_lean.rs"]
mod table;
#[path = "goal_volume.rs"]
mod volume;

#[derive(Debug, Serialize)]
pub struct Factorization {
    pub variables: usize,
    pub nodes: usize,
    pub constraints: usize,
    pub all_different: usize,
    pub forced: usize,
    pub additive_terms: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub shared_images: Option<usize>,
}

type Id = usize;
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Node {
    Var(usize),
    Num(i128),
    Binary(char, Id, Id),
    Power(Id, u32),
    Det(Vec<Id>),
}

#[derive(Clone, PartialEq)]
enum Domain {
    Natural,
    Integer,
    Real,
    Nonnegative,
    Positive,
    Finite(Vec<i32>),
}

enum Counting {
    Choices(implications::Choices),
    Cycle(cube::Cycle),
    Rectangle(rectangles::Rectangle),
    Relations(posets::Relations),
}

#[derive(Default)]
pub(in crate::goal) struct Graph {
    nodes: IndexSet<Node>,
    domains: Vec<Domain>,
    rows: Vec<(Id, &'static str, Id)>,
    distinct: Vec<Id>,
    target: Id,
    witness: bool,
    measure: Option<frontier::Measure>,
    search: Option<sublevel::Search>,
    images: Option<images::Images>,
    count: Option<Counting>,
    cover: Option<frontier::Board>,
    /// Real algebra only: fractions, quotients and traces are welcome.
    algebra: bool,
}

impl Graph {
    fn binary_axes(&self) -> bool {
        self.domains
            .iter()
            .all(|d| matches!(d,Domain::Finite(v) if matches!(v.as_slice(),[0,1]|[1,0])))
    }

    fn intern(&mut self, e: &Expr, axes: bool) -> Result<Id> {
        let n = match e {
            // Scalar symbols, including let definitions, point into this arena.
            Expr::Variable(i) => return Ok(*i),
            Expr::Number(q) if q.is_integer() => Node::Num(q.numer().to_i128().ok_or(LIMIT)?),
            Expr::Apply(op @ ('+' | '-' | '*'), a, b) => {
                Node::Binary(*op, self.intern(a, axes)?, self.intern(b, axes)?)
            }
            Expr::Power(x, k) => Node::Power(self.intern(x, axes)?, *k as u32),
            Expr::Scalar(op, xs) if op == "max" || axes && op == "min" => {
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
            Expr::Scalar(op, xs) if axes && op == "abs" => {
                let a = self.intern(&xs[0], true)?;
                let zero = self.nodes.insert_full(Node::Num(0)).0;
                let b = self.nodes.insert_full(Node::Binary('-', zero, a)).0;
                Node::Binary('>', a, b)
            }
            Expr::Scalar(op, xs) if axes && op == "mod" => {
                Node::Binary('%', self.intern(&xs[0], true)?, self.intern(&xs[1], true)?)
            }
            Expr::Scalar(op, xs) if op == "det" => Node::Det(
                xs.iter()
                    .map(|x| self.intern(x, axes))
                    .collect::<Result<_>>()?,
            ),
            Expr::Number(q) if self.algebra => {
                let part = |n: &crate::Int| Ok::<_, String>(Node::Num(n.to_i128().ok_or(LIMIT)?));
                let a = self.nodes.insert_full(part(q.numer())?).0;
                Node::Binary('/', a, self.nodes.insert_full(part(q.denom())?).0)
            }
            Expr::Apply('/', a, b) if self.algebra => {
                Node::Binary('/', self.intern(a, axes)?, self.intern(b, axes)?)
            }
            Expr::Scalar(op, xs) if self.algebra && op == "trace" => {
                let Some((Expr::Number(k), xs)) = xs.split_first() else {
                    return Err(SYNTAX.into());
                };
                let ids = xs
                    .iter()
                    .map(|x| self.intern(x, axes))
                    .collect::<Result<Vec<_>>>()?;
                return self.trace_power(&ids, k.to_integer().to_u32().ok_or(LIMIT)?);
            }
            _ => return Err(SYNTAX.into()),
        };
        Ok(self.nodes.insert_full(n).0)
    }

    fn sum(&mut self, ids: impl IntoIterator<Item = Id>) -> Option<Id> {
        ids.into_iter()
            .reduce(|a, b| self.nodes.insert_full(Node::Binary('+', a, b)).0)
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
            if parts.iter().any(|p| p.0 == '/') && !self.algebra {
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
        self.intern(&e, false)
    }

    fn read_expression(&self, s: &str, symbols: &model::Symbols) -> Result<Expr> {
        // Bound stack use independently of the size of the whole graph.
        if s.bytes().filter(|b| matches!(b, b'(' | b'{')).count() > 48 || self.nodes.len() > 65536 {
            return Err(LIMIT.into());
        }
        model::read_expr(s, symbols, &mut vec![], ReadMode::Shared)
    }

    fn comparisons(&mut self, row: &str, symbols: &model::Symbols) -> Result<()> {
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
        self.conjunction(&condition, &atoms)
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
                // For integer expressions this is the exact indicator of
                // equality. A positive sum represents an inclusive union.
                let zero = self.nodes.insert_full(Node::Num(0)).0;
                let one = self.nodes.insert_full(Node::Num(1)).0;
                let mut sum = zero;
                for child in children {
                    let Atom(i, "=") = child else {
                        return Err(SYNTAX.into());
                    };
                    if self.nodes.len() + 5 > 65536 {
                        return Err(LIMIT.into());
                    }
                    let (a, b) = atoms[*i];
                    let delta = self.nodes.insert_full(Node::Binary('-', a, b)).0;
                    let square = self.nodes.insert_full(Node::Power(delta, 2)).0;
                    let test = self.nodes.insert_full(Node::Binary('-', one, square)).0;
                    let indicator = self.nodes.insert_full(Node::Binary('>', zero, test)).0;
                    sum = self.nodes.insert_full(Node::Binary('+', sum, indicator)).0;
                }
                self.rows.push((sum, ">", zero));
            }
        }
        Ok(())
    }

    // Reuse the validated expressions. No second grammar or conversion
    // through text is involved, and every comparison keeps its own sign.
    pub(super) fn from_axes(
        domains: &[&[i32]],
        tests: &[Expr],
        filters: &[space::Predicate],
        fold: &space::Fold,
        target: &Expr,
    ) -> Option<(Self, Goal)> {
        use space::Fold;
        let mut g = Self::default();
        for (i, xs) in domains.iter().enumerate() {
            g.nodes.insert(Node::Var(i));
            g.domains.push(Domain::Finite(xs.to_vec()));
        }
        let zero = g.nodes.insert_full(Node::Num(0)).0;
        let atoms = tests
            .iter()
            .map(|e| Some((g.intern(e, true).ok()?, zero)))
            .collect::<Option<Vec<_>>>()?;
        for pred in filters {
            g.conjunction(pred, &atoms).ok()?;
        }
        let goal = match fold {
            Fold::Find => return None,
            Fold::Count => {
                // Local constraints can close before the last axis even
                // on a small product. Prefer merging their prefixes when
                // they outnumber tests that require the complete tuple.
                let local = tests
                    .iter()
                    .filter(|e| (e.variables().count_ones() as usize) < domains.len())
                    .count();
                if local > tests.len() - local {
                    g.measure = Some(frontier::Measure::Count);
                }
                Goal::Count
            }
            Fold::Probability(event) => {
                g.measure = Some(frontier::Measure::Probability(g.rows.len()));
                g.conjunction(event, &atoms).ok()?;
                Goal::Measure
            }
            _ => {
                g.target = g.intern(target, true).ok()?;
                match fold {
                    Fold::Minimum => Goal::Minimum,
                    Fold::Maximum => Goal::Maximum,
                    Fold::Sum => {
                        g.measure = Some(frontier::Measure::Sum);
                        Goal::Measure
                    }
                    Fold::Expectation => {
                        g.measure = Some(frontier::Measure::Expectation);
                        Goal::Measure
                    }
                    _ => unreachable!(),
                }
            }
        };
        // Bound each intermediate, even in branches that pruning might
        // later skip. Wider calculations retain arbitrary precision.
        let mut bounds = Vec::<i128>::with_capacity(g.nodes.len());
        let mut natural = Vec::with_capacity(g.nodes.len());
        for node in &g.nodes {
            let bound = match *node {
                Node::Var(i) => domains[i].iter().map(|&v| i128::from(v).abs()).max()?,
                Node::Num(n) => n.checked_abs()?,
                Node::Binary('+' | '-', a, b) => bounds[a].checked_add(bounds[b])?,
                Node::Binary('*', a, b) => bounds[a].checked_mul(bounds[b])?,
                Node::Binary('>' | '<', a, b) => bounds[a].max(bounds[b]),
                Node::Binary('%', a, b) if natural[a] && matches!(g.nodes[b], Node::Num(1..)) => {
                    bounds[a].min(bounds[b] - 1)
                }
                Node::Power(a, k) => bounds[a].checked_pow(k)?,
                _ => return None,
            };
            natural.push(match *node {
                Node::Var(i) => domains[i].iter().all(|&x| x >= 0),
                Node::Num(v) => v >= 0,
                Node::Binary('-', _, _) => false,
                Node::Binary(_, a, b) => natural[a] && natural[b],
                Node::Power(a, k) => k % 2 == 0 || natural[a],
                Node::Det(_) => return None,
            });
            bounds.push(bound);
        }
        if matches!(fold, Fold::Sum | Fold::Expectation) {
            domains
                .iter()
                .try_fold(bounds[g.target], |v, xs| v.checked_mul(xs.len() as i128))?;
        }
        Some((g, goal))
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
            constraints: self.rows.len() + usize::from(!self.distinct.is_empty()),
            all_different: self.distinct.len(),
            additive_terms: self
                .search
                .as_ref()
                .map_or(0, |s| s.terms.len().saturating_sub(1)),
            shared_images: self.images.as_ref().map(|s| s.copies.len()),
            forced: self.search.as_ref().map_or(0, |s| s.rules.len()),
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
        if let Some(search) = &self.search {
            let answer = search.solve(p, left, usage)?;
            self.check_example(p, &answer)?;
            return Ok(answer);
        }
        if let Some(images) = &self.images {
            let answer = images.solve(self, p, left, usage)?;
            self.check_example(p, &answer)?;
            return Ok(answer);
        }
        if matches!(self.domains[0], Domain::Finite(_)) {
            if self.witness {
                let answer = self.finite(p, left, usage)?;
                self.check_example(p, &answer)?;
                return Ok(answer);
            }
            if let Some(answer) = self.determinant_extremum(p, left, usage)? {
                return Ok(answer);
            }
            return self.finite(p, left, usage);
        }
        if let Some(a) = self.search_sharp(p, left)? {
            return Ok(a);
        }
        if let Some(a) = self.linear_answer(p, left, usage)? {
            return Ok(a);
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
    if matches!(&p.space,Some(space::Plan::Factored(g)) if g.search.is_some() || g.images.is_some())
    {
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
    for part in facts.split(';').map(str::trim) {
        if let Some(def) = part.strip_prefix("let ") {
            let (key, rhs) = def.split_once('=').ok_or(SYNTAX)?;
            let id = g.expr(rhs, &symbols)?;
            register(&mut symbols, key, id)?;
            continue;
        }
        let declaration = if finite {
            if let Some((ids, range)) = part.split_once(" in ") {
                Some((
                    ids,
                    Domain::Finite(space::values_with_limit(range.trim(), 4096)?),
                ))
            } else {
                None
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
                ))
            })
        };
        if let Some((ids, domain)) = declaration {
            for id in ids.split(',') {
                if (!finite && names.len() >= crate::goal::MODEL_AXES)
                    || (finite
                        && names.len() >= 256
                        && !matches!(&domain,Domain::Finite(v) if matches!(v.as_slice(), [0,1]|[1,0])))
                {
                    return Err(LIMIT.into());
                }
                let var = g.nodes.insert_full(Node::Var(names.len())).0;
                register(&mut symbols, id, var)?;
                names.push(id.trim().to_owned());
                g.domains.push(domain.clone());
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
    } else {
        let (op, target) = query.trim().split_once(' ').ok_or(SYNTAX)?;
        if finite && op == "probability" {
            g.measure = Some(frontier::Measure::Probability(g.rows.len()));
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
                "find" if !finite && (algebra || g.linear_candidate()) => Goal::Determine,
                "sum" | "expectation" if finite => {
                    g.measure = Some(if op == "sum" {
                        frontier::Measure::Sum
                    } else {
                        frontier::Measure::Expectation
                    });
                    Goal::Measure
                }
                _ => return Err(SYNTAX.into()),
            }
        }
    };
    if task == Goal::Minimum && finite && !g.witness {
        g.cover = frontier::Board::compile(&g);
    }
    // Only the validated incidence problem can bypass the general
    // frontier's axis limit. All other wide spaces fail as before.
    if finite && names.len() > 256 && g.cover.is_none() {
        return Err(LIMIT.into());
    }
    if task == Goal::Count && finite {
        g.count = cube::Cycle::compile(&g)
            .map(Counting::Cycle)
            .or_else(|| rectangles::Rectangle::compile(&g).map(Counting::Rectangle))
            .or_else(|| posets::Relations::compile(&g).map(Counting::Relations));
    }
    if s.len() > 16384 || g.rows.len() > 512 {
        match task {
            Goal::Measure => return Err(LIMIT.into()),
            Goal::Count if g.count.is_none() => {
                g.count = Some(Counting::Choices(
                    implications::Choices::compile(&g).ok_or(LIMIT)?,
                ))
            }
            _ => {}
        }
    }
    if g.measure.is_none() {
        g.compress();
    }
    // A count needs no arithmetic objective. Plain comparisons alone can
    // form a frontier, even when the small finite reader ran out of axes.
    if finite
        && !g.witness
        && (task != Goal::Count || g.rows.is_empty())
        && g.count.is_none()
        && g.measure.is_none()
        && g.distinct.is_empty()
        && !g
            .rows
            .iter()
            .flat_map(|&(a, _, b)| [a, b])
            .chain((task != Goal::Count).then_some(g.target))
            .any(|id| !matches!(g.nodes[id], Node::Var(_) | Node::Num(_)))
    {
        return Err(LIMIT.into());
    }
    if task == Goal::Minimum && g.domains.iter().all(|d| *d == Domain::Natural) {
        g.search = sublevel::Search::compile(&g);
        if g.search.is_none() {
            g.images = images::Images::compile(&g);
        }
    }
    let mut p = Problem::observation(task, names);
    p.space = Some(space::Plan::Factored(Box::new(g)));
    Ok(p)
}

const OVERFLOW: &str = "integer evaluation limit";
const EXHAUSTED: &str = "budget exhausted";

// A topological program. All intermediates are exact or the whole trial
// abstains, including when overflow occurs on an otherwise discarded row.
fn evaluate<'a>(
    nodes: impl IntoIterator<Item = &'a Node>,
    x: &[i128],
    out: &mut [i128],
) -> Result<()> {
    for (i, node) in nodes.into_iter().enumerate() {
        out[i] = node.value(x, out)?;
    }
    Ok(())
}

impl Node {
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
                '%' => out[a].checked_rem(out[b]),
                _ => return Err(OVERFLOW.into()),
            }
            .ok_or(OVERFLOW)?,
            Node::Det(ref ids) => determinant(ids, out)?,
        })
    }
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
    /// The question as polynomials over the reals, if it is one and no divisor
    /// needs a proof that it is never zero.
    pub(in crate::goal) fn statement<P: Ring>(
        &self,
        p: &Problem,
        left: &mut usize,
    ) -> Result<Option<Statement<P>>> {
        let s = self.draft(p, left)?;
        Ok(s.filter(|s| s.open.is_empty()))
    }

    /// The question where such divisors are listed. An unknown stands for the
    /// inverse of a divisor, and one for a largest value that has to be small.
    pub(in crate::goal) fn draft<P: Ring>(
        &self,
        p: &Problem,
        left: &mut usize,
    ) -> Result<Option<Statement<P>>> {
        use crate::Rational as Q;
        use num_traits::One;
        let known = matches!(p.task, Goal::Minimum | Goal::Maximum | Goal::Determine);
        if !known || !self.distinct.is_empty() || self.domains.len() > P::WIDTH {
            return Ok(None);
        }
        let constant = |n: i128| P::constant(Q::from_integer(n.into()));
        let mut s = Statement::<P> {
            names: p.vars.clone(),
            ..Statement::default()
        };
        for (i, d) in self.domains.iter().enumerate() {
            let x = P::unknown(i);
            match d {
                Domain::Real => {}
                Domain::Nonnegative | Domain::Positive => {
                    s.least.push(x);
                    s.strict.push(*d == Domain::Positive);
                }
                Domain::Finite(v) if v.len() <= 8 => {
                    let mut p = P::constant(Q::one());
                    for v in v {
                        let mut f = x.clone();
                        f.combine(&constant((*v).into()), &-Q::one());
                        p = p.product(&f, left)?;
                    }
                    s.equal.push(p);
                }
                _ => return Ok(None),
            }
        }
        // A largest value is only read at the top of the objective.
        let end = if p.task == Goal::Maximum { '<' } else { '>' };
        let mut ends = vec![self.target];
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
        let mut done: Vec<Option<P>> = vec![];
        let mut divisors = vec![];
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
                };
                done.push(next);
            }
            Ok(done[id].clone())
        };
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
            s.objective = s.fresh()?;
            for v in all {
                let mut row = s.objective.clone();
                row.combine(&v, &-Q::one());
                s.least.push(row);
                s.strict.push(false);
            }
        }
        for &(a, op, b) in &self.rows {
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
        let open = self.uncertain(&divisors, &done, &s, left)?;
        Ok(open.map(|open| Statement { open, ..s }))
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

fn extremum(p: &Problem, value: i128, x: &[i128]) -> Answer {
    assignment(p, value, x, Some(crate::goal::BoundIdentity::Sublevel))
}

fn assignment(
    p: &Problem,
    value: i128,
    x: &[i128],
    identity: Option<crate::goal::BoundIdentity>,
) -> Answer {
    Answer::Extremum {
        value: value.to_string(),
        example: p
            .vars
            .iter()
            .cloned()
            .zip(x.iter().map(i128::to_string))
            .collect(),
        weights: vec![],
        identity,
    }
}

impl Graph {
    // Re-evaluate the original DAG independently of the projected tables.
    // Reject malformed or infeasible witnesses before expensive replay.
    pub(in crate::goal) fn check_example(&self, p: &Problem, a: &Answer) -> Result<()> {
        // An empty optimizer set has no point to check. Replay still
        // recomputes the complete finite result against the declaration.
        if self.witness && matches!(a, Answer::Empty) {
            return Ok(());
        }
        if !self.witness && self.search.is_none() && self.images.is_none() {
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
            weights,
            identity,
        } = a
        else {
            return Err(bad.into());
        };
        let expected = (!self.witness).then_some(crate::goal::BoundIdentity::Sublevel);
        if *identity != expected || !weights.is_empty() || example.len() != p.vars.len() {
            return Err(bad.into());
        }
        let x = p
            .vars
            .iter()
            .zip(&self.domains)
            .map(|(name, domain)| {
                let v = example.get(name)?.parse::<i128>().ok()?;
                match domain {
                    Domain::Finite(values) => values.contains(&i32::try_from(v).ok()?).then_some(v),
                    _ => (v >= 0).then_some(v),
                }
            })
            .collect::<Option<Vec<_>>>()
            .ok_or(bad)?;
        let mut out = vec![0; self.nodes.len()];
        evaluate(&self.nodes, &x, &mut out)?;
        if out[self.target].to_string() != *value || !self.holds(&out) {
            return Err(bad.into());
        }
        Ok(())
    }

    fn holds(&self, out: &[i128]) -> bool {
        self.holds_using(out, &mut HashSet::new())
    }

    fn holds_using(&self, out: &[i128], seen: &mut HashSet<i128>) -> bool {
        seen.clear();
        self.rows.iter().all(|&(i, op, j)| {
            let (a, b) = (out[i], out[j]);
            match op {
                "=" => a == b,
                "!=" => a != b,
                ">" => a > b,
                "<" => a < b,
                ">=" => a >= b,
                "<=" => a <= b,
                _ => unreachable!(),
            }
        }) && self.distinct.iter().all(|&i| seen.insert(out[i]))
    }

    fn finite(&self, p: &Problem, left: &mut usize, usage: &mut ResourceUsage) -> Result<Answer> {
        if let Some(board) = &self.cover {
            return board.minimum(self, left, usage);
        }
        if p.task == Goal::Count {
            match &self.count {
                Some(Counting::Choices(plan)) => return plan.count(left, usage),
                Some(Counting::Cycle(plan)) => return plan.count(left, usage),
                Some(Counting::Rectangle(plan)) => return plan.count(left, usage),
                Some(Counting::Relations(plan)) => return plan.count(left, usage),
                None => {}
            }
            if let Some(plan) = intervals::Plan::discover(self, *left) {
                return plan.count(left, usage);
            }
        }
        if let Some(order) = orders::Order::discover(self, p.task, left, usage)? {
            return order.optimize(p, left, usage);
        }
        if let Some(result) = frontier::solve(self, p, left, usage) {
            // Small frontiers can be far cheaper than enumerating
            // choices. Reuse the remaining work only when the table
            // did not fit. Its storage is already released.
            if p.task == Goal::Count
                && self.distinct.is_empty()
                && result
                    .as_ref()
                    .is_err_and(|e| e == "table budget exhausted")
            {
                if let Some(plan) = implications::Choices::compile(self) {
                    usage.required_table_bytes = None;
                    return plan.count(left, usage);
                }
            }
            return result;
        }
        if self.measure.is_some() {
            return Err(LIMIT.into());
        }
        self.enumerate(p, left, usage)
    }

    fn enumerate(
        &self,
        p: &Problem,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<Answer> {
        let mut size = 1usize;
        for d in &self.domains {
            let Domain::Finite(values) = d else {
                return Err(SYNTAX.into());
            };
            size = size
                .checked_mul(values.len())
                .filter(|&n| n <= *left)
                .ok_or_else(|| {
                    // Compute the exact admission cost only on rejection.
                    let mut product = crate::Nat::from(1u8);
                    for domain in &self.domains {
                        if let Domain::Finite(values) = domain {
                            product *= values.len();
                        }
                    }
                    usage.required_work = Some(product.to_string());
                    "finite product exceeds budget"
                })?;
        }
        let mut out = vec![0; self.nodes.len()];
        let mut x = vec![0; p.vars.len()];
        let mut count = 0usize;
        let mut best = None;
        let mut point = vec![];
        let mut seen = HashSet::new();
        for mut k in 0..size {
            *left -= 1;
            for (j, d) in self.domains.iter().enumerate() {
                let Domain::Finite(values) = d else {
                    unreachable!()
                };
                x[j] = values[k % values.len()].into();
                k /= values.len();
            }
            evaluate(&self.nodes, &x, &mut out)?;
            if self.holds_using(&out, &mut seen) {
                count += 1;
                let v = out[self.target];
                if p.task != Goal::Count
                    && best.as_ref().is_none_or(|b| {
                        if p.task == Goal::Minimum {
                            v < *b
                        } else {
                            v > *b
                        }
                    })
                {
                    best = Some(v);
                    if self.witness {
                        point.clone_from(&x);
                    }
                }
            }
        }
        if p.task == Goal::Count {
            return Ok(Answer::Count {
                count: count.to_string(),
            });
        }
        if self.witness && count == 0 {
            return Ok(Answer::Empty);
        }
        let value = best.ok_or("empty conditioning space")?;
        if self.witness {
            return Ok(assignment(p, value, &point, None));
        }
        Ok(Answer::Value {
            value: value.to_string(),
        })
    }
}
