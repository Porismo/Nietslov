//! Preserve the observation when expanding every named expression into
//! polynomial coordinates would exceed the dense reader's limits.
use super::{model, space, Expr, Goal, Problem, ReadMode, LIMIT, SYNTAX};
use crate::{
    goal::{Answer, ResourceUsage, Trial},
    Int, Rational as Q, Result,
};
use indexmap::IndexSet;
use num_traits::{One, ToPrimitive, Zero};
use serde::Serialize;
use std::collections::{BTreeSet, HashSet};

#[path = "goal_alike.rs"]
mod alike;
#[path = "goal_attainment.rs"]
mod attainment;
pub(in crate::goal) use attainment::cone;
#[path = "goal_box.rs"]
mod boxes;
#[path = "goal_choices.rs"]
mod choices;
#[path = "goal_images.rs"]
mod images;
#[path = "goal_listing.rs"]
mod listing;
#[path = "goal_partial.rs"]
mod partial;
pub use partial::{Bound as PartialBound, Direction as BoundDirection, SCHEMA as BOUND_SCHEMA};
#[path = "goal_paths.rs"]
mod paths;
#[path = "goal_sublevel.rs"]
mod sublevel;
#[path = "goal_table_lean.rs"]
mod table;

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
    Finite(Vec<i32>),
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
struct Drawn {
    axes: Vec<usize>,
    ordered: bool,
}

#[derive(Default)]
pub(in crate::goal) struct Graph {
    nodes: IndexSet<Node>,
    domains: Vec<Domain>,
    rows: Vec<(Id, &'static str, Id)>,
    distinct: Vec<Id>,
    drawn: Vec<Drawn>,
    paths: Vec<paths::Paths>,
    alike: alike::Alike,
    target: Id,
    witness: bool,
    measure: Option<Measure>,
    search: Option<sublevel::Search>,
    images: Option<images::Images>,
}

impl Graph {
    pub(in crate::goal) fn retry_extremum(&self, task: Goal) -> bool {
        self.geometric_candidate(task)
            || self.support_candidate()
            || self.fit_candidate(task)
            || task == Goal::Maximum
                && (self.coefficient_candidate()
                    || self.trace_candidate()
                    || self.action_candidate())
    }

    fn intern(&mut self, e: &Expr, axes: bool) -> Result<Id> {
        let n = match e {
            // Scalar symbols, including let definitions, point into this arena.
            Expr::Variable(i) => return Ok(*i),
            Expr::Number(q) if q.is_integer() => Node::Num(q.numer().to_i128().ok_or(LIMIT)?),
            Expr::Number(q) if axes => {
                let part = |n: &Int| n.to_i128().ok_or(LIMIT);
                let a = self.nodes.insert_full(Node::Num(part(q.numer())?)).0;
                let b = self.nodes.insert_full(Node::Num(part(q.denom())?)).0;
                Node::Binary('/', a, b)
            }
            Expr::Apply('/', a, b) if axes => {
                Node::Binary('/', self.intern(a, axes)?, self.intern(b, axes)?)
            }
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
            Expr::Scalar(op, xs) if axes => {
                let ids = xs.iter().map(|x| self.intern(x, axes));
                Node::Call(op.clone(), ids.collect::<Result<_>>()?)
            }
            _ => return Err(SYNTAX.into()),
        };
        Ok(self.nodes.insert_full(n).0)
    }

    fn finite_axes(&self) -> bool {
        matches!(self.domains.first(), Some(Domain::Finite(_)))
    }

    fn expr(&mut self, s: &str, symbols: &model::Symbols) -> Result<Id> {
        let result = self.summand(s, symbols);
        // A long outer sum need not create a deeply nested syntax tree.
        // Each summand keeps the normal depth and atom limits.
        if result.as_ref().is_err_and(|e| e == LIMIT) && !s.contains(['{', '}']) {
            let parts = space::parts(s, '+')?;
            // Indexed aggregates enclose the sum as a whole. Splitting
            // the interior still checks that every term is balanced.
            let group = (parts.len() == 1)
                .then(|| s.trim().strip_prefix('('))
                .flatten();
            let square = group.and_then(|t| t.strip_suffix(")^2"));
            let parts = match square.or_else(|| group?.strip_suffix(')')) {
                Some(inner) => space::parts(inner, '+')?,
                None => parts,
            };
            if parts.len() > 1 {
                let mut sum = self.summand(parts[0], symbols)?;
                for term in &parts[1..] {
                    let x = self.summand(term, symbols)?;
                    sum = self.nodes.insert_full(Node::Binary('+', sum, x)).0;
                }
                if square.is_some() {
                    sum = self.nodes.insert_full(Node::Power(sum, 2)).0;
                }
                return Ok(sum);
            }
        }
        result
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
            g.domains.push(Domain::Finite(xs.to_vec()));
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
        if self.finite_axes() {
            let answer = self.choices(p, left, usage)?;
            self.check_example(p, &answer)?;
            return Ok(answer);
        }
        if let Some(a) = self.search_sharp(p, left)? {
            return Ok(a);
        }
        if let Some(a) = self.linear_answer(p, left, usage)? {
            return Ok(a);
        }
        if let Some(a) = self.projector(p.task, left)? {
            return Ok(a);
        }
        if let Some(a) = self.quadrature(p, left)? {
            return Ok(a);
        }
        if let Some(a) = self.rank_fit(p, left)? {
            return Ok(a);
        }
        if let Some(a) = self.cubic_support(p, left)? {
            return Ok(a);
        }
        if let Some(a) = self.centered_trace(p, left)? {
            return Ok(a);
        }
        if let Some(a) = self.coefficient_bound(p, left)? {
            return Ok(a);
        }
        if let Some(a) = self.boxed(p, left, usage)? {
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
    let finite = |g: &Graph| g.search.is_some() || g.images.is_some() || g.closed(p.task);
    if matches!(&p.space, Some(space::Plan::Factored(g)) if finite(g)) {
        Ok(p)
    } else {
        Err("no sublevel representation".into())
    }
}

pub(in crate::goal) fn read(s: &str) -> Result<Problem> {
    if s.len() > 2_097_152 || s.contains('@') || (s.contains('|') && !s.starts_with("Space ")) {
        return Err(LIMIT.into());
    }
    let (kind, body) = s.split_once(' ').ok_or(SYNTAX)?;
    let finite = match kind {
        "Model" => false,
        "Space" => true,
        _ => return Err(SYNTAX.into()),
    };
    let (facts, query) = body.rsplit_once(';').ok_or(SYNTAX)?;
    let mut names = vec![];
    let mut symbols = model::Symbols::new();
    let mut g = Graph::default();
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
            Some((
                ids,
                Domain::Finite(space::values_with_limit(range.trim(), 4096)?),
            ))
        } else if finite {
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
                if !finite && names.len() >= crate::goal::MODEL_AXES {
                    return Err(LIMIT.into());
                }
                let var = g.nodes.insert_full(Node::Var(names.len())).0;
                register(&mut symbols, id, var)?;
                names.push(id.trim().to_owned());
                g.domains.push(domain.clone());
            }
            if let Some((ordered, _)) = drawn.filter(|_| names.len() > first + 1) {
                let axes = (first..names.len()).collect();
                g.drawn.push(Drawn { axes, ordered });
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
                "find" if !finite && g.linear_candidate() => Goal::Determine,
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

pub(super) const OVERFLOW: &str = "integer evaluation limit";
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
            Node::Binary('/', a, b) if !out[*b].is_zero() => &out[*a] / &out[*b],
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
    let identity = Some(crate::goal::BoundIdentity::Sublevel);
    assignment(p, value.to_string(), x, identity)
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
        (self.rows.iter()).all(|&(i, op, j)| compare(op, &out[i], &out[j])) && self.apart(out)
    }

    /// Do all values differ that have to?
    fn apart<T: Ord>(&self, out: &[T]) -> bool {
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
