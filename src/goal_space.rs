//! Read a finite space: lists of positions, conditions on them and one
//! observation. One search answers it. What has no whole numbers of moderate
//! size is listed instead.
use super::{model, theory, Expr, Goal, Problem, ReadMode, Reader, LIMIT};
#[path = "goal_other_root.rs"]
mod roots;
use crate::{
    goal::{
        rules::{may, Rule},
        Answer, ResourceUsage, Trial,
    },
    Rational as Q, Result,
};
use num_traits::Zero;

const BAD: &str = "invalid finite space";

#[derive(Clone, Copy, PartialEq)]
enum Choice {
    Independent,
    Draw,
    Pick,
}

struct Axis {
    coordinate: usize,
    values: Vec<i32>,
    choice: Choice,
    preceding: usize,
}

// Compare at the top level only. In particular, "2*(x=3)" must
// never acquire the meaning "2*x=3" during arithmetic lowering.
pub(super) enum Predicate {
    Any(Vec<Self>),
    All(Vec<Self>),
    Atom(usize, &'static str),
}

pub(crate) fn parts(s: &str, separator: char) -> Result<Vec<&str>> {
    let mut depth = 0usize;
    let mut start = 0;
    let mut xs = vec![];
    for (i, c) in s.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.checked_sub(1).ok_or(BAD)?,
            _ if depth == 0 && c == separator => {
                xs.push(&s[start..i]);
                start = i + 1
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err(BAD.into());
    }
    xs.push(&s[start..]);
    Ok(xs)
}

impl Predicate {
    fn parse(s: &str, rows: &mut Vec<String>, depth: usize) -> Result<Self> {
        Self::read(s, depth, &mut |a, b, op| {
            if rows.len() >= 32 {
                return Err(LIMIT.into());
            }
            let index = rows.len();
            rows.push(format!("({a})-({b})=0"));
            Ok(Self::Atom(index, op))
        })
    }

    pub(super) fn read(
        s: &str,
        depth: usize,
        atom: &mut impl FnMut(&str, &str, &'static str) -> Result<Self>,
    ) -> Result<Self> {
        if depth > 16 {
            return Err(LIMIT.into());
        }
        let s = s.trim();
        for sep in ['|', '&'] {
            let xs = parts(s, sep)?;
            if xs.len() > 1 {
                let children = xs
                    .into_iter()
                    .map(|x| Self::read(x, depth + 1, atom))
                    .collect::<Result<_>>()?;
                return Ok(if sep == '|' {
                    Self::Any(children)
                } else {
                    Self::All(children)
                });
            }
        }
        // Different values are different in every pair, as in a declaration.
        if let Some(list) = s
            .strip_prefix("all_different(")
            .and_then(|s| s.strip_suffix(')'))
        {
            let xs = parts(list, ',')?;
            if xs.len() < 2 {
                return Err(BAD.into());
            }
            let mut pairs = vec![];
            for (i, x) in xs.iter().enumerate() {
                for y in &xs[..i] {
                    pairs.push(atom(y.trim(), x.trim(), "!=")?);
                }
            }
            return Ok(Self::All(pairs));
        }
        let mut level = 0;
        for (i, c) in s.char_indices() {
            match c {
                '(' => level += 1,
                ')' => level -= 1,
                '=' | '!' | '<' | '>' if level == 0 => {
                    let op = ["<=", ">=", "!=", "=", "<", ">"]
                        .into_iter()
                        .find(|op| s[i..].starts_with(op))
                        .ok_or(BAD)?;
                    let (a, b) = (&s[..i], &s[i + op.len()..]);
                    if a.contains(['<', '>', '=', '!', ':'])
                        || b.contains(['<', '>', '=', '!', ':'])
                    {
                        return Err(BAD.into());
                    }
                    return atom(a.trim(), b.trim(), op);
                }
                _ => {}
            }
        }
        let inner = s
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
            .ok_or(BAD)?;
        Self::read(inner, depth + 1, atom)
    }

    pub(super) fn test(&self, compare: &impl Fn(usize) -> std::cmp::Ordering) -> bool {
        match self {
            Self::Any(xs) => xs.iter().any(|e| e.test(compare)),
            Self::All(xs) => xs.iter().all(|e| e.test(compare)),
            Self::Atom(i, op) => {
                let c = compare(*i);
                match *op {
                    "=" => c.is_eq(),
                    "!=" => c.is_ne(),
                    "<" => c.is_lt(),
                    ">" => c.is_gt(),
                    "<=" => c.is_le(),
                    ">=" => c.is_ge(),
                    _ => unreachable!(),
                }
            }
        }
    }

    fn lean(&self, terms: &[super::Expr]) -> String {
        self.render(&|i, op| format!("({} {op} 0)", terms[i].lean_over("Rat")))
    }

    pub(super) fn render(&self, atom: &impl Fn(usize, &str) -> String) -> String {
        match self {
            Self::Atom(i, op) => {
                let op = match *op {
                    "!=" => "≠",
                    ">=" => "≥",
                    "<=" => "≤",
                    _ => op,
                };
                atom(*i, op)
            }
            Self::All(xs) | Self::Any(xs) => {
                let op = if matches!(self, Self::All(_)) {
                    " ∧ "
                } else {
                    " ∨ "
                };
                format!(
                    "({})",
                    xs.iter()
                        .map(|x| x.render(atom))
                        .collect::<Vec<_>>()
                        .join(op)
                )
            }
        }
    }
}

pub(super) enum Fold {
    Count,
    Probability(Predicate),
    Expectation,
    Sum,
    Minimum,
    Maximum,
    Find,
}

pub(in crate::goal) enum Plan {
    Axes(Space),
    Steps(roots::Steps),
    Factored(Box<super::factored::Graph>),
}
impl Plan {
    /// The work of a replay without a limit of its own. A certificate can
    /// claim anything, so the replay has to end, within minutes. A unit is a
    /// single step for steps and about ten thousand of them otherwise.
    pub(in crate::goal) fn replay_budget(&self) -> usize {
        match self {
            Self::Steps(_) => 100_000_000_000u64.min(usize::MAX as u64) as usize,
            Self::Axes(_) | Self::Factored(_) => 1 << 22,
        }
    }

    pub(in crate::goal) fn solve(
        &self,
        p: &Problem,
        left: &mut usize,
        trace: &mut Vec<Trial>,
        usage: &mut ResourceUsage,
    ) -> Result<Answer> {
        match self {
            Self::Axes(s) => s.solve(p, left, trace, usage),
            Self::Steps(s) => s.count(p, left, usage),
            Self::Factored(g) => g.solve(p, left, trace, usage),
        }
    }

    // `text` is the original question. Where no other proof exists or fits,
    // read it as one graph of expressions and prove the table of that graph.
    pub(in crate::goal) fn proof(
        &self,
        text: &str,
        p: &Problem,
        a: &Answer,
        work: usize,
    ) -> Result<String> {
        let table = || {
            let q = super::factored::read(text.trim());
            match q.as_ref().map(|q| (q, &q.space)) {
                Ok((q, Some(Self::Factored(g)))) => g.table_proof(q, a),
                _ => Err("Lean table limit".into()),
            }
        };
        match self {
            Self::Axes(s) => s
                .proof(p, a, work.min(LISTED))
                .or_else(|_| s.table_proof(p, a).ok_or(()))
                .or_else(|()| s.proof(p, a, work)),
            Self::Factored(g) if g.is_long() => super::periodic::proof(text.trim(), a),
            Self::Factored(g) => g.table_proof(p, a),
            Self::Steps(_) => table(),
        }
    }
}

// Lean needs over a millisecond for each listed choice, and about two seconds
// for the smallest table. List only what is as cheap as a table.
const LISTED: usize = 1 << 11;

pub(in crate::goal) struct Space {
    axes: Vec<Axis>,
    fold: Fold,
    filters: Vec<Predicate>,
    fixed: usize,
    // Conditions and observation that are more than polynomials.
    deferred: Option<(Vec<Expr>, Expr)>,
}

fn values(s: &str) -> Result<Vec<i32>> {
    let short = |x: i64| i32::try_from(x).map_err(|_| LIMIT.to_string());
    values_with_limit(s, 64)?.into_iter().map(short).collect()
}

pub(super) fn values_with_limit(s: &str, limit: usize) -> Result<Vec<i64>> {
    let int = |v: &str| v.trim().parse::<i64>().map_err(|_| BAD.to_string());
    let xs = if let Some(inner) = s.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        inner.split(',').map(int).collect::<Result<Vec<_>>>()?
    } else {
        let (a, b) = s.split_once("..").ok_or(BAD)?;
        let (a, b) = (int(a)?, int(b)?);
        if i128::from(b) - i128::from(a) >= limit as i128 {
            return Err(LIMIT.into());
        }
        (a..=b).collect()
    };
    if xs.is_empty() || xs.len() > limit {
        return Err(BAD.into());
    }
    Ok(xs)
}

fn observation(s: &str, tests: &mut Vec<String>) -> Result<(Fold, String)> {
    if s == "count" {
        return Ok((Fold::Count, "1".into()));
    }
    let (verb, body) = s.split_once(' ').ok_or(BAD)?;
    let fold = match verb {
        "sum" => Fold::Sum,
        "find" => Fold::Find,
        "minimum" => Fold::Minimum,
        "maximum" => Fold::Maximum,
        "expectation" => Fold::Expectation,
        "probability" => {
            return Ok((
                Fold::Probability(Predicate::parse(body, tests, 0)?),
                "1".into(),
            ))
        }
        _ => return Err(BAD.into()),
    };
    Ok((fold, body.into()))
}

pub(super) fn read(body: &str) -> Result<Problem> {
    let (facts, goal) = body.rsplit_once(';').ok_or(BAD)?;
    let mut tests = vec![];
    let mut filters = vec![];
    let (fold, query) = observation(goal.trim(), &mut tests)?;
    let mut names = vec![];
    let mut axes = vec![];
    let mut domains = [""; 8];
    let mut wide = false;
    let mut rows = vec![];
    for s in facts.split(';').map(str::trim) {
        if let Some(c) = s.strip_prefix("where ") {
            filters.push(Predicate::parse(c, &mut tests, 0)?);
            continue;
        }
        let (choice, decl, sep) = if let Some(rest) = s.strip_prefix("draw ") {
            (Choice::Draw, rest, " from ")
        } else if let Some(rest) = s.strip_prefix("pick ") {
            (Choice::Pick, rest, " from ")
        } else {
            (Choice::Independent, s, " in ")
        };
        let Some((ids, domain)) = decl.split_once(sep) else {
            if choice != Choice::Independent {
                return Err(BAD.into());
            }
            rows.push(s.to_string());
            continue;
        };
        let xs = match values(domain.trim()) {
            Ok(xs) => xs,
            Err(e)
                if e == LIMIT && matches!(fold, Fold::Count) && choice == Choice::Independent =>
            {
                // Defer this interval without materializing its positions.
                // The ordinary fold below never sees a deferred axis.
                wide = true;
                vec![]
            }
            Err(e) => return Err(e),
        };
        let ids = ids.split(',').map(str::trim).collect::<Vec<_>>();
        if names.len() + ids.len() > 8 {
            return Err(LIMIT.into());
        }
        for (i, &id) in ids.iter().enumerate() {
            domains[names.len()] = domain.trim();
            names.push(id);
            rows.push(format!("{id}:real"));
            axes.push(Axis {
                coordinate: 0,
                values: xs.clone(),
                choice,
                preceding: if choice == Choice::Independent { 0 } else { i },
            });
        }
    }
    if axes.is_empty() {
        return Err(BAD.into());
    }
    let atoms = tests.len();
    let bare = rows.len() == axes.len();
    rows.extend(tests.iter().cloned());
    rows.push(format!("find {query}"));
    // A named attribute must be computed from the bound positions. Never
    // assign arbitrary probability mass to an unresolved continuous input.
    let parsed = theory::expand(&rows.join("; "), &names).and_then(|s| model::read(&s));
    if wide {
        if !bare || axes.iter().any(|a| a.choice != Choice::Independent) {
            return Err(LIMIT.into());
        }
        let mut p = parsed.map_err(|_| LIMIT)?;
        if p.vars.len() != names.len() || p.rows.len() != atoms || !p.guards.is_empty() {
            return Err(LIMIT.into());
        }
        let ranges = p
            .vars
            .iter()
            .map(|name| names.iter().position(|v| v == name).map(|i| domains[i]))
            .collect::<Option<Vec<_>>>()
            .ok_or(LIMIT)?;
        let steps = may(Rule::OtherRoot).then(|| roots::Steps::compile(&p, &ranges, filters));
        p.space = Some(Plan::Steps(steps.flatten().ok_or(LIMIT)?));
        p.task = Goal::Measure;
        return Ok(p);
    }
    let (mut p, deferred) = match parsed {
        Ok(p) => (p, None),
        Err(reason) if bare => {
            let plan = expressions(&names, &tests, &query).map_err(|_| reason)?;
            (
                Problem::observation(Goal::Measure, names.iter().map(|s| s.to_string()).collect()),
                Some(plan),
            )
        }
        Err(reason) => return Err(reason),
    };
    if p.vars.len() != names.len() {
        return Err("unbound space coordinate".into());
    }
    for (axis, name) in axes.iter_mut().zip(names) {
        axis.coordinate = p.vars.iter().position(|v| v == name).ok_or(BAD)?;
    }
    p.task = Goal::Measure;
    p.space = Some(Plan::Axes(Space {
        axes,
        fold,
        filters,
        fixed: if deferred.is_some() {
            0
        } else {
            p.rows.len().checked_sub(atoms).ok_or(BAD)?
        },
        deferred,
    }));
    Ok(p)
}

// The conditions and the observation as they are written.
fn expressions(names: &[&str], tests: &[String], query: &str) -> Result<(Vec<Expr>, Expr)> {
    let mut symbols = model::Symbols::new();
    for (i, name) in names.iter().enumerate() {
        let object = model::Object::Scalar(Expr::Variable(i));
        if symbols.insert(model::name(name)?.into(), object).is_some() {
            return Err(BAD.into());
        }
    }
    let parse = |text: &str| -> Result<Expr> {
        let mut r = Reader {
            text,
            names: &mut vec![],
            definitions: &[],
            checks: &mut vec![],
            symbols: Some(&symbols),
            mode: ReadMode::Deferred,
            left: 48,
        };
        let e = r.sum()?;
        if r.peek().is_some() || !r.checks.is_empty() || !e.valid_observation() {
            return Err(BAD.into());
        }
        Ok(e)
    };
    let tests = tests
        .iter()
        .map(|s| parse(s.strip_suffix("=0").ok_or(BAD)?));
    Ok((tests.collect::<Result<_>>()?, parse(query)?))
}

impl Space {
    // Equations, conditions to combine and the observation.
    fn stated<'a>(&'a self, p: &'a Problem) -> Option<(&'a [Expr], &'a [Expr], &'a Expr)> {
        Some(if let Some((tests, target)) = &self.deferred {
            (&[][..], tests.as_slice(), target)
        } else {
            let (fixed, tests) = p.original.split_at(self.fixed);
            (fixed, tests, &p.target.as_ref()?.0)
        })
    }

    // The same question as one graph of expressions.
    fn graph(&self, p: &Problem) -> Option<(super::factored::Graph, Goal)> {
        let (fixed, tests, target) = self.stated(p)?;
        let mut domains = vec![&[][..]; self.axes.len()];
        let mut drawn: Vec<(Vec<usize>, bool)> = vec![];
        for axis in &self.axes {
            domains[axis.coordinate] = axis.values.as_slice();
            if axis.choice != Choice::Independent {
                if axis.preceding == 0 {
                    drawn.push((vec![], axis.choice == Choice::Pick));
                }
                drawn.last_mut()?.0.push(axis.coordinate);
            }
        }
        let conditions = (fixed, tests, self.filters.as_slice());
        super::factored::Graph::from_axes(
            &domains, drawn, &p.guards, conditions, &self.fold, target,
        )
    }

    fn table_proof(&self, p: &Problem, a: &Answer) -> Option<String> {
        let (graph, goal) = self.graph(p)?;
        let q = Problem::observation(goal, p.vars.clone());
        graph.table_proof(&q, a).ok()
    }

    /// The side of a best value, if one is asked.
    pub(super) fn best(&self) -> Option<Goal> {
        match self.fold {
            Fold::Minimum => Some(Goal::Minimum),
            Fold::Maximum => Some(Goal::Maximum),
            _ => None,
        }
    }

    pub(in crate::goal) fn solve(
        &self,
        p: &Problem,
        left: &mut usize,
        trace: &mut Vec<Trial>,
        usage: &mut ResourceUsage,
    ) -> Result<Answer> {
        let (graph, goal) = self.graph(p).ok_or(BAD)?;
        let task = Problem::observation(goal, p.vars.clone());
        graph.solve(&task, left, trace, usage)
    }

    // Lean enumerates input positions independently. In particular it never
    // sees a native cache key, transition, multiplicity or feasible count.
    // A total natural expression needs no partial-operation guard. Keep
    // subtraction at the comparison, never inside truncated Nat arithmetic.
    fn natural(&self, e: &Expr) -> Option<String> {
        match e {
            Expr::Number(q) if q.is_integer() && q >= &Q::zero() => Some(format!("({q}:Nat)")),
            Expr::Variable(j)
                if self
                    .axes
                    .iter()
                    .any(|a| a.coordinate == *j && a.values.iter().all(|v| *v >= 0)) =>
            {
                Some(format!("v{j}"))
            }
            Expr::Apply(op @ ('+' | '*'), x, y) => {
                Some(format!("({} {op} {})", self.natural(x)?, self.natural(y)?))
            }
            Expr::Power(x, k) => Some(format!("({}^{k})", self.natural(x)?)),
            Expr::Scalar(name, xs)
                if name == "mod"
                    && xs.len() == 2
                    && matches!(&xs[1],Expr::Number(q) if q>&Q::zero()) =>
            {
                Some(format!(
                    "({} % {})",
                    self.natural(&xs[0])?,
                    self.natural(&xs[1])?
                ))
            }
            _ => None,
        }
    }

    // Place each conjunct at the first depth where all its operands
    // are bound. Count visited prefixes before emitting the nested fold.
    fn prefix_proof(&self, a: &Answer, mut room: usize) -> Option<String> {
        let (tests, target) = self.deferred.as_ref()?;
        if self
            .axes
            .iter()
            .any(|a| a.choice != Choice::Independent || a.values.iter().any(|v| *v < 0))
        {
            return None;
        }
        let mut stages = vec![vec![]; self.axes.len()];
        let mut stack = self.filters.iter().collect::<Vec<_>>();
        while let Some(filter) = stack.pop() {
            match filter {
                Predicate::All(children) => stack.extend(children),
                Predicate::Any(_) => return None,
                Predicate::Atom(i, _) => {
                    let e = tests.get(*i)?;
                    let Expr::Apply('-', x, y) = e else {
                        return None;
                    };
                    let (u, v) = (self.natural(x)?, self.natural(y)?);
                    let mask = e.variables();
                    let at = self
                        .axes
                        .iter()
                        .rposition(|a| mask & (1 << a.coordinate) != 0)
                        .unwrap_or(0);
                    stages[at].push((filter, e, filter.render(&|_, op| format!("({u} {op} {v})"))));
                }
            }
        }
        let (mut body, claim) = match (&self.fold, a) {
            (Fold::Sum, Answer::Value { value }) => (
                format!("[{}]", self.natural(target)?),
                format!("output.sum = {value}"),
            ),
            (Fold::Count, Answer::Count { count }) => {
                ("[1]".to_string(), format!("output.length = {count}"))
            }
            _ => return None,
        };
        let mut frontier = vec![vec![]];
        for (axis, tests) in self.axes.iter().zip(&stages) {
            let mut next = vec![];
            for row in frontier {
                for &v in &axis.values {
                    room = room.checked_sub(1)?;
                    let mut values = row.clone();
                    values.push((Expr::Variable(axis.coordinate), Q::from_integer(v.into())));
                    let mut keep = true;
                    for (f, e, _) in tests {
                        let x = e.evaluate(&values).ok()?;
                        if !f.test(&|_| x.cmp(&Q::zero())) {
                            keep = false;
                            break;
                        }
                    }
                    if keep {
                        next.push(values)
                    }
                }
            }
            frontier = next;
        }
        for (axis, tests) in self.axes.iter().zip(stages).rev() {
            if !tests.is_empty() {
                let test = tests
                    .into_iter()
                    .map(|(_, _, s)| s)
                    .collect::<Vec<_>>()
                    .join(" ∧ ");
                body = format!("if {test} then ({body}) else []");
            }
            let name = format!("v{}", axis.coordinate);
            let name = if body.contains(&name) { &name } else { "_" };
            body = format!(
                "({:?} : List Nat).flatMap fun {name} => {body}",
                axis.values
            );
        }
        Some(format!("import Std\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 8192\ndef output : List Nat := {body}\ntheorem certified : {claim} := by decide +kernel\n#print axioms certified\n"))
    }

    pub(in crate::goal) fn proof(&self, p: &Problem, a: &Answer, work: usize) -> Result<String> {
        // Each prefix of k picked positions occurs exactly once in
        // increasing order. Count C(n,k) incrementally, per pick group.
        let (mut width, mut cost) = (1usize, 0usize);
        for axis in &self.axes {
            if axis.choice == Choice::Pick {
                width = width
                    .checked_mul(axis.values.len().saturating_sub(axis.preceding))
                    .ok_or("Lean enumeration limit")?
                    / (axis.preceding + 1);
            } else if axis.choice == Choice::Draw {
                width = width
                    .checked_mul(axis.values.len().saturating_sub(axis.preceding))
                    .ok_or("Lean enumeration limit")?;
            } else {
                width = width
                    .checked_mul(axis.values.len())
                    .ok_or("Lean enumeration limit")?;
            }
            cost = cost.checked_add(width).ok_or("Lean enumeration limit")?;
            if cost > work {
                return self
                    .prefix_proof(a, work)
                    .ok_or_else(|| "Lean enumeration limit".into());
            }
        }
        let (fixed, tests, target) = self.stated(p).ok_or(BAD)?;
        let shown = target.lean_over("Rat");
        let value = match a {
            Answer::Count { count } => count,
            Answer::Value { value } => value,
            _ => return Err(BAD.into()),
        };
        let test = match self.fold {
            Fold::Probability(ref predicate) => {
                format!("(if {} then (1:Rat) else 0)", predicate.lean(tests))
            }
            _ => shown,
        };
        let mut conditions = fixed
            .iter()
            .map(|e| format!("({} = 0)", e.lean_over("Rat")))
            .collect::<Vec<_>>();
        conditions.extend(self.filters.iter().map(|f| f.lean(tests)));
        if conditions.is_empty() {
            conditions.push("True".into())
        }
        conditions.extend(p.guards.iter().map(|g| format!("({})", g.claim())));
        let list = self.enumerate(format!(
            "if {} then [{test}] else []",
            conditions.join(" ∧ ")
        ));
        let y = format!("({value} : Rat)");
        let claim = match self.fold {
            Fold::Count => format!("output.length = {value}"),
            Fold::Sum => format!("output.sum = {y}"),
            Fold::Probability(_) | Fold::Expectation => {
                format!("output ≠ [] ∧ output.sum = (output.length : Rat) * {y}")
            }
            Fold::Find => format!("output ≠ [] ∧ output.all (fun v => v == {y}) = true"),
            Fold::Minimum | Fold::Maximum => {
                let cmp = if matches!(self.fold, Fold::Maximum) {
                    "≤"
                } else {
                    "≥"
                };
                format!("output.contains {y} = true ∧ output.all (fun v => decide (v {cmp} {y})) = true")
            }
        };
        let mut extra = String::new();
        let mut claim = claim;
        if self.deferred.is_some() {
            extra += super::SORT;
            extra += crate::goal::composition::NATURAL_DEFS;
            let mut domains = vec![];
            for e in tests.iter().chain([target]) {
                crate::goal::composition::scalar_guards(e, &mut domains);
            }
            if !domains.is_empty() {
                let failures =
                    self.enumerate(format!("if {} then [] else [()]", domains.join(" ∧ ")));
                extra += &format!("def invalid : List Unit := {failures}\n");
                claim = format!("invalid = [] ∧ ({claim})");
            }
        }
        let theorem = p.theorem("", &claim, "by decide +kernel");
        Ok(format!("import Std\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 8192\n{extra}def output : List Rat := {list}\n{theorem}\n#print axioms certified\n"))
    }
    fn enumerate(&self, mut list: String) -> String {
        for (i, axis) in self.axes.iter().enumerate().rev() {
            if axis.preceding > 0 && axis.choice == Choice::Draw {
                let valid = (i - axis.preceding..i)
                    .map(|j| format!("_j{j} ≠ _j{i}"))
                    .collect::<Vec<_>>()
                    .join(" ∧ ");
                list = format!("if {valid} then ({list}) else []");
            }
            let v = format!("v{}", axis.coordinate);
            let name = if list.contains(&v) { &v } else { "_" };
            let mut domain = format!("({:?} : List Rat).zipIdx", axis.values);
            if axis.choice == Choice::Pick && axis.preceding > 0 {
                domain = format!("({domain}.drop (_j{} + 1))", i - 1);
            }
            list = format!("{domain}.flatMap fun ({name}, _j{i}) => {list}");
        }
        list
    }
}
