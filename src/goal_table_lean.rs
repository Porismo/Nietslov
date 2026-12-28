//! Lean proofs for finite questions answered from a table of partial
//! results. `lean/Table.lean` proves once that merging equal partial results
//! never changes a count, a sum or an optimum. An export states the question
//! in full and writes the table as one small function per choice. The kernel
//! checks that these functions are the table of that question, then runs them.
#[path = "goal_paths_lean.rs"]
mod links;

use super::{Domain, Graph, Id, Measure, Node};
use crate::{
    goal::{input::Problem, Answer, Goal},
    Int, Nat, Rational, Result,
};
use indexmap::IndexMap;
use links::{Link, Net, Open};
use std::{fmt::Write, rc::Rc};

const THEORY: &str = include_str!("../lean/Table.lean");
const PATHS: &str = include_str!("../lean/Paths.lean");
const LIMIT: &str = "Lean table limit";
const MISSING: &str = "factored search has no Lean export";
// One unit takes Lean about ten microseconds and a kilobyte. Trying a value
// costs eight units and one per step. Every choice also costs 32 units for
// each part of the question that is still open.
const WORK: usize = 1 << 20;
// Shared expressions are written out wherever they are used.
const SIZE: usize = 1 << 14;
// Steps for finding an order in which to choose the values.
const PLAN: usize = 262_144;
// Values up to this size name themselves in a set of used values.
const NAMED: u64 = 1 << 10;

/// A list of the question and its number.
struct List {
    id: usize,
    of: Vec<i64>,
}

impl List {
    // The comparison that holds from each value to the next.
    fn runs(&self) -> Option<&'static str> {
        let all = |f: fn(&i64, &i64) -> bool| self.of.windows(2).all(|w| f(&w[0], &w[1]));
        match () {
            () if all(|a, b| a < b) => Some("<"),
            () if all(|a, b| a > b) => Some(">"),
            () => None,
        }
    }

    fn named(&self) -> bool {
        self.of.iter().all(|v| v.unsigned_abs() <= NAMED)
    }
}

#[derive(Clone)]
enum Term {
    Num(i128),
    Var(usize),
    Choice,       // the value given to the current variable
    Saved(usize), // a number carried from an earlier choice
    Binary(char, Rc<Term>, Rc<Term>),
    Power(Rc<Term>, u32),
    Look(Rc<List>, Rc<Term>), // the value at a place of a list
}
type Sum = Vec<(i128, Term)>;

impl Term {
    fn any(&self, test: &impl Fn(&Term) -> bool) -> bool {
        test(self)
            || match self {
                Term::Binary(_, a, b) => a.any(test) || b.any(test),
                Term::Power(a, _) | Term::Look(_, a) => a.any(test),
                _ => false,
            }
    }

    fn has(&self, j: usize) -> bool {
        self.any(&|t| matches!(t, Term::Var(i) if *i == j))
    }

    fn known(&self) -> bool {
        !self.any(&|t| matches!(t, Term::Var(_)))
    }

    fn size(&self) -> usize {
        1 + match self {
            Term::Binary(_, a, b) => a.size() + b.size(),
            Term::Power(a, _) | Term::Look(_, a) => a.size(),
            _ => 0,
        }
    }

    // Variables in the order in which they are read.
    fn reads(&self, out: &mut Vec<usize>) {
        match self {
            Term::Var(j) => out.push(*j),
            Term::Binary(_, a, b) => {
                a.reads(out);
                b.reads(out);
            }
            Term::Power(a, _) | Term::Look(_, a) => a.reads(out),
            _ => (),
        }
    }

    // `Nietslov.Table.reach` bounds terms of one variable and constants.
    fn alone(&self) -> Option<usize> {
        let mut found = vec![];
        self.reads(&mut found);
        let j = *found.first()?;
        let other = |t: &Term| match t {
            Term::Var(i) => *i != j,
            Term::Choice | Term::Saved(_) => true,
            _ => false,
        };
        (!self.any(&other)).then_some(j)
    }

    // Replace leaves from left to right.
    fn map(&self, f: &mut impl FnMut(&Term) -> Option<Term>) -> Term {
        f(self).unwrap_or_else(|| match self {
            Term::Binary(op, a, b) => {
                let a = Rc::new(a.map(f));
                Term::Binary(*op, a, Rc::new(b.map(f)))
            }
            Term::Power(a, k) => Term::Power(Rc::new(a.map(f)), *k),
            Term::Look(l, a) => Term::Look(l.clone(), Rc::new(a.map(f))),
            t => t.clone(),
        })
    }

    fn choose(&self, j: usize) -> Term {
        self.map(&mut |t| matches!(t, Term::Var(i) if *i == j).then_some(Term::Choice))
    }

    // Keep evaluated numbers, never the choices they came from.
    fn hold(&self, saved: &mut usize, steps: &mut Vec<Step>) -> Term {
        self.map(&mut |t| {
            (!matches!(t, Term::Num(_)) && t.known()).then(|| {
                steps.push(Step::Force(t.clone()));
                *saved += 1;
                Term::Saved(*saved - 1)
            })
        })
    }

    fn value(&self, choice: i128, saved: &[i128]) -> Option<i128> {
        match self {
            Term::Num(z) => Some(*z),
            Term::Var(_) => None,
            Term::Choice => Some(choice),
            Term::Saved(i) => Some(saved[*i]),
            Term::Power(a, k) => a.value(choice, saved)?.checked_pow(*k),
            Term::Look(l, a) => {
                let place = usize::try_from(a.value(choice, saved)?).ok()?;
                l.of.get(place).map(|&v| v.into())
            }
            Term::Binary(op, a, b) => {
                let (a, b) = (a.value(choice, saved)?, b.value(choice, saved)?);
                match op {
                    '+' => a.checked_add(b),
                    '-' => a.checked_sub(b),
                    '*' => a.checked_mul(b),
                    '>' => Some(a.max(b)),
                    '<' => Some(a.min(b)),
                    _ => a.checked_rem_euclid(b),
                }
            }
        }
    }

    // The question as a reader writes it. `level` is the binding strength
    // of the surrounding operator.
    fn written(&self, level: u8) -> String {
        let (own, text) = match self {
            Term::Num(z) if *z < 0 => (0, z.to_string()),
            Term::Num(z) => (9, z.to_string()),
            Term::Var(j) => (9, format!("v{j}")),
            Term::Choice => (9, "v".into()),
            Term::Saved(i) => (9, format!("a{i}")),
            // Lean is slow to infer the type of an exponent.
            Term::Power(a, k) => (3, format!("{} ^ ({k} : Nat)", a.written(4))),
            Term::Look(l, a) => (4, format!("pick d{} {}", l.id, a.written(9))),
            Term::Binary(op @ ('>' | '<'), a, b) => (
                4,
                format!(
                    "{} {} {}",
                    if *op == '>' { "max" } else { "min" },
                    a.written(9),
                    b.written(9)
                ),
            ),
            Term::Binary(op, a, b) => {
                let own = if matches!(op, '+' | '-') { 1 } else { 2 };
                (
                    own,
                    format!("{} {op} {}", a.written(own), b.written(own + 1)),
                )
            }
        };
        if own < level {
            format!("({text})")
        } else {
            text
        }
    }

    // The same expression as data for the general theorem.
    fn data(&self) -> String {
        match self {
            Term::Num(z) => format!("(.num {})", literal(*z)),
            Term::Var(j) => format!("(.var {j})"),
            Term::Power(a, k) => format!("(.pow {} {k})", a.data()),
            Term::Look(l, a) => format!("(.look d{} {})", l.id, a.data()),
            Term::Binary(op, a, b) => {
                let op = match op {
                    '+' => "add",
                    '-' => "sub",
                    '*' => "mul",
                    '>' => "max",
                    '<' => "min",
                    _ => "mod",
                };
                format!("(.bin .{op} {} {})", a.data(), b.data())
            }
            Term::Choice | Term::Saved(_) => unreachable!(),
        }
    }

    // One step of the table, in the operations the kernel evaluates.
    fn code(&self) -> String {
        match self {
            Term::Num(z) => literal(*z),
            Term::Power(a, k) => format!("(Int.pow {} {k})", a.code()),
            Term::Look(l, a) => format!("(pick d{} {})", l.id, a.code()),
            Term::Binary(op, a, b) => {
                let op = match op {
                    '+' => "Int.add",
                    '-' => "Int.sub",
                    '*' => "Int.mul",
                    '>' => "max",
                    '<' => "min",
                    _ => "Int.emod",
                };
                format!("({op} {} {})", a.code(), b.code())
            }
            t => t.written(9),
        }
    }
}

fn literal(z: i128) -> String {
    if z < 0 {
        format!("({z})")
    } else {
        z.to_string()
    }
}

fn plus(a: Term, c: i128, b: Term) -> Term {
    let b = Term::Binary('*', Rc::new(Term::Num(c)), Rc::new(b));
    Term::Binary('+', Rc::new(a), Rc::new(b))
}

struct Test {
    left: Term,
    op: &'static str,
    right: Term,
}

#[derive(Clone, Copy)]
enum Rel {
    Eq,
    Ne,
    Le,
}

// A comparison of `sum + rest` with zero.
#[derive(Clone)]
struct Row {
    rel: Rel,
    sum: Term,
    rest: Sum,
}

// `Nietslov.Table.linear`
fn linear(c: i128, t: &Term, sum: &mut i128, rest: &mut Vec<(i128, Term)>) -> Option<()> {
    match t {
        Term::Num(z) => *sum = sum.checked_add(c.checked_mul(*z)?)?,
        Term::Binary(op @ ('+' | '-'), a, b) => {
            let d = if *op == '+' { c } else { c.checked_neg()? };
            linear(d, b, sum, rest)?;
            linear(c, a, sum, rest)?;
        }
        Term::Binary('*', k, b) if matches!(**k, Term::Num(_)) => {
            let Term::Num(k) = **k else { unreachable!() };
            linear(c.checked_mul(k)?, b, sum, rest)?;
        }
        // Terms are collected from the last to the first.
        t => rest.push((c, t.clone())),
    }
    Some(())
}

impl Test {
    fn row(&self) -> Option<Row> {
        let (rel, mut sum, a, b) = match self.op {
            "=" => (Rel::Eq, 0, &self.left, &self.right),
            "!=" => (Rel::Ne, 0, &self.left, &self.right),
            "<" => (Rel::Le, 1, &self.left, &self.right),
            "<=" => (Rel::Le, 0, &self.left, &self.right),
            ">" => (Rel::Le, 1, &self.right, &self.left),
            _ => (Rel::Le, 0, &self.right, &self.left),
        };
        let mut rest = vec![];
        linear(-1, b, &mut sum, &mut rest)?;
        linear(1, a, &mut sum, &mut rest)?;
        rest.reverse();
        Some(Row {
            rel,
            sum: Term::Num(sum),
            rest,
        })
    }

    fn written(&self) -> String {
        let op = match self.op {
            "!=" => "≠",
            "<=" => "≤",
            ">=" => "≥",
            op => op,
        };
        let mut left = self.left.written(1);
        if self.left.known() && self.right.known() {
            left = format!("({left} : Int)");
        }
        format!("{left} {op} {}", self.right.written(1))
    }

    fn data(&self) -> String {
        let op = match self.op {
            "=" => "eq",
            "!=" => "ne",
            "<" => "lt",
            "<=" => "le",
            ">" => "gt",
            _ => "ge",
        };
        format!("⟨{}, .{op}, {}⟩", self.left.data(), self.right.data())
    }
}

enum Step {
    // The first three save a number for later choices.
    Force(Term),
    Within(Term, i128, i128),
    AtMost(Term, i128, i128),
    Finish(Rel, Term),
    Shift(Term),
    // Pairs of points. It saves sets.
    Link(Link),
}

struct Stage {
    axis: usize,
    // How many numbers and sets of used values earlier choices left.
    saved: usize,
    sets: usize,
    // Take a value that the set lacks. The last choice of a group needs no
    // new set, the first one has none yet.
    marks: Vec<(Option<usize>, bool)>,
    steps: Vec<Step>,
    // The numbers and sets that later choices need.
    next: Vec<usize>,
    kept: Vec<usize>,
}

struct Program {
    order: Vec<usize>,
    stages: Vec<Stage>,
    // What is still open at each stage, added up.
    width: usize,
    // The value of a completed choice, or none if a constant test fails.
    end: Option<i128>,
}

struct Total {
    count: Int,
    sum: Int,
    low: i128,
    high: i128,
}

struct Question<'a> {
    names: &'a [String],
    lists: Vec<Rc<List>>,
    // What each variable runs over. Draws from a list that repeats a value
    // choose places, and `values` holds that list.
    domains: Vec<Rc<List>>,
    values: Vec<Option<Rc<List>>>,
    // Variables that all take different values.
    groups: Vec<Vec<usize>>,
    tests: Vec<Test>,
    nets: Vec<Net>,
    target: Term,
}

// The number of a value in a set, as in `Nietslov.Table.code`.
fn code(v: i64) -> u64 {
    2 * v.unsigned_abs() - u64::from(v < 0)
}

// `Nietslov.Table.take`. Return the finished part, starting at `sum`.
fn take(
    j: usize,
    mut sum: Term,
    rest: &Sum,
    saved: &mut usize,
    steps: &mut Vec<Step>,
) -> (Term, Sum) {
    let mut open = vec![];
    for (c, t) in rest {
        if !t.has(j) {
            open.push((*c, t.clone()));
            continue;
        }
        let t = t.choose(j);
        if t.known() {
            sum = plus(sum, *c, t);
            continue;
        }
        open.push((*c, t.hold(saved, steps)));
    }
    (sum, open)
}

impl Question<'_> {
    // The least and greatest value of a sum of later choices.
    fn reach(&self, rest: &Sum) -> Option<Option<(i128, i128)>> {
        let (mut low, mut high) = (0i128, 0i128);
        for (c, t) in rest {
            let Some(j) = t.alone() else {
                return Some(None);
            };
            let t = t.map(&mut |t| matches!(t, Term::Var(_)).then_some(Term::Choice));
            let at = |&v: &i64| c.checked_mul(t.value(v.into(), &[])?);
            let ends = self.domains[j].of.iter().map(at);
            let ends = ends.collect::<Option<Vec<_>>>()?;
            low = low.checked_add(*ends.iter().min()?)?;
            high = high.checked_add(*ends.iter().max()?)?;
        }
        Some(Some((low, high)))
    }

    fn compile(&self, order: &[usize]) -> Option<Program> {
        let mut rows = self
            .tests
            .iter()
            .map(Test::row)
            .collect::<Option<Vec<_>>>()?;
        let (mut base, mut gain) = (0, vec![]);
        linear(1, &self.target, &mut base, &mut gain)?;
        gain.reverse();
        let mut stages: Vec<Stage> = vec![];
        let (mut count, mut sets, mut width) = (0, 0, 0);
        let size = |sum: &Sum| sum.iter().map(|(_, t)| t.size()).sum::<usize>();
        let mut groups: Vec<_> = self.groups.iter().map(|g| (None, g.clone())).collect();
        let mut nets = self.nets.iter().map(Net::start).collect::<Vec<_>>();
        for &j in order {
            width += rows.iter().map(|r| 1 + size(&r.rest)).sum::<usize>() + size(&gain);
            width += groups.iter().map(|(_, g)| 1 + g.len()).sum::<usize>();
            width += nets.iter().map(Open::size).sum::<usize>();
            let (mut marks, mut kept, old) = (vec![], vec![], sets);
            groups.retain_mut(|(set, rest)| {
                if let Some(at) = rest.iter().position(|&i| i == j) {
                    rest.remove(at);
                    marks.push((*set, rest.is_empty()));
                    if rest.is_empty() {
                        return false;
                    }
                    let new = marks.iter().filter(|(_, last)| !last).count() - 1;
                    *set = Some(sets + new);
                }
                if let Some(i) = set {
                    kept.push(*i);
                    *i = kept.len() - 1;
                }
                true
            });
            sets += marks.iter().filter(|(_, last)| !last).count();
            let mut saved = count;
            let mut steps = vec![];
            let mut open = vec![];
            for row in rows {
                if !row.rest.iter().any(|(_, t)| t.has(j)) {
                    open.push(row);
                    continue;
                }
                let (sum, rest) = take(j, row.sum, &row.rest, &mut saved, &mut steps);
                if rest.is_empty() {
                    steps.push(Step::Finish(row.rel, sum));
                    continue;
                }
                steps.push(match (row.rel, self.reach(&rest)?) {
                    (Rel::Eq, Some((a, b))) => Step::Within(sum, -b, -a),
                    (Rel::Le, Some((a, b))) => Step::AtMost(sum, -b, -a),
                    _ => Step::Force(sum),
                });
                open.push(Row {
                    rel: row.rel,
                    sum: Term::Saved(saved),
                    rest,
                });
                saved += 1;
            }
            let choose = |net: Open| net.choose(j, &mut saved, &mut sets, &mut steps);
            nets = nets.into_iter().filter_map(choose).collect();
            if gain.iter().any(|(_, t)| t.has(j)) {
                let sum;
                (sum, gain) = take(j, Term::Num(0), &gain, &mut saved, &mut steps);
                steps.push(Step::Shift(sum));
            }
            // Number what remains in the order in which it is stored.
            let mut next = vec![];
            let mut pass = |t: &Term| {
                t.map(&mut |t| {
                    let Term::Saved(i) = t else { return None };
                    next.push(*i);
                    Some(Term::Saved(next.len() - 1))
                })
            };
            for row in &mut open {
                row.sum = pass(&row.sum);
                row.rest.iter_mut().for_each(|(_, t)| *t = pass(t));
            }
            for net in &mut nets {
                net.keep(&mut pass, &mut kept);
            }
            gain.iter_mut().for_each(|(_, t)| *t = pass(t));
            rows = open;
            let before = (count, old);
            (count, sets) = (next.len(), kept.len());
            stages.push(Stage {
                axis: j,
                saved: before.0,
                sets: before.1,
                marks,
                steps,
                next,
                kept,
            });
        }
        // Only constants are left, and pairs of points if there was no choice.
        if !nets.is_empty() {
            return None;
        }
        let total = |start: i128, rest: &Sum| {
            rest.iter().try_fold(start, |v, (c, t)| {
                v.checked_add(c.checked_mul(t.value(0, &[])?)?)
            })
        };
        let mut holds = true;
        for row in &rows {
            holds &= row.rel.holds(total(row.sum.value(0, &[])?, &row.rest)?);
        }
        let value = total(base, &gain)?;
        Some(Program {
            order: order.to_vec(),
            stages,
            width,
            end: holds.then_some(value),
        })
    }

    // Visit every partial result once. Give up beyond `limit` units.
    fn run(&self, program: &Program, limit: usize) -> Option<(usize, Option<Total>)> {
        let mut spent = program.width.checked_mul(32).filter(|&n| n <= limit)?;
        let one = Total {
            count: Int::from(1),
            sum: Int::ZERO,
            low: 0,
            high: 0,
        };
        let mut states = IndexMap::from([((Vec::new(), Vec::new()), one)]);
        for stage in &program.stages {
            let mut next = IndexMap::<(Vec<i128>, Vec<Nat>), Total>::new();
            let xs = &self.domains[stage.axis].of;
            let steps = stage.steps.iter().map(Step::cost).sum::<usize>();
            spent = states
                .len()
                .checked_mul(xs.len() * (8 + 2 * stage.marks.len() + steps))
                .and_then(|n| spent.checked_add(n))
                .filter(|&n| n <= limit)?;
            for ((numbers, sets), total) in &states {
                'choice: for &x in xs {
                    let mut sets: Vec<Nat> = sets.clone();
                    for &(set, last) in &stage.marks {
                        let mut used = set.map_or(Nat::ZERO, |i| sets[i].clone());
                        if used.bit(code(x)) {
                            continue 'choice;
                        }
                        if !last {
                            used.set_bit(code(x), true);
                            sets.push(used);
                        }
                    }
                    let mut saved = numbers.clone();
                    let mut gain = 0;
                    for step in &stage.steps {
                        let t = match step {
                            Step::Link(link) if link.run(&saved, &mut sets)? => continue,
                            Step::Link(_) => continue 'choice,
                            Step::Force(t)
                            | Step::Within(t, ..)
                            | Step::AtMost(t, ..)
                            | Step::Finish(_, t)
                            | Step::Shift(t) => t,
                        };
                        let v = t.value(x.into(), &saved)?;
                        match *step {
                            Step::Force(_) => saved.push(v),
                            Step::Within(_, a, b) if (a..=b).contains(&v) => saved.push(v),
                            Step::AtMost(_, a, b) if v <= b => saved.push(v.max(a)),
                            Step::Finish(rel, _) if rel.holds(v) => (),
                            Step::Shift(_) => gain = v,
                            _ => continue 'choice,
                        }
                    }
                    let key = (
                        stage.next.iter().map(|&i| saved[i]).collect(),
                        stage.kept.iter().map(|&i| sets[i].clone()).collect(),
                    );
                    let new = Total {
                        count: total.count.clone(),
                        sum: &total.sum + &total.count * gain,
                        low: total.low.checked_add(gain)?,
                        high: total.high.checked_add(gain)?,
                    };
                    match next.get_mut(&key) {
                        Some(t) => {
                            t.count += new.count;
                            t.sum += new.sum;
                            t.low = t.low.min(new.low);
                            t.high = t.high.max(new.high);
                        }
                        None => drop(next.insert(key, new)),
                    }
                }
            }
            states = next;
        }
        let total = match (states.pop(), program.end) {
            (Some((_, t)), Some(v)) => Some(Total {
                sum: t.sum + &t.count * v,
                low: t.low.checked_add(v)?,
                high: t.high.checked_add(v)?,
                count: t.count,
            }),
            _ => None,
        };
        Some((spent, total))
    }

    fn plan(&self) -> Result<(Program, Option<Total>)> {
        let mut limit = WORK;
        let mut best = None;
        for order in self.orders() {
            let Some(program) = self.compile(&order) else {
                continue;
            };
            if let Some((spent, total)) = self.run(&program, limit) {
                limit = spent.saturating_sub(1);
                best = Some((program, total));
            }
        }
        best.ok_or_else(|| LIMIT.into())
    }

    // Orders in which to choose the values. Try the declared one first.
    fn orders(&self) -> [Vec<usize>; 3] {
        // An expression may accumulate a sum in a different order than
        // either the declarations or the comparisons suggest.
        let mut walk = vec![];
        self.target.reads(&mut walk);
        for t in self.tests.iter().rev() {
            t.left.reads(&mut walk);
            t.right.reads(&mut walk);
        }
        self.nets.iter().for_each(|net| net.reads(&mut walk));
        let declared = (0..self.domains.len()).collect::<Vec<_>>();
        walk.extend(&declared);
        let mut seen = vec![false; declared.len()];
        walk.retain(|&j| !std::mem::replace(&mut seen[j], true));
        let near = self.adjacent().unwrap_or_else(|| declared.clone());
        [declared, walk, near]
    }

    // Keep nearby comparisons together. Prefer an axis that releases the
    // most existing neighbors, then one that opens the fewest new ones.
    fn adjacent(&self) -> Option<Vec<usize>> {
        let n = self.domains.len();
        let mut left = PLAN.checked_sub(n.checked_pow(3)?)?;
        let mut edges = vec![vec![false; n]; n];
        let tests = self.tests.iter().map(|t| {
            let mut ids = vec![];
            t.left.reads(&mut ids);
            t.right.reads(&mut ids);
            ids
        });
        for mut ids in tests.chain(self.nets.iter().flat_map(Net::touching)) {
            ids.sort();
            ids.dedup();
            left = left.checked_sub(ids.len() * ids.len())?;
            for &j in &ids {
                for &k in &ids {
                    edges[j][k] = j != k;
                }
            }
        }
        let mut used = vec![false; n];
        let mut unseen = edges
            .iter()
            .map(|row| row.iter().filter(|&&b| b).count())
            .collect::<Vec<_>>();
        let mut touched = vec![0; n];
        let mut order = vec![];
        while order.len() < n {
            let j = (0..n).filter(|&j| !used[j]).min_by_key(|&j| {
                let mut closed = 0i32;
                let mut opened = 0;
                for (k, &edge) in edges[j].iter().enumerate() {
                    if edge && used[k] && unseen[k] == 1 {
                        closed += 1
                    }
                    if edge && !used[k] && touched[k] == 0 {
                        opened += 1
                    }
                }
                (touched[j] == 0, -closed, -touched[j], opened, j)
            })?;
            used[j] = true;
            for (k, &edge) in edges[j].iter().enumerate() {
                if edge {
                    unseen[k] -= 1;
                    touched[k] += 1;
                }
            }
            order.push(j);
        }
        Some(order)
    }

    fn conditions(&self) -> String {
        let names = |g: &Vec<usize>| {
            let names = g.iter().map(|j| format!("v{j}")).collect::<Vec<_>>();
            format!("  only ([{}].Nodup) <|\n", names.join(", "))
        };
        let only = |t: &Test| format!("  only ({}) <|\n", t.written());
        let nets = self.nets.iter().map(Net::written);
        let groups = self.groups.iter().map(names);
        nets.chain(groups)
            .chain(self.tests.iter().map(only))
            .collect()
    }

    // The question asked of a single choice.
    fn point(&self) -> String {
        let n = self.domains.len();
        let names = (0..n).map(|j| format!(" v{j}")).collect::<String>();
        let inside = |j: usize| format!("  only (v{j} ∈ {:?}) <|\n", self.domains[j].of);
        format!(
            "noncomputable def gives ({} : Int) : List Int :=\n{}{}  [{}]\n",
            names.trim(),
            (0..n).map(inside).collect::<String>(),
            self.conditions(),
            self.target.written(0)
        )
    }

    // The places at which a draw finds these values. Equal values are taken
    // from left to right.
    fn places(&self, graph: &Graph, values: &[i128]) -> Option<Vec<i128>> {
        let mut out = values.to_vec();
        for d in &graph.drawn {
            let Some(list) = &self.values[d.axes[0]] else {
                continue;
            };
            let mut free = vec![true; list.of.len()];
            for &j in &d.axes {
                let at = (0..free.len()).find(|&i| free[i] && i128::from(list.of[i]) == out[j])?;
                free[at] = false;
                out[j] = at as i128;
            }
        }
        Some(out)
    }

    // The question in full, the same question as data, and its table.
    fn emit(&self, program: &Program) -> String {
        let mut out = String::new();
        for list in &self.lists {
            writeln!(out, "def d{} : List Int := {:?}", list.id, list.of).unwrap();
        }
        let list = |j: usize| self.domains[j].id;
        // Lean would otherwise compile it, which is slow and never used.
        out += "noncomputable def output : List Int :=\n";
        for (j, name) in self.names.iter().enumerate() {
            let note = match &self.values[j] {
                Some(list) => format!(" -- place of {name} in d{}", list.id),
                None if *name == format!("v{j}") => String::new(),
                None => format!(" -- {name}"),
            };
            writeln!(out, "  d{}.flatMap fun (v{j} : Int) =>{note}", list(j)).unwrap();
        }
        writeln!(out, "{}  [{}]", self.conditions(), self.target.written(0)).unwrap();
        let mut boxed = |name, order: &mut dyn Iterator<Item = usize>| {
            let axes = order.map(|j| format!("({j}, d{})", list(j)));
            let axes = axes.collect::<Vec<_>>().join(", ");
            writeln!(out, "def {name} : Box := [{axes}]").unwrap();
        };
        boxed("box", &mut (0..self.names.len()));
        boxed("order", &mut program.order.iter().copied());
        writeln!(out, "def groups : List (List Nat) := {:?}", self.groups).unwrap();
        let tests = self.tests.iter().map(Test::data).collect::<Vec<_>>();
        writeln!(out, "def tests : List Test := [{}]", tests.join(",\n  ")).unwrap();
        writeln!(out, "def target : Term := {}", self.target.data()).unwrap();
        let (all, theorem) = match self.nets.is_empty() {
            true => ("outputs box", "table"),
            false => {
                let nets = self.nets.iter().map(Net::data).collect::<Vec<_>>();
                writeln!(out, "def nets : List Net := [{}]", nets.join(",\n  ")).unwrap();
                ("linked box nets", "linked_table")
            }
        };
        writeln!(
            out,
            "theorem reads : output = {all} groups tests target := by kernel_rfl"
        )
        .unwrap();
        out += "section\nvariable {α : Type} (s : Summary α)\n";
        let n = program.stages.len();
        let end = program
            .end
            .map_or("s.none".into(), |v| format!("s.one {}", literal(v)));
        writeln!(out, "noncomputable def w{n} : α := {end}").unwrap();
        for (i, stage) in program.stages.iter().enumerate().rev() {
            let params = [("a", stage.saved, "Int"), ("u", stage.sets, "Nat")]
                .into_iter()
                .filter(|&(_, n, _)| n > 0)
                .map(|(a, n, of)| {
                    let all = (0..n).map(|i| format!("{a}{i} ")).collect::<String>();
                    format!(" ({all}: {of})")
                });
            let params = params.collect::<String>();
            write!(
                out,
                "noncomputable def w{i}{params} : α := s.over d{} fun v =>",
                list(stage.axis)
            )
            .unwrap();
            let mut new = stage.sets;
            for &(set, last) in &stage.marks {
                let set = set.map_or("0".into(), |i| format!("u{i}"));
                if last {
                    write!(out, "\n  free s.none {set} v <|").unwrap();
                } else {
                    write!(out, "\n  apart s.none {set} v fun u{new} =>").unwrap();
                    new += 1;
                }
            }
            let mut next = stage.saved;
            for step in &stage.steps {
                let mut bind = |head: String| {
                    next += 1;
                    format!("{head} fun a{} =>", next - 1)
                };
                let text = match step {
                    Step::Force(t) => bind(format!("force {}", t.code())),
                    Step::Within(t, a, b) => bind(format!(
                        "within s.none {} {} {}",
                        t.code(),
                        literal(*a),
                        literal(*b)
                    )),
                    Step::AtMost(t, a, b) => bind(format!(
                        "atMost s.none {} {} {}",
                        t.code(),
                        literal(*a),
                        literal(*b)
                    )),
                    Step::Finish(rel, t) => format!(
                        "{} s.none {} <|",
                        match rel {
                            Rel::Eq => "ifZero",
                            Rel::Ne => "ifNonzero",
                            Rel::Le => "ifNonpos",
                        },
                        t.code()
                    ),
                    Step::Shift(t) => format!("s.shift {} <|", t.code()),
                    Step::Link(link) => link.code(&mut new),
                };
                write!(out, "\n  {text}").unwrap();
            }
            let args = (stage.next.iter().map(|i| format!(" a{i}")))
                .chain(stage.kept.iter().map(|i| format!(" u{i}")))
                .collect::<String>();
            writeln!(out, "\n  w{} s{args}", i + 1).unwrap();
        }
        writeln!(
            out,
            "theorem steps : s.of output = w0 s :=\n  \
             ({theorem} s (order := order) reads (by decide +kernel)).trans (by kernel_rfl)\nend"
        )
        .unwrap();
        out
    }
}

impl Step {
    fn cost(&self) -> usize {
        match self {
            Step::Link(link) => link.cost(),
            _ => 1,
        }
    }
}

impl Rel {
    fn holds(self, z: i128) -> bool {
        match self {
            Rel::Eq => z == 0,
            Rel::Ne => z != 0,
            Rel::Le => z <= 0,
        }
    }
}

impl Graph {
    fn written_out(&self, id: Id, values: &[Option<Rc<List>>], room: &mut usize) -> Result<Term> {
        *room = room.checked_sub(1).ok_or(LIMIT)?;
        let term = match self.nodes[id] {
            Node::Var(j) => {
                let place = Term::Var(j);
                return Ok(match &values[j] {
                    Some(list) => Term::Look(list.clone(), place.into()),
                    None => place,
                });
            }
            Node::Num(z) => return Ok(Term::Num(z)),
            Node::Power(a, k) => Term::Power(self.written_out(a, values, room)?.into(), k),
            Node::Binary(op @ ('+' | '-' | '*' | '<' | '>' | '%'), a, b) => Term::Binary(
                op,
                self.written_out(a, values, room)?.into(),
                self.written_out(b, values, room)?.into(),
            ),
            _ => return Err(MISSING.into()),
        };
        // No choice settles a constant, so write its value.
        Ok(match term.known() {
            true => Term::Num(term.value(0, &[]).ok_or(LIMIT)?),
            false => term,
        })
    }

    pub(in crate::goal) fn table_proof(&self, p: &Problem, answer: &Answer) -> Result<String> {
        let all = self.question(p, None, p.task != Goal::Count)?;
        let (question, program, total) = &all;
        let total = total.as_ref();
        let count = total.map_or(Int::ZERO, |t| t.count.clone());
        let wrong = || "answer does not follow".to_string();
        let paths = if self.paths.is_empty() { "" } else { PATHS };
        let mut source = format!(
            "{THEORY}{paths}\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n\
            set_option linter.unusedVariables false\nopen Nietslov.Table\n"
        );
        let value = |value: String| Answer::Value { value };
        let mut point_text = String::new();
        // The first line of a proof fixes the numbers that the table gives.
        let (claim, proof, expected) = match (p.task, self.measure) {
            (Goal::Count, _) => (
                format!("output.length = {count}"),
                format!("count {}", table("", "counting")),
                Answer::Count {
                    count: count.to_string(),
                },
            ),
            (_, Some(Measure::Probability(first))) => {
                let (given, plan, whole) = self.question(p, Some(first), false)?;
                let whole = whole.ok_or_else(wrong)?.count;
                writeln!(source, "namespace Given\n{}end Given", given.emit(&plan)).unwrap();
                let q = Rational::new(count.clone(), whole.clone());
                (
                    format!("Given.output ≠ [] ∧ (output.length : Rat) / Given.output.length = {q}"),
                    format!(
                        "ratio (b := {whole}) (a := {count}) (count {})\n    (count {}) (by decide) (by decide +kernel)",
                        table("Given.", "counting"),
                        table("", "counting")
                    ),
                    value(q.to_string()),
                )
            }
            (_, Some(Measure::Same)) => {
                let total = total.filter(|t| t.low == t.high).ok_or_else(wrong)?;
                let ends = ["false", "true"].map(|up| table("", &format!("(extreme {up})")));
                let [low, high] = ends;
                let v = literal(total.low);
                (
                    format!("{v} ∈ output ∧ ∀ a ∈ output, a = {v}"),
                    format!("same (smallest {low})\n    (largest {high})"),
                    value(total.low.to_string()),
                )
            }
            (_, Some(measure)) => {
                let sum = total.map_or(Int::ZERO, |t| t.sum.clone());
                let both = format!(
                    "(total_sum (n := {count}) (z := {sum}) {})",
                    table("", "summing")
                );
                if matches!(measure, Measure::Sum) {
                    (
                        format!("output.sum = {sum}"),
                        format!("{both}.2"),
                        value(sum.to_string()),
                    )
                } else {
                    let whole = total.ok_or_else(wrong)?.count.clone();
                    let q = Rational::new(sum, whole);
                    (
                        format!("output ≠ [] ∧ (output.sum : Rat) / output.length = {q}"),
                        format!("mean {both} (by decide) (by decide +kernel)"),
                        value(q.to_string()),
                    )
                }
            }
            (task, None) => {
                let Some(total) = total else {
                    if !self.witness {
                        return Err(wrong());
                    }
                    source += &question.emit(program);
                    return finish(
                        source,
                        "output = []",
                        &format!(
                            "List.eq_nil_of_length_eq_zero (count {})",
                            table("", "counting")
                        ),
                        (Answer::Empty == *answer).then_some(()).ok_or_else(wrong),
                    );
                };
                let (name, up, best, bound) = if task == Goal::Maximum {
                    ("largest", true, total.high, "a ≤ ")
                } else {
                    ("smallest", false, total.low, "a ≥ ")
                };
                let summary = format!("(extreme {up})");
                let best_text = literal(best);
                let bound = format!("∀ a ∈ output, {bound}{best_text}");
                let proof = format!("{name} {}", table("", &summary));
                if self.witness {
                    self.check_example(p, answer)?;
                    let Answer::Extremum { example, .. } = answer else {
                        return Err(wrong());
                    };
                    let point = p
                        .vars
                        .iter()
                        .map(|name| example.get(name)?.parse().ok())
                        .collect::<Option<Vec<i128>>>()
                        .ok_or_else(wrong)?;
                    point_text = question.point();
                    let places = question.places(self, &point).ok_or_else(wrong)?;
                    let at = places.iter().map(|&z| format!(" {}", literal(z)));
                    let at = at.collect::<String>();
                    (
                        format!("gives{at} = [{best}] ∧ {bound}"),
                        format!(
                            "⟨by decide +kernel, ({proof} : {best_text} ∈ output ∧ {bound}).2⟩"
                        ),
                        super::assignment(p, best.to_string(), &point, None),
                    )
                } else {
                    (
                        format!("{best_text} ∈ output ∧ {bound}"),
                        proof,
                        value(best.to_string()),
                    )
                }
            }
        };
        source += &question.emit(program);
        source += &point_text;
        finish(
            source,
            &claim,
            &proof,
            (expected == *answer).then_some(()).ok_or_else(wrong),
        )
    }

    // The whole question, or what is given in it: the comparisons up to some
    // row and all conditions that are not part of the event.
    fn question<'a>(
        &self,
        p: &'a Problem,
        given: Option<usize>,
        valued: bool,
    ) -> Result<(Question<'a>, Program, Option<Total>)> {
        if !self.alike.is_empty() {
            return Err(MISSING.into());
        }
        let mut lists: Vec<Rc<List>> = vec![];
        let mut list = |of: &[i64]| {
            if let Some(old) = lists.iter().find(|l| l.of == of) {
                return old.clone();
            }
            let (id, of) = (lists.len(), of.to_vec());
            lists.push(List { id, of }.into());
            lists[id].clone()
        };
        let mut domains = vec![];
        for d in &self.domains {
            let Domain::Finite(xs) = d else {
                return Err(MISSING.into());
            };
            domains.push(list(xs));
        }
        let mut values = vec![None; domains.len()];
        let (mut groups, mut later) = (vec![], vec![]);
        for d in &self.drawn {
            let from = domains[d.axes[0]].clone();
            // Different places hold different values, or choose the places.
            let runs = from.runs().filter(|_| d.ordered || from.named());
            if runs.is_none() {
                let places = list(&(0..from.of.len() as i64).collect::<Vec<_>>());
                for &j in &d.axes {
                    domains[j] = places.clone();
                    values[j] = Some(from.clone());
                }
            }
            if d.ordered {
                later.extend(d.axes.windows(2).map(|w| Test {
                    left: Term::Var(w[0]),
                    op: runs.unwrap_or("<"),
                    right: Term::Var(w[1]),
                }));
            } else {
                groups.push(d.axes.clone());
            }
        }
        let mut room = SIZE;
        let mut test = |a, op, b| {
            let mut write = |id| self.written_out(id, &values, &mut room);
            let (mut left, mut right) = (write(a)?, write(b)?);
            // The readers keep `a = b` as `a - b = 0`.
            while let (Term::Binary('-', a, b), Term::Num(0)) = (&left, &right) {
                (left, right) = (Term::clone(a), Term::clone(b));
            }
            Ok::<_, String>(Test { left, op, right })
        };
        let mut tests = vec![];
        for &(a, op, b) in &self.rows[..given.unwrap_or(self.rows.len())] {
            tests.push(test(a, op, b)?);
        }
        // Terms that all differ are a group if each is a choice of its own.
        let own = |&id: &Id| match self.nodes[id] {
            Node::Var(j) if values[j].is_none() && domains[j].named() => Some(j),
            _ => None,
        };
        let ids = self.distinct.iter().map(own).collect::<Option<Vec<_>>>();
        match ids.filter(|g| g.len() > 1 && (1..g.len()).all(|i| !g[..i].contains(&g[i]))) {
            Some(g) => groups.push(g),
            None => {
                for (i, &a) in self.distinct.iter().enumerate() {
                    for &b in &self.distinct[i + 1..] {
                        tests.push(test(a, "!=", b)?);
                    }
                }
            }
        }
        tests.extend(later);
        let paths = self.paths.iter().filter(|p| given.is_none() || !p.event);
        let nets = paths.map(|paths| Net::read(self, paths, &mut test));
        let nets = nets.collect::<Result<Vec<_>>>()?;
        let valued = valued && !matches!(self.measure, Some(Measure::Probability(_)));
        let target = match valued {
            true => self.written_out(self.target, &values, &mut room)?,
            false => Term::Num(1),
        };
        let question = Question {
            names: &p.vars,
            lists,
            domains,
            values,
            groups,
            tests,
            nets,
            target,
        };
        let (program, total) = question.plan()?;
        Ok((question, program, total))
    }
}

// The table of one question, evaluated by the kernel for one summary.
fn table(name: &str, summary: &str) -> String {
    format!("(({name}steps {summary}).trans (by decide +kernel))")
}

fn finish(source: String, claim: &str, proof: &str, follows: Result<()>) -> Result<String> {
    follows?;
    Ok(format!(
        "{source}theorem certified : {claim} :=\n  {proof}\n#print axioms certified\n"
    ))
}
