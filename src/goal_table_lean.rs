//! Lean proofs for finite questions answered from a table of partial
//! results. `lean/Table.lean` proves once that merging equal partial results
//! never changes a count, a sum or an optimum. An export states the question
//! in full and writes the table as one small function per choice. The kernel
//! checks that these functions are the table of that question, then runs them.
#[path = "goal_colours_lean.rs"]
mod colours;
#[path = "goal_alike_lean.rs"]
mod kinds;
#[path = "goal_paths_lean.rs"]
mod links;
#[path = "goal_table_rounds.rs"]
mod rounds;
#[path = "goal_values_lean.rs"]
mod values;

use super::{Domain, Graph, Id, Measure, Node};
use crate::{
    goal::{input::Problem, Answer, Goal},
    Int, Nat, Rational, Result,
};
use colours::Colours;
use indexmap::IndexMap;
use links::{Link, Net, Open};
use rounds::{Long, Tail};
use std::{cmp::Reverse, collections::BTreeSet, fmt::Write, rc::Rc};
use values::Values;

const THEORY: &str = include_str!("../lean/Table.lean");
const PATHS: &str = include_str!("../lean/Paths.lean");
const KINDS: &str = include_str!("../lean/Kinds.lean");
const RANGES: &str = include_str!("../lean/Ranges.lean");
const CLASSES: &str = include_str!("../lean/Classes.lean");
const COLOURS: &str = include_str!("../lean/Colours.lean");
const VALUES: &str = include_str!("../lean/Values.lean");
const LIMIT: &str = "Lean table limit";
const ENDLESS: &str = "a search over all whole numbers has no Lean export";
const KIND: &str = "a bound of this kind has no Lean export";
const SEVERAL: &str = "several long ranges have no Lean export";
const REMAINDERS: &str = "a long range has no Lean export unless only remainders of it matter";
// One unit takes Lean about ten microseconds. Trying a value costs three
// units, each step one and a new partial result five. Each choice costs ten
// for each part of the question that is open there. The proof of the general
// theorem takes three seconds more.
const WORK: usize = 1 << 20;
// The other ways to count take a time that varies less, and half as much more
// is safe. Their theorems take another second.
const STEADY: usize = 3 << 19;
const THEOREM: usize = 1 << 17;
// Shared expressions are written out wherever they are used.
const SIZE: usize = 1 << 14;
// Steps for finding an order in which to choose the values.
const PLAN: usize = 262_144;
// Values up to this size name themselves in a set of used values.
const NAMED: u64 = 1 << 10;

/// Keep nearby comparisons together. Prefer an unknown that releases the most
/// chosen neighbors, then one that opens the fewest new ones. If the open
/// unknowns fall into parts, `part` finishes the smallest one first.
fn adjacent(near: &[BTreeSet<usize>], part: bool) -> Vec<usize> {
    let n = near.len();
    let mut used = vec![false; n];
    let mut unseen = near.iter().map(BTreeSet::len).collect::<Vec<_>>();
    let mut touched = vec![0i32; n];
    let mut order = vec![];
    while order.len() < n {
        let parts = match part {
            true => parts(near, &used, &touched),
            false => vec![(false, 0, 0); n],
        };
        let next = (0..n).filter(|&j| !used[j]).min_by_key(|&j| {
            let closed = near[j].iter().filter(|&&k| used[k] && unseen[k] == 1);
            let opened = near[j].iter().filter(|&&k| !used[k] && touched[k] == 0);
            let closed = Reverse(closed.count());
            let new = touched[j] == 0;
            (parts[j], new, closed, -touched[j], opened.count(), j)
        });
        let Some(j) = next else { break };
        used[j] = true;
        for &k in &near[j] {
            unseen[k] -= 1;
            touched[k] += 1;
        }
        order.push(j);
    }
    order
}

/// For each open unknown whether nothing touches its part, how large the part
/// is, and its first member.
fn parts(near: &[BTreeSet<usize>], used: &[bool], touched: &[i32]) -> Vec<(bool, usize, usize)> {
    let mut out = vec![None; near.len()];
    for first in 0..near.len() {
        if used[first] || out[first].is_some() {
            continue;
        }
        let mut part = vec![first];
        out[first] = Some((true, 0, first));
        let mut at = 0;
        while let Some(&j) = part.get(at) {
            at += 1;
            for &k in near[j].iter().filter(|&&k| !used[k]) {
                if out[k].is_none() {
                    out[k] = Some((true, 0, first));
                    part.push(k);
                }
            }
        }
        let new = part.iter().all(|&j| touched[j] == 0);
        part.iter()
            .for_each(|&j| out[j] = Some((new, part.len(), first)));
    }
    out.into_iter().map(Option::unwrap_or_default).collect()
}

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
            Term::Saved(i) => format!("(.val a{i})"),
            Term::Choice => unreachable!(),
        }
    }

    // One step of the table, in the operations the kernel evaluates.
    fn code(&self) -> String {
        match self {
            Term::Num(z) => literal(*z),
            Term::Power(a, k) => format!("(raised {} {k})", a.code()),
            Term::Look(l, a) => format!("(pick d{} {})", l.id, a.code()),
            Term::Binary('-', a, b) => format!("(plus {} (opposite {}))", a.code(), b.code()),
            Term::Binary(op, a, b) => {
                let op = match op {
                    '+' => "plus",
                    '*' => "times",
                    '>' => "larger",
                    '<' => "smaller",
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

// `Nietslov.Table.gained`
fn gained(a: Term, c: i128, b: Term) -> Term {
    let b = match c {
        1 => b,
        c => Term::Binary('*', Rc::new(Term::Num(c)), Rc::new(b)),
    };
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
    // The tests in the order in which they are met, and how many each stage
    // meets first.
    tests: Vec<usize>,
    deal: Vec<usize>,
    stages: Vec<Stage>,
    // What is still open at each stage, added up.
    width: usize,
    // The value of a completed choice, or none if a constant test fails.
    end: Option<i128>,
    // What the last stage starts from, if its range is long.
    tail: Option<Tail>,
    // The units that Lean needs for it.
    cost: usize,
}

/// How the number of choices is found.
enum Way {
    Table(Program),
    Colours(Colours),
    Values(Values),
}

impl Way {
    /// The proof that `output` has as many entries as were found.
    fn counted(&self, name: &str) -> String {
        match self {
            Way::Table(_) => format!("(count {})", table(name, "counting")),
            _ => format!("{name}counted"),
        }
    }

    /// The theories that the proof needs, in this order.
    fn theories(&self) -> &'static [&'static str] {
        match self {
            Way::Table(_) => &[],
            Way::Colours(_) => &[CLASSES, COLOURS],
            Way::Values(_) => &[CLASSES, VALUES],
        }
    }
}

/// The numbers and the sets of used values that a partial result keeps.
type State = (Vec<i128>, Vec<Nat>);

impl Stage {
    /// What a value makes of a partial result, and what it adds to the target.
    /// Inside, `None` stands for a condition that fails.
    fn visit(
        &self,
        (numbers, sets): &State,
        x: i64,
        weight: usize,
        spent: &mut usize,
    ) -> Option<Option<(State, i128)>> {
        *spent += 3 * weight;
        let mut sets: Vec<Nat> = sets.clone();
        for &(set, last) in &self.marks {
            let mut used = set.map_or(Nat::ZERO, |i| sets[i].clone());
            if used.bit(code(x)) {
                return Some(None);
            }
            if !last {
                used.set_bit(code(x), true);
                sets.push(used);
            }
        }
        let mut saved = numbers.clone();
        let mut gain = 0;
        for step in &self.steps {
            *spent += step.cost() * weight;
            let t = match step {
                Step::Link(link) if link.run(&saved, &mut sets)? => continue,
                Step::Link(_) => return Some(None),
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
                _ => return Some(None),
            }
        }
        *spent += 5 * weight;
        let state = (
            self.next.iter().map(|&i| saved[i]).collect(),
            self.kept.iter().map(|&i| sets[i].clone()).collect(),
        );
        Some(Some((state, gain)))
    }
}

/// What a table keeps of all ways to one partial result.
trait Part: Sized {
    fn one() -> Self;
    /// How often the kernel meets the partial result.
    fn weight(&self) -> usize {
        1
    }
    fn shift(&self, gain: i128) -> Option<Self>;
    fn join(&mut self, other: Self);
    /// Every way here with so many copies of every way there.
    fn with(&self, there: &Self, copies: i128) -> Option<Self>;
}

struct Total {
    count: Int,
    sum: Int,
    low: i128,
    high: i128,
}

impl Part for Total {
    fn one() -> Self {
        Self {
            count: Int::from(1),
            sum: Int::ZERO,
            low: 0,
            high: 0,
        }
    }
    fn shift(&self, gain: i128) -> Option<Self> {
        Some(Self {
            count: self.count.clone(),
            sum: &self.sum + &self.count * gain,
            low: self.low.checked_add(gain)?,
            high: self.high.checked_add(gain)?,
        })
    }
    fn join(&mut self, other: Self) {
        self.count += other.count;
        self.sum += other.sum;
        self.low = self.low.min(other.low);
        self.high = self.high.max(other.high);
    }
    fn with(&self, there: &Self, copies: i128) -> Option<Self> {
        Some(Self {
            count: &self.count * &there.count * copies,
            sum: (&self.sum * &there.count + &self.count * &there.sum) * copies,
            low: self.low.checked_add(there.low)?,
            high: self.high.checked_add(there.high)?,
        })
    }
}

/// All values one by one.
impl Part for Vec<i128> {
    fn one() -> Self {
        vec![0]
    }
    fn weight(&self) -> usize {
        self.len()
    }
    fn shift(&self, gain: i128) -> Option<Self> {
        self.iter().map(|v| v.checked_add(gain)).collect()
    }
    fn join(&mut self, other: Self) {
        self.extend(other);
    }
    // No list holds the choices of a long range.
    fn with(&self, _: &Self, _: i128) -> Option<Self> {
        None
    }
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
    // The first and the number of values of each variable, if the question
    // lists the choices themselves and the target is only their number.
    digits: Option<Vec<(i64, i128)>>,
    // It has no list, and it is always chosen last.
    long: Option<Long>,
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
            sum = gained(sum, *c, t);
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
            let short = |j: &usize| self.long.is_none_or(|l| l.axis != *j);
            let Some(j) = t.alone().filter(short) else {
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
        // A comparison waits for the first choice that it mentions.
        let mut place = vec![0; order.len()];
        order.iter().enumerate().for_each(|(at, &j)| place[j] = at);
        let short = order.len() - usize::from(self.long.is_some());
        let mut waiting = vec![vec![]; short + 1];
        for (i, test) in self.tests.iter().enumerate() {
            let (row, mut ids) = (test.row()?, vec![]);
            row.rest.iter().for_each(|(_, t)| t.reads(&mut ids));
            let first = ids.iter().map(|&j| place[j]).min();
            waiting[first.unwrap_or(short)].push((i, row));
        }
        let tests = waiting.iter().flatten().map(|(i, _)| *i).collect();
        let deal = waiting[..short].iter().map(Vec::len).collect();
        let mut waiting = waiting
            .into_iter()
            .map(|w| w.into_iter().map(|(_, row)| row).collect::<Vec<_>>());
        let mut rows = vec![];
        let (mut base, mut gain) = (0, vec![]);
        linear(1, &self.target, &mut base, &mut gain)?;
        gain.reverse();
        let mut stages: Vec<Stage> = vec![];
        let (mut count, mut sets, mut width) = (0, 0, 0);
        let size = |sum: &Sum| sum.iter().map(|(_, t)| t.size()).sum::<usize>();
        let mut groups: Vec<_> = self.groups.iter().map(|g| (None, g.clone())).collect();
        let mut nets = self.nets.iter().map(Net::start).collect::<Vec<_>>();
        let mut tail = None;
        for &j in order {
            let new = waiting.next()?;
            if self.long.is_some_and(|l| l.axis == j) {
                rows.extend(new);
                let (rows, gain) = (rows.clone(), gain.clone());
                tail = Some(Tail { rows, base, gain });
            } else {
                rows = new.into_iter().chain(rows).collect();
            }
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
            for row in std::mem::take(&mut rows) {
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
        for row in rows.into_iter().chain(waiting.next().unwrap_or_default()) {
            holds &= row.rel.holds(total(row.sum.value(0, &[])?, &row.rest)?);
        }
        let value = total(base, &gain)?;
        Some(Program {
            order: order.to_vec(),
            tests,
            deal,
            stages,
            width,
            end: holds.then_some(value),
            tail,
            cost: 0,
        })
    }

    // Visit every partial result once. Give up beyond `limit` units.
    fn run<T: Part>(&self, program: &Program, limit: usize) -> Option<(usize, Option<T>)> {
        let mut spent = program.width.checked_mul(10).filter(|&n| n <= limit)?;
        let mut states = IndexMap::from([(State::default(), T::one())]);
        for stage in &program.stages {
            let mut next = IndexMap::<State, T>::new();
            let mut add = |state, new| match next.get_mut(&state) {
                Some(old) => T::join(old, new),
                None => drop(next.insert(state, new)),
            };
            for (state, total) in &states {
                if spent > limit {
                    return None;
                }
                if let Some(long) = self.long.filter(|l| l.axis == stage.axis) {
                    let left = (&mut spent, limit);
                    let all = self.rounds(&long, program, (state, total), stage, left)?;
                    all.into_iter().for_each(|t| add(State::default(), t));
                    continue;
                }
                let weight = total.weight();
                for &x in &self.domains[stage.axis].of {
                    if let Some((state, gain)) = stage.visit(state, x, weight, &mut spent)? {
                        add(state, total.shift(gain)?);
                    }
                }
            }
            states = next;
        }
        let total = match (states.pop(), program.end) {
            (Some((_, t)), Some(v)) => Some(t.shift(v)?),
            _ => None,
        };
        (spent <= limit).then_some((spent, total))
    }

    fn plan<T: Part>(&mut self) -> Result<(Program, Option<T>)> {
        let mut limit = WORK;
        let mut best = None;
        for order in self.orders() {
            let Some(mut program) = self.compile(&order) else {
                continue;
            };
            if let Some((spent, total)) = self.run(&program, limit) {
                limit = spent.saturating_sub(1);
                program.cost = spent;
                best = Some((program, total));
            }
        }
        let (program, total) = best.ok_or_else(|| match self.long {
            Some(l) if !self.turns(l.axis) => REMAINDERS,
            _ => LIMIT,
        })?;
        let mut tests = (self.tests.drain(..).map(Some)).collect::<Vec<_>>();
        let next = program.tests.iter().filter_map(|&i| tests[i].take());
        self.tests = next.collect();
        Ok((program, total))
    }

    // Orders in which to choose the values. Try the declared one first.
    fn orders(&self) -> Vec<Vec<usize>> {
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
        let near = self.neighbors();
        let near = near
            .iter()
            .flat_map(|near| [false, true].map(|part| adjacent(near, part)));
        let mut all: Vec<Vec<usize>> = vec![];
        for mut order in [declared, walk].into_iter().chain(near) {
            if let Some(Long { axis, .. }) = self.long {
                order.retain(|&j| j != axis);
                order.push(axis);
            }
            if !all.contains(&order) {
                all.push(order);
            }
        }
        all
    }

    // The unknowns that share a comparison with each, if there are not too
    // many to look at all pairs for every choice.
    fn neighbors(&self) -> Option<Vec<BTreeSet<usize>>> {
        let n = self.domains.len();
        let mut near = vec![BTreeSet::<usize>::new(); n];
        let tests = self.tests.iter().map(|t| {
            let mut ids = vec![];
            t.left.reads(&mut ids);
            t.right.reads(&mut ids);
            ids
        });
        for mut ids in tests.chain(self.nets.iter().flat_map(Net::touching)) {
            ids.sort();
            ids.dedup();
            for &j in &ids {
                near[j].extend(ids.iter().filter(|&&k| k != j));
            }
        }
        let pairs = near.iter().map(BTreeSet::len).sum::<usize>();
        PLAN.checked_sub(n.checked_mul(n + pairs)?)?;
        Some(near)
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
        let inside = |j: usize| match self.long {
            Some(l) if l.axis == j => {
                let (low, end) = (i128::from(l.low), i128::from(l.low) + l.count);
                format!("  only ({low} ≤ v{j} ∧ v{j} < {end}) <|\n")
            }
            _ => format!("  only (v{j} ∈ {:?}) <|\n", self.domains[j].of),
        };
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

    // What some variables run over, as data.
    fn boxed(&self, name: &str, axes: impl Iterator<Item = usize>) -> String {
        let axes = axes.map(|j| format!("({j}, d{})", self.domains[j].id));
        let axes = axes.collect::<Vec<_>>().join(", ");
        format!("def {name} : Box := [{axes}]\n")
    }

    // The question in full and the same question as data.
    fn declare(&self) -> String {
        let mut out = String::new();
        for list in &self.lists {
            writeln!(out, "def d{} : List Int := {:?}", list.id, list.of).unwrap();
        }
        let list = |j: usize| match self.long {
            Some(l) if l.axis == j => "long".into(),
            _ => format!("d{}", self.domains[j].id),
        };
        // Lean would otherwise compile it, which is slow and never used.
        let (of, item) = match self.digits {
            None => ("Int", self.target.written(0)),
            Some(_) => {
                let row = (0..self.names.len()).map(|j| format!("v{j}"));
                let row = row.collect::<Vec<_>>().join(", ");
                ("(List Int)", format!("[{row}]"))
            }
        };
        match self.long {
            None => writeln!(out, "noncomputable def output : List {of} :="),
            Some(_) => writeln!(
                out,
                "/-- The question with any list in the place of the long range. -/
noncomputable def among (long : List Int) : List {of} :="
            ),
        }
        .unwrap();
        for (j, name) in self.names.iter().enumerate() {
            let note = match &self.values[j] {
                Some(list) => format!(" -- place of {name} in d{}", list.id),
                None if *name == format!("v{j}") => String::new(),
                None => format!(" -- {name}"),
            };
            writeln!(out, "  {}.flatMap fun (v{j} : Int) =>{note}", list(j)).unwrap();
        }
        writeln!(out, "{}  [{item}]", self.conditions()).unwrap();
        if let Some(l) = self.long {
            writeln!(
                out,
                "/-- The whole numbers from {} to {}. -/
def numbers : List Int := span {} {}
noncomputable def output : List Int := among numbers",
                l.low,
                i128::from(l.low) + l.count - 1,
                literal(l.low.into()),
                l.count
            )
            .unwrap();
        }
        let all = 0..self.names.len();
        match self.long {
            None => out += &self.boxed("box", all),
            Some(l) => {
                out += &self.boxed("before", 0..l.axis);
                out += &self.boxed("after", l.axis + 1..all.end);
            }
        }
        writeln!(out, "def groups : List (List Nat) := {:?}", self.groups).unwrap();
        let tests = self.tests.iter().map(Test::data).collect::<Vec<_>>();
        writeln!(out, "def tests : List Test := [{}]", tests.join(",\n  ")).unwrap();
        if !self.nets.is_empty() {
            let nets = self.nets.iter().map(Net::data).collect::<Vec<_>>();
            writeln!(out, "def nets : List Net := [{}]", nets.join(",\n  ")).unwrap();
        }
        if self.digits.is_none() {
            writeln!(out, "def target : Term := {}", self.target.data()).unwrap();
            let (long, name, all) = match self.long {
                Some(l) => (
                    " (long : List Int)",
                    "among long",
                    format!("outputs (before ++ ({}, long) :: after)", l.axis),
                ),
                None if self.nets.is_empty() => ("", "output", "outputs box".into()),
                None => ("", "output", "linked box nets".into()),
            };
            writeln!(
                out,
                "theorem reads{long} :
    {name} = {all} groups tests target := by kernel_rfl"
            )
            .unwrap();
        }
        out
    }

    // The question and how the choices are counted.
    fn emit(&self, way: &Way) -> String {
        match way {
            Way::Table(program) => self.tabulate(program),
            Way::Colours(found) => self.declare() + &found.counted(self),
            Way::Values(found) => self.declare() + &found.counted(self),
        }
    }

    // The question and its table.
    fn tabulate(&self, program: &Program) -> String {
        let short = program.order.iter().copied();
        let short = short.filter(|&j| self.long.is_none_or(|l| l.axis != j));
        let mut out = self.declare() + &self.boxed("order", short);
        let is_long = |j: usize| self.long.is_some_and(|l| l.axis == j);
        let list = |j: usize| format!("d{}", self.domains[j].id);
        writeln!(out, "def deal : List Nat := {:?}", program.deal).unwrap();
        let plain = self.nets.is_empty();
        let theorem = if plain { "table" } else { "linked_table" };
        let (listed, steps) = match &self.digits {
            None if self.long.is_some() => ("output", String::new()),
            None => {
                let steps = format!(
                    "({theorem} s (order := order) (deal := deal) reads (by decide +kernel))"
                );
                ("output", steps)
            }
            Some(digits) => {
                out += &kinds::reads(digits, plain);
                let nets = if plain { "" } else { " (nets := nets)" };
                let steps = format!(
                    "((congrArg s.of (numbers pass reads)).trans
    ({theorem} s (box := box) (order := order) (deal := deal){nets} (groups := groups)
      (tests := tests) (target := coded digits box) rfl (by decide +kernel)))"
                );
                ("(output.map (number digits))", steps)
            }
        };
        out += "section\nvariable {α : Type} (s : Summary α)";
        // The way through all of a long range, which is never taken.
        let slow = match self.long {
            None => "",
            Some(_) => {
                out += " [Copies s] (slow : Rest plain α)";
                " slow"
            }
        };
        out += "\n";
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
            let (name, over) = match is_long(stage.axis) {
                true => (format!("r{i}{params} (long : List Int)"), "long".into()),
                false => (format!("w{i}{params}"), list(stage.axis)),
            };
            write!(
                out,
                "noncomputable def {name} : α := s.over {over} fun v =>"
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
            let slow = if i + 1 < n { slow } else { "" };
            writeln!(out, "\n  w{} s{slow}{args}", i + 1).unwrap();
            if let (Some(long), Some(tail)) = (self.long.filter(|_| i + 1 == n), &program.tail) {
                let args = (0..stage.saved).map(|i| format!(" a{i}"));
                let code = tail.code(&long, &args.collect::<String>(), i);
                writeln!(out, "noncomputable def w{i}{params} : α := {code}").unwrap();
            }
        }
        match self.long {
            None => writeln!(
                out,
                "theorem steps : s.of {listed} = w0 s :=\n  {steps}.trans (by kernel_rfl)\nend"
            ),
            Some(l) => writeln!(
                out,
                "theorem steps : s.of output = w0 s (each s [({}, span {} {})]) :=
  long_table s (order := order) (deal := deal) (reads _) (by decide +kernel) fun _ => by kernel_rfl
end",
                l.axis,
                literal(l.low.into()),
                l.count
            ),
        }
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
            Node::Binary(..) => return Err("a quotient has no Lean export".into()),
            Node::Det(_) => return Err("a determinant has no Lean export".into()),
            Node::Call(ref name, _) => {
                return Err(format!("the function {name} has no Lean export"))
            }
        };
        // No choice settles a constant, so write its value.
        Ok(match term.known() {
            true => Term::Num(term.value(0, &[]).ok_or(LIMIT)?),
            false => term,
        })
    }

    pub(in crate::goal) fn table_proof(&self, p: &Problem, answer: &Answer) -> Result<String> {
        if self.has_weights() {
            return Err("weighted finite choices have no Lean export".into());
        }
        if !self.alike.is_empty() && !self.is_long() {
            return kinds::proof(self, p, answer);
        }
        // Without a choice, or if only their number matters, the target does not.
        let shares = matches!(self.measure, Some(Measure::Probability(_)));
        let valued = p.task != Goal::Count && *answer != Answer::Empty && !shares;
        let all = self.question(p, None, valued)?;
        let (question, way, total) = &all;
        let total = total.as_ref();
        let count = total.map_or(Int::ZERO, |t| t.count.clone());
        let wrong = || "answer does not follow".to_string();
        let mut more = way.theories().to_vec();
        let mut source = String::new();
        let value = |value: String| Answer::Value { value };
        let mut point_text = String::new();
        // The first line of a proof fixes the numbers that the table gives.
        let (claim, proof, expected) = match (p.task, self.measure) {
            (Goal::Count, _) => (
                format!("output.length = {count}"),
                way.counted(""),
                Answer::Count {
                    count: count.to_string(),
                },
            ),
            (_, Some(Measure::Probability(first))) => {
                let (given, plan, whole) = self.question(p, Some(first), false)?;
                let whole = whole.ok_or_else(wrong)?.count;
                more.extend(plan.theories());
                writeln!(source, "namespace Given\n{}end Given", given.emit(&plan)).unwrap();
                let q = Rational::new(count.clone(), whole.clone());
                (
                    format!("Given.output ≠ [] ∧ (output.length : Rat) / Given.output.length = {q}"),
                    format!(
                        "ratio (b := {whole}) (a := {count}) {}\n    {} (by decide) (by decide +kernel)",
                        plan.counted("Given."),
                        way.counted("")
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
                    source += &question.emit(way);
                    return finish(
                        self.theory(&more) + &source,
                        "output = []",
                        &format!("List.eq_nil_of_length_eq_zero {}", way.counted("")),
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
        source += &question.emit(way);
        source += &point_text;
        finish(
            self.theory(&more) + &source,
            &claim,
            &proof,
            (expected == *answer).then_some(()).ok_or_else(wrong),
        )
    }

    fn question<'a>(
        &self,
        p: &'a Problem,
        given: Option<usize>,
        valued: bool,
    ) -> Result<(Question<'a>, Way, Option<Total>)> {
        let mut question = self.stated(p, given, valued)?;
        let plan = question.plan();
        let mut limit = match &plan {
            Ok((program, _)) => program.cost,
            Err(e) if e == LIMIT => STEADY,
            Err(_) => 0,
        };
        // Only the number of choices is wanted.
        let mut found = None;
        if !valued {
            if let Some((way, cost)) = question.colours(limit) {
                limit = cost - 1;
                found = Some((way.count(), Way::Colours(way)));
            }
            if let Some((way, _)) = question.dealt(limit) {
                found = Some((way.count(), Way::Values(way)));
            }
        }
        if let Some((count, way)) = found {
            let total = (count > Int::ZERO).then(|| Total {
                sum: count.clone(),
                count,
                low: 1,
                high: 1,
            });
            return Ok((question, way, total));
        }
        let (program, total) = plan?;
        Ok((question, Way::Table(program), total))
    }

    fn theory(&self, more: &[&str]) -> String {
        let mut parts = vec![THEORY];
        if !self.paths.is_empty() {
            parts.push(PATHS);
        }
        if self.is_long() {
            parts.push(RANGES);
        }
        for part in more {
            if !parts.contains(part) {
                parts.push(part);
            }
        }
        parts.concat()
            + "\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n\
            set_option linter.unusedVariables false\nopen Nietslov.Table\n"
    }

    // The whole question, or what is given in it: the comparisons up to some
    // row and all conditions that are not part of the event.
    fn stated<'a>(
        &self,
        p: &'a Problem,
        given: Option<usize>,
        valued: bool,
    ) -> Result<Question<'a>> {
        let mut lists: Vec<Rc<List>> = vec![];
        let mut list = |of: &[i64]| {
            if let Some(old) = lists.iter().find(|l| l.of == of) {
                return old.clone();
            }
            let (id, of) = (lists.len(), of.to_vec());
            lists.push(List { id, of }.into());
            lists[id].clone()
        };
        let (mut domains, mut long) = (vec![], None);
        for (axis, d) in self.domains.iter().enumerate() {
            domains.push(match *d {
                Domain::Finite(ref xs) => list(xs),
                Domain::Long(a, b) if long.is_none() => {
                    let count = i128::from(b) - i128::from(a) + 1;
                    long = Some(Long {
                        axis,
                        low: a,
                        count,
                    });
                    let (id, of) = (usize::MAX, vec![]);
                    List { id, of }.into()
                }
                Domain::Long(..) => return Err(SEVERAL.into()),
                Domain::Natural | Domain::Integer => return Err(ENDLESS.into()),
                _ => return Err(KIND.into()),
            });
        }
        let is_long = |j: &usize| long.is_some_and(|l| l.axis == *j);
        let drawn = self.drawn.iter().flat_map(|d| &d.axes).any(is_long);
        if long.is_some() && (drawn || !self.paths.is_empty()) {
            return Err(REMAINDERS.into());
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
            Node::Var(j) if is_long(&j) => None,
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
        Ok(Question {
            names: &p.vars,
            lists,
            domains,
            values,
            groups,
            tests,
            nets,
            target,
            digits: None,
            long,
        })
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

/// Questions made up at random, and their choices listed one at a time.
#[cfg(test)]
mod listing {
    use super::*;

    pub(super) fn dice() -> impl FnMut(u64) -> u64 {
        let mut state = 7u64;
        move |n| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) % n
        }
    }

    pub(super) fn question(
        domains: Vec<Rc<List>>,
        groups: Vec<Vec<usize>>,
        tests: Vec<Test>,
    ) -> Question<'static> {
        Question {
            names: &[],
            lists: domains.clone(),
            values: vec![None; domains.len()],
            nets: vec![],
            target: Term::Num(1),
            digits: None,
            long: None,
            domains,
            groups,
            tests,
        }
    }

    pub(super) fn count(question: &Question) -> usize {
        let mut choices = vec![vec![]];
        for d in &question.domains {
            let more = |c: Vec<i64>| {
                let next = d.of.iter().map(move |&v| [&c[..], &[v]].concat());
                next.collect::<Vec<_>>()
            };
            choices = choices.into_iter().flat_map(more).collect();
        }
        let holds = |c: &&Vec<i64>| {
            let value = |t: &Term| {
                let put = &mut |t: &Term| match t {
                    Term::Var(j) => Some(Term::Num(c[*j].into())),
                    _ => None,
                };
                t.map(put).value(0, &[]).unwrap()
            };
            let apart = |g: &Vec<usize>| {
                let taken = g.iter().map(|&j| c[j]).collect::<BTreeSet<_>>();
                taken.len() == g.len()
            };
            question.groups.iter().all(apart)
                && question.tests.iter().all(|t| {
                    let (a, b) = (value(&t.left), value(&t.right));
                    match t.op {
                        "=" => a == b,
                        "!=" => a != b,
                        "<=" => a <= b,
                        op => unreachable!("{op}"),
                    }
                })
        };
        choices.iter().filter(holds).count()
    }
}
