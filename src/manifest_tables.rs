//! Tables given by rules. An entry is an exact number. It is worked out when
//! it is first needed and then remembered, so a table needs no size.
//! Rules become code for a small stack machine. A long chain of entries grows
//! a list on the heap, never the stack of the program.
use super::{goal, goal::GRAIN, Entry, Names, Result, Table};
use crate::{Int, Rational as Q};
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};
use std::{
    collections::HashMap,
    fmt,
    mem::{size_of, take},
    rc::Rc,
};
#[path = "manifest_tables_lean.rs"]
mod lean;

pub(super) const WORK: &str = "budget exhausted";
pub(super) const BYTES: &str = "table budget exhausted";
/// Longest number that a rule can produce, in bits.
const BITS: u64 = 1 << 20;
/// Longest written number, in digits.
const DIGITS: usize = 4096;
/// Most nested parentheses, and most indices of a table.
const NESTING: usize = 64;

/// Most entries are short whole numbers, so keep these out of the heap.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Num {
    Small(i64),
    Long(Box<Q>),
}
use Num::{Long, Small};

impl From<Q> for Num {
    fn from(q: Q) -> Self {
        match q.numer().to_i64().filter(|_| q.is_integer()) {
            Some(n) => Small(n),
            None => Long(Box::new(q)),
        }
    }
}
impl From<Int> for Num {
    fn from(n: Int) -> Self {
        Q::from_integer(n).into()
    }
}
impl fmt::Display for Num {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Small(n) => n.fmt(f),
            Long(q) => q.fmt(f),
        }
    }
}

impl Num {
    pub(super) fn exact(self) -> Q {
        match self {
            Small(n) => Q::from_integer(n.into()),
            Long(q) => *q,
        }
    }
    pub(super) fn index(&self) -> Option<i64> {
        match self {
            Small(n) => Some(*n),
            Long(_) => None,
        }
    }
    fn is_zero(&self) -> bool {
        *self == Small(0)
    }
    fn is_whole(&self) -> bool {
        match self {
            Small(_) => true,
            Long(q) => q.is_integer(),
        }
    }
    fn bits(&self) -> u64 {
        match self {
            Small(_) => 64,
            Long(q) => q.numer().bits() + q.denom().bits(),
        }
    }
    // Long numbers take longer. Count their words as steps.
    fn words(&self) -> usize {
        self.bits() as usize / 64
    }
    fn heap(&self) -> usize {
        match self {
            Small(_) => 0,
            Long(_) => size_of::<Q>() + 8 * self.words(),
        }
    }
    fn whole(self) -> Result<Int> {
        match self {
            Small(n) => Ok(n.into()),
            Long(q) if q.is_integer() => Ok(q.to_integer()),
            Long(q) => Err(format!("expected a whole number, not {q}")),
        }
    }
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (Small(a), Small(b)) => a.cmp(b),
            _ => self.clone().exact().cmp(&other.clone().exact()),
        }
    }
}

fn arithmetic(op: char, a: Num, b: Num) -> Result<Num> {
    if let (Small(x), Small(y)) = (&a, &b) {
        let short = match op {
            '+' => x.checked_add(*y),
            '-' => x.checked_sub(*y),
            '*' => x.checked_mul(*y),
            '/' if x.checked_rem(*y) == Some(0) => x.checked_div(*y),
            '%' if *y > 0 => Some(x.rem_euclid(*y)),
            _ => None,
        };
        if let Some(n) = short {
            return Ok(Small(n));
        }
    }
    if matches!(op, '/' | '%') && b.is_zero() {
        return Err("division by zero".into());
    }
    // Whole numbers have no denominators to cancel.
    if a.is_whole() && b.is_whole() {
        let (x, y) = (a.whole()?, b.whole()?);
        return Ok(match op {
            '+' => (x + y).into(),
            '-' => (x - y).into(),
            '*' => (x * y).into(),
            '%' if y.is_negative() => return Err("expected a positive modulus".into()),
            '%' => x.mod_floor(&y).into(),
            _ => {
                let (n, rest) = x.div_rem(&y);
                if rest.is_zero() {
                    n.into()
                } else {
                    Q::new(x, y).into()
                }
            }
        });
    }
    let (x, y) = (a.exact(), b.exact());
    Ok(match op {
        '+' => x + y,
        '-' => x - y,
        '*' => x * y,
        '/' => x / y,
        _ => return Err("a remainder needs whole numbers".into()),
    }
    .into())
}

#[derive(Clone, Copy, Debug)]
enum Function {
    Abs,
    Floor,
    Ceil,
    Factorial,
    Choose,
    Gcd,
    Lcm,
    Min,
    Max,
}

#[derive(Clone, Copy, Debug)]
enum Fold {
    Sum,
    Product,
    Min,
    Max,
}

#[derive(Debug)]
enum Op {
    Number(Num),
    Index(usize),
    Entry(usize),
    Cell(usize),
    Apply(char),
    Power,
    Negate,
    Call(Function, usize),
    Compare(&'static str),
    /// Keep a false part, or drop a true one and go on.
    All(usize),
    /// Keep a true part, or drop a false one and go on.
    Any(usize),
    /// Drop a condition and leave if it is false.
    Unless(usize),
    /// Start a total. The lowest and the largest value have no neutral start.
    Start(Option<i64>),
    /// Start an index, or leave if it has no values.
    Open(usize, Option<Rc<[i64]>>, usize),
    /// The next value of the last index, or go on after the last one.
    Next(usize),
    Fold(Fold),
    Close,
    Return,
    Missing,
}

struct Code {
    name: String,
    /// The indices of the table come first in its slots.
    takes: usize,
    slots: usize,
    /// The indices of the table and then those of its totals, as they open.
    names: Vec<String>,
    ops: Vec<Op>,
}

#[derive(Clone)]
pub(super) enum Axis {
    Range(i64, i64),
    List(Rc<[i64]>),
}

/// What a rule can mention besides its own indices.
#[derive(Default)]
pub(super) struct Scope {
    pub numbers: Names<Num>,
    pub grids: Names<Vec<Vec<Num>>>,
    pub domains: Names<Axis>,
    arity: Names<usize>,
}
impl Scope {
    fn taken(&self, id: &str) -> bool {
        self.numbers.contains_key(id)
            || self.grids.contains_key(id)
            || self.domains.contains_key(id)
            || self.arity.contains_key(id)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Number,
    Truth,
}

const SIGNS: [&str; 19] = [
    "..", "<=", ">=", "!=", "+", "-", "*", "/", "%", "^", "(", ")", ",", ":", "=", "<", ">", "&",
    "|",
];

fn tokens(mut s: &str) -> Result<Vec<&str>> {
    let mut out = vec![];
    loop {
        s = s.trim_start();
        let Some(c) = s.chars().next() else {
            return Ok(out);
        };
        let n = if c.is_ascii_digit() {
            s.bytes().take_while(u8::is_ascii_digit).count()
        } else if c.is_ascii_alphabetic() {
            s.bytes()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
                .count()
        } else {
            SIGNS
                .iter()
                .find(|t| s.starts_with(**t))
                .ok_or_else(|| format!("cannot read {c}"))?
                .len()
        };
        out.push(&s[..n]);
        s = &s[n..];
    }
}

struct Reader<'a> {
    scope: &'a Scope,
    tokens: Vec<&'a str>,
    at: usize,
    indices: Vec<&'a str>,
    names: Vec<String>,
    slots: usize,
    nesting: usize,
    ops: Vec<Op>,
}

impl<'a> Reader<'a> {
    fn new(scope: &'a Scope, indices: Vec<&'a str>) -> Self {
        Self {
            slots: indices.len(),
            names: indices.iter().map(|s| s.to_string()).collect(),
            scope,
            tokens: vec![],
            at: 0,
            indices,
            nesting: 0,
            ops: vec![],
        }
    }
    fn code(self, name: String, takes: usize) -> Code {
        Code {
            name,
            takes,
            slots: self.slots,
            names: self.names,
            ops: self.ops,
        }
    }
    fn read(&mut self, text: &'a str, kind: Kind) -> Result<()> {
        (self.tokens, self.at) = (tokens(text)?, 0);
        self.expect_kind(kind, Self::any)?;
        match self.peek(0) {
            "" => Ok(()),
            t => Err(format!("unexpected {t}")),
        }
    }
    fn peek(&self, ahead: usize) -> &'a str {
        self.tokens.get(self.at + ahead).copied().unwrap_or("")
    }
    fn eat(&mut self, options: &[&'static str]) -> Option<&'static str> {
        let found = options.iter().copied().find(|t| *t == self.peek(0));
        self.at += usize::from(found.is_some());
        found
    }
    fn expect(&mut self, t: &'static str) -> Result<()> {
        match self.eat(&[t]) {
            Some(_) => Ok(()),
            None if self.peek(0).is_empty() => Err(format!("expected {t} at the end")),
            None => Err(format!("expected {t} before {}", self.peek(0))),
        }
    }
    fn expect_kind(
        &mut self,
        kind: Kind,
        part: impl FnOnce(&mut Self) -> Result<Kind>,
    ) -> Result<()> {
        match (part(self)? == kind, kind) {
            (true, _) => Ok(()),
            (_, Kind::Number) => Err("expected a number, not a condition".into()),
            (_, Kind::Truth) => Err("expected a condition, not a number".into()),
        }
    }
    // Leave room for a jump. Its end is known after the next part is read.
    fn jump(&mut self, op: Op) -> usize {
        self.ops.push(op);
        self.ops.len() - 1
    }
    fn land(&mut self, at: usize) {
        let end = self.ops.len();
        match &mut self.ops[at] {
            Op::All(to) | Op::Any(to) | Op::Unless(to) | Op::Open(_, _, to) => *to = end,
            _ => unreachable!(),
        }
    }

    fn any(&mut self) -> Result<Kind> {
        self.joined("|", Op::Any, |r| r.joined("&", Op::All, Self::comparison))
    }
    fn joined(
        &mut self,
        sign: &'static str,
        op: fn(usize) -> Op,
        part: fn(&mut Self) -> Result<Kind>,
    ) -> Result<Kind> {
        let kind = part(self)?;
        while self.eat(&[sign]).is_some() {
            if kind != Kind::Truth {
                return Err(format!("expected conditions around {sign}"));
            }
            let skip = self.jump(op(0));
            self.expect_kind(Kind::Truth, part)?;
            self.land(skip);
        }
        Ok(kind)
    }
    fn comparison(&mut self) -> Result<Kind> {
        let kind = self.sum()?;
        let Some(op) = self.eat(&["<=", ">=", "!=", "=", "<", ">"]) else {
            return Ok(kind);
        };
        if kind != Kind::Number {
            return Err(format!("expected numbers around {op}"));
        }
        self.expect_kind(Kind::Number, Self::sum)?;
        self.ops.push(Op::Compare(op));
        Ok(Kind::Truth)
    }
    fn chain(
        &mut self,
        signs: &[&'static str],
        part: fn(&mut Self) -> Result<Kind>,
    ) -> Result<Kind> {
        let kind = part(self)?;
        while let Some(op) = self.eat(signs) {
            if kind != Kind::Number {
                return Err(format!("expected numbers around {op}"));
            }
            // Read every factor. Zero times nothing defined is not zero.
            self.expect_kind(Kind::Number, part)?;
            self.ops.push(Op::Apply(op.as_bytes()[0] as char));
        }
        Ok(kind)
    }
    fn sum(&mut self) -> Result<Kind> {
        self.chain(&["+", "-"], |r| r.chain(&["*", "/", "%"], Self::signed))
    }
    fn signed(&mut self) -> Result<Kind> {
        let mut minus = None;
        while let Some(sign) = self.eat(&["+", "-"]) {
            minus = Some(minus.unwrap_or(false) ^ (sign == "-"));
        }
        let kind = self.atom()?;
        let power = self.eat(&["^"]).is_some();
        if kind != Kind::Number && (power || minus.is_some()) {
            return Err("expected a number, not a condition".into());
        }
        if power {
            let inverse = self.eat(&["-"]).is_some();
            self.expect_kind(Kind::Number, Self::atom)?;
            if inverse {
                self.ops.push(Op::Negate);
            }
            if self.peek(0) == "^" {
                return Err("write parentheses in a repeated power".into());
            }
            self.ops.push(Op::Power);
        }
        if minus == Some(true) {
            self.ops.push(Op::Negate);
        }
        Ok(kind)
    }
    fn atom(&mut self) -> Result<Kind> {
        let t = self.peek(0);
        self.at += 1;
        if t == "(" {
            self.nesting += 1;
            if self.nesting > NESTING {
                return Err("too many nested parentheses".into());
            }
            let kind = self.any()?;
            self.expect(")")?;
            self.nesting -= 1;
            return Ok(kind);
        }
        if t.starts_with(|c: char| c.is_ascii_digit()) {
            if t.len() > DIGITS {
                return Err("a written number is too long".into());
            }
            let n: Int = t.parse().map_err(|_| "expected a number")?;
            self.ops.push(Op::Number(n.into()));
        } else if t.starts_with(|c: char| c.is_ascii_alphabetic()) {
            self.named(t)?;
        } else if t.is_empty() {
            return Err("expected a number at the end".into());
        } else {
            return Err(format!("expected a number before {t}"));
        }
        Ok(Kind::Number)
    }
    fn named(&mut self, id: &'a str) -> Result<()> {
        if self.peek(0) != "(" {
            let op = if let Some(slot) = self.indices.iter().position(|x| *x == id) {
                Op::Index(slot)
            } else if let Some(n) = self.scope.numbers.get(id) {
                Op::Number(n.clone())
            } else if self.scope.arity.get(id) == Some(&0) {
                Op::Entry(self.scope.arity.get_index_of(id).unwrap())
            } else {
                return Err(format!("unknown name {id}"));
            };
            self.ops.push(op);
            return Ok(());
        }
        self.at += 1;
        self.nesting += 1;
        if self.nesting > NESTING {
            return Err("too many nested parentheses".into());
        }
        let own = self.scope.arity.get_full(id);
        let grid = self.scope.grids.get_index_of(id);
        if own.is_none() && grid.is_none() && self.peek(1) == "in" {
            let fold = match id {
                "sum" => Fold::Sum,
                "product" => Fold::Product,
                "min" => Fold::Min,
                "max" => Fold::Max,
                _ => return Err(format!("{id} takes no index")),
            };
            self.fold(fold)?;
        } else {
            let mut count = 0;
            while self.eat(&[")"]).is_none() {
                if count > 0 {
                    self.expect(",")?;
                }
                self.expect_kind(Kind::Number, Self::any)?;
                count += 1;
            }
            self.at -= 1;
            let (op, takes) = match (own, grid, id) {
                (Some((table, _, n)), ..) => (Op::Entry(table), *n),
                (_, Some(grid), _) => (Op::Cell(grid), 2),
                (.., "min") if count > 0 => (Op::Call(Function::Min, count), count),
                (.., "max") if count > 0 => (Op::Call(Function::Max, count), count),
                (.., "abs") => (Op::Call(Function::Abs, 1), 1),
                (.., "floor") => (Op::Call(Function::Floor, 1), 1),
                (.., "ceil") => (Op::Call(Function::Ceil, 1), 1),
                (.., "factorial") => (Op::Call(Function::Factorial, 1), 1),
                (.., "choose") => (Op::Call(Function::Choose, 2), 2),
                (.., "gcd") => (Op::Call(Function::Gcd, 2), 2),
                (.., "lcm") => (Op::Call(Function::Lcm, 2), 2),
                (.., "mod") => (Op::Apply('%'), 2),
                _ => return Err(format!("unknown name {id}")),
            };
            if count != takes {
                return Err(format!("{id} takes {takes} values, not {count}"));
            }
            self.ops.push(op);
        }
        self.nesting -= 1;
        self.expect(")")
    }
    fn fold(&mut self, fold: Fold) -> Result<()> {
        let outer = self.indices.len();
        self.ops.push(Op::Start(match fold {
            Fold::Sum => Some(0),
            Fold::Product => Some(1),
            Fold::Min | Fold::Max => None,
        }));
        let mut opened = vec![];
        loop {
            let id = self.peek(0);
            self.at += 1;
            super::name(id)?;
            if self.indices.contains(&id) || self.scope.taken(id) {
                return Err(format!("index would shadow {id}"));
            }
            self.expect("in")?;
            let list = match self.scope.domains.get(self.peek(0)) {
                Some(axis) if matches!(self.peek(1), "," | ":" | "where") => {
                    self.at += 1;
                    match axis {
                        Axis::List(xs) => Some(xs.clone()),
                        Axis::Range(a, b) => {
                            self.ops.push(Op::Number(Small(*a)));
                            self.ops.push(Op::Number(Small(*b)));
                            None
                        }
                    }
                }
                _ => {
                    self.expect_kind(Kind::Number, Self::sum)?;
                    self.expect("..")?;
                    self.expect_kind(Kind::Number, Self::sum)?;
                    None
                }
            };
            opened.push(self.jump(Op::Open(self.indices.len(), list, 0)));
            self.indices.push(id);
            self.names.push(id.into());
            self.slots = self.slots.max(self.indices.len());
            if self.eat(&[","]).is_none() {
                break;
            }
        }
        let filter = if self.eat(&["where"]).is_some() {
            self.expect_kind(Kind::Truth, Self::any)?;
            Some(self.jump(Op::Unless(0)))
        } else {
            None
        };
        self.expect(":")?;
        self.expect_kind(Kind::Number, Self::any)?;
        self.ops.push(Op::Fold(fold));
        if let Some(at) = filter {
            self.land(at);
        }
        for at in opened.into_iter().rev() {
            self.ops.push(Op::Next(at + 1));
            self.land(at);
        }
        self.ops.push(Op::Close);
        self.indices.truncate(outer);
        Ok(())
    }
}

/// An entry that is being worked out.
struct Frame {
    table: usize,
    at: usize,
    base: usize,
}
struct Loop {
    slot: usize,
    at: i64,
    last: i64,
    list: Option<Rc<[i64]>>,
}
#[derive(Default)]
struct Machine {
    frames: Vec<Frame>,
    slots: Vec<i64>,
    loops: Vec<Loop>,
    totals: Vec<Option<Num>>,
    values: Vec<Num>,
    key: Vec<i64>,
}
impl Machine {
    fn bytes(&self) -> usize {
        self.frames.len() * size_of::<Frame>()
            + self.loops.len() * size_of::<Loop>()
            + self.slots.len() * size_of::<i64>()
            + (self.totals.len() + self.values.len()) * size_of::<Option<Num>>()
    }
}

// Messages stay readable when a number is long.
fn short(v: &Num) -> String {
    let s = v.to_string();
    if s.len() > 40 {
        format!("{}... ({} digits)", &s[..20], s.len())
    } else {
        s
    }
}

/// Entries by table and key.
#[derive(Default)]
struct Order {
    /// Each entry stands after those that it needs.
    done: Vec<(usize, Box<[i64]>)>,
    /// Those that came into the question itself.
    asked: Vec<(usize, Box<[i64]>)>,
}

#[derive(Default)]
pub(super) struct Tables {
    scope: Scope,
    codes: Vec<Code>,
    /// No value yet marks an entry that is being worked out.
    memo: Vec<HashMap<Box<[i64]>, Option<Num>>>,
    /// Only a proof has to list the entries.
    order: Option<Order>,
    /// Units of work and bytes.
    limits: (usize, usize),
    /// Initial and remaining small steps.
    start: usize,
    work: usize,
    bytes: usize,
    peak: usize,
}

impl Tables {
    pub(super) fn new(work: usize, bytes: usize) -> Self {
        let start = work.saturating_mul(GRAIN);
        Self {
            limits: (work, bytes),
            start,
            work: start,
            ..Self::default()
        }
    }

    /// Keep the order of the entries for a proof.
    pub(super) fn in_order(self) -> Self {
        Self {
            order: Some(Order::default()),
            ..self
        }
    }

    pub(super) fn read(&mut self, tables: &Names<Table>, mut scope: Scope) -> Result<()> {
        for (id, t) in tables {
            if t.indices.len() > NESTING {
                return Err(format!("tables.{id}: expected at most {NESTING} indices"));
            }
            scope.arity.insert(id.clone(), t.indices.len());
        }
        for (id, t) in tables {
            let code = code(id, t, &scope).map_err(|e| format!("tables.{id}{e}"))?;
            self.codes.push(code);
            self.memo.push(HashMap::new());
        }
        self.scope = scope;
        Ok(())
    }

    /// The units of work and the largest number of bytes used so far.
    pub(super) fn used(&self) -> (usize, usize) {
        let spent = (self.start - self.work).div_ceil(GRAIN).min(self.limits.0);
        (spent, self.peak)
    }

    /// Expand a polynomial. Its steps count against the same budget.
    pub(super) fn terms(
        &mut self,
        s: &str,
        names: &[String],
    ) -> Result<(crate::polynomial::Terms, crate::Int)> {
        let most = self.work.min(goal::EXPANSION);
        let mut left = most;
        let found = goal::polynomial_terms(s, names, &mut left);
        let short = most < goal::EXPANSION;
        let (terms, den) = found.map_err(|e| match short && e == goal::LIMIT {
            true => WORK.into(),
            false => e,
        })?;
        let cells = terms.len() * (names.len() + 1);
        self.spend(most - left + cells)?;
        self.reserve(cells * size_of::<usize>() + terms.len() * size_of::<Q>())?;
        Ok((terms, den))
    }

    pub(super) fn entry(&mut self, id: &str, key: &[i64]) -> Option<Result<Num>> {
        let (table, _, &takes) = self.scope.arity.get_full(id)?;
        if key.len() != takes {
            return Some(Err(format!("{id} takes {takes} values, not {}", key.len())));
        }
        if let Some(order) = &mut self.order {
            order.asked.push((table, key.into()));
        }
        Some(self.work_out(table, key))
    }

    /// The value of an expression that mentions only tables and given numbers.
    pub(super) fn closed(&mut self, text: &str) -> Option<Result<Num>> {
        let mut r = Reader::new(&self.scope, vec![]);
        r.read(text, Kind::Number).ok()?;
        r.ops.push(Op::Return);
        let code = r.code("goal".into(), 0);
        self.codes.push(code);
        self.memo.push(HashMap::new());
        let value = self.work_out(self.codes.len() - 1, &[]);
        self.codes.pop();
        self.memo.pop();
        if let (Ok(_), Some(order)) = (&value, &mut self.order) {
            order.done.pop();
        }
        Some(value)
    }

    fn work_out(&mut self, table: usize, key: &[i64]) -> Result<Num> {
        let mut m = Machine::default();
        let value = self
            .open(&mut m, table, key)
            .and_then(|()| self.steps(&mut m));
        value.map_err(|e| {
            // The next question must not take these for circular.
            for f in &m.frames {
                let key = self.key(&m, f);
                self.memo[f.table].remove(key);
            }
            match m.frames.last() {
                Some(f) if e != WORK && e != BYTES => format!("{}: {e}", self.label(&m, f)),
                _ => e,
            }
        })
    }

    fn key<'a>(&self, m: &'a Machine, f: &Frame) -> &'a [i64] {
        &m.slots[f.base..f.base + self.codes[f.table].takes]
    }

    fn label(&self, m: &Machine, f: &Frame) -> String {
        let (name, key) = (&self.codes[f.table].name, self.key(m, f));
        if key.is_empty() {
            return name.clone();
        }
        let key = key.iter().map(i64::to_string).collect::<Vec<_>>();
        format!("{name}({})", key.join(","))
    }

    fn spend(&mut self, steps: usize) -> Result<()> {
        self.work = self.work.checked_sub(steps).ok_or(WORK)?;
        Ok(())
    }
    fn reserve(&mut self, bytes: usize) -> Result<()> {
        self.bytes += bytes;
        self.within(self.bytes)
    }
    fn within(&mut self, bytes: usize) -> Result<()> {
        self.peak = self.peak.max(bytes);
        if bytes > self.limits.1 {
            return Err(BYTES.into());
        }
        Ok(())
    }

    // A number can wait for a long chain of entries, so count it like them.
    fn push(&mut self, m: &mut Machine, v: Num) -> Result<()> {
        if let Long(_) = v {
            self.reserve(v.heap())?;
        }
        m.values.push(v);
        Ok(())
    }
    fn copy(&mut self, m: &mut Machine, v: Num) -> Result<()> {
        if let Long(_) = v {
            self.spend(v.words())?;
        }
        self.push(m, v)
    }
    // The reader has checked that every operand is there.
    fn pop(&mut self, m: &mut Machine) -> Num {
        let v = m.values.pop().expect("an operand");
        self.bytes -= v.heap();
        v
    }
    fn index(&mut self, m: &mut Machine) -> Result<i64> {
        let v = self.pop(m);
        v.index()
            .ok_or_else(|| format!("expected a bounded whole number, not {}", short(&v)))
    }

    fn open(&mut self, m: &mut Machine, table: usize, key: &[i64]) -> Result<()> {
        match self.memo[table].get(key) {
            Some(Some(v)) => {
                let v = v.clone();
                return self.copy(m, v);
            }
            Some(None) => {
                let start = m
                    .frames
                    .iter()
                    .position(|f| f.table == table && self.key(m, f) == key)
                    .unwrap_or(0);
                let mut path = m.frames[start..]
                    .iter()
                    .take(4)
                    .map(|f| self.label(m, f))
                    .collect::<Vec<_>>();
                path.push(if m.frames.len() - start > 4 {
                    "...".into()
                } else {
                    path[0].clone()
                });
                return Err(format!("circular rule, {}", path.join(" needs ")));
            }
            None => {}
        }
        // Lists and maps double when they are full, so count twice their content.
        self.reserve(2 * size_of::<(Box<[i64]>, Option<Num>)>() + 8 * (key.len() + 1))?;
        self.memo[table].insert(key.into(), None);
        let base = m.slots.len();
        m.slots.extend_from_slice(key);
        m.slots.resize(base + self.codes[table].slots, 0);
        m.frames.push(Frame { table, at: 0, base });
        self.within(self.bytes + 2 * m.bytes())
    }

    fn steps(&mut self, m: &mut Machine) -> Result<Num> {
        while let Some(f) = m.frames.last_mut() {
            let op = &self.codes[f.table].ops[f.at];
            let base = f.base;
            f.at += 1;
            self.work = self.work.checked_sub(1).ok_or(WORK)?;
            match op {
                Op::Number(n) => {
                    let v = n.clone();
                    self.copy(m, v)?;
                }
                Op::Index(slot) => m.values.push(Small(m.slots[base + slot])),
                Op::All(to) | Op::Any(to) => {
                    let stop = m.values.last().is_some_and(Num::is_zero);
                    if stop == matches!(op, Op::All(_)) {
                        f.at = *to;
                    } else {
                        m.values.pop();
                    }
                }
                Op::Unless(to) => {
                    if m.values.pop().is_some_and(|v| v.is_zero()) {
                        f.at = *to;
                    }
                }
                Op::Start(v) => m.totals.push(v.map(Small)),
                Op::Open(slot, list, exit) => {
                    let (slot, exit, list) = (*slot, *exit, list.clone());
                    let (at, last) = match &list {
                        Some(xs) => (0, xs.len() as i64 - 1),
                        None => {
                            let last = self.index(m)?;
                            (self.index(m)?, last)
                        }
                    };
                    if at > last {
                        m.frames.last_mut().unwrap().at = exit;
                    } else {
                        m.slots[base + slot] = list.as_ref().map_or(at, |xs| xs[0]);
                        m.loops.push(Loop {
                            slot,
                            at,
                            last,
                            list,
                        });
                    }
                }
                Op::Next(body) => {
                    let l = m.loops.last_mut().unwrap();
                    if l.at == l.last {
                        m.loops.pop();
                    } else {
                        l.at += 1;
                        m.slots[base + l.slot] =
                            l.list.as_ref().map_or(l.at, |xs| xs[l.at as usize]);
                        f.at = *body;
                    }
                }
                Op::Compare(sign) => {
                    let sign = *sign;
                    let (b, a) = (self.pop(m), self.pop(m));
                    self.spend(a.words() + b.words())?;
                    let order = a.cmp(&b);
                    let holds = match sign {
                        "=" => order.is_eq(),
                        "!=" => order.is_ne(),
                        "<" => order.is_lt(),
                        "<=" => order.is_le(),
                        ">" => order.is_gt(),
                        _ => order.is_ge(),
                    };
                    m.values.push(Small(holds.into()));
                }
                Op::Apply(sign) => {
                    let sign = *sign;
                    let (b, a) = (self.pop(m), self.pop(m));
                    let v = self.apply(sign, a, b)?;
                    self.push(m, v)?;
                }
                Op::Negate => {
                    let v = self.pop(m);
                    let v = self.apply('-', Small(0), v)?;
                    self.push(m, v)?;
                }
                Op::Power => {
                    let (n, a) = (self.pop(m), self.pop(m));
                    let v = self.power(a, n)?;
                    self.push(m, v)?;
                }
                Op::Call(function, count) => {
                    let (function, count) = (*function, *count);
                    let args = m.values.split_off(m.values.len() - count);
                    self.bytes -= args.iter().map(Num::heap).sum::<usize>();
                    let v = self.call(function, args)?;
                    self.push(m, v)?;
                }
                Op::Fold(fold) => {
                    let fold = *fold;
                    let v = self.pop(m);
                    let total = m.totals.last_mut().unwrap();
                    let old = total.take();
                    self.bytes -= old.as_ref().map_or(0, Num::heap);
                    let new = match (old, fold) {
                        (None, _) => v,
                        (Some(t), Fold::Sum) => self.apply('+', t, v)?,
                        (Some(t), Fold::Product) => self.apply('*', t, v)?,
                        (Some(t), Fold::Min) if t.cmp(&v).is_le() => t,
                        (Some(t), Fold::Max) if t.cmp(&v).is_ge() => t,
                        _ => v,
                    };
                    self.reserve(new.heap())?;
                    *total = Some(new);
                }
                Op::Close => {
                    // The total stays in memory and only moves.
                    let total = m.totals.pop().unwrap();
                    m.values
                        .push(total.ok_or("the lowest or largest of no values")?);
                }
                Op::Cell(grid) => {
                    let grid = *grid;
                    let (j, i) = (self.index(m)?, self.index(m)?);
                    let (id, rows) = self.scope.grids.get_index(grid).unwrap();
                    let at = |k: i64| usize::try_from(k).ok()?.checked_sub(1);
                    let v = at(i)
                        .and_then(|i| rows.get(i)?.get(at(j)?))
                        .ok_or_else(|| format!("{id}({i},{j}) is outside the matrix"))?;
                    let v = v.clone();
                    self.copy(m, v)?;
                }
                Op::Entry(table) => {
                    let table = *table;
                    let mut key = take(&mut m.key);
                    key.resize(self.codes[table].takes, 0);
                    for k in key.iter_mut().rev() {
                        *k = self.index(m)?;
                    }
                    self.open(m, table, &key)?;
                    m.key = key;
                }
                Op::Missing => return Err("no rule applies".into()),
                Op::Return => {
                    // One copy is kept and one goes on.
                    let v = self.pop(m);
                    self.reserve(v.heap())?;
                    let f = m.frames.pop().unwrap();
                    let key = self.key(m, &f);
                    *self.memo[f.table].get_mut(key).unwrap() = Some(v.clone());
                    if let Some(order) = &mut self.order {
                        order.done.push((f.table, key.into()));
                    }
                    m.slots.truncate(f.base);
                    self.push(m, v)?;
                }
            }
        }
        Ok(self.pop(m))
    }

    // Charge long numbers before the work on them starts.
    fn apply(&mut self, op: char, a: Num, b: Num) -> Result<Num> {
        let (x, y) = (a.words(), b.words());
        if x.max(y) > 1 {
            let linear = matches!(op, '+' | '-') && a.is_whole() && b.is_whole();
            self.spend(if linear { x + y } else { x * y / 4 + x + y })?;
        }
        bounded(arithmetic(op, a, b)?)
    }

    fn power(&mut self, a: Num, n: Num) -> Result<Num> {
        let n = n.index().ok_or("expected a bounded whole exponent")?;
        match &a {
            Small(1) => return Ok(a),
            Small(-1) => return Ok(Small(if n % 2 == 0 { 1 } else { -1 })),
            Small(0) if n < 0 => return Err("division by zero".into()),
            Small(0) => return Ok(Small((n == 0).into())),
            _ => {}
        }
        let q = a.exact();
        let size = (q.numer().bits() + q.denom().bits()).saturating_mul(n.unsigned_abs());
        if size > 2 * BITS {
            return Err(LONG.into());
        }
        let words = size as usize / 64;
        self.spend(words * words / 4 + words)?;
        bounded(q.pow(n as i32).into())
    }

    fn call(&mut self, function: Function, args: Vec<Num>) -> Result<Num> {
        use Function::*;
        self.spend(args.iter().map(Num::words).sum())?;
        let mut args = args.into_iter();
        let first = args.next().unwrap();
        Ok(match function {
            Min => args.fold(first, |a, b| if b.cmp(&a).is_lt() { b } else { a }),
            Max => args.fold(first, |a, b| if b.cmp(&a).is_gt() { b } else { a }),
            Abs if first.cmp(&Small(0)).is_lt() => arithmetic('-', Small(0), first)?,
            Abs => first,
            Floor | Ceil if first.is_whole() => first,
            Floor => first.exact().floor().into(),
            Ceil => first.exact().ceil().into(),
            Factorial => {
                let n = first.index().filter(|n| *n >= 0);
                let n = n.ok_or("a factorial needs a whole number from 0 up")?;
                self.chain((1..=n).map(|i| (i, 1)))?
            }
            Choose => {
                let n = first.index().filter(|n| *n >= 0);
                let n = n.ok_or("choose needs a whole number from 0 up")?;
                let k = args.next().unwrap().whole()?;
                match k.to_i64().filter(|k| (0..=n).contains(k)) {
                    Some(k) => self.chain((1..=k.min(n - k)).map(|i| (n - i + 1, i)))?,
                    None => Small(0),
                }
            }
            Gcd | Lcm => {
                let (a, b) = (first.whole()?, args.next().unwrap().whole()?);
                let words = (a.bits() * b.bits() / 4096) as usize;
                self.spend(words)?;
                bounded(match function {
                    Gcd => a.gcd(&b).into(),
                    _ => a.lcm(&b).abs().into(),
                })?
            }
        })
    }

    // Multiply and divide in turn. Every partial product here is whole.
    fn chain(&mut self, factors: impl Iterator<Item = (i64, i64)>) -> Result<Num> {
        let mut total = Small(1);
        for (up, down) in factors {
            self.spend(1)?;
            total = self.apply('*', total, Small(up))?;
            total = self.apply('/', total, Small(down))?;
        }
        Ok(total)
    }
}

const LONG: &str = "a number has more than 1048576 bits";
fn bounded(v: Num) -> Result<Num> {
    if v.bits() > BITS {
        return Err(LONG.into());
    }
    Ok(v)
}

// The first rule whose condition holds gives the entry.
fn code(id: &str, table: &Table, scope: &Scope) -> Result<Code> {
    let mut indices = vec![];
    for x in &table.indices {
        super::name(x).map_err(|e| format!(": {e}"))?;
        if indices.contains(&x.as_str()) || scope.taken(x) {
            return Err(format!(": index would shadow {x}"));
        }
        indices.push(x.as_str());
    }
    if table.rules.is_empty() {
        return Err(": expected at least one rule".into());
    }
    let values = table.rules.iter().map(|r| match &r.value {
        Entry::Integer(n) => n.to_string(),
        Entry::Symbol(s) => s.clone(),
    });
    let values = values.collect::<Vec<_>>();
    let mut r = Reader::new(scope, indices);
    for (i, rule) in table.rules.iter().enumerate() {
        let next = match &rule.filter {
            Some(s) => {
                r.read(s, Kind::Truth)
                    .map_err(|e| format!(".rules[{i}].where: {e}"))?;
                Some(r.jump(Op::Unless(0)))
            }
            None => None,
        };
        r.read(&values[i], Kind::Number)
            .map_err(|e| format!(".rules[{i}].value: {e}"))?;
        r.ops.push(Op::Return);
        match next {
            Some(at) => r.land(at),
            None if i + 1 < table.rules.len() => {
                return Err(format!(".rules[{}]: the rule before always applies", i + 1))
            }
            None => {}
        }
    }
    r.ops.push(Op::Missing);
    Ok(r.code(id.into(), table.indices.len()))
}
