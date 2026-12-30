//! Read a graph of expressions over finite lists as one question about
//! positions. Every way to ask about finitely many choices ends here.
use super::{
    super::scalar_value, assignment, compare, products::Factors, Domain, Goal, Graph, Id, Measure,
    Node, Problem, EXHAUSTED,
};
use crate::{
    goal::{
        parts::{
            reach, small, value, BigTerm, Factor, Form, Link, Links, List, Look, Op, Question,
            Step, BASE, BOUND,
        },
        rules::{may, Rule},
        Answer, ResourceUsage,
    },
    Int, Rational as Q, Result,
};
use num_integer::Integer;
use num_traits::{One, Zero};
use std::{
    collections::{BTreeMap, HashMap},
    sync::Arc,
};

pub(super) const EMPTY: &str = "empty conditioning space";
/// An unknown with more values than this is read as two digits.
const WIDE: usize = 128;
const DIGIT: usize = BASE as usize;
/// A function with more choices of arguments has no table.
const ENTRIES: usize = 1 << 16;
/// So many listed values in all.
const ROOM: usize = 1 << 24;
/// So many of them are a unit of work. A value of a function counts more often.
const TOIL: usize = 1 << 14;
const CALL: usize = 256;
/// The place of a number that is too large to hold.
const LARGE: (Id, i64) = (Id::MAX, 1);
/// So much work goes into one way to add up before another gets its turn.
const TURN: usize = 1 << 12;

/// A whole number of the question, made of earlier ones.
enum Part {
    Var(usize),
    Num(i64),
    Binary(char, Id, Id),
    Power(Id, u32),
    Look(Vec<Id>, Arc<Look>),
    /// Row by row.
    Det(Vec<Id>),
}

/// What is known about a node before any choice.
#[derive(Clone)]
enum Value {
    Known(i64),
    /// It depends on one unknown only.
    One(u32, Vec<i64>),
    /// It stays between these two.
    Many(i64, i64),
}

struct Reader<'a> {
    graph: &'a Graph,
    parts: Vec<Part>,
    /// Where each node of the graph is found, and what it is divided by.
    place: Vec<(Id, i64)>,
    lists: Vec<Vec<i64>>,
    /// The place in its declared list of every value that is left.
    seats: Vec<Vec<i64>>,
    values: Vec<Value>,
    room: usize,
    /// Small steps that are not paid for yet.
    toil: usize,
    /// The first unknown of the search for each unknown here. A second one
    /// follows for the high digit of a long list.
    first: Vec<u32>,
    /// Numbers that are not zero where a function has no value, and why.
    holes: Vec<(Id, String)>,
}

fn one(v: u32, xs: Vec<i64>) -> Value {
    if xs.iter().all(|x| *x == xs[0]) {
        Value::Known(xs[0])
    } else {
        Value::One(v, xs)
    }
}

fn combine(op: char, a: &Value, b: &Value) -> Option<Value> {
    use Value::*;
    let list = |v: u32, xs: Option<Vec<i64>>| Some(one(v, xs?));
    match (a, b) {
        (Known(a), Known(b)) => return compute(op, *a, *b).map(Known),
        (One(v, xs), Known(b)) => {
            return list(*v, xs.iter().map(|&a| compute(op, a, *b)).collect())
        }
        (Known(a), One(v, ys)) => {
            return list(*v, ys.iter().map(|&b| compute(op, *a, b)).collect())
        }
        (One(v, xs), One(u, ys)) if v == u => {
            let both = xs.iter().zip(ys);
            return list(*v, both.map(|(&a, &b)| compute(op, a, b)).collect());
        }
        _ => {}
    }
    let ((a, b), (c, d)) = (ends(a), ends(b));
    let (lo, hi) = match op {
        '^' => {
            let (x, y) = (compute(op, a, c)?, compute(op, b, c)?);
            let least = if c % 2 == 0 && a <= 0 && b >= 0 {
                0
            } else {
                x.min(y)
            };
            (least, x.max(y))
        }
        '+' => (a + c, b + d),
        '-' => (a - d, b - c),
        '*' => {
            let mut all = [0; 4];
            for (o, (x, y)) in all.iter_mut().zip([(a, c), (a, d), (b, c), (b, d)]) {
                *o = compute(op, x, y)?;
            }
            (*all.iter().min()?, *all.iter().max()?)
        }
        '>' => (a.max(c), b.max(d)),
        '<' => (a.min(c), b.min(d)),
        // Both are natural, and the divisor is not zero.
        _ => (0, (d - 1).min(b)),
    };
    (small(lo) && small(hi)).then_some(Many(lo, hi))
}

/// A sum of nodes, with everything that one unknown decides put together.
#[derive(Default)]
struct Sum {
    base: i64,
    reads: BTreeMap<u32, Vec<i64>>,
    rest: Vec<(i64, Id)>,
}

fn compute(op: char, a: i64, b: i64) -> Option<i64> {
    let v = match op {
        '^' => a.checked_pow(b as u32),
        '+' => a.checked_add(b),
        '-' => a.checked_sub(b),
        '*' => a.checked_mul(b),
        '>' => Some(a.max(b)),
        '<' => Some(a.min(b)),
        _ => a.checked_rem(b),
    };
    v.filter(|&v| small(v))
}

fn ends(v: &Value) -> (i64, i64) {
    match v {
        Value::Known(x) => (*x, *x),
        Value::One(_, xs) => (*xs.iter().min().unwrap(), *xs.iter().max().unwrap()),
        Value::Many(lo, hi) => (*lo, *hi),
    }
}

impl<'a> Reader<'a> {
    /// None: some number is too large. An idle one may be.
    fn new(graph: &'a Graph, idle: &[bool], left: &mut usize) -> Result<Option<Self>> {
        let lists = graph.domains.iter().map(|d| match d {
            Domain::Finite(xs) => (xs.iter())
                .map(|&x| Some(x).filter(|&x| small(x)))
                .collect(),
            _ => None,
        });
        let Some(lists) = lists.collect::<Option<Vec<Vec<i64>>>>() else {
            return Ok(None);
        };
        let seats = lists.iter().map(|xs| (0..xs.len() as i64).collect());
        let mut r = Self {
            graph,
            parts: vec![],
            place: Vec::with_capacity(graph.nodes.len()),
            seats: seats.collect(),
            lists,
            values: vec![],
            room: ROOM,
            toil: 0,
            first: vec![],
            holes: vec![],
        };
        for (i, n) in graph.nodes.iter().enumerate() {
            let mut known = true;
            n.args(|j| known &= r.place[j] != LARGE);
            let place = if known { r.reduced(n) } else { None };
            r.pay(left)?;
            let spare = idle.get(i).is_some_and(|idle| *idle);
            let Some(place) = place.or(spare.then_some(LARGE)) else {
                return Ok(None);
            };
            r.place.push(place);
        }
        r.count();
        Ok(Some(r))
    }

    fn pay(&mut self, left: &mut usize) -> Result<()> {
        *left = std::mem::take(left)
            .checked_sub(self.toil / TOIL)
            .ok_or(EXHAUSTED)?;
        self.toil %= TOIL;
        Ok(())
    }

    fn reduced(&mut self, n: &Node) -> Option<(Id, i64)> {
        let (at, by) = self.whole(n)?;
        // A constant needs no common divisor.
        Some(match self.values[at] {
            Value::Known(x) if by > 1 => {
                let g = x.gcd(&by);
                (self.put(Part::Num(x / g))?, by / g)
            }
            _ => (at, by),
        })
    }

    /// Number the unknowns of the search.
    fn count(&mut self) {
        let mut next = 0;
        let first = self.lists.iter().map(|xs| {
            let digits = 1 + u32::from(xs.len() > WIDE);
            next += digits;
            next - digits
        });
        self.first = first.collect();
    }

    fn put(&mut self, part: Part) -> Option<Id> {
        let v = self.value(&part)?;
        if let Value::One(_, xs) = &v {
            self.room = self.room.checked_sub(xs.len())?;
            self.toil += xs.len();
        }
        self.parts.push(part);
        self.values.push(v);
        Some(self.parts.len() - 1)
    }

    fn evaluate(&mut self) -> Option<()> {
        self.values.clear();
        for i in 0..self.parts.len() {
            let v = self.value(&self.parts[i])?;
            if let Value::One(_, xs) = &v {
                self.toil += xs.len();
            }
            self.values.push(v);
        }
        self.count();
        Some(())
    }

    fn value(&self, part: &Part) -> Option<Value> {
        let v = &self.values;
        Some(match part {
            Part::Var(i) if self.lists[*i].len() == 1 => Value::Known(self.lists[*i][0]),
            Part::Var(i) => Value::One(*i as u32, self.lists[*i].clone()),
            Part::Num(n) => Value::Known(Some(*n).filter(|&n| small(n))?),
            Part::Power(a, k) => combine('^', &v[*a], &Value::Known((*k).into()))?,
            // The larger of a number and its negative.
            Part::Binary('>', a, b)
                if matches!((&v[*a], &self.parts[*b]), (Value::Many(..), Part::Binary('-', z, c))
                    if c == a && matches!(v[*z], Value::Known(0))) =>
            {
                let (lo, hi) = ends(&v[*a]);
                Value::Many(lo.max(-hi).max(0), hi.max(-lo))
            }
            Part::Binary(op, a, b) => combine(*op, &v[*a], &v[*b])?,
            Part::Look(args, look) => {
                let mut on: Option<(u32, usize)> = None;
                let plain = args.iter().all(|&a| match &v[a] {
                    Value::Known(_) => true,
                    Value::One(u, xs) => on.get_or_insert((*u, xs.len())).0 == *u,
                    Value::Many(..) => false,
                });
                if !plain {
                    return Some(Value::Many(look.ends.0, look.ends.1));
                }
                let at = |p: usize| {
                    look.at(args.iter().map(|&a| match &v[a] {
                        Value::One(_, xs) => xs[p],
                        v => ends(v).0,
                    }))
                };
                match on {
                    None => Value::Known(at(0)),
                    Some((u, n)) => one(u, (0..n).map(at).collect()),
                }
            }
            Part::Det(ids) => {
                let cells: Vec<(i64, i64)> = ids.iter().map(|&i| ends(&v[i])).collect();
                let n = ids.len().isqrt();
                // No minor is larger than the product of these.
                let line =
                    |r: &[(i64, i64)]| -> i64 { r.iter().map(|c| c.0.abs().max(c.1.abs())).sum() };
                (cells.chunks(n)).try_fold(1i64, |p, r| {
                    p.checked_mul(line(r).max(1)).filter(|p| *p < BOUND)
                })?;
                if cells.iter().all(|c| c.0 == c.1) {
                    Value::Known(value(n, cells.iter().map(|c| c.0.into()).collect()))
                } else {
                    let (lo, hi) = reach(&cells);
                    Value::Many(lo, hi)
                }
            }
        })
    }

    /// A node of the graph as a whole number over a constant.
    fn whole(&mut self, n: &Node) -> Option<(Id, i64)> {
        Some(match n {
            Node::Var(i) => (self.put(Part::Var(*i))?, 1),
            Node::Num(n) => (self.put(Part::Num(i64::try_from(*n).ok()?))?, 1),
            Node::Power(a, k) => {
                let (a, d) = self.place[*a];
                (self.put(Part::Power(a, *k))?, d.checked_pow(*k)?)
            }
            Node::Binary('*', a, b) => {
                let ((a, c), (b, d)) = (self.place[*a], self.place[*b]);
                (self.put(Part::Binary('*', a, b))?, c.checked_mul(d)?)
            }
            Node::Binary('/', a, b) => {
                let ((a, c), (b, d)) = (self.place[*a], self.place[*b]);
                match self.values[b] {
                    Value::Known(n) if n != 0 => {
                        let a = self.scaled(a, d * n.signum())?;
                        (a, c.checked_mul(n.abs())?)
                    }
                    _ => self.look("/", &[(a, c), (b, d)])?,
                }
            }
            Node::Binary('%', a, b) => {
                let (x, y) = (self.place[*a], self.place[*b]);
                let low = |i: Id| ends(&self.values[i]).0;
                if x.1 * y.1 == 1 && low(x.0) >= 0 && low(y.0) > 0 {
                    (self.put(Part::Binary('%', x.0, y.0))?, 1)
                } else {
                    self.look("mod", &[x, y])?
                }
            }
            Node::Binary(op, a, b) => {
                let (ids, all) = self.level(&[*a, *b])?;
                (self.put(Part::Binary(*op, ids[0], ids[1]))?, all)
            }
            Node::Det(ids) => {
                let (ids, all) = self.level(ids)?;
                let rows = ids.len().isqrt() as u32;
                self.products(&ids)?;
                (self.put(Part::Det(ids))?, all.checked_pow(rows)?)
            }
            Node::Call(name, ids) => {
                let args: Vec<_> = ids.iter().map(|&i| self.place[i]).collect();
                self.look(name, &args)?
            }
        })
    }

    fn scaled(&mut self, a: Id, k: i64) -> Option<Id> {
        if k == 1 {
            return Some(a);
        }
        let k = self.put(Part::Num(k))?;
        self.put(Part::Binary('*', a, k))
    }

    /// Nodes of the graph as whole numbers over one constant.
    fn level(&mut self, nodes: &[Id]) -> Option<(Vec<Id>, i64)> {
        let all = self.common(nodes)?;
        let ids = nodes.iter().map(|&i| {
            let (a, d) = self.place[i];
            self.scaled(a, all / d)
        });
        Some((ids.collect::<Option<_>>()?, all))
    }
    fn common(&self, nodes: &[Id]) -> Option<i64> {
        (nodes.iter()).try_fold(1i64, |n, &i| {
            let d = self.place[i].1;
            (n / n.gcd(&d)).checked_mul(d).filter(|n| *n < BOUND)
        })
    }

    /// How many products spell out a determinant. None: too many.
    fn products(&self, ids: &[Id]) -> Option<usize> {
        let n = Some(ids.len().isqrt()).filter(|n| *n <= 20)?;
        let open = |k: usize| !matches!(self.values[ids[k]], Value::Known(0));
        let mut minors = vec![true];
        (1usize..1 << n).try_fold(0, |all, mask| {
            let row = n - mask.count_ones() as usize;
            let near = (0..n).filter(|j| mask >> j & 1 == 1);
            let used = near.filter(|&j| open(row * n + j) && minors[mask ^ 1 << j]);
            let used = used.count();
            minors.push(used > 0);
            Some(all + used).filter(|&n| n <= ENTRIES)
        })
    }

    /// Any other function of a few numbers, as a list of its values.
    fn look(&mut self, name: &str, args: &[(Id, i64)]) -> Option<(Id, i64)> {
        // A function of a function is one of what that one reads.
        let inner = match args {
            [(i, _)] => match (&self.parts[*i], &self.values[*i]) {
                (Part::Look(ids, look), Value::Many(..)) => Some((ids.clone(), look.clone())),
                _ => None,
            },
            _ => None,
        };
        let mut lists: Vec<Vec<i64>> = vec![];
        let mut size = inner.as_ref().map_or(1, |(_, look)| look.values.len());
        for &(i, _) in args.iter().filter(|_| inner.is_none()) {
            let list = match &self.values[i] {
                Value::Many(lo, hi) if hi - lo >= ENTRIES as i64 => return None,
                Value::Many(lo, hi) => (*lo..=*hi).collect(),
                Value::Known(x) => vec![*x],
                Value::One(_, xs) => {
                    let mut xs = xs.clone();
                    xs.sort_unstable();
                    xs.dedup();
                    xs
                }
            };
            size = size.checked_mul(list.len()).filter(|&n| n <= ENTRIES)?;
            lists.push(list);
        }
        self.room = self.room.checked_sub(size)?;
        self.toil += CALL * size;
        let mut reason = None;
        let mut values: Vec<Option<Q>> = Vec::with_capacity(size);
        let (mut all, bound) = (Int::one(), Int::from(BOUND));
        for mut k in 0..size {
            let mut at = vec![Q::zero(); args.len()];
            if let Some((_, look)) = &inner {
                at[0] = Q::new(look.values[k].into(), args[0].1.into());
            }
            for ((x, list), (_, d)) in at.iter_mut().zip(&lists).zip(args).rev() {
                *x = Q::new(list[k % list.len()].into(), (*d).into());
                k /= list.len();
            }
            let v = match &at[..] {
                [_, b] if name == "/" && b.is_zero() => Err("zero divisor".to_string()),
                [a, b] if name == "/" => Ok(a / b),
                _ => scalar_value(name, at),
            };
            let v = v.map_err(|e| reason = Some(e)).ok();
            if let Some(v) = v.as_ref().filter(|v| !v.is_integer()) {
                all = Some(all.lcm(v.denom())).filter(|n| *n < bound)?;
            }
            values.push(v);
        }
        let by = i64::try_from(&all).ok()?;
        let whole = |v: &Option<Q>| match v {
            None => Some(0),
            Some(v) => i64::try_from(v.numer() * (&all / v.denom())).ok(),
        };
        let list = values.iter().map(whole).collect::<Option<Vec<_>>>()?;
        if !list.iter().all(|&x| small(x)) {
            return None;
        }
        let ids: Vec<Id> = match inner {
            Some((ids, look)) => {
                lists.clone_from(&look.args);
                ids
            }
            None => args.iter().map(|a| a.0).collect(),
        };
        if let Some(reason) = reason {
            let holes = values.iter().map(|v| i64::from(v.is_none())).collect();
            let hole = self.tabled(ids.clone(), lists.clone(), holes)?;
            self.holes.push((hole, reason));
        }
        Some((self.tabled(ids, lists, list)?, by))
    }
    fn tabled(&mut self, ids: Vec<Id>, args: Vec<Vec<i64>>, values: Vec<i64>) -> Option<Id> {
        let ends = (*values.iter().min()?, *values.iter().max()?);
        let id = self.parts.len() as u32;
        let look = Look {
            id,
            args,
            values,
            ends,
        };
        self.put(Part::Look(ids, Arc::new(look)))
    }

    /// A function of one unknown as a sum over unknowns of the search. None:
    /// the digits of a long list do not add up to it.
    fn reads(&self, v: u32, xs: &[i64]) -> Option<Vec<(u32, Vec<i64>)>> {
        let at = self.first[v as usize];
        if xs.len() <= WIDE {
            return Some(vec![(at, xs.to_vec())]);
        }
        let low: Vec<i64> = xs[..DIGIT].iter().map(|x| x - xs[0]).collect();
        let high: Vec<i64> = xs.iter().step_by(DIGIT).copied().collect();
        let adds = |(p, x): (usize, &i64)| *x == low[p % DIGIT] + high[p / DIGIT];
        (xs.iter().enumerate().all(adds)).then(|| vec![(at, low), (at + 1, high)])
    }

    /// The steps that read an unknown off the digits of a long list.
    fn long(&self, v: usize, out: &mut Vec<Step>) -> Step {
        let (xs, low) = (&self.lists[v], self.first[v]);
        let mut put = |s: Step| {
            out.push(s);
            out.len() as u32 - 1
        };
        let mut terms = vec![(
            1,
            put(Step::Read(
                low + 1,
                xs.iter().step_by(DIGIT).copied().collect(),
            )),
        )];
        let blocks = xs.len().div_ceil(DIGIT);
        for (i, block) in xs.chunks(DIGIT).enumerate() {
            let more: List = (0..DIGIT)
                .map(|p| block.get(p).map_or(0, |x| x - block[0]))
                .collect();
            let a = put(Step::Read(low, more));
            let b = put(Step::Read(
                low + 1,
                (0..blocks).map(|j| i64::from(i == j)).collect(),
            ));
            terms.push((1, put(Step::Times(a, b))));
        }
        Step::Sum(0, terms)
    }

    /// Conditions on one unknown shorten its list, which can leave others
    /// with one unknown. False: nothing is left.
    fn shorten(
        &mut self,
        rows: &[(Id, &'static str, Id)],
        left: &mut usize,
    ) -> Option<Result<bool>> {
        loop {
            if let Err(e) = self.pay(left) {
                return Some(Err(e));
            }
            match self.cut(rows) {
                Some(true) => self.evaluate()?,
                Some(false) => return Some(Ok(true)),
                None => return Some(Ok(false)),
            }
        }
    }
    fn cut(&mut self, rows: &[(Id, &'static str, Id)]) -> Option<bool> {
        let mut keep: Vec<Option<Vec<bool>>> = vec![None; self.lists.len()];
        for r in rows {
            let Some((v, holds)) = self.alone(r) else {
                continue;
            };
            let Some(v) = v else {
                if !holds(0) {
                    return None;
                }
                continue;
            };
            let n = self.lists[v as usize].len();
            let keep = keep[v as usize].get_or_insert_with(|| vec![true; n]);
            keep.iter_mut()
                .enumerate()
                .for_each(|(p, k)| *k &= holds(p));
        }
        let mut cut = false;
        for ((xs, seats), keep) in self.lists.iter_mut().zip(&mut self.seats).zip(keep) {
            if let Some(keep) = keep.filter(|k| k.contains(&false)) {
                for list in [&mut *xs, seats] {
                    let mut k = keep.iter();
                    list.retain(|_| *k.next().unwrap());
                }
                cut = true;
                if xs.is_empty() {
                    return None;
                }
            }
        }
        Some(cut)
    }

    /// A condition that at most one unknown decides: which, and where it
    /// holds.
    fn alone(
        &self,
        r: &(Id, &'static str, Id),
    ) -> Option<(Option<u32>, impl Fn(usize) -> bool + '_)> {
        let ((a, c), op, (b, d)) = (self.place[r.0], r.1, self.place[r.2]);
        let (a, b) = (&self.values[a], &self.values[b]);
        let v = match (a, b) {
            (Value::Known(_), Value::Known(_)) => None,
            (Value::One(v, _), Value::Known(_)) | (Value::Known(_), Value::One(v, _)) => Some(*v),
            (Value::One(v, _), Value::One(u, _)) if u == v => Some(*v),
            _ => return None,
        };
        let at = move |v: &Value, p: usize, k: i64| match v {
            Value::One(_, xs) => i128::from(xs[p]) * i128::from(k),
            v => i128::from(ends(v).0) * i128::from(k),
        };
        Some((v, move |p| compare(op, &at(a, p, d), &at(b, p, c))))
    }

    fn sum(&self, of: &[(i64, Id)]) -> Option<Sum> {
        let mut out = Sum::default();
        let mut open: BTreeMap<Id, i64> = BTreeMap::new();
        let push = |open: &mut BTreeMap<Id, i64>, i: Id, k: i64| {
            let c = open.entry(i).or_default();
            *c = c.checked_add(k).filter(|&c| small(c))?;
            Some(())
        };
        for &(k, i) in of {
            push(&mut open, i, k)?;
        }
        while let Some((i, k)) = open.pop_last() {
            if k == 0 {
                continue;
            }
            let known = |j: Id| match self.values[j] {
                Value::Known(n) => Some(n),
                _ => None,
            };
            let reads = match &self.values[i] {
                Value::Known(n) => {
                    out.base = out.base.checked_add(n.checked_mul(k)?)?;
                    continue;
                }
                Value::One(v, xs) => self.reads(*v, xs),
                Value::Many(..) => None,
            };
            if let Some(reads) = reads {
                reads
                    .into_iter()
                    .try_for_each(|(v, xs)| out.read(v, &xs, k))?;
                continue;
            }
            match self.parts[i] {
                Part::Binary('+', a, b) => {
                    push(&mut open, a, k)?;
                    push(&mut open, b, k)?;
                }
                Part::Binary('-', a, b) => {
                    push(&mut open, a, k)?;
                    push(&mut open, b, -k)?;
                }
                Part::Binary('*', a, b) => match (known(a), known(b)) {
                    (Some(n), _) => push(&mut open, b, k.checked_mul(n)?)?,
                    (_, Some(n)) => push(&mut open, a, k.checked_mul(n)?)?,
                    _ => out.rest.push((k, i)),
                },
                _ => out.rest.push((k, i)),
            }
        }
        Some(out)
    }

    /// The steps that compute a sum of nodes, last the sum itself.
    fn steps(&self, of: &[(i64, Id)]) -> Option<Vec<Step>> {
        enum Def {
            Sum(Sum),
            Op,
        }
        let top = self.sum(of)?;
        let mut open: BTreeMap<Id, ()> = top.rest.iter().map(|r| (r.1, ())).collect();
        let mut defs: BTreeMap<Id, Def> = BTreeMap::new();
        let deep = |i: Id| match &self.values[i] {
            Value::Known(_) => false,
            Value::One(v, xs) => self.reads(*v, xs).is_none(),
            Value::Many(..) => true,
        };
        while let Some((i, ())) = open.pop_last() {
            let known = |j: Id| matches!(self.values[j], Value::Known(_));
            let def = match self.parts[i] {
                Part::Binary('+' | '-', ..) => Def::Sum(self.sum(&[(1, i)])?),
                Part::Binary('*', a, b) if known(a) || known(b) => Def::Sum(self.sum(&[(1, i)])?),
                _ => Def::Op,
            };
            match &def {
                Def::Sum(s) => open.extend(s.rest.iter().map(|r| (r.1, ()))),
                Def::Op => {
                    let mut need = |i: Id| open.extend(deep(i).then_some((i, ())));
                    match &self.parts[i] {
                        Part::Var(_) | Part::Num(_) => {}
                        Part::Power(a, _) => need(*a),
                        Part::Binary(_, a, b) => [*a, *b].into_iter().for_each(need),
                        Part::Look(args, _) | Part::Det(args) => {
                            args.iter().copied().for_each(need)
                        }
                    }
                }
            }
            defs.insert(i, def);
        }
        let mut out = vec![];
        let mut at: HashMap<Id, u32> = HashMap::new();
        for (i, def) in defs {
            let step = match def {
                Def::Sum(s) => sum_step(s, &at, &mut out)?,
                Def::Op => {
                    let mut arg = |j: Id| {
                        if let Some(&s) = at.get(&j) {
                            return s;
                        }
                        let reads = match &self.values[j] {
                            Value::Known(n) => {
                                out.push(Step::Sum(*n, vec![]));
                                vec![]
                            }
                            Value::One(v, xs) => self.reads(*v, xs).unwrap(),
                            Value::Many(..) => unreachable!(),
                        };
                        let digits = reads.len() as u32;
                        out.extend(reads.into_iter().map(|(v, xs)| Step::Read(v, xs.into())));
                        if digits > 1 {
                            let last = out.len() as u32;
                            out.push(Step::Sum(0, vec![(1, last - 2), (1, last - 1)]));
                        }
                        at.insert(j, out.len() as u32 - 1);
                        out.len() as u32 - 1
                    };
                    match &self.parts[i] {
                        Part::Var(v) => self.long(*v, &mut out),
                        Part::Num(n) => Step::Sum(*n, vec![]),
                        Part::Power(a, k) => Step::Power(arg(*a), *k),
                        Part::Look(args, look) => {
                            Step::Look(args.iter().map(|&a| arg(a)).collect(), look.clone())
                        }
                        Part::Det(ids) => Step::Det(ids.iter().map(|&a| arg(a)).collect()),
                        Part::Binary(op, a, b) => {
                            let (a, b) = (arg(*a), arg(*b));
                            match op {
                                '*' => Step::Times(a, b),
                                '>' => Step::Most(a, b),
                                '<' => Step::Fewest(a, b),
                                '%' => Step::Rest(a, b),
                                _ => return None,
                            }
                        }
                    }
                }
            };
            out.push(step);
            at.insert(i, out.len() as u32 - 1);
        }
        let last = sum_step(top, &at, &mut out)?;
        out.push(last);
        Some(out)
    }

    fn form(&self, (a, op, b): (Id, &'static str, Id)) -> Option<Form> {
        let ((a, c), (b, d)) = (self.place[a], self.place[b]);
        let g = c.gcd(&d);
        let (op, rhs, k) = match op {
            "=" => (Op::Equal, 0, 1),
            "!=" => (Op::Differ, 0, 1),
            "<=" => (Op::AtMost, 0, 1),
            "<" => (Op::AtMost, -1, 1),
            ">=" => (Op::AtMost, 0, -1),
            ">" => (Op::AtMost, -1, -1),
            _ => return None,
        };
        Some(Form::new(
            op,
            rhs,
            self.steps(&[(k * (d / g), a), (-k * (c / g), b)])?,
        ))
    }

    /// Does the condition hold for every value that is left?
    fn settled(&self, r: &(Id, &'static str, Id)) -> bool {
        self.alone(r)
            .is_some_and(|(v, holds)| (0..v.map_or(1, |v| self.lists[v as usize].len())).all(holds))
    }

    fn question(&self, rows: &[(Id, &'static str, Id)], event: bool) -> Option<Question> {
        let mut q = self.choice()?;
        for &r in rows.iter().filter(|r| !self.settled(r)) {
            q.forms.push(self.form(r)?);
        }
        if !self.graph.distinct.is_empty() {
            let all = self.common(&self.graph.distinct)?;
            let steps = self.graph.distinct.iter().map(|&i| {
                let (a, d) = self.place[i];
                self.steps(&[(all / d, a)])
            });
            q.distinct.push(steps.collect::<Option<_>>()?);
        }
        self.links(&mut q, event)?;
        Some(q)
    }

    /// Every choice of positions, whatever the conditions say.
    fn choice(&self) -> Option<Question> {
        let mut q = Question::default();
        // The place of an unknown in its list, or the difference of two.
        let seats = |of: &[(usize, i64)]| {
            let mut sum = Sum::default();
            for &(v, k) in of {
                for (u, xs) in self.reads(v as u32, &self.seats[v])? {
                    sum.read(u, &xs, k)?;
                }
            }
            let mut steps = vec![];
            let last = sum_step(sum, &HashMap::new(), &mut steps)?;
            steps.push(last);
            Some(steps)
        };
        for d in &self.graph.drawn {
            if d.ordered {
                for w in d.axes.windows(2) {
                    q.forms
                        .push(Form::new(Op::AtMost, -1, seats(&[(w[0], 1), (w[1], -1)])?));
                }
            } else {
                let places = d.axes.iter().map(|&v| seats(&[(v, 1)]));
                q.distinct.push(places.collect::<Option<_>>()?);
            }
        }
        for (xs, &low) in self.lists.iter().zip(&self.first) {
            if xs.len() <= WIDE {
                q.sizes.push(xs.len());
                continue;
            }
            let blocks = xs.len().div_ceil(DIGIT);
            q.sizes.extend([DIGIT, blocks]);
            let steps = vec![
                Step::Read(low, (0..BASE).collect()),
                Step::Read(low + 1, (0..blocks as i64).map(|i| i * BASE).collect()),
                Step::Sum(0, vec![(1, 0), (1, 1)]),
            ];
            q.forms
                .push(Form::new(Op::AtMost, xs.len() as i64 - 1, steps));
        }
        Some(q)
    }

    /// Products over the unknowns of the search. None: a list is too long.
    fn factors(&self, terms: &BTreeMap<Factors, Q>) -> Option<Vec<(Q, Vec<Factor>)>> {
        let mut out = vec![];
        for (of, k) in terms {
            let (mut k, mut factors) = (k.clone(), vec![]);
            for (&i, &p) in of {
                let (at, by) = self.place[i];
                k /= Q::from_integer(by.into()).pow(p as i32);
                match &self.values[at] {
                    Value::Known(n) => k *= Q::from_integer((*n).into()).pow(p as i32),
                    Value::One(v, xs) => match &self.reads(*v, xs)?[..] {
                        [(v, xs)] => factors.push((*v, xs[..].into(), p)),
                        _ => return None,
                    },
                    Value::Many(..) => return None,
                }
            }
            if !k.is_zero() {
                out.push((k, factors));
            }
        }
        Some(out)
    }

    /// How many choices there are and what the target adds up to. It can be
    /// one number of the search or a sum of products. Both ways take turns
    /// if either can be the shorter one.
    fn added(
        &self,
        q: &mut Question,
        apart: Option<&(BTreeMap<Factors, Q>, bool)>,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<(Q, Q)>> {
        let (target, by) = self.place[self.graph.target];
        let mut terms = apart.and_then(|a| self.factors(&a.0));
        let steps = || self.steps(&[(1, target)]);
        let steps = Some(target).filter(|&t| t != LARGE.0).and_then(|_| steps());
        let mut whole = steps.map(|s| q.target = s).is_some();
        if whole {
            terms = terms.filter(|_| apart.is_some_and(|a| a.1));
            whole = terms.as_ref().is_none_or(|t| t.len() > 1);
        }
        if let Some(replay) = usage.replay.as_mut() {
            let apart = match replay.take() {
                Ok(crate::goal::FiniteStep::Added { apart }) => apart,
                Ok(_) => return Some(Err("invalid finite replay plan".into())),
                Err(e) => return Some(Err(e)),
            };
            return if apart {
                let Some(terms) = terms.as_deref() else {
                    return Some(Err("invalid finite replay plan".into()));
                };
                self.apart(q, terms, left, usage)
            } else {
                if !whole {
                    return Some(Err("invalid finite replay plan".into()));
                }
                q.total(left, usage)
                    .map(|t| t.map(|t| (Q::from_integer(t.0.into()), Q::new(t.1, by.into()))))
            };
        }
        let mut turn = TURN;
        loop {
            for way in [true, false] {
                let ready = if way { whole } else { terms.is_some() };
                if !ready {
                    continue;
                }
                let both = whole && terms.is_some();
                let mut own = if both { turn.min(*left) } else { *left };
                *left -= own;
                let mark = usage.record.as_ref().map(Vec::len);
                let found = match &terms {
                    Some(terms) if !way => self.apart(q, terms, &mut own, usage),
                    _ => (q.total(&mut own, usage))
                        .map(|t| t.map(|t| (Q::from_integer(t.0.into()), Q::new(t.1, by.into())))),
                };
                *left += own;
                match found {
                    Some(Ok(v)) => {
                        if let (Some(steps), Some(mark)) = (&mut usage.record, mark) {
                            steps.insert(mark, crate::goal::FiniteStep::Added { apart: !way });
                        }
                        return Some(Ok(v));
                    }
                    Some(Err(e)) if both && e == EXHAUSTED && *left > 0 => {
                        if let (Some(steps), Some(mark)) = (&mut usage.record, mark) {
                            steps.truncate(mark);
                        }
                    }
                    None | Some(Err(_)) if both => {
                        if let (Some(steps), Some(mark)) = (&mut usage.record, mark) {
                            steps.truncate(mark);
                        }
                        // The other way goes on alone.
                        whole &= !way;
                        terms = terms.filter(|_| way);
                    }
                    found => {
                        if let (Some(steps), Some(mark)) = (&mut usage.record, mark) {
                            steps.truncate(mark);
                        }
                        return found;
                    }
                }
            }
            turn *= 4;
        }
    }
    /// Scaled positive integer weights per variable (arbitrary precision `Int`,
    /// clearing denominators and dividing out the common numerator factor).
    fn scaled_weights_big(&self) -> Vec<Option<Vec<Int>>> {
        let mut out = Vec::with_capacity(self.graph.weights.len());
        for w in &self.graph.weights {
            let Some(ws) = w else {
                out.push(None);
                continue;
            };
            let lcm = ws.iter().fold(Int::one(), |acc, q| acc.lcm(q.denom()));
            let ints: Vec<Int> = ws
                .iter()
                .map(|q| (q * Q::from_integer(lcm.clone())).to_integer())
                .collect();
            let g = ints.iter().fold(Int::zero(), |acc, x| acc.gcd(x));
            out.push(Some(ints.into_iter().map(|x| x / &g).collect()));
        }
        out
    }

    /// Arbitrary-precision weight factors for surviving weighted variables.
    fn weight_factors_big(&self, scaled: &[Option<Vec<Int>>]) -> Option<Vec<(u32, Vec<Int>)>> {
        let mut factors = vec![];
        for (v, ws) in scaled.iter().enumerate() {
            let Some(ws) = ws else {
                continue;
            };
            if self.lists[v].len() > WIDE {
                return None;
            }
            let own: Vec<Int> = self.seats[v]
                .iter()
                .map(|&s| ws[s as usize].clone())
                .collect();
            factors.push((self.first[v], own));
        }
        Some(factors)
    }

    /// Merge arbitrary-precision variable weight factors into a term's product factors.
    fn merge_weights_big(w_factors: &[(u32, Vec<Int>)], term: &[Factor]) -> Vec<(u32, Vec<Int>)> {
        let mut by_var: BTreeMap<u32, Vec<Int>> = BTreeMap::new();
        for (v, xs) in w_factors {
            by_var.insert(*v, xs.clone());
        }
        for (v, xs, p) in term {
            let pows: Vec<Int> = xs.iter().map(|&x| Int::from(x).pow(*p)).collect();
            if let Some(w_xs) = by_var.get_mut(v) {
                for (w, x) in w_xs.iter_mut().zip(pows) {
                    *w *= x;
                }
            } else {
                by_var.insert(*v, pows);
            }
        }
        by_var.into_iter().collect()
    }

    /// Weighted expectation for factored or general targets (supports arbitrary-precision
    /// weights via `q.products_big`, avoiding exponential `Graph::listed` fallback).
    fn weighted_expectation(
        &self,
        q: &mut Question,
        apart: Option<&(BTreeMap<Factors, Q>, bool)>,
        w_big: &[(u32, Vec<Int>)],
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Option<Q>>> {
        // Fast path: factored product sum using arbitrary-precision q.products_big.
        if let Some(terms) = apart.and_then(|a| self.factors(&a.0)) {
            let mut lists = Vec::with_capacity(1 + terms.len());
            lists.push(w_big.to_vec());
            for (_, fs) in &terms {
                lists.push(Self::merge_weights_big(w_big, fs));
            }
            return Some(q.products_big(&lists, left, usage)?.map(|sums| {
                let mut it = sums.into_iter().map(Q::from_integer);
                let denom = it.next().unwrap();
                if denom.is_zero() {
                    return None;
                }
                let numer: Q = it.zip(&terms).map(|(s, t)| s * &t.0).sum();
                Some(numer / denom)
            }));
        }
        // General path: only couple weighted variables that fit i64 and are actually
        // needed (drop completely unconstrained variables not touching the target,
        // whose positive total weight cancels identically from numerator and denominator).
        let (target, by) = self.place[self.graph.target];
        if target == LARGE.0 {
            return None;
        }
        let steps_base = self.steps(&[(1, target)])?;
        let mut active_vars: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
        for step in &steps_base {
            if let Step::Read(v, _) = step {
                active_vars.insert(*v);
            }
        }
        for f in &q.forms {
            for step in &f.steps {
                if let Step::Read(v, _) = step {
                    active_vars.insert(*v);
                }
            }
        }
        for g in &q.distinct {
            for expr in g {
                for step in expr {
                    if let Step::Read(v, _) = step {
                        active_vars.insert(*v);
                    }
                }
            }
        }
        for l in &q.links {
            for link in &l.pairs {
                active_vars.insert(link.by);
            }
        }
        let active_w: Vec<&(u32, Vec<Int>)> = w_big
            .iter()
            .filter(|(v, _)| active_vars.contains(v))
            .collect();
        let (lo, hi) = ends(&self.values[target]);
        let mut mag = lo.unsigned_abs().max(hi.unsigned_abs()) as i128;
        let mut small_w: Vec<(u32, List)> = Vec::with_capacity(active_w.len());
        for (v, w_xs) in &active_w {
            let mut list = Vec::with_capacity(w_xs.len());
            let mut max_w = 1i64;
            for x in w_xs {
                let x64 = num_traits::ToPrimitive::to_i64(x)?;
                if !small(x64) {
                    return None;
                }
                max_w = max_w.max(x64);
                list.push(x64);
            }
            mag = mag.checked_mul(max_w as i128)?;
            if !i64::try_from(mag).is_ok_and(small) {
                return None;
            }
            small_w.push((*v, list.into()));
        }
        let mut steps = steps_base;
        for (v, w_xs) in small_w {
            let last = (steps.len() - 1) as u32;
            let w_id = steps.len() as u32;
            steps.push(Step::Read(v, w_xs));
            steps.push(Step::Times(last, w_id));
        }
        let mut q_num = q.clone();
        q_num.target = steps;
        let active_w_owned: Vec<(u32, Vec<Int>)> = active_w.into_iter().cloned().collect();
        let denom = match q.products_big(&[active_w_owned], left, usage)? {
            Ok(mut v) => v.pop().unwrap(),
            Err(e) => return Some(Err(e)),
        };
        if denom.is_zero() {
            return Some(Ok(None));
        }
        let numer = match q_num.total(left, usage)? {
            Ok(v) => v.1,
            Err(e) => return Some(Err(e)),
        };
        Some(Ok(Some(Q::new(numer, denom * Int::from(by)))))
    }

    fn apart(
        &self,
        q: &Question,
        terms: &[(Q, Vec<Factor>)],
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<(Q, Q)>> {
        // Without a factor each choice counts once.
        let mut lists = vec![vec![]];
        lists.extend(terms.iter().map(|t| t.1.clone()));
        Some(q.products(&lists, left, usage)?.map(|sums| {
            let mut sums = sums.into_iter().map(Q::from_integer);
            let count = sums.next().unwrap();
            let sum = sums.zip(terms).map(|(s, t)| s * &t.0).sum();
            (count, sum)
        }))
    }

    fn links(&self, q: &mut Question, event: bool) -> Option<()> {
        let mut known: HashMap<Id, u32> = HashMap::new();
        for p in self.graph.paths.iter().filter(|p| event || !p.event) {
            let mut l = Links {
                joined: p.joined,
                directed: p.directed,
                needed: p.needed.clone(),
                pairs: vec![],
                fixed: vec![],
            };
            for &(a, b, when) in &p.pairs {
                let node = when.map(|i| self.place[i].0);
                let (by, yes) = match node.map(|i| (i, &self.values[i])) {
                    None => {
                        l.fixed.push((a, b));
                        continue;
                    }
                    Some((_, Value::Known(x))) => {
                        if *x != 0 {
                            l.fixed.push((a, b));
                        }
                        continue;
                    }
                    Some((_, Value::One(v, xs))) if xs.len() <= WIDE => {
                        let bit = |(i, x): (usize, &i64)| u128::from(*x != 0) << i;
                        let v = self.first[*v as usize];
                        (v, xs.iter().enumerate().map(bit).sum())
                    }
                    // One more unknown says whether the condition holds.
                    Some((i, _)) => match known.get(&i) {
                        Some(v) => (*v, 2),
                        None => {
                            let mut steps = self.steps(&[(1, i)])?;
                            let (last, v) = (steps.len() as u32 - 1, q.sizes.len() as u32);
                            steps.push(Step::Read(v, [0, -1][..].into()));
                            steps.push(Step::Sum(0, vec![(1, last), (1, last + 1)]));
                            q.forms.push(Form::new(Op::Equal, 0, steps));
                            q.sizes.push(2);
                            q.helpers += 1;
                            known.insert(i, v);
                            (v, 2)
                        }
                    },
                };
                l.pairs.push(Link { a, b, by, yes });
            }
            q.links.push(l);
        }
        Some(())
    }
}

impl Sum {
    fn read(&mut self, v: u32, xs: &[i64], k: i64) -> Option<()> {
        let list = self.reads.entry(v).or_insert_with(|| vec![0; xs.len()]);
        for (a, x) in list.iter_mut().zip(xs) {
            *a = a.checked_add(x.checked_mul(k)?)?;
        }
        Some(())
    }
}

fn sum_step(s: Sum, at: &HashMap<Id, u32>, out: &mut Vec<Step>) -> Option<Step> {
    let mut terms = vec![];
    for (v, xs) in s.reads {
        if !xs.iter().all(|&x| small(x)) {
            return None;
        }
        out.push(Step::Read(v, List::from(xs)));
        terms.push((1, out.len() as u32 - 1));
    }
    terms.extend(s.rest.iter().map(|(k, i)| (*k, at[i])));
    small(s.base).then_some(Step::Sum(s.base, terms))
}

fn scaled_cost(answer: &Answer, sign: i64, by: i64) -> Option<i64> {
    let text = match answer {
        Answer::Value { value } | Answer::Extremum { value, .. } => value,
        _ => return None,
    };
    let q: Q = text.parse().ok()?;
    let scaled = q * Int::from(by);
    if !scaled.is_integer() {
        return None;
    }
    i64::try_from(scaled.to_integer()).ok()?.checked_mul(sign)
}

impl Graph {
    /// Answer a question about finite lists.
    pub(super) fn choices(
        &self,
        p: &Problem,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<Answer> {
        *left = left.checked_sub(1).ok_or("budget exhausted")?;
        let mark = usage.record.as_ref().map(Vec::len);
        match self.chosen(p, left, usage) {
            Some(result) => result,
            None => {
                if let (Some(steps), Some(mark)) = (&mut usage.record, mark) {
                    steps.truncate(mark);
                }
                if let Some(result) = self.chosen_big(p, left, usage) {
                    return result;
                }
                if let (Some(steps), Some(mark)) = (&mut usage.record, mark) {
                    steps.truncate(mark);
                }
                if usage.replay.is_some() {
                    return Err("invalid finite replay plan".into());
                }
                self.listed(p, left)
            }
        }
    }

    /// Arbitrary-precision fallback for `minimum`, `maximum`, `minimizer`,
    /// `maximizer`, and `find` when objective weights exceed `BOUND` (`2^52`).
    fn chosen_big(
        &self,
        p: &Problem,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Answer>> {
        if !matches!(self.measure, None | Some(Measure::Same))
            || !matches!(
                p.task,
                Goal::Minimum | Goal::Maximum | Goal::Measure | Goal::Determine
            )
        {
            return None;
        }
        let (terms_map, _) = self.products()?;
        let idle = self.idle(&terms_map);
        let mut r = match Reader::new(self, &idle, left) {
            Ok(r) => r?,
            Err(e) => return Some(Err(e)),
        };
        for (hole, reason) in &r.holes {
            let mut q = r.choice()?;
            q.forms
                .push(Form::new(Op::AtMost, -1, r.steps(&[(-1, *hole)])?));
            match q.count(left, usage)? {
                Ok(n) if n.is_zero() => {}
                Ok(_) => return Some(Err(reason.clone())),
                Err(e) => return Some(Err(e)),
            }
        }
        let none = |g: &Self| {
            if g.witness {
                Ok(Answer::Empty)
            } else {
                Err(EMPTY.into())
            }
        };
        match r.shorten(&self.rows, left)? {
            Ok(true) => {}
            Ok(false) => return Some(none(self)),
            Err(e) => return Some(Err(e)),
        }
        let q = r.question(&self.rows, false)?;
        let factored = r.factors(&terms_map)?;
        let denom = factored
            .iter()
            .fold(Int::one(), |acc, (c, _)| acc.lcm(c.denom()));
        let build_terms = |sign: i64| -> (Vec<BigTerm>, Int) {
            let mut big_terms = Vec::new();
            let mut base = Int::zero();
            let s = Int::from(sign);
            for (c, fs) in &factored {
                let w = &s * c.numer() * (&denom / c.denom());
                if fs.is_empty() {
                    base += w;
                } else {
                    big_terms.push((w, fs.clone()));
                }
            }
            (big_terms, base)
        };
        if let Some(Measure::Same) = self.measure {
            let mut ends = vec![];
            for sign in [1, -1] {
                let (big_terms, base) = build_terms(sign);
                match q.least_big(&big_terms, base, left, usage)? {
                    Ok(c) => match c.0 {
                        Some(v) => ends.push(Int::from(sign) * v),
                        None => return Some(none(self)),
                    },
                    Err(e) => return Some(Err(e)),
                }
            }
            return Some(if ends[0] == ends[1] {
                Ok(Answer::Value {
                    value: Q::new(ends[0].clone(), denom).to_string(),
                })
            } else {
                Err("quantity varies".into())
            });
        }
        let sign = if p.task == Goal::Maximum { -1 } else { 1 };
        let (big_terms, base) = build_terms(sign);
        if self.witness {
            if let Some(replay) = &usage.replay {
                return Some(match replay.answer().clone() {
                    Answer::Empty => match q.least_big(&big_terms, base, left, usage)? {
                        Err(e) => Err(e),
                        Ok(c) if c.0.is_none() => none(self),
                        Ok(_) => Err("answer does not follow".into()),
                    },
                    ans @ Answer::Extremum { identity: None, .. } => {
                        let Answer::Extremum { ref value, .. } = ans else {
                            unreachable!()
                        };
                        let Ok(claimed_q) = value.parse::<Q>() else {
                            return Some(Err("invalid finite replay plan".into()));
                        };
                        let scaled = claimed_q * Q::from_integer(denom.clone());
                        if !scaled.is_integer() {
                            return Some(Err("invalid finite replay plan".into()));
                        }
                        let expected = Int::from(sign) * scaled.to_integer();
                        match q.least_big(&big_terms, base, left, usage)? {
                            Err(e) => Err(e),
                            Ok(c) if c.0.as_ref() == Some(&expected) => Ok(ans),
                            Ok(_) => Err("answer does not follow".into()),
                        }
                    }
                    _ => Err("invalid finite replay plan".into()),
                });
            }
            return Some(match q.best_big(&big_terms, base, left, usage)? {
                Err(e) => Err(e),
                Ok(None) => none(self),
                Ok(Some((v, at))) => {
                    let place = |xs: &[i64], low: usize| match xs.len() > WIDE {
                        true => at[low] + DIGIT * at[low + 1],
                        false => at[low],
                    };
                    let x: Vec<i128> = (r.lists.iter().zip(&r.first))
                        .map(|(xs, &low)| xs[place(xs, low as usize)].into())
                        .collect();
                    let best = Q::new(Int::from(sign) * v, denom);
                    Ok(assignment(p, best.to_string(), &x, None))
                }
            });
        }
        Some(match q.least_big(&big_terms, base, left, usage)? {
            Err(e) => Err(e),
            Ok(c) => match c.0 {
                None => none(self),
                Some(v) => Ok(Answer::Value {
                    value: Q::new(Int::from(sign) * v, denom).to_string(),
                }),
            },
        })
    }

    /// None: some number is too large.
    fn chosen(
        &self,
        p: &Problem,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Answer>> {
        let apart = match self.measure {
            Some(Measure::Sum | Measure::Expectation) => self.products(),
            _ => None,
        };
        let apart = apart.filter(|_| may(Rule::Products));
        let idle = apart.as_ref().map(|a| self.idle(&a.0));
        let mut r = match Reader::new(self, &idle.unwrap_or_default(), left) {
            Ok(r) => r?,
            Err(e) => return Some(Err(e)),
        };
        // A function has to have a value whatever the conditions leave out.
        for (hole, reason) in &r.holes {
            let mut q = r.choice()?;
            q.forms
                .push(Form::new(Op::AtMost, -1, r.steps(&[(-1, *hole)])?));
            match q.count(left, usage)? {
                Ok(n) if n.is_zero() => {}
                Ok(_) => return Some(Err(reason.clone())),
                Err(e) => return Some(Err(e)),
            }
        }
        let given = match self.measure {
            Some(Measure::Probability(k)) => &self.rows[..k],
            _ => &self.rows[..],
        };
        let none = |g: &Self| {
            if p.task == Goal::Count {
                let count = "0".into();
                Ok(Answer::Count { count })
            } else if g.witness {
                Ok(Answer::Empty)
            } else if matches!(g.measure, Some(Measure::Sum)) {
                Ok(Answer::Value { value: "0".into() })
            } else {
                Err(EMPTY.into())
            }
        };
        match r.shorten(given, left)? {
            Ok(true) => {}
            Ok(false) => return Some(none(self)),
            Err(e) => return Some(Err(e)),
        }
        let mut q = r.question(given, false)?;
        if p.task == Goal::Count {
            let count = if self.alike.is_empty() {
                q.count(left, usage)?
            } else if r.lists.iter().any(|xs| xs.len() > WIDE) {
                return None;
            } else {
                self.alike.count(&q, &r.seats, left, usage)?
            };
            return Some(count.map(|n| Answer::Count {
                count: n.to_string(),
            }));
        }
        let (target, by) = match self.measure {
            Some(Measure::Probability(_)) => (0, 1),
            _ => r.place[self.target],
        };
        let value = |v: Q| {
            let value = (v / Int::from(by)).to_string();
            Ok(Answer::Value { value })
        };
        if let Some(Measure::Probability(_)) = self.measure {
            if self.has_weights() {
                let scaled = r.scaled_weights_big();
                let w_given = r.weight_factors_big(&scaled)?;
                let all = match q.products_big(&[w_given], left, usage)? {
                    Ok(mut v) => v.pop().unwrap(),
                    Err(e) => return Some(Err(e)),
                };
                if all.is_zero() {
                    return Some(none(self));
                }
                let some = match r.shorten(&self.rows, left)? {
                    Ok(true) => {
                        let w_event = r.weight_factors_big(&scaled)?;
                        let qe = r.question(&self.rows, true)?;
                        match qe.products_big(&[w_event], left, usage)? {
                            Ok(mut v) => Ok(v.pop().unwrap()),
                            Err(e) => Err(e),
                        }
                    }
                    Ok(false) => Ok(Int::zero()),
                    Err(e) => Err(e),
                };
                return Some(some.map(|s| Answer::Value {
                    value: Q::new(s, all).to_string(),
                }));
            }
            let all = match q.count(left, usage)? {
                Ok(n) if n == Default::default() => return Some(none(self)),
                Ok(n) => n,
                Err(e) => return Some(Err(e)),
            };
            let some = match r.shorten(&self.rows, left)? {
                Ok(true) => r.question(&self.rows, true)?.count(left, usage)?,
                Ok(false) => Ok(Default::default()),
                Err(e) => Err(e),
            };
            let some = match some {
                Ok(n) => n,
                Err(e) => return Some(Err(e)),
            };
            return Some(value(Q::new(some.into(), all.into())));
        }
        if let Some(Measure::Same) = self.measure {
            let mut ends = vec![];
            for sign in [1, -1] {
                q.target = r.steps(&[(sign, target)])?;
                let found = if let Some(replay) = &usage.replay {
                    if !matches!(replay.answer(), Answer::Value { .. }) {
                        return Some(Err("invalid finite replay plan".into()));
                    }
                    let Some(expected) = scaled_cost(replay.answer(), sign, by) else {
                        return Some(Err("invalid finite replay plan".into()));
                    };
                    q.least_capped(Some(expected), left, usage)?
                } else {
                    q.least(left, usage)?
                };
                match found.map(|c| c.0) {
                    Ok(Some(v)) => ends.push(sign * v),
                    Ok(None) => return Some(none(self)),
                    Err(e) => {
                        usage.proved = None;
                        return Some(Err(e));
                    }
                }
            }
            return Some(match ends[0] == ends[1] {
                true => value(Q::from_integer(ends[0].into())),
                false => Err("quantity varies".into()),
            });
        }
        if self.measure.is_some() {
            let known = |v: Q| {
                Ok(Answer::Value {
                    value: v.to_string(),
                })
            };
            if self.has_weights() {
                let scaled = r.scaled_weights_big();
                let w_factors = r.weight_factors_big(&scaled)?;
                return Some(
                    match r.weighted_expectation(&mut q, apart.as_ref(), &w_factors, left, usage)? {
                        Err(e) => Err(e),
                        Ok(None) => none(self),
                        Ok(Some(v)) => known(v),
                    },
                );
            }
            return Some(match r.added(&mut q, apart.as_ref(), left, usage)? {
                Err(e) => Err(e),
                Ok((_, sum)) if matches!(self.measure, Some(Measure::Sum)) => known(sum),
                Ok((count, _)) if count.is_zero() => none(self),
                Ok((count, sum)) => known(sum / count),
            });
        }
        let sign = if p.task == Goal::Maximum { -1 } else { 1 };
        q.target = r.steps(&[(sign, target)])?;
        // The search only knows how to make a whole number small.
        let stopped = |e, usage: &mut ResourceUsage| {
            usage.proved = usage.proved.take().map(|(side, v)| match sign {
                1 => (side, v / Int::from(by)),
                _ => (crate::goal::BoundDirection::Upper, -v / Int::from(by)),
            });
            Err(e)
        };
        if self.witness {
            if let Some(replay) = &usage.replay {
                return Some(match replay.answer().clone() {
                    Answer::Empty => match q.least_capped(None, left, usage)? {
                        Err(e) => stopped(e, usage),
                        Ok(c) if c.0.is_none() => none(self),
                        Ok(_) => Err("answer does not follow".into()),
                    },
                    ans @ Answer::Extremum { identity: None, .. } => {
                        let Some(expected) = scaled_cost(&ans, sign, by) else {
                            return Some(Err("invalid finite replay plan".into()));
                        };
                        match q.no_better(expected, left, usage)? {
                            Err(e) => stopped(e, usage),
                            Ok(true) => Ok(ans),
                            Ok(false) => Err("answer does not follow".into()),
                        }
                    }
                    _ => Err("invalid finite replay plan".into()),
                });
            }
            return Some(match q.best(left, usage)? {
                Err(e) => stopped(e, usage),
                Ok(None) => none(self),
                Ok(Some((v, at))) => {
                    let place = |xs: &[i64], low: usize| match xs.len() > WIDE {
                        true => at[low] + DIGIT * at[low + 1],
                        false => at[low],
                    };
                    let x: Vec<i128> = (r.lists.iter().zip(&r.first))
                        .map(|(xs, &low)| xs[place(xs, low as usize)].into())
                        .collect();
                    let best = Q::new((sign * v).into(), by.into());
                    Ok(assignment(p, best.to_string(), &x, None))
                }
            });
        }
        let found = if let Some(replay) = &usage.replay {
            if !matches!(replay.answer(), Answer::Value { .. }) {
                return Some(Err("invalid finite replay plan".into()));
            }
            let Some(expected) = scaled_cost(replay.answer(), sign, by) else {
                return Some(Err("invalid finite replay plan".into()));
            };
            q.least_capped(Some(expected), left, usage)?
        } else {
            q.least(left, usage)?
        };
        Some(match found {
            Err(e) => stopped(e, usage),
            Ok(c) => match c.0 {
                None => none(self),
                Some(v) => value(Q::from_integer((sign * v).into())),
            },
        })
    }
}
