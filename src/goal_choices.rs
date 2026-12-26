//! Read a graph of expressions over finite lists as one question about
//! positions. Every way to ask about finitely many choices ends here.
use super::{assignment, Domain, Goal, Graph, Id, Measure, Node, Problem, OVERFLOW};
use crate::{
    goal::{
        parts::{Form, Link, Links, List, Op, Question, Step, BASE, BOUND},
        Answer, ResourceUsage,
    },
    Rational as Q, Result,
};
use std::collections::{BTreeMap, HashMap};

const EMPTY: &str = "empty conditioning space";
/// An unknown with more values than this is read as two digits.
const WIDE: usize = 128;
const DIGIT: usize = BASE as usize;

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
    /// Determinants written out as sums of products.
    nodes: Vec<Node>,
    place: Vec<Id>,
    lists: Vec<Vec<i64>>,
    /// The place in its declared list of every value that is left.
    seats: Vec<Vec<i64>>,
    values: Vec<Value>,
    /// The first unknown of the search for each unknown here. A second one
    /// follows for the high digit of a long list.
    first: Vec<u32>,
}

/// A sum of nodes, with everything that one unknown decides put together.
#[derive(Default)]
struct Sum {
    base: i64,
    reads: BTreeMap<u32, Vec<i64>>,
    rest: Vec<(i64, Id)>,
}

fn compute(node: &Node, a: i64, b: i64) -> Option<i64> {
    let v = match *node {
        Node::Power(_, k) => a.checked_pow(k),
        Node::Binary(op, ..) => match op {
            '+' => a.checked_add(b),
            '-' => a.checked_sub(b),
            '*' => a.checked_mul(b),
            '>' => Some(a.max(b)),
            '<' => Some(a.min(b)),
            // Only natural numbers have a remainder here.
            '%' if a >= 0 && b > 0 => Some(a % b),
            _ => None,
        },
        _ => None,
    };
    v.filter(|v| v.abs() < BOUND)
}

impl<'a> Reader<'a> {
    fn new(graph: &'a Graph) -> Option<Self> {
        let mut nodes = Vec::with_capacity(graph.nodes.len());
        let mut place = Vec::with_capacity(graph.nodes.len());
        for n in &graph.nodes {
            let id = match n {
                Node::Binary(op, a, b) => Node::Binary(*op, place[*a], place[*b]),
                Node::Power(a, k) => Node::Power(place[*a], *k),
                Node::Det(ids) => {
                    let ids: Vec<Id> = ids.iter().map(|&i| place[i]).collect();
                    place.push(expand(&ids, &mut nodes));
                    continue;
                }
                n => n.clone(),
            };
            nodes.push(id);
            place.push(nodes.len() - 1);
        }
        let lists = graph.domains.iter().map(|d| match d {
            Domain::Finite(xs) => Some(xs.iter().map(|&x| x.into()).collect()),
            _ => None,
        });
        let mut r = Self {
            graph,
            nodes,
            place,
            lists: lists.collect::<Option<_>>()?,
            seats: vec![],
            values: vec![],
            first: vec![],
        };
        r.seats = (r.lists.iter())
            .map(|xs| (0..xs.len() as i64).collect())
            .collect();
        r.evaluate()?;
        Some(r)
    }

    fn evaluate(&mut self) -> Option<()> {
        let mut out: Vec<Value> = Vec::with_capacity(self.nodes.len());
        let mut room = 1usize << 24;
        for n in &self.nodes {
            let v = match n {
                Node::Var(i) if self.lists[*i].len() == 1 => Value::Known(self.lists[*i][0]),
                Node::Var(i) => Value::One(*i as u32, self.lists[*i].clone()),
                Node::Num(n) => Value::Known(i64::try_from(*n).ok().filter(|n| n.abs() < BOUND)?),
                Node::Power(a, _) => self.combine(n, &out[*a], &Value::Known(0))?,
                Node::Binary(_, a, b) => self.combine(n, &out[*a], &out[*b])?,
                Node::Det(_) => return None,
            };
            if let Value::One(_, xs) = &v {
                room = room.checked_sub(xs.len())?;
            }
            out.push(v);
        }
        self.values = out;
        let mut next = 0;
        self.first = (self.lists.iter())
            .map(|xs| {
                next += 1 + u32::from(xs.len() > WIDE);
                next - 1 - u32::from(xs.len() > WIDE)
            })
            .collect();
        Some(())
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

    fn combine(&self, n: &Node, a: &Value, b: &Value) -> Option<Value> {
        use Value::*;
        let one = |v: u32, xs: Option<Vec<i64>>| -> Option<Value> {
            let xs = xs?;
            Some(if xs.iter().all(|x| *x == xs[0]) {
                Known(xs[0])
            } else {
                One(v, xs)
            })
        };
        match (a, b) {
            (Known(a), Known(b)) => compute(n, *a, *b).map(Known),
            (One(v, xs), Known(b)) => one(*v, xs.iter().map(|&a| compute(n, a, *b)).collect()),
            (Known(a), One(v, ys)) => one(*v, ys.iter().map(|&b| compute(n, *a, b)).collect()),
            (One(v, xs), One(u, ys)) if v == u => one(
                *v,
                xs.iter().zip(ys).map(|(&a, &b)| compute(n, a, b)).collect(),
            ),
            _ => {
                let ends = |v: &Value| match v {
                    Known(x) => (*x, *x),
                    One(_, xs) => (*xs.iter().min().unwrap(), *xs.iter().max().unwrap()),
                    Many(lo, hi) => (*lo, *hi),
                };
                let ((a, b), (c, d)) = (ends(a), ends(b));
                let wide = |lo: i64, hi: i64| {
                    (lo.abs() < BOUND && hi.abs() < BOUND).then_some(Many(lo, hi))
                };
                match *n {
                    Node::Power(_, k) => {
                        let (x, y) = (a.checked_pow(k)?, b.checked_pow(k)?);
                        let lo = if k % 2 == 0 && a <= 0 && b >= 0 {
                            0
                        } else {
                            x.min(y)
                        };
                        wide(lo, x.max(y))
                    }
                    Node::Binary('+', ..) => wide(a + c, b + d),
                    Node::Binary('-', ..) => wide(a - d, b - c),
                    Node::Binary('*', ..) => {
                        let mut all = [0; 4];
                        for (o, (x, y)) in all.iter_mut().zip([(a, c), (a, d), (b, c), (b, d)]) {
                            *o = x.checked_mul(y)?;
                        }
                        wide(*all.iter().min()?, *all.iter().max()?)
                    }
                    Node::Binary('>', ..) => wide(a.max(c), b.max(d)),
                    Node::Binary('<', ..) => wide(a.min(c), b.min(d)),
                    Node::Binary('%', ..) if a >= 0 && c > 0 => wide(0, (d - 1).min(b)),
                    _ => None,
                }
            }
        }
    }

    /// Conditions on one unknown shorten its list, which can leave others
    /// with one unknown. False: nothing is left.
    fn shorten(&mut self, rows: &[(Id, &'static str, Id)]) -> Option<bool> {
        loop {
            match self.cut(rows) {
                Some(true) => self.evaluate()?,
                Some(false) => return Some(true),
                None => return Some(false),
            }
        }
    }
    fn cut(&mut self, rows: &[(Id, &'static str, Id)]) -> Option<bool> {
        let mut keep: Vec<Option<Vec<bool>>> = vec![None; self.lists.len()];
        for &(a, op, b) in rows {
            let (a, b) = (&self.values[self.place[a]], &self.values[self.place[b]]);
            let at = |v: &Value, p: usize| match v {
                Value::Known(x) => *x,
                Value::One(_, xs) => xs[p],
                Value::Many(..) => unreachable!(),
            };
            let v = match (a, b) {
                (Value::Known(a), Value::Known(b)) => {
                    if !holds(op, *a, *b) {
                        return None;
                    }
                    continue;
                }
                (Value::One(v, _), Value::Known(_)) | (Value::Known(_), Value::One(v, _)) => *v,
                (Value::One(v, _), Value::One(u, _)) if u == v => *v,
                _ => continue,
            } as usize;
            let n = self.lists[v].len();
            let keep = keep[v].get_or_insert_with(|| vec![true; n]);
            for (p, k) in keep.iter_mut().enumerate() {
                *k &= holds(op, at(a, p), at(b, p));
            }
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

    fn sum(&self, of: &[(i64, Id)]) -> Option<Sum> {
        let mut out = Sum::default();
        let mut open: BTreeMap<Id, i64> = BTreeMap::new();
        let push = |open: &mut BTreeMap<Id, i64>, i: Id, k: i64| {
            let c = open.entry(i).or_default();
            *c = c.checked_add(k).filter(|c| c.abs() < BOUND)?;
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
            match self.nodes[i] {
                Node::Binary('+', a, b) => {
                    push(&mut open, a, k)?;
                    push(&mut open, b, k)?;
                }
                Node::Binary('-', a, b) => {
                    push(&mut open, a, k)?;
                    push(&mut open, b, -k)?;
                }
                Node::Binary('*', a, b) => match (known(a), known(b)) {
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
            let def = match self.nodes[i] {
                Node::Binary('+' | '-', ..) => Def::Sum(self.sum(&[(1, i)])?),
                Node::Binary('*', a, b) if known(a) || known(b) => Def::Sum(self.sum(&[(1, i)])?),
                _ => Def::Op,
            };
            match &def {
                Def::Sum(s) => open.extend(s.rest.iter().map(|r| (r.1, ()))),
                Def::Op => match self.nodes[i] {
                    Node::Var(_) => {}
                    Node::Power(a, _) => open.extend(Some((a, ())).filter(|_| deep(a))),
                    Node::Binary(_, a, b) => {
                        let args = [a, b].into_iter().filter(|&i| deep(i));
                        open.extend(args.map(|i| (i, ())))
                    }
                    _ => return None,
                },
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
                    match self.nodes[i] {
                        Node::Var(v) => self.long(v, &mut out),
                        Node::Power(a, k) => Step::Power(arg(a), k),
                        Node::Binary(op, a, b) => {
                            let (a, b) = (arg(a), arg(b));
                            match op {
                                '*' => Step::Times(a, b),
                                '>' => Step::Most(a, b),
                                '<' => Step::Fewest(a, b),
                                '%' => Step::Rest(a, b),
                                _ => return None,
                            }
                        }
                        _ => return None,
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
        let (a, b) = (self.place[a], self.place[b]);
        let (op, rhs, k) = match op {
            "=" => (Op::Equal, 0, 1),
            "!=" => (Op::Differ, 0, 1),
            "<=" => (Op::AtMost, 0, 1),
            "<" => (Op::AtMost, -1, 1),
            ">=" => (Op::AtMost, 0, -1),
            ">" => (Op::AtMost, -1, -1),
            _ => return None,
        };
        Some(Form::new(op, rhs, self.steps(&[(k, a), (-k, b)])?))
    }

    /// Does the condition hold for every value that is left?
    fn settled(&self, &(a, op, b): &(Id, &'static str, Id)) -> bool {
        match (&self.values[self.place[a]], &self.values[self.place[b]]) {
            (Value::Known(a), Value::Known(b)) => holds(op, *a, *b),
            (Value::One(_, xs), Value::Known(b)) => xs.iter().all(|a| holds(op, *a, *b)),
            (Value::Known(a), Value::One(_, ys)) => ys.iter().all(|b| holds(op, *a, *b)),
            (Value::One(v, xs), Value::One(u, ys)) if v == u => {
                xs.iter().zip(ys).all(|(a, b)| holds(op, *a, *b))
            }
            _ => false,
        }
    }

    fn question(&self, rows: &[(Id, &'static str, Id)], event: bool) -> Option<Question> {
        let mut forms = rows
            .iter()
            .filter(|r| !self.settled(r))
            .map(|&r| self.form(r))
            .collect::<Option<Vec<_>>>()?;
        let mut distinct = vec![];
        if !self.graph.distinct.is_empty() {
            let steps = |&i: &Id| self.steps(&[(1, self.place[i])]);
            distinct.push(
                self.graph
                    .distinct
                    .iter()
                    .map(steps)
                    .collect::<Option<_>>()?,
            );
        }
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
                    forms.push(Form::new(Op::AtMost, -1, seats(&[(w[0], 1), (w[1], -1)])?));
                }
            } else {
                let places = d.axes.iter().map(|&v| seats(&[(v, 1)]));
                distinct.push(places.collect::<Option<_>>()?);
            }
        }
        let mut sizes = vec![];
        for (xs, &low) in self.lists.iter().zip(&self.first) {
            if xs.len() <= WIDE {
                sizes.push(xs.len());
                continue;
            }
            let blocks = xs.len().div_ceil(DIGIT);
            sizes.extend([DIGIT, blocks]);
            let steps = vec![
                Step::Read(low, (0..BASE).collect()),
                Step::Read(low + 1, (0..blocks as i64).map(|i| i * BASE).collect()),
                Step::Sum(0, vec![(1, 0), (1, 1)]),
            ];
            forms.push(Form::new(Op::AtMost, xs.len() as i64 - 1, steps));
        }
        let mut q = Question {
            sizes,
            forms,
            distinct,
            ..Question::default()
        };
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
                let node = when.map(|i| self.place[i]);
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
                            steps.push(Step::Read(v, [0, -1].into()));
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
        Some(q)
    }
}

fn holds(op: &str, a: i64, b: i64) -> bool {
    match op {
        "=" => a == b,
        "!=" => a != b,
        "<" => a < b,
        "<=" => a <= b,
        ">" => a > b,
        _ => a >= b,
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
        if xs.iter().any(|x| x.abs() >= BOUND) {
            return None;
        }
        out.push(Step::Read(v, List::from(xs)));
        terms.push((1, out.len() as u32 - 1));
    }
    terms.extend(s.rest.iter().map(|(k, i)| (*k, at[i])));
    (s.base.abs() < BOUND).then_some(Step::Sum(s.base, terms))
}

/// Cofactors of the last rows first, each shared by all that need it.
fn expand(ids: &[Id], nodes: &mut Vec<Node>) -> Id {
    let n = ids.len().isqrt();
    let mut add = |n: Node| {
        nodes.push(n);
        nodes.len() - 1
    };
    let mut minors = vec![add(Node::Num(1))];
    for mask in 1usize..1 << n {
        let row = n - mask.count_ones() as usize;
        let mut value = add(Node::Num(0));
        for (k, j) in (0..n).filter(|j| mask >> j & 1 == 1).enumerate() {
            let term = add(Node::Binary('*', ids[row * n + j], minors[mask ^ 1 << j]));
            let op = if k % 2 == 0 { '+' } else { '-' };
            value = add(Node::Binary(op, value, term));
        }
        minors.push(value);
    }
    minors.pop().unwrap()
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
        self.chosen(p, left, usage)
            .unwrap_or_else(|| Err(OVERFLOW.into()))
    }

    /// None: some number is too large.
    fn chosen(
        &self,
        p: &Problem,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Answer>> {
        let mut r = Reader::new(self)?;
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
        if !r.shorten(given)? {
            return Some(none(self));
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
        let value = |v: Q| {
            Ok(Answer::Value {
                value: v.to_string(),
            })
        };
        if let Some(Measure::Probability(_)) = self.measure {
            let all = match q.count(left, usage)? {
                Ok(n) if n == Default::default() => return Some(none(self)),
                Ok(n) => n,
                Err(e) => return Some(Err(e)),
            };
            let some = if r.shorten(&self.rows)? {
                match r.question(&self.rows, true)?.count(left, usage)? {
                    Ok(n) => n,
                    Err(e) => return Some(Err(e)),
                }
            } else {
                Default::default()
            };
            return Some(value(Q::new(some.into(), all.into())));
        }
        let sign = if p.task == Goal::Maximum { -1 } else { 1 };
        q.target = r.steps(&[(sign, r.place[self.target])])?;
        if self.measure.is_some() {
            return Some(match q.total(left, usage)? {
                Err(e) => Err(e),
                Ok(t) if matches!(self.measure, Some(Measure::Sum)) => value(Q::from_integer(t.1)),
                Ok(t) if t.0 == Default::default() => none(self),
                Ok(t) => value(Q::new(t.1, t.0.into())),
            });
        }
        if self.witness {
            return Some(match q.best(left, usage)? {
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
                    Ok(assignment(p, (sign * v).into(), &x, None))
                }
            });
        }
        Some(match q.least(left, usage)? {
            Err(e) => Err(e),
            Ok(c) => match c.0 {
                None => none(self),
                Some(v) => value(Q::from_integer((sign * v).into())),
            },
        })
    }
}
