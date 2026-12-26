//! Ranges with more values than a list holds. Such a range is cut until each
//! piece is short, or until nothing in the question sees more of the unknown
//! than a remainder. A piece of the second kind repeats itself, so a few short
//! lists stand for all of it.
use super::{choices::EMPTY, minors, Domain, Goal, Graph, Id, Measure, Node, Problem, EXHAUSTED};
use crate::{
    goal::{
        rules::{may, Rule},
        Answer, ResourceUsage,
    },
    Int, Rational as Q, Result,
};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::BTreeMap;

/// One question takes at most so many values of an unknown.
pub(super) const LIST: usize = 4096;
/// Two long ranges can meet along a line, which short lists follow better.
const SHORT: usize = 256;
/// A longer period helps no range.
const LONGEST: i128 = 1 << 64;

type Ends = (Q, Q);

fn still() -> Ends {
    (Q::zero(), Q::zero())
}
fn plus(a: &Ends, b: &Ends) -> Ends {
    (&a.0 + &b.0, &a.1 + &b.1)
}
fn minus(a: &Ends, b: &Ends) -> Ends {
    (&a.0 - &b.1, &a.1 - &b.0)
}
fn times(a: &Ends, b: &Ends) -> Ends {
    let mut all = [&a.0 * &b.0, &a.0 * &b.1, &a.1 * &b.0, &a.1 * &b.1];
    all.sort();
    let [low, .., high] = all;
    (low, high)
}

fn common(a: Option<i128>, b: Option<i128>) -> Option<i128> {
    let (a, b) = (a?, b?);
    (a / a.gcd(&b)).checked_mul(b).filter(|n| *n < LONGEST)
}

/// What is known of a number while one unknown moves inside a piece of its range
/// by multiples of a period. The other unknowns stay where they are.
#[derive(Clone)]
struct View {
    /// It lies between these.
    ends: Option<Ends>,
    /// So does its change for each unit of a step.
    slope: Option<Ends>,
    /// Its degree along such steps.
    degree: Option<u32>,
    /// So many times the number is a whole number.
    over: Option<i128>,
    /// Steps by this many times m change it by multiples of m, for each m.
    step: Option<i128>,
}

impl Default for View {
    fn default() -> Self {
        Self::number(0)
    }
}

impl View {
    const UNKNOWN: Self = Self {
        ends: None,
        slope: None,
        degree: None,
        over: None,
        step: None,
    };

    fn fixed(ends: Option<Ends>, whole: bool) -> Self {
        Self {
            ends,
            slope: Some(still()),
            degree: Some(0),
            over: whole.then_some(1),
            step: Some(1),
        }
    }
    fn number(n: i128) -> Self {
        let n = Q::from_integer(n.into());
        Self::fixed(Some((n.clone(), n)), true)
    }

    /// Steps do not change it.
    fn is_fixed(&self) -> bool {
        self.slope == Some(still())
    }
    /// Its change for each unit, if that is always the same.
    fn steady(&self) -> Option<&Q> {
        self.slope.as_ref().filter(|s| s.0 == s.1).map(|s| &s.0)
    }
    fn level(mut self) -> Self {
        if self.is_fixed() {
            (self.degree, self.step) = (Some(0), Some(1));
        }
        self
    }

    fn sum(&self, b: &Self, join: fn(&Ends, &Ends) -> Ends) -> Self {
        let both = |x: &Option<Ends>, y: &Option<Ends>| Some(join(x.as_ref()?, y.as_ref()?));
        Self {
            ends: both(&self.ends, &b.ends),
            slope: both(&self.slope, &b.slope),
            degree: self.degree.zip(b.degree).map(|(x, y)| x.max(y)),
            over: common(self.over, b.over),
            step: common(self.step, b.step),
        }
        .level()
    }

    fn product(&self, b: &Self) -> Self {
        let slope = || {
            let first = times(self.slope.as_ref()?, b.ends.as_ref()?);
            Some(plus(&first, &times(self.ends.as_ref()?, b.slope.as_ref()?)))
        };
        Self {
            ends: (self.ends.as_ref().zip(b.ends.as_ref())).map(|(x, y)| times(x, y)),
            slope: if self.is_fixed() && b.is_fixed() {
                Some(still())
            } else {
                slope()
            },
            degree: self.degree.zip(b.degree).map(|(x, y)| x + y),
            over: self.over.zip(b.over).and_then(|(x, y)| x.checked_mul(y)),
            step: common(self.step, b.step).and_then(|step| {
                // What stays need not be a whole number times the change.
                let part = |x: &Self, y: &Self| if y.is_fixed() { Some(1) } else { x.over };
                step.checked_mul(common(part(self, b), part(b, self))?)
            }),
        }
        .level()
    }

    fn power(&self, k: u32) -> Self {
        let mut p = (0..k).fold(Self::number(1), |p, _| p.product(self));
        if let Some(ends) = p.ends.as_mut().filter(|e| k % 2 == 0 && e.0.is_negative()) {
            ends.0 = Q::zero();
        }
        p
    }

    /// The larger or the smaller one of two.
    fn extreme(&self, b: &Self, most: bool) -> Self {
        let ends = self.ends.as_ref().zip(b.ends.as_ref());
        if let Some((x, y)) = ends {
            let (above, below) = (x.0 >= y.1, x.1 <= y.0);
            // One of them is always the one.
            if above || below {
                return if above == most { self } else { b }.clone();
            }
        }
        let better = |x: &Q, y: &Q| if most { x.max(y) } else { x.min(y) }.clone();
        let fixed = self.is_fixed() && b.is_fixed();
        let slopes = self.slope.as_ref().zip(b.slope.as_ref());
        Self {
            ends: ends.map(|(x, y)| (better(&x.0, &y.0), better(&x.1, &y.1))),
            slope: slopes.map(|(x, y)| ((&x.0).min(&y.0).clone(), (&x.1).max(&y.1).clone())),
            degree: fixed.then_some(0),
            over: common(self.over, b.over),
            step: fixed.then_some(1),
        }
    }

    fn is_natural(&self) -> bool {
        self.over == Some(1) && self.ends.as_ref().is_some_and(|e| !e.0.is_negative())
    }
}

/// A piece of the range of one unknown.
struct Piece<'a> {
    graph: &'a Graph,
    axis: usize,
    from: i128,
    to: i128,
    period: i128,
    /// Every number of the question has a value all over the piece.
    sure: bool,
    /// Where a comparison that is still open may change.
    cut: Option<i128>,
    /// The divisor whose values have the largest common multiple.
    divisor: Option<(i128, Id)>,
}

impl Piece<'_> {
    fn widen(&mut self, by: i128) {
        self.period = Some(self.period)
            .filter(|p| *p < LONGEST && by < LONGEST)
            .map_or(LONGEST, |p| p.lcm(&by).min(LONGEST));
    }

    /// None: it is open whether the number has a value.
    fn view(&mut self, n: &Node, views: &[View]) -> Option<View> {
        let q = |x: i128| Q::from_integer(x.into());
        Some(match n {
            Node::Num(n) => View::number(*n),
            Node::Var(i) if *i == self.axis => View {
                ends: Some((q(self.from), q(self.to))),
                slope: Some((Q::one(), Q::one())),
                degree: Some(1),
                over: Some(1),
                step: Some(1),
            },
            Node::Var(i) => {
                let ends = match &self.graph.domains[*i] {
                    Domain::Finite(xs) => xs.iter().min().zip(xs.iter().max()),
                    Domain::Long(a, b) => Some((a, b)),
                    _ => None,
                };
                View::fixed(ends.map(|(a, b)| (q((*a).into()), q((*b).into()))), true)
            }
            Node::Power(a, k) => views[*a].power(*k),
            Node::Binary('+', a, b) => views[*a].sum(&views[*b], plus),
            Node::Binary('-', a, b) => views[*a].sum(&views[*b], minus),
            Node::Binary('*', a, b) => views[*a].product(&views[*b]),
            Node::Binary(op @ ('>' | '<'), a, b) => {
                self.near(&views[*a].sum(&views[*b], minus));
                views[*a].extreme(&views[*b], *op == '>')
            }
            Node::Binary('/', a, b) => self.quotient(&views[*a], (*b, &views[*b]))?,
            Node::Binary('%', a, b) => self.rest((*a, *b), views, false)?,
            Node::Binary(..) => return None,
            Node::Det(ids) => minors(ids, View::number(1), |sum: &mut View, id, minor, up| {
                *sum = sum.sum(&views[id].product(minor), if up { plus } else { minus });
                Some(())
            })?,
            Node::Call(name, ids) => self.call(name, ids, views)?,
        })
    }

    /// A multiple of every value of a number that steps do not change.
    fn multiple(&mut self, id: Id, view: &View) -> Option<i128> {
        let all = self.shared(id, view).filter(|_| view.is_fixed());
        let size = all.unwrap_or(LONGEST);
        if view.is_fixed() && self.divisor.is_none_or(|d| d.0 < size) {
            self.divisor = Some((size, id));
        }
        all
    }
    fn shared(&self, id: Id, view: &View) -> Option<i128> {
        fn all(mut xs: impl Iterator<Item = i128>) -> Option<i128> {
            xs.try_fold(1, |m, x| {
                common(Some(m), x.checked_abs().filter(|x| *x > 0))
            })
        }
        match &self.graph.nodes[id] {
            Node::Num(n) => all([*n].into_iter()),
            Node::Var(i) => match &self.graph.domains[*i] {
                Domain::Finite(xs) => all(xs.iter().map(|&x| x.into())),
                _ => None,
            },
            _ if view.over == Some(1) => {
                let (a, b) = view.ends.as_ref()?;
                let (a, b) = (a.to_integer().to_i128()?, b.to_integer().to_i128()?);
                if b.checked_sub(a)? >= 64 {
                    return None;
                }
                all(a..=b)
            }
            _ => None,
        }
    }

    fn quotient(&mut self, a: &View, (id, b): (Id, &View)) -> Option<View> {
        let ends = b.ends.as_ref();
        let ends = ends.filter(|e| e.0.is_positive() || e.1.is_negative());
        if ends.is_none() && !b.is_fixed() {
            return None;
        }
        self.sure &= ends.is_some();
        let turned = ends.map(|e| (e.1.recip(), e.0.recip()));
        let slope = || {
            let t = turned.as_ref()?;
            Some(times(&times(b.slope.as_ref()?, t), &(-&t.1, -&t.0)))
        };
        let by = View {
            slope: b.is_fixed().then(still).or_else(slope),
            degree: b.is_fixed().then_some(0),
            ends: turned,
            over: self.multiple(id, b),
            step: b.is_fixed().then_some(1),
        };
        Some(a.product(&by))
    }

    /// A remainder, or a greatest common divisor.
    fn rest(&mut self, (a, id): (Id, Id), views: &[View], gcd: bool) -> Option<View> {
        let (a, b) = (&views[a], &views[id]);
        let (x, y) = (a.ends.as_ref(), b.ends.as_ref());
        let sure = a.is_natural() && b.is_natural() && y.is_some_and(|y| y.0.is_positive());
        if sure && !gcd && x.zip(y).is_some_and(|(x, y)| x.1 < y.0) {
            return Some(a.clone());
        }
        // Every number divides zero.
        if gcd && a.is_natural() && y.is_some_and(|y| *y == still()) {
            return Some(a.clone());
        }
        if !a.is_fixed() || !b.is_fixed() {
            // Negative numbers have no remainder here.
            x.filter(|x| !x.0.is_negative() || x.1.is_negative())?;
            let by = self.multiple(id, b)?;
            self.widen(a.step?.checked_mul(by).unwrap_or(LONGEST));
        }
        self.sure &= sure;
        let top = y.and_then(|y| match x {
            _ if !gcd => Some((&y.1 - Q::one()).max(Q::zero())),
            _ if y.0.is_positive() => Some(y.1.clone()),
            x => Some((&x?.1).max(&y.1).clone()),
        });
        Some(View::fixed(top.map(|top| (Q::zero(), top)), true))
    }

    fn call(&mut self, name: &str, ids: &[Id], views: &[View]) -> Option<View> {
        match (name, ids) {
            ("floor" | "ceil", [a]) => {
                let a = &views[*a];
                let round = |q: &Q| if name == "floor" { q.floor() } else { q.ceil() };
                let ends = a.ends.as_ref().map(|e| (round(&e.0), round(&e.1)));
                // Where the inside grows by a whole number, so does this.
                self.widen(a.step.unwrap_or(1));
                Some(View {
                    ends,
                    slope: a.slope.clone().filter(|_| a.step.is_some()),
                    degree: a.degree.filter(|_| a.step.is_some()),
                    over: Some(1),
                    step: a.step,
                })
            }
            ("gcd", [a, b]) => {
                let by = |i: Id| matches!(self.graph.nodes[i], Node::Num(_));
                let turned = by(*a) && !by(*b);
                self.rest(if turned { (*b, *a) } else { (*a, *b) }, views, true)
            }
            _ if ids.iter().all(|&i| views[i].is_fixed()) => {
                self.sure = false;
                let whole = ["lcm", "factorial", "choose", "binom"].contains(&name);
                Some(View::fixed(None, whole))
            }
            _ => None,
        }
    }

    /// Do steps leave the truth of a condition as it is?
    fn settled(&mut self, a: &View, op: &str, b: &View) -> bool {
        let d = a.sum(b, minus);
        let known = |(low, high): &Ends| match op {
            "=" | "!=" => low.is_positive() || high.is_negative(),
            "<" | ">=" => !low.is_negative() || high.is_negative(),
            _ => low.is_positive() || !high.is_positive(),
        };
        let known = d.is_fixed() || d.ends.as_ref().is_some_and(known);
        if !known {
            self.near(&d);
        }
        known
    }

    /// If this difference grows evenly, it changes its sign close to a known
    /// place.
    fn near(&mut self, d: &View) {
        let (Some(ends), Some(s)) = (&d.ends, d.steady()) else {
            return;
        };
        let both = !ends.0.is_positive() && !ends.1.is_negative();
        if self.cut.is_some() || s.is_zero() || !both {
            return;
        }
        let q = |x: i128| Q::from_integer(x.into());
        let (low, high) = match s.is_positive() {
            true => (&ends.0 / s, &ends.1 / s),
            false => (&ends.1 / s, &ends.0 / s),
        };
        let first = (q(self.to) - high).ceil();
        let last = (q(self.from) - low).floor() + Q::one();
        self.cut = [first, last]
            .iter()
            .filter_map(|c| c.to_integer().to_i128())
            .find(|c| self.from < *c && *c <= self.to);
    }
}

/// A piece of a range and what is known of it.
struct Look {
    from: i128,
    to: i128,
    /// Steps by the period change no condition.
    settled: bool,
    sure: bool,
    period: i128,
    cut: i128,
    divisor: Option<Id>,
    target: View,
}

impl Look {
    fn width(&self) -> i128 {
        self.to - self.from + 1
    }
    /// No choice of this piece is better than this.
    fn bound(&self, most: bool) -> Option<&Q> {
        let ends = self.target.ends.as_ref().filter(|_| self.sure);
        ends.map(|e| if most { &e.1 } else { &e.0 })
    }
}

/// How often each of the first blocks counts, so that a value of this degree
/// has the same sum over all of them.
fn shares(blocks: i128, degree: u32) -> Vec<Q> {
    let choose = |n: Int, k: u32| num_integer::binomial(n, Int::from(k));
    let share = |m: u32| {
        let parts = (m..=degree).map(|i| {
            let part = choose(i.into(), m) * choose(blocks.into(), i + 1);
            if (i - m) % 2 == 0 {
                part
            } else {
                -part
            }
        });
        Q::from_integer(parts.sum())
    };
    (0..=degree).map(share).collect()
}

struct Walk<'a> {
    graph: Graph,
    p: Problem,
    /// The longest list.
    list: i128,
    left: &'a mut usize,
    usage: &'a mut ResourceUsage,
    listed: usize,
}

type Found = Option<(Q, Answer)>;
type Cases = (usize, Domain, BTreeMap<i64, i64>);

impl Walk<'_> {
    fn spend(&mut self, n: usize) -> Result<()> {
        *self.left = self.left.checked_sub(n).ok_or(EXHAUSTED)?;
        Ok(())
    }

    fn long(&self) -> Option<(usize, i128, i128)> {
        let long = |(i, d): (usize, &Domain)| match d {
            Domain::Long(a, b) => Some((i, (*a).into(), (*b).into())),
            _ => None,
        };
        self.graph.domains.iter().enumerate().find_map(long)
    }

    fn look(&mut self, axis: usize, from: i128, to: i128) -> Result<Look> {
        let g = &self.graph;
        let pairs = g.distinct.len() * g.distinct.len();
        let steps = g.nodes.len() + g.rows.len() + pairs;
        self.spend(1 + steps / 16)?;
        let g = &self.graph;
        let mut piece = Piece {
            graph: g,
            axis,
            from,
            to,
            period: 1,
            sure: true,
            cut: None,
            divisor: None,
        };
        let mut views: Vec<View> = Vec::with_capacity(g.nodes.len());
        for n in &g.nodes {
            let Some(v) = piece.view(n, &views) else {
                break;
            };
            views.push(v);
        }
        let known = views.len() == g.nodes.len();
        let mut ways = g.paths.iter().flat_map(|p| &p.pairs);
        let zero = View::number(0);
        let settled = known
            && (g.rows.iter()).all(|&(a, op, b)| piece.settled(&views[a], op, &views[b]))
            && ways.all(|w| w.2.is_none_or(|i| piece.settled(&views[i], "!=", &zero)))
            && (g.distinct.iter().enumerate()).all(|(k, &a)| {
                let later = &g.distinct[k + 1..];
                later
                    .iter()
                    .all(|&b| piece.settled(&views[a], "!=", &views[b]))
            });
        let middle = from + (to - from) / 2 + 1;
        Ok(Look {
            from,
            to,
            settled,
            sure: known && piece.sure,
            period: if known { piece.period } else { LONGEST },
            cut: piece.cut.unwrap_or(middle),
            divisor: piece.divisor.map(|d| d.1),
            target: match known {
                true => views.swap_remove(g.target),
                false => View::UNKNOWN,
            },
        })
    }

    fn list(&mut self, axis: usize, from: i128, to: i128) {
        self.listed += (to - from + 1) as usize;
        self.graph.domains[axis] = Domain::Finite((from as i64..=to as i64).collect());
    }

    /// Another unknown and how often it has each value, if together they make
    /// the period too long.
    fn cases(&mut self, axis: usize, from: i128, to: i128) -> Result<Option<Cases>> {
        let look = self.look(axis, from, to)?;
        let long = look.divisor.filter(|_| look.period > self.list);
        let by = long.and_then(|id| self.graph.reads(id));
        let Some(i) = by.filter(|_| may(Rule::Cases)) else {
            return Ok(None);
        };
        let mut cases = BTreeMap::new();
        if let Domain::Finite(xs) = &self.graph.domains[i] {
            for x in xs {
                *cases.entry(*x).or_insert(0) += 1;
            }
        }
        let all = std::mem::replace(&mut self.graph.domains[i], Domain::Finite(vec![]));
        Ok(Some((i, all, cases)))
    }

    /// The number of choices, or the sum of the target over all of them.
    fn add(&mut self) -> Result<Q> {
        let Some((axis, from, to)) = self.long() else {
            return match self.graph.choices(&self.p, self.left, self.usage)? {
                Answer::Count { count: v } | Answer::Value { value: v } => {
                    v.parse().map_err(|_| "invalid sum".into())
                }
                _ => Err("invalid sum".into()),
            };
        };
        let mut all = Q::zero();
        if let Some((i, list, cases)) = self.cases(axis, from, to)? {
            for (x, times) in cases {
                self.graph.domains[i] = Domain::Finite(vec![x]);
                all += self.add()? * Int::from(times);
            }
            self.graph.domains[i] = list;
            return Ok(all);
        }
        let mut open = vec![(from, to)];
        while let Some((from, to)) = open.pop() {
            let mut blocks = vec![(from, to, vec![Q::one()])];
            let mut period = 0;
            if to - from >= self.list {
                let look = self.look(axis, from, to)?;
                let degree = match self.p.task {
                    Goal::Count => Some(0),
                    _ => look.target.degree,
                };
                let Some(degree) = degree.filter(|_| look.settled) else {
                    open.extend([(look.cut, to), (from, look.cut - 1)]);
                    continue;
                };
                let (many, more) = look.width().div_rem(&look.period);
                if many > i128::from(degree) + 1 && may(Rule::Repeat) {
                    period = look.period;
                    blocks = [(0, more, many + 1), (more, period, many)]
                        .into_iter()
                        .filter(|(a, b, _)| a < b)
                        .map(|(a, b, many)| (from + a, from + b - 1, shares(many, degree)))
                        .collect();
                }
            }
            for (from, to, shares) in blocks {
                let mut a = from;
                while a <= to {
                    let b = to.min(a + self.list - 1);
                    for (up, share) in (0..).step_by(period.max(1) as usize).zip(&shares) {
                        self.list(axis, a + up, b + up);
                        all += self.add()? * share;
                    }
                    a = b + 1;
                }
            }
        }
        self.graph.domains[axis] = Domain::Long(from as i64, to as i64);
        Ok(all)
    }

    /// Look for a better choice than the one found so far.
    fn best(&mut self, found: &mut Found) -> Result<()> {
        let most = self.p.task == Goal::Maximum;
        let better = |v: &Q, w: &Q| if most { v > w } else { v < w };
        let Some((axis, from, to)) = self.long() else {
            let a = match self.graph.choices(&self.p, self.left, self.usage) {
                Err(e) if e == EMPTY => return Ok(()),
                a => a?,
            };
            if let Answer::Value { value } | Answer::Extremum { value, .. } = &a {
                let v: Q = value.parse().map_err(|_| "invalid best value")?;
                if found.as_ref().is_none_or(|(w, _)| better(&v, w)) {
                    *found = Some((v, a));
                }
            }
            return Ok(());
        };
        if let Some((i, list, cases)) = self.cases(axis, from, to)? {
            for x in cases.into_keys() {
                self.graph.domains[i] = Domain::Finite(vec![x]);
                self.best(found)?;
            }
            self.graph.domains[i] = list;
            return Ok(());
        }
        let mut open = vec![(self.look(axis, from, to)?, false)];
        while let Some((look, block)) = open.pop() {
            let past = look.bound(most).zip(found.as_ref());
            if past.is_some_and(|(v, (w, _))| !better(v, w)) {
                continue;
            }
            if look.width() <= self.list {
                self.list(axis, look.from, look.to);
                self.best(found)?;
                continue;
            }
            let slope = look
                .target
                .slope
                .as_ref()
                .filter(|_| look.settled && !block && may(Rule::Repeat));
            let ends = slope.and_then(|s| {
                let (up, down) = (!s.0.is_negative(), !s.1.is_positive());
                let block = look.period.min(look.width());
                // Along each step the target only gets worse, or only better.
                if if most { down } else { up } {
                    Some((look.from, look.from + block - 1))
                } else if up || down {
                    Some((look.to - block + 1, look.to))
                } else {
                    None
                }
            });
            if let Some((from, to)) = ends {
                open.push((self.look(axis, from, to)?, true));
                continue;
            }
            let low = self.look(axis, look.from, look.cut - 1)?;
            let high = self.look(axis, look.cut, look.to)?;
            // The more promising part comes first.
            let first = match (low.bound(most), high.bound(most)) {
                (Some(a), Some(b)) => better(b, a),
                _ => false,
            };
            let both = if first { [low, high] } else { [high, low] };
            open.extend(both.map(|l| (l, block)));
        }
        self.graph.domains[axis] = Domain::Long(from as i64, to as i64);
        Ok(())
    }
}

impl Graph {
    pub(in crate::goal) fn is_long(&self) -> bool {
        self.domains.iter().any(|d| matches!(d, Domain::Long(..)))
    }

    /// An unknown with a list of its own and several values that this number
    /// depends on.
    fn reads(&self, id: Id) -> Option<usize> {
        let several = |i: usize| match &self.domains[i] {
            Domain::Finite(xs) => xs.iter().any(|x| *x != xs[0]),
            _ => false,
        };
        let mut read = vec![false; id + 1];
        read[id] = true;
        for (k, n) in self.nodes.iter().enumerate().take(id + 1).rev() {
            if !read[k] {
                continue;
            }
            match n {
                Node::Var(i) if several(*i) && !self.drawn.iter().any(|d| d.axes.contains(i)) => {
                    return Some(*i)
                }
                _ => n.args(|k| read[k] = true),
            }
        }
        None
    }

    /// Answer a question with a range that no list holds. Also the number of
    /// values that were listed.
    pub(super) fn ranges(
        &self,
        p: &Problem,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<(Answer, usize)> {
        let long = self
            .domains
            .iter()
            .filter(|d| matches!(d, Domain::Long(..)));
        let list = if long.count() > 1 { SHORT } else { LIST };
        self.lists(p, list, left, usage)
    }

    fn lists(
        &self,
        p: &Problem,
        list: usize,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<(Answer, usize)> {
        let mut w = Walk {
            graph: Graph {
                nodes: self.nodes.clone(),
                domains: self.domains.clone(),
                rows: self.rows.clone(),
                distinct: self.distinct.clone(),
                drawn: self.drawn.clone(),
                paths: self.paths.clone(),
                target: self.target,
                witness: self.witness,
                ..Self::default()
            },
            p: Problem::observation(p.task, p.vars.clone()),
            list: list as i128,
            left,
            usage,
            listed: 0,
        };
        let answer = w.answer(self.measure);
        let listed = w.listed;
        if answer.is_err() {
            // It speaks of one short list only.
            usage.proved = None;
        }
        Ok((answer?, listed))
    }
}

impl Walk<'_> {
    fn count(&mut self) -> Result<Q> {
        self.p.task = Goal::Count;
        self.graph.measure = None;
        self.add()
    }
    fn sum(&mut self) -> Result<Q> {
        self.p.task = Goal::Measure;
        self.graph.measure = Some(Measure::Sum);
        self.add()
    }

    fn answer(&mut self, measure: Option<Measure>) -> Result<Answer> {
        let some = |n: Q| Some(n).filter(|n| !n.is_zero()).ok_or(EMPTY);
        let value = match measure {
            None if self.p.task == Goal::Count => {
                let count = self.count()?.to_string();
                return Ok(Answer::Count { count });
            }
            None => {
                let mut found = None;
                self.best(&mut found)?;
                match found {
                    Some((_, a)) => return Ok(a),
                    None if self.graph.witness => return Ok(Answer::Empty),
                    None => return Err(EMPTY.into()),
                }
            }
            Some(Measure::Sum) => self.sum()?,
            Some(Measure::Expectation) => {
                let all = some(self.count()?)?;
                self.sum()? / all
            }
            Some(Measure::Probability(given)) => {
                let (rows, paths) = (self.graph.rows.clone(), self.graph.paths.clone());
                self.graph.rows.truncate(given);
                self.graph.paths.retain(|p| !p.event);
                let all = some(self.count()?)?;
                self.graph.rows = rows;
                self.graph.paths = paths;
                (self.graph.paths.iter_mut()).for_each(|p| p.event = false);
                self.count()? / all
            }
            Some(Measure::Same) => {
                let mut ends = vec![];
                for task in [Goal::Minimum, Goal::Maximum] {
                    self.p.task = task;
                    let mut found = None;
                    self.best(&mut found)?;
                    ends.push(found.ok_or(EMPTY)?.0);
                }
                if ends[0] != ends[1] {
                    return Err("quantity varies".into());
                }
                ends.remove(0)
            }
        };
        Ok(Answer::Value {
            value: value.to_string(),
        })
    }
}

#[cfg(test)]
#[path = "goal_ranges_test.rs"]
mod test;
