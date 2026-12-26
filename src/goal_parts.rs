//! One method for finite questions: how many choices meet every condition,
//! what a weight adds up to over them, or what the cheapest one costs.
//! 1. Remove impossible values and conditions that always hold.
//! 2. Split what is left into parts that share no condition.
//! 3. Remember each part by its shape, whatever its labels are.
use super::{BoundDirection, ResourceUsage};
use crate::{Int, Nat, Result};
use bound::Floor;
use line::Track;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::{cell::Cell, rc::Rc, sync::Arc};

#[path = "goal_parts_blocks.rs"]
mod blocks;
#[path = "goal_parts_bound.rs"]
mod bound;
#[path = "goal_parts_det.rs"]
mod det;
#[path = "goal_parts_form.rs"]
mod form;
#[path = "goal_parts_line.rs"]
mod line;
#[path = "goal_parts_links.rs"]
mod links;
#[path = "goal_parts_map.rs"]
mod map;
#[path = "goal_parts_name.rs"]
mod name;
#[path = "goal_parts_order.rs"]
mod order;
#[path = "goal_parts_plan.rs"]
mod plan;
use map::Map;
#[path = "goal_parts_setup.rs"]
mod setup;
#[path = "goal_parts_share.rs"]
mod share;
#[path = "goal_parts_spare.rs"]
mod spare;
#[path = "goal_parts_thin.rs"]
mod thin;
pub(super) use det::{reach, value};
pub(super) use form::{Form, Look, Step};
pub(super) use links::{Link, Links};
pub(super) use setup::{Question, BASE};

/// A set of positions in the value list of one unknown.
pub(super) type Mask = u128;
/// What each position is worth in one condition.
pub(super) type List = Arc<[i64]>;
/// Every number met on the way stays below this, so sums cannot overflow.
pub(super) const BOUND: i64 = 1 << 52;
/// Is it below? The least number of all has no absolute value.
pub(super) fn small(n: i64) -> bool {
    n.unsigned_abs() < BOUND as u64
}
/// The first turn of a rule of choice.
const SLICE: usize = 1 << 12;
/// More choices than this are not listed to find the sums they have.
const MEET: i64 = 1 << 20;
/// So often the prices of conditions are improved.
const ROUNDS: usize = 24;
const EXHAUSTED: &str = "budget exhausted";
/// Not an error: the next rule of choice takes over.
const TURN: &str = "turn";

fn bits(mut m: Mask) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        (m != 0).then(|| {
            let i = m.trailing_zeros() as usize;
            m &= m - 1;
            i
        })
    })
}
fn single(m: Mask) -> bool {
    m & m.wrapping_sub(1) == 0
}
fn first(m: Mask) -> usize {
    m.trailing_zeros() as usize
}
fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}

/// How separate choices add up and separate parts multiply.
pub(super) trait Weight: Clone + Eq + Sized {
    /// Look only for something cheaper than what is known.
    const LEAST: bool = false;
    /// The target matters.
    const PRICED: bool = true;
    fn unit() -> Self;
    fn none() -> Self;
    fn is_none(&self) -> bool;
    fn add(&mut self, other: &Self);
    fn times(&self, other: &Self) -> Self;
    /// So many separate choices that all weigh the same.
    fn repeat(&self, n: u32) -> Self;
    /// The weight of a choice worth this much in the target.
    fn worth(x: i64) -> Self;
    /// Take out what all the weights of one unknown have in common.
    fn level(xs: &mut [Self]) -> Self;
    fn words(&self, out: &mut Vec<u64>);
    fn cost(&self) -> Option<i64> {
        None
    }
}

impl Weight for Nat {
    const PRICED: bool = false;
    fn unit() -> Self {
        One::one()
    }
    fn none() -> Self {
        Zero::zero()
    }
    fn is_none(&self) -> bool {
        self.is_zero()
    }
    fn add(&mut self, other: &Self) {
        *self += other;
    }
    fn times(&self, other: &Self) -> Self {
        if other.is_one() {
            self.clone()
        } else {
            self * other
        }
    }
    fn repeat(&self, n: u32) -> Self {
        self * n
    }
    fn worth(_: i64) -> Self {
        One::one()
    }
    fn level(xs: &mut [Self]) -> Self {
        let mut g = xs[0].clone();
        for x in xs[1..].iter() {
            if g.is_one() {
                return g;
            }
            if *x != g {
                g = g.gcd(x);
            }
        }
        if !g.is_one() {
            xs.iter_mut().for_each(|x| *x /= &g);
        }
        g
    }
    fn words(&self, out: &mut Vec<u64>) {
        out.extend(self.iter_u64_digits());
    }
}

/// How many choices there are and what they add up to.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Total(pub Nat, pub Int);
impl Weight for Total {
    fn unit() -> Self {
        Self(One::one(), Zero::zero())
    }
    fn none() -> Self {
        Self(Zero::zero(), Zero::zero())
    }
    fn is_none(&self) -> bool {
        self.0.is_zero()
    }
    fn add(&mut self, other: &Self) {
        self.0 += &other.0;
        self.1 += &other.1;
    }
    fn times(&self, other: &Self) -> Self {
        let (n, m) = (Int::from(self.0.clone()), Int::from(other.0.clone()));
        Self(&self.0 * &other.0, &self.1 * m + &other.1 * n)
    }
    fn repeat(&self, n: u32) -> Self {
        Self(&self.0 * n, &self.1 * n)
    }
    fn worth(x: i64) -> Self {
        Self(One::one(), x.into())
    }
    fn level(xs: &mut [Self]) -> Self {
        let whole = |x: &Self| Int::from(x.0.clone());
        let shift = xs.iter().map(|x| x.1.div_floor(&whole(x))).min().unwrap();
        for x in xs.iter_mut() {
            x.1 -= &shift * whole(x);
        }
        let mut g = Nat::zero();
        for x in xs.iter() {
            g = g.gcd(&x.0).gcd(x.1.magnitude());
        }
        if !g.is_one() {
            for x in xs.iter_mut() {
                x.0 /= &g;
                x.1 /= Int::from(g.clone());
            }
        }
        let sum = shift * Int::from(g.clone());
        Self(g, sum)
    }
    fn words(&self, out: &mut Vec<u64>) {
        let digits = self.0.iter_u64_digits();
        out.push(digits.len() as u64 * 2 + u64::from(self.1 < Int::zero()));
        out.extend(digits);
        out.extend(self.1.iter_u64_digits());
    }
}

/// The cheapest choice. Nothing at all costs more than any number.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct Cost(pub Option<i64>);
impl Weight for Cost {
    const LEAST: bool = true;
    fn unit() -> Self {
        Self(Some(0))
    }
    fn none() -> Self {
        Self(None)
    }
    fn is_none(&self) -> bool {
        self.0.is_none()
    }
    fn add(&mut self, other: &Self) {
        self.0 = match (self.0, other.0) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
    }
    fn times(&self, other: &Self) -> Self {
        Self(self.0.zip(other.0).map(|(a, b)| a + b))
    }
    fn repeat(&self, _: u32) -> Self {
        self.clone()
    }
    fn worth(x: i64) -> Self {
        Self(Some(x))
    }
    fn level(xs: &mut [Self]) -> Self {
        let low = xs.iter().filter_map(|x| x.0).min();
        for x in xs.iter_mut() {
            x.0 = x.0.map(|v| v - low.unwrap());
        }
        Self(low)
    }
    fn words(&self, out: &mut Vec<u64>) {
        out.push(self.0.unwrap_or(-1) as u64);
    }
    fn cost(&self) -> Option<i64> {
        self.0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Op {
    AtMost,
    Equal,
    Differ,
}
impl Op {
    fn holds(self, a: i64, b: i64) -> bool {
        match self {
            Op::AtMost => a <= b,
            Op::Equal => a == b,
            Op::Differ => a != b,
        }
    }
}

/// The weights of the chosen values add up to at most, exactly or
/// anything but the right side.
#[derive(Clone, Debug)]
pub(super) struct Row {
    op: Op,
    /// The others say it already. It only helps to prune.
    implied: bool,
    rhs: i64,
    terms: Vec<(u32, List)>,
    /// What breaking it by one costs when a floor is looked for. It proves
    /// nothing, a good start only saves time.
    price: Cell<i64>,
}
/// The allowed positions of `b` for each position of `a`.
#[derive(Clone, PartialEq)]
struct Pair {
    a: u32,
    b: u32,
    ok: Vec<Mask>,
}
/// Labels that are all different.
struct Group {
    terms: Vec<(u32, Rc<[u16]>)>,
    labels: usize,
}
/// A function given by its table. Its value is one more unknown.
struct Fun {
    id: u32,
    sizes: Vec<usize>,
    to: Vec<u8>,
    commutes: bool,
}
/// A function applied to unknowns. A slot whose unknown is gone keeps the
/// positions it may still take.
#[derive(Clone)]
struct Table {
    fun: Rc<Fun>,
    slots: Vec<(u32, Mask)>,
}
const GONE: u32 = u32::MAX;

#[derive(Clone)]
enum Con {
    /// Only at the start. The search keeps pairs apart.
    Pair(Rc<Pair>),
    Row(Rc<Row>),
    Group(Rc<Group>),
    Table(Rc<Table>),
    Form(Rc<Form>),
    Links(Rc<Links>),
}
impl Con {
    fn any(&self, mut see: impl FnMut(u32) -> bool) -> bool {
        match self {
            Con::Pair(p) => see(p.a) || see(p.b),
            Con::Row(r) => r.terms.iter().any(|t| see(t.0)),
            Con::Group(g) => g.terms.iter().any(|t| see(t.0)),
            Con::Table(t) => t.slots.iter().any(|s| s.0 != GONE && see(s.0)),
            Con::Form(f) => f.scope.iter().any(|&v| see(v)),
            Con::Links(l) => l.pairs.iter().any(|p| see(p.by)),
        }
    }
    fn each(&self, mut see: impl FnMut(u32)) {
        self.any(|v| {
            see(v);
            false
        });
    }
    fn implied(&self) -> bool {
        matches!(self, Con::Row(r) if r.implied)
    }
    fn is_det(&self) -> bool {
        matches!(self, Con::Form(f) if f.steps.iter().any(Step::is_det))
    }
    fn size(&self) -> usize {
        match self {
            Con::Pair(_) => 1,
            Con::Row(r) => r.terms.len(),
            Con::Group(g) => g.terms.len(),
            Con::Table(t) => t.slots.len(),
            Con::Form(f) => f.steps.len(),
            Con::Links(l) => l.pairs.len() + l.fixed.len(),
        }
    }
}

/// The open unknowns of one part, with everything that ties them.
#[derive(Clone)]
struct State<W> {
    vars: Vec<u32>,
    dom: Vec<Mask>,
    gain: Vec<Option<Rc<Vec<W>>>>,
    cons: Vec<Con>,
    pairs: Vec<Rc<Pair>>,
}

/// The domains while conditions act on them. The clock tells which
/// conditions have to look again.
struct Field<'a> {
    place: &'a [u32],
    dom: &'a mut [Mask],
    when: &'a mut [u32],
    clock: u32,
}
impl Field<'_> {
    fn get(&self, v: u32) -> Mask {
        self.dom[self.place[v as usize] as usize]
    }
    fn open(&self, v: u32) -> bool {
        !single(self.get(v))
    }
    fn keep(&mut self, v: u32, m: Mask) -> bool {
        let i = self.place[v as usize] as usize;
        let n = self.dom[i] & m;
        if n != self.dom[i] {
            self.dom[i] = n;
            self.clock += 1;
            self.when[i] = self.clock;
        }
        n != 0
    }
}

/// Conditions that take the place of the one just looked at.
#[derive(Default)]
struct Out {
    cons: Vec<Con>,
    pairs: Vec<Pair>,
    toil: usize,
}

fn ends(xs: &[i64], m: Mask) -> (i64, i64) {
    bits(m).fold((i64::MAX, i64::MIN), |(a, b), i| {
        (a.min(xs[i]), b.max(xs[i]))
    })
}

impl Row {
    fn new(op: Op, implied: bool, rhs: i64, terms: Vec<(u32, List)>) -> Self {
        let price = Cell::new(0);
        Self {
            op,
            implied,
            rhs,
            terms,
            price,
        }
    }

    fn revise(self: &Rc<Self>, f: &mut Field, out: &mut Out) -> bool {
        let mut rhs = self.rhs;
        let (mut lo, mut hi) = (0, 0);
        let mut open = Vec::with_capacity(self.terms.len());
        for (at, (v, xs)) in self.terms.iter().enumerate() {
            let m = f.get(*v);
            if single(m) {
                rhs -= xs[first(m)];
                continue;
            }
            let (a, b) = ends(xs, m);
            if a == b {
                rhs -= a;
                continue;
            }
            lo += a;
            hi += b;
            open.push((at, a, b));
        }
        match self.op {
            Op::AtMost if lo > rhs => return false,
            Op::AtMost if hi <= rhs => return true,
            Op::Equal if lo > rhs || hi < rhs => return false,
            Op::Equal if open.is_empty() => return true,
            Op::Differ if lo == hi && lo == rhs => return false,
            Op::Differ if lo > rhs || hi < rhs || lo == hi => return true,
            _ => {}
        }
        if self.op != Op::Differ {
            for &(at, a, b) in &open {
                let (v, xs) = &self.terms[at];
                let (below, above) = (lo - a, hi - b);
                if below + b <= rhs && (self.op == Op::AtMost || above + a >= rhs) {
                    continue;
                }
                let keep = bits(f.get(*v))
                    .filter(|&i| {
                        below + xs[i] <= rhs && (self.op == Op::AtMost || above + xs[i] >= rhs)
                    })
                    .fold(0, |s, i| s | 1 << i);
                if !f.keep(*v, keep) {
                    return false;
                }
            }
        }
        if self.op != Op::AtMost {
            match self.divide(&open, rhs - lo, f) {
                None => return self.op == Op::Differ,
                Some(false) => return false,
                Some(true) => {}
            }
        }
        if self.op == Op::Equal && open.len() > 2 && !self.meet(&open, rhs, f, out) {
            return false;
        }
        match open[..] {
            [(at, _, _)] => {
                let (v, xs) = &self.terms[at];
                let keep = bits(f.get(*v)).filter(|&i| self.op.holds(xs[i], rhs));
                f.keep(*v, keep.fold(0, |s, i| s | 1 << i))
            }
            [(i, _, _), (j, _, _)] => {
                let ((a, xs), (b, ys)) = (&self.terms[i], &self.terms[j]);
                let db = f.get(*b);
                let mut ok = vec![0; xs.len()];
                for i in bits(f.get(*a)) {
                    ok[i] = bits(db)
                        .filter(|&j| self.op.holds(xs[i] + ys[j], rhs))
                        .fold(0, |s, j| s | 1 << j);
                }
                out.pairs.push(Pair { a: *a, b: *b, ok });
                true
            }
            _ => {
                out.cons.push(Con::Row(if open.len() == self.terms.len() {
                    self.clone()
                } else {
                    Rc::new(Row {
                        op: self.op,
                        implied: self.implied,
                        rhs,
                        terms: open.iter().map(|o| self.terms[o.0].clone()).collect(),
                        price: self.price.clone(),
                    })
                }));
                true
            }
        }
    }

    // All terms may share a divisor that the right side does not have: None.
    // Without one of them the rest may, which fixes its remainder.
    fn divide(&self, open: &[(usize, i64, i64)], rest: i64, f: &mut Field) -> Option<bool> {
        let step = |&(at, a, _): &(usize, i64, i64)| {
            let (v, xs) = &self.terms[at];
            bits(f.get(*v)).fold(0, |g, i| if g == 1 { 1 } else { gcd(g, xs[i] - a) })
        };
        let gs: Vec<i64> = open.iter().map(step).collect();
        if gs.iter().filter(|g| **g == 1).count() > 1 {
            return Some(true);
        }
        let mut after = vec![0; gs.len() + 1];
        for i in (0..gs.len()).rev() {
            after[i] = gcd(after[i + 1], gs[i]);
        }
        if after[0] > 1 && rest % after[0] != 0 {
            return None;
        }
        let mut before = 0;
        for (i, &(at, a, _)) in open.iter().enumerate() {
            let others = gcd(before, after[i + 1]);
            before = gcd(before, gs[i]);
            if self.op == Op::Equal && others > 1 && gs[i] % others != 0 {
                let (v, xs) = &self.terms[at];
                let keep = bits(f.get(*v))
                    .filter(|&p| (rest - (xs[p] - a)) % others == 0)
                    .fold(0, |s, p| s | 1 << p);
                if !f.keep(*v, keep) {
                    return Some(false);
                }
            }
        }
        Some(true)
    }

    /// Fewer choices than sums between the ends: most sums do not occur. List
    /// the sums of either half and keep the values that some pair needs.
    fn meet(&self, open: &[(usize, i64, i64)], rhs: i64, f: &mut Field, out: &mut Out) -> bool {
        let count = |o: &(usize, i64, i64)| f.get(self.terms[o.0].0).count_ones();
        let ways = (open.iter()).fold(1i64, |n, o| n.saturating_mul(count(o).into()));
        if ways >= open.iter().map(|o| o.2 - o.1).sum() || ways > MEET {
            return true;
        }
        let mut order: Vec<_> = open.iter().map(|o| (count(o), o.0)).collect();
        order.sort_unstable();
        // The terms of either half and how many sums the earlier ones have.
        let mut halves = [vec![], vec![]];
        let mut sums = [vec![0i64], vec![0]];
        for (_, t) in order.into_iter().rev() {
            let h = usize::from(sums[1].len() < sums[0].len());
            let (v, xs) = &self.terms[t];
            let old = std::mem::take(&mut sums[h]);
            halves[h].push((t, old.len()));
            sums[h].extend(bits(f.get(*v)).flat_map(|p| old.iter().map(move |s| s + xs[p])));
        }
        out.toil += (sums[0].len() + sums[1].len()) >> 10;
        let [a, b] = sums.map(|xs| {
            let mut xs: Vec<(i64, usize)> = xs.into_iter().zip(0..).collect();
            xs.sort_unstable();
            xs
        });
        let mut used = [vec![], vec![]];
        let mut end = b.len();
        for (i, &(x, at)) in a.iter().enumerate() {
            while end > 0 && b[end - 1].0 > rhs - x {
                end -= 1;
            }
            if end > 0 && b[end - 1].0 == rhs - x {
                used[0].push(at);
                if i == 0 || a[i - 1].0 != x {
                    let same = b[..end].iter().rev().take_while(|y| y.0 == rhs - x);
                    used[1].extend(same.map(|y| y.1));
                }
            }
        }
        halves.iter().zip(used).all(|(terms, mut used)| {
            terms.iter().rev().all(|&(t, stride)| {
                let v = self.terms[t].0;
                let mut hit = 0u128;
                for at in &mut used {
                    hit |= 1 << (*at / stride);
                    *at %= stride;
                }
                let keep = bits(f.get(v)).zip(0..).filter(|(_, i)| hit >> i & 1 == 1);
                f.keep(v, keep.fold(0, |s, (p, _)| s | 1 << p))
            })
        })
    }

    /// Write the row so that equal conditions look equal: weights start at
    /// zero, share no divisor and exceed no slack. None: it says nothing.
    fn shape(&self, get: impl Fn(u32) -> Mask) -> Option<Shape> {
        let mut rhs = self.rhs;
        let mut top = 0;
        let mut terms: Vec<(u32, Vec<(usize, i64)>)> = self
            .terms
            .iter()
            .map(|(v, xs)| {
                let m = get(*v);
                let (lo, hi) = ends(xs, m);
                rhs -= lo;
                top += hi - lo;
                (*v, bits(m).map(|i| (i, xs[i] - lo)).collect())
            })
            .collect();
        loop {
            if self.op == Op::AtMost {
                if top <= rhs {
                    return None;
                }
                let slack = top - rhs;
                for (_, xs) in &mut terms {
                    let floor = xs.iter().map(|x| x.1).max().unwrap() - slack;
                    if floor > 0 {
                        for x in xs.iter_mut() {
                            x.1 = x.1.max(floor) - floor;
                        }
                        rhs -= floor;
                        top -= floor;
                    }
                }
            }
            let g = terms
                .iter()
                .flat_map(|t| &t.1)
                .fold(0, |g, x| if g == 1 { 1 } else { gcd(g, x.1) });
            if g <= 1 || self.op != Op::AtMost && rhs % g != 0 {
                break;
            }
            rhs = rhs.div_euclid(g);
            top /= g;
            terms
                .iter_mut()
                .flat_map(|t| &mut t.1)
                .for_each(|x| x.1 /= g);
        }
        if self.op != Op::AtMost && rhs > top - rhs {
            rhs = top - rhs;
            for (_, xs) in &mut terms {
                let w = xs.iter().map(|x| x.1).max().unwrap();
                xs.iter_mut().for_each(|x| x.1 = w - x.1);
            }
        }
        Some(Shape { rhs, terms })
    }
}
struct Shape {
    rhs: i64,
    terms: Vec<(u32, Vec<(usize, i64)>)>,
}

impl Pair {
    /// Positions of `b` that go with position `i` of `a`.
    fn with(&self, i: usize) -> Mask {
        self.ok.get(i).copied().unwrap_or(0)
    }
    /// None: impossible. True: it always holds from now on.
    fn revise(&self, f: &mut Field) -> Option<bool> {
        let (da, db) = (f.get(self.a), f.get(self.b));
        let (mut keep, mut reach) = (0, 0);
        for i in bits(da) {
            let m = self.with(i) & db;
            if m != 0 {
                keep |= 1 << i;
                reach |= m;
            }
        }
        if !f.keep(self.a, keep) || !f.keep(self.b, reach) {
            return None;
        }
        Some(bits(keep).all(|i| self.with(i) & reach == reach))
    }
    fn turned(self) -> Self {
        if self.a < self.b {
            return self;
        }
        Pair {
            a: self.b,
            b: self.a,
            ok: self.back(),
        }
    }
    fn back(&self) -> Vec<Mask> {
        let most = self.ok.iter().fold(0, |s, m| s | m);
        let mut ok = vec![0; 128 - most.leading_zeros() as usize];
        for (i, &m) in self.ok.iter().enumerate() {
            for j in bits(m) {
                ok[j] |= 1 << i;
            }
        }
        ok
    }
}

impl Group {
    fn revise(self: &Rc<Self>, f: &mut Field, out: &mut Out) -> bool {
        let mut terms: Vec<&(u32, Rc<[u16]>)> = self.terms.iter().collect();
        // A label that is taken leaves the others.
        let mut at = 0;
        while at < terms.len() {
            let (v, xs) = terms[at];
            let m = f.get(*v);
            let l = xs[first(m)];
            if !(single(m) || bits(m).all(|i| xs[i] == l)) {
                at += 1;
                continue;
            }
            terms.swap_remove(at);
            for (u, ys) in &terms {
                let d = f.get(*u);
                let gone = bits(d).filter(|&i| ys[i] == l).fold(0, |s, i| s | 1 << i);
                if gone != 0 {
                    if !f.keep(*u, !gone) {
                        return false;
                    }
                    at = 0;
                }
            }
        }
        let n = terms.len();
        if n < 2 {
            return true;
        }
        let Some(comp) = matched(&terms, self.labels, f) else {
            return false;
        };
        // Only a shared label ties two unknowns.
        let parts = comp.iter().max().unwrap() + 1;
        for p in 0..parts {
            let some: Vec<_> = (0..n).filter(|&i| comp[i] == p).map(|i| terms[i]).collect();
            match some[..] {
                [] | [_] => {}
                [(a, xs), (b, ys)] if a == b => {
                    // One unknown gives both labels.
                    let same = bits(f.get(*a)).filter(|&i| xs[i] == ys[i]);
                    let same = same.fold(0, |s, i| s | 1 << i);
                    if same != 0 && !f.keep(*a, !same) {
                        return false;
                    }
                }
                [(a, xs), (b, ys)] => {
                    let db = f.get(*b);
                    let mut ok = vec![0; xs.len()];
                    for i in bits(f.get(*a)) {
                        ok[i] = bits(db)
                            .filter(|&j| xs[i] != ys[j])
                            .fold(0, |s, j| s | 1 << j);
                    }
                    out.pairs.push(Pair { a: *a, b: *b, ok });
                }
                _ if some.len() == self.terms.len() => out.cons.push(Con::Group(self.clone())),
                _ => out.cons.push(Con::Group(Rc::new(Group {
                    terms: some.into_iter().cloned().collect(),
                    labels: self.labels,
                }))),
            }
        }
        true
    }
}

/// Give every unknown a label of its own, then drop the labels that fit no
/// complete assignment. Returns which unknowns still share labels.
fn matched(terms: &[&(u32, Rc<[u16]>)], labels: usize, f: &mut Field) -> Option<Vec<usize>> {
    let n = terms.len();
    let mut slot = vec![usize::MAX; labels];
    let mut names = 0;
    let mut near: Vec<Vec<usize>> = Vec::with_capacity(n);
    for (v, xs) in terms {
        let mut mine: Vec<usize> = vec![];
        for i in bits(f.get(*v)) {
            let l = xs[i] as usize;
            if slot[l] == usize::MAX {
                slot[l] = names;
                names += 1;
            }
            if !mine.contains(&slot[l]) {
                mine.push(slot[l]);
            }
        }
        near.push(mine);
    }
    if names < n {
        return None;
    }
    let mut owner = vec![usize::MAX; names];
    let mut mine = vec![usize::MAX; n];
    fn place(
        i: usize,
        near: &[Vec<usize>],
        owner: &mut [usize],
        mine: &mut [usize],
        seen: &mut [bool],
    ) -> bool {
        for &l in &near[i] {
            if std::mem::replace(&mut seen[l], true) {
                continue;
            }
            if owner[l] == usize::MAX || place(owner[l], near, owner, mine, seen) {
                owner[l] = i;
                mine[i] = l;
                return true;
            }
        }
        false
    }
    let mut seen = vec![false; names];
    for i in 0..n {
        if let Some(&l) = near[i].iter().find(|&&l| owner[l] == usize::MAX) {
            owner[l] = i;
            mine[i] = l;
            continue;
        }
        seen.fill(false);
        if !place(i, &near, &mut owner, &mut mine, &mut seen) {
            return None;
        }
    }
    // An unknown can take another label if it lies on an alternating walk
    // that ends in a free label or closes. Free labels first.
    let mut wants: Vec<Vec<usize>> = vec![vec![]; names];
    for (i, ls) in near.iter().enumerate() {
        ls.iter().for_each(|&l| wants[l].push(i));
    }
    let mut free = vec![false; names];
    let mut stack: Vec<usize> = (0..names).filter(|&l| owner[l] == usize::MAX).collect();
    stack.iter().for_each(|&l| free[l] = true);
    while let Some(l) = stack.pop() {
        for &i in &wants[l] {
            if !free[mine[i]] {
                free[mine[i]] = true;
                stack.push(mine[i]);
            }
        }
    }
    let loops = cycles(n, |i| near[i].iter().map(|&l| owner[l]).filter(|&j| j < n));
    let mut cut = false;
    for (i, (v, xs)) in terms.iter().enumerate() {
        let drop = bits(f.get(*v))
            .filter(|&p| {
                let l = slot[xs[p] as usize];
                l != mine[i] && !free[l] && loops[owner[l]] != loops[i]
            })
            .fold(0, |s, p| s | 1 << p);
        if drop != 0 {
            // One unknown can stand for two labels of the group.
            if !f.keep(*v, !drop) {
                return None;
            }
            cut = true;
        }
    }
    let mut comp: Vec<usize> = (0..n).collect();
    let mut last = vec![usize::MAX; names];
    for (i, (v, xs)) in terms.iter().enumerate() {
        for l in near[i].iter().copied() {
            if cut && !bits(f.get(*v)).any(|p| slot[xs[p] as usize] == l) {
                continue;
            }
            let j = std::mem::replace(&mut last[l], i);
            if j != usize::MAX {
                let (a, b) = (comp[i], comp[j]);
                comp.iter_mut().filter(|c| **c == a).for_each(|c| *c = b);
            }
        }
    }
    Some(comp)
}

/// Number the groups of nodes that can all reach each other.
fn cycles<I: Iterator<Item = usize>>(n: usize, next: impl Fn(usize) -> I) -> Vec<usize> {
    let mut group = vec![usize::MAX; n];
    let (mut order, mut low) = (vec![0usize; n], vec![0usize; n]);
    let (mut time, mut found) = (0, 0);
    let mut path = vec![];
    for s in 0..n {
        if order[s] > 0 {
            continue;
        }
        time += 1;
        (order[s], low[s]) = (time, time);
        path.push(s);
        let mut stack = vec![(s, next(s))];
        while let Some((v, iter)) = stack.last_mut() {
            let v = *v;
            if let Some(w) = iter.next() {
                if order[w] == 0 {
                    time += 1;
                    (order[w], low[w]) = (time, time);
                    path.push(w);
                    stack.push((w, next(w)));
                } else if group[w] == usize::MAX {
                    low[v] = low[v].min(order[w]);
                }
                continue;
            }
            stack.pop();
            if let Some((u, _)) = stack.last() {
                low[*u] = low[*u].min(low[v]);
            }
            if low[v] == order[v] {
                while let Some(w) = path.pop() {
                    group[w] = found;
                    if w == v {
                        break;
                    }
                }
                found += 1;
            }
        }
    }
    group
}

impl Table {
    /// Visit every choice of arguments. Calls back with positions.
    fn combos(&self, get: impl Fn(u32) -> Mask, mut see: impl FnMut(&[usize], usize)) {
        let n = self.slots.len() - 1;
        let lists: Vec<Vec<usize>> = self.slots[..n]
            .iter()
            .map(|&(v, m)| bits(if v == GONE { m } else { get(v) }).collect())
            .collect();
        let mut at = vec![0; n];
        let mut pick: Vec<usize> = lists.iter().map(|l| l[0]).collect();
        loop {
            let (mut index, mut stride) = (0, 1);
            for (p, s) in pick.iter().zip(&self.fun.sizes) {
                index += p * stride;
                stride *= s;
            }
            see(&pick, self.fun.to[index] as usize);
            let mut i = 0;
            loop {
                if i == n {
                    return;
                }
                at[i] += 1;
                if at[i] < lists[i].len() {
                    pick[i] = lists[i][at[i]];
                    break;
                }
                at[i] = 0;
                pick[i] = lists[i][0];
                i += 1;
            }
        }
    }
    fn ways(&self, get: impl Fn(u32) -> Mask) -> usize {
        self.slots[..self.slots.len() - 1]
            .iter()
            .filter(|s| s.0 != GONE)
            .fold(1, |n, s| n.saturating_mul(get(s.0).count_ones() as usize))
    }

    fn revise(self: &Rc<Self>, f: &mut Field, out: &mut Out) -> bool {
        let n = self.slots.len() - 1;
        let mut t = self.clone();
        if self.slots.iter().any(|s| s.0 != GONE && !f.open(s.0)) {
            let mut new = (**self).clone();
            for s in &mut new.slots {
                if s.0 != GONE && !f.open(s.0) {
                    *s = (GONE, f.get(s.0));
                }
            }
            t = Rc::new(new);
        }
        if t.ways(|v| f.get(v)) > 1 << 14 {
            out.cons.push(Con::Table(t));
            return true;
        }
        let (to, allowed) = t.slots[n];
        let allowed = if to == GONE { allowed } else { f.get(to) };
        let mut seen = vec![0; n];
        let (mut reach, mut full) = (0, true);
        t.combos(
            |v| f.get(v),
            |pick, o| {
                if allowed >> o & 1 == 1 {
                    reach |= 1 << o;
                    seen.iter_mut().zip(pick).for_each(|(s, &p)| *s |= 1 << p);
                } else {
                    full = false;
                }
            },
        );
        if reach == 0 {
            return false;
        }
        for (&(v, _), &s) in t.slots.iter().zip(&seen) {
            if v != GONE && !f.keep(v, s) {
                return false;
            }
        }
        if to != GONE && !f.keep(to, reach) {
            return false;
        }
        if to == GONE && full {
            return true;
        }
        let open: Vec<usize> = (0..=n).filter(|&i| t.slots[i].0 != GONE).collect();
        if let [i, j] = open[..] {
            // Both unknowns can be arguments, or one is the value.
            let mut ok = vec![0; self.fun.size(i)];
            t.combos(
                |v| f.get(v),
                |pick, o| {
                    if allowed >> o & 1 == 1 {
                        ok[pick[i]] |= 1 << if j == n { o } else { pick[j] };
                    }
                },
            );
            let (a, b) = (t.slots[i].0, t.slots[j].0);
            out.pairs.push(Pair { a, b, ok });
        } else if open.len() > 2 {
            out.cons.push(Con::Table(t));
        }
        true
    }
}
impl Fun {
    fn size(&self, slot: usize) -> usize {
        self.sizes[slot]
    }
}

/// What was found out about a part. A bound says that nothing is cheaper.
struct Known<W> {
    value: W,
    exact: bool,
    steps: usize,
}

pub(super) struct Solver<'a, W> {
    left: &'a mut usize,
    usage: &'a mut ResourceUsage,
    place: Vec<u32>,
    /// The rank of each unknown when one sweep is best.
    rank: Vec<u32>,
    /// Which unknowns the last rule of choice settles first.
    first: Vec<u32>,
    /// The question with conditions on few unknowns left whole.
    whole: Option<State<W>>,
    memo: Map<Box<[u8]>, Known<W>>,
    live: usize,
    /// The bytes of what goes along a line.
    held: usize,
    steps: usize,
    pub(super) hits: usize,
    /// Which rule of choice is on, and until when.
    way: u8,
    stop: usize,
    /// Work that is still to be charged.
    toil: usize,
    /// Nothing at all is cheaper.
    pub(super) least: Option<i64>,
}

impl<'a, W: Weight> Solver<'a, W> {
    pub(super) fn new(count: usize, left: &'a mut usize, usage: &'a mut ResourceUsage) -> Self {
        Self {
            left,
            usage,
            place: vec![GONE; count],
            rank: vec![],
            first: vec![],
            whole: None,
            memo: Map::default(),
            live: 0,
            held: 0,
            steps: 0,
            hits: 0,
            way: 0,
            stop: usize::MAX,
            toil: 0,
            least: None,
        }
    }

    /// Tell what an interrupted search has ruled out.
    pub(super) fn leave(self, base: Option<i64>) {
        let low = self.least.zip(base).map(|(a, b)| Int::from(a + b));
        self.usage.proved = low.map(|v| (BoundDirection::Lower, v.into()));
    }

    fn spend(&mut self, n: usize) -> Result<()> {
        *self.left = self.left.checked_sub(n).ok_or(EXHAUSTED)?;
        self.steps += n;
        if self.steps > self.stop {
            return Err(TURN.into());
        }
        Ok(())
    }

    /// Apply every condition until none removes a value any more. False if
    /// nothing is possible. If only one unknown has changed since the last
    /// time, only its conditions have to look again.
    fn tidy(&mut self, st: &mut State<W>, cap: Option<i64>, changed: Option<usize>) -> bool {
        for (i, &v) in st.vars.iter().enumerate() {
            self.place[v as usize] = i as u32;
        }
        let n = st.vars.len();
        let mut when = vec![0u32; n];
        let mut clock = 1;
        let done = u32::from(changed.is_some());
        if let Some(i) = changed {
            clock = 2;
            when[i] = 2;
        }
        let mut old: Vec<(Con, u32)> = st.cons.drain(..).map(|c| (c, done)).collect();
        let mut pairs: Vec<(Rc<Pair>, u32)> = st.pairs.drain(..).map(|p| (p, done)).collect();
        loop {
            let mut f = Field {
                place: &self.place,
                dom: &mut st.dom,
                when: &mut when,
                clock,
            };
            let mut out = Out::default();
            loop {
                if W::LEAST && !Self::afford(&st.gain, &st.vars, &mut f, cap) {
                    return false;
                }
                let mut idle = true;
                let mut next = Vec::with_capacity(old.len());
                for (con, done) in old {
                    if done > 0 && !con.any(|v| f.when[f.place[v as usize] as usize] > done) {
                        next.push((con, done));
                        continue;
                    }
                    idle = false;
                    let now = f.clock;
                    let sound = match &con {
                        Con::Pair(p) => {
                            out.pairs.push((**p).clone());
                            true
                        }
                        Con::Row(r) => r.revise(&mut f, &mut out),
                        Con::Group(g) => g.revise(&mut f, &mut out),
                        Con::Table(t) => t.revise(&mut f, &mut out),
                        Con::Form(x) => x.revise(&mut f, &mut out),
                        Con::Links(l) => l.revise(&mut f, &mut out),
                    };
                    self.toil += std::mem::take(&mut out.toil);
                    if !sound {
                        return false;
                    }
                    next.extend(out.cons.drain(..).map(|c| (c, now)));
                }
                old = next;
                for p in out.pairs.drain(..) {
                    insert(&mut pairs, p);
                }
                let mut sound = true;
                pairs.retain_mut(|(p, done)| {
                    let last = |v: u32| f.when[f.place[v as usize] as usize];
                    if !sound || *done > 0 && last(p.a) <= *done && last(p.b) <= *done {
                        return true;
                    }
                    idle = false;
                    *done = f.clock;
                    match p.revise(&mut f) {
                        None => {
                            sound = false;
                            true
                        }
                        Some(gone) => !gone,
                    }
                });
                if !sound {
                    return false;
                }
                if idle {
                    break;
                }
            }
            clock = f.clock;
            match self.reduce(st, &mut old, &mut pairs, &mut when, &mut clock) {
                None => return false,
                Some(true) => continue,
                Some(false) => {}
            }
            let mut f = Field {
                place: &self.place,
                dom: &mut st.dom,
                when: &mut when,
                clock,
            };
            let floor = match cap {
                Some(cap) => Self::floor(&st.vars, &st.gain, &old, &pairs, &mut f, cap),
                None => Some((false, 0)),
            };
            clock = f.clock;
            let Some((less, toil)) = floor else {
                return false;
            };
            self.toil += toil;
            if !less {
                break;
            }
        }
        st.cons = old.into_iter().map(|c| c.0).collect();
        st.pairs = pairs.into_iter().map(|p| p.0).collect();
        true
    }

    /// Values that alone exceed what may still be spent.
    fn afford(gain: &[Option<Rc<Vec<W>>>], vars: &[u32], f: &mut Field, cap: Option<i64>) -> bool {
        let Some(cap) = cap else {
            return true;
        };
        let price = |i: usize, p: usize| {
            let g = gain[i].as_ref().unwrap();
            g[p].cost().unwrap_or(BOUND)
        };
        loop {
            let mut spare = cap - 1;
            let mut low = vec![0; vars.len()];
            for i in 0..vars.len() {
                if gain[i].is_some() {
                    low[i] = bits(f.dom[i]).map(|p| price(i, p)).min().unwrap();
                    spare -= low[i];
                }
            }
            if spare < 0 {
                return false;
            }
            let before = f.clock;
            for (i, &v) in vars.iter().enumerate() {
                if gain[i].is_some() {
                    let m = f.dom[i];
                    let keep = bits(m)
                        .filter(|&p| price(i, p) - low[i] <= spare)
                        .fold(0, |s, p| s | 1 << p);
                    f.keep(v, keep);
                }
            }
            if f.clock == before {
                return true;
            }
        }
    }

    /// The same with all conditions priced. None: nothing is cheap enough.
    fn floor(
        vars: &[u32],
        gain: &[Option<Rc<Vec<W>>>],
        cons: &[(Con, u32)],
        pairs: &[(Rc<Pair>, u32)],
        f: &mut Field,
        cap: i64,
    ) -> Option<(bool, usize)> {
        let (place, cons) = (f.place, || cons.iter().map(|c| &c.0));
        let at = |v: u32| place[v as usize] as usize;
        let Some(mut b) = Floor::new(f.dom, gain, cons(), pairs.iter().map(|p| &p.0), at) else {
            return Some((false, 0));
        };
        let goal = b.goal(cap - 1);
        let (low, rounds) = b.climb(goal, ROUNDS);
        b.keep(cons());
        let toil = (b.size() * rounds) >> 14;
        (low <= goal).then(|| (b.trim(low, goal, vars, f), toil))
    }

    /// Rewrite without losing or adding a choice: an unknown tied to one
    /// other only is summed out, one that another determines is replaced,
    /// values that behave alike become one. None: impossible. True: look at
    /// the conditions again.
    fn reduce(
        &self,
        st: &mut State<W>,
        cons: &mut [(Con, u32)],
        pairs: &mut Vec<(Rc<Pair>, u32)>,
        when: &mut [u32],
        clock: &mut u32,
    ) -> Option<bool> {
        let at = |v: u32| self.place[v as usize] as usize;
        let mut uses = vec![0u32; st.vars.len()];
        for (c, _) in cons.iter() {
            c.each(|v| uses[at(v)] += 1);
        }
        for (p, _) in pairs.iter() {
            uses[at(p.a)] += 1;
            uses[at(p.b)] += 1;
        }
        // The value of a function that nothing else reads.
        let mut again = false;
        for (c, done) in cons.iter_mut() {
            let Con::Table(t) = c else { continue };
            let to = t.slots.last().unwrap().0;
            if to != GONE && uses[at(to)] == 1 && st.gain[at(to)].is_none() {
                let mut new = (**t).clone();
                *new.slots.last_mut().unwrap() = (GONE, st.dom[at(to)]);
                *c = Con::Table(Rc::new(new));
                *done = 0;
                st.dom[at(to)] = 0;
                again = true;
            }
        }
        self.gather(st, pairs, &mut uses);
        if let Some(i) = self.replace(st, cons, pairs)? {
            *clock += 1;
            when[i] = *clock;
            return Some(true);
        }
        self.merge(st, cons, pairs);
        for (i, &m) in st.dom.iter().enumerate() {
            if m != 0 && single(m) && uses[i] > 0 {
                *clock += 1;
                when[i] = *clock;
                again = true;
            }
        }
        Some(again)
    }

    /// Sum out every unknown that only one pair speaks of.
    fn gather(&self, st: &mut State<W>, pairs: &mut Vec<(Rc<Pair>, u32)>, uses: &mut [u32]) {
        let at = |v: u32| self.place[v as usize] as usize;
        let mut moved = true;
        while std::mem::take(&mut moved) {
            pairs.retain(|(p, _)| {
                let (a, b) = (at(p.a), at(p.b));
                let (from, to) = match (uses[a], uses[b]) {
                    (1, _) => (a, b),
                    (_, 1) => (b, a),
                    _ => return true,
                };
                let back = if from == a { p.back() } else { vec![] };
                let ok = if from == a { &back } else { &p.ok };
                let mut sum = vec![W::unit(); 128 - st.dom[to].leading_zeros() as usize];
                for j in bits(st.dom[to]) {
                    let w = st.weigh(from, ok[j] & st.dom[from]);
                    sum[j] = match &st.gain[to] {
                        Some(g) => w.times(&g[j]),
                        None => w,
                    };
                }
                st.gain[to] = Some(Rc::new(sum));
                st.gain[from] = None;
                st.dom[from] = 0;
                uses[from] = 0;
                uses[to] -= 1;
                moved = true;
                false
            });
        }
    }

    /// An unknown that one other determines is no unknown. Returns the one
    /// that now stands for both.
    #[allow(clippy::type_complexity)]
    fn replace(
        &self,
        st: &mut State<W>,
        cons: &mut [(Con, u32)],
        pairs: &mut Vec<(Rc<Pair>, u32)>,
    ) -> Option<Option<usize>> {
        let at = |v: u32| self.place[v as usize] as usize;
        // The entries of a table belong to its own unknowns.
        let mut tabled = vec![false; st.vars.len()];
        for (c, _) in cons.iter() {
            if matches!(c, Con::Table(_)) {
                c.each(|v| tabled[at(v)] = true);
            }
        }
        let found = pairs.iter().enumerate().find_map(|(k, (p, _))| {
            let (da, db) = (st.dom[at(p.a)], st.dom[at(p.b)]);
            if !tabled[at(p.b)] && bits(da).all(|i| single(p.with(i) & db)) {
                let to: Vec<Mask> = p.ok.iter().map(|m| m & db).collect();
                return Some((k, p.b, p.a, to));
            }
            if !tabled[at(p.a)] {
                let back = p.back();
                if bits(db).all(|j| single(back[j] & da)) {
                    return Some((k, p.a, p.b, back.iter().map(|m| m & da).collect()));
                }
            }
            None
        });
        let Some((k, out, by, to)) = found else {
            return Some(None);
        };
        pairs.remove(k);
        let (o, i) = (at(out), at(by));
        let size = 128 - st.dom[i].leading_zeros() as usize;
        // The position of `out` behind each position of `by`.
        let to: Vec<Option<usize>> = (0..size)
            .map(|p| (st.dom[i] >> p & 1 == 1).then(|| first(to[p])))
            .collect();
        if let Some(g) = st.gain[o].take() {
            let mut sum = vec![W::unit(); size];
            for p in bits(st.dom[i]) {
                sum[p] = g[to[p].unwrap()].clone();
                if let Some(h) = &st.gain[i] {
                    sum[p] = sum[p].times(&h[p]);
                }
            }
            st.gain[i] = Some(Rc::new(sum));
        }
        let through = |xs: &List| -> List { to.iter().map(|q| q.map_or(0, |q| xs[q])).collect() };
        let pull = |m: Mask| {
            let hit = |p: &usize| to[*p].is_some_and(|q| m >> q & 1 == 1);
            (0..size).filter(hit).fold(0, |s, p| s | 1 << p)
        };
        for (c, done) in cons.iter_mut() {
            if !c.any(|v| v == out) {
                continue;
            }
            *done = 0;
            *c = match c {
                Con::Row(r) => {
                    let mut terms: Vec<(u32, List)> = vec![];
                    for (v, xs) in &r.terms {
                        if *v == out {
                            add(&mut terms, by, through(xs));
                        } else {
                            add(&mut terms, *v, xs.clone());
                        }
                    }
                    {
                        let price = r.price.clone();
                        Con::Row(Rc::new(Row {
                            terms,
                            price,
                            ..**r
                        }))
                    }
                }
                Con::Group(g) => {
                    let mut terms = g.terms.clone();
                    for t in terms.iter_mut().filter(|t| t.0 == out) {
                        let ys = to.iter().map(|q| q.map_or(0, |q| t.1[q]));
                        *t = (by, ys.collect());
                    }
                    // Labels read off the same position differ as well.
                    let own: Vec<_> = terms.iter().filter(|t| t.0 == by).collect();
                    for (k, x) in own.iter().enumerate() {
                        for y in &own[..k] {
                            let clash = bits(st.dom[i]).filter(|&p| x.1[p] == y.1[p]);
                            st.dom[i] &= !clash.fold(0, |s, p| s | 1 << p);
                        }
                    }
                    if st.dom[i] == 0 {
                        return None;
                    }
                    let labels = g.labels;
                    Con::Group(Rc::new(Group { terms, labels }))
                }
                Con::Form(x) => Con::Form(Rc::new(x.renamed(out, by, &through))),
                Con::Links(l) => Con::Links(Rc::new(l.renamed(out, by, &pull))),
                Con::Table(_) | Con::Pair(_) => unreachable!(),
            };
        }
        let mut fresh = vec![];
        pairs.retain(|(p, _)| {
            if p.a != out && p.b != out {
                return true;
            }
            let (other, ok) = if p.a == out {
                (p.b, p.ok.clone())
            } else {
                (p.a, p.back())
            };
            let pick = |q: &Option<usize>| q.and_then(|q| ok.get(q).copied()).unwrap_or(0);
            let ok = to.iter().map(pick).collect();
            fresh.push(Pair {
                a: by,
                b: other,
                ok,
            });
            false
        });
        fresh.into_iter().for_each(|p| insert(pairs, p));
        st.dom[o] = 0;
        Some(Some(i))
    }

    /// Values of one unknown that no condition tells apart count as one.
    fn merge(&self, st: &mut State<W>, cons: &[(Con, u32)], pairs: &[(Rc<Pair>, u32)]) {
        let at = |v: u32| self.place[v as usize] as usize;
        let mut kinds: Vec<Kinds> = st.dom.iter().map(|&m| Kinds::new(m)).collect();
        for (c, _) in cons {
            match c {
                Con::Pair(_) => unreachable!(),
                Con::Row(r) => {
                    for (v, xs) in &r.terms {
                        kinds[at(*v)].split(|p| xs[p] as u64 as Mask);
                    }
                }
                Con::Group(g) => {
                    // A label that no other unknown can take is like any other.
                    let mut count = vec![0u32; g.labels];
                    for (v, xs) in &g.terms {
                        let mut mine = vec![];
                        for p in bits(st.dom[at(*v)]) {
                            if !mine.contains(&xs[p]) {
                                mine.push(xs[p]);
                                count[xs[p] as usize] += 1;
                            }
                        }
                    }
                    for (v, xs) in &g.terms {
                        kinds[at(*v)].split(|p| match count[xs[p] as usize] {
                            0 | 1 => 0,
                            _ => xs[p] as Mask + 1,
                        });
                    }
                }
                Con::Table(t) => {
                    for s in t.slots.iter().filter(|s| s.0 != GONE) {
                        kinds[at(s.0)].split(|p| p as Mask);
                    }
                }
                Con::Form(x) => x.reads(|v, xs| kinds[at(v)].split(|p| xs[p] as u64 as Mask)),
                Con::Links(l) => {
                    for q in &l.pairs {
                        kinds[at(q.by)].split(|p| q.yes >> p & 1);
                    }
                }
            }
        }
        for (p, _) in pairs {
            let (a, b) = (at(p.a), at(p.b));
            kinds[a].split(|i| p.with(i) & st.dom[b]);
            if kinds[b].alike() {
                let back = p.back();
                kinds[b].split(|j| back[j] & st.dom[a]);
            }
        }
        for (i, k) in kinds.iter().enumerate() {
            if !k.alike() {
                continue;
            }
            let mut sum = vec![W::unit(); 128 - st.dom[i].leading_zeros() as usize];
            let mut keep = 0;
            for c in 0..k.count {
                let same = k.of(c);
                sum[first(same)] = st.weigh(i, same);
                keep |= 1 << first(same);
            }
            st.dom[i] = keep;
            st.gain[i] = Some(Rc::new(sum));
        }
    }

    /// Tidy a whole question once and look at its shape before the search.
    fn start(&mut self, mut st: State<W>, cap: Option<i64>) -> Result<W> {
        if !self.tidy(&mut st, cap, None) || self.spare(&mut st) && !self.tidy(&mut st, cap, None) {
            return Ok(W::none());
        }
        for p in self.split(st.clone(), &mut W::unit()) {
            for (i, &v) in p.vars.iter().enumerate() {
                self.place[v as usize] = i as u32;
            }
            let rank = self.sweep(&p);
            if !rank.is_empty() {
                self.rank.resize(self.place.len(), GONE);
                let new = self.rank.iter_mut().zip(rank);
                new.for_each(|(r, n)| *r = (*r).min(n));
            }
        }
        if W::LEAST && cap.is_none() {
            self.cheapest(st)
        } else {
            self.turns(st, cap)
        }
    }

    /// Nothing in this part costs less.
    fn low(&mut self, p: &State<W>, rounds: usize) -> i64 {
        for (i, &v) in p.vars.iter().enumerate() {
            self.place[v as usize] = i as u32;
        }
        let at = |v: u32| self.place[v as usize] as usize;
        let least = || (0..p.vars.len()).filter_map(|i| p.weigh(i, p.dom[i]).cost());
        match Floor::new(&p.dom, &p.gain, p.cons.iter(), p.pairs.iter(), at) {
            None => least().sum(),
            Some(mut b) => {
                let (low, rounds) = b.climb(b.goal(b.top), rounds);
                b.keep(p.cons.iter());
                self.toil += (b.size() * rounds) >> 14;
                b.up(low)
            }
        }
    }

    /// Look for something that hardly costs more than the floor, then for
    /// more and more. Knowing how much may be spent rules out a lot.
    fn cheapest(&mut self, st: State<W>) -> Result<W> {
        let mut low = self.low(&st, 8 * ROUNDS);
        self.least = Some(low);
        let worst = |(i, m): (usize, &Mask)| {
            let g = st.gain[i].as_ref()?;
            bits(*m).filter_map(|p| g[p].cost()).max()
        };
        let top: i64 = st.dom.iter().enumerate().filter_map(worst).sum();
        let (mut gap, mut slice) = (1, SLICE);
        let (plain, mut shared, mut line) = (st, None, Track::New);
        self.held = 0;
        loop {
            for (way, free) in name::TURNS {
                if way == name::LINE {
                    match self.along(&plain, None, &mut line, slice / 3 * 2)? {
                        None => continue,
                        Some(w) => return Ok(w),
                    }
                }
                let Some(st) = self.version(&plain, &mut shared, way, slice)? else {
                    continue;
                };
                let result = loop {
                    let cap = (!free).then_some(low + gap);
                    match self.solve(st.clone(), cap, None) {
                        Ok(w) if w.is_none() && cap.is_some_and(|c| c <= top) => {
                            low += gap;
                            gap *= 2;
                            self.least = Some(low);
                        }
                        result => break result,
                    }
                };
                if !result.as_ref().is_err_and(|e| e == TURN) {
                    self.stop = usize::MAX;
                    return result;
                }
            }
            slice *= 2;
        }
    }

    /// No rule of choice suits every question. They take turns, each longer
    /// than the last. What one has found out about a part stays true.
    fn turns(&mut self, st: State<W>, cap: Option<i64>) -> Result<W> {
        let mut slice = SLICE;
        let (plain, mut shared, mut line) = (st, None, Track::New);
        self.held = 0;
        let mut ways = [0, name::LINE, name::SHARE, 1];
        loop {
            for way in ways {
                if way == name::LINE {
                    match self.along(&plain, cap, &mut line, slice / 3 * 2)? {
                        None => continue,
                        Some(w) => return Ok(w),
                    }
                }
                let Some(st) = self.version(&plain, &mut shared, way, slice)? else {
                    continue;
                };
                match self.solve(st.clone(), cap, None) {
                    Err(e) if e == TURN => {}
                    result => {
                        self.stop = usize::MAX;
                        return result;
                    }
                }
            }
            ways.reverse();
            slice *= 2;
        }
    }

    /// Start the turn of a rule of choice with the question as it sees it,
    /// if that rule can help.
    fn version<'s>(
        &mut self,
        plain: &'s State<W>,
        shared: &'s mut Option<Option<State<W>>>,
        way: u8,
        slice: usize,
    ) -> Result<Option<&'s State<W>>> {
        self.way = way;
        if way != name::SHARE {
            self.stop = self.steps + slice;
            return Ok(Some(plain));
        }
        if !W::LEAST {
            return Ok(None);
        }
        if shared.is_none() {
            self.stop = usize::MAX;
            *shared = Some(self.shared(plain)?);
        }
        // Where it applies, it is the most likely to settle a long search.
        self.stop = self.steps + if slice > SLICE { 4 * slice } else { slice };
        Ok(shared.as_ref().unwrap().as_ref())
    }

    fn solve(&mut self, mut st: State<W>, cap: Option<i64>, changed: Option<usize>) -> Result<W> {
        let size: usize = st.cons.iter().map(Con::size).sum::<usize>() + st.pairs.len();
        self.spend(1 + size / 256)?;
        let sound = self.tidy(&mut st, cap, changed);
        let toil = std::mem::take(&mut self.toil);
        self.spend(toil)?;
        if !sound {
            return Ok(W::none());
        }
        let mut total = W::unit();
        let mut parts = self.split(st, &mut total);
        parts.sort_by_key(|p| p.vars.len());
        let lows: Vec<i64> = match cap {
            Some(_) if parts.len() > 1 => parts.iter().map(|p| self.low(p, 1)).collect(),
            _ => vec![0; parts.len()],
        };
        let mut later: i64 = lows.iter().sum();
        for (p, low) in parts.into_iter().zip(lows) {
            later -= low;
            let room = cap.zip(total.cost()).map(|(c, t)| c - t - later);
            if room.is_some_and(|r| r <= 0) {
                return Ok(W::none());
            }
            let w = self.part(p, room)?;
            if w.is_none() {
                return Ok(w);
            }
            total = total.times(&w);
        }
        if cap.zip(total.cost()).is_some_and(|(c, t)| t >= c) {
            return Ok(W::none());
        }
        Ok(total)
    }

    /// Unknowns without conditions leave through `total`. The others fall
    /// into parts that share no condition.
    fn split(&mut self, st: State<W>, total: &mut W) -> Vec<State<W>> {
        let n = st.vars.len();
        let mut root: Vec<u32> = (0..n as u32).collect();
        fn find(root: &mut [u32], mut i: u32) -> u32 {
            while root[i as usize] != i {
                root[i as usize] = root[root[i as usize] as usize];
                i = root[i as usize];
            }
            i
        }
        let mut used = vec![false; n];
        for c in st.cons.iter().filter(|c| !c.implied()) {
            let mut head = None;
            c.each(|v| {
                let i = self.place[v as usize];
                used[i as usize] = true;
                let r = find(&mut root, i);
                let h = *head.get_or_insert(r);
                root[r as usize] = h;
            });
        }
        for p in &st.pairs {
            let (a, b) = (self.place[p.a as usize], self.place[p.b as usize]);
            used[a as usize] = true;
            used[b as usize] = true;
            let (x, y) = (find(&mut root, a), find(&mut root, b));
            root[x as usize] = y;
        }
        let mut parts: Vec<State<W>> = vec![];
        let mut which = vec![GONE; n];
        for (i, &v) in st.vars.iter().enumerate() {
            let m = st.dom[i];
            if m == 0 {
                continue;
            }
            let mut gain = st.gain[i].clone();
            if !used[i] {
                let w = st.weigh(i, m);
                *total = total.times(&w);
                continue;
            }
            if let Some(g) = &gain {
                let mut xs: Vec<W> = bits(m).map(|p| g[p].clone()).collect();
                let common = W::level(&mut xs);
                if common != W::unit() {
                    *total = total.times(&common);
                }
                gain = if xs.iter().all(|x| *x == W::unit()) {
                    None
                } else if common == W::unit() {
                    gain
                } else {
                    let mut new = vec![W::unit(); g.len()];
                    bits(m).zip(xs).for_each(|(p, x)| new[p] = x);
                    Some(Rc::new(new))
                };
            }
            let r = find(&mut root, i as u32) as usize;
            if which[r] == GONE {
                which[r] = parts.len() as u32;
                parts.push(State {
                    vars: vec![],
                    dom: vec![],
                    gain: vec![],
                    cons: vec![],
                    pairs: vec![],
                });
            }
            let part = &mut parts[which[r] as usize];
            part.vars.push(v);
            part.dom.push(m);
            part.gain.push(gain);
        }
        for c in st.cons {
            let mut v = 0;
            c.any(|u| {
                v = u;
                true
            });
            let r = find(&mut root, self.place[v as usize]);
            // What is implied anyway must not tie parts together.
            let apart = |u: u32| {
                let i = self.place[u as usize];
                !used[i as usize] || find(&mut root, i) != r
            };
            if !c.implied() || !c.any(apart) {
                parts[which[r as usize] as usize].cons.push(c);
            }
        }
        for p in st.pairs {
            let r = find(&mut root, self.place[p.a as usize]) as usize;
            parts[which[r] as usize].pairs.push(p);
        }
        parts
    }

    fn part(&mut self, mut st: State<W>, cap: Option<i64>) -> Result<W> {
        for (i, &v) in st.vars.iter().enumerate() {
            self.place[v as usize] = i as u32;
        }
        if W::LEAST && st.cons.iter().any(Con::is_det) {
            if let Some(w) = self.spread(&st, cap)? {
                return Ok(w);
            }
            for c in &mut st.cons {
                if let Con::Form(f) = c {
                    let get = |v: u32| st.dom[self.place[v as usize] as usize];
                    let steps = form::known(&f.steps, get, true);
                    let steps = steps.unwrap_or_else(|n| vec![Step::Sum(n, vec![])]);
                    *f = Rc::new(Form::new(f.op, f.rhs, steps));
                }
            }
            return self.solve(st, cap, None);
        }
        let net = self.net(&st);
        // Naming a small part costs more than solving it.
        let small = st.dom.iter().try_fold(1u32, |n, m| {
            n.checked_mul(m.count_ones()).filter(|&n| n < 64)
        });
        let (key, rank) = if small.is_some() {
            (None, vec![])
        } else {
            self.spend(net.size() / 1024)?;
            let (key, rank) = net.name(None, &[]);
            if let Some(k) = self.memo.get(&key[..]) {
                let v = k.value.cost();
                if k.exact || cap.zip(v).is_some_and(|(c, v)| v >= c) {
                    self.hits += 1;
                    let over = !k.exact || cap.zip(v).is_some_and(|(c, v)| v >= c);
                    return Ok(if over { W::none() } else { k.value.clone() });
                }
            }
            (Some(key), rank)
        };
        let before = self.steps;
        let sweep = (st.vars.iter().enumerate())
            .map(|(i, &v)| (self.rank.get(v as usize).copied().unwrap_or(GONE), i))
            .min()
            .filter(|r| r.0 != GONE);
        let ways = match sweep {
            Some((_, i)) if self.way == 0 => bits(st.dom[i]).map(|p| (i as u32, 1 << p)).collect(),
            _ => {
                let step = |i: u32| self.first[st.vars[i as usize] as usize];
                let all = 0..if self.way == name::SHARE {
                    st.vars.len() as u32
                } else {
                    0
                };
                let now = all.map(step).min();
                net.choose(&rank, self.way, |i| now.is_none_or(|n| step(i) == n))
            }
        };
        // Unknowns that can change places need only one of them tried.
        let mut kinds: Vec<(u32, Mask, u32)> = vec![];
        for (i, m) in ways {
            let twin = |k: &&mut (u32, Mask, u32)| {
                k.1 == m && k.0 != i && net.twin(k.0, i) && self.alike(&st, k.0, i)
            };
            match kinds.iter_mut().find(twin) {
                Some(k) => k.2 += 1,
                None => kinds.push((i, m, 1)),
            }
        }
        let price = |&(i, m, _): &(u32, Mask, u32)| {
            let g = st.gain[i as usize].as_ref();
            g.and_then(|g| g[first(m)].cost()).unwrap_or(0)
        };
        if W::LEAST {
            kinds.sort_by_key(price);
        }
        let mut total = W::none();
        let mut room = cap;
        for &(i, m, n) in &kinds {
            let mut next = st.clone();
            next.dom[i as usize] &= m;
            let w = self.solve(next, room, Some(i as usize))?;
            total.add(&if n > 1 { w.repeat(n) } else { w });
            if W::LEAST {
                if let Some(v) = total.cost() {
                    room = Some(room.map_or(v, |r| r.min(v)));
                    if v == 0 {
                        break;
                    }
                }
            }
        }
        if let Some(key) = key {
            let exact = !W::LEAST || cap.is_none() || !total.is_none();
            let value = if exact {
                total.clone()
            } else {
                W::worth(cap.unwrap())
            };
            self.store(key, value, exact, self.steps - before);
        }
        Ok(total)
    }

    /// Does every condition stay the same when the two change places?
    fn alike(&self, st: &State<W>, i: u32, j: u32) -> bool {
        let (i, j) = (i as usize, j as usize);
        let (a, b, m) = (st.vars[i], st.vars[j], st.dom[i]);
        fn same<T: PartialEq>(x: Option<&T>, y: Option<&T>, eq: impl Fn(&T, &T) -> bool) -> bool {
            match (x, y) {
                (None, None) => true,
                (Some(x), Some(y)) => eq(x, y),
                _ => false,
            }
        }
        if m != st.dom[j] || st.gain[i] != st.gain[j] {
            return false;
        }
        let mut near: Vec<(u32, Vec<Mask>)> = vec![];
        let mut far = near.clone();
        for p in &st.pairs {
            for (v, near) in [(a, &mut near), (b, &mut far)] {
                if p.a == v || p.b == v {
                    let turn = if p.a == v { p.ok.clone() } else { p.back() };
                    let at = |i: usize| turn.get(i).copied().unwrap_or(0);
                    let to = if p.a == v { p.b } else { p.a };
                    let d = st.dom[self.place[to as usize] as usize];
                    near.push((to, bits(m).map(|i| at(i) & d).collect()));
                }
            }
        }
        near == far
            && st.cons.iter().all(|c| match c {
                Con::Row(r) => {
                    let find = |v: u32| r.terms.iter().find(|t| t.0 == v).map(|t| &t.1);
                    same(find(a), find(b), |x, y| bits(m).all(|p| x[p] == y[p]))
                }
                Con::Group(g) => {
                    let find = |v: u32| g.terms.iter().find(|t| t.0 == v).map(|t| &t.1);
                    same(find(a), find(b), |x, y| bits(m).all(|p| x[p] == y[p]))
                }
                c => !c.any(|v| v == a || v == b),
            })
    }

    // The table is a memory aid. When it is full, forget what was cheapest
    // to find.
    fn store(&mut self, key: Box<[u8]>, value: W, exact: bool, steps: usize) {
        let bytes = |k: &[u8]| k.len() + 96;
        let size = bytes(&key);
        let limit = self.usage.limits.table_bytes - self.held;
        if size > limit / 4 {
            return;
        }
        if self.live + size > limit {
            let mut costs: Vec<usize> = self.memo.values().map(|k| k.steps).collect();
            let mid = costs.len() / 2;
            let (_, &mut line, _) = costs.select_nth_unstable(mid);
            self.memo.retain(|_, k| k.steps > line);
            self.live = self.memo.keys().map(|k| bytes(k)).sum();
            if self.live > limit / 2 {
                self.memo.clear();
                self.live = 0;
            }
        }
        let known = Known {
            value,
            exact,
            steps,
        };
        if self.memo.insert(key, known).is_none() {
            self.live += size;
        }
        let _ = self.usage.table(self.live + self.held);
    }
}

/// Put a pair in its place. Two about the same unknowns become one.
fn insert(pairs: &mut Vec<(Rc<Pair>, u32)>, p: Pair) {
    let p = p.turned();
    match pairs.binary_search_by_key(&(p.a, p.b), |q| (q.0.a, q.0.b)) {
        Ok(i) => {
            let ok = pairs[i]
                .0
                .ok
                .iter()
                .zip(&p.ok)
                .map(|(x, y)| x & y)
                .collect();
            pairs[i] = (Rc::new(Pair { ok, ..p }), 0);
        }
        Err(i) => pairs.insert(i, (Rc::new(p), 0)),
    }
}

/// The positions of one unknown, sorted into those that behave alike.
struct Kinds {
    dom: Mask,
    class: Vec<u32>,
    count: u32,
}
impl Kinds {
    fn new(dom: Mask) -> Self {
        Self {
            dom,
            class: vec![0; dom.count_ones() as usize],
            count: u32::from(dom != 0),
        }
    }
    fn alike(&self) -> bool {
        (self.count as usize) < self.class.len()
    }
    fn split(&mut self, mut key: impl FnMut(usize) -> Mask) {
        if !self.alike() {
            return;
        }
        let mut seen: Vec<(u32, Mask)> = Vec::with_capacity(self.class.len());
        for (c, p) in self.class.iter_mut().zip(bits(self.dom)) {
            let k = (*c, key(p));
            let old = seen.iter().position(|s| *s == k);
            *c = old.unwrap_or_else(|| {
                seen.push(k);
                seen.len() - 1
            }) as u32;
        }
        self.count = seen.len() as u32;
    }
    fn of(&self, kind: u32) -> Mask {
        let same = self
            .class
            .iter()
            .zip(bits(self.dom))
            .filter(|c| *c.0 == kind);
        same.fold(0, |s, (_, p)| s | 1 << p)
    }
}

impl<W: Weight> State<W> {
    /// What some positions of one unknown weigh together.
    fn weigh(&self, i: usize, m: Mask) -> W {
        let mut w = W::none();
        for p in bits(m) {
            match &self.gain[i] {
                None => w.add(&W::unit()),
                Some(g) => w.add(&g[p]),
            }
        }
        w
    }
}

/// Add a term. Two terms of the same unknown become one.
fn add(terms: &mut Vec<(u32, List)>, v: u32, xs: List) {
    match terms.iter_mut().find(|t| t.0 == v) {
        Some(t) => {
            let n = t.1.len().max(xs.len());
            let get = |l: &List, i: usize| l.get(i).copied().unwrap_or(0);
            t.1 = (0..n).map(|i| get(&t.1, i) + get(&xs, i)).collect();
        }
        None => terms.push((v, xs)),
    }
}
