//! One order of the unknowns for all choices. They are settled one after
//! the other, and of each choice only that is kept which it leaves of the
//! conditions on the later ones. Choices that leave the same go on as one.
//! Good where few conditions are open at a time, or where it matters which
//! values are taken but not by whom.
use super::{
    bits, blocks::Blocks, first, Con, Field, Fun, Group, Links, List, Mask, Op, Out, Pair, Rc,
    Result, Row, Solver, State, Step, Table, Weight, GONE, TURN,
};
use std::collections::HashMap;

/// A condition with at most so many combinations of values is a list of the
/// allowed ones. Two conditions that say the same are then the same.
const LISTED: usize = 1 << 13;
/// The same where only the order of the values counts. Lists are few there.
const RANKED: usize = 1 << 20;
/// Making them takes at most so many small steps.
const MOST: usize = 1 << 24;
/// So many small steps are one unit of work.
pub(super) const TOIL: usize = 1 << 12;
/// What is left of a condition: nothing, no way to meet it, or not known yet.
const ALL: u32 = GONE;
const NONE: u32 = GONE - 1;
const NEW: u32 = GONE - 2;

/// A condition on the unknowns of one scope: the scope, then what is left.
type Fact = u64;
fn fact(scope: u32, left: u32) -> Fact {
    u64::from(scope) << 32 | u64::from(left)
}
fn parts(f: Fact) -> (u32, u32) {
    ((f >> 32) as u32, f as u32)
}
/// So many positions the list of values has.
pub(super) fn wide(m: Mask) -> usize {
    128 - m.leading_zeros() as usize
}

/// What is left of a condition. It does not name its unknowns, only their
/// number in the scope counts.
#[derive(PartialEq, Eq, Hash)]
enum Left {
    /// The allowed combinations. The first unknown counts most.
    List(Box<[u8]>, Box<[u64]>),
    /// The terms from this tail on have so much to add.
    Sum(u32, i64),
    /// So many unknowns of the web are settled. Points that are joined have
    /// the same number. The top bit marks the ones that have to be joined.
    Web(u32, u32, Box<[u8]>),
    /// Any other condition, spelled out.
    Other(Box<[u64]>),
}

/// The terms of a sum from one on.
struct Tail {
    op: Op,
    xs: List,
    base: Mask,
    next: u32,
    count: usize,
    ends: (i64, i64),
}

/// Points and the pairs of them that each unknown can choose.
struct Web {
    joined: bool,
    /// The positions of the unknown of each step, and its pairs.
    base: Vec<Mask>,
    steps: Vec<Vec<(u8, u8, Mask)>>,
    /// The points that matter before each step.
    live: Vec<Vec<u8>>,
}

/// Labels that are all different, by the place of the unknown in the order.
struct Team {
    terms: Vec<(u32, Rc<[u16]>)>,
    /// Every position is its own label.
    plain: bool,
}

/// The unknowns take different labels, and of these only the order counts.
/// Then the labels that are left get new numbers after each choice.
#[derive(Default)]
struct Ranks {
    /// All of the first so many labels.
    all: Vec<u32>,
    /// What a condition is by the order of the labels, if it is only that.
    known: HashMap<u32, Option<u32>>,
    /// The conditions that begin at each unknown, by the number of labels.
    begin: Vec<HashMap<usize, Rc<[Fact]>>>,
    /// A condition when so many labels are left.
    fewer: HashMap<(u32, usize), u32>,
    /// The labels of the choice at hand that stay.
    stay: u32,
    /// Give new numbers now?
    on: bool,
}

#[derive(Default)]
struct Line {
    base: Vec<Mask>,
    /// The domains without any condition, and those of the choice at hand.
    full: Vec<u32>,
    now: Vec<u32>,
    moved: Vec<bool>,
    scopes: Vec<Box<[u32]>>,
    tail: Vec<u32>,
    seats: HashMap<Box<[u32]>, u32>,
    left: Vec<Rc<Left>>,
    ids: HashMap<Rc<Left>, u32>,
    /// The mask if this is about one unknown.
    mask: Vec<Mask>,
    after: Vec<Box<[u32]>>,
    /// Several conditions that take the place of one.
    many: Vec<Vec<(Vec<u32>, u32)>>,
    others: HashMap<u32, (Con, Vec<Mask>)>,
    both: HashMap<(u32, u32), u32>,
    fits: HashMap<Box<[u32]>, u32>,
    tails: Vec<Tail>,
    tail_ids: HashMap<Vec<u64>, u32>,
    sums: HashMap<(u32, i64), u32>,
    webs: Vec<Web>,
    teams: Vec<Team>,
    begin: Vec<Vec<Fact>>,
    /// The longest list.
    most: usize,
    ranks: Option<Ranks>,
    fresh: Vec<Fact>,
    touched: Vec<(u32, u32)>,
    key: Vec<Fact>,
    look: Vec<u32>,
    toil: usize,
    bytes: usize,
}

impl Line {
    fn new(base: Vec<Mask>, most: usize) -> Self {
        let n = base.len();
        let mut l = Self {
            most,
            moved: vec![false; n],
            begin: vec![vec![]; n],
            ..Self::default()
        };
        for (u, &m) in base.iter().enumerate() {
            let id = l.domain(m, m);
            l.full.push(id);
            l.seat(&[u as u32]);
        }
        l.now = l.full.clone();
        l.base = base;
        l
    }

    fn put(&mut self, left: Left, size: usize) -> u32 {
        if let Some(&id) = self.ids.get(&left) {
            return id;
        }
        let id = self.left.len() as u32;
        self.mask.push(match &left {
            Left::List(sizes, ok) if sizes.len() == 1 => {
                Mask::from(ok[0]) | ok.get(1).map_or(0, |&w| Mask::from(w) << 64)
            }
            _ => 0,
        });
        self.bytes += 160 + 4 * size;
        self.bytes += match &left {
            Left::List(_, ok) => 8 * ok.len(),
            Left::Sum(..) => 0,
            Left::Web(_, _, of) => of.len(),
            Left::Other(words) => 16 * words.len(),
        };
        let left = Rc::new(left);
        self.left.push(left.clone());
        self.after.push(vec![NEW; size].into());
        self.ids.insert(left, id);
        id
    }

    /// The condition that one unknown is in this set.
    fn domain(&mut self, m: Mask, base: Mask) -> u32 {
        let size = wide(base);
        let words = [m as u64, (m >> 64) as u64];
        let ok = words[..size.div_ceil(64)].into();
        self.put(Left::List([size as u8].into(), ok), 0)
    }

    fn seat(&mut self, scope: &[u32]) -> u32 {
        if let Some(&s) = self.seats.get(scope) {
            return s;
        }
        let tail = match scope {
            [_, rest @ ..] if !rest.is_empty() => self.seat(rest),
            _ => GONE,
        };
        let s = self.scopes.len() as u32;
        self.scopes.push(scope.into());
        self.tail.push(tail);
        self.seats.insert(scope.into(), s);
        self.bytes += 96 + 8 * scope.len();
        s
    }

    /// The allowed combinations of a condition on unknowns with these values.
    fn list(&mut self, base: &[Mask], mut holds: impl FnMut(&[usize]) -> bool) -> u32 {
        let sizes: Box<[u8]> = base.iter().map(|&m| wide(m) as u8).collect();
        let all = sizes.iter().map(|&s| s as usize).product::<usize>();
        let mut ok = vec![0u64; all.div_ceil(64)];
        let mut at: Vec<usize> = base.iter().map(|&m| first(m)).collect();
        let (mut some, mut full) = (false, true);
        loop {
            self.toil += 2;
            if holds(&at) {
                let i = at
                    .iter()
                    .zip(&*sizes)
                    .fold(0, |i, (p, &s)| i * s as usize + p);
                ok[i / 64] |= 1 << (i % 64);
                some = true;
            } else {
                full = false;
            }
            let mut k = at.len();
            loop {
                if k == 0 {
                    return match (some, full) {
                        (false, _) => NONE,
                        (_, true) => ALL,
                        _ => self.put(Left::List(sizes.clone(), ok.into()), sizes[0] as usize),
                    };
                }
                k -= 1;
                let later = base[k] & !(Mask::MAX >> (127 - at[k]));
                if later != 0 {
                    at[k] = first(later);
                    break;
                }
                at[k] = first(base[k]);
            }
        }
    }

    /// What these terms leave of a condition on their sum.
    fn sum(&mut self, tail: u32, rest: i64, op: Op) -> u32 {
        if tail == GONE {
            return if op.holds(0, rest) { ALL } else { NONE };
        }
        let t = &self.tails[tail as usize];
        let (lo, hi) = t.ends;
        match op {
            Op::AtMost if hi <= rest => return ALL,
            Op::AtMost if lo > rest => return NONE,
            Op::Equal | Op::Differ if rest < lo || rest > hi || lo == hi => {
                let met = lo == rest && lo == hi;
                return if met == (op == Op::Equal) { ALL } else { NONE };
            }
            _ => {}
        }
        let size = t.xs.len();
        if t.count > 2 {
            return self.put(Left::Sum(tail, rest), size);
        }
        if let Some(&c) = self.sums.get(&(tail, rest)) {
            return c;
        }
        let c = if t.count == 1 {
            let (xs, base) = (t.xs.clone(), t.base);
            let keep = bits(base).filter(|&p| op.holds(xs[p], rest));
            let m = keep.fold(0, |m, p| m | 1 << p);
            self.unary(m, base)
        } else {
            let u = &self.tails[t.next as usize];
            let (xs, ys, base) = (t.xs.clone(), u.xs.clone(), [t.base, u.base]);
            self.list(&base, |at| op.holds(xs[at[0]] + ys[at[1]], rest))
        };
        self.sums.insert((tail, rest), c);
        self.bytes += 48;
        c
    }

    fn unary(&mut self, m: Mask, base: Mask) -> u32 {
        match m {
            0 => NONE,
            _ if m == base => ALL,
            _ => self.domain(m, base),
        }
    }

    /// What is left once the first unknown of the scope is settled.
    fn next(&mut self, c: u32, p: usize) -> u32 {
        let known = self.after[c as usize][p];
        if known != NEW {
            return known;
        }
        self.toil += 32;
        let left = self.left[c as usize].clone();
        let new = match &*left {
            Left::List(sizes, ok) => {
                let width: usize = sizes[1..].iter().map(|&s| s as usize).product();
                let from = p * width;
                let mut part = vec![0u64; width.div_ceil(64)];
                for (k, w) in part.iter_mut().enumerate() {
                    let (i, s) = ((from + 64 * k) / 64, (from + 64 * k) % 64);
                    *w = ok.get(i).copied().unwrap_or(0) >> s;
                    if s > 0 {
                        *w |= ok.get(i + 1).copied().unwrap_or(0) << (64 - s);
                    }
                }
                if width % 64 > 0 {
                    *part.last_mut().unwrap() &= (1 << (width % 64)) - 1;
                }
                if part.iter().all(|&w| w == 0) {
                    NONE
                } else {
                    let size = sizes[1] as usize;
                    self.put(Left::List(sizes[1..].into(), part.into()), size)
                }
            }
            &Left::Sum(tail, rest) => {
                let t = &self.tails[tail as usize];
                let (next, op, rest) = (t.next, t.op, rest - t.xs[p]);
                self.sum(next, rest, op)
            }
            Left::Web(web, k, of) => self.weave(*web, *k as usize, of, p),
            Left::Other(_) => {
                self.many.push(vec![]);
                let at = self.many.len() - 1;
                match self.reduce(c, p) {
                    None => NONE,
                    Some(new) => {
                        self.many[at] = new;
                        at as u32
                    }
                }
            }
        };
        self.after[c as usize][p] = new;
        new
    }

    /// Choose the pairs of one step. Then forget the points without later
    /// pairs.
    fn weave(&mut self, web: u32, k: usize, of: &[u8], p: usize) -> u32 {
        let w = &self.webs[web as usize];
        let mut of = of.to_vec();
        let seat = |x: u8| w.live[k].binary_search(&x).unwrap();
        for &(a, b, _) in w.steps[k].iter().filter(|s| s.2 >> p & 1 == 1) {
            let (a, b) = (of[seat(a)], of[seat(b)]);
            if a & 127 != b & 127 {
                let need = (a | b) & 128;
                let into = a & 127 | need;
                of.iter_mut()
                    .filter(|x| **x & 127 == a & 127 || **x & 127 == b & 127)
                    .for_each(|x| *x = into);
            } else if !w.joined {
                return NONE;
            }
        }
        self.woven(web, k + 1, &of, k)
    }

    /// Give the numbers of the points anew, for the points that still matter.
    fn woven(&mut self, web: u32, k: usize, of: &[u8], from: usize) -> u32 {
        let w = &self.webs[web as usize];
        let live = &w.live[k];
        let keep = |i: usize| live.binary_search(&w.live[from][i]).is_ok();
        if w.joined {
            // How many groups have to be joined, and can they still be?
            let mut need: Vec<u8> = of.iter().copied().filter(|x| x & 128 > 0).collect();
            need.sort_unstable();
            need.dedup();
            if need.len() < 2 {
                return ALL;
            }
            let open = |x: &u8| (0..of.len()).any(|i| of[i] == *x && keep(i));
            if !need.iter().all(open) {
                return NONE;
            }
        }
        if live.is_empty() {
            return ALL;
        }
        let mut names: Vec<u8> = vec![];
        let mut new = Vec::with_capacity(live.len());
        for (i, x) in of.iter().enumerate() {
            if keep(i) {
                let name = names.iter().position(|y| y == x).unwrap_or(names.len());
                if name == names.len() {
                    names.push(*x);
                }
                new.push(name as u8 | x & 128);
            }
        }
        if k + 1 == w.steps.len() {
            // About one unknown, so this is a list of its positions.
            let m = w.base[k];
            let met: Vec<usize> = bits(m)
                .filter(|&p| self.weave(web, k, &new, p) == ALL)
                .collect();
            return self.unary(met.iter().fold(0, |m, p| m | 1 << p), m);
        }
        let size = wide(w.base[k]);
        self.put(Left::Web(web, k as u32, new.into()), size)
    }

    /// The conditions that take the place of this one. None if nothing is
    /// possible.
    fn reduce(&mut self, c: u32, p: usize) -> Option<Vec<(Vec<u32>, u32)>> {
        let (con, base) = &self.others[&c];
        let (con, base) = (con.clone(), base.clone());
        let place: Vec<u32> = (0..base.len() as u32).collect();
        let mut dom = base.clone();
        dom[0] = 1 << p;
        let mut when = vec![0; base.len()];
        let (mut cons, mut pairs) = (vec![con], vec![]);
        loop {
            let before = dom.clone();
            let mut out = Out::default();
            let mut f = Field {
                place: &place,
                dom: &mut dom,
                when: &mut when,
                clock: 1,
            };
            for c in &cons {
                let sound = match c {
                    Con::Row(r) => r.revise(&mut f, &mut out),
                    Con::Table(t) => t.revise(&mut f, &mut out),
                    Con::Form(x) => x.revise(&mut f, &mut out),
                    _ => return None,
                };
                if !sound {
                    return None;
                }
            }
            self.toil += 256 + (out.toil << 11);
            pairs.append(&mut out.pairs);
            cons = out.cons;
            if dom == before {
                break;
            }
        }
        let mut new = vec![];
        for i in 1..base.len() {
            match self.unary(dom[i] & base[i], base[i]) {
                NONE => return None,
                ALL => {}
                c => new.push((vec![i as u32], c)),
            }
        }
        cons.extend(pairs.into_iter().map(|p| Con::Pair(Rc::new(p))));
        for c in cons.iter().filter(|c| !c.implied()) {
            // Conditions of these kinds never turn into another kind.
            if !self.cast(c, &base, &mut new).unwrap_or(true) {
                return None;
            }
        }
        Some(new)
    }

    /// Take up a condition. None if this kind is not known here, false if
    /// nothing meets it.
    fn cast(&mut self, con: &Con, base: &[Mask], out: &mut Vec<(Vec<u32>, u32)>) -> Option<bool> {
        let mut scope = vec![];
        con.each(|v| scope.push(v));
        scope.sort_unstable();
        scope.dedup();
        let own: Vec<Mask> = scope.iter().map(|&v| base[v as usize]).collect();
        let at = |v: u32| scope.binary_search(&v).unwrap();
        let ways = own.iter().fold(1usize, |n, &m| n.saturating_mul(wide(m)));
        let c = match con {
            Con::Pair(p) => {
                let swap = p.a > p.b;
                self.list(&own, |i| {
                    let (a, b) = if swap { (i[1], i[0]) } else { (i[0], i[1]) };
                    p.ok.get(a).is_some_and(|m| m >> b & 1 == 1)
                })
            }
            Con::Row(r) => {
                let mut terms: Vec<_> = r.terms.iter().collect();
                terms.sort_unstable_by_key(|t| t.0);
                if terms.windows(2).any(|t| t[0].0 == t[1].0) {
                    return None;
                }
                let mut tail = GONE;
                for ((_, xs), &m) in terms.iter().zip(&own).rev() {
                    tail = self.lead(r.op, xs, m, tail);
                }
                self.sum(tail, r.rhs, r.op)
            }
            Con::Table(_) | Con::Form(_) => {
                let mut words = spell(con, |v| at(v) as u64)?;
                words.extend(own.iter().flat_map(|&m| [m as u64, (m >> 64) as u64]));
                let words: Box<[u64]> = words.into();
                if ways > self.most {
                    let c = self.put(Left::Other(words), wide(own[0]));
                    let own = own.clone();
                    let con = renamed(con, |v| at(v) as u32);
                    self.others.entry(c).or_insert((con, own));
                    c
                } else {
                    self.listed(con, &own, words, at)
                }
            }
            _ => return None,
        };
        match c {
            NONE => return Some(false),
            ALL => {}
            c => out.push((scope, c)),
        }
        Some(true)
    }

    /// The list of a short condition. The same one is only read once.
    fn listed(
        &mut self,
        con: &Con,
        own: &[Mask],
        words: Box<[u64]>,
        at: impl Fn(u32) -> usize,
    ) -> u32 {
        // Spelled out it is known by the name of its list.
        let key = Left::Other(words);
        if let Some(&c) = self.ids.get(&key) {
            return c;
        }
        let c = match con {
            Con::Table(t) => self.list(own, |i| holds(t, &t.fun, |v| i[at(v)])),
            Con::Form(f) => {
                let mut regs = vec![];
                self.list(own, |i| f.op.holds(f.run(|v| i[at(v)], &mut regs), f.rhs))
            }
            _ => unreachable!(),
        };
        self.bytes += 64;
        self.ids.insert(Rc::new(key), c);
        c
    }

    /// Put one more term in front of the others.
    fn lead(&mut self, op: Op, xs: &List, base: Mask, next: u32) -> u32 {
        let mut key: Vec<u64> = vec![op as u64, next.into(), base as u64, (base >> 64) as u64];
        key.extend(xs.iter().map(|&x| x as u64));
        if let Some(&t) = self.tail_ids.get(&key) {
            return t;
        }
        let (lo, hi) = super::ends(xs, base);
        let (count, ends) = match self.tails.get(next as usize) {
            Some(t) => (t.count + 1, (t.ends.0 + lo, t.ends.1 + hi)),
            None => (1, (lo, hi)),
        };
        self.bytes += 160 + 16 * xs.len();
        self.tails.push(Tail {
            op,
            xs: xs.clone(),
            base,
            next,
            count,
            ends,
        });
        let t = self.tails.len() as u32 - 1;
        self.tail_ids.insert(key, t);
        t
    }

    /// Take up the conditions of a part, with unknowns by their place in the
    /// order. None if one is of a kind not known here.
    fn start(&mut self, con: &Con) -> Option<bool> {
        match con {
            Con::Group(g) => {
                let mut terms = g.terms.clone();
                terms.sort_by_key(|t| t.0);
                if terms.windows(2).any(|t| t[0].0 == t[1].0) {
                    return None;
                }
                let own = |t: &(u32, Rc<[u16]>)| (0..t.1.len()).all(|i| t.1[i] as usize == i);
                let plain = terms.iter().all(own);
                self.teams.push(Team { terms, plain });
                Some(true)
            }
            Con::Links(l) => {
                if l.directed || l.needed.len() > 127 {
                    return None;
                }
                Some(self.web(l))
            }
            _ => {
                let base = std::mem::take(&mut self.base);
                let mut out = vec![];
                let sound = self.cast(con, &base, &mut out);
                self.base = base;
                for (scope, mut c) in out {
                    if self.ranks.is_some() {
                        c = self.order_of(c)?;
                    }
                    if c != ALL {
                        let s = self.seat(&scope);
                        self.begin[scope[0] as usize].push(fact(s, c));
                    }
                }
                sound
            }
        }
    }

    fn web(&mut self, l: &Links) -> bool {
        let mut scope: Vec<u32> = l.pairs.iter().map(|p| p.by).collect();
        scope.sort_unstable();
        scope.dedup();
        let of = |s: &u32| {
            let own = l.pairs.iter().filter(|p| p.by == *s);
            own.map(|p| (p.a as u8, p.b as u8, p.yes)).collect()
        };
        // Before the first step every point matters.
        let steps: Vec<Vec<_>> = std::iter::once(vec![])
            .chain(scope.iter().map(of))
            .collect();
        let mut live: Vec<Vec<u8>> = vec![vec![]];
        for s in steps[1..].iter().rev() {
            let mut now = live.last().unwrap().clone();
            now.extend(s.iter().flat_map(|p| [p.0, p.1]));
            now.sort_unstable();
            now.dedup();
            live.push(now);
        }
        live.push((0..l.needed.len() as u8).collect());
        live.reverse();
        let mut names: Vec<u8> = (0..l.needed.len() as u8).collect();
        for &(a, b) in &l.fixed {
            let (a, b) = (names[a as usize], names[b as usize]);
            if a == b && !l.joined {
                return false;
            }
            names.iter_mut().filter(|x| **x == b).for_each(|x| *x = a);
        }
        for i in (0..names.len()).filter(|&i| l.needed[i]) {
            let own = names[i];
            let same = names.iter_mut().filter(|x| **x & 127 == own & 127);
            same.for_each(|x| *x |= 128);
        }
        let web = self.webs.len() as u32;
        let base = |&u: &u32| self.base[u as usize];
        self.webs.push(Web {
            joined: l.joined,
            base: std::iter::once(0).chain(scope.iter().map(base)).collect(),
            steps,
            live,
        });
        match self.woven(web, 1, &names, 0) {
            NONE => return false,
            ALL => {}
            c => {
                let s = self.seat(&scope);
                self.begin[scope[0] as usize].push(fact(s, c));
            }
        }
        true
    }

    /// Two lists for the same unknowns.
    fn meet(&mut self, a: u32, b: u32) -> u32 {
        if a == b {
            return a;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&c) = self.both.get(&key) {
            return c;
        }
        self.bytes += 32;
        let (x, y) = (self.left[a as usize].clone(), self.left[b as usize].clone());
        let (Left::List(sizes, x), Left::List(_, y)) = (&*x, &*y) else {
            unreachable!()
        };
        self.toil += 16 + x.len();
        let ok: Box<[u64]> = x.iter().zip(&**y).map(|(x, y)| x & y).collect();
        let c = if ok.iter().all(|&w| w == 0) {
            NONE
        } else {
            let size = if sizes.len() > 1 {
                sizes[0] as usize
            } else {
                0
            };
            self.put(Left::List(sizes.clone(), ok), size)
        };
        self.both.insert(key, c);
        c
    }

    /// Take out what the domains of the choice at hand exclude anyway.
    fn fit(&mut self, s: u32, c: u32) -> u32 {
        self.look.clear();
        self.look.push(c);
        let scope = &self.scopes[s as usize];
        let now = scope.iter().map(|&u| self.now[u as usize]);
        self.look.extend(now);
        let anew = self.ranks.as_ref().filter(|r| r.on).map(|r| r.stay);
        self.look.extend(anew);
        if let Some(&c) = self.fits.get(&self.look[..]) {
            return c;
        }
        let left = self.left[c as usize].clone();
        let Left::List(sizes, ok) = &*left else {
            unreachable!()
        };
        let doms: Vec<Mask> = (self.look[1..=sizes.len()].iter())
            .map(|&d| self.mask[d as usize])
            .collect();
        let sizes = sizes.clone();
        if let Some(stay) = anew {
            let c = self.anew(&sizes, ok, &doms, self.mask[stay as usize]);
            self.bytes += 64 + 4 * self.look.len();
            self.fits.insert(self.look[..].into(), c);
            return c;
        }
        let mut new = vec![0u64; ok.len()];
        let mut met = 0usize;
        for (k, &w) in ok.iter().enumerate() {
            let mut w = w;
            while w != 0 {
                let i = 64 * k + w.trailing_zeros() as usize;
                w &= w - 1;
                let mut rest = i;
                let inside = sizes.iter().zip(&doms).rev().all(|(&s, d)| {
                    let p = rest % s as usize;
                    rest /= s as usize;
                    d >> p & 1 == 1
                });
                if inside {
                    new[i / 64] |= 1 << (i % 64);
                    met += 1;
                }
            }
        }
        self.toil += 16 + ok.len();
        let all: usize = doms.iter().map(|d| d.count_ones() as usize).product();
        let c = if met == 0 {
            NONE
        } else if met == all {
            ALL
        } else {
            let size = sizes[0] as usize;
            self.put(Left::List(sizes, new.into()), size)
        };
        self.bytes += 64 + 4 * self.look.len();
        self.fits.insert(self.look[..].into(), c);
        c
    }

    /// Add a fact to the choice at hand. False if they exclude each other.
    fn take(&mut self, s: u32, c: u32) -> bool {
        match c {
            ALL => return true,
            NONE => return false,
            _ => {}
        }
        let u = s as usize;
        if u >= self.base.len() {
            self.fresh.push(fact(s, c));
            return true;
        }
        let old = self.now[u];
        let new = self.meet(old, c);
        if new == NONE {
            return false;
        }
        if new != old {
            if !self.moved[u] {
                self.moved[u] = true;
                self.touched.push((s, old));
            }
            self.now[u] = new;
        }
        true
    }

    /// Settle unknown `t` at position `p`. `turn` are the facts whose scope
    /// begins there, `stay` the others, `more` comes with this value in any
    /// case. False if nothing is left, else `key` is what is left.
    fn step(&mut self, t: usize, p: usize, turn: &[Fact], stay: &[Fact], more: &[Fact]) -> bool {
        self.fresh.clear();
        self.toil += 12 + 4 * (turn.len() + more.len()) + stay.len();
        let sound = self.settle(t, p, turn, stay, more);
        while let Some((u, old)) = self.touched.pop() {
            self.now[u as usize] = old;
            self.moved[u as usize] = false;
        }
        sound
    }

    fn settle(&mut self, t: usize, p: usize, turn: &[Fact], stay: &[Fact], more: &[Fact]) -> bool {
        for &f in more {
            let (s, c) = parts(f);
            if !self.take(s, c) {
                return false;
            }
        }
        for &f in turn {
            let (s, c) = parts(f);
            if (s as usize) < self.base.len() {
                if self.mask[c as usize] >> p & 1 == 0 {
                    return false;
                }
                continue;
            }
            let new = self.next(c, p);
            if new < NEW && matches!(&*self.left[c as usize], Left::Other(_)) {
                for k in 0..self.many[new as usize].len() {
                    let (own, c) = &self.many[new as usize][k];
                    let of = &self.scopes[s as usize];
                    let own: Vec<u32> = own.iter().map(|&i| of[i as usize]).collect();
                    let c = *c;
                    let s = self.seat(&own);
                    if !self.take(s, c) {
                        return false;
                    }
                }
            } else if !self.take(self.tail[s as usize], new) {
                return false;
            }
        }
        if !self.touched.is_empty() && !self.room(t) {
            return false;
        }
        self.key.clear();
        let anew = self.ranks.as_ref().is_some_and(|r| r.on);
        if anew {
            self.count_anew(t);
        } else {
            for u in t + 1..self.base.len() {
                if self.now[u] != self.full[u] {
                    self.key.push(fact(u as u32, self.now[u]));
                }
            }
        }
        // Both lists are sorted by scope. What is about the same unknowns
        // becomes one list.
        let mut fresh = std::mem::take(&mut self.fresh);
        fresh.sort_unstable();
        let (mut i, mut j) = (0, 0);
        let mut sound = true;
        while sound && (i < fresh.len() || j < stay.len()) {
            let s = match (fresh.get(i), stay.get(j)) {
                (Some(a), Some(b)) => a.min(b) >> 32,
                (a, b) => a.or(b).unwrap() >> 32,
            };
            let (mut list, mut look) = (ALL, anew);
            let from = self.key.len();
            while sound && fresh.get(i).is_some_and(|f| f >> 32 == s) {
                look = true;
                sound = self.join(fresh[i], &mut list);
                i += 1;
            }
            while sound && stay.get(j).is_some_and(|f| f >> 32 == s) {
                sound = self.join(stay[j], &mut list);
                j += 1;
            }
            if self.key.len() > from + 1 {
                self.key[from..].sort_unstable();
                self.key.dedup();
            }
            if sound && list != ALL {
                look |= (self.scopes[s as usize].iter()).any(|&u| self.moved[u as usize]);
                if look {
                    list = self.fit(s as u32, list);
                }
                match list {
                    NONE => sound = false,
                    ALL => {}
                    c => self.key.push(fact(s as u32, c)),
                }
            }
        }
        self.fresh = fresh;
        sound
    }

    fn join(&mut self, f: Fact, list: &mut u32) -> bool {
        let c = f as u32;
        if !matches!(&*self.left[c as usize], Left::List(..)) {
            self.key.push(f);
        } else if *list == ALL {
            *list = c;
        } else {
            *list = self.meet(*list, c);
        }
        *list != NONE
    }

    /// Are there enough labels for the later unknowns of each group?
    fn room(&self, t: usize) -> bool {
        self.teams.iter().all(|g| {
            let from = g.terms.partition_point(|x| x.0 as usize <= t);
            let later = &g.terms[from..];
            if !later.iter().any(|x| self.moved[x.0 as usize]) {
                return true;
            }
            let mut have: Mask = 0;
            for (u, labels) in later {
                let m = self.mask[self.now[*u as usize] as usize];
                if g.plain {
                    have |= m;
                } else {
                    for p in bits(m) {
                        if labels[p] > 127 {
                            return true;
                        }
                        have |= 1 << labels[p];
                    }
                }
            }
            have.count_ones() as usize >= later.len()
        })
    }

    /// What comes with position `p` of unknown `t` in any case. None if it
    /// is impossible.
    fn open(&mut self, t: usize, p: usize) -> Option<Vec<Fact>> {
        let mut more = vec![];
        for g in 0..self.teams.len() {
            let terms = &self.teams[g].terms;
            let Ok(at) = terms.binary_search_by_key(&(t as u32), |x| x.0) else {
                continue;
            };
            let label = terms[at].1[p];
            let later: Vec<(u32, Mask)> = terms[at + 1..]
                .iter()
                .map(|(u, xs)| {
                    let keep = bits(self.base[*u as usize]).filter(|&q| xs[q] != label);
                    (*u, keep.fold(0, |m, q| m | 1 << q))
                })
                .collect();
            for (u, m) in later {
                match self.unary(m, self.base[u as usize]) {
                    NONE => return None,
                    ALL => {}
                    c => more.push(fact(u, c)),
                }
            }
        }
        let begin = std::mem::take(&mut self.begin[t]);
        let sound = self.step(t, p, &begin, &[], &more);
        self.begin[t] = begin;
        sound.then(|| self.key.clone())
    }
}

/// The labels of a set that stay, by their new numbers.
fn closer(m: Mask, stay: Mask) -> Mask {
    bits(stay)
        .enumerate()
        .filter(|&(_, p)| m >> p & 1 == 1)
        .fold(0, |new, (k, _)| new | 1 << k)
}

impl Line {
    /// A line for conditions that only ask in which order the labels are.
    fn by_rank(n: usize, size: usize) -> Self {
        let mut l = Self::new(vec![Mask::MAX >> (128 - size); n], RANKED);
        let mut all = vec![NONE];
        for k in 1..=size {
            let m = Mask::MAX >> (128 - k);
            all.push(l.domain(m, m));
        }
        l.ranks = Some(Ranks {
            all,
            begin: vec![HashMap::new(); n],
            ..Ranks::default()
        });
        l
    }

    /// A condition by the order of the labels alone. None if there is more
    /// to it.
    fn order_of(&mut self, c: u32) -> Option<u32> {
        let r = self.ranks.as_ref().unwrap();
        if let Some(&new) = r.known.get(&c) {
            return new;
        }
        let new = self.by_order(c, wide(self.base[0]));
        self.ranks.as_mut().unwrap().known.insert(c, new);
        new
    }

    /// The same condition with all combinations that take a label twice,
    /// if it is the same for all labels in the same order.
    fn by_order(&mut self, c: u32, size: usize) -> Option<u32> {
        let left = self.left[c as usize].clone();
        let Left::List(sizes, ok) = &*left else {
            return None;
        };
        if sizes.len() < 2 || sizes.iter().any(|&s| s as usize != size) {
            return None;
        }
        let met = |at: &[usize]| {
            let i = at.iter().fold(0, |i, p| i * size + p);
            ok[i / 64] >> (i % 64) & 1 == 1
        };
        let mut sound = true;
        let mut least = vec![0; sizes.len()];
        let base = vec![Mask::MAX >> (128 - size); sizes.len()];
        let new = self.list(&base, |at| {
            for (k, p) in at.iter().enumerate() {
                if at[..k].contains(p) {
                    return true;
                }
                least[k] = at.iter().filter(|q| *q < p).count();
            }
            let is = met(at);
            sound &= is == met(&least);
            is
        });
        sound.then_some(new)
    }

    /// The conditions that begin at an unknown when so many labels are left.
    fn beginning(&mut self, t: usize, size: usize) -> Rc<[Fact]> {
        let known = self.ranks.as_ref().and_then(|r| r.begin[t].get(&size));
        if let Some(known) = known {
            return known.clone();
        }
        let first = Mask::MAX >> (128 - size);
        let mut new = vec![];
        for f in self.begin[t].clone() {
            let (s, c) = parts(f);
            let known = self.ranks.as_ref().unwrap().fewer.get(&(c, size));
            let less = known.copied().unwrap_or_else(|| {
                let left = self.left[c as usize].clone();
                let Left::List(sizes, ok) = &*left else {
                    unreachable!()
                };
                let less = self.anew(sizes, ok, &vec![first; sizes.len()], first);
                let r = self.ranks.as_mut().unwrap();
                r.fewer.insert((c, size), less);
                less
            });
            if less != ALL {
                new.push(fact(s, less));
            }
        }
        let new: Rc<[Fact]> = new.into();
        let r = self.ranks.as_mut().unwrap();
        r.begin[t].insert(size, new.clone());
        new
    }

    /// The part of a list for these domains, and for the labels that stay.
    fn anew(&mut self, sizes: &[u8], ok: &[u64], doms: &[Mask], stay: Mask) -> u32 {
        let size = stay.count_ones() as usize;
        let mut number = [0usize; 128];
        bits(stay).enumerate().for_each(|(k, p)| number[p] = k);
        let all: usize = sizes.iter().map(|_| size).product();
        let mut new = vec![0u64; all.div_ceil(64)];
        let mut met = 0usize;
        for (k, &w) in ok.iter().enumerate() {
            let mut w = w;
            while w != 0 {
                let mut rest = 64 * k + w.trailing_zeros() as usize;
                w &= w - 1;
                let (mut i, mut stride) = (0, 1);
                let inside = sizes.iter().zip(doms).rev().all(|(&s, d)| {
                    let p = rest % s as usize;
                    rest /= s as usize;
                    i += number[p] * stride;
                    stride *= size;
                    d >> p & 1 == 1
                });
                if inside {
                    new[i / 64] |= 1 << (i % 64);
                    met += 1;
                }
            }
        }
        self.toil += 16 + ok.len() + 2 * met;
        let whole: usize = doms.iter().map(|d| d.count_ones() as usize).product();
        if met == 0 {
            NONE
        } else if met == whole {
            ALL
        } else {
            let sizes: Box<[u8]> = sizes.iter().map(|_| size as u8).collect();
            self.put(Left::List(sizes, new.into()), size)
        }
    }

    /// Give new numbers to the labels that later unknowns can still take.
    fn count_anew(&mut self, t: usize) {
        let later = &self.now[t + 1..];
        let Some(&one) = later.first() else {
            self.key.push(0);
            return;
        };
        let size = wide(self.mask[self.full[t] as usize]);
        let (mut id, mut stay) = (one, self.mask[one as usize]);
        if later.iter().any(|&c| c != one) {
            stay = later.iter().fold(0, |m, &c| m | self.mask[c as usize]);
            id = self.domain(stay, Mask::MAX >> (128 - size));
        }
        let left = stay.count_ones() as usize;
        self.key.push(left as u64);
        for u in t + 1..self.base.len() {
            let c = self.now[u];
            if c != id {
                let m = closer(self.mask[c as usize], stay);
                let c = self.domain(m, Mask::MAX >> (128 - left));
                self.key.push(fact(u as u32, c));
            }
        }
        self.ranks.as_mut().unwrap().stay = id;
    }

    /// Set out from a state with so many labels.
    fn labels(&mut self, t: usize, size: usize) {
        let all = self.ranks.as_ref().unwrap().all[size];
        self.now[t..].fill(all);
        self.full[t..].fill(all);
    }

    /// As `open`, where only the order of the labels counts.
    fn open_anew(&mut self, t: usize, p: usize, size: usize) -> Option<Vec<Fact>> {
        let m = Mask::MAX >> (128 - size);
        let mut more = vec![];
        if t + 1 < self.base.len() {
            match self.unary(m & !(1 << p), m) {
                NONE => return None,
                c => more.extend((t as u32 + 1..self.base.len() as u32).map(|u| fact(u, c))),
            }
        }
        let begin = self.beginning(t, size);
        self.ranks.as_mut().unwrap().on = false;
        let sound = self.step(t, p, &begin, &[], &more);
        self.ranks.as_mut().unwrap().on = true;
        sound.then(|| self.key.clone())
    }
}

fn holds(t: &Table, fun: &Fun, at: impl Fn(u32) -> usize) -> bool {
    let pick = |&(v, m): &(u32, Mask)| if v == GONE { first(m) } else { at(v) };
    let n = t.slots.len() - 1;
    let (mut index, mut stride) = (0, 1);
    for (s, size) in t.slots[..n].iter().zip(&fun.sizes) {
        index += pick(s) * stride;
        stride *= size;
    }
    let (to, allowed) = t.slots[n];
    let value = fun.to[index] as usize;
    if to == GONE {
        allowed >> value & 1 == 1
    } else {
        at(to) == value
    }
}

/// A condition in full. Unknowns go by their number in its scope.
fn spell(con: &Con, at: impl Fn(u32) -> u64) -> Option<Vec<u64>> {
    let mut w: Vec<u64> = vec![];
    match con {
        Con::Table(t) => {
            w.extend([1, t.fun.id.into()]);
            for &(v, m) in &t.slots {
                if v == GONE {
                    w.extend([GONE.into(), m as u64, (m >> 64) as u64]);
                } else {
                    w.push(at(v));
                }
            }
        }
        Con::Form(f) => {
            w.extend([2, f.op as u64, f.rhs as u64]);
            for s in &f.steps {
                match s {
                    Step::Read(v, xs) => {
                        w.extend([3, at(*v), xs.len() as u64]);
                        w.extend(xs.iter().map(|&x| x as u64));
                    }
                    Step::Sum(c, ts) => {
                        w.extend([4, *c as u64, ts.len() as u64]);
                        w.extend(ts.iter().map(|t| t.0 as u64));
                    }
                    Step::Times(..) => w.push(5),
                    Step::Power(_, k) => w.extend([6, u64::from(*k)]),
                    Step::Most(..) => w.push(7),
                    Step::Fewest(..) => w.push(8),
                    Step::Rest(..) => w.push(9),
                    Step::Look(args, l) => w.extend([10, l.id.into(), args.len() as u64]),
                    Step::Det(_) => return None,
                }
                s.args(|a| w.push(a.into()));
            }
        }
        _ => return None,
    }
    Some(w)
}

/// The same condition on other unknowns.
fn renamed(con: &Con, at: impl Fn(u32) -> u32) -> Con {
    match con {
        Con::Pair(p) => Con::Pair(Rc::new(Pair {
            a: at(p.a),
            b: at(p.b),
            ok: p.ok.clone(),
        })),
        Con::Row(r) => {
            let terms = r.terms.iter().map(|(v, xs)| (at(*v), xs.clone()));
            Con::Row(Rc::new(Row::new(r.op, r.implied, r.rhs, terms.collect())))
        }
        Con::Group(g) => {
            let terms = g.terms.iter().map(|(v, xs)| (at(*v), xs.clone()));
            Con::Group(Rc::new(Group {
                terms: terms.collect(),
                labels: g.labels,
            }))
        }
        Con::Table(t) => {
            let to = |&(v, m): &(u32, Mask)| if v == GONE { (v, m) } else { (at(v), m) };
            Con::Table(Rc::new(Table {
                fun: t.fun.clone(),
                slots: t.slots.iter().map(to).collect(),
            }))
        }
        Con::Form(f) => {
            let steps = f.steps.iter().map(|s| match s {
                Step::Read(v, xs) => Step::Read(at(*v), xs.clone()),
                s => s.clone(),
            });
            Con::Form(Rc::new(super::Form::new(f.op, f.rhs, steps.collect())))
        }
        Con::Links(l) => {
            let mut l = (**l).clone();
            l.pairs.iter_mut().for_each(|p| p.by = at(p.by));
            Con::Links(Rc::new(l))
        }
    }
}

/// What is left, and the weight of all choices that leave it.
type Kept<W> = (Rc<[Fact]>, W);

/// One part on its way along one order of its unknowns. It can pause.
struct Walk<W> {
    line: Line,
    gain: Vec<Option<Rc<Vec<W>>>>,
    /// The least that the later unknowns cost.
    later: Vec<i64>,
    /// The unknown at hand, and the first choice that has not met it yet.
    t: usize,
    i: usize,
    /// What comes with each position, by the number of labels.
    ways: Vec<Vec<Option<Vec<Fact>>>>,
    now: Vec<Kept<W>>,
    next: Vec<Kept<W>>,
    index: HashMap<Rc<[Fact]>, u32>,
    /// The bytes of both lists and of all.
    sizes: (usize, usize),
    held: usize,
}

/// A question on its way along a line.
pub(super) struct Lines<W> {
    total: W,
    parts: Vec<State<W>>,
    /// The last part along each order that may suit it.
    walks: Vec<Walk<W>>,
    /// The same by blocks, if it has any. May a longer search find some?
    blocks: Option<Blocks>,
    look: bool,
    /// Has the last part been looked at?
    ready: bool,
}

pub(super) enum Track<W> {
    New,
    Open(Box<Lines<W>>),
    /// Some condition is of a kind that is not kept along the way, or there
    /// are too many different choices to remember.
    Shut,
}

impl<W: Weight> Walk<W> {
    fn new(line: Line, gain: Vec<Option<Rc<Vec<W>>>>, later: Vec<i64>, key: Rc<[Fact]>) -> Self {
        Self {
            line,
            gain,
            later,
            t: 0,
            i: 0,
            ways: vec![],
            now: vec![(key, W::unit())],
            next: vec![],
            index: HashMap::new(),
            sizes: (0, 0),
            held: 0,
        }
    }

    /// If all unknowns take different labels and only the order of these
    /// counts.
    fn by_rank(cons: &[Con], dom: &[Mask], toil: &mut usize) -> Option<Self> {
        let n = dom.len();
        let (mut groups, mut size) = (0, 0);
        for c in cons {
            match c {
                Con::Group(g) => {
                    let own = |t: &(u32, Rc<[u16]>)| (0..t.1.len()).all(|i| t.1[i] as usize == i);
                    if g.terms.len() != n || !g.terms.iter().all(own) {
                        return None;
                    }
                    size = g.terms.iter().map(|t| t.1.len()).min()?;
                    groups += 1;
                }
                Con::Links(_) => return None,
                _ => {}
            }
        }
        if groups != 1 || dom.iter().any(|&m| wide(m) > size) {
            return None;
        }
        let mut l = Line::by_rank(n, size);
        for c in cons {
            let sound = l.start(c).unwrap_or(false);
            if !sound || l.toil > MOST {
                *toil = l.toil;
                return None;
            }
        }
        l.begin.iter_mut().for_each(|b| b.sort_unstable());
        l.ranks.as_mut().unwrap().on = true;
        let mut key = vec![size as u64];
        for (u, &m) in dom.iter().enumerate() {
            match l.unary(m, Mask::MAX >> (128 - size)) {
                NONE => return None,
                ALL => {}
                c => key.push(fact(u as u32, c)),
            }
        }
        Some(Self::new(l, vec![None; n], vec![0; n + 1], key.into()))
    }
}

impl<W: Weight> Solver<'_, W> {
    /// The whole weight, found along a line. None if a turn of this length
    /// was not enough. The next one goes on from there.
    pub(super) fn along(
        &mut self,
        st: &State<W>,
        cap: Option<i64>,
        track: &mut Track<W>,
        slice: usize,
    ) -> Result<Option<W>> {
        self.stop = usize::MAX;
        if matches!(track, Track::New) {
            let mut st = self.whole.as_ref().unwrap_or(st).clone();
            let sound = self.tidy(&mut st, cap, None);
            let toil = std::mem::take(&mut self.toil);
            self.spend(toil)?;
            if !sound {
                return Ok(Some(W::none()));
            }
            let mut total = W::unit();
            let parts = self.split(st, &mut total);
            *track = Track::Open(Box::new(Lines {
                total,
                parts,
                walks: vec![],
                blocks: None,
                look: true,
                ready: false,
            }));
        }
        let Track::Open(q) = track else {
            return Ok(None);
        };
        // What is the most likely to settle a long search gets more time.
        let from = self.steps;
        let long = from + 8 * slice;
        while let Some(p) = q.parts.last() {
            for (i, &v) in p.vars.iter().enumerate() {
                self.place[v as usize] = i as u32;
            }
            if q.look {
                let mut toil = 0;
                let cap = slice.saturating_mul(TOIL);
                (q.blocks, q.look) = Blocks::new(p, &self.place, cap, &mut toil);
                self.pay(&mut toil)?;
            }
            if !std::mem::replace(&mut q.ready, true) {
                for order in self.line_orders(p) {
                    match self.walk(p, &order) {
                        None => {
                            *track = Track::Shut;
                            return Ok(None);
                        }
                        Some(None) => return Ok(Some(W::none())),
                        Some(Some(w)) => q.walks.push(w),
                    }
                }
            }
            let ranked = q.walks.iter().any(|w| w.line.ranks.is_some());
            let end = if ranked { long } else { from + slice };
            let last = q.parts.len() == 1;
            let room = cap.zip(q.total.cost()).filter(|_| last);
            let room = room.map(|(c, t)| c - t);
            let mut found = None;
            let mut k = 0;
            while k < q.walks.len() && found.is_none() {
                let ways = q.walks.len() - k;
                self.stop = self.steps + end.saturating_sub(self.steps) / ways;
                match self.go(&mut q.walks[k], room) {
                    Ok(None) => {
                        self.held -= q.walks.remove(k).held;
                        continue;
                    }
                    Ok(w) => found = w,
                    Err(e) if e == TURN => {}
                    Err(e) => return Err(e),
                }
                k += 1;
            }
            if let (Some(b), None) = (&mut q.blocks, &found) {
                // They know roughly how much is left to do.
                self.stop = match self.steps + b.need {
                    end if b.need <= 64 * slice => end.max(long),
                    _ => long,
                };
                match self.join(b) {
                    Ok(None) => self.held -= q.blocks.take().map_or(0, |b| b.held),
                    Ok(w) => found = w,
                    Err(e) if e == TURN => {}
                    Err(e) => return Err(e),
                }
            }
            self.stop = usize::MAX;
            match found {
                Some(w) if w.is_none() => return Ok(Some(w)),
                Some(w) => {
                    q.total = q.total.times(&w);
                    q.parts.pop();
                    q.walks.clear();
                    (q.blocks, q.look, q.ready) = (None, true, false);
                    self.held = 0;
                }
                None if q.walks.is_empty() && q.blocks.is_none() && !q.look => {
                    *track = Track::Shut;
                    return Ok(None);
                }
                None => return Ok(None),
            }
        }
        let past = cap.zip(q.total.cost()).is_some_and(|(c, t)| t >= c);
        Ok(Some(if past { W::none() } else { q.total.clone() }))
    }

    /// Get ready for one part. None if a condition is of a kind not known
    /// here, and nothing to walk if one cannot be met.
    fn walk(&self, p: &State<W>, order: &[u32]) -> Option<Option<Walk<W>>> {
        let n = p.vars.len();
        let mut level = vec![0; n];
        for (k, &i) in order.iter().enumerate() {
            level[i as usize] = k as u32;
        }
        let at = |v: u32| level[self.place[v as usize] as usize];
        let cons = p.cons.iter().filter(|c| !c.implied()).cloned();
        let cons = cons.chain(p.pairs.iter().map(|p| Con::Pair(p.clone())));
        let cons: Vec<Con> = cons.map(|c| renamed(&c, at)).collect();
        let dom: Vec<Mask> = order.iter().map(|&i| p.dom[i as usize]).collect();
        let mut toil = 0;
        if p.gain.iter().all(Option::is_none) {
            if let Some(w) = Walk::by_rank(&cons, &dom, &mut toil) {
                return Some(Some(w));
            }
        }
        let mut l = Line::new(dom, LISTED);
        l.toil = toil;
        for c in &cons {
            if !l.start(c)? {
                return Some(None);
            }
        }
        l.begin.iter_mut().for_each(|b| b.sort_unstable());
        let gain: Vec<_> = order.iter().map(|&i| p.gain[i as usize].clone()).collect();
        let mut later = vec![0i64; n + 1];
        for t in (0..n).rev() {
            let least = gain[t].as_ref().map_or(Some(0), |g| {
                bits(l.base[t]).filter_map(|p| g[p].cost()).min()
            });
            later[t] = later[t + 1] + least.unwrap_or(0);
        }
        Some(Some(Walk::new(l, gain, later, [].into())))
    }

    /// Go on with one part. None if that takes too much memory.
    fn go(&mut self, w: &mut Walk<W>, cap: Option<i64>) -> Result<Option<W>> {
        let n = w.gain.len();
        let (mut turn, mut stay) = (vec![], vec![]);
        while w.t < n {
            let (l, t) = (&mut w.line, w.t);
            while let Some((key, old)) = w.now.get(w.i) {
                let (mut size, mut key) = (0, &key[..]);
                if l.ranks.is_some() {
                    size = key[0] as usize;
                    key = &key[1..];
                    l.labels(t, size);
                }
                if w.ways.len() <= size {
                    w.ways.resize(size + 1, vec![]);
                }
                if w.ways[size].is_empty() {
                    let base = if size > 0 {
                        Mask::MAX >> (128 - size)
                    } else {
                        l.base[t]
                    };
                    w.ways[size] = (0..wide(base))
                        .map(|p| match size {
                            _ if base >> p & 1 == 0 => None,
                            0 => l.open(t, p),
                            _ => l.open_anew(t, p, size),
                        })
                        .collect();
                }
                let doms = key.partition_point(|&f| parts(f).0 < n as u32);
                for &f in &key[..doms] {
                    l.now[parts(f).0 as usize] = f as u32;
                }
                turn.clear();
                stay.clear();
                for &f in &key[doms..] {
                    let here = l.scopes[parts(f).0 as usize][0] as usize == t;
                    if here { &mut turn } else { &mut stay }.push(f);
                }
                let here = l.mask[l.now[t] as usize];
                for p in bits(here) {
                    let Some(more) = &w.ways[size][p] else {
                        continue;
                    };
                    let new = match &w.gain[t] {
                        Some(g) => old.times(&g[p]),
                        None => old.clone(),
                    };
                    let past = |c: i64| new.cost().is_some_and(|v| v + w.later[t + 1] >= c);
                    if cap.is_some_and(past) || !l.step(t, p, &turn, &stay, more) {
                        continue;
                    }
                    match w.index.get(&l.key[..]) {
                        Some(&i) => w.next[i as usize].1.add(&new),
                        None => {
                            let key: Rc<[Fact]> = l.key[..].into();
                            w.sizes.1 += 8 * key.len() + 144;
                            w.index.insert(key.clone(), w.next.len() as u32);
                            w.next.push((key, new));
                        }
                    }
                }
                for &f in &key[..doms] {
                    let u = parts(f).0 as usize;
                    l.now[u] = l.full[u];
                }
                w.i += 1;
                let bytes = l.bytes + w.sizes.0 + w.sizes.1;
                if !self.holds(&mut w.held, bytes) {
                    return Ok(None);
                }
                self.pay(&mut l.toil)?;
            }
            w.now = std::mem::take(&mut w.next);
            w.index = HashMap::new();
            w.sizes = (w.sizes.1, 0);
            w.ways.clear();
            (w.t, w.i) = (t + 1, 0);
        }
        self.spend(1)?;
        Ok(Some(w.now.pop().map_or(W::none(), |s| s.1)))
    }

    /// Walks can take half of the memory. What the other rules remember has
    /// to go for them.
    pub(super) fn room(&mut self) -> bool {
        let limit = self.usage.limits.table_bytes;
        if self.held > limit / 2 {
            return false;
        }
        if self.live + self.held > limit {
            self.memo.clear();
            self.live = 0;
        }
        self.usage.table(self.live + self.held).is_ok()
    }
}
