//! One order of the unknowns for all choices. They are settled one after
//! the other, and of each choice only that is kept which it leaves of the
//! conditions on the later ones. Choices that leave the same go on as one.
//! Good where few conditions are open at a time, or where it matters which
//! values are taken but not by whom.
use super::{
    bits, blocks::Blocks, find, first, map::Map, order::choices, Con, Field, Fun, Group, LinePart,
    Links, List, Mask, Op, Out, Pair, Rc, Result, Row, Solver, State, Step, Table, Weight,
    BAD_PLAN, GONE, TURN,
};
use std::mem::take;

#[path = "goal_parts_rank.rs"]
mod rank;
use rank::Ranks;

/// A condition with at most so many combinations of values is a list of the
/// allowed ones. Two conditions that say the same are then the same.
const LISTED: usize = 1 << 13;
/// Making them takes at most so many small steps.
const MOST: usize = 1 << 24;
/// So many small steps are one unit of work. Tests stop and go on often.
pub(super) const TOIL: usize = if cfg!(test) { 1 << 4 } else { 1 << 12 };
/// What is left of a condition: nothing, no way to meet it, or not known yet.
const ALL: u32 = GONE;
const NONE: u32 = GONE - 1;
const NEW: u32 = GONE - 2;
/// The number of all points that no later pair can reach.
const CLOSED: u8 = 127;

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
#[derive(Clone, PartialEq, Eq, Hash)]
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

/// What a condition says about single unknowns, by their number in the
/// scope, and what it says beyond that.
type Force = (Vec<(u32, Mask)>, u32);

/// The terms of a sum from one on.
struct Tail {
    op: Op,
    xs: List,
    base: Mask,
    next: u32,
    count: usize,
    ends: (i64, i64),
    /// The most that one of them can change the sum.
    swing: i64,
}

/// Points and the pairs of them that each unknown can choose.
struct Web {
    joined: bool,
    /// The positions of the unknown of each step, and its pairs (global vertex IDs).
    base: Vec<Mask>,
    steps: Vec<Vec<(u8, u8, Mask)>>,
    /// Same pairs indexed directly into `live[k]` to eliminate binary searches during DP.
    local_steps: Vec<Vec<(u8, u8, Mask)>>,
    /// The points that matter before each step.
    live: Vec<Vec<u8>>,
    /// For each transition `k -> k + 1`, the indices in `live[k]` that survive in `live[k + 1]`.
    survive: Vec<Vec<u8>>,
    /// Bitmask of indices in `live[k]` that survive into `live[k + 1]`.
    survive_mask: Vec<u128>,
}

/// Labels that are all different, by the place of the unknown in the order.
struct Team {
    terms: Vec<(u32, Rc<[u16]>)>,
    /// Every position is its own label.
    plain: bool,
}

#[derive(Default)]
struct Line {
    base: Vec<Mask>,
    /// The domains without any condition, and those of the choice at hand.
    full: Vec<u32>,
    now: Vec<u32>,
    moved: Vec<bool>,
    scopes: Vec<Box<[u32]>>,
    /// The first unknown of each scope, and the scope of the others.
    head: Vec<u32>,
    tail: Vec<u32>,
    seats: Map<Box<[u32]>, u32>,
    left: Vec<Rc<Left>>,
    ids: Map<Rc<Left>, u32>,
    /// The mask if this is about one unknown.
    mask: Vec<Mask>,
    after: Vec<Box<[u32]>>,
    force: Vec<Option<Rc<Force>>>,
    /// Several conditions that take the place of one.
    many: Vec<Vec<(Vec<u32>, u32)>>,
    others: Map<u32, (Con, Vec<Mask>)>,
    both: Map<(u32, u32), u32>,
    fits: Map<Box<[u32]>, u32>,
    tails: Vec<Tail>,
    tail_ids: Map<Vec<u64>, u32>,
    sums: Map<(u32, i64), u32>,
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
        self.force.push(None);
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
        self.head.push(scope[0]);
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

    /// The same for two unknowns, from the positions of the second that go
    /// with each one of the first.
    fn table(&mut self, base: [Mask; 2], with: impl Fn(usize) -> Mask) -> u32 {
        let [rows, width] = base.map(wide);
        let mut ok = vec![0u64; (rows * width).div_ceil(64)];
        let (mut some, mut full) = (false, true);
        for p in bits(base[0]) {
            let m = with(p) & base[1];
            some |= m != 0;
            full &= m == base[1];
            let (word, shift) = (p * width / 64, p * width % 64);
            let (low, rest) = (m << shift, m >> 1 >> (127 - shift));
            let words = [low as u64, (low >> 64) as u64, rest as u64];
            for (o, w) in ok[word..].iter_mut().zip(words) {
                *o |= w;
            }
        }
        self.toil += 2 * (base[0].count_ones() * base[1].count_ones()) as usize;
        match (some, full) {
            (false, _) => NONE,
            (_, true) => ALL,
            _ => self.put(
                Left::List([rows as u8, width as u8].into(), ok.into()),
                rows,
            ),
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
            let (m, base) = (op.within(&t.xs, t.base, rest), t.base);
            self.unary(m, base)
        } else {
            let u = &self.tails[t.next as usize];
            let (xs, ys, base) = (t.xs.clone(), u.xs.clone(), [t.base, u.base]);
            self.table(base, |p| op.within(&ys, base[1], rest - xs[p]))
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
        self.toil += 32 + 8 * of.len();
        let w = &self.webs[web as usize];
        let n = of.len();
        let mut buf = [0u8; 128];
        buf[..n].copy_from_slice(of);
        for &(ia, ib, mask) in &w.local_steps[k] {
            if mask >> p & 1 == 0 {
                continue;
            }
            let (a, b) = (buf[ia as usize], buf[ib as usize]);
            let (ga, gb) = (a & 127, b & 127);
            if ga != gb {
                let into = ga | ((a | b) & 128);
                for x in &mut buf[..n] {
                    let g = *x & 127;
                    if g == ga || g == gb {
                        *x = into;
                    }
                }
            } else if !w.joined {
                return NONE;
            }
        }
        self.woven(web, k + 1, &buf[..n], k)
    }

    /// Give the numbers of the points anew, for the points that still matter.
    fn woven(&mut self, web: u32, k: usize, of: &[u8], from: usize) -> u32 {
        let w = &self.webs[web as usize];
        let live = &w.live[k];
        let keep_mask = w.survive_mask[from];
        if w.joined {
            // How many groups have to be joined, and can they still be?
            let mut need_seen = 0u128;
            let mut need_open = 0u128;
            for (i, &x) in of.iter().enumerate() {
                if x & 128 > 0 {
                    let bit = 1u128 << (x & 127);
                    need_seen |= bit;
                    if (keep_mask >> i) & 1 != 0 {
                        need_open |= bit;
                    }
                }
            }
            if need_seen.count_ones() < 2 {
                return ALL;
            }
            if need_seen != need_open {
                return NONE;
            }
        }
        if live.is_empty() {
            return ALL;
        }
        let mut rename = [CLOSED; 128];
        let mut next_name = 0u8;
        let mut new = Vec::with_capacity(live.len());
        for &idx in &w.survive[from] {
            let x = of[idx as usize];
            if x == CLOSED {
                new.push(CLOSED);
            } else {
                let g = (x & 127) as usize;
                let name = if rename[g] == CLOSED {
                    let id = next_name;
                    next_name += 1;
                    rename[g] = id;
                    id
                } else {
                    rename[g]
                };
                new.push(name | (x & 128));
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

    /// Look at the pairs of a web that the domains of the choice at hand leave.
    /// Do they still join what has to be joined, or close any loop? Points
    /// without such a pair no longer matter.
    fn close(&mut self, s: u32, c: u32) -> u32 {
        let left = self.left[c as usize].clone();
        let &Left::Web(web, step, ref of) = &*left else {
            unreachable!()
        };
        let w = &self.webs[web as usize];
        let live = &w.live[step as usize];
        let mut group = [u32::from(CLOSED); 128];
        for (&x, &g) in live.iter().zip(&**of) {
            group[x as usize] = u32::from(g & 127);
        }
        let mut root: [u32; 128] = std::array::from_fn(|i| i as u32);
        let (mut open, mut loops, mut count) = (0u128, false, live.len());
        let steps = w.steps[step as usize..].iter();
        for (pairs, &u) in steps.zip(&*self.scopes[s as usize]) {
            let m = self.mask[self.now[u as usize] as usize];
            count += pairs.len();
            for &(a, b, _) in pairs.iter().filter(|p| p.2 & m != 0) {
                open |= 1 << a | 1 << b;
                let [a, b] = [a, b].map(|x| find(&mut root, group[x as usize]));
                loops |= a == b;
                root[a as usize] = b;
            }
        }
        self.toil += 8 + count / 4;
        if w.joined {
            let need = of.iter().filter(|x| **x & 128 > 0);
            let mut homes = need.map(|x| find(&mut root, u32::from(x & 127)));
            let home = homes.next();
            if homes.any(|h| Some(h) != home) {
                return NONE;
            }
        } else if !loops {
            return ALL;
        }
        let (mut names, mut next) = ([CLOSED; 128], 0);
        let anew = |(&x, &g): (&u8, &u8)| {
            if open >> x & 1 == 0 {
                return CLOSED;
            }
            let name = &mut names[(g & 127) as usize];
            if *name == CLOSED {
                (*name, next) = (next, next + 1);
            }
            *name | g & 128
        };
        let new: Box<[u8]> = live.iter().zip(&**of).map(anew).collect();
        if new == *of {
            return c;
        }
        let size = self.after[c as usize].len();
        self.put(Left::Web(web, step, new), size)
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
            Con::Pair(p) if p.a < p.b => self.table([own[0], own[1]], |a| p.with(a)),
            Con::Pair(p) => {
                let back = p.back();
                let with = |b| back.get(b).copied().unwrap_or(0);
                self.table([own[0], own[1]], with)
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
        let (lo, hi) = xs.ends(base);
        let (count, ends, swing) = match self.tails.get(next as usize) {
            Some(t) => {
                let ends = (t.ends.0 + lo, t.ends.1 + hi);
                (t.count + 1, ends, t.swing.max(hi - lo))
            }
            None => (1, (lo, hi), hi - lo),
        };
        self.bytes += 160 + 16 * xs.len();
        self.tails.push(Tail {
            op,
            xs: xs.clone(),
            base,
            next,
            count,
            ends,
            swing,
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
                let base = take(&mut self.base);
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
        let local_steps: Vec<Vec<(u8, u8, Mask)>> = steps
            .iter()
            .enumerate()
            .map(|(k, ps)| {
                ps.iter()
                    .map(|&(a, b, m)| {
                        (
                            live[k].binary_search(&a).unwrap() as u8,
                            live[k].binary_search(&b).unwrap() as u8,
                            m,
                        )
                    })
                    .collect()
            })
            .collect();
        let mut survive = Vec::with_capacity(live.len());
        let mut survive_mask = Vec::with_capacity(live.len());
        for from in 0..live.len() {
            let mut idxs = Vec::new();
            let mut mask = 0u128;
            if let Some(next_live) = live.get(from + 1) {
                for (i, &v) in live[from].iter().enumerate() {
                    if next_live.binary_search(&v).is_ok() {
                        idxs.push(i as u8);
                        mask |= 1u128 << i;
                    }
                }
            }
            survive.push(idxs);
            survive_mask.push(mask);
        }
        self.webs.push(Web {
            joined: l.joined,
            base: std::iter::once(0).chain(scope.iter().map(base)).collect(),
            steps,
            local_steps,
            live,
            survive,
            survive_mask,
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
        if (s as usize) < self.base.len() {
            let new = self.meet(self.now[s as usize], c);
            return self.turn(s, new);
        }
        if self.ranks.as_ref().is_some_and(|r| r.on) || !self.tight(c) {
            self.fresh.push(fact(s, c));
            return true;
        }
        let (own, beyond) = &*self.forced(c);
        match *beyond {
            NONE => return false,
            ALL => {}
            c => self.fresh.push(fact(s, c)),
        }
        own.iter().all(|&(i, m)| {
            let u = self.scopes[s as usize][i as usize];
            let now = self.mask[self.now[u as usize] as usize];
            let new = match now & m {
                m if m == now => return true,
                m => self.unary(m, self.base[u as usize]),
            };
            self.turn(u, new)
        })
    }

    /// Change the domain of an unknown for the choice at hand.
    fn turn(&mut self, u: u32, new: u32) -> bool {
        let old = self.now[u as usize];
        if new != old && new != NONE {
            if !std::mem::replace(&mut self.moved[u as usize], true) {
                self.touched.push((u, old));
            }
            self.now[u as usize] = new;
        }
        new != NONE
    }

    /// May a condition say something about single unknowns?
    fn tight(&self, c: u32) -> bool {
        match &*self.left[c as usize] {
            Left::List(..) => true,
            &Left::Sum(tail, rest) => {
                let t = &self.tails[tail as usize];
                let (low, high) = (rest - t.ends.0, t.ends.1 - rest);
                match t.op {
                    Op::Differ => false,
                    Op::AtMost => low < t.swing,
                    Op::Equal => low.min(high) < t.swing,
                }
            }
            _ => false,
        }
    }

    /// Read what a condition says about single unknowns.
    fn forced(&mut self, c: u32) -> Rc<Force> {
        if let Some(f) = &self.force[c as usize] {
            return f.clone();
        }
        let left = self.left[c as usize].clone();
        let (mut own, mut beyond) = (vec![], c);
        match &*left {
            Left::List(sizes, ok) => {
                let (mut seen, mut met): (Vec<Mask>, _) = (vec![0; sizes.len()], 0);
                for (k, &w) in ok.iter().enumerate() {
                    for i in bits(w.into()) {
                        let mut rest = 64 * k + i;
                        for (&s, m) in sizes.iter().zip(&mut seen).rev() {
                            *m |= 1 << (rest % s as usize);
                            rest /= s as usize;
                        }
                        met += 1;
                    }
                }
                self.toil += 16 + ok.len() + met / 4;
                let count = |m: &Mask| m.count_ones() as usize;
                if met == seen.iter().map(count).product::<usize>() {
                    beyond = ALL;
                }
                let some = (0..).zip(seen).zip(&**sizes);
                let some = some.filter(|((_, m), &s)| m.count_ones() < s.into());
                own.extend(some.map(|x| x.0));
            }
            &Left::Sum(tail, rest) => {
                let first = &self.tails[tail as usize];
                let (op, (lo, hi)) = (first.op, first.ends);
                let (mut low, mut top) = (0, 0);
                let (mut t, mut i) = (tail, 0);
                while let Some(x) = self.tails.get(t as usize) {
                    let (a, b) = x.xs.ends(x.base);
                    let mut keep = x.xs.upto(x.base, rest - (lo - a), false);
                    if op == Op::Equal {
                        keep &= !x.xs.upto(keep, rest - (hi - b), true);
                    }
                    if keep != x.base {
                        own.push((i, keep));
                    }
                    if keep != 0 {
                        let (a, b) = x.xs.ends(keep);
                        (low, top) = (low + a, top + b);
                    }
                    (t, i) = (x.next, i + 1);
                }
                self.toil += 16 + 4 * i as usize;
                if low > rest || op == Op::Equal && top < rest || own.iter().any(|x| x.1 == 0) {
                    beyond = NONE;
                } else if top <= rest {
                    // Equal ends that meet the sum leave no choice either.
                    beyond = if op == Op::AtMost || low == top {
                        ALL
                    } else {
                        c
                    };
                }
            }
            _ => {}
        }
        self.bytes += 48 + 32 * own.len();
        let force = Rc::new((own, beyond));
        self.force[c as usize] = Some(force.clone());
        force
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
        let mut fresh = take(&mut self.fresh);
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
                sound = self.join(fresh[i], true, &mut list);
                i += 1;
            }
            while sound && stay.get(j).is_some_and(|f| f >> 32 == s) {
                sound = self.join(stay[j], false, &mut list);
                j += 1;
            }
            if self.key.len() > from + 1 {
                self.key[from..].sort_unstable();
                self.key.dedup();
            }
            if sound && list != ALL {
                if look || self.stirred(s as u32) {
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

    /// Put a fact with the others about the same unknowns. False if nothing
    /// meets it.
    fn join(&mut self, f: Fact, fresh: bool, list: &mut u32) -> bool {
        let (s, c) = parts(f);
        match &*self.left[c as usize] {
            Left::List(..) if *list == ALL => *list = c,
            Left::List(..) => *list = self.meet(*list, c),
            Left::Web(..) if fresh || self.stirred(s) => match self.close(s, c) {
                NONE => return false,
                ALL => {}
                c => self.key.push(fact(s, c)),
            },
            _ => self.key.push(f),
        }
        *list != NONE
    }

    /// Has the domain of one of these unknowns changed?
    fn stirred(&self, s: u32) -> bool {
        let scope = self.scopes[s as usize].iter();
        scope.into_iter().any(|&u| self.moved[u as usize])
    }

    /// Forget all conditions that neither these states before unknown `t` nor
    /// the later unknowns need.
    fn forget<W>(&mut self, t: usize, states: &mut [Kept<W>]) {
        let from = usize::from(self.ranks.is_some());
        let mut to = vec![NONE; self.left.len()];
        let begin = self.begin[t..].iter().flatten();
        let held = states.iter().flat_map(|s| &s.0[from..]);
        held.chain(begin).for_each(|&f| to[f as u32 as usize] = ALL);
        let all = self.ranks.iter().flat_map(|r| &r.all[1..]);
        self.full
            .iter()
            .chain(all)
            .for_each(|&c| to[c as usize] = ALL);
        self.toil += to.len() + states.iter().map(|s| s.0.len()).sum::<usize>() / 4;
        let (left, after) = (take(&mut self.left), take(&mut self.after));
        let mut others = take(&mut self.others);
        (self.ids, self.both, self.fits) = Default::default();
        (self.sums, self.mask, self.many) = Default::default();
        self.force.clear();
        let scopes: usize = self.scopes.iter().map(|s| 96 + 8 * s.len()).sum();
        let tails: usize = self.tails.iter().map(|t| 160 + 16 * t.xs.len()).sum();
        self.bytes = scopes + tails;
        // The numbers keep their order, and so do the facts of a state.
        for (i, left) in left.into_iter().enumerate() {
            if to[i] == ALL {
                to[i] = self.put(Rc::unwrap_or_clone(left), after[i].len());
                if let Some(con) = others.remove(&(i as u32)) {
                    self.others.insert(to[i], con);
                }
            }
        }
        let new = |f: &mut Fact| *f = *f >> 32 << 32 | u64::from(to[*f as u32 as usize]);
        for s in states {
            Rc::make_mut(&mut s.0)[from..].iter_mut().for_each(new);
        }
        self.begin[t..].iter_mut().flatten().for_each(new);
        self.full.iter_mut().for_each(|c| *c = to[*c as usize]);
        self.now.clone_from(&self.full);
        if let Some(r) = &mut self.ranks {
            r.renumber(&to);
        }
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
        let begin = take(&mut self.begin[t]);
        let sound = self.step(t, p, &begin, &[], &more);
        self.begin[t] = begin;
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
/// The bytes that this takes besides the facts, and those to find it again.
const STATE: usize = 96;
const ENTRY: usize = 48;

/// One part on its way along one order of its unknowns. It can pause.
struct Walk<W> {
    line: Line,
    gain: Vec<Option<Rc<Vec<W>>>>,
    /// The least that the later unknowns cost.
    later: Vec<i64>,
    /// The bits that this order has to remember after each step, if they can
    /// be told, and the work so far.
    guess: Vec<u32>,
    spent: usize,
    /// The unknown at hand, and how many choices have met it.
    t: usize,
    i: usize,
    /// What comes with each position, by the number of labels.
    ways: Vec<Vec<Option<Vec<Fact>>>>,
    now: Vec<Kept<W>>,
    next: Vec<Kept<W>>,
    index: Map<Rc<[Fact]>, u32>,
    /// The bytes of both lists and of all.
    sizes: (usize, usize),
    held: usize,
}

/// A question on its way along a line.
pub(super) struct Lines<W> {
    total: W,
    parts: Vec<State<W>>,
    /// The last part along the order that suits it best.
    walk: Option<Walk<W>>,
    /// Variable IDs in elimination order for `walk`.
    order: Vec<u32>,
    /// The same by blocks, if it has any. May a longer search find some?
    blocks: Option<Blocks>,
    /// The cut search cap used to construct `blocks`.
    blocks_cap: usize,
    look: bool,
    /// Has the last part been looked at?
    ready: bool,
    /// Finished parts in pop order, for replay recording.
    pub(super) done: Vec<LinePart>,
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
        let size = STATE + 8 * key.len();
        Self {
            line,
            gain,
            later,
            guess: vec![],
            spent: 0,
            t: 0,
            i: 0,
            ways: vec![],
            now: vec![(key, W::unit())],
            next: vec![],
            index: Map::default(),
            sizes: (size, 0),
            held: 0,
        }
    }

    /// Roughly how much work is left, if it goes on as so far. None if that
    /// cannot be told.
    fn need(&self) -> Option<usize> {
        let (done, rest) = self.guess.split_at_checked(self.t)?;
        let all = (self.i + self.now.len()).max(1);
        let here = choices(rest.get(..1)?) * self.i as u128 / all as u128;
        // To begin with, 32 small steps for each choice are a fair guess.
        let done = choices(done) + here + ((TOIL as u128 / 8) << 16);
        let left = (choices(rest) - here).saturating_mul(self.spent as u128 + 4);
        Some(usize::try_from(left / done).unwrap_or(usize::MAX))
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
            let toil = take(&mut self.toil);
            self.spend(toil)?;
            if !sound {
                return Ok(Some(W::none()));
            }
            let mut total = W::unit();
            let parts = self.split(st, &mut total);
            *track = Track::Open(Box::new(Lines {
                total,
                parts,
                walk: None,
                order: vec![],
                blocks: None,
                blocks_cap: 0,
                look: true,
                ready: false,
                done: vec![],
            }));
        }
        let Track::Open(q) = track else {
            return Ok(None);
        };
        let mut from = self.steps;
        while let Some(p) = q.parts.last() {
            let before = self.steps;
            for (i, &v) in p.vars.iter().enumerate() {
                self.place[v as usize] = i as u32;
            }
            if q.look {
                let mut toil = 0;
                let cap = slice.saturating_mul(TOIL);
                (q.blocks, q.look) = Blocks::new(p, &self.place, cap, &mut toil);
                q.blocks_cap = cap;
                self.pay(&mut toil)?;
            }
            if !std::mem::replace(&mut q.ready, true) {
                let mut steps = 0;
                let (order, guess) = self.line_order(p, &mut steps);
                self.pay(&mut steps)?;
                let vars: Vec<u32> = order.iter().map(|&i| p.vars[i as usize]).collect();
                match self.walk(p, &order, guess) {
                    None => {
                        *track = Track::Shut;
                        return Ok(None);
                    }
                    Some(None) => {
                        q.done.push(LinePart::Order { vars });
                        return Ok(Some(W::none()));
                    }
                    Some(walk) => {
                        q.order = vars;
                        q.walk = walk;
                    }
                }
            }
            // The turn is for the walk, not for getting ready. What is the most
            // likely to settle a long search gets more time.
            from += self.steps - before;
            let long = from + 8 * slice;
            let last = q.parts.len() == 1;
            let room = cap.zip(q.total.cost()).filter(|_| last);
            let room = room.map(|(c, t)| c - t);
            let mut found = None;
            let mut used_blocks = false;
            // An order that promises far too much waits for a longer turn.
            let near = |w: &&mut Walk<W>| w.need().is_none_or(|n| n / 64 <= slice);
            if let Some(w) = q.walk.as_mut().filter(near) {
                let ranked = w.line.ranks.is_some();
                self.stop = if ranked { long } else { from + slice };
                let mut result = self.go(w, room);
                // Who needs no more than all did so far goes on.
                let soon = w.need().is_some_and(|n| n <= self.steps);
                if soon && result.as_ref().is_err_and(|e| *e == TURN) {
                    self.stop = long;
                    result = self.go(w, room);
                }
                match result {
                    Ok(None) => self.held -= q.walk.take().map_or(0, |w| w.held),
                    Ok(w) => found = w,
                    Err(e) if e == TURN => {}
                    Err(e) => return Err(e),
                }
            }
            if let (Some(b), None) = (&mut q.blocks, &found) {
                // They know roughly how much is left to do.
                self.stop = match self.steps + b.need {
                    end if b.need <= 64 * slice => end.max(long),
                    _ => long,
                };
                match self.join(b) {
                    Ok(None) => self.held -= q.blocks.take().map_or(0, |b| b.held),
                    Ok(w) => {
                        used_blocks = w.is_some();
                        found = w;
                    }
                    Err(e) if e == TURN => {}
                    Err(e) => return Err(e),
                }
            }
            self.stop = usize::MAX;
            match found {
                Some(w) => {
                    let part = if used_blocks {
                        LinePart::Blocks { cap: q.blocks_cap }
                    } else {
                        LinePart::Order {
                            vars: take(&mut q.order),
                        }
                    };
                    q.done.push(part);
                    if w.is_none() {
                        return Ok(Some(w));
                    }
                    q.total = q.total.times(&w);
                    q.parts.pop();
                    (q.walk, q.blocks, q.look, q.ready) = (None, None, true, false);
                    self.held = 0;
                }
                None if q.walk.is_none() && q.blocks.is_none() && !q.look => {
                    *track = Track::Shut;
                    return Ok(None);
                }
                None => return Ok(None),
            }
        }
        let past = cap.zip(q.total.cost()).is_some_and(|(c, t)| t >= c);
        Ok(Some(if past { W::none() } else { q.total.clone() }))
    }

    /// Validate that recorded line parts name valid, disjoint variable IDs.
    pub(super) fn validate_line_parts(&self, recorded: &[LinePart]) -> Result<()> {
        let mut seen = vec![false; self.place.len()];
        for part in recorded {
            if let LinePart::Order { vars } = part {
                if vars.is_empty() {
                    return Err(BAD_PLAN.into());
                }
                for &v in vars {
                    let i = v as usize;
                    if i >= seen.len() || std::mem::replace(&mut seen[i], true) {
                        return Err(BAD_PLAN.into());
                    }
                }
            }
        }
        Ok(())
    }

    /// Replay a line strategy along recorded variable orders or block cuts,
    /// skipping order search and losing turns.
    pub(super) fn replay_along(
        &mut self,
        st: &State<W>,
        cap: Option<i64>,
        recorded: &[LinePart],
    ) -> Result<W> {
        self.stop = usize::MAX;
        self.held = 0;
        let mut st = self.whole.as_ref().unwrap_or(st).clone();
        let sound = self.tidy(&mut st, cap, None);
        let toil = take(&mut self.toil);
        self.spend(toil)?;
        if !sound {
            return Ok(W::none());
        }
        let mut total = W::unit();
        let mut q_parts = self.split(st, &mut total);
        if cap.is_none() {
            let mut idx = 0;
            while let Some(p) = q_parts.pop() {
                let part = recorded.get(idx).ok_or(BAD_PLAN)?;
                idx += 1;
                for (i, &v) in p.vars.iter().enumerate() {
                    self.place[v as usize] = i as u32;
                }
                let w = match part {
                    LinePart::Order { vars } => {
                        if vars.len() != p.vars.len() {
                            return Err(BAD_PLAN.into());
                        }
                        let mut order = Vec::with_capacity(vars.len());
                        let mut seen = vec![false; p.vars.len()];
                        for &v in vars {
                            let pos = *self.place.get(v as usize).ok_or(BAD_PLAN)?;
                            let pos_usize = pos as usize;
                            if pos_usize >= p.vars.len()
                                || p.vars[pos_usize] != v
                                || std::mem::replace(&mut seen[pos_usize], true)
                            {
                                return Err(BAD_PLAN.into());
                            }
                            order.push(pos);
                        }
                        match self.walk(&p, &order, vec![]) {
                            None => return Err(BAD_PLAN.into()),
                            Some(None) => {
                                return if idx == recorded.len() {
                                    Ok(W::none())
                                } else {
                                    Err(BAD_PLAN.into())
                                };
                            }
                            Some(Some(mut w)) => {
                                let w = self.go(&mut w, None)?.ok_or("table budget exhausted")?;
                                self.held = 0;
                                w
                            }
                        }
                    }
                    LinePart::Blocks { cap: cut_cap } => {
                        let mut toil = 0;
                        let (Some(mut b), _) = Blocks::new(&p, &self.place, *cut_cap, &mut toil)
                        else {
                            return Err(BAD_PLAN.into());
                        };
                        self.pay(&mut toil)?;
                        let w = self.join(&mut b)?.ok_or("table budget exhausted")?;
                        self.held = 0;
                        w
                    }
                };
                if w.is_none() {
                    return if idx == recorded.len() {
                        Ok(w)
                    } else {
                        Err(BAD_PLAN.into())
                    };
                }
                total = total.times(&w);
            }
            if idx != recorded.len() {
                return Err(BAD_PLAN.into());
            }
            return Ok(total);
        }
        // Tightened cost cap: floor pruning may fix variables or split
        // components, so project the recorded global variable order onto each
        // surviving component.
        let mut rank: Vec<Option<(usize, usize)>> = vec![None; self.place.len()];
        let mut blocks_cap: Option<usize> = None;
        for (pi, part) in recorded.iter().enumerate() {
            match part {
                LinePart::Order { vars } => {
                    for (pos, &v) in vars.iter().enumerate() {
                        rank[v as usize] = Some((pi, pos));
                    }
                }
                LinePart::Blocks { cap: c } => {
                    blocks_cap = Some(blocks_cap.map_or(*c, |old| old.max(*c)));
                }
            }
        }
        while let Some(p) = q_parts.pop() {
            for (i, &v) in p.vars.iter().enumerate() {
                self.place[v as usize] = i as u32;
            }
            let last = q_parts.is_empty();
            let room = cap.zip(total.cost()).filter(|_| last).map(|(c, t)| c - t);
            let all_ordered = p.vars.iter().all(|&v| rank[v as usize].is_some());
            let w = if all_ordered {
                let mut order: Vec<u32> = (0..p.vars.len() as u32).collect();
                order.sort_by_key(|&i| rank[p.vars[i as usize] as usize].unwrap());
                match self.walk(&p, &order, vec![]) {
                    None => return Err(BAD_PLAN.into()),
                    Some(None) => return Ok(W::none()),
                    Some(Some(mut w)) => {
                        let w = self.go(&mut w, room)?.ok_or("table budget exhausted")?;
                        self.held = 0;
                        w
                    }
                }
            } else if p.vars.iter().all(|&v| rank[v as usize].is_none()) {
                let cut_cap = blocks_cap.ok_or(BAD_PLAN)?;
                let mut toil = 0;
                let (Some(mut b), _) = Blocks::new(&p, &self.place, cut_cap, &mut toil) else {
                    return Err(BAD_PLAN.into());
                };
                self.pay(&mut toil)?;
                let w = self.join(&mut b)?.ok_or("table budget exhausted")?;
                self.held = 0;
                w
            } else {
                return Err(BAD_PLAN.into());
            };
            if w.is_none() {
                return Ok(w);
            }
            total = total.times(&w);
        }
        let past = cap.zip(total.cost()).is_some_and(|(c, t)| t >= c);
        Ok(if past { W::none() } else { total })
    }

    /// Get ready for one part. None if a condition is of a kind not known
    /// here, and nothing to walk if one cannot be met.
    fn walk(&self, p: &State<W>, order: &[u32], guess: Vec<u32>) -> Option<Option<Walk<W>>> {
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
        let mut walk = Walk::new(l, gain, later, [].into());
        walk.guess = guess;
        Some(Some(walk))
    }

    /// Go on with one part. None if that takes too much memory.
    fn go(&mut self, w: &mut Walk<W>, cap: Option<i64>) -> Result<Option<W>> {
        let n = w.gain.len();
        let (mut turn, mut stay) = (vec![], vec![]);
        while w.t < n {
            let (l, t) = (&mut w.line, w.t);
            while let Some((key, old)) = w.now.pop() {
                w.sizes.0 -= STATE + 8 * key.len();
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
                    let here = l.head[parts(f).0 as usize] as usize == t;
                    if here { &mut turn } else { &mut stay }.push(f);
                }
                let here = l.mask[l.now[t] as usize];
                for p in bits(here) {
                    let Some(more) = &w.ways[size][p] else {
                        continue;
                    };
                    let own;
                    let new = match &w.gain[t] {
                        Some(g) => {
                            own = old.times(&g[p]);
                            &own
                        }
                        None => &old,
                    };
                    let past = |c: i64| new.cost().is_some_and(|v| v + w.later[t + 1] >= c);
                    if cap.is_some_and(past) || !l.step(t, p, &turn, &stay, more) {
                        continue;
                    }
                    match w.index.get(&l.key[..]) {
                        Some(&i) => w.next[i as usize].1.add(new),
                        None => {
                            let key: Rc<[Fact]> = l.key[..].into();
                            w.sizes.1 += STATE + ENTRY + 8 * key.len();
                            w.index.insert(key.clone(), w.next.len() as u32);
                            w.next.push((key, new.clone()));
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
                w.spent += l.toil / TOIL;
                self.pay(&mut l.toil)?;
            }
            std::mem::swap(&mut w.now, &mut w.next);
            w.index.clear();
            w.sizes = (w.sizes.1 - ENTRY * w.now.len(), 0);
            w.ways.clear();
            (w.t, w.i) = (t + 1, 0);
            if self.held > self.usage.limits.table_bytes / 4 {
                w.line.forget(t + 1, &mut w.now);
            }
        }
        self.spend(1)?;
        Ok(Some(w.now.pop().map_or(W::none(), |s| s.1)))
    }

    /// Walks can take three quarters of the memory. What the other rules
    /// remember has to go for them.
    pub(super) fn room(&mut self) -> bool {
        let limit = self.usage.limits.table_bytes;
        if self.held > limit / 4 * 3 {
            return false;
        }
        if self.live + self.held + self.drawn.bytes > limit {
            self.drawn.forget();
            self.shrink(limit / 4);
        }
        self.usage
            .table(self.live + self.held + self.drawn.bytes)
            .is_ok()
    }
}

#[cfg(test)]
#[path = "goal_parts_test.rs"]
mod tests;
