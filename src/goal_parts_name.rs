//! Draw a part as a network of points: what an unknown can take, what
//! excludes or requires what. Two parts with the same drawing have the same
//! answer. The name is the complete drawing, so equal names prove it.
use super::{bits, Con, Mask, Op, Solver, State, Step, Weight, GONE};
use std::{cmp::Reverse, collections::HashMap};

/// Settle one set after the other, the tightest first.
pub(super) const CASES: u8 = 0;
/// The same with conditions added that some cheapest choice meets.
pub(super) const SHARE: u8 = 1;
/// Go along one order of the unknowns.
pub(super) const LINE: u8 = 2;
/// They take turns, each with a limit on the cost or without one.
pub(super) const TURNS: [(u8, bool); 4] =
    [(CASES, false), (LINE, true), (SHARE, true), (CASES, true)];
const EVENT: u64 = 1;
const ONE: u64 = 2;
const FEW: u64 = 3;
const ROW: u64 = 4;
const TABLE: u64 = 7;
const WAY: u64 = 8;
const FORM: u64 = 9;
const AID: u64 = 10;
const POINT: u64 = 16;
const JOIN: u64 = 17;
const PAIR: u64 = 18;
// Kinds of lines between two points of the drawing.
const IN: u64 = 1 << 56;
const NOT: u64 = 2 << 56;
const EITHER: u64 = 3 << 56;
const BOTH: u64 = 4 << 56;
const WORTH: u64 = 5 << 56;
const SLOT: u64 = 6 << 56;
const END: u64 = 7 << 56;

fn small(x: i64) -> u64 {
    x as u64 & ((1 << 56) - 1)
}
pub(super) fn mix(a: u64, b: u64) -> u64 {
    let mut x = a ^ b.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(23);
    x = (x ^ (x >> 32)).wrapping_mul(0xD6E8_FEB8_6659_FD93);
    x = (x ^ (x >> 32)).wrapping_mul(0xD6E8_FEB8_6659_FD93);
    x ^ (x >> 32)
}

/// The colors of the points while they are told apart.
struct Paint {
    color: Vec<u64>,
    shade: Vec<u64>,
    sorted: Vec<u64>,
    sum: Vec<u64>,
    classes: usize,
}

impl Paint {
    /// Mix into each color those of the neighbours until this tells no more
    /// points apart.
    fn settle(&mut self, lines: &[(u32, u32, u64)]) {
        loop {
            self.sum.fill(0);
            for (&(a, b, _), &s) in lines.iter().zip(&self.shade) {
                let (a, b) = (a as usize, b as usize);
                self.sum[a] = self.sum[a].wrapping_add(mix(self.color[b], s));
                self.sum[b] = self.sum[b].wrapping_add(mix(self.color[a], s));
            }
            for (c, s) in self.color.iter_mut().zip(&self.sum) {
                *c = mix(*c, *s);
            }
            self.sorted.copy_from_slice(&self.color);
            self.sorted.sort_unstable();
            let k = 1 + self.sorted.windows(2).filter(|w| w[0] != w[1]).count();
            let stable = k <= self.classes || k == self.color.len();
            self.classes = k;
            if stable {
                return;
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Net {
    /// The words that describe point `i` end at `ends[i]`.
    words: Vec<u64>,
    ends: Vec<u32>,
    lines: Vec<(u32, u32, u64)>,
    /// Exactly one of these events happens. The point that says so.
    sets: Vec<(u32, Vec<u32>)>,
    /// The unknown and the position behind each event.
    pub(super) event: Vec<(u32, u8)>,
    /// How tightly each unknown is held. Only guides the search.
    load: Vec<u64>,
    /// What each event adds to the sums it is in, for the same purpose.
    heft: Vec<i64>,
    /// Unknowns that can change places look the same here.
    look: Vec<u64>,
    /// Unknowns with weights to add up. Without them the others are often
    /// alike.
    weighs: Vec<bool>,
}

impl Net {
    pub(super) fn size(&self) -> usize {
        self.ends.len() + self.lines.len()
    }
    fn point(&mut self, words: &[u64]) -> u32 {
        self.words.extend_from_slice(words);
        self.ends.push(self.words.len() as u32);
        self.ends.len() as u32 - 1
    }
    fn line(&mut self, a: u32, b: u32, kind: u64) {
        self.lines.push((a, b, kind));
    }
    /// Exactly one of the events, or at most one.
    fn only(&mut self, events: Vec<u32>, exactly: bool) {
        let node = match (&events[..], exactly) {
            ([a, b], true) => {
                self.line(*a, *b, EITHER);
                GONE
            }
            ([a, b], false) => {
                self.line(*a, *b, NOT);
                GONE
            }
            _ => {
                let p = self.point(&[if exactly { ONE } else { FEW }]);
                events.iter().for_each(|&e| self.line(p, e, IN));
                p
            }
        };
        if exactly {
            self.sets.push((node, events));
        }
    }

    pub(super) fn twin(&self, i: u32, j: u32) -> bool {
        self.look[i as usize] == self.look[j as usize]
    }

    /// The events of the set to branch on, as unknown and positions. If there
    /// are any, a set of unknowns to settle first.
    pub(super) fn choose(&self, rank: &[u32], first: impl Fn(u32) -> bool) -> Vec<(u32, Mask)> {
        let mut looks = vec![];
        let mut score = |(node, events): &&(u32, Vec<u32>)| {
            let load: u64 = events
                .iter()
                .map(|&e| self.load[self.event[e as usize].0 as usize])
                .sum();
            let seat = if rank.is_empty() {
                0
            } else if *node == GONE {
                events.iter().map(|&e| rank[e as usize]).min().unwrap()
            } else {
                rank[*node as usize]
            };
            // Unknowns that can change places count once.
            looks.clear();
            looks.extend(events.iter().map(|&e| {
                let (v, p) = self.event[e as usize];
                (self.look[v as usize], p)
            }));
            looks.sort_unstable();
            looks.dedup();
            let weighs = |&e: &u32| self.weighs[self.event[e as usize].0 as usize];
            let n = events.len() as u64;
            let heft = (events.iter()).fold(0i64, |h, &e| h.saturating_add(self.heft[e as usize]));
            (
                !events.iter().all(|&e| first(self.event[e as usize].0)),
                looks.len(),
                !events.iter().all(weighs),
                Reverse(load / n),
                Reverse(heft / n as i64),
                seat,
            )
        };
        let (_, events) = self.sets.iter().min_by_key(|s| score(s)).unwrap();
        events
            .iter()
            .map(|&e| {
                let (v, p) = self.event[e as usize];
                (v, 1 << p)
            })
            .collect()
    }

    fn paint(&self, marks: &[u32]) -> Paint {
        let n = self.ends.len();
        let mut color: Vec<u64> = Vec::with_capacity(n);
        let mut from = 0;
        for &to in &self.ends {
            let words = &self.words[from..to as usize];
            color.push(words.iter().fold(7, |c, &w| mix(c, w)));
            from = to as usize;
        }
        for (c, m) in color.iter_mut().zip(marks) {
            *c = mix(*c, u64::from(*m));
        }
        Paint {
            color,
            shade: self.lines.iter().map(|l| mix(11, l.2)).collect(),
            sorted: vec![0; n],
            sum: vec![0; n],
            classes: 0,
        }
    }

    /// Points with the same lines can change places, and so can unknowns that
    /// look the same. Any order of them gives the same drawing, so they need
    /// not be told apart one by one. Number them instead.
    fn number(&self, color: &mut [u64]) {
        let mut seen: HashMap<u64, u64> = HashMap::new();
        let mut before = |look: u64| {
            let k = seen.entry(look).or_default();
            *k += 1;
            *k - 1
        };
        let mut ends = vec![0u64; color.len()];
        for &(a, b, kind) in &self.lines {
            let (a, b) = (a as usize, b as usize);
            ends[a] = ends[a].wrapping_add(mix(b as u64, kind));
            ends[b] = ends[b].wrapping_add(mix(a as u64, kind));
        }
        for (c, e) in color.iter_mut().zip(ends) {
            let k = before(mix(*c, e));
            if k > 0 {
                *c = mix(*c, 99 + k);
            }
        }
        let mut from = 0;
        for (v, &look) in self.look.iter().enumerate() {
            let own = self.event[from..].iter();
            let to = from + own.take_while(|e| e.0 as usize == v).count();
            let own = &mut color[from..to];
            let k = before(own.iter().fold(look, |l, &c| mix(l, c)));
            if k > 0 {
                own.iter_mut().for_each(|c| *c = mix(*c, 99 + k));
            }
            from = to;
        }
    }

    /// Points that a trade can carry to each other have the same color.
    pub(super) fn colors(&self, marks: &[u32]) -> Vec<u64> {
        let mut paint = self.paint(marks);
        paint.settle(&self.lines);
        paint.color
    }

    /// The whole drawing with its points in an order that depends on the
    /// drawing alone, as far as symmetry allows, and on a point singled out.
    /// Also returns that order.
    pub(super) fn name(&self, single: Option<u32>, marks: &[u32]) -> (Box<[u8]>, Vec<u32>) {
        let n = self.ends.len();
        let mut paint = self.paint(marks);
        if let Some(i) = single {
            paint.color[i as usize] = mix(paint.color[i as usize], 99);
        }
        self.number(&mut paint.color);
        loop {
            paint.settle(&self.lines);
            let Paint {
                color,
                sorted,
                classes,
                ..
            } = &mut paint;
            if *classes == n {
                break;
            }
            // Points that still look alike: single one out and look again.
            let mut best = (usize::MAX, 0);
            let mut i = 0;
            while i < n {
                let mut j = i + 1;
                while j < n && sorted[j] == sorted[i] {
                    j += 1;
                }
                if j - i > 1 && j - i < best.0 {
                    best = (j - i, sorted[i]);
                }
                i = j;
            }
            let v = color.iter().position(|&c| c == best.1).unwrap();
            color[v] = mix(color[v], 99);
        }
        let mut order: Vec<u32> = (0..n as u32).collect();
        order.sort_unstable_by_key(|&i| paint.color[i as usize]);
        let mut rank = vec![0u32; n];
        for (r, &i) in order.iter().enumerate() {
            rank[i as usize] = r as u32;
        }
        let mut key = Vec::with_capacity(8 + 2 * n + 4 * self.lines.len());
        put(&mut key, n as u64);
        for &i in &order {
            let i = i as usize;
            let from = if i == 0 { 0 } else { self.ends[i - 1] as usize };
            let words = &self.words[from..self.ends[i] as usize];
            put(&mut key, words.len() as u64);
            words.iter().for_each(|&w| put(&mut key, w));
        }
        let mut lines: Vec<(u32, u32, u64)> = self
            .lines
            .iter()
            .map(|&(a, b, k)| {
                let (a, b) = (rank[a as usize], rank[b as usize]);
                (a.min(b), a.max(b), k)
            })
            .collect();
        lines.sort_unstable();
        let mut last = 0;
        for (a, b, k) in lines {
            put(&mut key, u64::from(a - last));
            put(&mut key, u64::from(b));
            put(&mut key, k >> 56);
            put(&mut key, k & ((1 << 56) - 1));
            last = a;
        }
        (key.into_boxed_slice(), rank)
    }
}

/// Seven bits at a time, so that small numbers stay short.
pub(super) fn put(out: &mut Vec<u8>, mut x: u64) {
    while x > 127 {
        out.push(x as u8 | 128);
        x >>= 7;
    }
    out.push(x as u8);
}

impl Net {
    /// Unknowns that take labels of their own, and groups of them that take
    /// different ones.
    pub(super) fn different(own: &[Mask], groups: &[Vec<u32>]) -> Self {
        let mut net = Self::default();
        for (&m, v) in own.iter().zip(0..) {
            net.point(&[EVENT, m as u64, (m >> 64) as u64]);
            net.event.push((v, 0));
        }
        for g in groups {
            let p = net.point(&[FEW]);
            g.iter().for_each(|&v| net.line(p, v, IN));
        }
        net
    }
}

impl<W: Weight> Solver<'_, W> {
    pub(super) fn net(&self, st: &State<W>) -> Net {
        let mut net = Net::default();
        let mut base = Vec::with_capacity(st.vars.len());
        let mut words = vec![];
        for (i, &m) in st.dom.iter().enumerate() {
            base.push(net.event.len() as u32);
            for p in bits(m) {
                words.clear();
                words.push(EVENT);
                if let Some(g) = &st.gain[i] {
                    g[p].words(&mut words);
                }
                net.point(&words);
                net.event.push((i as u32, p as u8));
            }
        }
        net.load = vec![0; st.vars.len()];
        net.heft = vec![0; net.event.len()];
        // Differences a hash cannot see are settled by comparing in full.
        net.look = (st.dom.iter().zip(&st.gain))
            .map(|(&m, g)| mix(mix(m as u64, (m >> 64) as u64), g.is_some().into()))
            .collect();
        net.weighs = (st.gain.iter()).map(|g| g.is_some() && !W::LEAST).collect();
        let at = |v: u32| self.place[v as usize] as usize;
        let spot = |i: usize, p: usize| base[i] + (st.dom[i] & ((1 << p) - 1)).count_ones();
        for (i, &m) in st.dom.iter().enumerate() {
            net.only(bits(m).map(|p| spot(i, p)).collect(), true);
        }
        for p in &st.pairs {
            let (a, b) = (at(p.a), at(p.b));
            let (da, db) = (st.dom[a], st.dom[b]);
            let yes: u32 = bits(da).map(|i| (p.with(i) & db).count_ones()).sum();
            // Draw what is excluded or what is allowed, whichever is less.
            let few = 2 * yes >= da.count_ones() * db.count_ones();
            if !few {
                let c = net.point(&[PAIR]);
                bits(da).for_each(|i| net.line(c, spot(a, i), IN));
                bits(db).for_each(|j| net.line(c, spot(b, j), IN));
            }
            for i in bits(da) {
                for j in bits(if few { db & !p.with(i) } else { db & p.with(i) }) {
                    net.line(spot(a, i), spot(b, j), if few { NOT } else { BOTH });
                }
            }
            net.load[a] += 1 << 30;
            net.load[b] += 1 << 30;
            net.look[a] = net.look[a].wrapping_add(mix(b as u64, 77));
            net.look[b] = net.look[b].wrapping_add(mix(a as u64, 77));
        }
        for (k, c) in st.cons.iter().enumerate() {
            let k = k as u64;
            match c {
                Con::Pair(_) => unreachable!(),
                Con::Row(r) => {
                    let Some(s) = r.shape(|v| st.dom[at(v)]) else {
                        continue;
                    };
                    let unit = s.rhs == 1 && s.terms.iter().all(|t| t.1.iter().all(|x| x.1 < 2));
                    if r.implied && !r.apart {
                        // The drawing is complete without it.
                    } else if unit && !r.implied && r.op != Op::Differ {
                        let mut events = vec![];
                        for (v, xs) in &s.terms {
                            events
                                .extend(xs.iter().filter(|x| x.1 == 1).map(|x| spot(at(*v), x.0)));
                        }
                        net.only(events, r.op == Op::Equal);
                    } else {
                        let kind = if r.implied { AID } else { ROW };
                        let c = net.point(&[kind + r.op as u64, s.rhs as u64]);
                        for (v, xs) in &s.terms {
                            for &(p, x) in xs.iter().filter(|x| x.1 != 0) {
                                net.line(c, spot(at(*v), p), WORTH | small(x));
                            }
                        }
                    }
                    for (v, xs) in &r.terms {
                        let i = at(*v);
                        net.load[i] += (1 << 32) >> r.terms.len().min(32);
                        let mut look = k;
                        for p in bits(st.dom[i]) {
                            look = mix(look, xs[p] as u64);
                            let heft = &mut net.heft[spot(i, p) as usize];
                            *heft = heft.saturating_add(xs[p]);
                        }
                        net.look[i] = net.look[i].wrapping_add(look);
                    }
                }
                Con::Group(g) => {
                    let mut takers: Vec<Vec<u32>> = vec![vec![]; g.labels];
                    for (v, xs) in &g.terms {
                        let i = at(*v);
                        for p in bits(st.dom[i]) {
                            takers[xs[p] as usize].push(spot(i, p));
                        }
                    }
                    let used = takers.iter().filter(|t| !t.is_empty()).count();
                    let tight = used == g.terms.len();
                    for t in takers {
                        if t.len() > 1 {
                            net.only(t, tight);
                        }
                    }
                    for (v, xs) in &g.terms {
                        let i = at(*v);
                        net.load[i] += (g.terms.len() as u64) << 29;
                        let look = bits(st.dom[i]).fold(k, |l, p| mix(l, xs[p].into()));
                        net.look[i] = net.look[i].wrapping_add(look);
                    }
                }
                Con::Table(t) => {
                    let n = t.slots.len() - 1;
                    let get = |v: u32| st.dom[at(v)];
                    if t.ways(get) <= 48 {
                        let c = net.point(&[TABLE]);
                        let (to, allowed) = t.slots[n];
                        let allowed = if to == GONE { allowed } else { get(to) };
                        t.combos(get, |pick, o| {
                            if allowed >> o & 1 == 0 {
                                return;
                            }
                            let w = net.point(&[WAY]);
                            net.line(c, w, IN);
                            for (&(v, _), &p) in t.slots.iter().zip(pick.iter().chain([&o])) {
                                if v != GONE {
                                    net.line(w, spot(at(v), p), IN);
                                }
                            }
                        });
                    } else {
                        // Large tables keep the names of their positions.
                        let mut words = vec![TABLE, u64::from(t.fun.id)];
                        let mut spare = vec![];
                        for (k, &(v, m)) in t.slots.iter().enumerate() {
                            let slot = if t.fun.commutes && k < n { 0 } else { k as u64 };
                            if v == GONE {
                                spare.push([slot, m as u64, (m >> 64) as u64]);
                            }
                        }
                        spare.sort_unstable();
                        words.extend(spare.iter().flatten());
                        let c = net.point(&words);
                        for (k, &(v, _)) in t.slots.iter().enumerate() {
                            let slot = if t.fun.commutes && k < n { 0 } else { k as u64 };
                            if v != GONE {
                                for p in bits(get(v)) {
                                    net.line(c, spot(at(v), p), SLOT | slot << 8 | p as u64);
                                }
                            }
                        }
                    }
                    for (j, s) in t.slots.iter().enumerate().filter(|s| s.1 .0 != GONE) {
                        let i = at(s.0);
                        net.load[i] += 1 << 29;
                        net.look[i] = net.look[i].wrapping_add(mix(k, j as u64));
                    }
                }
                Con::Form(f) => {
                    let mut spots = Vec::with_capacity(f.steps.len());
                    for (i, s) in f.steps.iter().enumerate() {
                        let head = if i + 1 == f.steps.len() {
                            [f.op as u64 + 1, f.rhs as u64]
                        } else {
                            [0, 0]
                        };
                        let word = match s {
                            Step::Read(..) => [FORM, 0],
                            Step::Sum(c, _) => [FORM + 1, *c as u64],
                            Step::Times(..) => [FORM + 2, 0],
                            Step::Power(_, k) => [FORM + 3, u64::from(*k)],
                            Step::Most(..) => [FORM + 4, 0],
                            Step::Fewest(..) => [FORM + 5, 0],
                            Step::Rest(..) => [FORM + 6, 0],
                            Step::Look(_, l) => [FORM + 7, u64::from(l.id)],
                            Step::Det(..) => unreachable!(),
                        };
                        let c = net.point(&[word[0], word[1], head[0], head[1]]);
                        spots.push(c);
                        let mut slot = 0;
                        match s {
                            Step::Read(v, xs) => {
                                for p in bits(st.dom[at(*v)]) {
                                    net.line(c, spot(at(*v), p), WORTH | small(xs[p]));
                                }
                            }
                            Step::Sum(_, ts) => {
                                for (k, j) in ts {
                                    net.line(c, spots[*j as usize], SLOT | small(*k));
                                }
                            }
                            _ => s.args(|j| {
                                slot += u64::from(matches!(s, Step::Rest(..) | Step::Look(..)));
                                net.line(c, spots[j as usize], SLOT | slot);
                            }),
                        }
                    }
                    for (j, &v) in f.scope.iter().enumerate() {
                        let i = at(v);
                        net.load[i] += (1 << 32) >> f.scope.len().min(32);
                        net.look[i] = net.look[i].wrapping_add(mix(k, j as u64));
                    }
                }
                Con::Links(l) => {
                    let points: Vec<u32> = l
                        .needed
                        .iter()
                        .map(|&x| net.point(&[POINT, u64::from(l.joined) * 2 + u64::from(x)]))
                        .collect();
                    // Of a directed pair the two ends differ.
                    let (from, to) = (END, END | u64::from(l.directed));
                    for &(a, b) in &l.fixed {
                        let c = net.point(&[JOIN, 1]);
                        net.line(c, points[a as usize], from);
                        net.line(c, points[b as usize], to);
                    }
                    let mut degree = vec![0; points.len()];
                    for q in &l.pairs {
                        degree[q.a as usize] += 1;
                        degree[q.b as usize] += 1;
                    }
                    for q in &l.pairs {
                        let c = net.point(&[JOIN]);
                        net.line(c, points[q.a as usize], from);
                        net.line(c, points[q.b as usize], to);
                        let i = at(q.by);
                        net.look[i] = net.look[i].wrapping_add(mix(k, c.into()));
                        for p in bits(q.yes & st.dom[i]) {
                            net.line(c, spot(i, p), IN);
                        }
                        for e in [q.a, q.b] {
                            net.load[i] += (1 << 32) >> degree[e as usize].min(32);
                        }
                    }
                }
            }
        }
        net
    }
}
