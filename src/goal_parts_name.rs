//! Draw a part as a network of points: what an unknown can take, what
//! excludes or requires what. Two parts with the same drawing have the same
//! answer. The name is the complete drawing, so equal names prove it.
use super::{bits, fill, map::Map, Con, Mask, Op, Rc, Shape, State, Step, Weight, GONE, KEPT};
use std::cmp::Reverse;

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

/// The points of a drawing in classes that look alike so far. The order of the
/// classes does not depend on how the points are numbered. The lists are kept
/// from one drawing to the next.
#[derive(Default)]
pub(super) struct Classes {
    /// The lines of point `i` are `near[from[i]..from[i + 1]]`, each as its
    /// other end and its kind.
    from: Vec<u32>,
    near: Vec<(u32, u32)>,
    shade: Vec<u64>,
    color: Vec<u64>,
    /// The points class by class, and where each of them stands.
    order: Vec<u32>,
    pub(super) rank: Vec<u32>,
    /// Where the class of a point starts, and how many the class there has.
    class: Vec<u32>,
    size: Vec<u32>,
    count: usize,
    /// Every point before this one is alone in its class.
    alone: usize,
    /// The classes that may still tell others apart.
    queue: Vec<u32>,
    waits: Vec<bool>,
    /// What the lines from one class add up to at each point, and how many of
    /// a class have any. They stand at its end.
    sum: Vec<u64>,
    met: Vec<u32>,
    hit: Vec<u32>,
    list: Vec<u32>,
    codes: Vec<u64>,
    seen: Map<u64, u64>,
    pub(super) key: Vec<u8>,
}

impl Classes {
    /// Tell points apart by their words and marks, and by one look at all of
    /// their neighbours.
    fn start(&mut self, net: &Net, single: Option<u32>, marks: &[u32], number: bool) {
        let n = net.ends.len();
        let words = |v| net.about(v).iter().fold(7, |c, &w| mix(c, w));
        self.color.clear();
        self.color.extend((0..n as u32).map(words));
        for (c, m) in self.color.iter_mut().zip(marks) {
            *c = mix(*c, u64::from(*m));
        }
        if let Some(i) = single {
            self.color[i as usize] = mix(self.color[i as usize], 99);
        }
        // Sums of these cannot run over and are never zero.
        self.shade.clear();
        let shade = |&k: &u64| mix(11, k) >> 32 | 1;
        self.shade.extend(net.kinds.iter().map(shade));
        fill(&mut self.from, n + 1, 0);
        for &(a, b, _) in &net.lines {
            self.from[a as usize] += 1;
            self.from[b as usize] += 1;
        }
        let mut all = 0;
        for f in &mut self.from {
            all += *f;
            *f = all;
        }
        fill(&mut self.near, all as usize, (0, 0));
        for &(a, b, k) in &net.lines {
            for (a, b) in [(a, b), (b, a)] {
                self.from[a as usize] -= 1;
                self.near[self.from[a as usize] as usize] = (b, k);
            }
        }
        if number {
            self.number(net);
        }
        // The first half is the color, so points of one color stay together.
        self.sum.clear();
        for (v, &c) in self.color.iter().enumerate() {
            let near = &self.near[self.from[v] as usize..self.from[v + 1] as usize];
            let sum = near.iter().fold(0u64, |s, &(u, k)| {
                s.wrapping_add(self.color[u as usize].wrapping_mul(self.shade[k as usize]))
            });
            self.sum.push(c >> 32 << 32 | mix(c, sum) >> 32);
        }
        self.order.clear();
        self.order.extend(0..n as u32);
        self.order.sort_unstable_by_key(|&v| self.sum[v as usize]);
        fill(&mut self.rank, n, 0);
        fill(&mut self.class, n, 0);
        fill(&mut self.size, n, 0);
        fill(&mut self.met, n, 0);
        fill(&mut self.waits, n, false);
        self.queue.clear();
        (self.count, self.alone) = (0, 0);
        let mut i = 0;
        while i < n {
            let color = |i: usize| self.sum[self.order[i] as usize] >> 32;
            let end = (i + 1..n).find(|&j| color(j) != color(i)).unwrap_or(n);
            self.count += 1;
            self.cut(i, i, end);
            i = end;
        }
    }

    /// Points with the same lines can change places, and so can unknowns that
    /// look the same. Any order of them gives the same drawing, so they need
    /// not be told apart one by one. Number them instead.
    fn number(&mut self, net: &Net) {
        self.seen.clear();
        let mut before = |look: u64| {
            let k = self.seen.entry(look).or_default();
            *k += 1;
            *k - 1
        };
        for (v, c) in self.color.iter_mut().enumerate() {
            let near = &self.near[self.from[v] as usize..self.from[v + 1] as usize];
            let ends = near.iter().fold(0u64, |s, &(u, k)| {
                s.wrapping_add(mix(u.into(), self.shade[k as usize]))
            });
            let k = before(mix(*c, ends));
            if k > 0 {
                *c = mix(*c, 99 + k);
            }
        }
        let mut from = 0;
        for (v, &look) in net.look.iter().enumerate() {
            let own = net.event[from..].iter();
            let to = from + own.take_while(|e| e.0 as usize == v).count();
            let own = &mut self.color[from..to];
            let k = before(own.iter().fold(look, |l, &c| mix(l, c)));
            if k > 0 {
                own.iter_mut().for_each(|c| *c = mix(*c, 99 + k));
            }
            from = to;
        }
    }

    /// Split the class from `start` to `end`. Its points stand in the order of
    /// their sums, those before `from` have none.
    fn cut(&mut self, start: usize, from: usize, end: usize) {
        let (mut open, mut last) = (start, 0);
        if from == start {
            last = self.sum[self.order[from] as usize];
        }
        self.list.clear();
        for i in from..end {
            let v = self.order[i] as usize;
            let sum = std::mem::take(&mut self.sum[v]);
            if sum != last {
                self.size[open] = (i - open) as u32;
                self.list.push(open as u32);
                (open, last) = (i, sum);
            }
            self.rank[v] = i as u32;
            self.class[v] = open as u32;
        }
        self.size[open] = (end - open) as u32;
        if self.list.is_empty() {
            return;
        }
        self.count += self.list.len();
        self.list.push(open as u32);
        // What the whole class says about the others is known or waits. So one
        // of the new ones can be left out, the largest if there is a choice.
        let skip = if self.waits[start] {
            start as u32
        } else {
            let size = |c: &&u32| self.size[**c as usize];
            *self.list.iter().max_by_key(size).unwrap()
        };
        for &c in self.list.iter().filter(|c| **c != skip) {
            self.queue.push(c);
            self.waits[c as usize] = true;
        }
    }

    /// Tell points apart by their lines to one class after the other until
    /// that finds no more differences.
    fn settle(&mut self) {
        while let Some(s) = self.queue.pop() {
            let s = s as usize;
            self.waits[s] = false;
            if self.count == self.order.len() {
                continue;
            }
            self.list.clear();
            let own = s..s + self.size[s] as usize;
            self.list.extend_from_slice(&self.order[own]);
            for &v in &self.list {
                let v = v as usize;
                for &(u, k) in &self.near[self.from[v] as usize..self.from[v + 1] as usize] {
                    let c = self.class[u as usize] as usize;
                    if self.size[c] == 1 {
                        continue;
                    }
                    let sum = &mut self.sum[u as usize];
                    if *sum == 0 {
                        if self.met[c] == 0 {
                            self.hit.push(c as u32);
                        }
                        self.met[c] += 1;
                        let to = c + (self.size[c] - self.met[c]) as usize;
                        let at = self.rank[u as usize];
                        let w = std::mem::replace(&mut self.order[to], u);
                        self.order[at as usize] = w;
                        self.rank[w as usize] = at;
                        self.rank[u as usize] = to as u32;
                    }
                    *sum += self.shade[k as usize];
                }
            }
            let mut hit = std::mem::take(&mut self.hit);
            hit.sort_unstable();
            for c in hit.drain(..) {
                let c = c as usize;
                let end = c + self.size[c] as usize;
                let from = end - std::mem::take(&mut self.met[c]) as usize;
                self.order[from..end].sort_unstable_by_key(|&v| self.sum[v as usize]);
                self.cut(c, from, end);
            }
            self.hit = hit;
        }
    }

    /// Some points still look alike. Take one out of a smallest class.
    fn single(&mut self) {
        let n = self.order.len();
        while self.size[self.alone] == 1 {
            self.alone += 1;
        }
        let (mut best, mut i) = (self.alone, self.alone);
        while i < n && self.size[best] > 2 {
            if self.size[i] > 1 && self.size[i] < self.size[best] {
                best = i;
            }
            i += self.size[i] as usize;
        }
        self.size[best] -= 1;
        let last = best + self.size[best] as usize;
        self.size[last] = 1;
        self.class[self.order[last] as usize] = last as u32;
        self.count += 1;
        self.queue.push(last as u32);
        self.waits[last] = true;
    }

    /// The whole drawing with its points in this order.
    fn write(&mut self, net: &Net) {
        let n = self.order.len();
        self.key.clear();
        put(&mut self.key, n as u64);
        // Points of one color stand together.
        let mut i = 0;
        while i < n {
            let words = net.about(self.order[i]);
            let same = |v: &&u32| net.about(**v) == words;
            let run = self.order[i..].iter().take_while(same).count();
            put(&mut self.key, run as u64);
            put(&mut self.key, words.len() as u64);
            words.iter().for_each(|&w| put(&mut self.key, w));
            i += run;
        }
        // Each kind of line once, and then only its number.
        let kinds = net.kinds.len();
        self.list.clear();
        self.list.extend(0..kinds as u32);
        self.list.sort_unstable_by_key(|&k| net.kinds[k as usize]);
        put(&mut self.key, kinds as u64);
        fill(&mut self.sum, kinds, 0);
        for (i, &k) in self.list.iter().enumerate() {
            self.sum[k as usize] = i as u64;
            let kind = net.kinds[k as usize];
            put(&mut self.key, kind >> 56);
            put(&mut self.key, kind & ((1 << 56) - 1));
        }
        for (i, &v) in self.order.iter().enumerate() {
            let v = v as usize;
            self.codes.clear();
            for &(u, k) in &self.near[self.from[v] as usize..self.from[v + 1] as usize] {
                let j = self.rank[u as usize] as usize;
                if j <= i {
                    self.codes
                        .push(j as u64 * kinds as u64 + self.sum[k as usize]);
                }
            }
            self.codes.sort_unstable();
            put(&mut self.key, self.codes.len() as u64);
            let mut last = 0;
            for &c in &self.codes {
                put(&mut self.key, c - last);
                last = c;
            }
        }
    }
}

/// The lists are kept from one drawing to the next.
#[derive(Default)]
pub(super) struct Net {
    /// The words that describe point `i` end at `ends[i]`.
    words: Vec<u64>,
    ends: Vec<u32>,
    /// The two ends of each line and its place among the kinds.
    lines: Vec<(u32, u32, u32)>,
    kinds: Vec<u64>,
    number: Map<u64, u32>,
    /// Exactly one event of each set happens. The point that says so and where
    /// the set ends in `events`.
    sets: Vec<(u32, u32)>,
    events: Vec<u32>,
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
    /// The first event of each unknown.
    base: Vec<u32>,
    /// Room for one condition: its plain form, and who takes each label.
    shape: Shape,
    count: Vec<u32>,
    takers: Vec<u32>,
}

impl Net {
    fn clear(&mut self) {
        self.words.clear();
        self.ends.clear();
        self.lines.clear();
        self.kinds.clear();
        self.number.clear();
        self.sets.clear();
        self.events.clear();
        self.event.clear();
        self.look.clear();
        self.weighs.clear();
        self.base.clear();
    }
    pub(super) fn size(&self) -> usize {
        self.ends.len() + self.lines.len()
    }
    fn point(&mut self, words: &[u64]) -> u32 {
        self.words.extend_from_slice(words);
        self.ends.push(self.words.len() as u32);
        self.ends.len() as u32 - 1
    }
    /// The words that describe a point.
    fn about(&self, v: u32) -> &[u64] {
        let v = v as usize;
        let from = if v == 0 { 0 } else { self.ends[v - 1] };
        &self.words[from as usize..self.ends[v] as usize]
    }
    fn line(&mut self, a: u32, b: u32, kind: u64) {
        // Most lines are of the same kind as the one before.
        let last = self.lines.last().map(|l| l.2);
        let k = match last.filter(|&k| self.kinds[k as usize] == kind) {
            Some(k) => k,
            None => *self.number.entry(kind).or_insert_with(|| {
                self.kinds.push(kind);
                self.kinds.len() as u32 - 1
            }),
        };
        self.lines.push((a, b, k));
    }
    /// Exactly one of the events from here on, or at most one.
    fn only(&mut self, from: usize, exactly: bool) {
        let node = if let [a, b] = self.events[from..] {
            self.line(a, b, if exactly { EITHER } else { NOT });
            GONE
        } else {
            let p = self.point(&[if exactly { ONE } else { FEW }]);
            for i in from..self.events.len() {
                self.line(p, self.events[i], IN);
            }
            p
        };
        if exactly {
            self.sets.push((node, self.events.len() as u32));
        } else {
            self.events.truncate(from);
        }
    }

    pub(super) fn twin(&self, i: u32, j: u32) -> bool {
        self.look[i as usize] == self.look[j as usize]
    }

    /// The events of the set to branch on, as unknown and positions. If there
    /// are any, a set of unknowns to settle first.
    pub(super) fn choose(&self, rank: &[u32], first: impl Fn(u32) -> bool) -> Vec<(u32, Mask)> {
        let mut looks = vec![];
        let mut from = 0;
        let sets = self.sets.iter().map(|&(node, end)| {
            let own = from..end as usize;
            from = own.end;
            (node, &self.events[own])
        });
        let mut score = |(node, events): &(u32, &[u32])| {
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
        let (_, events) = sets.min_by_key(|s| score(s)).unwrap();
        events
            .iter()
            .map(|&e| {
                let (v, p) = self.event[e as usize];
                (v, 1 << p)
            })
            .collect()
    }

    /// Points that a trade can carry to each other have the same color.
    pub(super) fn colors(&self, marks: &[u32]) -> Vec<u32> {
        let mut c = Classes::default();
        c.start(self, None, marks, false);
        c.settle();
        c.class
    }

    /// The whole drawing with its points in an order that depends on the
    /// drawing alone, as far as symmetry allows, and on a point singled out.
    /// Leaves that order as well.
    pub(super) fn name(&self, c: &mut Classes, single: Option<u32>, marks: &[u32]) {
        c.start(self, single, marks, true);
        loop {
            c.settle();
            if c.count == c.order.len() {
                return c.write(self);
            }
            c.single();
        }
    }
}

/// Drawings as they stood, with the names they got. Only a new one has to be
/// named.
#[derive(Default)]
pub(super) struct Drawn {
    names: Map<Box<[u64]>, Rc<[u8]>>,
    pub(super) bytes: usize,
    /// How many were looked up, and how many of them were there.
    asked: usize,
    met: usize,
    /// The one at hand. Empty if it is not to be kept.
    whole: Vec<u64>,
}

impl Drawn {
    /// The name that the same drawing got before.
    pub(super) fn find(&mut self, net: &Net) -> Option<Rc<[u8]>> {
        self.whole.clear();
        // Where hardly any come back, keeping them is not worth the time.
        if self.asked > 255 && self.met < self.asked / 16 {
            self.forget();
            return None;
        }
        if net.ends.len() >> 24 > 0 || net.kinds.len() >> 16 > 0 {
            return None;
        }
        let sizes = [&net.words.len(), &net.ends.len(), &net.kinds.len()];
        self.whole.extend(sizes.map(|&n| n as u64));
        self.whole.extend_from_slice(&net.words);
        self.whole.extend_from_slice(&net.kinds);
        self.whole.extend(net.ends.iter().map(|&e| u64::from(e)));
        let line =
            |&(a, b, k): &(u32, u32, u32)| u64::from(a) << 40 | u64::from(b) << 16 | u64::from(k);
        self.whole.extend(net.lines.iter().map(line));
        let name = self.names.get(&self.whole[..]).cloned();
        self.asked += 1;
        self.met += usize::from(name.is_some());
        name
    }

    /// Keep the name of the drawing at hand. All of them take at most so many
    /// bytes.
    pub(super) fn keep(&mut self, name: Rc<[u8]>, most: usize) {
        let size = 8 * self.whole.len() + name.len() + KEPT;
        if self.bytes + size > most {
            self.forget();
        }
        if size <= most && !self.whole.is_empty() {
            self.names.insert(self.whole[..].into(), name);
            self.bytes += size;
        }
    }

    pub(super) fn forget(&mut self) {
        self.names.clear();
        self.bytes = 0;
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

impl Net {
    /// Draw a part. `place` tells where in it each unknown stands.
    pub(super) fn draw<W: Weight>(&mut self, st: &State<W>, place: &[u32]) {
        self.clear();
        let net = self;
        let mut words = vec![];
        for (i, &m) in st.dom.iter().enumerate() {
            net.base.push(net.event.len() as u32);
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
        fill(&mut net.load, st.vars.len(), 0);
        fill(&mut net.heft, net.event.len(), 0);
        // Differences a hash cannot see are settled by comparing in full.
        let look =
            |(&m, g): (&Mask, &Option<_>)| mix(mix(m as u64, (m >> 64) as u64), g.is_some().into());
        net.look.extend(st.dom.iter().zip(&st.gain).map(look));
        let weighs = |g: &Option<_>| g.is_some() && !W::LEAST;
        net.weighs.extend(st.gain.iter().map(weighs));
        let at = |v: u32| place[v as usize] as usize;
        let base = std::mem::take(&mut net.base);
        // The events of an unknown stand in the order of its positions.
        let spots = |i: usize| bits(st.dom[i]).zip(base[i]..);
        let spot = |i: usize, p: usize| base[i] + (st.dom[i] & ((1 << p) - 1)).count_ones();
        for i in 0..st.dom.len() {
            let from = net.events.len();
            net.events.extend(spots(i).map(|x| x.1));
            net.only(from, true);
        }
        for p in &st.pairs {
            let (a, b) = (at(p.a), at(p.b));
            let (da, db) = (st.dom[a], st.dom[b]);
            let yes: u32 = bits(da).map(|i| (p.with(i) & db).count_ones()).sum();
            // Draw what is excluded or what is allowed, whichever is less.
            let few = 2 * yes >= da.count_ones() * db.count_ones();
            if !few {
                let c = net.point(&[PAIR]);
                spots(a).for_each(|x| net.line(c, x.1, IN));
                spots(b).for_each(|x| net.line(c, x.1, IN));
            }
            for (i, e) in spots(a) {
                for j in bits(if few { db & !p.with(i) } else { db & p.with(i) }) {
                    net.line(e, spot(b, j), if few { NOT } else { BOTH });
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
                    let mut s = std::mem::take(&mut net.shape);
                    let says = r.shape(|v| (st.dom[at(v)], base[at(v)]), &mut s);
                    let unit = says && s.rhs == 1 && s.worth.iter().all(|x| x.1 < 2);
                    if !says || r.implied && !r.apart {
                        // The drawing is complete without it.
                    } else if unit && !r.implied && r.op != Op::Differ {
                        let from = net.events.len();
                        let own = s.worth.iter().filter(|x| x.1 == 1);
                        net.events.extend(own.map(|x| x.0));
                        net.only(from, r.op == Op::Equal);
                    } else {
                        let kind = if r.implied { AID } else { ROW };
                        let c = net.point(&[kind + r.op as u64, s.rhs as u64]);
                        for &(e, x) in s.worth.iter().filter(|x| x.1 != 0) {
                            net.line(c, e, WORTH | small(x));
                        }
                    }
                    net.shape = s;
                    if !says {
                        continue;
                    }
                    for (v, xs) in &r.terms {
                        let i = at(*v);
                        net.load[i] += (1 << 32) >> r.terms.len().min(32);
                        let mut look = k;
                        for (p, e) in spots(i) {
                            look = mix(look, xs[p] as u64);
                            let heft = &mut net.heft[e as usize];
                            *heft = heft.saturating_add(xs[p]);
                        }
                        net.look[i] = net.look[i].wrapping_add(look);
                    }
                }
                Con::Group(g) => {
                    fill(&mut net.count, g.labels, 0);
                    for (v, xs) in &g.terms {
                        for p in bits(st.dom[at(*v)]) {
                            net.count[xs[p] as usize] += 1;
                        }
                    }
                    let used = net.count.iter().filter(|&&n| n > 0).count();
                    let mut all = 0;
                    for n in &mut net.count {
                        all += std::mem::replace(n, all);
                    }
                    fill(&mut net.takers, all as usize, 0);
                    for (v, xs) in &g.terms {
                        for (p, e) in spots(at(*v)) {
                            let n = &mut net.count[xs[p] as usize];
                            net.takers[*n as usize] = e;
                            *n += 1;
                        }
                    }
                    // Each label's takers end where the next one's start.
                    let mut start = 0;
                    for l in 0..g.labels {
                        let own = start..net.count[l] as usize;
                        start = own.end;
                        if own.len() > 1 {
                            let from = net.events.len();
                            net.events.extend_from_slice(&net.takers[own]);
                            net.only(from, used == g.terms.len());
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
                                for (p, e) in spots(at(v)) {
                                    net.line(c, e, SLOT | slot << 8 | p as u64);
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
                    // The points of the steps follow each other.
                    let step = net.ends.len() as u32;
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
                        let mut slot = 0;
                        match s {
                            Step::Read(v, xs) => {
                                for (p, e) in spots(at(*v)) {
                                    net.line(c, e, WORTH | small(xs[p]));
                                }
                            }
                            Step::Sum(_, ts) => {
                                for (k, j) in ts {
                                    net.line(c, step + *j, SLOT | small(*k));
                                }
                            }
                            _ => s.args(|j| {
                                slot += u64::from(matches!(s, Step::Rest(..) | Step::Look(..)));
                                net.line(c, step + j, SLOT | slot);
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
                    let point = net.ends.len() as u32;
                    for &x in &l.needed {
                        net.point(&[POINT, u64::from(l.joined) * 2 + u64::from(x)]);
                    }
                    // Of a directed pair the two ends differ.
                    let (from, to) = (END, END | u64::from(l.directed));
                    for &(a, b) in &l.fixed {
                        let c = net.point(&[JOIN, 1]);
                        net.line(c, point + a, from);
                        net.line(c, point + b, to);
                    }
                    fill(&mut net.count, l.needed.len(), 0);
                    for q in &l.pairs {
                        net.count[q.a as usize] += 1;
                        net.count[q.b as usize] += 1;
                    }
                    for q in &l.pairs {
                        let c = net.point(&[JOIN]);
                        net.line(c, point + q.a, from);
                        net.line(c, point + q.b, to);
                        let i = at(q.by);
                        net.look[i] = net.look[i].wrapping_add(mix(k, c.into()));
                        for p in bits(q.yes & st.dom[i]) {
                            net.line(c, spot(i, p), IN);
                        }
                        for e in [q.a, q.b] {
                            net.load[i] += (1 << 32) >> net.count[e as usize].min(32);
                        }
                    }
                }
            }
        }
        net.base = base;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Draw every way to give each two of `n` points one of the lines, and
    /// count the names.
    fn names(n: u32, lines: &[Option<u64>]) -> usize {
        let pairs: Vec<_> = (0..n).flat_map(|b| (0..b).map(move |a| (a, b))).collect();
        let mut seen = std::collections::HashSet::new();
        let mut classes = Classes::default();
        for mut code in 0..lines.len().pow(pairs.len() as u32) {
            let mut net = Net::default();
            for _ in 0..n {
                net.point(&[EVENT]);
            }
            for &(a, b) in &pairs {
                if let Some(kind) = lines[code % lines.len()] {
                    net.line(a, b, kind);
                }
                code /= lines.len();
            }
            net.name(&mut classes, None, &[]);
            seen.insert(classes.key.clone());
        }
        seen.len()
    }

    /// As many names as there are drawings when the numbers of the points do
    /// not count. So no two different ones share a name, and none has two.
    #[test]
    fn a_name_is_the_drawing_without_the_numbers() {
        assert_eq!(names(6, &[None, Some(IN)]), 156);
        assert_eq!(names(4, &[None, Some(NOT), Some(WORTH | small(-1))]), 66);
    }
}
