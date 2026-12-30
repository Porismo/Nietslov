//! A question that is long and thin is best settled from one end to the
//! other: few settled unknowns still matter at any time.
use super::{line::TOIL, name::mix, Con, List, Solver, State, Weight, GONE};

/// Conditions on more unknowns than this pass on a sum, not their unknowns.
const WIDE: usize = 12;
/// Bits are counted in eighths.
const EIGHTHS: u32 = 8;
/// An order may meet at most so many different choices, in parts of 2^16.
const NARROW: u128 = 1 << 42;
/// So many units of work go into finding a better one.
const LOOK: usize = 32;

/// The powers of the eighth root of two up to two, in parts of 2^16.
const ROOTS: [u64; 8] = [65536, 71468, 77936, 84990, 92682, 101_070, 110_218, 120_194];

/// The eighths of bits that tell so many things apart.
fn log(n: u64) -> u32 {
    let n = n.max(1);
    let top = n << n.leading_zeros() >> 47;
    let part = ROOTS[1..].iter().filter(|r| **r <= top).count() as u32;
    EIGHTHS * (63 - n.leading_zeros()) + part
}

/// Who shares a condition with whom.
struct Near {
    bits: Vec<u32>,
    /// All neighbours, and those by conditions that pass on no sum.
    with: [Vec<Vec<u32>>; 2],
    sums: Vec<Sum>,
    /// The sums that each unknown can move, and how far.
    moves: Vec<Vec<(u32, i64)>>,
    /// The part of these sums that it can move, all together.
    pull: Vec<i64>,
}

/// A condition that remembers one thing about its settled unknowns.
struct Sum {
    who: Vec<u32>,
    terms: usize,
    /// How far the terms can move it, and where that has to end.
    span: i64,
    rhs: i64,
    wide: bool,
    kind: Kind,
}

enum Kind {
    Sum,
    /// A point of a web. How the open ones are joined is hard to foresee. They
    /// count just enough to prefer few of them.
    Point,
    /// Which labels are taken, no matter by whom.
    Labels(Vec<u32>),
}

/// The bits that tell apart the sets of 0, 1, 2, … of so many labels, each
/// less than the given size. Beyond 2^40 sets all are alike.
fn sets(labels: usize, sizes: usize) -> Vec<u32> {
    let mut count = 1;
    let next = |k| {
        let left = (labels as u64).saturating_sub(k);
        let more = (count * left / (k + 1)).min(1 << 40);
        log(std::mem::replace(&mut count, more))
    };
    (0..sizes as u64).map(next).collect()
}

/// How far an order has got with a sum: the open terms, how far the settled
/// ones can move it, and the bits of these.
type Open = (usize, i64, u32);

impl Sum {
    /// The bits that tell the sums apart which can still be met or missed.
    fn keeps(&self, (open, met, bits): Open) -> u32 {
        if open == 0 || open == self.terms {
            return 0;
        }
        match &self.kind {
            Kind::Sum => {
                let count = met.min(self.rhs) - (self.rhs - (self.span - met)).max(0) + 1;
                log(count.max(1) as u64).min(bits)
            }
            Kind::Point => 1,
            Kind::Labels(sets) => sets[self.terms - open].min(bits),
        }
    }
}

/// An order on its way, and what it has to remember.
struct Trail<'a> {
    near: &'a Near,
    order: Vec<u32>,
    done: Vec<bool>,
    /// The open neighbours of each unknown, of both kinds.
    open: [Vec<u32>; 2],
    sums: Vec<Open>,
    /// Open unknowns with settled neighbours, and since when they have some.
    edge: Vec<u32>,
    since: Vec<usize>,
    /// The bits to remember if narrow sums count by their unknowns or by
    /// what they add up to.
    width: [i64; 2],
    /// The lesser number after each step.
    guess: Vec<u32>,
}

impl<'a> Trail<'a> {
    fn new(near: &'a Near) -> Self {
        let n = near.bits.len();
        let count = |w: &Vec<Vec<u32>>| w.iter().map(|w| w.len() as u32).collect();
        Self {
            near,
            order: Vec::with_capacity(n),
            done: vec![false; n],
            open: near.with.each_ref().map(count),
            sums: near.sums.iter().map(|s| (s.terms, 0, 0)).collect(),
            edge: vec![],
            since: vec![usize::MAX; n],
            width: [0; 2],
            guess: Vec::with_capacity(n),
        }
    }

    /// What one more unknown adds to the bits to remember.
    fn gain(&self, v: usize, by: usize) -> i64 {
        let (near, open) = (self.near, &self.open[by]);
        let last = |u: &&u32| self.done[**u as usize] && open[**u as usize] == 1;
        let gone = near.with[by][v].iter().filter(last);
        let gone: u32 = gone.map(|&u| near.bits[u as usize]).sum();
        let stays = if open[v] > 0 { near.bits[v] } else { 0 };
        let mut gain = i64::from(stays) - i64::from(gone);
        for &(k, far) in &near.moves[v] {
            let s = &near.sums[k as usize];
            if by == 1 || s.wide {
                let (left, met, bits) = self.sums[k as usize];
                gain += i64::from(s.keeps((left - 1, met + far, bits + near.bits[v])));
                gain -= i64::from(s.keeps((left, met, bits)));
            }
        }
        gain
    }

    fn add(&mut self, v: usize) {
        for by in 0..2 {
            self.width[by] += self.gain(v, by);
        }
        let near = self.near;
        self.done[v] = true;
        self.order.push(v as u32);
        self.guess.push(self.width[0].min(self.width[1]) as u32);
        for (open, with) in self.open.iter_mut().zip(&near.with) {
            with[v].iter().for_each(|&u| open[u as usize] -= 1);
        }
        let mut met = |u: u32| {
            if !self.done[u as usize] && self.since[u as usize] == usize::MAX {
                self.since[u as usize] = self.order.len();
                self.edge.push(u);
            }
        };
        near.with[0][v].iter().for_each(|&u| met(u));
        for &(k, far) in &near.moves[v] {
            near.sums[k as usize].who.iter().for_each(|&u| met(u));
            let s = &mut self.sums[k as usize];
            *s = (s.0 - 1, s.1 + far, s.2 + near.bits[v]);
        }
        self.edge.retain(|&u| u != v as u32);
    }

    /// Go on where the fewest bits are added. Of these, who can move sums
    /// the furthest may leave the least open. Then who has waited longest.
    fn next(&self, by: usize, far: bool) -> usize {
        let edge = self.edge.iter().map(|&v| v as usize);
        let pull = |v: usize| std::cmp::Reverse(if far { self.near.pull[v] } else { 0 });
        let next = edge.min_by_key(|&v| (self.gain(v, by), pull(v), self.since[v], v));
        next.unwrap_or_else(|| {
            let rest = (0..self.done.len()).filter(|&v| !self.done[v]);
            rest.min_by_key(|&v| (self.near.with[0][v].len(), v))
                .unwrap()
        })
    }
}

/// Roughly how many different choices an order meets that has to remember so
/// many bits after each step.
pub(super) fn choices(guess: &[u32]) -> u128 {
    let part = |&w: &u32| u128::from(ROOTS[(w % EIGHTHS) as usize]) << (w / EIGHTHS).min(80);
    guess.iter().map(part).sum()
}

impl Near {
    /// These unknowns share a condition.
    fn tie(&mut self, scope: &[u32], by: usize) {
        for &a in scope {
            let others = scope.iter().filter(|&&b| b != a);
            self.with[by][a as usize].extend(others);
        }
    }

    /// An order from one end on, and how many choices it meets. None if these
    /// are as many as the given number or more.
    fn from(
        &self,
        start: usize,
        (by, far): (usize, bool),
        most: u128,
        steps: &mut usize,
    ) -> Option<(u128, Vec<u32>)> {
        let mut trail = Trail::new(self);
        let (mut next, mut all) = (start, 0);
        loop {
            trail.add(next);
            all += choices(&trail.guess[trail.guess.len() - 1..]);
            if all >= most {
                return None;
            }
            if trail.order.len() == self.bits.len() {
                return Some((all, trail.order));
            }
            let ties =
                |&v: &u32| self.with[by][v as usize].len() + 2 * self.moves[v as usize].len();
            *steps += trail.edge.iter().map(|v| 4 + ties(v)).sum::<usize>();
            next = trail.next(by, far);
        }
    }

    /// An unknown that is far from the given one.
    fn far(&self, from: usize) -> usize {
        let with = &self.with[0];
        let mut seen = vec![false; self.bits.len()];
        seen[from] = true;
        let mut layer = vec![from];
        loop {
            let mut next = vec![];
            for &v in &layer {
                for &u in &with[v] {
                    if !std::mem::replace(&mut seen[u as usize], true) {
                        next.push(u as usize);
                    }
                }
            }
            if next.is_empty() {
                return layer
                    .into_iter()
                    .min_by_key(|&v| (with[v].len(), v))
                    .unwrap();
            }
            layer = next;
        }
    }
}

/// Unknowns in the order in which they are settled. The value of a function
/// follows as soon as its arguments are settled.
struct Settled {
    order: Vec<u32>,
    done: Vec<bool>,
    values: Vec<bool>,
    /// How many arguments are open, and the value.
    open: Vec<(usize, u32)>,
    args: Vec<Vec<u32>>,
}

impl Settled {
    fn new<W: Weight>(s: &Solver<W>, st: &State<W>) -> Self {
        let n = st.vars.len();
        let mut line = Self {
            order: Vec::with_capacity(n),
            done: vec![false; n],
            values: vec![false; n],
            open: vec![],
            args: vec![vec![]; n],
        };
        for c in &st.cons {
            let Con::Table(t) = c else { continue };
            let mut slots = t.slots.iter().map(|x| x.0).filter(|&v| v != GONE);
            let mut args: Vec<u32> = slots.by_ref().map(|v| s.place[v as usize]).collect();
            if t.slots.last().unwrap().0 == GONE {
                continue;
            }
            let value = args.pop().unwrap();
            args.sort_unstable();
            args.dedup();
            if args.is_empty() || args.contains(&value) {
                continue;
            }
            line.values[value as usize] = true;
            for &a in &args {
                line.args[a as usize].push(line.open.len() as u32);
            }
            line.open.push((args.len(), value));
        }
        line
    }

    fn done(mut self) -> Vec<u32> {
        (0..self.done.len() as u32).for_each(|v| self.add(v));
        self.order
    }

    fn add(&mut self, v: u32) {
        if std::mem::replace(&mut self.done[v as usize], true) {
            return;
        }
        self.order.push(v);
        for k in std::mem::take(&mut self.args[v as usize]) {
            self.open[k as usize].0 -= 1;
            if self.open[k as usize].0 == 0 {
                self.add(self.open[k as usize].1);
            }
        }
    }
}

impl<W: Weight> Solver<'_, W> {
    /// The order for settling all choices alike. It leaves few conditions open
    /// at a time. Then the bits it has to remember after each step are given
    /// too. If that is always too much, it goes by the parts that the unknowns
    /// play.
    pub(super) fn line_order(&self, st: &State<W>, steps: &mut usize) -> (Vec<u32>, Vec<u32>) {
        let mut line = Settled::new(self, st);
        let near = self.near(st);
        let best = near.as_ref().and_then(|n| Some((n, n.best(steps)?)));
        let Some((near, best)) = best else {
            self.roles(st, &mut line, steps);
            return (line.done(), vec![]);
        };
        for v in best {
            if !line.values[v as usize] {
                line.add(v);
            }
        }
        let order = line.done();
        let guess = near.along(&order);
        (order, guess)
    }

    /// Settle unknowns first that play few parts in the conditions. What
    /// they leave looks the same for all the others.
    fn roles(&self, st: &State<W>, line: &mut Settled, steps: &mut usize) {
        let n = st.vars.len();
        let at = |v: u32| self.place[v as usize];
        let mut cons: Vec<(u64, Vec<(u32, u64)>)> = vec![];
        for c in st.cons.iter().filter(|c| !c.implied()) {
            let mut who: Vec<(u32, u64)> = vec![];
            let mut add = |v: u32, k: u64| match who.iter_mut().find(|w| w.0 == at(v)) {
                Some(w) => w.1 = w.1.wrapping_add(k),
                None => who.push((at(v), k)),
            };
            let kind = match c {
                Con::Row(r) => {
                    let worth = |xs: &List| xs.iter().fold(7, |h, &x| mix(h, x as u64));
                    r.terms.iter().for_each(|(v, xs)| add(*v, worth(xs)));
                    r.op as u64
                }
                Con::Table(t) => {
                    let last = t.slots.len() - 1;
                    for (k, s) in t.slots.iter().enumerate().filter(|s| s.1 .0 != GONE) {
                        let k = if t.fun.commutes && k < last { 0 } else { k };
                        add(s.0, mix(t.fun.id.into(), k as u64));
                    }
                    3
                }
                Con::Form(f) => {
                    f.roles(add);
                    4 + f.op as u64
                }
                _ => continue,
            };
            if who.len() > 2 {
                cons.push((kind, who));
            }
        }
        let size: usize = cons.iter().map(|c| c.1.len()).sum();
        if cons.is_empty() || size.saturating_mul(n) > 1 << 22 {
            for v in (0..n).filter(|&v| !line.values[v]).collect::<Vec<_>>() {
                line.add(v as u32);
            }
            return;
        }
        *steps += size * n / 2;
        let mut mine: Vec<Vec<(u32, u64)>> = vec![vec![]; n];
        for (k, (_, who)) in cons.iter().enumerate() {
            who.iter()
                .for_each(|&(v, r)| mine[v as usize].push((k as u32, r)));
        }
        let mut met = vec![0u64; cons.len()];
        let mut seen = vec![];
        loop {
            let mut best = None;
            for v in (0..n).filter(|&v| !line.done[v] && !line.values[v]) {
                seen.clear();
                let part = |&(k, r): &(u32, u64)| {
                    let k = k as usize;
                    mix(mix(cons[k].0, r), met[k])
                };
                seen.extend(mine[v].iter().map(part));
                seen.sort_unstable();
                seen.dedup();
                let old = mine[v].iter().filter(|m| met[m.0 as usize] != 0).count();
                let score = (seen.len(), std::cmp::Reverse(old), v);
                if best.is_none_or(|b| score < b) {
                    best = Some(score);
                }
            }
            let Some((_, _, v)) = best else {
                return;
            };
            let from = line.order.len();
            line.add(v as u32);
            for &v in &line.order[from..] {
                for &(k, r) in &mine[v as usize] {
                    met[k as usize] = met[k as usize].wrapping_add(mix(r, 1));
                }
            }
        }
    }

    /// Who is near to whom. None if a condition is too long to tell.
    fn near(&self, st: &State<W>) -> Option<Near> {
        let n = st.vars.len();
        let at = |v: u32| self.place[v as usize];
        let bits = st.dom.iter().map(|m| log(m.count_ones().into()));
        let mut near = Near {
            bits: bits.collect(),
            with: [vec![vec![]; n], vec![vec![]; n]],
            sums: vec![],
            moves: vec![vec![]; n],
            pull: vec![0; n],
        };
        let mut scope = vec![];
        for c in &st.cons {
            scope.clear();
            c.each(|v| scope.push(at(v)));
            scope.sort_unstable();
            scope.dedup();
            let wide = scope.len() > WIDE;
            match c {
                Con::Row(r) => {
                    let (mut rhs, mut span) = (r.rhs, 0);
                    for (v, xs) in &r.terms {
                        let v = at(*v) as usize;
                        let (lo, hi) = xs.ends(st.dom[v]);
                        (rhs, span) = (rhs - lo, span + hi - lo);
                        near.moves[v].push((near.sums.len() as u32, hi - lo));
                    }
                    near.sums.push(Sum {
                        who: scope.clone(),
                        terms: r.terms.len(),
                        span,
                        rhs,
                        wide,
                        kind: Kind::Sum,
                    });
                    if !wide {
                        near.tie(&scope, 0);
                    }
                }
                Con::Links(l) => {
                    // Settled pairs matter through their end points.
                    let mut ends = vec![vec![]; l.needed.len()];
                    for p in &l.pairs {
                        ends[p.a as usize].push(at(p.by));
                        ends[p.b as usize].push(at(p.by));
                    }
                    for mut who in ends {
                        who.sort_unstable();
                        who.dedup();
                        let k = near.sums.len() as u32;
                        let moves = &mut near.moves;
                        who.iter().for_each(|&v| moves[v as usize].push((k, 0)));
                        if wide {
                            near.tie(&who, 0);
                        }
                        near.sums.push(Sum {
                            terms: who.len(),
                            who,
                            span: 0,
                            rhs: 0,
                            wide: false,
                            kind: Kind::Point,
                        });
                    }
                    if !wide {
                        near.tie(&scope, 0);
                    }
                }
                Con::Group(g) => {
                    let k = near.sums.len() as u32;
                    let moves = &mut near.moves;
                    (g.terms.iter()).for_each(|t| moves[at(t.0) as usize].push((k, 0)));
                    near.sums.push(Sum {
                        who: scope.clone(),
                        terms: g.terms.len(),
                        span: 0,
                        rhs: 0,
                        wide,
                        kind: Kind::Labels(sets(g.labels, g.terms.len())),
                    });
                    if !wide {
                        near.tie(&scope, 0);
                    }
                }
                _ if scope.len() > 4 * WIDE => return None,
                _ => (0..2).for_each(|by| near.tie(&scope, by)),
            }
        }
        for p in &st.pairs {
            (0..2).for_each(|by| near.tie(&[at(p.a), at(p.b)], by));
        }
        for w in near.with.iter_mut().flatten() {
            w.sort_unstable();
            w.dedup();
        }
        for (pull, moves) in near.pull.iter_mut().zip(&near.moves) {
            let part = |&(k, far): &(u32, i64)| {
                let span = near.sums[k as usize].span.max(1);
                ((i128::from(far) << 10) / i128::from(span)) as i64
            };
            *pull = moves.iter().map(part).sum();
        }
        Some(near)
    }
}

impl Near {
    /// The best order from one end to the other, if there is a good one.
    fn best(&self, steps: &mut usize) -> Option<Vec<u32>> {
        let n = self.bits.len();
        let slim = (0..n).min_by_key(|&v| (self.with[0][v].len(), v)).unwrap();
        let end = self.far(slim);
        let starts = [0, slim, end, self.far(end)].into_iter().chain(0..n);
        // Where all can move sums as far, that tells none apart.
        let same = self.pull.iter().all(|&p| p == self.pull[0]);
        let ways = [(0, true), (1, true), (0, false), (1, false)];
        let ways = &ways[..if same { 2 } else { 4 }];
        let (mut most, mut best) = (NARROW, None);
        for (k, start) in starts.enumerate() {
            // Look on for as long as that is cheap for what it can save.
            let enough = (most >> 13).min((LOOK * TOIL) as u128) as usize;
            if k > 0 && *steps > enough || k >= 4 && best.is_none() {
                break;
            }
            for &way in ways {
                if let Some(new) = self.from(start, way, most, steps) {
                    (most, best) = (new.0, Some(new.1));
                }
            }
        }
        // Classical elimination orderings: Tarjan-Yannakakis (1984) Maximum
        // Cardinality Search (exact perfect elimination order on chordal graphs)
        // and Rose (1970) Min-Fill (low treewidth/pathwidth on sparse graphs).
        // Evaluated strictly non-degrading against `most`.
        let mut try_cand = |order: Vec<u32>| {
            let cost = choices(&self.along(&order));
            if cost < most {
                most = cost;
                best = Some(order);
            }
        };
        if n >= 3 {
            *steps += n + self.with[0].iter().map(Vec::len).sum::<usize>();
            let mcs = self.mcs(slim);
            let mut mcs_rev = mcs.clone();
            mcs_rev.reverse();
            try_cand(mcs);
            try_cand(mcs_rev);
            if n <= 96 {
                if let Some(mf) = self.min_fill(steps) {
                    let mut mf_rev = mf.clone();
                    mf_rev.reverse();
                    try_cand(mf);
                    try_cand(mf_rev);
                }
            }
        }
        best
    }

    /// Tarjan-Yannakakis (1984) Maximum Cardinality Search on the primal graph.
    fn mcs(&self, start: usize) -> Vec<u32> {
        let n = self.bits.len();
        let mut visited = vec![false; n];
        let mut weight = vec![0u32; n];
        let mut order = Vec::with_capacity(n);
        let mut cur = start;
        for _ in 0..n {
            visited[cur] = true;
            order.push(cur as u32);
            for &u in &self.with[0][cur] {
                if !visited[u as usize] {
                    weight[u as usize] += 1;
                }
            }
            if order.len() == n {
                break;
            }
            cur = (0..n)
                .filter(|&v| !visited[v])
                .max_by_key(|&v| {
                    (
                        weight[v],
                        std::cmp::Reverse(self.with[0][v].len()),
                        std::cmp::Reverse(v),
                    )
                })
                .unwrap();
        }
        order
    }

    /// Rose (1970) Min-Fill elimination ordering on the primal graph (`n <= 96`)
    /// using `u128` adjacency bitsets so fill counting runs in `O(deg(v))`.
    fn min_fill(&self, steps: &mut usize) -> Option<Vec<u32>> {
        let n = self.bits.len();
        if n > 96 {
            return None;
        }
        let mut adj = vec![0u128; n];
        for (v, nbrs) in self.with[0].iter().enumerate() {
            for &u in nbrs {
                let u = u as usize;
                if u != v {
                    adj[v] |= 1u128 << u;
                    adj[u] |= 1u128 << v;
                }
            }
        }
        let mut alive = (1u128 << n) - 1;
        let mut order = Vec::with_capacity(n);
        for _ in 0..n {
            let mut best_v = 0usize;
            let mut best_key = (u32::MAX, u32::MAX, usize::MAX);
            let mut rem = alive;
            while rem != 0 {
                let v = rem.trailing_zeros() as usize;
                rem &= rem - 1;
                let nbrs = adj[v] & alive;
                let deg = nbrs.count_ones();
                let mut fill = 0u32;
                let mut scan = nbrs;
                while scan != 0 {
                    let u = scan.trailing_zeros() as usize;
                    scan &= scan - 1;
                    // Count missing edges among `nbrs` incident to `u`.
                    let missing = nbrs & !(adj[u] | (1u128 << u));
                    fill += missing.count_ones();
                }
                *steps += 1 + deg as usize;
                let key = (fill / 2, deg, v);
                if key < best_key {
                    best_key = key;
                    best_v = v;
                }
            }
            order.push(best_v as u32);
            alive &= !(1u128 << best_v);
            let nbrs = adj[best_v] & alive;
            let mut scan = nbrs;
            while scan != 0 {
                let u = scan.trailing_zeros() as usize;
                scan &= scan - 1;
                adj[u] |= nbrs & !(1u128 << u);
            }
        }
        Some(order)
    }

    /// What this order has to remember.
    fn along(&self, order: &[u32]) -> Vec<u32> {
        let mut trail = Trail::new(self);
        order.iter().for_each(|&v| trail.add(v as usize));
        trail.guess
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A grid of unknowns with four values each, tied to the ones beside them.
    /// Their names say nothing about their places.
    fn grid(wide: usize, long: usize) -> Near {
        let n = wide * long;
        let name = |i: usize| (i * 7 % n) as u32;
        let mut near = Near {
            bits: vec![log(4); n],
            with: [vec![vec![]; n], vec![vec![]; n]],
            sums: vec![],
            moves: vec![vec![]; n],
            pull: vec![0; n],
        };
        for i in 0..n {
            let beside = (i % wide + 1 < wide).then_some(i + 1);
            let after = (i + wide < n).then_some(i + wide);
            for j in beside.into_iter().chain(after) {
                (0..2).for_each(|by| near.tie(&[name(i), name(j)], by));
            }
        }
        near
    }

    #[test]
    fn long_and_thin_questions_are_settled_from_end_to_end() {
        let most = |near: &Near| {
            let order = near.best(&mut 0)?;
            let mut all = order.clone();
            all.sort_unstable();
            assert!(all.iter().enumerate().all(|(i, &v)| i as u32 == v));
            near.along(&order).into_iter().max()
        };
        for (wide, long) in [(1, 40), (2, 25), (3, 20), (4, 17), (5, 12)] {
            let found = most(&grid(wide, long)).unwrap();
            assert!(found <= (wide as u32 + 1) * log(4), "{wide} {long} {found}");
        }
        assert_eq!(most(&grid(15, 15)), None);
        // A long sum of small numbers is all there is to remember.
        let mut near = grid(1, 40);
        near.sums.push(Sum {
            who: (0..40).collect(),
            terms: 40,
            span: 120,
            rhs: 60,
            wide: true,
            kind: Kind::Sum,
        });
        near.moves = vec![vec![(0, 3)]; 40];
        assert!(most(&near).unwrap() <= 2 * log(4) + log(61));
        // Of a chain of different labels, the last one and which are taken.
        let mut near = grid(1, 12);
        near.bits = vec![log(12); 12];
        near.sums.push(Sum {
            who: (0..12).collect(),
            terms: 12,
            span: 0,
            rhs: 0,
            wide: false,
            kind: Kind::Labels(sets(12, 12)),
        });
        near.moves = vec![vec![(0, 0)]; 12];
        near.tie(&(0..12).collect::<Vec<_>>(), 0);
        assert_eq!(most(&near).unwrap(), log(12) + log(924));
    }
}
