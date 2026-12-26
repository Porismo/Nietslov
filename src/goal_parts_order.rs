//! A question that is long and thin is best settled from one end to the
//! other: few settled unknowns still matter at any time.
use super::{ends, name::mix, Con, List, Solver, State, Weight, GONE};

/// Conditions on more unknowns than this pass on a sum, not their unknowns.
const WIDE: usize = 12;
/// So many bits a sweep may have to remember at a time.
const NARROW: u32 = 24;

fn log(n: u64) -> u32 {
    64 - n.saturating_sub(1).leading_zeros()
}

/// Who shares a condition with whom.
struct Near {
    bits: Vec<u32>,
    with: Vec<Vec<u32>>,
    /// Wide conditions, with the bits needed to remember their state.
    sums: Vec<(Vec<u32>, u32)>,
}

impl Near {
    /// The order that starts at one unknown and its greatest width.
    fn from(&self, start: usize) -> (Vec<u32>, u32) {
        let n = self.bits.len();
        let mut open: Vec<u32> = self.with.iter().map(|w| w.len() as u32).collect();
        let mut done = vec![false; n];
        let mut touched = vec![usize::MAX; n];
        let mut edge: Vec<u32> = vec![];
        let mut left: Vec<usize> = self.sums.iter().map(|s| s.0.len()).collect();
        let mut member: Vec<Vec<u32>> = vec![vec![]; n];
        for (k, (vs, _)) in self.sums.iter().enumerate() {
            vs.iter().for_each(|&v| member[v as usize].push(k as u32));
        }
        let (mut width, mut most) = (0, 0);
        let mut order = Vec::with_capacity(n);
        let mut next = start;
        loop {
            done[next] = true;
            order.push(next as u32);
            for &u in &self.with[next] {
                let u = u as usize;
                open[u] -= 1;
                if done[u] {
                    width -= if open[u] == 0 { self.bits[u] } else { 0 };
                } else if touched[u] == usize::MAX {
                    touched[u] = order.len();
                    edge.push(u as u32);
                }
            }
            width += if open[next] > 0 { self.bits[next] } else { 0 };
            for &k in &member[next] {
                left[k as usize] -= 1;
            }
            let sums: u32 = (self.sums.iter().zip(&left))
                .filter(|(s, &l)| l > 0 && l < s.0.len())
                .map(|(s, _)| s.1)
                .sum();
            most = most.max(width + sums);
            if order.len() == n {
                return (order, most);
            }
            edge.retain(|&u| !done[u as usize]);
            // What the frontier gains, then who has waited longest.
            let gain = |v: usize| {
                let gone: u32 = self.with[v]
                    .iter()
                    .filter(|&&u| done[u as usize] && open[u as usize] == 1)
                    .map(|&u| self.bits[u as usize])
                    .sum();
                let stays = if open[v] > 0 { self.bits[v] } else { 0 };
                stays as i64 - i64::from(gone)
            };
            let best = edge
                .iter()
                .map(|&v| v as usize)
                .min_by_key(|&v| (gain(v), touched[v], v));
            next = best.unwrap_or_else(|| {
                let rest = (0..n).filter(|&v| !done[v]);
                rest.min_by_key(|&v| (self.with[v].len(), v)).unwrap()
            });
        }
    }

    /// An unknown that is far from the given one.
    fn far(&self, from: usize) -> usize {
        let mut seen = vec![false; self.bits.len()];
        seen[from] = true;
        let mut layer = vec![from];
        loop {
            let mut next = vec![];
            for &v in &layer {
                for &u in &self.with[v] {
                    if !std::mem::replace(&mut seen[u as usize], true) {
                        next.push(u as usize);
                    }
                }
            }
            if next.is_empty() {
                return layer
                    .into_iter()
                    .min_by_key(|&v| (self.with[v].len(), v))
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
    /// The rank of every unknown in the sweep. Empty if a sweep would have
    /// to remember too much.
    pub(super) fn sweep(&self, st: &State<W>) -> Vec<u32> {
        let Some((order, width, all)) = self.near(st) else {
            return vec![];
        };
        if width > NARROW || 3 * width > all {
            return vec![];
        }
        let mut rank = vec![GONE; self.place.len()];
        for (r, i) in order.into_iter().enumerate() {
            rank[st.vars[i as usize] as usize] = r as u32;
        }
        rank
    }

    /// The orders for settling all choices alike: one that leaves few
    /// conditions open at a time, one that goes by the parts that the
    /// unknowns play. The likely better one comes first.
    pub(super) fn line_orders(&self, st: &State<W>) -> Vec<Vec<u32>> {
        let near = self.near(st);
        let wide = near.as_ref().is_none_or(|n| n.1 > NARROW);
        let mut line = Settled::new(self, st);
        let all = (0..st.vars.len() as u32).collect();
        for v in near.map_or(all, |n| n.0) {
            if !line.values[v as usize] {
                line.add(v);
            }
        }
        let mut orders = vec![line.done()];
        let mut line = Settled::new(self, st);
        if self.roles(st, &mut line) {
            orders.push(line.done());
        }
        if wide {
            orders.reverse();
        }
        orders.dedup();
        orders
    }

    /// Settle unknowns first that play few parts in the conditions. What
    /// they leave looks the same for all the others.
    fn roles(&self, st: &State<W>, line: &mut Settled) -> bool {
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
            return false;
        }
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
                return true;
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

    /// The best sweep, its width and that of all unknowns together.
    fn near(&self, st: &State<W>) -> Option<(Vec<u32>, u32, u32)> {
        let n = st.vars.len();
        let at = |v: u32| self.place[v as usize];
        let mut near = Near {
            bits: st.dom.iter().map(|m| log(m.count_ones().into())).collect(),
            with: vec![vec![]; n],
            sums: vec![],
        };
        for c in &st.cons {
            let mut scope = vec![];
            c.each(|v| scope.push(at(v)));
            scope.sort_unstable();
            scope.dedup();
            match c {
                Con::Row(r) if scope.len() > WIDE => {
                    let span: i64 = (r.terms.iter())
                        .map(|(v, xs)| ends(xs, st.dom[at(*v) as usize]))
                        .map(|(lo, hi)| hi - lo)
                        .sum();
                    near.sums.push((scope, log(span as u64 + 1)));
                }
                Con::Links(l) if scope.len() > WIDE => {
                    // Settled pairs matter through their end points.
                    for (i, p) in l.pairs.iter().enumerate() {
                        for q in &l.pairs[..i] {
                            if [q.a, q.b].iter().any(|e| [p.a, p.b].contains(e)) {
                                let (a, b) = (at(p.by), at(q.by));
                                near.with[a as usize].push(b);
                                near.with[b as usize].push(a);
                            }
                        }
                    }
                }
                _ if scope.len() > 4 * WIDE => return None,
                _ => {
                    for &a in &scope {
                        near.with[a as usize].extend(scope.iter().filter(|&&b| b != a));
                    }
                }
            }
        }
        for p in &st.pairs {
            near.with[at(p.a) as usize].push(at(p.b));
            near.with[at(p.b) as usize].push(at(p.a));
        }
        for (v, w) in near.with.iter_mut().enumerate() {
            w.sort_unstable();
            w.dedup();
            w.retain(|&u| u as usize != v);
        }
        let all: u32 = near.bits.iter().sum();
        let slim = (0..n).min_by_key(|&v| (near.with[v].len(), v)).unwrap();
        let end = near.far(slim);
        let (order, width) = [0, slim, end, near.far(end)]
            .into_iter()
            .map(|s| near.from(s))
            .min_by_key(|o| o.1)?;
        Some((order, width, all))
    }
}
