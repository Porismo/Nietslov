//! A floor under the cheapest choice. Give every condition a price for each
//! unit it is broken by. Then every unknown takes its cheapest value on its
//! own, and no choice that keeps all conditions costs less than the sum.
use super::{bits, Con, Field, Mask, Op, Pair, Weight};
use std::rc::Rc;

/// So many steps of price make one unit of cost.
const UNIT: i64 = 1 << 16;
const ROOM: i64 = 1 << 58;
const PACE: i128 = 256;
/// Larger parts are searched without it.
const ENTRIES: usize = 1 << 18;

/// The part as prices see it: rows and what each value adds to them.
pub(super) struct Floor {
    /// Unknown `i` has the spots `from[i]..from[i + 1]`.
    from: Vec<u32>,
    place: Vec<u8>,
    cost: Vec<i64>,
    /// The entries of spot `k` end at `ends[k]`.
    ends: Vec<u32>,
    entries: Vec<(u32, i64)>,
    rows: Vec<Line>,
    most: i64,
    /// All costs are multiples of it.
    grain: i64,
    /// Nothing costs more.
    pub(super) top: i64,
}
struct Line {
    rhs: i64,
    /// The sum may also be too small.
    both: bool,
    price: i64,
}

impl Floor {
    /// None: no condition has a price here.
    pub(super) fn new<'a, W: Weight + 'a>(
        dom: &[Mask],
        gain: &[Option<Rc<Vec<W>>>],
        cons: impl Iterator<Item = &'a Con>,
        pairs: impl Iterator<Item = &'a Rc<Pair>>,
        at: impl Fn(u32) -> usize,
    ) -> Option<Self> {
        // For each unknown and position the rows it is in.
        let mut near: Vec<Vec<Vec<(u32, i64)>>> = (dom.iter())
            .map(|m| vec![vec![]; m.count_ones() as usize])
            .collect();
        let index = |i: usize, p: usize| (dom[i] & ((1 << p) - 1)).count_ones() as usize;
        let mut rows = vec![];
        let (mut size, mut heft) = (0usize, 0i64);
        for c in cons {
            match c {
                Con::Row(r) if r.op != Op::Differ => {
                    let s = rows.len() as u32;
                    let mut rhs = r.rhs;
                    for (v, xs) in &r.terms {
                        let i = at(*v);
                        let low = bits(dom[i]).map(|p| xs[p]).min()?;
                        rhs -= low;
                        let mut top = 0;
                        for (k, p) in bits(dom[i]).enumerate() {
                            if xs[p] != low {
                                near[i][k].push((s, xs[p] - low));
                                top = top.max(xs[p] - low);
                                size += 1;
                            }
                        }
                        heft = heft.checked_add(top)?;
                    }
                    heft = heft.checked_add(rhs.abs())?;
                    rows.push(Line {
                        rhs,
                        both: r.op == Op::Equal,
                        price: r.price.get(),
                    });
                }
                Con::Group(g) => {
                    // Every label is taken at most once.
                    let first = rows.len() as u32;
                    let mut used = vec![0u32; g.labels];
                    for (v, xs) in &g.terms {
                        let i = at(*v);
                        for (k, p) in bits(dom[i]).enumerate() {
                            used[xs[p] as usize] += 1;
                            near[i][k].push((first + u32::from(xs[p]), 1));
                            size += 1;
                        }
                    }
                    let tight = used.iter().filter(|n| **n > 0).count() == g.terms.len();
                    heft = heft.checked_add((g.terms.len() + g.labels) as i64)?;
                    rows.extend(used.iter().map(|n| Line {
                        rhs: i64::from(*n > 0),
                        both: tight && *n > 0,
                        price: 0,
                    }));
                }
                _ => {}
            }
            if size > ENTRIES {
                return None;
            }
        }
        for p in pairs {
            let (a, b) = (at(p.a), at(p.b));
            for i in bits(dom[a]) {
                let bad = dom[b] & !p.with(i);
                if bad == 0 {
                    continue;
                }
                let s = rows.len() as u32;
                near[a][index(a, i)].push((s, 1));
                bits(bad).for_each(|j| near[b][index(b, j)].push((s, 1)));
                size += 1 + bad.count_ones() as usize;
                heft += 3;
                rows.push(Line {
                    rhs: 1,
                    both: false,
                    price: 0,
                });
            }
            if size > ENTRIES {
                return None;
            }
        }
        if rows.is_empty() || heft >= ROOM / UNIT / 8 {
            return None;
        }
        let mut f = Self {
            from: vec![0],
            place: vec![],
            cost: vec![],
            ends: vec![],
            entries: Vec::with_capacity(size),
            rows,
            most: ROOM / heft.max(1),
            grain: 0,
            top: 0,
        };
        let mut all = 0i64;
        for (i, near) in near.iter().enumerate() {
            let (mut top, mut most) = (0, None);
            let mut first = None;
            for (p, near) in bits(dom[i]).zip(near) {
                let cost = match &gain[i] {
                    Some(g) => g[p].cost()?,
                    None => 0,
                };
                top = top.max(cost.abs());
                most = most.max(Some(cost));
                f.grain = super::gcd(f.grain, cost - *first.get_or_insert(cost));
                f.place.push(p as u8);
                f.cost.push(cost);
                f.entries.extend(near);
                f.ends.push(f.entries.len() as u32);
            }
            all = all.checked_add(top)?;
            f.top += most.unwrap_or(0);
            f.from.push(f.place.len() as u32);
        }
        if all >= ROOM / UNIT {
            return None;
        }
        f.cost.iter_mut().for_each(|c| *c *= UNIT);
        Some(f)
    }

    pub(super) fn size(&self) -> usize {
        self.entries.len() + self.place.len() + self.rows.len()
    }

    /// The floor at the present prices. `over` receives how much each row is
    /// broken by the cheapest values.
    fn low(&self, over: &mut [i64]) -> i64 {
        let mut low = 0;
        for (o, r) in over.iter_mut().zip(&self.rows) {
            *o = -r.rhs;
            low -= r.price * r.rhs;
        }
        let mut from = 0;
        for i in 1..self.from.len() {
            // An unknown that has left the question.
            if self.from[i - 1] == self.from[i] {
                continue;
            }
            let mut best = (i64::MAX, 0, 0);
            for k in self.from[i - 1]..self.from[i] {
                let to = self.ends[k as usize];
                let near = &self.entries[from as usize..to as usize];
                let c = self.priced(k as usize, near);
                if c < best.0 {
                    best = (c, from, to);
                }
                from = to;
            }
            low += best.0;
            for &(r, a) in &self.entries[best.1 as usize..best.2 as usize] {
                over[r as usize] += a;
            }
        }
        low
    }
    fn priced(&self, k: usize, near: &[(u32, i64)]) -> i64 {
        (near.iter()).fold(self.cost[k], |c, &(r, a)| {
            c + self.rows[r as usize].price * a
        })
    }

    /// Raise the prices of broken rows and lower the others, for as long as
    /// that lifts the floor. Stop once it is above `goal`.
    pub(super) fn climb(&mut self, goal: i64, rounds: usize) -> (i64, usize) {
        let mut over = vec![0; self.rows.len()];
        let mut best = i64::MIN;
        let mut kept: Vec<i64> = vec![];
        // The part of the way to the goal that one step tries to go.
        let (mut pace, mut stale) = (PACE, 0);
        let mut used = 0;
        for _ in 0..rounds {
            used += 1;
            let low = self.low(&mut over);
            if low > best {
                best = low;
                stale = 0;
                kept.clear();
                kept.extend(self.rows.iter().map(|r| r.price));
                if low > goal {
                    break;
                }
            } else {
                stale += 1;
                if stale == 4 {
                    stale = 0;
                    pace /= 2;
                    if pace == 0 {
                        break;
                    }
                    self.rows
                        .iter_mut()
                        .zip(&kept)
                        .for_each(|(r, k)| r.price = *k);
                    continue;
                }
            }
            let live = |r: &Line, o: i64| r.both || o > 0 || r.price > 0;
            let norm: i128 = (self.rows.iter().zip(&over))
                .filter(|(r, &o)| live(r, o))
                .map(|(_, &o)| i128::from(o) * i128::from(o))
                .sum();
            if norm == 0 {
                break;
            }
            let gap = i128::from(goal) + i128::from(UNIT) - i128::from(low);
            for (r, &o) in self.rows.iter_mut().zip(&over) {
                let step = pace * gap * i128::from(o) / (PACE * norm);
                let most = i128::from(self.most);
                let price = (i128::from(r.price) + step).clamp(-most, most) as i64;
                r.price = if r.both { price } else { price.max(0) };
            }
        }
        self.rows
            .iter_mut()
            .zip(&kept)
            .for_each(|(r, k)| r.price = *k);
        (best, used)
    }

    /// The largest total that is still cheap enough, given that all totals
    /// are apart by whole grains.
    pub(super) fn goal(&self, spare: i64) -> i64 {
        // The cheapest values together are one of the totals.
        let base: i64 = (1..self.from.len())
            .map(|i| self.from[i - 1] as usize..self.from[i] as usize)
            .map(|spots| self.cost[spots].iter().min().map_or(0, |c| c / UNIT))
            .sum();
        let grain = self.grain.max(1);
        let steps = (spare - base).div_euclid(grain);
        (base + steps * grain).clamp(-ROOM / UNIT, ROOM / UNIT) * UNIT
    }

    /// Drop every value that no cheap enough choice has.
    pub(super) fn trim(&self, low: i64, goal: i64, vars: &[u32], f: &mut Field) -> bool {
        let mut from = 0;
        let mut cost = vec![];
        let mut less = false;
        for i in 1..self.from.len() {
            let spots = self.from[i - 1] as usize..self.from[i] as usize;
            cost.clear();
            for k in spots.clone() {
                let to = self.ends[k] as usize;
                cost.push(self.priced(k, &self.entries[from..to]));
                from = to;
            }
            let least = cost.iter().min().copied().unwrap_or(0);
            let keep = (spots.zip(&cost))
                .filter(|(_, c)| *c - least <= goal - low)
                .fold(0, |m: Mask, (k, _)| m | 1 << self.place[k]);
            if keep.count_ones() < cost.len() as u32 {
                f.keep(vars[i - 1], keep);
                less = true;
            }
        }
        less
    }

    /// The next look at the same conditions starts from these prices.
    pub(super) fn keep<'a>(&self, cons: impl Iterator<Item = &'a Con>) {
        let mut at = 0;
        for c in cons {
            match c {
                Con::Row(r) if r.op != Op::Differ => {
                    r.price.set(self.rows[at].price);
                    at += 1;
                }
                Con::Group(g) => at += g.labels,
                _ => {}
            }
        }
    }

    /// A floor in whole units.
    pub(super) fn up(&self, low: i64) -> i64 {
        low.div_euclid(UNIT) + i64::from(low.rem_euclid(UNIT) > 0)
    }
}
