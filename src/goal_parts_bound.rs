//! A floor under the cheapest choice. Give every condition a price for each
//! unit it is broken by. Then every unknown takes its cheapest value on its
//! own, and no choice that keeps all conditions costs less than the sum.
use super::{bits, Con, Field, Mask, Op, Pair, Weight};
use crate::Int;
use num_traits::ToPrimitive;
use std::rc::Rc;

/// So many steps of price make one unit of cost.
const UNIT: i64 = 1 << 16;
const ROOM: i64 = 1 << 58;
const PACE: i128 = 256;
/// Larger parts are searched without it.
const ENTRIES: usize = 1 << 18;

/// The part as prices see it: rows and what each value adds to them. The
/// lists are kept from one part to the next.
#[derive(Default)]
pub(super) struct Floor {
    /// Unknown `i` has the spots `from[i]..from[i + 1]`.
    from: Vec<u32>,
    place: Vec<u8>,
    cost: Vec<i64>,
    /// The entries of spot `k` end at `ends[k]`.
    ends: Vec<u32>,
    entries: Vec<(u32, i64)>,
    /// The right side of each row, whether its sum may also be too small, and
    /// what a unit of it costs.
    rhs: Vec<i64>,
    both: Vec<bool>,
    price: Vec<i64>,
    most: i64,
    /// All costs are multiples of it.
    grain: i64,
    /// Power-of-two right shift (`0` for `i64` `Cost`, `> 0` for conservative
    /// floor-shifted `BigCost` surrogates: `sum floor(v_i / 2^s) <= floor(sum v_i / 2^s)`).
    shift: u32,
    /// Nothing costs more.
    pub(super) top: i64,
    /// The entries as they are met, with the spot first.
    met: Vec<(u32, u32, i64)>,
    over: Vec<i64>,
    kept: Vec<i64>,
}

impl Floor {
    fn row(&mut self, rhs: i64, both: bool, price: i64) {
        self.rhs.push(rhs);
        self.both.push(both);
        self.price.push(price);
    }

    /// Take up a part. None: no condition has a price here.
    pub(super) fn read<'a, W: Weight + 'a>(
        &mut self,
        dom: &[Mask],
        gain: &[Option<Rc<Vec<W>>>],
        cons: impl Iterator<Item = &'a Con>,
        pairs: impl Iterator<Item = &'a Rc<Pair>>,
        at: impl Fn(u32) -> usize,
    ) -> Option<()> {
        self.rhs.clear();
        self.both.clear();
        self.price.clear();
        self.from.clear();
        self.met.clear();
        let mut spots = 0;
        self.from.push(0);
        for m in dom {
            spots += m.count_ones();
            self.from.push(spots);
        }
        let mut heft = 0i64;
        for c in cons {
            let first = self.rhs.len() as u32;
            match c {
                Con::Row(r) if r.op != Op::Differ => {
                    let mut rhs = r.rhs;
                    for (v, xs) in &r.terms {
                        let i = at(*v);
                        let (low, top) = xs.ends(dom[i]);
                        if low > top {
                            return None;
                        }
                        for (k, p) in (self.from[i]..).zip(bits(dom[i])) {
                            if xs[p] != low {
                                self.met.push((k, first, xs[p] - low));
                            }
                        }
                        rhs -= low;
                        heft = heft.checked_add(top - low)?;
                    }
                    heft = heft.checked_add(rhs.abs())?;
                    self.row(rhs, r.op == Op::Equal, r.price.get());
                }
                Con::Group(g) => {
                    // Every label is taken at most once.
                    self.over.clear();
                    self.over.resize(g.labels, 0);
                    for (v, xs) in &g.terms {
                        let i = at(*v);
                        for (k, p) in (self.from[i]..).zip(bits(dom[i])) {
                            self.over[xs[p] as usize] += 1;
                            self.met.push((k, first + u32::from(xs[p]), 1));
                        }
                    }
                    let tight = self.over.iter().filter(|n| **n > 0).count() == g.terms.len();
                    heft = heft.checked_add((g.terms.len() + g.labels) as i64)?;
                    for l in 0..g.labels {
                        let used = self.over[l] > 0;
                        let init_price = if used {
                            g.price.get(l).map_or(0, |p| p.get())
                        } else {
                            0
                        };
                        self.row(used.into(), tight && used, init_price);
                    }
                }
                _ => {}
            }
            if self.met.len() > ENTRIES {
                return None;
            }
        }
        for p in pairs {
            let (a, b) = (at(p.a), at(p.b));
            for (k, i) in (self.from[a]..).zip(bits(dom[a])) {
                let bad = dom[b] & !p.with(i);
                if bad == 0 {
                    continue;
                }
                let s = self.rhs.len() as u32;
                self.met.push((k, s, 1));
                for j in bits(bad) {
                    let k = self.from[b] + (dom[b] & ((1 << j) - 1)).count_ones();
                    self.met.push((k, s, 1));
                }
                heft += 3;
                self.row(1, false, 0);
            }
            if self.met.len() > ENTRIES {
                return None;
            }
        }
        if self.rhs.is_empty() || heft >= ROOM / UNIT / 8 {
            return None;
        }
        self.most = ROOM / heft.max(1);
        (self.grain, self.top, self.shift) = (0, 0, 0);
        self.place.clear();
        self.cost.clear();
        let mut all = 0i64;
        // Detect if `W` is arbitrary-precision `BigCost` (where `cost()` is `None`
        // but `big_cost()` is `Some(&Int)`) and pick a conservative floor right-shift.
        let mut use_big = false;
        let mut max_bits = 0u64;
        for (&m, g_opt) in dom.iter().zip(gain) {
            let Some(g) = g_opt else { continue };
            for p in bits(m) {
                if g[p].cost().is_none() {
                    let bv = g[p].big_cost()?;
                    use_big = true;
                    max_bits = max_bits.max(bv.bits());
                }
            }
        }
        if use_big {
            self.shift = max_bits.saturating_sub(36) as u32;
        }
        for (&m, gain) in dom.iter().zip(gain) {
            let (mut top, mut most) = (0, None);
            let mut first = None;
            for p in bits(m) {
                let cost = match gain {
                    Some(g) => {
                        if use_big {
                            let bv = g[p].big_cost()?;
                            (bv >> self.shift).to_i64()?
                        } else {
                            g[p].cost()?
                        }
                    }
                    None => 0,
                };
                top = top.max(cost.abs());
                most = most.max(Some(cost));
                self.grain = super::gcd(self.grain, cost - *first.get_or_insert(cost));
                self.place.push(p as u8);
                self.cost.push(cost);
            }
            all = all.checked_add(top)?;
            self.top = self.top.checked_add(most.unwrap_or(0))?;
        }
        if all >= ROOM / UNIT {
            return None;
        }
        self.cost.iter_mut().for_each(|c| *c *= UNIT);
        // Put the entries spot by spot.
        self.ends.clear();
        self.ends.resize(spots as usize, 0);
        self.met.iter().for_each(|e| self.ends[e.0 as usize] += 1);
        let mut sum = 0;
        for e in &mut self.ends {
            sum += *e;
            *e = sum - *e;
        }
        self.entries.clear();
        self.entries.resize(self.met.len(), (0, 0));
        for &(k, r, a) in &self.met {
            let end = &mut self.ends[k as usize];
            self.entries[*end as usize] = (r, a);
            *end += 1;
        }
        Some(())
    }

    pub(super) fn size(&self) -> usize {
        self.entries.len() + self.place.len() + self.rhs.len()
    }

    /// The floor at the present prices, and how much each row is broken by the
    /// cheapest values.
    fn low(&mut self) -> i64 {
        let mut low = 0;
        self.over.clear();
        for (rhs, price) in self.rhs.iter().zip(&self.price) {
            self.over.push(-rhs);
            low -= price * rhs;
        }
        let mut from = 0;
        for spots in self.from.windows(2) {
            // An unknown that has left the question.
            if spots[0] == spots[1] {
                continue;
            }
            let mut best = (i64::MAX, 0, 0);
            for k in spots[0]..spots[1] {
                let to = self.ends[k as usize];
                let c = self.priced(k as usize, from, to);
                if c < best.0 {
                    best = (c, from, to);
                }
                from = to;
            }
            low += best.0;
            for &(r, a) in &self.entries[best.1 as usize..best.2 as usize] {
                self.over[r as usize] += a;
            }
        }
        low
    }
    fn priced(&self, k: usize, from: u32, to: u32) -> i64 {
        let near = &self.entries[from as usize..to as usize];
        (near.iter()).fold(self.cost[k], |c, &(r, a)| c + self.price[r as usize] * a)
    }

    /// Raise the prices of broken rows and lower the others, for as long as
    /// that lifts the floor. Stop once it is above `goal`, and in a `hurry`
    /// also when it is too slow to get there in time.
    pub(super) fn climb(&mut self, goal: i64, rounds: usize, hurry: bool) -> (i64, usize) {
        let (mut best, mut first) = (i64::MIN, None);
        // The part of the way to the goal that one step tries to go.
        let (mut pace, mut stale) = (PACE, 0);
        let mut used = 0;
        for _ in 0..rounds {
            used += 1;
            let low = self.low();
            if low > best {
                best = low;
                stale = 0;
                self.kept.clone_from(&self.price);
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
                    self.price.copy_from_slice(&self.kept);
                    continue;
                }
            }
            let first = *first.get_or_insert(low);
            let late = (best - first) / (used as i64) < (goal - first) / (rounds as i64);
            if hurry && used >= 10 && late {
                break;
            }
            let (mut norm, mut wide) = (0i128, 0);
            for ((&o, &both), &price) in self.over.iter().zip(&self.both).zip(&self.price) {
                if both || o > 0 || price > 0 {
                    norm += i128::from(o) * i128::from(o);
                }
                wide = wide.max(o.abs());
            }
            if norm == 0 {
                break;
            }
            let gap = i128::from(goal) + i128::from(UNIT) - i128::from(low);
            let (up, down) = (pace * gap, PACE * norm);
            // Short numbers are divided much faster.
            let short = up.abs() * i128::from(wide) < 1 << 62 && down < 1 << 62;
            let most = self.most;
            for ((&o, &both), price) in self.over.iter().zip(&self.both).zip(&mut self.price) {
                let step = if short {
                    up as i64 * o / down as i64
                } else {
                    let far = i128::from(2 * most);
                    (up * i128::from(o) / down).clamp(-far, far) as i64
                };
                *price = (*price + step).clamp(if both { -most } else { 0 }, most);
            }
        }
        self.price.copy_from_slice(&self.kept);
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
                let to = self.ends[k];
                cost.push(self.priced(k, from, to));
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

    /// Conservative shifted goal for an arbitrary-precision `BigCost` upper bound `spare`:
    /// since `c_lo(v) = floor(v / 2^shift)`, any assignment with `sum v_i <= spare`
    /// necessarily satisfies `sum c_lo(v_i) <= floor(spare / 2^shift)`.
    pub(super) fn goal_big(&self, spare: &Int) -> Option<i64> {
        let shifted = (spare >> self.shift).to_i64()?;
        Some(self.goal(shifted))
    }

    /// The next look at the same conditions starts from these prices.
    pub(super) fn keep<'a>(&self, cons: impl Iterator<Item = &'a Con>) {
        let mut at = 0;
        for c in cons {
            match c {
                Con::Row(r) if r.op != Op::Differ => {
                    r.price.set(self.price[at]);
                    at += 1;
                }
                Con::Group(g) => {
                    for l in 0..g.labels {
                        if let Some(cell) = g.price.get(l) {
                            cell.set(self.price[at + l]);
                        }
                    }
                    at += g.labels;
                }
                _ => {}
            }
        }
    }

    /// A floor in whole units.
    pub(super) fn up(&self, low: i64) -> i64 {
        low.div_euclid(UNIT) + i64::from(low.rem_euclid(UNIT) > 0)
    }
}
