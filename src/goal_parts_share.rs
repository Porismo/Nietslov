//! Some questions stay the same when their unknowns trade places. Take a few
//! of them. Averaged over all such trades, a choice spends on them exactly
//! the share that their number has in the whole. So some cheapest choice
//! spends at most that share there, and these unknowns can be settled first.
use super::{
    name::{Classes, Net},
    Con, List, Op, Rc, Result, Row, Solver, State, Weight, BOUND, GONE,
};
use num_integer::Integer;

/// So many drawings are named to find the trades of one question.
const TRIES: usize = 128;

fn find(root: &mut [u32], mut i: u32) -> u32 {
    while root[i as usize] != i {
        root[i as usize] = root[root[i as usize] as usize];
        i = root[i as usize];
    }
    i
}

impl Net {
    /// Which of these unknowns can a trade carry to each other that keeps the
    /// whole drawing? They get the same root. Also gives the trades.
    pub(super) fn orbits(
        &self,
        count: usize,
        who: &[u32],
        mark: impl Fn(u32) -> u32,
        tries: &mut usize,
        found: &mut Vec<Vec<u32>>,
        mut pay: impl FnMut() -> Result<()>,
    ) -> Result<Vec<u32>> {
        let mut root: Vec<u32> = (0..count as u32).collect();
        let marks: Vec<u32> = self.event.iter().map(|e| mark(e.0)).collect();
        let color = self.colors(&marks);
        // For each unknown the event whose color comes first.
        let mut pick = vec![GONE; count];
        for (e, &(v, _)) in self.event.iter().enumerate() {
            let p = &mut pick[v as usize];
            if *p == GONE || color[e] < color[*p as usize] {
                *p = e as u32;
            }
        }
        type Named = (Box<[u8]>, Vec<u32>);
        let mut leads: Vec<(u32, Option<Named>)> = vec![];
        let mut classes = Classes::default();
        for &v in who {
            let e = pick[v as usize];
            let same = |l: u32| color[l as usize] == color[e as usize];
            let mut known = false;
            for (l, _) in leads.iter().filter(|l| same(l.0)) {
                let u = self.event[*l as usize].0;
                known |= find(&mut root, u) == find(&mut root, v);
            }
            if known {
                continue;
            }
            if !leads.iter().any(|l| same(l.0)) {
                leads.push((e, None));
                continue;
            }
            if *tries == 0 {
                break;
            }
            *tries -= 1;
            pay()?;
            let named = |c: &mut Classes, e: u32| {
                self.name(c, Some(e), &marks);
                (Box::from(&c.key[..]), c.rank.clone())
            };
            let (key, rank): Named = named(&mut classes, e);
            let mut order = vec![0; rank.len()];
            rank.iter()
                .enumerate()
                .for_each(|(i, &r)| order[r as usize] = i);
            let mut met = false;
            for (l, lead) in leads.iter_mut().filter(|l| same(l.0)) {
                if lead.is_none() {
                    pay()?;
                    *lead = Some(named(&mut classes, *l));
                }
                let (old, seat) = lead.as_ref().unwrap();
                let to = |i: usize| order[seat[i] as usize];
                if *old == key && (0..marks.len()).all(|i| marks[i] == marks[to(i)]) {
                    // The same drawing twice, so this trade keeps it.
                    let mut goes = vec![0; count];
                    for (i, &(a, _)) in self.event.iter().enumerate() {
                        let b = self.event[to(i)].0;
                        goes[a as usize] = b;
                        let (a, b) = (find(&mut root, a), find(&mut root, b));
                        root[a as usize] = b;
                    }
                    found.push(goes);
                    met = true;
                    break;
                }
            }
            if !met {
                leads.push((e, Some((key, rank))));
            }
        }
        Ok((0..count as u32).map(|v| find(&mut root, v)).collect())
    }
}

/// Grow a set of unknowns: when a condition has all but one of its unknowns
/// in the set, the last one joins as well. Tells at which step each unknown
/// has joined.
fn steps(count: usize, scopes: &[Vec<u32>]) -> Vec<u32> {
    let mut near: Vec<Vec<u32>> = vec![vec![]; count];
    for (c, s) in scopes.iter().enumerate() {
        s.iter().for_each(|&v| near[v as usize].push(c as u32));
    }
    let mut step = vec![GONE; count];
    let mut have = vec![0; scopes.len()];
    for now in 0.. {
        // Whoever shares most with the set joins next.
        let tie = |v: usize| -> usize { near[v].iter().map(|&c| have[c as usize]).sum() };
        let next = (0..count)
            .filter(|&v| step[v] == GONE)
            .max_by_key(|&v| (tie(v), near[v].len(), std::cmp::Reverse(v)));
        let Some(next) = next else { break };
        let mut queue = vec![next as u32];
        while let Some(v) = queue.pop() {
            if step[v as usize] != GONE {
                continue;
            }
            step[v as usize] = now;
            for &c in &near[v as usize] {
                have[c as usize] += 1;
                let s = &scopes[c as usize];
                if have[c as usize] + 1 == s.len() {
                    queue.extend(s.iter().find(|&&u| step[u as usize] == GONE));
                }
            }
        }
    }
    step
}

impl<W: Weight> Solver<'_, W> {
    /// The question with that condition added, which leaves the least cost
    /// as it is. Marks the unknowns to settle first.
    pub(super) fn shared(&mut self, st: &State<W>) -> Result<Option<State<W>>> {
        for (i, &v) in st.vars.iter().enumerate() {
            self.place[v as usize] = i as u32;
        }
        let mut new = st.clone();
        let mut first = vec![GONE; self.place.len()];
        let (mut any, mut tries) = (false, TRIES);
        for p in self.split(st.clone(), &mut W::unit()) {
            // A determinant has a search of its own.
            if p.cons.iter().any(Con::is_det) {
                continue;
            }
            for (i, &v) in p.vars.iter().enumerate() {
                self.place[v as usize] = i as u32;
            }
            let n = p.vars.len();
            let mut scopes = vec![];
            for c in p.cons.iter().filter(|c| !c.implied()) {
                let mut scope = vec![];
                c.each(|v| scope.push(self.place[v as usize]));
                scope.sort_unstable();
                scope.dedup();
                if scope.len() > 2 && scope.len() < n {
                    scopes.push(scope);
                }
            }
            let step = steps(n, &scopes);
            let mut last = *step.iter().max().unwrap();
            // The last step has to settle more than one unknown.
            if last == 0 || step.iter().filter(|&&s| s == last).count() < 2 {
                continue;
            }
            let mut net = Net::default();
            net.draw(&p, &self.place);
            let who: Vec<u32> = (0..n as u32).collect();
            let top = last;
            while last > 0 {
                // Trades that keep the larger sets may move the next one.
                let mark = |v: u32| step[v as usize].max(last);
                let pay = || self.spend(1 + net.size() / 1024);
                let root = net.orbits(n, &who, mark, &mut tries, &mut vec![], pay)?;
                let mut size = vec![0; n];
                root.iter().for_each(|&r| size[r as usize] += 1);
                // Few trades say little about the average.
                if last == top && 2 * size.iter().max().unwrap() < n {
                    break;
                }
                last -= 1;
                if let Some(row) = share(&p, &step, last, &root) {
                    new.cons.push(Con::Row(Rc::new(row)));
                    any = true;
                }
                for (&v, &s) in p.vars.iter().zip(&step) {
                    first[v as usize] = s;
                }
            }
        }
        self.first = first;
        Ok(any.then_some(new))
    }
}

/// The unknowns up to this step spend at most their share of what the ones
/// up to the next step spend in each orbit.
fn share<W: Weight>(p: &State<W>, step: &[u32], last: u32, root: &[u32]) -> Option<Row> {
    let n = step.len();
    let (mut size, mut part) = (vec![0i64; n], vec![0i64; n]);
    for (&s, &r) in step.iter().zip(root) {
        size[r as usize] += 1;
        part[r as usize] += i64::from(s <= last);
    }
    let all = (size.iter().zip(&part))
        .filter(|(_, &k)| k > 0)
        .try_fold(1i64, |l, (&s, _)| Some(l.lcm(&s)).filter(|l| *l < 1 << 20))?;
    let mut terms: Vec<(u32, Vec<i64>)> = vec![];
    let (mut unit, mut heft) = (0, 0i64);
    for (i, gain) in p.gain.iter().enumerate() {
        let r = root[i] as usize;
        let k = if step[i] <= last { all } else { 0 } - part[r] * (all / size[r]);
        let Some(gain) = gain.as_ref().filter(|_| k != 0 && step[i] <= last + 1) else {
            continue;
        };
        let mut xs = vec![0; gain.len()];
        for q in super::bits(p.dom[i]) {
            xs[q] = gain[q].cost()?.checked_mul(k)?;
            unit = unit.gcd(&xs[q]);
        }
        heft = heft.checked_add(xs.iter().map(|x| x.abs()).max()?)?;
        terms.push((p.vars[i], xs));
    }
    if unit == 0 || heft >= BOUND {
        return None;
    }
    let terms = terms.into_iter().map(|(v, xs)| {
        let xs: List = xs.iter().map(|x| x / unit).collect();
        (v, xs)
    });
    Some(Row::new(Op::AtMost, false, 0, terms.collect()))
}

#[cfg(test)]
mod tests {
    use super::super::{name::SHARE, Cost};
    use super::*;
    use crate::goal::{ResourceUsage, Resources};

    /// Unknowns with that many values each. The number of the upper ones is
    /// limited in each set, and a choice of value p costs `cost[p]`.
    struct Question {
        count: usize,
        cost: Vec<i64>,
        sets: Vec<(Vec<u32>, i64)>,
    }

    impl Question {
        fn listed(&self) -> i64 {
            let base = self.cost.len();
            let digit = |n: usize, v: u32| n / base.pow(v) % base;
            (0..base.pow(self.count as u32))
                .filter(|&n| {
                    let sum = |s: &[u32]| s.iter().map(|&v| digit(n, v) as i64).sum::<i64>();
                    self.sets.iter().all(|(s, most)| sum(s) <= *most)
                })
                .map(|n| (0..self.count as u32).map(|v| self.cost[digit(n, v)]).sum())
                .min()
                .unwrap()
        }

        fn state(&self) -> State<Cost> {
            let place: List = (0..self.cost.len() as i64).collect();
            let row = |(s, most): &(Vec<u32>, i64)| {
                let terms = s.iter().map(|&v| (v, place.clone())).collect();
                Con::Row(Rc::new(Row::new(Op::AtMost, false, *most, terms)))
            };
            let cost = Rc::new(self.cost.iter().map(|&c| Cost(Some(c))).collect());
            State {
                vars: (0..self.count as u32).collect(),
                dom: vec![(1 << self.cost.len()) - 1; self.count],
                gain: vec![Some(cost); self.count],
                cons: self.sets.iter().map(row).collect(),
                pairs: vec![],
            }
        }

        /// The least cost with the shares, if they apply.
        fn shared(&self) -> Option<i64> {
            let (mut left, mut usage) = (usize::MAX, ResourceUsage::new(Resources::default()));
            let mut s = Solver::new(self.count, &mut left, &mut usage);
            let st = s.shared(&self.state()).unwrap()?;
            s.way = SHARE;
            s.solve(st, None, None).unwrap().0
        }
    }

    fn roll(seed: &mut u64, n: u64) -> u64 {
        *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        (*seed >> 33) % n
    }

    #[test]
    fn shares_leave_the_least_cost_as_it_is() {
        let mut seed = 5;
        let mut used = [0; 2];
        for turn in 0..400 {
            let kind = turn % 2;
            let mut sets = vec![];
            // Either all shifts of a few sets of places on a circle, or all
            // copies of a few drawings among the pairs of six points.
            let count = if kind == 0 {
                let n = 6 + roll(&mut seed, 6);
                for _ in 0..1 + roll(&mut seed, 2) {
                    let size = 3 + roll(&mut seed, 2);
                    let most = 1 + roll(&mut seed, size - 1) as i64;
                    let set: Vec<u64> = (0..size).map(|_| roll(&mut seed, n)).collect();
                    for by in 0..n {
                        let mut s: Vec<u32> = set.iter().map(|x| ((x + by) % n) as u32).collect();
                        s.sort_unstable();
                        s.dedup();
                        sets.push((s, most));
                    }
                }
                n as usize
            } else {
                let points = 5 + (turn / 2) % 2;
                let mut index = vec![vec![0; points]; points];
                let mut count = 0;
                for a in 0..points {
                    for b in 0..a {
                        (index[a][b], index[b][a]) = (count, count);
                        count += 1;
                    }
                }
                for _ in 0..1 + roll(&mut seed, 2) {
                    let size = 3 + roll(&mut seed, 2) as usize;
                    let mut pairs = vec![];
                    for a in 0..size {
                        pairs.extend((0..a).filter(|_| roll(&mut seed, 4) > 0).map(|b| (a, b)));
                    }
                    let most = roll(&mut seed, pairs.len().max(1) as u64) as i64;
                    for n in 0..points.pow(size as u32) {
                        let at: Vec<_> = (0..size as u32)
                            .map(|k| n / points.pow(k) % points)
                            .collect();
                        if (0..size).all(|i| !at[..i].contains(&at[i])) {
                            let pair = |&(a, b): &(usize, usize)| index[at[a]][at[b]];
                            let mut s: Vec<u32> = pairs.iter().map(pair).collect();
                            s.sort_unstable();
                            sets.push((s, most));
                        }
                    }
                }
                count as usize
            };
            sets.sort();
            sets.dedup();
            let values = if count < 10 {
                2 + roll(&mut seed, 2)
            } else {
                2
            };
            let cost = (0..values)
                .map(|p| -(p as i64) * roll(&mut seed, 3) as i64)
                .collect();
            let q = Question { count, cost, sets };
            if let Some(found) = q.shared() {
                assert_eq!(found, q.listed(), "{:?} {:?}", q.cost, q.sets);
                used[kind] += 1;
            }
        }
        assert!(used.iter().all(|&n| n > 40), "{used:?}");
    }
}
