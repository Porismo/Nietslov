//! Some questions stay the same when their unknowns trade places. Take a few
//! of them. Averaged over all such trades, a choice spends on them exactly
//! the share that their number has in the whole. So some cheapest choice
//! spends at most that share there, and these unknowns can be settled first.
use super::{name::Net, Con, List, Op, Rc, Result, Row, Solver, State, Weight, BOUND, GONE};
use num_integer::Integer;

/// So many drawings are named to find the trades.
const TRIES: usize = 16;

fn find(root: &mut [u32], mut i: u32) -> u32 {
    while root[i as usize] != i {
        root[i as usize] = root[root[i as usize] as usize];
        i = root[i as usize];
    }
    i
}

impl Net {
    /// Unknowns that a trade which keeps the whole drawing carries to each
    /// other have the same root.
    fn orbits(
        &self,
        count: usize,
        mark: impl Fn(u32) -> u32,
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
        let mut tries = 0;
        for (v, &e) in pick.iter().enumerate() {
            let same = |l: u32| color[l as usize] == color[e as usize];
            let mut known = false;
            for (l, _) in leads.iter().filter(|l| same(l.0)) {
                let u = self.event[*l as usize].0;
                known |= find(&mut root, u) == find(&mut root, v as u32);
            }
            if known {
                continue;
            }
            if !leads.iter().any(|l| same(l.0)) {
                leads.push((e, None));
                continue;
            }
            if tries >= TRIES {
                break;
            }
            tries += 1;
            pay()?;
            let (key, rank) = self.name(Some(e), &marks);
            let mut order = vec![0; rank.len()];
            rank.iter()
                .enumerate()
                .for_each(|(i, &r)| order[r as usize] = i);
            let mut met = false;
            for (l, named) in leads.iter_mut().filter(|l| same(l.0)) {
                if named.is_none() {
                    pay()?;
                    *named = Some(self.name(Some(*l), &marks));
                }
                let (old, seat) = named.as_ref().unwrap();
                let to = |i: usize| order[seat[i] as usize];
                if *old == key && (0..marks.len()).all(|i| marks[i] == marks[to(i)]) {
                    // The same drawing twice, so this trade keeps it.
                    for (i, &(a, _)) in self.event.iter().enumerate() {
                        let b = self.event[to(i)].0;
                        let (a, b) = (find(&mut root, a), find(&mut root, b));
                        root[a as usize] = b;
                    }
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
        let mut any = false;
        for p in self.split(st.clone(), &mut W::unit()) {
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
            let net = self.net(&p);
            let mut all = n;
            while last > 0 {
                // Trades that keep the larger sets may move the next one.
                let mark = |v: u32| step[v as usize].max(last);
                let root = net.orbits(n, mark, || self.spend(1 + net.size() / 1024))?;
                last -= 1;
                let few: Vec<bool> = step.iter().map(|&s| s <= last).collect();
                let more: Vec<bool> = step.iter().map(|&s| s <= last + 1).collect();
                if let Some(row) = share(&p, &few, &more, &root) {
                    new.cons.push(Con::Row(Rc::new(row)));
                    any = true;
                }
                all = few.iter().filter(|f| **f).count();
                if all < 2 { break; }
            }
            let _ = all;
            for (&v, &s) in p.vars.iter().zip(&step) {
                first[v as usize] = s;
            }
        }
        self.first = first;
        Ok(any.then_some(new))
    }
}

/// The few spend at most their share of what each orbit spends.
fn share<W: Weight>(p: &State<W>, few: &[bool], more: &[bool], root: &[u32]) -> Option<Row> {
    let n = few.len();
    let (mut size, mut part) = (vec![0i64; n], vec![0i64; n]);
    for (i, &r) in root.iter().enumerate() {
        size[r as usize] += 1;
        part[r as usize] += i64::from(few[i]);
    }
    let all = (size.iter().zip(&part))
        .filter(|(_, &k)| k > 0)
        .try_fold(1i64, |l, (&s, _)| Some(l.lcm(&s)).filter(|l| *l < 1 << 20))?;
    let mut terms: Vec<(u32, Vec<i64>)> = vec![];
    let (mut unit, mut heft) = (0, 0i64);
    for (i, gain) in p.gain.iter().enumerate() {
        let r = root[i] as usize;
        let k = if few[i] { all } else { 0 } - part[r] * (all / size[r]);
        let Some(gain) = gain.as_ref().filter(|_| k != 0 && more[i]) else {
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
