//! Some questions only ask for different labels. When a few of the groups are
//! taken away, the unknowns fall into blocks. Of a block it then only matters
//! in which of these groups it uses each label. Labels that have met the same
//! can trade places, so it is enough to know how many labels have met what.
use super::{
    bits,
    line::TOIL,
    name::{mix, Net},
    plan::{find, groups, join, Block, Labels, Path, Walk, KIND, LABELS, NO, PLACES},
    Mask, Nat, Rc, Result, Solver, State, Weight, GONE,
};
use num_traits::{One, Zero};
use std::{
    collections::HashMap,
    hash::{BuildHasherDefault, Hasher},
};

/// Trades that are looked for, and that are made of those.
const TRIES: usize = 128;
const MORE: usize = 128;

/// Keys that are mixed well already.
#[derive(Default)]
struct Quick(u64);
impl Hasher for Quick {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        bytes
            .iter()
            .for_each(|&b| self.0 = mix(self.0, u64::from(b)));
    }
    fn write_u16(&mut self, x: u16) {
        self.0 = mix(self.0, x.into());
    }
    fn write_u128(&mut self, x: u128) {
        self.0 = mix(x as u64, (x >> 64) as u64);
    }
}
type Fast<V> = HashMap<u128, V, BuildHasherDefault<Quick>>;

/// A few small numbers in one word, whatever their order is.
fn pack(ids: &mut [u8]) -> u128 {
    ids.sort_unstable();
    ids.iter().fold(0, |w, &i| w << 8 | u128::from(i))
}
fn unpack(word: u128, count: usize) -> impl Iterator<Item = u8> {
    (0..count).rev().map(move |k| (word >> (8 * k)) as u8)
}

/// In how many ways a block can be filled if so many labels use so many
/// sets of places.
type Table = Fast<u128>;

/// The states of all labels.
type Key = [u16; LABELS];

/// Fill a block cell by cell.
#[derive(Default)]
struct Fill {
    x: usize,
    i: usize,
    now: Vec<(Key, u128)>,
    next: Vec<(Key, u128)>,
    index: HashMap<Key, u32, BuildHasherDefault<Quick>>,
}

pub(super) struct Blocks {
    ask: Labels,
    blocks: Vec<Block>,
    path: Path,
    tables: Vec<Rc<Table>>,
    fill: Fill,
    /// The first block that is not used yet, and the first choice for the
    /// others that has not met it.
    b: usize,
    i: usize,
    /// What each label has met, by the names of the path.
    now: Vec<(u128, Nat)>,
    next: Fast<Nat>,
    /// Have choices that trades carry to each other been put together?
    traded: bool,
    toil: usize,
    pub(super) held: usize,
    /// Work that should be enough, even if the guess is wrong.
    pub(super) need: usize,
}

/// Give each label a set of places until all places of a block are used up.
struct Pick<'a> {
    /// The sets that each label can use, with two numbers for the caller.
    sets: &'a [Vec<(u64, u8, u8)>],
    /// The label before this one has met the same.
    same: Vec<bool>,
    /// How many labels from here on can use each place.
    can: Vec<Vec<u8>>,
    room: Vec<u8>,
    full: u64,
    at: [usize; LABELS],
    /// How many labels of this sort are done, and how many alike.
    run: [(u64, u64); LABELS],
    toil: usize,
}

impl Pick<'_> {
    fn each(&mut self, k: usize, ways: u64, leaf: &mut impl FnMut(&[usize], u64)) {
        if k == self.sets.len() {
            if self.room.iter().all(|&r| r == 0) {
                self.toil += 12;
                leaf(&self.at[..k], ways);
            }
            return;
        }
        let from = if self.same[k] { self.at[k - 1] } else { 0 };
        for (o, &(used, ..)) in self.sets[k].iter().enumerate().skip(from) {
            if used & self.full != 0 {
                continue;
            }
            self.toil += 2;
            for p in bits(used.into()) {
                self.room[p] -= 1;
                self.full |= u64::from(self.room[p] == 0) << p;
            }
            if (self.room.iter().zip(&self.can[k + 1])).all(|(room, can)| room <= can) {
                // Labels of one sort take their sets in order. That stands
                // for all orders.
                self.run[k] = match self.same[k] {
                    true if o == from => (self.run[k - 1].0 + 1, self.run[k - 1].1 + 1),
                    true => (self.run[k - 1].0 + 1, 1),
                    false => (1, 1),
                };
                self.at[k] = o;
                let ways = ways * self.run[k].0 / self.run[k].1;
                self.each(k + 1, ways, leaf);
            }
            for p in bits(used.into()) {
                self.room[p] += 1;
                self.full &= !(1 << p);
            }
        }
    }
}

impl Blocks {
    /// None if the question asks for more than different labels, or if it
    /// has no such blocks. Also tells if a longer search may find some.
    pub(super) fn new<W: Weight>(
        p: &State<W>,
        place: &[u32],
        cap: usize,
        toil: &mut usize,
    ) -> (Option<Self>, bool) {
        let Some(mut ask) = Labels::new(p, |v| place[v as usize] as usize) else {
            return (None, false);
        };
        let mut best = u64::MAX;
        let (mut blocks, mut more) = ask.blocks(&mut best, cap, toil);
        if let Some(same) = ask.alike().filter(|_| best > 0) {
            let (b, m) = same.blocks(&mut best, 2 * cap, toil);
            more |= m;
            if b.is_some() {
                (ask, blocks) = (same, b);
            }
        }
        let Some((blocks, path)) = blocks else {
            return (None, more);
        };
        let start = pack(&mut ask.kinds.clone());
        let own = Self {
            ask,
            blocks,
            path,
            tables: vec![],
            fill: Fill::default(),
            b: 0,
            i: 0,
            now: vec![(start, Nat::one())],
            next: Fast::default(),
            traded: true,
            toil: 0,
            held: 0,
            need: usize::try_from(best / (TOIL as u64 / 8)).unwrap_or(usize::MAX),
        };
        (Some(own), false)
    }
}

impl<W: Weight> Solver<'_, W> {
    /// Go on with a question that falls into blocks. None if there is too
    /// much to remember.
    pub(super) fn join(&mut self, q: &mut Blocks) -> Result<Option<W>> {
        if q.path.none {
            return Ok(Some(W::none()));
        }
        while q.tables.len() < q.blocks.len() {
            let k = q.tables.len();
            let like = (0..k).find(|&j| Rc::ptr_eq(&q.path.walks[j], &q.path.walks[k]));
            let table = match like {
                Some(j) => q.tables[j].clone(),
                None => match self.table(q)? {
                    Some(t) => Rc::new(t),
                    None => return Ok(None),
                },
            };
            q.tables.push(table);
        }
        while q.b < q.blocks.len() {
            if !q.traded {
                self.traded(q)?;
                q.traded = true;
            }
            if !self.fold(q)? {
                return Ok(None);
            }
            (q.b, q.i) = (q.b + 1, 0);
            // The last block takes what is left, which is quick.
            q.traded = q.b + 1 >= q.blocks.len();
        }
        self.pay(&mut q.toil)?;
        // Labels that have become unknowns can be given to them in many ways.
        let labels = q.ask.kinds.len();
        let ways = (labels - q.ask.added + 1..=labels).fold(Nat::one(), |n, k| n * k);
        Ok(Some(many(
            &(q.now.iter().map(|s| &s.1).sum::<Nat>() / ways),
        )))
    }

    /// Charge for many small steps.
    pub(super) fn pay(&mut self, toil: &mut usize) -> Result<()> {
        let units = *toil / TOIL;
        *toil %= TOIL;
        self.spend(units)
    }

    /// Say how much is remembered now. Is that still allowed?
    pub(super) fn holds(&mut self, held: &mut usize, bytes: usize) -> bool {
        self.held = self.held - *held + bytes;
        *held = bytes;
        self.room()
    }

    fn table(&mut self, q: &mut Blocks) -> Result<Option<Table>> {
        let count = q.ask.kinds.len();
        let walk: &Walk = &q.path.walks[q.tables.len()];
        let f = &mut q.fill;
        if f.now.is_empty() {
            let mut start = [0; LABELS];
            for (s, &k) in start.iter_mut().zip(&q.ask.kinds) {
                *s = k.into();
            }
            f.now = vec![(start, 1)];
        }
        while let Some(step) = walk.steps.get(f.x) {
            while let Some((s, w)) = f.now.get(f.i) {
                // All other labels pass. One that cannot has to take the cell.
                let mut rest = [0; LABELS];
                let (mut from, mut to) = (0, count);
                for k in 0..count {
                    rest[k] = step[s[k] as usize][1];
                    if rest[k] == NO {
                        (from, to) = if to == count { (k, k + 1) } else { (0, 0) };
                        if to == 0 {
                            break;
                        }
                    }
                }
                let mut k = from;
                while k < to {
                    let same = s[k..count].iter().take_while(|&&m| m == s[k]).count();
                    let take = step[s[k] as usize][0];
                    if take != NO {
                        let mut new = rest;
                        new[k] = take;
                        new[..count].sort_unstable();
                        let more = w.checked_mul(same as u128);
                        let sum = match f.index.get(&new) {
                            Some(&i) => {
                                let old = &mut f.next[i as usize].1;
                                more.and_then(|m| old.checked_add(m)).map(|m| *old = m)
                            }
                            None => more.map(|m| {
                                f.index.insert(new, f.next.len() as u32);
                                f.next.push((new, m));
                            }),
                        };
                        if sum.is_none() {
                            return Ok(None);
                        }
                        q.toil += 32;
                    }
                    k += same;
                }
                q.toil += 8;
                f.i += 1;
                if !self.holds(&mut q.held, 120 * (f.now.len() + f.next.len())) {
                    return Ok(None);
                }
                self.pay(&mut q.toil)?;
            }
            f.now = std::mem::take(&mut f.next);
            f.index = HashMap::default();
            (f.x, f.i) = (f.x + 1, 0);
        }
        let mut ways = Fast::default();
        for (s, w) in std::mem::take(f).now {
            // The fillings where given labels use given sets.
            let mut own = [0; LABELS];
            own.iter_mut().zip(s).for_each(|(o, s)| *o = s as u8);
            let kind = |s: u16| walk.sets[s as usize] >> KIND;
            ways.insert(pack(&mut own[..count]), w / orders(&s[..count], kind));
        }
        Ok(Some(ways))
    }

    /// Let every choice for the blocks so far meet the next one.
    fn fold(&mut self, q: &mut Blocks) -> Result<bool> {
        let count = q.ask.kinds.len();
        let (b, table) = (&q.blocks[q.b], q.tables[q.b].clone());
        let places = b.room.len();
        // The sets that each name leaves, and the names after them.
        let used = &q.path.walks[q.b].sets;
        let sets: Vec<Vec<(u64, u8, u8)>> = (q.path.goes[q.b].iter())
            .map(|g| {
                let set = |&(s, to): &(u16, u8)| ((used[s as usize] & PLACES) as u64, s as u8, to);
                g.iter().map(set).collect()
            })
            .collect();
        while let Some((key, w)) = q.now.get(q.i) {
            let ids: Vec<u8> = unpack(*key, count).collect();
            let own: Vec<_> = ids.iter().map(|&i| sets[i as usize].clone()).collect();
            let mut can = vec![vec![0u8; places]; count + 1];
            for k in (0..count).rev() {
                let any = own[k].iter().fold(0, |m, s| m | s.0);
                can[k] = (can[k + 1].iter().enumerate())
                    .map(|(p, n)| n + (any >> p & 1) as u8)
                    .collect();
            }
            let mut pick = Pick {
                sets: &own,
                same: (0..count).map(|k| k > 0 && ids[k] == ids[k - 1]).collect(),
                can,
                room: b.room.clone(),
                full: 0,
                at: [0; LABELS],
                run: [(1, 1); LABELS],
                toil: 0,
            };
            let mut sums: Fast<u128> = Fast::default();
            let mut sound = true;
            pick.each(0, 1, &mut |at, ways| {
                let mut ids = [0u8; LABELS];
                for (k, &o) in at.iter().enumerate() {
                    ids[k] = own[k][o].1;
                }
                let Some(t) = table.get(&pack(&mut ids[..count])) else {
                    return;
                };
                for (k, &o) in at.iter().enumerate() {
                    ids[k] = own[k][o].2;
                }
                let sum = sums.entry(pack(&mut ids[..count])).or_default();
                let new = t.checked_mul(ways.into()).and_then(|t| sum.checked_add(t));
                sound &= new.is_some();
                *sum = new.unwrap_or(0);
            });
            q.toil += pick.toil + 16 * sums.len() + 64;
            if !sound {
                return Ok(false);
            }
            for (key, n) in sums {
                *q.next.entry(key).or_default() += w * n;
            }
            q.i += 1;
            let tables: usize = q.tables.iter().map(|t| 48 * t.len()).sum();
            if !self.holds(&mut q.held, tables + 72 * (q.now.len() + q.next.len())) {
                return Ok(false);
            }
            self.pay(&mut q.toil)?;
        }
        q.now = std::mem::take(&mut q.next).into_iter().collect();
        q.now.sort_unstable_by_key(|s| s.0);
        Ok(true)
    }

    /// Choices that a trade of the open unknowns carries to each other have
    /// equally many ways to go on.
    fn traded(&mut self, q: &mut Blocks) -> Result<()> {
        let count = q.ask.kinds.len();
        let open: Vec<u32> = (q.blocks[q.b..].iter())
            .flat_map(|b| b.cells.iter().copied())
            .collect();
        // Where each trade takes each name.
        let names = &q.path.names[q.b];
        let trades: Vec<Vec<u16>> = (self.trades(&open, q)?.iter())
            .map(|to| {
                let new = |&n: &Mask| {
                    let met = bits(n & PLACES).fold(0, |m, k| m | 1 << to[k]);
                    let k = names.binary_search(&(met | n & !PLACES));
                    k.map_or(NO, |k| k as u16)
                };
                names.iter().map(new).collect()
            })
            .collect();
        let image = |key: u128, to: &Vec<u16>| {
            let mut ids = [0u8; LABELS];
            for (id, old) in ids.iter_mut().zip(unpack(key, count)) {
                *id = u8::try_from(to[old as usize]).ok()?;
            }
            Some(pack(&mut ids[..count]))
        };
        // First with few trades, then with more for what is left.
        put_together(&mut q.now, &trades, image, &mut q.toil);
        let more = enriched(trades, MORE);
        put_together(&mut q.now, &more, image, &mut q.toil);
        Ok(())
    }

    /// Trades of these unknowns that keep every condition on them, by the
    /// place to which they take each place.
    fn trades(&mut self, open: &[u32], q: &Blocks) -> Result<Vec<Vec<u8>>> {
        let n = open.len();
        let mut at = vec![];
        for b in &q.blocks[q.b..] {
            at.extend(b.place.iter().map(|k| k.map(|k| b.from + k as usize)));
        }
        let own = |i: usize| q.ask.own[open[i] as usize];
        let near = |i: usize, j: usize| q.ask.near[open[i] as usize] >> open[j] & 1;
        // Who is different from whom among these.
        let row = |i: usize| (0..n).fold(0 as Mask, |m, j| m | near(i, j) << j);
        let sets = groups(&(0..n).map(row).collect::<Vec<Mask>>());
        let net = Net::different(&(0..n).map(own).collect::<Vec<Mask>>(), &sets);
        // It is enough to see where the first unknown of each place can go.
        let first = |v: &u32| {
            let k = at[*v as usize];
            k.is_some() && !at[..*v as usize].contains(&k)
        };
        let who: Vec<u32> = (0..n as u32).filter(first).collect();
        let (mut found, mut tries) = (vec![], TRIES);
        let mut fixed: Vec<u32> = vec![];
        loop {
            let mark = |v: u32| {
                let k = fixed.iter().position(|&f| f == v);
                k.map_or(GONE, |k| k as u32)
            };
            let pay = || self.spend(1 + net.size() / 1024);
            let root = net.orbits(n, &who, mark, &mut tries, &mut found, pay)?;
            // Hold one more that can still move.
            let same = |v: &&u32| {
                let r = root[**v as usize];
                who.iter().filter(|u| root[**u as usize] == r).count() > 1
            };
            let Some(&next) = who.iter().find(same).filter(|_| tries > 0) else {
                break;
            };
            fixed.push(next);
        }
        let places = q.blocks.iter().map(|b| b.room.len()).sum();
        let mut trades = vec![];
        'next: for to in found {
            // Look again whether it keeps what each label can take, who is
            // different from whom, and the places.
            let keeps = |v: usize| {
                let w = to[v] as usize;
                own(v) == own(w) && (0..n).all(|u| near(v, u) == near(w, to[u] as usize))
            };
            let all = to.iter().fold(0 as Mask, |m, &v| m | 1 << v);
            if all.count_ones() as usize != n || !(0..n).all(keeps) {
                continue;
            }
            let mut place = vec![GONE; places];
            for v in 0..n {
                let (a, b) = (at[v], at[to[v] as usize]);
                match (a, b) {
                    (None, None) => {}
                    (Some(a), Some(b)) if place[a] == GONE || place[a] == b as u32 => {
                        place[a] = b as u32;
                    }
                    _ => continue 'next,
                }
            }
            trades.push(place.into_iter().map(|k| k as u8).collect());
        }
        Ok(trades)
    }
}

/// Put choices together that trades carry to each other.
fn put_together<T>(
    now: &mut Vec<(u128, Nat)>,
    trades: &[T],
    image: impl Fn(u128, &T) -> Option<u128>,
    toil: &mut usize,
) {
    // First those that are there meet. Then each goes to smaller names as
    // long as there are any, where more of them meet.
    for last in [false, true] {
        *toil += 8 * trades.len() * now.len();
        let seat: Fast<u32> = now.iter().zip(0..).map(|(s, i)| (s.0, i)).collect();
        let mut root: Vec<u32> = (0..now.len() as u32).collect();
        for (i, (key, _)) in now.iter().enumerate() {
            for to in trades {
                if let Some(&j) = image(*key, to).and_then(|k| seat.get(&k)) {
                    join(&mut root, i as u32, j);
                }
            }
        }
        let mut sums: Vec<Nat> = vec![Nat::default(); now.len()];
        for (i, (_, w)) in now.iter_mut().enumerate() {
            sums[find(&mut root, i as u32) as usize] += std::mem::take(w);
        }
        let mut new: Fast<Nat> = Fast::default();
        let mut smaller = |key: u128| {
            *toil += 8 * trades.len();
            let least = trades.iter().filter_map(|to| image(key, to)).min();
            least.filter(|&k| k < key)
        };
        for ((key, _), w) in now.iter().zip(sums).filter(|s| !s.1.is_zero()) {
            let mut key = *key;
            while let Some(k) = if last { None } else { smaller(key) } {
                key = k;
            }
            *new.entry(key).or_default() += w;
        }
        *now = new.into_iter().collect();
        now.sort_unstable_by_key(|s| s.0);
    }
}

/// These trades and what they make of each other, those that move the least
/// first.
fn enriched(mut trades: Vec<Vec<u16>>, most: usize) -> Vec<Vec<u16>> {
    let moves = |t: &Vec<u16>| t.iter().zip(0..).filter(|(&a, b)| a != *b).count();
    trades.sort_by_key(moves);
    trades.dedup();
    let own = trades.clone();
    let at = |t: &[u16], x: u16| t.get(x as usize).copied().unwrap_or(u16::MAX);
    let mut i = 0;
    while i < trades.len() && trades.len() < own.len() + most {
        for g in &own {
            // Go back, trade, and come again.
            let mut new = vec![u16::MAX; g.len()];
            for (x, &y) in g.iter().enumerate() {
                if let Some(z) = new.get_mut(y as usize) {
                    *z = at(g, at(&trades[i], x as u16));
                }
            }
            if !trades.contains(&new) {
                trades.push(new);
            }
        }
        i += 1;
    }
    trades
}

/// How many ways there are to give the labels of each kind what they did.
fn orders(s: &[u16], kind: impl Fn(u16) -> Mask) -> u128 {
    let mut met: Vec<(Mask, u16)> = s.iter().map(|&s| (kind(s), s)).collect();
    met.sort_unstable();
    let (mut kind, mut same) = (0, 0);
    (0..met.len()).fold(1, |ways, k| {
        let old = |run: u128, is: bool| if is { run + 1 } else { 1 };
        kind = old(kind, k > 0 && met[k].0 == met[k - 1].0);
        same = old(same, k > 0 && met[k] == met[k - 1]);
        ways * kind / same
    })
}

/// So many separate choices.
fn many<W: Weight>(n: &Nat) -> W {
    let mut w = W::none();
    for k in (0..n.bits()).rev() {
        let old = w.clone();
        w.add(&old);
        if n.bit(k) {
            w.add(&W::unit());
        }
    }
    w
}

#[cfg(test)]
mod tests {
    use super::super::{Con, Group, TURN};
    use super::*;
    use crate::goal::{ResourceUsage, Resources};

    fn roll(seed: &mut u64, n: usize) -> usize {
        *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        (*seed >> 33) as usize % n
    }

    /// Unknowns with the labels that each can take, and sets of them that
    /// take different ones.
    struct Question {
        labels: usize,
        own: Vec<Mask>,
        sets: Vec<Vec<usize>>,
    }

    impl Question {
        fn listed(&self, done: &mut Vec<usize>) -> u64 {
            let v = done.len();
            if v == self.own.len() {
                return 1;
            }
            let mut count = 0;
            for l in bits(self.own[v]) {
                let has =
                    |s: &Vec<usize>| s.contains(&v) && s.iter().any(|&u| u < v && done[u] == l);
                if !self.sets.iter().any(has) {
                    done.push(l);
                    count += self.listed(done);
                    done.pop();
                }
            }
            count
        }

        /// Each set calls the labels by other names.
        fn state(&self, seed: &mut u64) -> State<Nat> {
            let group = |s: &Vec<usize>| {
                let mut names: Vec<u16> = (0..self.labels as u16).collect();
                (1..self.labels).for_each(|i| names.swap(i, roll(seed, i + 1)));
                let names: Rc<[u16]> = names.into();
                Con::Group(Rc::new(Group {
                    terms: s.iter().map(|&v| (v as u32, names.clone())).collect(),
                    labels: self.labels,
                }))
            };
            State {
                vars: (0..self.own.len() as u32).collect(),
                dom: self.own.clone(),
                gain: vec![None; self.own.len()],
                cons: self.sets.iter().map(group).collect(),
                pairs: vec![],
            }
        }
    }

    #[test]
    fn blocks_count_what_a_list_has() {
        let mut seed = 11;
        let mut used = [0; 3];
        for turn in 0..900 {
            // Arrays with rows and columns, some of which are changed, or
            // sets of any kind.
            let most = if turn % 3 < 2 { 3 } else { 2 };
            let (rows, columns) = (2 + roll(&mut seed, 2), 2 + roll(&mut seed, most));
            let labels = columns.max(rows) + roll(&mut seed, 2);
            let count = rows * columns;
            let mut sets: Vec<Vec<usize>> = vec![];
            if turn % 3 < 2 {
                sets.extend((0..rows).map(|i| (0..columns).map(|j| i * columns + j).collect()));
                sets.extend((0..columns).map(|j| (0..rows).map(|i| i * columns + j).collect()));
            }
            for _ in 0..roll(&mut seed, 3) + 4 * (turn % 3 / 2) {
                let size = 2 + roll(&mut seed, labels - 1);
                let mut s: Vec<usize> = (0..size).map(|_| roll(&mut seed, count)).collect();
                s.sort_unstable();
                s.dedup();
                sets.push(s);
            }
            for _ in 0..roll(&mut seed, 3) * (turn % 2) {
                let k = roll(&mut seed, sets.len());
                sets.swap_remove(k);
            }
            sets.retain(|s| s.len() > 1);
            let mut own = vec![(1 << labels) - 1; count];
            for _ in 0..roll(&mut seed, 3) * (turn % 5 / 2) {
                own[roll(&mut seed, count)] &= !(1 << roll(&mut seed, labels));
            }
            // Names of the unknowns do not matter.
            let mut to: Vec<usize> = (0..count).collect();
            (1..count).for_each(|i| to.swap(i, roll(&mut seed, i + 1)));
            sets.iter_mut().flatten().for_each(|v| *v = to[*v]);
            let q = Question { labels, own, sets };
            let st = q.state(&mut seed);
            let (mut left, mut usage) = (usize::MAX, ResourceUsage::new(Resources::default()));
            let mut s: Solver<Nat> = Solver::new(count, &mut left, &mut usage);
            let place: Vec<u32> = (0..count as u32).collect();
            let cap = 1 << (14 + roll(&mut seed, 6));
            let (Some(mut b), _) = Blocks::new(&st, &place, cap, &mut 0) else {
                continue;
            };
            let kind = if b.ask.added > 0 {
                0
            } else {
                b.ask.bans.len().min(2)
            };
            used[kind] += 1;
            // Many short turns come to the same as a long one.
            let mut slice = 1 + roll(&mut seed, 3);
            let found = loop {
                s.stop = s.steps + slice;
                slice += 1 + slice / 4;
                match s.join(&mut b) {
                    Err(e) if e == TURN => {}
                    other => break other.unwrap(),
                }
            };
            let listed = Nat::from(q.listed(&mut vec![]));
            assert_eq!(found, Some(listed), "{labels} {:?} {:?}", q.own, q.sets);
        }
        assert!(used.iter().all(|&n| n > 40), "{used:?}");
    }
}
