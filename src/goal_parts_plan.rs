//! How to cut a question that only asks for different labels into blocks. Of
//! all cuts that look alike from everywhere, a rough guess tells which one
//! leaves the least work. The guess only guides the search.
use super::{
    bits,
    line::wide,
    map::{Map, Set},
    name::mix,
    Con, Mask, Rc, State, Weight, GONE,
};

/// What all labels do at once has to fit into one word.
pub(super) const LABELS: usize = 16;
/// The kind of a label is written above the places it has used.
pub(super) const KIND: u32 = 120;
/// The roles of groups that can be taken away, and the cuts to look at.
const ROLES: usize = 9;
const CUTS: usize = 1 << 10;
/// So many small steps are worth it in any case.
const LOOK: usize = 1 << 20;
/// What one label can have met: at a cell, where the states of all labels have
/// to fit into one word, and at the end of a block.
const STATES: usize = 1 << 12;
const NAMES: usize = 256;
/// A label cannot go on like that.
pub(super) const NO: u16 = u16::MAX;

/// A question that only asks for different labels.
pub(super) struct Labels {
    /// The unknowns that each one is different from.
    pub near: Vec<Mask>,
    /// The labels that each one can take.
    pub own: Vec<Mask>,
    /// The unknowns that labels of each kind cannot name, and the kind of
    /// each label.
    pub bans: Vec<Mask>,
    pub kinds: Vec<u8>,
    /// The last unknowns stand for so many labels.
    pub added: usize,
}

/// Unknowns with the same neighbours in other blocks are one place. Their
/// labels are all different, so a place uses as many as it is large.
#[derive(Clone)]
pub(super) struct Block {
    pub cells: Vec<u32>,
    /// The neighbours of each cell in the block.
    pub near: Vec<u64>,
    /// The place of each cell. Some have no neighbours outside.
    pub place: Vec<Option<u8>>,
    /// The cells that labels of each kind cannot take.
    pub bans: Vec<u64>,
    pub room: Vec<u8>,
    /// Its first place among all places, and what each one meets elsewhere.
    pub from: usize,
    pub meets: Vec<Mask>,
}

/// One label in a block. For each cell and each state of the label comes the
/// state after it takes the cell, and after it does not.
pub(super) struct Walk {
    pub steps: Vec<Vec<[u16; 2]>>,
    /// At the end a state is a set of places, with the kind above.
    pub sets: Vec<Mask>,
}

/// One label on its way through all blocks.
pub(super) struct Path {
    /// Blocks that are alike share a walk.
    pub walks: Vec<Rc<Walk>>,
    /// The places that a label can have met before each block and that are
    /// still open, with the kind above.
    pub names: Vec<Vec<Mask>>,
    /// For each of these the sets that it leaves, and what comes after them.
    pub goes: Vec<Vec<Vec<(u16, u8)>>>,
    /// Some label cannot get its share, so there is no way at all.
    pub none: bool,
}

/// The places without the kind.
pub(super) const PLACES: Mask = (1 << KIND) - 1;

pub(super) fn find(root: &mut [u32], mut i: u32) -> u32 {
    while root[i as usize] != i {
        root[i as usize] = root[root[i as usize] as usize];
        i = root[i as usize];
    }
    i
}
pub(super) fn join(root: &mut [u32], a: u32, b: u32) {
    let (a, b) = (find(root, a), find(root, b));
    root[a.max(b) as usize] = a.min(b);
}

impl Labels {
    /// Give positions that exclude each other the same label. None if some
    /// exclude more than equal labels, or less.
    pub(super) fn new<W: Weight>(p: &State<W>, at: impl Fn(u32) -> usize) -> Option<Self> {
        let n = p.vars.len();
        if n > 128 || p.gain.iter().any(Option::is_some) {
            return None;
        }
        let mut base = vec![0];
        for d in &p.dom {
            base.push(base.last().unwrap() + d.count_ones());
        }
        let seat = |v: usize, i: usize| base[v] + (p.dom[v] & ((1 << i) - 1)).count_ones();
        let mut root: Vec<u32> = (0..base[n]).collect();
        let mut near = vec![0 as Mask; n];
        let cons = || p.cons.iter().filter(|c| !c.implied());
        for c in cons() {
            let Con::Group(g) = c else { return None };
            let mut first = vec![GONE; g.labels];
            let mut all: Mask = 0;
            for (v, xs) in &g.terms {
                let v = at(*v);
                all |= 1 << v;
                for i in bits(p.dom[v]) {
                    match &mut first[xs[i] as usize] {
                        f if *f == GONE => *f = seat(v, i),
                        f => join(&mut root, *f, seat(v, i)),
                    }
                }
            }
            bits(all).for_each(|v| near[v] |= all & !(1 << v));
        }
        for q in &p.pairs {
            let (a, b) = (at(q.a), at(q.b));
            for i in bits(p.dom[a]) {
                let no = p.dom[b] & !q.ok[i];
                if no.count_ones() > 1 {
                    return None;
                }
                bits(no).for_each(|j| join(&mut root, seat(a, i), seat(b, j)));
            }
            near[a] |= 1 << b;
            near[b] |= 1 << a;
        }
        let mut ids = vec![];
        let mut own = vec![0 as Mask; n];
        let mut label = vec![0; base[n] as usize];
        for v in 0..n {
            for i in bits(p.dom[v]) {
                let e = seat(v, i);
                let r = find(&mut root, e);
                let l = ids.iter().position(|&x| x == r).unwrap_or(ids.len());
                if l == ids.len() {
                    ids.push(r);
                }
                if ids.len() > LABELS || own[v] >> l & 1 == 1 {
                    return None;
                }
                label[e as usize] = l;
                own[v] |= 1 << l;
            }
        }
        // Are equal labels always excluded?
        for c in cons() {
            let Con::Group(g) = c else { return None };
            let mut seen = [GONE; LABELS];
            for (v, xs) in &g.terms {
                let v = at(*v);
                for i in bits(p.dom[v]) {
                    let s = &mut seen[label[seat(v, i) as usize]];
                    if *s != GONE && *s != u32::from(xs[i]) {
                        return None;
                    }
                    *s = xs[i].into();
                }
            }
        }
        for q in &p.pairs {
            let (a, b) = (at(q.a), at(q.b));
            for i in bits(p.dom[a]) {
                let meets = own[b] >> label[seat(a, i) as usize] & 1 == 1;
                if meets && p.dom[b] & !q.ok[i] == 0 {
                    return None;
                }
            }
        }
        Some(Self::with(near, own, 0))
    }

    fn with(near: Vec<Mask>, own: Vec<Mask>, added: usize) -> Self {
        let count = wide(own.iter().fold(0, |m, d| m | d));
        let ban = |l: usize| (0..own.len()).fold(0 as Mask, |m, v| m | (!own[v] >> l & 1) << v);
        let mut all: Vec<Mask> = (0..count).map(ban).collect();
        all.sort_unstable();
        let mut bans = all.clone();
        bans.dedup();
        let kind = |b: &Mask| bans.binary_search(b).unwrap() as u8;
        Self {
            kinds: all.iter().map(kind).collect(),
            near,
            own,
            bans,
            added,
        }
    }

    /// Make all labels alike. One that some unknowns cannot take becomes an
    /// unknown that is different from them. Then each way to give labels to
    /// the new unknowns leaves equally many choices.
    pub(super) fn alike(&self) -> Option<Self> {
        let n = self.near.len();
        let labels = self.kinds.iter().map(|&k| self.bans[k as usize]);
        let banned: Vec<Mask> = labels.filter(|&b| b != 0).collect();
        let all = n + banned.len();
        if banned.is_empty() || all > 128 {
            return None;
        }
        let mut near = self.near.clone();
        let new = Mask::MAX >> (128 - all) & !(Mask::MAX >> (128 - n));
        for (i, &b) in (n..).zip(&banned) {
            bits(b).for_each(|v| near[v] |= 1 << i);
            near.push(b | new & !(1 << i));
        }
        let full = Mask::MAX >> (128 - self.kinds.len());
        Some(Self::with(near, vec![full; all], banned.len()))
    }

    /// All ways to cut the groups that look promising, the narrow ones first.
    fn cuts(&self, toil: &mut usize) -> Vec<(Vec<Block>, Vec<usize>)> {
        let n = self.near.len();
        let sets = groups(&self.near);
        // Groups that look alike from one of them are cut together. If few
        // look alike, it only counts how much they share with that one. Those
        // from which all looks the same lead to the same cuts.
        let mut looks = Set::default();
        let (mut alike, mut shared) = (vec![], vec![]);
        let own = meetings(&sets, &[], toil);
        for lead in std::iter::once(None).chain((0..sets.len()).map(Some)) {
            let (role, look) = roles(n, &sets, &own, lead);
            *toil += 16 * sets.iter().map(Vec::len).sum::<usize>();
            if looks.insert(look) {
                alike.push(role);
                shared.extend(lead.map(|k| shares(&sets, k)));
            }
        }
        let mut seen: Set<Vec<u32>> = Set::default();
        let mut cuts = vec![];
        for role in alike.into_iter().chain(shared) {
            let count = role.iter().max().map_or(0, |r| r + 1);
            if count > ROLES || seen.len() + (1 << count) > CUTS {
                continue;
            }
            for cut in 1..1usize << count {
                let root = tied(n, &sets, |k| cut >> role[k] & 1 == 0);
                *toil += 32 * n;
                if seen.contains(&root) {
                    continue;
                }
                let blocks = Block::all(&root, &self.near, &self.bans);
                seen.insert(root);
                let Some(blocks) = blocks else { continue };
                *toil += 32 * n;
                let (order, wide) = row(&blocks);
                let large = blocks.iter().map(|b| b.cells.len()).max().unwrap_or(0);
                let places: usize = blocks.iter().map(|b| b.room.len()).sum();
                cuts.push((8 * wide + 4 * large + places, (blocks, order)));
            }
        }
        cuts.sort_by_key(|c| c.0);
        cuts.into_iter().map(|c| c.1).collect()
    }

    /// The blocks that seem to leave the least work, if that is less than
    /// `best`. The search may take a part of that itself, and no more than
    /// `cap`. Also tells if there is more to look at.
    pub(super) fn blocks(
        &self,
        best: &mut u64,
        cap: usize,
        toil: &mut usize,
    ) -> (Option<(Vec<Block>, Path)>, bool) {
        let (mut found, mut seen) = (None, Set::default());
        let from = *toil;
        for (blocks, order) in self.cuts(toil) {
            let part = usize::try_from(*best / 2).unwrap_or(cap);
            if *toil - from > part.max(LOOK).min(cap) {
                return (found, true);
            }
            // The cells of a block can be taken in some different orders.
            let mut lead = 0;
            loop {
                let (blocks, more) = arranged(&blocks, &order, lead, toil);
                if seen.insert(blocks.iter().fold(0, |h, b| b.look(h))) {
                    let path = self.path(&blocks, toil);
                    let near = best.saturating_mul(4);
                    let work = (path.as_ref()).and_then(|p| self.guess(&blocks, p, near, toil));
                    if work.is_none() && lead == 0 {
                        break;
                    }
                    if let (Some(work), Some(path)) = (work.filter(|w| w < best), path) {
                        *best = work;
                        found = Some((blocks, path));
                        if work == 0 {
                            return (found, false);
                        }
                    }
                }
                lead += 1;
                if lead > more {
                    break;
                }
            }
        }
        (found, false)
    }

    /// What one label can do in the blocks. None if that is too much.
    ///
    /// All unknowns together have a label each. If no label can take more
    /// than some number of them, each has to take what the others leave.
    fn path(&self, blocks: &[Block], toil: &mut usize) -> Option<Path> {
        // How many unknowns a label can have taken at most in each state.
        type Most = Vec<Vec<i64>>;
        let mut walks: Vec<(Walk, Most)> = vec![];
        let mut like = vec![];
        for (i, b) in blocks.iter().enumerate() {
            let old = (0..i).find(|&j| blocks[j].like(b));
            like.push(old.map_or(walks.len(), |j| like[j]));
            if old.is_none() {
                walks.push(b.walk(self.kinds.len(), toil)?);
            }
        }
        // The same for all blocks before one, and for all from there on.
        let kinds = 0..self.bans.len() as Mask;
        let none = || kinds.clone().map(|k| (k << KIND, 0));
        let mut first: Vec<Map<Mask, i64>> = vec![none().collect()];
        let mut goes = vec![];
        for (i, b) in blocks.iter().enumerate() {
            let (walk, most) = &walks[like[i]];
            let open = blocks.get(i + 1).map_or(0, |c| !0 << c.from) & PLACES;
            let after = |&s: &Mask| bits(s & PLACES).fold(0, |m, k| m | b.meets[k]) & open;
            let after: Vec<Mask> = walk.sets.iter().map(after).collect();
            let mut names: Vec<(Mask, i64)> = first[i].iter().map(|(&n, &m)| (n, m)).collect();
            names.sort_unstable();
            *toil += 4 * names.len() * after.len();
            if names.len() * after.len() > 1 << 18 {
                return None;
            }
            let mut next: Map<Mask, i64> = Map::default();
            let mut all = vec![];
            for (n, before) in names {
                for (s, (&set, &a)) in walk.sets.iter().zip(&after).enumerate() {
                    if set >> KIND == n >> KIND && (set & PLACES) << b.from & n == 0 {
                        let to = (n | a) & (open | !PLACES);
                        let used = before + most.last()?[s];
                        let old = next.entry(to).or_insert(used);
                        *old = used.max(*old);
                        all.push((n, s, to, used));
                    }
                }
            }
            goes.push(all);
            first.push(next);
        }
        let last = first.pop()?;
        let best = |k: u8| last.get(&(Mask::from(k) << KIND)).copied();
        let cells: usize = blocks.iter().map(|b| b.cells.len()).sum();
        let spare = self.kinds.iter().map(|&k| best(k)).sum::<Option<i64>>();
        let spare = spare.map_or(-1, |s| s - cells as i64);
        // What can be missing in the end is written into the last names.
        let mut rest: Map<Mask, i64> = (last.iter()).map(|(&n, &m)| (n, spare - m)).collect();
        let mut ends: Vec<Vec<Option<i64>>> =
            (walks.iter()).map(|w| vec![None; w.0.sets.len()]).collect();
        for (i, all) in goes.iter_mut().enumerate().rev() {
            let (_, most) = &walks[like[i]];
            all.retain(|&(_, _, to, used)| rest.get(&to).is_some_and(|r| used + r >= 0));
            let mut now: Map<Mask, i64> = Map::default();
            for &(n, s, to, used) in all.iter() {
                let own = most.last()?[s];
                let more = own + rest[&to];
                let old = now.entry(n).or_insert(more);
                *old = more.max(*old);
                let end = &mut ends[like[i]][s];
                *end = Some(end.map_or(used + rest[&to] - own, |e| e.max(used + rest[&to] - own)));
            }
            rest = now;
        }
        // Walks only keep what can still get its share.
        let (mut kept, mut none) = (vec![], false);
        for ((walk, most), end) in walks.into_iter().zip(ends) {
            let (walk, sets) = walk.kept(&most, end);
            none |= walk.steps.first().map_or(0, Vec::len) < self.bans.len();
            kept.push((walk, sets));
        }
        let mut names: Vec<Vec<Mask>> = vec![];
        for all in &goes {
            let mut own: Vec<Mask> = all.iter().map(|g| g.0).collect();
            own.dedup();
            names.push(own);
        }
        names[0] = kinds.map(|k| k << KIND).collect();
        names.push(self.kinds.iter().map(|&k| Mask::from(k) << KIND).collect());
        names.last_mut()?.dedup();
        if names.iter().any(|n| n.len() > NAMES) || kept.iter().any(|w| w.0.sets.len() > NAMES) {
            return None;
        }
        let mut lists = vec![];
        for (i, all) in goes.into_iter().enumerate() {
            let mut own = vec![vec![]; names[i].len()];
            for (n, s, to, _) in all {
                let n = names[i].binary_search(&n).ok()?;
                let to = names[i + 1].binary_search(&to).ok()?;
                own[n].push((kept[like[i]].1[s], to as u8));
            }
            lists.push(own);
        }
        let walks: Vec<Rc<Walk>> = kept.into_iter().map(|w| Rc::new(w.0)).collect();
        Some(Path {
            walks: like.iter().map(|&k| walks[k].clone()).collect(),
            names,
            goes: lists,
            none,
        })
    }

    /// Roughly how many small steps the blocks take in this order. None if
    /// more than `most`.
    ///
    /// It follows one label. An unknown takes it with the same chance as any
    /// other label that is free there. How evenly the label spreads tells how
    /// many choices all labels have together.
    fn guess(&self, blocks: &[Block], path: &Path, most: u64, toil: &mut usize) -> Option<u64> {
        if path.none {
            return Some(0);
        }
        let k = self.kinds.len();
        let lgs: Vec<i64> = (0..=k as u64).map(|i| lg(i.max(1))).collect();
        let all = |n: usize| lgs[..=n].iter().sum::<i64>();
        let kinds = |n: &u8| self.kinds.iter().filter(|k| *k == n).count();
        let sorts = (0..self.bans.len() as u8).map(|n| all(kinds(&n)));
        let apart = all(k) - sorts.sum::<i64>();
        // Labels that have met the same can trade places.
        let alike = |used: usize| (all(k) - all(k - used.min(k)) - apart).max(0);
        let many = k as i64;
        // A place that is used so often leaves fewer choices.
        let exact = |part: u64, whole: u64| match part {
            0 => 0,
            _ if part >= whole => 0,
            _ => {
                let share = lg(part) + lg(whole - part) - 2 * lg(whole);
                (-(lg(402) - 6 * UNIT + lg(k as u64) + share) / 2).min(0)
            }
        };
        let one = SURE / k as u64;
        let mut work = 0u64;
        type Known = (i64, i64, Vec<u64>);
        let mut tables: Vec<Known> = vec![];
        for (i, (b, walk)) in blocks.iter().zip(&path.walks).enumerate() {
            if let Some(j) = (0..i).find(|&j| Rc::ptr_eq(&path.walks[j], walk)) {
                tables.push(tables[j].clone());
                continue;
            }
            let mut spread = vec![0; self.bans.len()];
            self.kinds.iter().for_each(|&k| spread[k as usize] += one);
            let (mut ways, mut left) = (0, vec![0u64; b.room.len()]);
            let mut total = 0;
            for (x, step) in walk.steps.iter().enumerate() {
                // Some labels have to take it, and others can.
                let part = |rest: bool| -> u64 {
                    let own = step.iter().zip(&spread);
                    own.filter(|(s, _)| s[0] != NO && (s[1] != NO) == rest)
                        .map(|(_, m)| m)
                        .sum()
                };
                let (must, free) = (part(false), part(true));
                let open = one.saturating_sub(must).min(free);
                let ln = (lg(free * k as u64) - lg(SURE)).max(0);
                ways += ((i128::from(open * k as u64) * i128::from(ln)) >> 40) as i64;
                let mut next = vec![0; walk.steps.get(x + 1).map_or(walk.sets.len(), Vec::len)];
                for (&[take, pass], &m) in step.iter().zip(&spread) {
                    let takes = match (take != NO, pass != NO) {
                        (true, true) => {
                            (u128::from(m) * u128::from(open) / u128::from(free.max(1))) as u64
                        }
                        (true, false) => m,
                        _ => 0,
                    };
                    if takes > 0 {
                        next[take as usize] += takes;
                    }
                    if pass != NO {
                        next[pass as usize] += m - takes;
                    }
                }
                spread = next;
                *toil += 8 * step.len();
                b.place[x].iter().for_each(|&p| left[p as usize] += 1);
                let fixed: i64 = left.iter().map(|&c| exact(c, k as u64)).sum();
                total = ways.min(many * even(&spread) + fixed);
                let steps = pow(total - alike(x + 1)).saturating_mul(32 * k.min(x + 2) as u64);
                work = work.saturating_add(steps);
                if work >= most {
                    return None;
                }
            }
            tables.push((ways, total, spread));
        }
        // Now the same for the places that a label has met.
        let mut spread = vec![0; self.bans.len()];
        self.kinds.iter().for_each(|&k| spread[k as usize] += one);
        let (mut ways, mut now, mut used) = (0, 0, 0);
        for (i, (b, (own, new, sets))) in blocks.iter().zip(&tables).enumerate() {
            let mut next = vec![0u64; path.names[i + 1].len()];
            let whole = sets.iter().sum::<u64>().max(1);
            for (goes, &m) in path.goes[i].iter().zip(&spread) {
                for &(s, to) in goes {
                    let both = u128::from(m) * u128::from(sets[s as usize]) / u128::from(whole);
                    next[to as usize] += both as u64;
                }
                *toil += 8 * goes.len();
            }
            // Labels of one kind only meet sets of theirs.
            let fits: u64 = next.iter().sum();
            if fits == 0 {
                return Some(work);
            }
            let fit = many * (lg(fits) - lg(SURE)) + apart;
            let have = (now - alike(used)).max(0);
            used += b.place.iter().flatten().count();
            let both = (now + new + fit - alike(used)).max(have);
            // Trades of the open unknowns put choices together. About the
            // square root of them is left.
            let steps = pow(both - have + have / 2).saturating_mul(16);
            let steps = steps.saturating_add(pow(have).saturating_mul(128));
            work = work.saturating_add(steps);
            if have > 0 {
                work = work.saturating_add(1 << 17);
            }
            if work >= most {
                return None;
            }
            ways += own + fit;
            // How many labels have met a place is known as well. Only what
            // the places before do not tell counts.
            let open = blocks.get(i + 1).map_or(0, |c| !0 << c.from) & PLACES;
            let mut own: Vec<(Vec<f64>, f64)> = vec![(vec![1.0; next.len()], fits as f64)];
            let mut seen = Set::default();
            let mut fixed = 0;
            for p in bits(open) {
                let met: Vec<bool> = (path.names[i + 1].iter())
                    .map(|n| n >> p & 1 == 1)
                    .collect();
                if !seen.insert(met.clone()) {
                    continue;
                }
                let mut met: Vec<f64> = met.into_iter().map(|m| f64::from(u8::from(m))).collect();
                let size = |a: &[f64], b: &[f64]| -> f64 {
                    let all = a.iter().zip(b).zip(&next);
                    all.map(|((a, b), &m)| a * b * m as f64).sum()
                };
                for (o, s) in &own {
                    let c = size(&met, o) / s;
                    met.iter_mut().zip(o).for_each(|(m, o)| *m -= c * o);
                }
                *toil += 4 * own.len() * next.len();
                let s = size(&met, &met);
                let spread = s / fits as f64;
                if spread > 1e-6 {
                    let around = spread * std::f64::consts::TAU * k as f64;
                    let l = lg((around * 1024.0) as u64) - 10 * UNIT;
                    fixed -= l.max(0) / 2;
                    own.push((met, s));
                }
            }
            now = ways.min(many * even(&next) + fixed);
            let whole = |m: u64| (u128::from(m) * u128::from(SURE) / u128::from(fits)) as u64;
            spread = next.into_iter().map(whole).collect();
        }
        Some(work)
    }
}

impl Walk {
    /// Only what can still get its share, with new numbers. Also gives the
    /// numbers of the sets. `end` is what the rest of the way adds to them.
    fn kept(self, most: &[Vec<i64>], end: Vec<Option<i64>>) -> (Self, Vec<u16>) {
        let number = |more: &[Option<i64>]| -> Vec<u16> {
            let mut count = 0;
            let mut next = |m: &Option<i64>| {
                count += u16::from(m.is_some());
                m.map_or(NO, |_| count - 1)
            };
            more.iter().map(&mut next).collect()
        };
        let sets: Vec<u16> = number(&end);
        let left = self.sets.iter().zip(&end).filter(|s| s.1.is_some());
        let own = left.map(|s| *s.0).collect();
        let mut steps = vec![];
        let (mut more, mut new) = (end, sets.clone());
        for (step, most) in self.steps.iter().zip(most).rev() {
            let mut now = vec![];
            let mut all = vec![];
            for (&[take, pass], &used) in step.iter().zip(most) {
                let best = |to: u16, own: i64| match to {
                    NO => None,
                    _ => more[to as usize].map(|m| m + own).filter(|m| m + used >= 0),
                };
                let (a, b) = (best(take, 1), best(pass, 0));
                now.push(a.max(b));
                let to = |old: u16, m: Option<i64>| m.map_or(NO, |_| new[old as usize]);
                if a.is_some() || b.is_some() {
                    all.push([to(take, a), to(pass, b)]);
                }
            }
            steps.push(all);
            new = number(&now);
            more = now;
        }
        steps.reverse();
        (Self { steps, sets: own }, sets)
    }
}

/// What is sure to happen, for chances in whole numbers.
const SURE: u64 = 1 << 40;
/// One bit, for logarithms in whole numbers.
const UNIT: i64 = 1 << 10;

/// About the logarithm to base two.
fn lg(x: u64) -> i64 {
    let e = 63 - x.max(1).leading_zeros();
    let f = (x.max(1) << (63 - e) >> 47 & 0xffff) as i64;
    i64::from(e) * UNIT + (f + ((f * (65536 - f)) >> 16) * 11 / 32) / 64
}

/// About two to that power, at least one.
fn pow(b: i64) -> u64 {
    match b / UNIT {
        _ if b <= 0 => 1,
        e if e > 48 => 1 << 48,
        e => ((UNIT + b % UNIT) as u64) << e >> 10,
    }
}

/// How evenly something is spread, in bits.
fn even(parts: &[u64]) -> i64 {
    let whole: u64 = parts.iter().sum();
    let bits = parts.iter().filter(|m| **m > 0);
    let bits = bits.map(|&m| i128::from(m) * i128::from(lg(whole) - lg(m)));
    (bits.sum::<i128>() / i128::from(whole.max(1))) as i64
}

/// The groups of unknowns that are all different. Two neighbours belong to
/// one with all that both are close to, if these are different as well.
pub(super) fn groups(near: &[Mask]) -> Vec<Vec<u32>> {
    let mut all: Vec<Mask> = vec![];
    for (a, &m) in near.iter().enumerate() {
        for b in bits(m).filter(|&b| b > a) {
            let own = m & near[b] | 1 << a | 1 << b;
            let whole = bits(own).all(|v| own & !near[v] == 1 << v);
            all.push(if whole { own } else { 0 });
        }
    }
    all.sort_unstable();
    all.dedup();
    all.retain(|&m| m != 0);
    for (a, &m) in near.iter().enumerate() {
        for b in bits(m).filter(|&b| b > a) {
            let own: Mask = 1 << a | 1 << b;
            if !all.iter().any(|m| m & own == own) {
                all.push(own);
            }
        }
    }
    let cells = |m: Mask| bits(m).map(|v| v as u32).collect();
    all.into_iter().map(cells).collect()
}

/// Which groups play the same part, if one of them is singled out. Also gives
/// a number for how all of it looks.
fn roles(n: usize, sets: &[Vec<u32>], own: &[u64], lead: Option<usize>) -> (Vec<usize>, u64) {
    let mut cell = vec![0u64; n];
    let mut set: Vec<u64> = (own.iter().enumerate())
        .map(|(k, &c)| mix(c, u64::from(Some(k) == lead)))
        .collect();
    let mut count = 0;
    loop {
        let mut met = vec![0u64; n];
        for (s, &c) in sets.iter().zip(&set) {
            for &v in s {
                met[v as usize] = met[v as usize].wrapping_add(mix(c, 1));
            }
        }
        cell.iter_mut().zip(met).for_each(|(c, m)| *c = mix(*c, m));
        for (s, c) in sets.iter().zip(&mut set) {
            let part = |h: u64, &v: &u32| h.wrapping_add(mix(cell[v as usize], 2));
            *c = mix(*c, s.iter().fold(0, part));
        }
        let mut seen = set.clone();
        seen.sort_unstable();
        let look = seen.iter().fold(0, |h, &c| mix(h, c));
        seen.dedup();
        if seen.len() == count {
            let rank = |c: &u64| seen.binary_search(c).unwrap();
            return (set.iter().map(rank).collect(), look);
        }
        count = seen.len();
    }
}

/// A number for how much each group shares with the others and with these.
fn meetings(sets: &[Vec<u32>], more: &[Mask], toil: &mut usize) -> Vec<u64> {
    let mask = |s: &Vec<u32>| s.iter().fold(0, |m: Mask, &v| m | 1 << v);
    let sets: Vec<Mask> = sets.iter().map(mask).collect();
    *toil += 4 * sets.len() * (sets.len() + more.len());
    let part = |s: Mask, with: &[Mask]| {
        let one = |h: u64, m: &Mask| h.wrapping_add(mix(u64::from((s & m).count_ones()), 4));
        with.iter().fold(0, one)
    };
    sets.iter()
        .map(|&s| mix(part(s, &sets), part(s, more)))
        .collect()
}

/// How much each group shares with that one, by rank.
fn shares(sets: &[Vec<u32>], lead: usize) -> Vec<usize> {
    let share = |s: &Vec<u32>| s.iter().filter(|v| sets[lead].contains(v)).count();
    let shares: Vec<usize> = sets.iter().map(share).collect();
    let mut seen = shares.clone();
    seen.sort_unstable();
    seen.dedup();
    let rank = |s: &usize| seen.binary_search(s).unwrap();
    shares.iter().map(rank).collect()
}

/// The parts into which these groups tie the unknowns.
fn tied(n: usize, sets: &[Vec<u32>], keep: impl Fn(usize) -> bool) -> Vec<u32> {
    let mut root: Vec<u32> = (0..n as u32).collect();
    for (_, s) in sets.iter().enumerate().filter(|s| keep(s.0)) {
        s[1..].iter().for_each(|&v| join(&mut root, s[0], v));
    }
    (0..n as u32).map(|v| find(&mut root, v)).collect()
}

/// Put the blocks into a row where few places stay open. It starts at an end,
/// if there is one. Also tells how many are open at most. Places that the same
/// ones have met are as good as one.
fn row(blocks: &[Block]) -> (Vec<usize>, usize) {
    let meets: Vec<Mask> = (blocks.iter())
        .map(|b| b.meets.iter().fold(0, |m, x| m | x))
        .collect();
    let own = |k: usize| ((1 << blocks[k].room.len()) - 1) << blocks[k].from;
    let (mut met, mut done): (Mask, Mask) = (0, 0);
    let (mut row, mut wide) = (vec![], 0);
    while row.len() < blocks.len() {
        let open = (0..blocks.len()).filter(|k| !row.contains(k));
        let next = open.min_by_key(|&k| {
            let after = (met | meets[k]) & !done & !own(k);
            let used = (met & own(k)).count_ones();
            (after.count_ones(), std::cmp::Reverse(used), k)
        });
        let next = next.unwrap();
        met |= meets[next];
        done |= own(next);
        row.push(next);
        let later = (0..blocks.len()).filter(|k| !row.contains(k));
        let mut open: Vec<Mask> = later
            .flat_map(|k| &blocks[k].meets)
            .map(|m| m & done)
            .collect();
        open.sort_unstable();
        open.dedup();
        wide = wide.max(open.iter().filter(|m| **m != 0).count());
    }
    (row, wide)
}

/// The blocks in this order, with their cells in the order of that number.
/// Also tells how many more such orders there are.
fn arranged(
    blocks: &[Block],
    order: &[usize],
    lead: usize,
    toil: &mut usize,
) -> (Vec<Block>, usize) {
    let mut to = vec![0; KIND as usize];
    let mut from = 0;
    let (mut new, mut more) = (vec![], 0);
    for &k in order {
        let (mut b, names, kinds) = blocks[k].sorted(lead, toil);
        more = more.max(kinds);
        for (p, name) in names.into_iter().enumerate() {
            to[b.from + p] = from + name;
        }
        b.from = from;
        from += b.room.len();
        new.push(b);
    }
    for b in &mut new {
        for m in &mut b.meets {
            *m = bits(*m).fold(0, |s, p| s | 1 << to[p]);
        }
    }
    (new, more)
}

impl Block {
    /// The blocks with these roots. None if there is only one, or if a place
    /// can use a label twice.
    fn all(root: &[u32], near: &[Mask], bans: &[Mask]) -> Option<Vec<Self>> {
        let mut roots = root.to_vec();
        roots.sort_unstable();
        roots.dedup();
        if roots.len() < 2 {
            return None;
        }
        let mut blocks: Vec<Self> = vec![];
        let mut seat = vec![(0, None); root.len()];
        let mut from = 0;
        for &r in &roots {
            let own: Vec<u32> = (0..root.len() as u32)
                .filter(|&v| root[v as usize] == r)
                .collect();
            if own.len() > 64 {
                return None;
            }
            let inside = own.iter().fold(0 as Mask, |m, &v| m | 1 << v);
            let mut places: Vec<(Mask, Mask)> = vec![];
            for &v in &own {
                let out = near[v as usize] & !inside;
                if out == 0 {
                    seat[v as usize] = (blocks.len(), None);
                    continue;
                }
                let k = places.iter().position(|q| q.0 == out);
                let k = k.unwrap_or(places.len());
                if k == places.len() {
                    places.push((out, 0));
                }
                if places[k].1 & !near[v as usize] != 0 {
                    return None;
                }
                places[k].1 |= 1 << v;
                seat[v as usize] = (blocks.len(), Some(k as u8));
            }
            if from + places.len() > KIND as usize {
                return None;
            }
            let inner = |m: Mask| {
                let to = own.iter().enumerate();
                to.fold(0u64, |s, (i, &v)| s | ((m >> v) as u64 & 1) << i)
            };
            blocks.push(Self {
                near: own.iter().map(|&v| inner(near[v as usize])).collect(),
                place: own.iter().map(|&v| seat[v as usize].1).collect(),
                bans: bans.iter().map(|&b| inner(b)).collect(),
                room: places.iter().map(|q| q.1.count_ones() as u8).collect(),
                from,
                meets: vec![0; places.len()],
                cells: own,
            });
            from += places.len();
        }
        for v in 0..root.len() {
            let (b, Some(k)) = seat[v] else { continue };
            for u in bits(near[v]).filter(|&u| root[u] != root[v]) {
                let (c, Some(j)) = seat[u] else { continue };
                let bit = blocks[c].from + j as usize;
                blocks[b].meets[k as usize] |= 1 << bit;
            }
        }
        Some(blocks)
    }

    /// The cells in an order that fills one group after the other, and the
    /// places in the order in which they come up then. Groups of one kind can
    /// have to come first. Also tells how many kinds there are, if there are
    /// several. What has been settled tells equal cells apart, so blocks that
    /// look alike get equal orders.
    fn sorted(&self, lead: usize, toil: &mut usize) -> (Self, Vec<usize>, usize) {
        let n = self.cells.len();
        let sets = groups(&self.near.iter().map(|&m| Mask::from(m)).collect::<Vec<_>>());
        let mut rooms = vec![0; self.room.len()];
        for (i, k) in self.place.iter().enumerate() {
            k.iter().for_each(|&k| rooms[k as usize] |= 1 << i);
        }
        let kind = roles(n, &sets, &meetings(&sets, &rooms, toil), None).0;
        let kinds = kind.iter().max().map_or(0, |k| k + 1);
        let mut sizes: Vec<usize> = sets.iter().map(Vec::len).collect();
        let mut of = vec![vec![]; n];
        for (k, s) in sets.iter().enumerate() {
            s.iter().for_each(|&v| of[v as usize].push(k));
        }
        let mut color: Vec<u64> = (0..n)
            .map(|i| {
                let room = self.place[i].map_or(0, |k| self.room[k as usize].into());
                (self.bans.iter()).fold(room, |h, b| mix(h, b >> i & 1))
            })
            .collect();
        let mut order: Vec<usize> = vec![];
        let mut open = !0u64 >> (64 - n);
        let edges: usize = self.near.iter().map(|m| m.count_ones() as usize).sum();
        *toil += n * edges;
        while open != 0 {
            for _ in 0..2 {
                let mut rooms = vec![0u64; self.room.len()];
                for (k, &c) in self.place.iter().zip(&color) {
                    if let Some(k) = k {
                        rooms[*k as usize] = rooms[*k as usize].wrapping_add(mix(c, 3));
                    }
                }
                let part = |s, u| mix(color[u], 1).wrapping_add(s);
                let new = (0..n).map(|i| {
                    let met = bits(self.near[i].into()).fold(0u64, part);
                    let room = self.place[i].map_or(0, |k| rooms[k as usize]);
                    mix(mix(color[i], met), room)
                });
                color = new.collect();
            }
            // The groups with the fewest open cells come first.
            let key = |&i: &usize| {
                let mut few: Vec<usize> = of[i].iter().map(|&k| sizes[k]).collect();
                few.sort_unstable();
                few.push(usize::MAX);
                let first = of[i].iter().filter(|&&k| kind[k] + 1 == lead);
                let first = first.map(|&k| sizes[k]).min();
                (first.unwrap_or(usize::MAX), few, color[i], i)
            };
            let i = bits(open.into()).min_by_key(key).unwrap();
            of[i].iter().for_each(|&k| sizes[k] -= 1);
            color[i] = mix(order.len() as u64, 2);
            open &= !(1 << i);
            order.push(i);
        }
        let mut names = vec![usize::MAX; self.room.len()];
        let mut count = 0;
        for k in order.iter().filter_map(|&i| self.place[i]) {
            let name = &mut names[k as usize];
            if *name == usize::MAX {
                *name = count;
                count += 1;
            }
        }
        let inner = |m: u64| {
            let to = order.iter().enumerate();
            to.fold(0u64, |s, (new, &i)| s | (m >> i & 1) << new)
        };
        let mut new = self.clone();
        for (i, &old) in order.iter().enumerate() {
            new.cells[i] = self.cells[old];
            new.near[i] = inner(self.near[old]);
            new.place[i] = self.place[old].map(|k| names[k as usize] as u8);
        }
        new.bans = self.bans.iter().map(|&b| inner(b)).collect();
        for (k, &name) in names.iter().enumerate() {
            new.room[name] = self.room[k];
            new.meets[name] = self.meets[k];
        }
        (new, names, if kinds > 1 { kinds } else { 0 })
    }

    /// What one label can do here, and how many cells it can have taken at
    /// most. None if that is too much.
    fn walk(&self, labels: usize, toil: &mut usize) -> Option<(Walk, Vec<Vec<i64>>)> {
        let mut now: Vec<(u64, Mask)> = (self.bans.iter().zip(0..))
            .map(|(&b, k)| (b, k << KIND))
            .collect();
        let mut most = vec![vec![0; now.len()]];
        let mut steps = vec![];
        for (x, &near) in self.near.iter().enumerate() {
            let later = !0u64 << x << 1;
            let used = self.place[x].map_or(0, |k| 1 << k);
            let mut ids: Map<(u64, Mask), u16> = Map::default();
            let (mut next, mut more) = (vec![], vec![]);
            let mut step = vec![];
            for (&(ban, met), &old) in now.iter().zip(&most[x]) {
                let mut go = |state: (u64, Mask), own: i64| {
                    let id = *ids.entry(state).or_insert(next.len() as u16);
                    if id as usize == next.len() {
                        next.push(state);
                        more.push(own);
                    }
                    more[id as usize] = own.max(more[id as usize]);
                    id
                };
                let take = match ban >> x & 1 {
                    0 => go(((ban | near) & later, met | used), old + 1),
                    _ => NO,
                };
                step.push([take, go((ban & later, met), old)]);
            }
            *toil += 16 * step.len();
            if next.len() > STATES.min(1 << (128 / labels).min(16)) {
                return None;
            }
            steps.push(step);
            most.push(more);
            now = next;
        }
        let sets = now.into_iter().map(|s| s.1).collect();
        Some((Walk { steps, sets }, most))
    }

    /// A number for how it looks and what it meets. Two cuts of equal looks
    /// leave the same work.
    fn look(&self, h: u64) -> u64 {
        let h = self.near.iter().fold(h, |h, &m| mix(h, m));
        let h = (self.place.iter()).fold(h, |h, p| mix(h, p.map_or(0, |p| 1 + u64::from(p))));
        let two = |h, m: &Mask| mix(mix(h, *m as u64), (*m >> 64) as u64);
        let h = self.meets.iter().fold(h, two);
        self.bans.iter().fold(h, |h, &m| mix(h, m))
    }

    /// The same block but for the names of its unknowns.
    pub(super) fn like(&self, other: &Self) -> bool {
        self.near == other.near
            && self.place == other.place
            && self.bans == other.bans
            && self.room == other.room
    }
}
