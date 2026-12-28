//! Count choices once if declared changes turn them into each other.
//! `alike (a,b)(c,d), (e=0,e=1)` declares two changes: one swaps a with b and
//! c with d, one swaps the two values of e. All that they generate counts.
//! The number of classes is the average number of choices that a change
//! leaves as they are.
use super::{space, Domain, LIMIT, SYNTAX};
use crate::{
    goal::{parts::Question, ResourceUsage},
    Nat, Result,
};
use num_traits::{One, Zero};
use std::collections::{BTreeMap, HashMap};

/// Where each value of each unknown goes. Values are numbered through.
type Change = Vec<u32>;

#[derive(Default)]
pub(super) struct Alike {
    /// The number of the first value of each unknown.
    base: Vec<u32>,
    changes: Vec<Change>,
}

const EXHAUSTED: &str = "budget exhausted";

/// First `a`, then `b`.
fn then(a: &Change, b: &Change) -> Change {
    a.iter().map(|&i| b[i as usize]).collect()
}
fn plain(a: &Change) -> bool {
    a.iter().enumerate().all(|(i, &j)| i == j as usize)
}

impl Alike {
    pub(super) fn is_empty(&self) -> bool {
        self.changes.is_empty()
    }

    pub(super) fn read(s: &str, names: &[String], domains: &[Domain]) -> Result<Self> {
        let mut base = vec![0];
        let mut lists = vec![];
        for d in domains {
            let Domain::Finite(xs) = d else {
                return Err("alike needs lists of at most 4096 values".into());
            };
            base.push(base.last().unwrap() + xs.len() as u32);
            lists.push(xs);
        }
        let at: HashMap<&str, usize> = names.iter().map(|n| n.as_str()).zip(0..).collect();
        let find = |s: &str| at.get(s.trim()).copied().ok_or(SYNTAX);
        let all = *base.last().unwrap();
        let mut changes = vec![];
        for text in space::parts(s, ',')? {
            let mut change: Vec<Option<u32>> = vec![None; all as usize];
            let mut put = |from: u32, to: u32| match change[from as usize].replace(to) {
                Some(_) => Err("a change can move a value only once".to_string()),
                None => Ok(()),
            };
            let mut rest = text.trim();
            while !rest.is_empty() {
                let (cycle, after) = (rest.strip_prefix('('))
                    .and_then(|r| r.split_once(')'))
                    .ok_or(SYNTAX)?;
                rest = after.trim_start();
                let items: Vec<&str> = cycle.split(',').collect();
                for (item, next) in items.iter().zip(items.iter().cycle().skip(1)) {
                    match (item.split_once('='), next.split_once('=')) {
                        (None, None) => {
                            let (a, b) = (find(item)?, find(next)?);
                            if lists[a] != lists[b] {
                                return Err("a change needs unknowns with the same values".into());
                            }
                            for p in 0..lists[a].len() as u32 {
                                put(base[a] + p, base[b] + p)?;
                            }
                        }
                        (Some(a), Some(b)) => {
                            let event = |(id, x): (&str, &str)| -> Result<u32> {
                                let v = find(id)?;
                                let x: i64 = x.trim().parse().map_err(|_| SYNTAX)?;
                                let mut places =
                                    (lists[v].iter()).zip(0u32..).filter(|y| *y.0 == x);
                                match (places.next(), places.next()) {
                                    (Some((_, p)), None) => Ok(base[v] + p),
                                    _ => {
                                        Err("a change needs a value that its unknown has once"
                                            .into())
                                    }
                                }
                            };
                            put(event(a)?, event(b)?)?;
                        }
                        _ => return Err(SYNTAX.into()),
                    }
                }
            }
            let change: Change = (change.iter().zip(0..))
                .map(|(to, i)| to.unwrap_or(i))
                .collect();
            let mut seen = vec![false; change.len()];
            if (change.iter()).any(|&j| std::mem::replace(&mut seen[j as usize], true)) {
                return Err("a change has to be reversible".into());
            }
            let all = Self {
                base: base.clone(),
                changes: vec![],
            };
            if (0..lists.len()).any(|v| all.unknown(&change, v).is_none()) {
                return Err("a change has to turn unknowns into unknowns".into());
            }
            if !plain(&change) {
                changes.push(change);
            }
            if changes.len() > 4096 {
                return Err(LIMIT.into());
            }
        }
        Ok(Self { base, changes })
    }

    /// For each change and each old unknown: the one that takes over its values,
    /// and the place there of each of its values.
    pub(super) fn moves(&self) -> Vec<Vec<(usize, Vec<usize>)>> {
        let all = 0..self.base.len() - 1;
        let to = |change: &Change, v: usize| {
            let u = self.unknown(change, v).unwrap_or(v);
            let at = (self.base[v]..self.base[v + 1]).map(|i| change[i as usize] - self.base[u]);
            (u, at.map(|p| p as usize).collect())
        };
        let changes = self.changes.iter();
        changes
            .map(|c| all.clone().map(|v| to(c, v)).collect())
            .collect()
    }

    fn size(&self, v: usize) -> u32 {
        self.base[v + 1] - self.base[v]
    }
    /// The unknown that takes over all values of this one.
    fn unknown(&self, change: &Change, v: usize) -> Option<usize> {
        let of = |j: u32| self.base.partition_point(|&b| b <= j) - 1;
        let mut to = (self.base[v]..self.base[v + 1]).map(|i| of(change[i as usize]));
        let u = to.next()?;
        (to.all(|w| w == u) && self.size(u) == self.size(v)).then_some(u)
    }

    /// `seats` has the numbers of the values that are left for each unknown.
    pub(super) fn count(
        &self,
        q: &Question,
        seats: &[Vec<i64>],
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Nat>> {
        for change in &self.changes {
            match self.keeps(change, q, seats, left, usage)? {
                Ok(true) => {}
                Ok(false) => return Some(Err("a declared change breaks a condition".into())),
                Err(e) => return Some(Err(e)),
            }
        }
        let classes = match classes(&self.changes, left, usage) {
            Ok(classes) => classes,
            Err(e) => return Some(Err(e)),
        };
        let (mut total, mut order) = (Nat::zero(), Nat::one());
        for block in &classes {
            order *= block.iter().map(|c| &c.1).sum::<Nat>();
        }
        let mut at = vec![0; classes.len()];
        loop {
            let mut change: Change = (0..*self.base.last().unwrap()).collect();
            let mut weight = Nat::one();
            for (block, &i) in classes.iter().zip(&at) {
                change = then(&change, &block[i].0);
                weight *= &block[i].1;
            }
            match self.fixed(&change, q, seats).map(|q| q.count(left, usage)) {
                None => {}
                Some(None) => return None,
                Some(Some(Ok(n))) => total += n * weight,
                Some(Some(Err(e))) => return Some(Err(e)),
            }
            let Some(i) = (0..at.len()).find(|&i| at[i] + 1 < classes[i].len()) else {
                break;
            };
            at[i] += 1;
            at[..i].fill(0);
        }
        let (n, rest) = num_integer::Integer::div_rem(&total, &order);
        Some(if rest.is_zero() {
            Ok(n)
        } else {
            Err("the declared changes do not fit the question".into())
        })
    }

    /// The choices that a change leaves as they are. None: there is none.
    fn fixed(&self, change: &Change, q: &Question, seats: &[Vec<i64>]) -> Option<Question> {
        let n = seats.len();
        let mut reads: Vec<Option<(u32, Vec<u32>)>> = vec![None; n];
        let mut sizes = vec![];
        for v in 0..n {
            if reads[v].is_some() {
                continue;
            }
            let mut ring = vec![v];
            loop {
                let u = self.unknown(change, *ring.last()?)?;
                if u == v {
                    break;
                }
                ring.push(u);
            }
            let mut lists: Vec<Vec<u32>> = vec![vec![]; ring.len()];
            'value: for &s in &seats[v] {
                let mut s = s as u32;
                let start = s;
                let mut places = Vec::with_capacity(ring.len());
                for &u in &ring {
                    let Ok(p) = seats[u].binary_search(&s.into()) else {
                        continue 'value;
                    };
                    places.push(p as u32);
                    let to = change[(self.base[u] + s) as usize];
                    s = to - self.base[self.unknown(change, u)?];
                }
                if s == start {
                    lists.iter_mut().zip(places).for_each(|(l, p)| l.push(p));
                }
            }
            if lists[0].is_empty() {
                return None;
            }
            sizes.push(lists[0].len());
            for (&u, list) in ring.iter().zip(lists) {
                reads[u] = Some((sizes.len() as u32 - 1, list));
            }
        }
        let mut reads: Vec<(u32, Vec<u32>)> = reads.into_iter().flatten().collect();
        // What only follows from other unknowns stays an unknown of its own.
        for &size in &q.sizes[n..] {
            sizes.push(size);
            reads.push((sizes.len() as u32 - 1, (0..size as u32).collect()));
        }
        Some(q.onto(sizes, &reads))
    }

    /// Does the change turn each allowed choice into an allowed one?
    fn keeps(
        &self,
        change: &Change,
        q: &Question,
        seats: &[Vec<i64>],
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<bool>> {
        let n = seats.len();
        let mut same = vec![(0, vec![]); n];
        let mut moved = same.clone();
        let mut sizes = vec![];
        let mut whole = true;
        for v in 0..n {
            let u = self.unknown(change, v)?;
            let (mut here, mut there) = (vec![], vec![]);
            for (p, &s) in seats[v].iter().enumerate() {
                let to = change[self.base[v] as usize + s as usize] - self.base[u];
                if let Ok(r) = seats[u].binary_search(&to.into()) {
                    here.push(p as u32);
                    there.push(r as u32);
                }
            }
            whole &= here.len() == seats[v].len();
            sizes.push(here.len());
            same[v] = (v as u32, here);
            moved[u] = (v as u32, there);
        }
        if sizes.contains(&0) {
            return Some(Ok(false));
        }
        // What follows from the unknowns differs after the change.
        for reads in [&mut same, &mut moved] {
            for &size in &q.sizes[n..] {
                reads.push((sizes.len() as u32, (0..size as u32).collect()));
                sizes.push(size);
            }
        }
        let (same, mut moved) = (q.onto(sizes.clone(), &same), q.onto(sizes, &moved));
        let mut names = HashMap::new();
        if whole && q.helpers == 0 {
            let spelled = [&same, &moved].map(|q| q.spelled(&mut names));
            if let [Some(a), Some(b)] = spelled {
                if a == b {
                    return Some(Ok(true));
                }
            }
        }
        // The conditions look different, but might allow the same choices.
        moved.join(same);
        let all = match q.count(left, usage)? {
            Ok(n) => n,
            Err(e) => return Some(Err(e)),
        };
        Some(moved.count(left, usage)?.map(|n| n == all))
    }
}

/// Changes that can be turned into each other by changes, one of each kind
/// with the number of its kind.
type Kinds = Vec<(Change, Nat)>;

/// Blocks of changes that do not disturb each other. Everything the changes
/// generate is one change of each block.
fn classes(changes: &[Change], left: &mut usize, usage: &mut ResourceUsage) -> Result<Vec<Kinds>> {
    let n = changes.len();
    let mut near = vec![vec![]; n];
    for i in 0..n {
        for j in 0..i {
            let (a, b) = (&changes[i], &changes[j]);
            if (0..a.len()).any(|p| b[a[p] as usize] != a[b[p] as usize]) {
                near[i].push(j);
                near[j].push(i);
            }
        }
    }
    let mut done = vec![false; n];
    let mut out = vec![];
    for s in 0..n {
        if done[s] {
            continue;
        }
        done[s] = true;
        let mut block = vec![s];
        let mut i = 0;
        while i < block.len() {
            for &j in &near[block[i]] {
                if !std::mem::replace(&mut done[j], true) {
                    block.push(j);
                }
            }
            i += 1;
        }
        out.push(match chain(changes, &near, &block) {
            Some(chain) => arrangements(&chain),
            None => {
                let block: Vec<&Change> = block.iter().map(|&i| &changes[i]).collect();
                generated(&block, left, usage)?
            }
        });
    }
    Ok(out)
}

/// Swaps of neighbours in a row generate all arrangements of the row. That
/// is so for every list of changes with the same relations: each undoes
/// itself, neighbours have a product of order three, others commute.
fn chain<'a>(
    changes: &'a [Change],
    near: &[Vec<usize>],
    block: &[usize],
) -> Option<Vec<&'a Change>> {
    let swaps = block
        .iter()
        .all(|&i| plain(&then(&changes[i], &changes[i])));
    let ends: Vec<usize> = (block.iter().copied())
        .filter(|&i| near[i].len() < 2)
        .collect();
    if !swaps || block.len() > 40 || block.iter().any(|&i| near[i].len() > 2) || ends.is_empty() {
        return None;
    }
    let mut row = vec![ends[0]];
    while let Some(&next) = near[*row.last()?].iter().find(|j| !row.contains(j)) {
        let (a, b) = (&changes[*row.last()?], &changes[next]);
        let ab = then(a, b);
        if !plain(&then(&ab, &then(&ab, &ab))) {
            return None;
        }
        row.push(next);
    }
    (row.len() == block.len()).then(|| row.iter().map(|&i| &changes[i]).collect())
}

/// Arrangements of a row are alike if their cycles have the same lengths.
fn arrangements(swaps: &[&Change]) -> Kinds {
    let n = swaps.len() + 1;
    let mut out = vec![];
    let mut lengths = vec![n];
    let all: Nat = (1..=n).map(Nat::from).product();
    loop {
        let mut change: Change = (0..swaps[0].len() as u32).collect();
        let mut at = 0;
        let mut same: BTreeMap<usize, usize> = BTreeMap::new();
        for &k in &lengths {
            for swap in &swaps[at..at + k - 1] {
                change = then(&change, swap);
            }
            at += k;
            *same.entry(k).or_default() += 1;
        }
        let mut ways = Nat::one();
        for (&k, &m) in &same {
            ways *= Nat::from(k).pow(m as u32) * (1..=m).map(Nat::from).product::<Nat>();
        }
        out.push((change, &all / ways));
        // The next way to write n as a sum of falling lengths.
        let mut rest = 0;
        while lengths.last() == Some(&1) {
            lengths.pop();
            rest += 1;
        }
        let Some(k) = lengths.pop() else {
            return out;
        };
        rest += k;
        while rest > 0 {
            let part = rest.min(k - 1);
            lengths.push(part);
            rest -= part;
        }
    }
}

/// List everything that the changes generate and sort it into kinds.
fn generated(changes: &[&Change], left: &mut usize, usage: &mut ResourceUsage) -> Result<Kinds> {
    let n = changes[0].len();
    // Only values that move need a place in the list.
    let moved: Vec<u32> = (0..n as u32)
        .filter(|&i| changes.iter().any(|c| c[i as usize] != i))
        .collect();
    let mut place = vec![0u32; n];
    for (p, &i) in moved.iter().enumerate() {
        place[i as usize] = p as u32;
    }
    let short: Vec<Change> = (changes.iter())
        .map(|c| {
            moved
                .iter()
                .map(|&i| place[c[i as usize] as usize])
                .collect()
        })
        .collect();
    let back: Vec<Change> = short
        .iter()
        .map(|c| {
            let mut back = vec![0; c.len()];
            c.iter().zip(0..).for_each(|(&j, i)| back[j as usize] = i);
            back
        })
        .collect();
    let mut all: Vec<std::rc::Rc<Change>> =
        vec![(0..moved.len() as u32).collect::<Vec<_>>().into()];
    let mut at = HashMap::from([(all[0].clone(), 0usize)]);
    let mut i = 0;
    while i < all.len() {
        *left = left.checked_sub(changes.len()).ok_or(EXHAUSTED)?;
        for c in &short {
            let new = std::rc::Rc::new(then(&all[i], c));
            if !at.contains_key(&new) {
                usage.table((all.len() + 1) * (4 * moved.len() + 96))?;
                at.insert(new.clone(), all.len());
                all.push(new);
            }
        }
        i += 1;
    }
    let mut root: Vec<usize> = (0..all.len()).collect();
    fn top(root: &mut [usize], mut i: usize) -> usize {
        while root[i] != i {
            root[i] = root[root[i]];
            i = root[i];
        }
        i
    }
    for i in 0..all.len() {
        for (c, back) in short.iter().zip(&back) {
            let j = at[&then(&then(back, &all[i]), c)];
            let (a, b) = (top(&mut root, i), top(&mut root, j));
            root[a.max(b)] = a.min(b);
        }
    }
    let mut sizes: BTreeMap<usize, usize> = BTreeMap::new();
    for i in 0..all.len() {
        *sizes.entry(top(&mut root, i)).or_default() += 1;
    }
    Ok(sizes
        .into_iter()
        .map(|(i, size)| {
            let mut change: Change = (0..n as u32).collect();
            for (p, &i) in all[i].iter().zip(&moved) {
                change[i as usize] = moved[*p as usize];
            }
            (change, size.into())
        })
        .collect())
}
