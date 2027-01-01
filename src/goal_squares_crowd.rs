//! Questions about many elements that are alike, such as points with numbers
//! attached. A sum over all pairs is the number of pairs times the average of
//! one term, so a typical pair carries the whole question. Its rows hold for
//! every pair. Rows that tie many elements together hold on average, and so do
//! the tables of zonal polynomials: over all points they are positive
//! semidefinite.
use super::{
    ideal::Ideal,
    polynomial::{Monomial, Poly, Term},
    search::{Block, Relaxation, Table},
    spend,
    wide::{pair, Wide},
    Statement, WIDTH,
};
use crate::{Rational as Q, Result};
use num_traits::{One, Signed, Zero};
use std::{
    collections::{hash_map::DefaultHasher, BTreeMap, BTreeSet, HashMap, HashSet},
    hash::{Hash, Hasher},
};

/// Elements that can change places. The first two stand for all.
#[derive(Clone, Debug)]
pub(super) struct Kind {
    pub size: usize,
    /// The numbers of the first and of the second element.
    pub own: [Vec<usize>; 2],
    /// Their squared lengths, if they are points.
    pub norm: [Option<Poly>; 2],
}

/// A row over many elements, as a sum of terms with one or two of them.
#[derive(Clone, Debug, Default)]
pub(super) struct Mean {
    pub equal: bool,
    /// The row holds for every single element of this kind: its own part and
    /// the sum of the parts that it has with all others.
    pub each: Option<usize>,
    pub constant: Poly,
    /// By kind, in the numbers of its first element.
    pub single: Vec<Poly>,
    pub double: BTreeMap<(usize, usize), Poly>,
}

impl Mean {
    /// The number of its terms.
    pub fn size(&self) -> usize {
        let parts = self.single.iter().chain(self.double.values());
        self.constant.0.len() + parts.map(|p| p.0.len()).sum::<usize>()
    }
}

/// The rows of the question in dot products, to check a point.
pub(super) struct Whole {
    pub s: Statement<Wide>,
    pub points: Option<super::wide::Points>,
    rows: Option<Statement<Wide>>,
    /// Whether rows that are strict were read as not strict.
    pub relaxed: bool,
    /// Kind and place of every element, and its numbers.
    pub place: Vec<(usize, usize)>,
    pub numbers: Vec<Vec<usize>>,
    pub shared: HashMap<(usize, usize), Vec<usize>>,
}

pub(super) struct Crowd {
    pub dimension: usize,
    pub kinds: Vec<Kind>,
    /// The typical pairs. Unknowns of all elements come first.
    pub s: Statement,
    pub globals: Vec<usize>,
    /// Dot product and numbers of the first two elements of two kinds.
    pub dots: BTreeMap<(usize, usize), (Option<usize>, Vec<usize>)>,
    pub means: Vec<Mean>,
    /// Only if the question writes out all elements.
    pub whole: Option<Whole>,
}

/// Where an unknown belongs: to no element, to one or to a pair.
type Home = Vec<usize>;

fn hash(x: &impl Hash) -> u64 {
    let mut h = DefaultHasher::new();
    x.hash(&mut h);
    h.finish()
}

impl Statement<Wide> {
    /// Unknowns that only sums over everything hold together.
    fn parts(&self) -> Vec<Vec<usize>> {
        let mut up: Vec<usize> = (0..self.names.len()).collect();
        fn root(up: &[usize], mut i: usize) -> usize {
            while up[i] != i {
                i = up[i];
            }
            i
        }
        let tie = |up: &mut Vec<usize>, list: &mut dyn Iterator<Item = usize>| {
            let mut first = None;
            for i in list {
                let i = root(up, i);
                let f = root(up, *first.get_or_insert(i));
                up[i.max(f)] = i.min(f);
            }
        };
        let terms = |p: &Wide| p.0.keys().cloned().collect::<Vec<_>>();
        for p in self.all() {
            terms(p)
                .iter()
                .for_each(|m| tie(&mut up, &mut m.iter().map(|x| x.0)));
        }
        loop {
            let count = |up: &[usize], u: BTreeSet<usize>| {
                u.into_iter()
                    .map(|i| root(up, i))
                    .collect::<BTreeSet<_>>()
                    .len()
            };
            let live: BTreeSet<usize> = self.all().flat_map(|p| p.uses()).collect();
            let all = count(&up, live);
            // A sum over a few parts makes them one part.
            let open = (self.equal.iter().chain(&self.least).chain(&self.apart))
                .find(|p| (2..all.max(3)).contains(&count(&up, p.uses())));
            let Some(p) = open else { break };
            tie(&mut up, &mut p.uses().into_iter());
        }
        let mut out: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for i in self.all().flat_map(|p| p.uses()).collect::<BTreeSet<_>>() {
            out.entry(root(&up, i)).or_default().push(i);
        }
        out.into_values().collect()
    }
}

impl Crowd {
    /// Hold examples to the rows as they were, strict where `strict` says,
    /// after the rows were read as not strict. False without such rows.
    pub fn strict(&mut self, strict: Vec<bool>) -> bool {
        let Some(w) = self.whole.as_mut() else {
            return false;
        };
        match &mut w.rows {
            Some(rows) if rows.strict.len() == strict.len() => {
                rows.strict = strict;
                w.relaxed = true;
                true
            }
            _ => false,
        }
    }

    /// Find the elements of a question. None if they are not alike.
    pub fn read(s: Statement<Wide>, left: &mut usize) -> Result<Option<Self>> {
        let base = s.names.len();
        let points = s.points(left)?;
        let mut whole = true;
        let mut rows = Statement::<Wide> {
            names: s.names.clone(),
            ..Statement::default()
        };
        let mut home: HashMap<usize, Home> = HashMap::new();
        let count;
        if let Some(points) = &points {
            count = points.0.len();
            for (p, strict) in s.least.iter().zip(&s.strict) {
                match s.dots(p, points, left)? {
                    Some(p) => (rows.least.push(p), rows.strict.push(*strict)).0,
                    None => whole = false,
                }
            }
            for (from, to) in [(&s.equal, &mut rows.equal), (&s.apart, &mut rows.apart)] {
                for p in from {
                    match s.dots(p, points, left)? {
                        Some(p) => to.push(p),
                        None => whole = false,
                    }
                }
            }
            let Some(p) = s.dots(&s.objective, points, left)? else {
                return Ok(None);
            };
            rows.objective = p;
            for j in 0..count {
                (0..=j).for_each(|i| {
                    drop(home.insert(base + pair(i, j), if i == j { vec![i] } else { vec![i, j] }))
                });
            }
            rows.settle(&mut home, count);
        } else {
            rows = s.clone();
            let parts = rows.parts();
            count = parts.len();
            for (i, p) in parts.iter().enumerate() {
                p.iter().for_each(|x| drop(home.insert(*x, vec![i])));
            }
        }
        if count < 3 || home.values().any(|h| h.len() > 2) {
            return Ok(None);
        }
        spend(left, count * count)?;
        let (colours, tints) = rows.colours(&home, count, left)?;
        let mut order: Vec<u64> = vec![];
        let mut members: Vec<Vec<usize>> = vec![];
        for (i, c) in colours.iter().enumerate() {
            match order.iter().position(|o| o == c) {
                Some(k) => members[k].push(i),
                None => (order.push(*c), members.push(vec![i])).0,
            }
        }
        let mut numbers: Vec<Vec<usize>> = vec![vec![]; count];
        let mut shared: HashMap<(usize, usize), Vec<usize>> = HashMap::new();
        let mut globals = vec![];
        let mut known: Vec<_> = home.iter().filter(|x| *x.0 < base).collect();
        known.sort_by_key(|x| (tints[x.0], *x.0));
        for (x, h) in known {
            match h[..] {
                [] => globals.push(*x),
                [i] => numbers[i].push(*x),
                _ => shared.entry((h[0], h[1])).or_default().push(*x),
            }
        }
        let whole = Whole {
            s,
            points,
            rows: whole.then(|| rows.clone()),
            relaxed: false,
            place: (0..count)
                .map(|i| {
                    let k = members.iter().position(|m| m.contains(&i)).unwrap();
                    (k, members[k].iter().position(|j| *j == i).unwrap())
                })
                .collect(),
            numbers,
            shared,
        };
        whole.typical(&rows, &home, &members, globals, left)
    }
}

impl Wide {
    /// The same row for every way to scale it and for every order of its
    /// unknowns. Only an equation may change sign, and the objective stays.
    fn levelled(&self, tag: u8) -> Self {
        let size: Q = self.0.values().map(Q::abs).sum();
        if tag > 3 || size.is_zero() {
            return self.clone();
        }
        let turned = matches!(tag, 0 | 3) && self.0.values().sum::<Q>().is_negative();
        let by = if turned { -size.recip() } else { size.recip() };
        Self(self.0.iter().map(|(m, v)| (m.clone(), v * &by)).collect())
    }
}

impl Statement<Wide> {
    /// Find the elements that each number belongs to: those that all of its
    /// rows share. In a long sum every term counts as a row.
    fn settle(&self, home: &mut HashMap<usize, Home>, count: usize) {
        let elements = |home: &HashMap<usize, Home>, m: &mut dyn Iterator<Item = usize>| {
            m.filter_map(|i| home.get(&i))
                .flatten()
                .copied()
                .collect::<BTreeSet<usize>>()
        };
        for _ in 0..2 {
            let mut found: HashMap<usize, BTreeSet<usize>> = HashMap::new();
            let mut note = |own: BTreeSet<usize>, m: &mut dyn Iterator<Item = usize>| {
                for i in m.filter(|i| !home.contains_key(i) && !own.is_empty()) {
                    let to = found.entry(i).or_insert_with(|| own.clone());
                    to.retain(|e| own.contains(e));
                }
            };
            for p in self.all() {
                let own = elements(home, &mut p.uses().into_iter());
                if own.len() < 3 && !std::ptr::eq(p, &self.objective) {
                    note(own, &mut p.uses().into_iter());
                } else {
                    for m in p.0.keys() {
                        note(
                            elements(home, &mut m.iter().map(|x| x.0)),
                            &mut m.iter().map(|x| x.0),
                        );
                    }
                }
            }
            home.extend(
                found
                    .into_iter()
                    .map(|(i, e)| (i, e.into_iter().collect::<Home>())),
            );
        }
        debug_assert!(count > 0);
        for i in self.all().flat_map(|p| p.uses()).collect::<BTreeSet<_>>() {
            home.entry(i).or_default();
        }
    }

    /// Tell elements and numbers apart by the rows in which they occur.
    fn colours(
        &self,
        home: &HashMap<usize, Home>,
        count: usize,
        left: &mut usize,
    ) -> Result<(Vec<u64>, HashMap<usize, u64>)> {
        // A row with a few elements as a whole, a long one term by term.
        type Item<'a> = (u8, Vec<(&'a Term, &'a Q)>, BTreeSet<usize>);
        let mut items: Vec<Item> = vec![];
        let tag = |k: usize| -> u8 {
            let (e, l) = (self.equal.len(), self.least.len());
            match k {
                k if k < e => 0,
                k if k < e + l => 1 + u8::from(self.strict[k - e]),
                k if k < e + l + self.apart.len() => 3,
                _ => 4,
            }
        };
        let elements = |m: &Term| {
            m.iter()
                .flat_map(|x| home[&x.0].iter().copied())
                .collect::<BTreeSet<_>>()
        };
        let rows: Vec<Wide> = self
            .all()
            .enumerate()
            .map(|(k, p)| p.levelled(tag(k)))
            .collect();
        for (k, p) in rows.iter().enumerate() {
            let own: BTreeSet<usize> = p.0.keys().flat_map(elements).collect();
            if own.len() < 3 && tag(k) < 4 {
                items.push((tag(k), p.0.iter().collect(), own));
            } else {
                items.extend(p.0.iter().map(|(m, c)| (tag(k), vec![(m, c)], elements(m))));
            }
        }
        let mut colours = vec![0u64; count];
        // Unknowns without an element keep their own colour.
        let mut tints: HashMap<usize, u64> = home
            .iter()
            .map(|(i, h)| {
                (
                    *i,
                    if h.is_empty() {
                        3 + *i as u64
                    } else {
                        h.len() as u64
                    },
                )
            })
            .collect();
        let mut seen = 0;
        loop {
            let mut next: Vec<Vec<u64>> = vec![vec![]; count];
            let mut shades: HashMap<usize, Vec<u64>> = HashMap::new();
            for (tag, terms, own) in &items {
                spend(left, terms.len() * (own.len() + 1))?;
                let look = |see: &dyn Fn(usize, usize) -> u64| {
                    let mut all: Vec<(Vec<(u64, u32)>, &Q)> = Vec::with_capacity(terms.len());
                    for (m, c) in terms {
                        let mut m: Vec<_> =
                            m.iter().map(|&(i, k)| (see(i, k as usize), k)).collect();
                        m.sort_unstable();
                        all.push((m, c));
                    }
                    all.sort();
                    hash(&(tag, all))
                };
                let plain = |i: usize, me: Option<usize>| {
                    let mut near: Vec<(bool, u64)> = home[&i]
                        .iter()
                        .map(|e| (Some(*e) == me, colours[*e]))
                        .collect();
                    near.sort_unstable();
                    hash(&(tints[&i], near))
                };
                for e in own {
                    next[*e].push(look(&|i, _| plain(i, Some(*e))));
                }
                let known: BTreeSet<usize> =
                    terms.iter().flat_map(|t| t.0.iter().map(|x| x.0)).collect();
                for x in known
                    .into_iter()
                    .filter(|x| *x < self.names.len() && !home[x].is_empty())
                {
                    let mark = |i: usize, _| if i == x { 1 } else { plain(i, None) };
                    shades.entry(x).or_default().push(look(&mark));
                }
            }
            for (c, mut list) in colours.iter_mut().zip(next) {
                list.sort_unstable();
                *c = hash(&(*c, list));
            }
            for (x, mut list) in shades {
                list.sort_unstable();
                let t = tints.get_mut(&x).unwrap();
                *t = hash(&(*t, list));
            }
            let kinds = colours.iter().collect::<HashSet<_>>().len()
                + tints.values().collect::<HashSet<_>>().len();
            if kinds == seen {
                return Ok((colours, tints));
            }
            seen = kinds;
        }
    }
}

impl Whole {
    fn base(&self) -> usize {
        self.s.names.len()
    }

    /// The unknowns of a pair, in an order that is the same for alike pairs.
    fn known(&self, i: usize, j: Option<usize>) -> Vec<usize> {
        let mut out = self.numbers[i].clone();
        let dots = self.points.is_some();
        out.extend(dots.then(|| self.base() + pair(i, i)));
        if let Some(j) = j {
            out.extend(self.known(j, None));
            out.extend(dots.then(|| self.base() + pair(i, j)));
            out.extend(self.shared.get(&(i.min(j), i.max(j))).into_iter().flatten());
        }
        out
    }

    /// The question for typical pairs, if all pairs of a kind agree.
    fn typical(
        self,
        rows: &Statement<Wide>,
        home: &HashMap<usize, Home>,
        members: &[Vec<usize>],
        globals: Vec<usize>,
        left: &mut usize,
    ) -> Result<Option<Crowd>> {
        let kinds = members.len();
        // The first two elements of each kind, and the unknowns of a pair.
        let second = |a: usize, b: usize| {
            if a == b {
                members[a].get(1)
            } else {
                members[b].first()
            }
        };
        let mut ids: Vec<usize> = globals.clone();
        for m in members {
            for &i in m.iter().take(2) {
                ids.extend(self.known(i, None));
            }
        }
        let pairs: Vec<(usize, usize)> = (0..kinds)
            .flat_map(|b| (0..=b).map(move |a| (a, b)))
            .collect();
        for &(a, b) in &pairs {
            if let Some(&j) = second(a, b) {
                let all = self.known(members[a][0], Some(j));
                ids.extend(all.into_iter().filter(|i| home[i].len() == 2));
            }
        }
        if ids.len() > WIDTH {
            return Ok(None);
        }
        let elements = |p: &mut dyn Iterator<Item = &Term>| -> BTreeSet<usize> {
            p.flatten()
                .flat_map(|x| home[&x.0].iter().copied())
                .collect()
        };
        // The same polynomial for other elements of the same kinds.
        let moved = |p: &Wide, from: &[usize], to: &[usize]| -> Option<Wide> {
            let map: HashMap<usize, usize> = from.iter().copied().zip(to.iter().copied()).collect();
            Some(p.renamed(|i| map.get(&i).copied().unwrap_or(i)))
        };
        let known: HashSet<(u8, Wide)> = (rows.equal.iter().map(|p| (0, p.primitive(true))))
            .chain(
                rows.least
                    .iter()
                    .zip(&rows.strict)
                    .map(|(p, s)| (1 + u8::from(*s), p.primitive(false))),
            )
            .collect();
        // Whether a statement about the first elements holds for all.
        let spread = |own: &BTreeSet<usize>,
                      test: &mut dyn FnMut(&[usize], &[usize]) -> bool|
         -> bool {
            let own: Vec<usize> = own.iter().copied().collect();
            match own[..] {
                [] => true,
                [i] => {
                    let (a, from) = (self.place[i].0, self.known(i, None));
                    members[a]
                        .iter()
                        .all(|j| test(&from, &self.known(*j, None)))
                }
                [i, j] => {
                    let (a, b, from) = (self.place[i].0, self.place[j].0, self.known(i, Some(j)));
                    let all = |k: &usize| {
                        members[b]
                            .iter()
                            .filter(|l| *l != k)
                            .all(|l| test(&from, &self.known(*k, Some(*l))))
                    };
                    members[a].iter().all(all)
                }
                _ => false,
            }
        };
        let first: BTreeSet<usize> = members
            .iter()
            .flat_map(|m| m.iter().take(2))
            .copied()
            .collect();
        let place: HashMap<usize, usize> = ids.iter().enumerate().map(|(k, i)| (*i, k)).collect();
        let narrow = |p: &Wide| -> Option<Poly> {
            let mut out = Poly::default();
            for (m, c) in &p.0 {
                let k: u32 = m.iter().map(|x| x.1).sum();
                let m = m
                    .iter()
                    .map(|(i, k)| Some(Monomial::power(*place.get(i)?, *k)));
                let m = (k <= super::DEGREE).then(|| m.collect::<Option<Vec<_>>>())??;
                out.add(
                    m.into_iter().fold(Monomial::ONE, Monomial::times),
                    c.clone(),
                );
            }
            Some(out)
        };
        let mut s = Statement::default();
        let list = (rows.equal.iter().map(|p| (0, p))).chain(
            rows.least
                .iter()
                .zip(&rows.strict)
                .map(|(p, s)| (1 + u8::from(*s), p)),
        );
        let mut wide = vec![];
        for (tag, p) in list {
            let own = elements(&mut p.0.keys());
            if own.len() > 2 {
                wide.push((tag == 0, p));
                continue;
            }
            if !own.iter().all(|i| first.contains(i)) {
                continue;
            }
            spend(
                left,
                members
                    .iter()
                    .map(Vec::len)
                    .sum::<usize>()
                    .pow(own.len() as u32)
                    * p.0.len(),
            )?;
            let mut test = |from: &[usize], to: &[usize]| {
                from.len() == to.len()
                    && moved(p, from, to)
                        .is_some_and(|q| known.contains(&(tag, q.primitive(tag == 0))))
            };
            if !spread(&own, &mut test) {
                continue;
            }
            let Some(p) = narrow(p) else { continue };
            match tag {
                0 => s.equal.push(p),
                _ => (s.least.push(p), s.strict.push(tag == 2)).0,
            }
        }
        // A sum over all elements by the elements in each term.
        let split = |p: &Wide, left: &mut usize| -> Result<Option<Mean>> {
            let mut parts: HashMap<Vec<usize>, Wide> = HashMap::new();
            for (m, c) in &p.0 {
                let own: Vec<usize> = elements(&mut [m].into_iter()).into_iter().collect();
                parts.entry(own).or_default().add(m.clone(), c.clone());
            }
            if parts.keys().any(|k| k.len() > 2) {
                return Ok(None);
            }
            spend(
                left,
                4 * self.place.len() * self.place.len() + 4 * p.0.len(),
            )?;
            let empty = Wide::default();
            let part = |mut k: Vec<usize>| {
                k.sort_unstable();
                parts.get(&k).unwrap_or(&empty)
            };
            let mut out = Mean::default();
            let Some(c) = narrow(part(vec![])) else {
                return Ok(None);
            };
            out.constant = c;
            for m in members {
                let (own, from) = (part(vec![m[0]]), self.known(m[0], None));
                let same = |i: &usize| {
                    moved(own, &from, &self.known(*i, None)).as_ref() == Some(part(vec![*i]))
                };
                let Some(p) = narrow(own).filter(|_| m.iter().all(same)) else {
                    return Ok(None);
                };
                out.single.push(p);
            }
            for &(a, b) in &pairs {
                let Some(&j) = second(a, b) else { continue };
                let (own, from) = (
                    part(vec![members[a][0], j]),
                    self.known(members[a][0], Some(j)),
                );
                let same = |(i, j): (usize, usize)| {
                    moved(own, &from, &self.known(i, Some(j))).as_ref() == Some(part(vec![i, j]))
                };
                let mut all = members[a]
                    .iter()
                    .flat_map(|i| members[b].iter().map(move |j| (*i, *j)));
                let Some(p) = narrow(own).filter(|_| all.all(|(i, j)| i == j || same((i, j))))
                else {
                    return Ok(None);
                };
                if !p.is_zero() {
                    out.double.insert((a, b), p);
                }
            }
            Ok(Some(out))
        };
        let mut means = vec![];
        for (equal, p) in wide {
            if let Some(m) = split(p, left)? {
                means.push(Mean { equal, ..m });
            }
        }
        let Some(objective) = split(&rows.objective, left)? else {
            return Ok(None);
        };
        // Names for typical lengths and dot products.
        let title = |i: usize| {
            self.points
                .as_ref()
                .map_or(String::new(), |p| self.s.names[p.0[i][0]].clone())
        };
        for i in &ids {
            s.names.push(match home[i][..] {
                _ if *i < self.base() => self.s.names[*i].clone(),
                [i] => format!("norm2({})", title(i)),
                [i, j] => format!("dot({},{})", title(i), title(j)),
                _ => return Ok(None),
            });
        }
        let at = |i: usize| place[&i];
        let kinds: Vec<Kind> = (members.iter())
            .map(|m| {
                let own = |k: usize| {
                    m.get(k).map_or(vec![], |i| {
                        self.numbers[*i].iter().map(|x| at(*x)).collect()
                    })
                };
                let norm = |k: usize| {
                    let i = m.get(k).filter(|_| self.points.is_some())?;
                    Some(Poly::unknown(at(self.base() + pair(*i, *i))))
                };
                Kind {
                    size: m.len(),
                    own: [own(0), own(1)],
                    norm: [norm(0), norm(1)],
                }
            })
            .collect();
        let mut dots = BTreeMap::new();
        for &(a, b) in &pairs {
            if let Some(&j) = second(a, b) {
                let all = self.known(members[a][0], Some(j));
                let mut own: Vec<usize> = all.into_iter().filter(|i| home[i].len() == 2).collect();
                let dot = self.points.is_some().then(|| at(own.remove(0)));
                dots.insert((a, b), (dot, own.into_iter().map(at).collect()));
            }
        }
        let mut out = Crowd {
            dimension: self.points.as_ref().map_or(0, |p| p.0[0].len()),
            kinds,
            s,
            globals: (0..globals.len()).collect(),
            dots,
            means,
            whole: Some(self),
        };
        out.s.objective = out.total(&objective);
        // Rows with unknowns that no typical pair holds together say nothing.
        let cliques = out.cliques();
        let inside = |p: &Poly| {
            cliques.iter().any(|c| {
                p.0.keys()
                    .flat_map(|m| m.powers())
                    .all(|x| c.contains(&x.0))
            })
        };
        out.s.equal.retain(inside);
        let keep: Vec<bool> = out.s.least.iter().map(inside).collect();
        let (mut a, mut b) = (keep.iter(), keep.iter());
        out.s.least.retain(|_| *a.next().unwrap());
        out.s.strict.retain(|_| *b.next().unwrap());
        out.facts(left)?;
        Ok(Some(out))
    }

    /// Whether these numbers meet every row, and the objective there.
    pub fn value(
        &self,
        field: &super::Field,
        at: &HashMap<usize, Poly>,
        left: &mut usize,
    ) -> Result<Option<Poly>> {
        let Some(rows) = &self.rows else {
            return Ok(None);
        };
        let mut value = |p: &Wide| -> Result<Option<Poly>> {
            let mut sum = Poly::default();
            for (m, c) in &p.0 {
                spend(left, 4)?;
                let mut v = Poly::constant(c.clone());
                for (i, k) in m {
                    let Some(x) = at.get(i) else { return Ok(None) };
                    for _ in 0..*k {
                        v = field.product(&v, x, left)?;
                    }
                }
                sum.combine(&v, &Q::one());
            }
            Ok(Some(sum))
        };
        use std::cmp::Ordering::{Equal, Greater};
        for p in &rows.equal {
            if value(p)?.is_none_or(|v| !v.is_zero()) {
                return Ok(None);
            }
        }
        for (p, strict) in rows.least.iter().zip(&rows.strict) {
            let sign = value(p)?.and_then(|v| field.sign(&v));
            if !(sign == Some(Greater) || sign == Some(Equal) && !strict) {
                return Ok(None);
            }
        }
        for p in &rows.apart {
            if value(p)?
                .and_then(|v| field.sign(&v))
                .is_none_or(|s| s == Equal)
            {
                return Ok(None);
            }
        }
        value(&rows.objective)
    }
}

/// The multiple of a zonal polynomial that is one for equal unit vectors, in
/// the squared lengths and the dot product of two vectors.
pub(super) fn zonal(k: u32, dimension: usize, r: &Poly, s: &Poly, t: &Poly) -> Poly {
    let (both, d) = (r.times(s), dimension as i64);
    let q = |a: i64, b: i64| Q::new(a.into(), b.into());
    let mut last = Poly::default();
    let mut now = Poly::constant(Q::one());
    for k in 0..i64::from(k) {
        let next = if k == 0 {
            t.clone()
        } else {
            let mut p = now.times(t).scaled(&q(2 * k + d - 2, k + d - 2));
            p.combine(&last.times(&both), &-q(k, k + d - 2));
            p
        };
        last = std::mem::replace(&mut now, next);
    }
    now
}

/// Whether r, s and t occur as in the squared length of a combination of two
/// points: r and s are their squared lengths and t is their dot product.
fn square(p: &Poly, [r, s, t]: [usize; 3]) -> bool {
    let at = |i: usize| p.get(Monomial::power(i, 1));
    let zero = Q::zero();
    let known = [r, s, t].iter().filter(|i| !at(**i).is_zero()).count();
    known == p.0.len()
        && at(r) >= zero
        && at(s) >= zero
        && Q::from_integer(4.into()) * at(r) * at(s) >= at(t) * at(t)
}

impl Crowd {
    /// Points of one kind from a model of one pair. Its unknowns are both
    /// squared lengths, the dot product, shared numbers and numbers of pairs.
    pub fn one_kind(
        size: usize,
        dimension: usize,
        s: Statement,
        shared: usize,
        left: &mut usize,
    ) -> Result<Self> {
        let kind = Kind {
            size,
            own: [vec![], vec![]],
            norm: [Some(Poly::unknown(0)), Some(Poly::unknown(1))],
        };
        let open = (3 + shared..s.names.len()).collect();
        let mut out = Self {
            dimension,
            kinds: vec![kind],
            s,
            globals: (3..3 + shared).collect(),
            dots: BTreeMap::from([((0, 0), (Some(2), open))]),
            means: vec![],
            whole: None,
        };
        out.facts(left)?;
        Ok(out)
    }

    /// The same crowd with one more row: the objective is at most `value`.
    /// A lower bound there holds everywhere, as the objective is larger
    /// elsewhere. A row of shared numbers holds for each pair, any other
    /// one on average.
    pub fn aimed(&self, value: &Q) -> Self {
        let row = Poly::constant(value.clone()).minus(&self.s.objective);
        let mut out = Self {
            dimension: self.dimension,
            kinds: self.kinds.clone(),
            s: self.s.clone(),
            globals: self.globals.clone(),
            dots: self.dots.clone(),
            means: self.means.clone(),
            whole: None,
        };
        let own = |m: &Monomial| m.powers().all(|x| self.globals.contains(&x.0));
        if self.pairs(0, 0) == 0 {
            return out;
        }
        if row.0.keys().all(own) {
            out.s.least.push(row);
            out.s.strict.push(false);
        } else {
            let pairs = Self::number(self.pairs(0, 0)) / Self::number(2);
            out.means.push(Mean {
                constant: Poly::constant(value.clone()),
                single: vec![Poly::default(); self.kinds.len()],
                double: BTreeMap::from([((0, 0), self.s.objective.scaled(&-pairs.recip()))]),
                ..Mean::default()
            });
        }
        out
    }

    /// Whether a polynomial in such a pair is a declared row or a squared
    /// length.
    pub fn nonnegative(s: &Statement, p: &Poly) -> bool {
        let same = |q: &Poly| q.primitive() == p.primitive();
        p.0.is_empty() || s.least.iter().any(same) || square(p, [0, 1, 2])
    }

    pub fn number(n: usize) -> Q {
        Q::from_integer(n.into())
    }

    /// How many ordered pairs of two kinds there are.
    fn pairs(&self, a: usize, b: usize) -> usize {
        let n = self.kinds[a].size;
        n * (self.kinds[b].size - usize::from(a == b))
    }

    /// A sum over all elements in terms of averages.
    fn total(&self, m: &Mean) -> Poly {
        let mut sum = m.constant.clone();
        for (k, p) in self.kinds.iter().zip(&m.single) {
            sum.combine(p, &Self::number(k.size));
        }
        for (&(a, b), p) in &m.double {
            let count = Self::number(self.pairs(a, b));
            sum.combine(
                p,
                &(if a == b {
                    count / Self::number(2)
                } else {
                    count
                }),
            );
        }
        sum
    }

    /// Fixed lengths are numbers. Two vectors never beat the product of their
    /// lengths, and the inverse of a squared length is positive.
    pub fn facts(&mut self, left: &mut usize) -> Result<()> {
        for p in self.s.equal.clone() {
            if let Some(x) = self.inverse_of_square(&p) {
                let x = Poly::unknown(x);
                if !self.s.least.contains(&x) {
                    self.s.least.push(x);
                    self.s.strict.push(true);
                }
            }
        }
        for k in 0..self.kinds.len() {
            for half in 0..2 {
                let Some(i) = self.kinds[k].norm[half]
                    .as_ref()
                    .and_then(|p| p.0.keys().next().copied())
                else {
                    continue;
                };
                let i = i.powers().next().unwrap().0;
                let fixed = |p: &Poly| {
                    let c = p.get(Monomial::power(i, 1));
                    let only =
                        p.0.keys()
                            .all(|m| *m == Monomial::ONE || *m == Monomial::power(i, 1));
                    (only && !c.is_zero()).then(|| Poly::constant(-p.get(Monomial::ONE) / c))
                };
                let Some(by) = self.s.equal.iter().find_map(fixed) else {
                    let known = Poly::unknown(i);
                    if !self.s.least.contains(&known) {
                        self.s.least.push(known);
                        self.s.strict.push(false);
                    }
                    continue;
                };
                for p in self.s.rows_mut() {
                    *p = p.substitute(i, &by, left)?;
                }
                for m in &mut self.means {
                    let parts = [&mut m.constant]
                        .into_iter()
                        .chain(&mut m.single)
                        .chain(m.double.values_mut());
                    for p in parts {
                        *p = p.substitute(i, &by, left)?;
                    }
                }
                self.kinds[k].norm[half] = Some(by);
            }
        }
        // Rows between numbers are settled now.
        self.s.equal.retain(|p| !p.is_zero());
        let met = |(p, strict): (&Poly, &bool)| {
            let c = p.get(Monomial::ONE);
            p.degree() == 0 && (c > Q::zero() || c.is_zero() && !strict)
        };
        let keep: Vec<bool> = self
            .s
            .least
            .iter()
            .zip(&self.s.strict)
            .map(|x| !met(x))
            .collect();
        let mut at = keep.iter();
        self.s.least.retain(|_| *at.next().unwrap());
        let mut at = keep.iter();
        self.s.strict.retain(|_| *at.next().unwrap());
        for (&(a, b), (dot, _)) in &self.dots {
            let Some(t) = dot else { continue };
            let (r, s) = self.lengths(a, b);
            let t = Poly::unknown(*t);
            let rows = if r == s && r.degree() == 0 {
                let mut sum = r.clone();
                sum.combine(&t, &Q::one());
                vec![r.minus(&t), sum]
            } else {
                vec![r.times(&s).minus(&t.times(&t))]
            };
            for p in rows {
                self.s.least.push(p);
                self.s.strict.push(false);
            }
        }
        self.parted();
        Ok(())
    }

    /// Radon's theorem: d + 2 points in d dimensions fall into two groups with
    /// a common point z, a mean of each. No point is in both, so the mean of
    /// the dot products between the groups is the squared length of z. If no
    /// dot product of two points is above c, then c is not negative.
    fn parted(&mut self) {
        for (k, kind) in self.kinds.iter().enumerate() {
            let Some((Some(dot), _)) = self.dots.get(&(k, k)) else {
                continue;
            };
            if kind.size < self.dimension + 2 {
                continue;
            }
            let dot = Monomial::power(*dot, 1);
            let mut found = vec![];
            for (p, strict) in self.s.least.iter().zip(&self.s.strict) {
                let by = p.get(dot);
                let mut rest = p.clone();
                rest.add(dot, -by.clone());
                let shared = |m: &Monomial| m.powers().all(|x| self.globals.contains(&x.0));
                if by.is_negative() && rest.degree() > 0 && rest.0.keys().all(shared) {
                    found.push((rest, *strict));
                }
            }
            for (p, strict) in found {
                if !self.s.least.contains(&p) {
                    self.s.least.push(p);
                    self.s.strict.push(strict);
                }
            }
        }
    }

    /// The unknown x if the row says that x times the squared length of a
    /// combination of two points is a positive number.
    fn inverse_of_square(&self, p: &Poly) -> Option<usize> {
        let one = p.get(Monomial::ONE);
        if one.is_zero() {
            return None;
        }
        let mut rest = p.scaled(&-one.recip());
        rest.add(Monomial::ONE, Q::one());
        let mut all = rest.0.keys().map(|m| m.powers().collect::<Vec<_>>());
        let shared: Vec<usize> = all
            .next()?
            .into_iter()
            .filter(|x| x.1 == 1)
            .map(|x| x.0)
            .collect();
        let x = shared
            .into_iter()
            .find(|x| rest.0.keys().all(|m| m.get(*x) == 1))?;
        for (&(a, b), (t, _)) in &self.dots {
            let (Some(r), Some(s), Some(t)) = (
                self.length(&self.kinds[a], 0),
                self.length(&self.kinds[b], usize::from(a == b)),
                *t,
            ) else {
                continue;
            };
            let mut inside = Poly::default();
            rest.0
                .iter()
                .for_each(|(m, c)| inside.add(m.over(Monomial::power(x, 1)), c.clone()));
            if square(&inside, [r, s, t]) {
                return Some(x);
            }
        }
        None
    }

    fn lengths(&self, a: usize, b: usize) -> (Poly, Poly) {
        let norm = |k: usize, half: usize| self.kinds[k].norm[half].clone().unwrap_or_default();
        (norm(a, 0), norm(b, usize::from(a == b)))
    }

    /// The unknowns of the first two elements of two kinds.
    fn clique(&self, a: usize, b: usize) -> Vec<usize> {
        let mut out = self.globals.clone();
        let half = usize::from(a == b);
        for (k, half) in [(&self.kinds[a], 0), (&self.kinds[b], half)] {
            out.extend(&k.own[half]);
            out.extend(self.length(k, half));
        }
        if let Some((dot, own)) = self.dots.get(&(a, b)) {
            out.extend(dot.iter().chain(own));
        }
        out.sort_unstable();
        out
    }

    fn length(&self, k: &Kind, half: usize) -> Option<usize> {
        let m = k.norm[half].as_ref()?.0.keys().next().copied()?;
        m.powers().next().map(|x| x.0)
    }

    /// The unknowns of the first element of a kind.
    pub fn alone(&self, a: usize) -> Vec<usize> {
        let k = &self.kinds[a];
        let own = self.globals.iter().chain(&k.own[0]).copied();
        own.chain(self.length(k, 0)).collect()
    }

    pub fn cliques(&self) -> Vec<Vec<usize>> {
        if self.dots.values().all(|d| d.0.is_none() && d.1.is_empty())
            && self.means.iter().all(|m| m.double.is_empty())
        {
            // Nothing depends on two elements.
            return (0..self.kinds.len()).map(|a| self.alone(a)).collect();
        }
        self.dots.keys().map(|&(a, b)| self.clique(a, b)).collect()
    }

    /// From the first element of a kind to the second.
    pub fn other(&self, a: usize, p: &Poly) -> Poly {
        let k = &self.kinds[a];
        let to = |i: usize| {
            let own = k.own[0].iter().position(|x| *x == i).map(|at| k.own[1][at]);
            own.or_else(|| (self.length(k, 0) == Some(i)).then(|| self.length(k, 1))?)
                .unwrap_or(i)
        };
        let mut out = Poly::default();
        for (m, c) in &p.0 {
            let m = m.powers().fold(Monomial::ONE, |n, (i, k)| {
                n.times(Monomial::power(to(i), k))
            });
            out.add(m, c.clone());
        }
        out
    }

    /// The average of a polynomial does not change when the first two
    /// elements of one kind change places. Choose one of the two readings.
    pub fn fold(&self, p: &Poly) -> Poly {
        let mut out = Poly::default();
        for (m, c) in &p.0 {
            out.add(self.folded(*m), c.clone());
        }
        out
    }

    fn folded(&self, m: Monomial) -> Monomial {
        let swap = |k: &Kind| -> Vec<(usize, usize)> {
            let mut all: Vec<(usize, usize)> = k.own[0]
                .iter()
                .copied()
                .zip(k.own[1].iter().copied())
                .collect();
            all.extend(self.length(k, 0).zip(self.length(k, 1)));
            all
        };
        (0..self.kinds.len()).fold(m, |m, a| {
            let list = swap(&self.kinds[a]);
            let inside = self.clique(a, a);
            let own = |i: usize| inside.contains(&i) || i >= self.s.names.len();
            if list.is_empty() || !m.powers().all(|x| own(x.0)) {
                return m;
            }
            let to = |i: usize| {
                list.iter()
                    .find_map(|&(x, y)| [(x, y), (y, x)].into_iter().find(|p| p.0 == i))
            };
            let other = m.powers().fold(Monomial::ONE, |n, (i, k)| {
                n.times(Monomial::power(to(i).map_or(i, |p| p.1), k))
            });
            m.min(other)
        })
    }

    /// The sum over all elements i of kind a and j of kind b of
    ///   m(i) * w(j) * zonal polynomial k of the two points.
    /// In zone zero a number stands for itself, not for a sum.
    pub fn entry(&self, zone: u32, (a, m): (usize, &Poly), (b, w): (usize, &Poly)) -> Poly {
        if zone > 0 {
            return self.sum(zone, (a, m), (b, w));
        }
        let split = |p: &Poly| {
            let one = Poly::constant(p.get(Monomial::ONE));
            (p.minus(&one), one)
        };
        let ((m, c), (w, d)) = (split(m), split(w));
        let count = |k: usize| Self::number(self.kinds[k].size);
        let mut sum = c.times(&d);
        sum.combine(&m.times(&d), &count(a));
        sum.combine(&c.times(&w), &count(b));
        sum.combine(&self.sum(0, (a, &m), (b, &w)), &Q::one());
        sum
    }

    fn sum(&self, zone: u32, (a, m): (usize, &Poly), (b, w): (usize, &Poly)) -> Poly {
        let mut sum = Poly::default();
        if a == b {
            let r = self.lengths(a, b).0;
            let power = (0..zone).fold(m.times(w), |p, _| p.times(&r));
            sum.combine(&power, &Self::number(self.kinds[a].size));
        }
        let count = self.pairs(a, b);
        if count > 0 && !m.is_zero() && !w.is_zero() {
            let w = if a == b { self.other(a, w) } else { w.clone() };
            let (r, s) = self.lengths(a, b);
            let t = self
                .dots
                .get(&(a, b))
                .or_else(|| self.dots.get(&(b, a)))
                .and_then(|d| d.0);
            let z = zonal(
                zone,
                self.dimension,
                &r,
                &s,
                &t.map_or_else(Poly::default, Poly::unknown),
            );
            sum.combine(&m.times(&w).times(&z), &Self::number(count));
        }
        sum
    }

    /// A row over all elements times a polynomial in the first one of a kind,
    /// or times shared numbers if some of its terms have two elements.
    pub fn mean(&self, m: &Mean, a: usize, by: &Poly) -> Option<Poly> {
        if m.each.is_some() {
            let mut sum = m.single[a].clone();
            for (&(b, c), p) in m.double.iter().filter(|x| x.0 .0 == a) {
                sum.combine(p, &Self::number(self.pairs(b, c) / self.kinds[a].size));
            }
            return (m.each == Some(a)).then(|| sum.times(by));
        }
        if !m.double.is_empty() {
            let shared =
                by.0.keys()
                    .flat_map(|m| m.powers())
                    .all(|x| self.globals.contains(&x.0) || x.0 >= self.s.names.len());
            return shared.then(|| self.total(m).times(by));
        }
        let mut sum = m.constant.clone();
        for (b, (k, p)) in self.kinds.iter().zip(&m.single).enumerate() {
            if a == b {
                sum.combine(p, &Q::one());
            }
            let rest = k.size - usize::from(a == b);
            if rest > 0 {
                let p = if a == b { self.other(a, p) } else { p.clone() };
                sum.combine(&p, &Self::number(rest));
            }
        }
        Some(sum.times(by))
    }

    /// The unknowns of polynomials that may multiply a row.
    fn partner(&self, m: &Mean, a: usize) -> Option<Vec<usize>> {
        match m.each {
            Some(b) => (a == b).then(|| self.alone(a)),
            None if m.double.is_empty() => Some(self.alone(a)),
            None => (a == 0).then(|| self.globals.clone()),
        }
    }

    /// Changes of sign that also keep the rows over all elements.
    fn signs(&self, s: &Statement) -> Vec<u64> {
        let mut all = s.clone();
        for m in &self.means {
            let mut p = m.constant.clone();
            for q in m.single.iter().chain(m.double.values()) {
                // Only the signs count, so no two terms may cancel.
                q.0.keys().for_each(|k| drop(p.0.insert(*k, Q::one())));
            }
            let other = (0..self.kinds.len()).fold(p.clone(), |p, a| self.other(a, &p));
            let to = if m.equal {
                &mut all.equal
            } else {
                &mut all.least
            };
            to.extend([p, other]);
        }
        super::search::sign_changes(&all, &s.live())
    }

    fn reach(&self, m: &Mean) -> u32 {
        let parts = [&m.constant]
            .into_iter()
            .chain(&m.single)
            .chain(m.double.values());
        parts.map(Poly::degree).max().unwrap_or(0)
    }

    /// Unknowns that `s` has in addition. They stand for numbers.
    fn named(&self, s: &Statement) -> std::ops::Range<usize> {
        self.s.names.len()..s.names.len()
    }

    /// The equations of a typical pair, then rows that hold on average: each
    /// names a mean, a kind and a monomial. The last ones change the places
    /// of two alike elements.
    #[allow(clippy::type_complexity)]
    pub fn rules(
        &self,
        s: &Statement,
        degree: u32,
        left: &mut usize,
    ) -> Result<Option<(Ideal, Vec<(usize, usize, Monomial)>)>> {
        let mut ideal = Ideal::new(&s.equal, |_| true, degree, left)?;
        let mut averages = vec![];
        let mut rows = vec![];
        for (k, m) in self.means.iter().enumerate().filter(|m| m.1.equal) {
            let Some(room) = degree.checked_sub(self.reach(m)) else {
                continue;
            };
            for a in 0..self.kinds.len() {
                let Some(mut own) = self.partner(m, a) else {
                    continue;
                };
                own.extend(self.named(s));
                let Some(all) = ideal.standard(&own, room, 400) else {
                    return Ok(None);
                };
                for q in all {
                    rows.push(
                        self.mean(m, a, &Poly::term(q, Q::one()))
                            .unwrap_or_default(),
                    );
                    averages.push((k, a, q));
                }
            }
        }
        for a in 0..self.kinds.len() {
            if !self.dots.contains_key(&(a, a))
                || self.kinds[a].own[0].is_empty() && self.length(&self.kinds[a], 0).is_none()
            {
                continue;
            }
            let clique: Vec<usize> = self.clique(a, a).into_iter().chain(self.named(s)).collect();
            let Some(all) = ideal.standard(&clique, degree, 1500) else {
                return Ok(None);
            };
            for m in all {
                let other = self.folded(m);
                if other != m {
                    rows.push(Poly::term(m, Q::one()).minus(&Poly::term(other, Q::one())));
                }
            }
        }
        ideal.link(rows, left)?;
        Ok(Some((ideal, averages)))
    }

    /// The program of this size. If `tuples` are given, the numbers of all
    /// elements together are a mixture of these.
    pub fn relax(
        &self,
        degree: u32,
        level: usize,
        tuples: &[Vec<f64>],
        left: &mut usize,
    ) -> Result<Option<Relaxation>> {
        let Some((mut ideal, _)) = self.rules(&self.s, degree, left)? else {
            return Ok(None);
        };
        let Some(mut tables) = self.tables(&self.s, &mut ideal, degree, left)? else {
            return Ok(None);
        };
        if !tuples.is_empty() {
            tables.extend(self.mixture(&mut ideal, degree, tuples, left)?);
        }
        Relaxation::new(
            &self.s,
            &self.cliques(),
            &self.signs(&self.s),
            tables,
            &mut ideal,
            degree,
            level,
            0,
            left,
        )
    }

    fn tables(
        &self,
        s: &Statement,
        ideal: &mut Ideal,
        degree: u32,
        left: &mut usize,
    ) -> Result<Option<Vec<Block>>> {
        let signs = self.signs(s);
        let odd = |m: Monomial, g: &u64| (m.signs() & g).count_ones() & 1 == 1;
        let mut out = vec![];
        let mut add = |zone: u32,
                       mean: Option<usize>,
                       labels: Vec<(usize, Monomial)>,
                       left: &mut usize|
         -> Result<()> {
            let mut parts: BTreeMap<Vec<bool>, Vec<(usize, Monomial)>> = BTreeMap::new();
            for l in labels {
                parts
                    .entry(signs.iter().map(|g| odd(l.1, g)).collect())
                    .or_default()
                    .push(l);
            }
            for labels in parts.into_values() {
                let polys: Vec<_> = labels
                    .iter()
                    .map(|(a, m)| (*a, Poly::term(*m, Q::one())))
                    .collect();
                let mut products = vec![];
                for (j, (b, w)) in polys.iter().enumerate() {
                    for (a, m) in &polys[..=j] {
                        spend(left, 16)?;
                        products.push(match mean {
                            None => self.entry(zone, (*a, m), (*b, w)),
                            Some(k) => self.mean(&self.means[k], *a, &m.times(w)).unwrap(),
                        });
                    }
                }
                out.push(Block {
                    rows: vec![],
                    factor: Poly::constant(Q::one()),
                    basis: labels.iter().map(|l| l.1).collect(),
                    products,
                    table: Some(Table {
                        zone,
                        mean,
                        kinds: labels.iter().map(|l| l.0).collect(),
                        heavy: labels
                            .iter()
                            .map(|l| {
                                if mean.is_some() {
                                    1.0
                                } else {
                                    self.kinds[l.0].size as f64
                                }
                            })
                            .collect(),
                    }),
                });
            }
            Ok(())
        };
        let free = |zone: u32| {
            // Points whose sign does not matter have no odd averages.
            let dots = self.dots.values().filter_map(|d| d.0);
            zone % 2 == 1
                && dots
                    .into_iter()
                    .any(|t| signs.iter().any(|g| odd(Monomial::power(t, 1), g)))
        };
        let top = if self.dimension > 1 { degree } else { 0 };
        for zone in (0..=top).filter(|z| !free(*z)) {
            let mut labels = vec![];
            for a in 0..self.kinds.len() {
                let Some(all) = ideal.standard(&self.alone(a), (degree - zone) / 2, 300) else {
                    return Ok(None);
                };
                let shared = |m: Monomial| m.powers().all(|x| self.globals.contains(&x.0));
                labels.extend(
                    all.into_iter()
                        .filter(|m| zone > 0 || a == 0 || !shared(*m))
                        .map(|m| (a, m)),
                );
            }
            // A sum that the rows fix says nothing new.
            let one = Poly::constant(Q::one());
            let mut open = vec![];
            for (a, m) in labels {
                let p = Poly::term(m, Q::one());
                let first = if zone > 0 { &p } else { &one };
                let sum = ideal.reduce(&self.entry(zone, (a, first), (a, &p)), left)?;
                if m == Monomial::ONE && zone == 0 || sum.degree() > 0 || zone > 0 && !sum.is_zero()
                {
                    open.push((a, m));
                }
            }
            let labels = open;
            if zone > 0 || labels.iter().any(|l| l.1 != Monomial::ONE) {
                add(zone, None, labels, left)?;
            }
        }
        for (k, m) in self.means.iter().enumerate().filter(|m| !m.1.equal) {
            let Some(room) = degree.checked_sub(self.reach(m)) else {
                continue;
            };
            for a in 0..self.kinds.len() {
                let Some(own) = self.partner(m, a) else {
                    continue;
                };
                let Some(all) = ideal.standard(&own, room / 2, 300) else {
                    return Ok(None);
                };
                add(0, Some(k), all.into_iter().map(|q| (a, q)).collect(), left)?;
            }
        }
        Ok(Some(out))
    }
}
