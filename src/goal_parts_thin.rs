//! Combine equations until each has few terms. Labels that are all used up
//! have a known sum, which is one more equation.
use super::{add, gcd, map::Map, Con, List, Op, Row, BOUND};
use std::collections::BTreeMap;

/// Unknowns, each read in one way: weights from zero without a common
/// divisor. Two rows that read an unknown alike share its number.
#[derive(Default)]
struct Names {
    at: Map<(u32, List), u32>,
    all: Vec<(u32, List)>,
}

#[derive(Clone, PartialEq)]
struct Equation {
    terms: BTreeMap<u32, i64>,
    rhs: i64,
}

/// The way a list reads its unknown, its factor and what it adds.
fn base(xs: &[i64]) -> Option<(List, i64, i64)> {
    let (lo, hi) = (*xs.iter().min()?, *xs.iter().max()?);
    let g = xs.iter().fold(0, |g, x| gcd(g, x - lo));
    if g == 0 {
        return None;
    }
    // Write falling lists as rising ones.
    let falls = xs.iter().find(|x| **x != xs[0]).is_some_and(|x| *x < xs[0]);
    let (k, c) = if falls { (-g, hi) } else { (g, lo) };
    Some((xs.iter().map(|x| (x - c) / k).collect(), k, c))
}

impl Equation {
    fn new(row: &Row, names: &mut Names) -> Self {
        let mut e = Self {
            terms: BTreeMap::new(),
            rhs: row.rhs,
        };
        for (v, xs) in &row.terms {
            match base(xs) {
                Some((b, k, c)) => {
                    let key = (*v, b);
                    let t = *names.at.entry(key.clone()).or_insert_with(|| {
                        names.all.push(key);
                        names.all.len() as u32 - 1
                    });
                    *e.terms.entry(t).or_default() += k;
                    e.rhs -= c;
                }
                None => e.rhs -= xs[0],
            }
        }
        e.terms.retain(|_, k| *k != 0);
        e.short()
    }

    /// Without a common divisor, the first factor positive.
    fn short(mut self) -> Self {
        let g = self.terms.values().fold(0, |g, k| gcd(g, *k));
        let g = if g > 1 && self.rhs % g == 0 { g } else { 1 };
        let g = if self.terms.values().next().is_some_and(|k| *k < 0) {
            -g
        } else {
            g
        };
        self.terms.values_mut().for_each(|k| *k /= g);
        self.rhs /= g;
        self
    }

    /// This one with another taken away so that some term is gone.
    fn less(&self, other: &Self, term: u32) -> Option<Self> {
        let (a, b) = (*self.terms.get(&term)?, *other.terms.get(&term)?);
        let g = gcd(a, b);
        let (p, q) = (b / g, a / g);
        let mut terms = BTreeMap::new();
        for (t, k) in &self.terms {
            terms.insert(*t, k.checked_mul(p)?);
        }
        for (t, k) in &other.terms {
            let new = terms.entry(*t).or_default();
            *new = new.checked_sub(k.checked_mul(q)?)?;
        }
        terms.retain(|_, k| *k != 0);
        let rhs = self
            .rhs
            .checked_mul(p)?
            .checked_sub(other.rhs.checked_mul(q)?)?;
        let e = Self { terms, rhs }.short();
        let small = |k: &i64| k.abs() < BOUND >> 20;
        (e.terms.values().all(small) && e.rhs.abs() < BOUND).then_some(e)
    }

    fn row(&self, names: &Names, implied: bool) -> Row {
        // Of the two signs, the one that makes most weights positive.
        let sum: i64 = self.terms.values().sum();
        let sign = if sum < 0 { -1 } else { 1 };
        // An unknown that is read in two ways has one list again.
        let mut terms = vec![];
        for (&t, k) in &self.terms {
            let (v, b) = &names.all[t as usize];
            add(&mut terms, *v, b.iter().map(|x| sign * k * x).collect());
        }
        Row::new(Op::Equal, implied, sign * self.rhs, terms)
    }
}

/// Equations, each with a term that no other has.
#[derive(Default)]
struct Echelon(Vec<(u32, Equation)>);
impl Echelon {
    fn of<'a>(equations: impl IntoIterator<Item = &'a Equation>) -> Self {
        let mut all = Self::default();
        for e in equations {
            all.insert(e);
        }
        all
    }

    /// What an equation says beyond these. None: its numbers are too large.
    fn rest(&self, e: &Equation) -> Option<Equation> {
        let mut e = e.clone();
        for (t, b) in &self.0 {
            if e.terms.contains_key(t) {
                e = e.less(b, *t)?;
            }
        }
        Some(e)
    }

    /// Some: it names an unknown that these leave open, and is one of them
    /// now. None also if its numbers are too large.
    fn insert(&mut self, e: &Equation) -> Option<()> {
        let e = self.rest(e)?;
        let (&t, _) = e.terms.first_key_value()?;
        let others: Vec<_> = (self.0.iter())
            .map(|(u, b)| match b.terms.contains_key(&t) {
                true => Some((*u, b.less(&e, t)?)),
                false => Some((*u, b.clone())),
            })
            .collect::<Option<_>>()?;
        self.0 = others;
        self.0.push((t, e));
        Some(())
    }
}

/// The sums of labels that are all in use, for every way a row reads them.
fn sums(rows: &[Equation], cons: &[Con], names: &mut Names) -> Vec<Equation> {
    let mut out = vec![];
    for c in cons {
        let Con::Group(g) = c else { continue };
        if g.labels != g.terms.len() {
            continue;
        }
        let mut seen: Vec<Vec<i64>> = vec![];
        for t in rows.iter().flat_map(|e| e.terms.keys()) {
            let (v, xs) = &names.all[*t as usize];
            let Some((_, labels)) = g.terms.iter().find(|t| t.0 == *v) else {
                continue;
            };
            let mut worth = vec![None; g.labels];
            (labels.iter().zip(xs.iter())).for_each(|(&l, &x)| worth[l as usize] = Some(x));
            let Some(worth) = worth.into_iter().collect::<Option<Vec<i64>>>() else {
                continue;
            };
            if seen.contains(&worth) {
                continue;
            }
            let terms = (g.terms.iter())
                .map(|(u, ls)| (*u, ls.iter().map(|&l| worth[l as usize]).collect()))
                .collect();
            let rhs = worth.iter().sum();
            out.push(Equation::new(&Row::new(Op::Equal, true, rhs, terms), names));
            seen.push(worth);
        }
    }
    out
}

pub(super) fn thin(rows: &mut Vec<Row>, cons: &[Con]) {
    let count = rows.iter().filter(|r| r.op == Op::Equal).count();
    let size: usize = rows.iter().map(|r| r.terms.len()).sum();
    if count == 0 || count > 256 || size > 1 << 13 {
        return;
    }
    let mut names = Names::default();
    let equal = rows.iter().filter(|r| r.op == Op::Equal);
    let first: Vec<Equation> = equal.map(|r| Equation::new(r, &mut names)).collect();
    let known = sums(&first, cons, &mut names);
    let solved = Echelon::of(first.iter().chain(&known));
    let clash = |e: &Equation| e.terms.is_empty() && e.rhs != 0;
    let all = first.iter().chain(&known);
    if let Some(e) = all.filter_map(|e| solved.rest(e)).find(clash) {
        rows.push(e.row(&names, false));
        return;
    }
    let longest = first.iter().map(|e| e.terms.len()).max().unwrap_or(0);
    let mut pool: Vec<Found> = vec![];
    let new = solved.0.iter().map(|s| (&s.1, longest));
    for (e, from) in (first.iter().chain(&known).map(|e| (e, e.terms.len()))).chain(new) {
        if !e.terms.is_empty() && !pool.iter().any(|f| f.e == *e) {
            pool.push(Found { e: e.clone(), from });
        }
    }
    // Short equations give shorter ones, until none is new.
    let mut basis = shortest(&mut pool);
    let mut tried = 0;
    while tried < pool.len() && pool.len() < POOL {
        let long = basis.iter().map(|e| e.terms.len()).max().unwrap_or(0);
        let mut new: Vec<Found> = vec![];
        for f in &pool[..tried] {
            let one = &pool[tried];
            for t in f.e.terms.keys().filter(|t| one.e.terms.contains_key(t)) {
                let Some(e) = f.e.less(&one.e, *t) else {
                    continue;
                };
                let n = e.terms.len();
                if n > 0 && n <= long && !pool.iter().chain(&new).any(|f| f.e == e) {
                    let from = f.from.max(one.from);
                    new.push(Found { e, from });
                }
            }
        }
        tried += 1;
        pool.append(&mut new);
        if tried == pool.len() || pool.len() >= POOL {
            let better = shortest(&mut pool);
            let size = |b: &[Equation]| b.iter().map(|e| e.terms.len()).sum::<usize>();
            if better.len() == basis.len() && size(&better) < size(&basis) {
                basis = better;
                // The basis stays, however long its equations are.
                let mut room = (POOL / 2).saturating_sub(basis.len());
                pool.retain(|f| {
                    let own = basis.contains(&f.e);
                    let keep = own || room > 0;
                    room -= usize::from(keep && !own);
                    keep
                });
                tried = 0;
            }
        }
    }
    let Some(kept) = keep(&first, &known, &pool) else {
        return;
    };
    // The new equations follow from the given ones. They may take their place
    // only if the given ones follow from them as well.
    let now = Echelon::of(kept.iter().chain(&known));
    let follows = |e: &Equation| {
        now.rest(e)
            .is_some_and(|r| r.terms.is_empty() && r.rhs == 0)
    };
    if !first.iter().all(follows) {
        return;
    }
    rows.retain(|r| r.op != Op::Equal);
    let least = kept.iter().map(|e| e.terms.len()).min().unwrap_or(0);
    let spare = pool.iter().map(|f| &f.e);
    let spare = spare.filter(|e| e.terms.len() <= least && !kept.contains(e));
    let spare: Vec<&Equation> = spare.take(2 * kept.len()).collect();
    rows.extend(kept.iter().map(|e| e.row(&names, false)));
    rows.extend(spare.into_iter().map(|e| e.row(&names, true)));
}

/// The equations to go on with. A given one goes if shorter ones say it, or if
/// they turn it into another given one. New ones have to be much shorter than
/// those they come from. Where a given one falls into two of them, both count
/// as given, so that equations alike stay alike. None: a number gets too large.
fn keep(first: &[Equation], known: &[Equation], pool: &[Found]) -> Option<Vec<Equation>> {
    let new = pool.iter().filter(|f| 3 * f.e.terms.len() <= 2 * f.from);
    let new: Vec<_> = (new.map(|f| &f.e))
        .filter(|e| !e.terms.is_empty() && !first.contains(e))
        .collect();
    let half = |e: &Equation, g: &Equation| {
        let t = e.terms.keys().find(|t| g.terms.contains_key(t));
        let rest = t.and_then(|t| g.less(e, *t));
        rest.is_some_and(|r| {
            e.terms.len().max(r.terms.len()) < g.terms.len() && new.iter().any(|n| **n == r)
        })
    };
    let given = |e: &Equation| first.iter().any(|g| half(e, g));
    let mut all: Vec<(&Equation, bool)> = first.iter().map(|e| (e, true)).collect();
    all.extend(new.iter().map(|e| (*e, given(e))));
    all.retain(|(e, _)| !e.terms.is_empty());
    all.sort_by_key(|(e, given)| (e.terms.len(), !given));
    let mut kept: Vec<Equation> = vec![];
    // What the labels alone imply need not be said again.
    let mut said = Echelon::of(known);
    for alike in all.chunk_by(|a, b| a.0.terms.len() == b.0.terms.len()) {
        let shorter = Echelon(said.0.clone());
        let mut rests = vec![];
        for (e, given) in alike {
            if *given {
                let rest = shorter.rest(e)?;
                if rest.terms.is_empty() || rests.contains(&rest) {
                    continue;
                }
                rests.push(rest);
                said.insert(e);
            } else if said.insert(e).is_none() {
                continue;
            }
            kept.push((*e).clone());
        }
    }
    Some(kept)
}

/// More equations than this are not worth the search for shorter ones.
const POOL: usize = 96;

/// An equation, and how long the longest one is that it comes from.
struct Found {
    e: Equation,
    from: usize,
}

/// The shortest equations that still say everything.
fn shortest(pool: &mut [Found]) -> Vec<Equation> {
    pool.sort_by_key(|f| f.e.terms.len());
    let mut free = Echelon::default();
    let own = pool.iter().filter(|f| free.insert(&f.e).is_some());
    own.map(|f| f.e.clone()).collect()
}
