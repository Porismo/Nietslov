//! Combine equations until each has few terms. Labels that are all used up
//! have a known sum, which is one more equation.
use super::{gcd, Con, List, Op, Row, BOUND};
use std::collections::{BTreeMap, HashMap};

/// Unknowns, each read in one way: weights from zero without a common
/// divisor. Two rows that read an unknown alike share its number.
#[derive(Default)]
struct Names {
    at: HashMap<(u32, List), u32>,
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
        Row {
            op: Op::Equal,
            implied,
            rhs: sign * self.rhs,
            terms: (self.terms.iter())
                .map(|(&t, k)| {
                    let (v, b) = &names.all[t as usize];
                    (*v, b.iter().map(|x| sign * k * x).collect())
                })
                .collect(),
        }
    }
}

/// Equations, each with a term that no other has.
#[derive(Default)]
struct Echelon(Vec<(u32, Equation)>);
impl Echelon {
    /// False: it follows from the others, or its numbers are too large.
    fn insert(&mut self, mut e: Equation) -> bool {
        for (t, b) in &self.0 {
            if e.terms.contains_key(t) {
                match e.less(b, *t) {
                    Some(new) => e = new,
                    None => return false,
                }
            }
        }
        let Some((&t, _)) = e.terms.first_key_value() else {
            return false;
        };
        for (_, b) in &mut self.0 {
            if b.terms.contains_key(&t) {
                match b.less(&e, t) {
                    Some(new) => *b = new,
                    None => return false,
                }
            }
        }
        self.0.push((t, e));
        true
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
            let (op, implied) = (Op::Equal, true);
            out.push(Equation::new(
                &Row {
                    op,
                    implied,
                    rhs,
                    terms,
                },
                names,
            ));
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
    let (equal, rest): (Vec<Row>, Vec<Row>) = std::mem::take(rows)
        .into_iter()
        .partition(|r| r.op == Op::Equal);
    *rows = rest;
    let first: Vec<Equation> = equal.iter().map(|r| Equation::new(r, &mut names)).collect();
    let known = sums(&first, cons, &mut names);
    let mut solved = Echelon::default();
    for e in first.iter().chain(&known) {
        solved.insert(e.clone());
    }
    let mut pool: Vec<Equation> = vec![];
    for e in first
        .iter()
        .chain(&known)
        .cloned()
        .chain(solved.0.into_iter().map(|s| s.1))
    {
        if !e.terms.is_empty() && !pool.contains(&e) {
            pool.push(e);
        }
    }
    // Short equations give shorter ones, until none is new.
    let mut basis = shortest(&mut pool);
    let mut tried = 0;
    while tried < pool.len() && pool.len() < POOL {
        let long = basis.iter().map(|e| e.terms.len()).max().unwrap_or(0);
        let mut new = vec![];
        for e in &pool[..tried] {
            let one = &pool[tried];
            for t in e.terms.keys().filter(|t| one.terms.contains_key(t)) {
                let Some(e) = e.less(one, *t) else { continue };
                let n = e.terms.len();
                if n > 0 && n <= long && !pool.contains(&e) && !new.contains(&e) {
                    new.push(e);
                }
            }
        }
        tried += 1;
        pool.append(&mut new);
        if tried == pool.len() || pool.len() >= POOL {
            let better = shortest(&mut pool);
            let size = |b: &[Equation]| b.iter().map(|e| e.terms.len()).sum::<usize>();
            if size(&better) < size(&basis) {
                basis = better;
                pool.truncate(POOL / 2);
                tried = 0;
            }
        }
    }
    let impossible = first
        .iter()
        .chain(&known)
        .find(|e| e.terms.is_empty() && e.rhs != 0);
    if let Some(e) = impossible {
        rows.push(e.row(&names, false));
    }
    let least = basis.iter().map(|e| e.terms.len()).min().unwrap_or(0);
    let spare = pool
        .iter()
        .filter(|e| e.terms.len() <= least && !basis.contains(e));
    let spare: Vec<&Equation> = spare.take(2 * basis.len()).collect();
    // What the labels alone imply need not be said again.
    rows.extend(
        (basis.iter())
            .filter(|e| !known.contains(e))
            .map(|e| e.row(&names, false)),
    );
    rows.extend(spare.into_iter().map(|e| e.row(&names, true)));
}

/// More equations than this are not worth the search for shorter ones.
const POOL: usize = 96;

/// The shortest equations that still say everything.
fn shortest(pool: &mut [Equation]) -> Vec<Equation> {
    pool.sort_by_key(|e| e.terms.len());
    let mut free = Echelon::default();
    pool.iter()
        .filter(|e| free.insert((*e).clone()))
        .cloned()
        .collect()
}
