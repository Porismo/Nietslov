//! Questions that stay the same when unknowns of a group change places. Fix
//! all other unknowns and the first k elementary symmetric sums of a group
//! with one common range. If the rows need no more of the group than these
//! sums, and the objective has degree one in the later sums together, then
//! some best point has at most k different values strictly inside the range.
//! For the unknowns are the roots of one polynomial in T. With a of them at the
//! lower end, b at the upper end and more than k values y1, y2, ... inside,
//! which occur m1, m2, ... times, it can move both ways along
//!   (T - low)^a * (T - high)^b * (T - y1)^(m1 - 1) * (T - y2)^(m2 - 1) * ...
//! All roots stay real and in the range, only later sums change, and they
//! change in a straight line. So the question falls into cases with few
//! unknowns. A case without any is one point, and others need a proof.
use super::{
    lean::refused,
    number::Field,
    point::{Dice, Finder},
    polynomial::{float, Monomial, Poly, Ring, Term, DEGREE, WIDTH},
    solve::Found,
    spend,
    wide::Wide,
    Squares, Statement, BAD,
};
use crate::{Rational as Q, Result};
use num_traits::{One, Pow, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::{
    cmp::Ordering,
    collections::{hash_map::DefaultHasher, HashMap, HashSet},
    hash::{Hash, Hasher},
};

/// The most cases, and the most that need a proof.
const POINTS: usize = 1 << 14;
const OPEN: usize = 64;

/// A bound for one case.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CaseBound {
    pub value: String,
    pub proof: Squares,
}

struct Group {
    unknowns: Vec<usize>,
    low: Option<Q>,
    high: Option<Q>,
    /// The most different values that some best point has inside the range.
    inner: usize,
}

pub(super) struct Levels {
    s: Statement<Wide>,
    groups: Vec<Group>,
    /// Unknown y is a + b * x, as (y, a, x, b). Later ones are used first.
    written: Vec<(usize, Q, usize, Q)>,
}

/// The question as one about one group with a fixed sum.
pub(super) struct Sums {
    /// The unknowns of the group in terms of those of the question.
    pub unknowns: Vec<Poly>,
    pub ends: [Q; 2],
    pub sum: Q,
    /// The multiples of its elementary symmetric sums in the objective.
    pub parts: Vec<Q>,
}

/// A number, or an unknown of the case.
#[derive(Clone)]
enum Place {
    Fixed(Q),
    Open(usize),
}

struct Case {
    at: Vec<Place>,
    /// Only rows that leave something open, or the value of the case.
    s: std::result::Result<Statement, Q>,
}

/// The best value with a point that has it.
pub(super) struct Best {
    pub value: Poly,
    pub field: Field,
    pub point: Vec<Poly>,
    pub cases: Vec<CaseBound>,
}

/// The constant and the factors of a polynomial of degree one.
fn line(p: &Wide) -> Option<(Q, Vec<(usize, Q)>)> {
    let (mut constant, mut terms) = (Q::zero(), vec![]);
    for (m, c) in &p.0 {
        match m[..] {
            [] => constant = c.clone(),
            [(i, 1)] => terms.push((i, c.clone())),
            _ => return None,
        }
    }
    Some((constant, terms))
}

/// The polynomial a + b * x.
fn straight(a: &Q, x: usize, b: &Q) -> Wide {
    let mut out = Wide::constant(a.clone());
    out.add(vec![(x, 1)], b.clone());
    out
}

/// Write `by` for unknown y.
fn replace(p: &mut Wide, y: usize, by: &Wide, left: &mut usize) -> Result<()> {
    spend(left, p.0.len())?;
    let has = |m: &Term| m.iter().any(|x| x.0 == y);
    if !p.0.keys().any(has) {
        return Ok(());
    }
    let mut out = Wide::default();
    for (m, c) in std::mem::take(&mut p.0) {
        let k = m.iter().find(|x| x.0 == y).map_or(0, |x| x.1);
        let rest: Term = m.into_iter().filter(|x| x.0 != y).collect();
        let mut own = Wide::default();
        own.add(rest, c);
        for _ in 0..k {
            own = own.product(by, left)?;
        }
        out.combine(&own, &Q::one());
    }
    *p = out;
    Ok(())
}

fn hash(x: &impl Hash) -> u64 {
    let mut h = DefaultHasher::new();
    x.hash(&mut h);
    h.finish()
}

/// All ways to write n as a sum of k positive numbers, the largest first.
fn partitions(n: usize, k: usize) -> Vec<Vec<usize>> {
    fn go(n: usize, k: usize, most: usize, own: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if k == 0 {
            out.extend((n == 0).then(|| own.clone()));
            return;
        }
        if n < k || out.len() > POINTS {
            return;
        }
        for first in (n.div_ceil(k)..=most.min(n + 1 - k)).rev() {
            own.push(first);
            go(n - first, k - 1, first, own, out);
            own.pop();
        }
    }
    let mut out = vec![];
    go(n, k, n, &mut vec![], &mut out);
    out
}

type Rows = HashSet<(u8, Wide)>;

impl Levels {
    pub fn read(s: Statement<Wide>, left: &mut usize) -> Result<Option<Self>> {
        let size = s.names.len();
        let mut out = Self {
            s,
            groups: vec![],
            written: vec![],
        };
        let mut open = vec![true; size];
        // Two unknowns that share an equation of degree one count as one.
        while let Some((at, (c, terms))) = (out.s.equal.iter().enumerate())
            .find_map(|(i, p)| line(p).filter(|l| l.1.len() == 2).map(|l| (i, l)))
        {
            out.s.equal.swap_remove(at);
            let ((x, a), (y, b)) = (&terms[0], &terms[1]);
            open[*y] = false;
            out.write(*y, -c / b, *x, -a / b, left)?;
        }
        let ends = out.ends();
        let mut scaled = vec![false; size];
        let lines: Vec<_> = out.s.equal.iter().filter_map(line).collect();
        for (_, terms) in lines {
            if terms.iter().all(|x| !scaled[x.0]) && out.even(&terms, &ends, left)? {
                terms.iter().for_each(|x| scaled[x.0] = true);
            }
        }
        for i in (0..size).filter(|i| open[*i] && !scaled[*i]) {
            // One range is as good as another, so all go from zero to one.
            if let [Some(low), Some(high)] = &ends[i] {
                out.write(i, low.clone(), i, high - low, left)?;
            }
        }
        let ends = out.ends();
        out.s.equal.retain(|p| !p.0.is_empty());
        let (mut rows, mut marks) = (out.rows(), out.marks(left)?);
        let mut misses = 0;
        for i in (0..size).filter(|i| open[*i]) {
            let turns = !scaled[i] && ends[i].iter().all(Option::is_some);
            let mut found = None;
            for turned in [false, true].into_iter().take(1 + usize::from(turns)) {
                if turned {
                    out.write(i, Q::one(), i, -Q::one(), left)?;
                    (rows, marks) = (out.rows(), out.marks(left)?);
                }
                for (k, g) in out.groups.iter().enumerate() {
                    let first = g.unknowns[0];
                    if marks[first] != marks[i] || ends[first] != ends[i] {
                        continue;
                    }
                    if out.alike(&rows, first, i, left)? {
                        found = Some(k);
                        break;
                    }
                    misses += 1;
                }
                if found.is_some() {
                    break;
                }
            }
            if misses > 4 * size {
                return Ok(None);
            }
            match found {
                Some(k) => out.groups[k].unknowns.push(i),
                None => {
                    let [low, high] = ends[i].clone();
                    out.groups.push(Group {
                        unknowns: vec![i],
                        low,
                        high,
                        inner: 0,
                    });
                }
            }
        }
        // The ranges are kept with the groups.
        let mut least = std::mem::take(&mut out.s.least)
            .into_iter()
            .zip(std::mem::take(&mut out.s.strict));
        for (p, strict) in least
            .by_ref()
            .filter(|(p, _)| line(p).is_none_or(|l| l.1.len() != 1))
        {
            out.s.least.push(p);
            out.s.strict.push(strict);
        }
        let mut inner = vec![];
        for g in &out.groups {
            inner.push(out.inner(g, left)?);
        }
        out.groups
            .iter_mut()
            .zip(inner)
            .for_each(|(g, k)| g.inner = k);
        let fewer = out.groups.iter().any(|g| g.unknowns.len() > g.inner);
        Ok(fewer.then_some(out))
    }

    /// The ranges that rows with one unknown give.
    fn ends(&self) -> Vec<[Option<Q>; 2]> {
        let mut ends: Vec<[Option<Q>; 2]> = vec![[None, None]; self.s.names.len()];
        for (c, terms) in self.s.least.iter().filter_map(line) {
            let [(i, a)] = &terms[..] else { continue };
            let (end, side) = (-c / a, usize::from(a.is_negative()));
            let tighter = |old: &Q| if side == 0 { end > *old } else { end < *old };
            if ends[*i][side].as_ref().is_none_or(tighter) {
                ends[*i][side] = Some(end);
            }
        }
        ends
    }

    /// Write a + b * x for unknown y from now on.
    fn write(&mut self, y: usize, a: Q, x: usize, b: Q, left: &mut usize) -> Result<()> {
        if x == y && a.is_zero() && b.is_one() {
            return Ok(());
        }
        let by = straight(&a, x, &b);
        let s = &mut self.s;
        let rows = s.equal.iter_mut().chain(&mut s.least).chain(&mut s.apart);
        for p in rows.chain([&mut s.objective]) {
            replace(p, y, &by, left)?;
        }
        self.written.push((y, a, x, b));
        Ok(())
    }

    /// Make the weights and ranges of unknowns with a fixed weighted sum
    /// equal. False if they cannot be.
    fn even(
        &mut self,
        terms: &[(usize, Q)],
        ends: &[[Option<Q>; 2]],
        left: &mut usize,
    ) -> Result<bool> {
        let range = |(i, c): &(usize, Q)| {
            let mut own = ends[*i].clone().map(|e| e.map(|e| e * c));
            if c.is_negative() {
                own.reverse();
            }
            own
        };
        let ranges: Vec<[Option<Q>; 2]> = terms.iter().map(range).collect();
        let side = (0..2).find(|&k| ranges.iter().all(|r| r[k].is_some()));
        let start = |r: &[Option<Q>; 2]| side.and_then(|k| r[k].clone()).unwrap_or_default();
        let moved = |r: &[Option<Q>; 2]| r.clone().map(|e| e.map(|e| e - start(r)));
        if ranges.windows(2).any(|w| moved(&w[0]) != moved(&w[1])) {
            return Ok(false);
        }
        for ((i, c), r) in terms.iter().zip(&ranges) {
            self.write(*i, start(r) / c, *i, c.recip(), left)?;
        }
        Ok(true)
    }

    fn rows(&self) -> Rows {
        let s = &self.s;
        let equal = s.equal.iter().map(|p| (0, p.primitive(true)));
        let least = s.least.iter().zip(&s.strict);
        let least = least.map(|(p, s)| (1 + u8::from(*s), p.primitive(false)));
        equal
            .chain(least)
            .chain(s.apart.iter().map(|p| (3, p.primitive(true))))
            .collect()
    }

    /// Equal for unknowns that can change places.
    fn marks(&self, left: &mut usize) -> Result<Vec<u64>> {
        let mut out = vec![0u64; self.s.names.len()];
        let rows = self.rows();
        let all = rows.iter().map(|(tag, p)| (*tag, p));
        for (tag, p) in all.chain([(4, &self.s.objective)]) {
            spend(left, p.0.len())?;
            for (m, c) in &p.0 {
                let mut powers: Vec<u32> = m.iter().map(|x| x.1).collect();
                powers.sort_unstable();
                let base = hash(&(tag, p.0.len(), c, powers));
                for (i, k) in m {
                    out[*i] = out[*i].wrapping_add(hash(&(base, k)));
                }
            }
        }
        Ok(out)
    }

    /// Whether the question stays the same if two unknowns change places.
    fn alike(&self, rows: &Rows, a: usize, b: usize, left: &mut usize) -> Result<bool> {
        let to = |i: usize| {
            if i == a {
                b
            } else if i == b {
                a
            } else {
                i
            }
        };
        let power = |m: &Term, i: usize| m.iter().find(|x| x.0 == i).map_or(0, |x| x.1);
        let p = &self.s.objective;
        spend(left, p.0.len())?;
        for (m, c) in p.0.iter().filter(|(m, _)| power(m, a) != power(m, b)) {
            let mut other: Term = m.iter().map(|&(i, k)| (to(i), k)).collect();
            other.sort_unstable();
            if p.0.get(&other) != Some(c) {
                return Ok(false);
            }
        }
        for (tag, p) in rows {
            spend(left, p.0.len())?;
            if p.0.keys().any(|m| power(m, a) != power(m, b)) {
                let other = p.renamed(to).primitive(matches!(tag, 0 | 3));
                if !rows.contains(&(*tag, other)) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// How many sums k the rows and the objective ask for. A product of powers
    /// of total degree d with l unknowns gives products of sums whose second
    /// factor has an index of at most d / 2 and d - l.
    fn inner(&self, g: &Group, left: &mut usize) -> Result<usize> {
        let own: HashSet<usize> = g.unknowns.iter().copied().collect();
        let size = |m: &Term| {
            let inside = m.iter().filter(|x| own.contains(&x.0));
            inside.fold((0, 0), |(d, l), x| (d + x.1 as usize, l + 1))
        };
        let s = &self.s;
        spend(left, s.all().map(|p| p.0.len()).sum())?;
        let rows = s.equal.iter().chain(&s.least).chain(&s.apart);
        let rows = rows.flat_map(|p| p.0.keys()).map(|m| size(m).0);
        let goal = s.objective.0.keys().map(|m| {
            let (d, l) = size(m);
            (d / 2).min(d - l)
        });
        // The points with the same first sums must not go to infinity.
        let closed = match (&g.low, &g.high) {
            (Some(_), Some(_)) => 0,
            (None, None) => 2,
            _ => 1,
        };
        Ok(rows.chain(goal).max().unwrap_or(0).max(closed))
    }

    /// Every case, with equal unknowns made one.
    fn cases(&self, left: &mut usize) -> Result<Option<Vec<Case>>> {
        let choices: Vec<_> = self.groups.iter().map(Group::choices).collect();
        let count = choices
            .iter()
            .try_fold(1usize, |n, c| n.checked_mul(c.len()));
        let Some(count) = count.filter(|n| *n <= POINTS) else {
            return Ok(None);
        };
        let (mut out, mut open) = (vec![], 0);
        for k in 0..count {
            let (mut rest, mut at) = (k, vec![Place::Fixed(Q::zero()); self.s.names.len()]);
            let mut names = 0;
            for (g, c) in self.groups.iter().zip(&choices) {
                let (low, high, parts) = &c[rest % c.len()];
                rest /= c.len();
                let end = |e: &Option<Q>| Place::Fixed(e.clone().unwrap_or_default());
                let ends = std::iter::repeat_n(end(&g.low), *low)
                    .chain(std::iter::repeat_n(end(&g.high), *high));
                let inside = parts.iter().enumerate();
                let inside =
                    inside.flat_map(|(j, m)| std::iter::repeat_n(Place::Open(names + j), *m));
                g.unknowns
                    .iter()
                    .zip(ends.chain(inside))
                    .for_each(|(i, p)| at[*i] = p);
                names += parts.len();
            }
            if names > WIDTH {
                return Ok(None);
            }
            let Some(case) = self.case(at, names, left)? else {
                continue;
            };
            open += usize::from(case.s.is_ok());
            if open > OPEN {
                return Ok(None);
            }
            out.push(case);
        }
        Ok(Some(out))
    }

    /// One case. None if it has no point.
    fn case(&self, mut at: Vec<Place>, names: usize, left: &mut usize) -> Result<Option<Case>> {
        spend(left, self.s.all().map(|p| 4 * p.0.len()).sum())?;
        let write = |p: &Wide| -> Result<Poly> {
            let mut out = Poly::default();
            for (m, c) in &p.0 {
                let (mut to, mut c) = (Monomial::ONE, c.clone());
                for (i, k) in m {
                    match &at[*i] {
                        Place::Fixed(q) => c *= Pow::pow(q, *k),
                        Place::Open(j) if to.degree() + k <= DEGREE => {
                            to = to.times(Monomial::power(*j, *k))
                        }
                        Place::Open(_) => return Err("degree limit".into()),
                    }
                }
                out.add(to, c);
            }
            Ok(out)
        };
        let all = |list: &[Wide]| list.iter().map(write).collect::<Result<Vec<_>>>();
        let mut s = Statement {
            names: (0..names).map(|j| format!("y{j}")).collect(),
            equal: all(&self.s.equal)?,
            least: all(&self.s.least)?,
            strict: self.s.strict.clone(),
            apart: all(&self.s.apart)?,
            objective: write(&self.s.objective)?,
            open: vec![],
            exact: vec![],
            ..Statement::default()
        };
        let mut first = 0;
        for g in &self.groups {
            let own = g.unknowns.iter().filter_map(|i| match at[*i] {
                Place::Open(j) => Some(j + 1),
                Place::Fixed(_) => None,
            });
            let next = own.max().unwrap_or(first).max(first);
            for y in (first..next).map(Poly::unknown) {
                let low = g.low.iter().map(|l| y.minus(&Poly::constant(l.clone())));
                let high = g.high.iter().map(|h| Poly::constant(h.clone()).minus(&y));
                for p in low.chain(high) {
                    s.least.push(p);
                    s.strict.push(false);
                }
            }
            first = next;
        }
        // An equation of degree one in one unknown fixes it.
        loop {
            let single = |p: &Poly| {
                let mut terms = p.0.iter().filter(|x| *x.0 != Monomial::ONE);
                let (m, c) = terms.next().filter(|x| x.0.degree() == 1)?;
                let none = terms.next().is_none();
                none.then(|| (m.powers().next().unwrap().0, -p.get(Monomial::ONE) / c))
            };
            let Some((j, value)) = s.equal.iter().find_map(single) else {
                break;
            };
            let by = Poly::constant(value.clone());
            for p in s.rows_mut() {
                *p = p.substitute(j, &by, left)?;
            }
            for p in at
                .iter_mut()
                .filter(|p| matches!(p, Place::Open(i) if *i == j))
            {
                *p = Place::Fixed(value.clone());
            }
        }
        // Rows between numbers are settled.
        let fixed = |p: &Poly| (p.degree() == 0).then(|| p.get(Monomial::ONE));
        let least = s.least.iter().zip(&s.strict);
        let fails = s.equal.iter().filter_map(fixed).any(|q| !q.is_zero())
            || s.apart.iter().filter_map(fixed).any(|q| q.is_zero())
            || least
                .filter_map(|(p, strict)| Some((fixed(p)?, *strict)))
                .any(|(q, strict)| q.is_negative() || strict && q.is_zero());
        if fails {
            return Ok(None);
        }
        s.equal.retain(|p| p.degree() > 0);
        s.apart.retain(|p| p.degree() > 0);
        let list = std::mem::take(&mut s.least)
            .into_iter()
            .zip(std::mem::take(&mut s.strict));
        (s.least, s.strict) = list.filter(|x| x.0.degree() > 0).unzip();
        let closed = at.iter().all(|p| matches!(p, Place::Fixed(_)));
        let s = if closed {
            Err(s.objective.get(Monomial::ONE))
        } else {
            Ok(s)
        };
        Ok(Some(Case { at, s }))
    }

    /// The least value and a point that has it, with bounds for all cases.
    pub fn best(&self, left: &mut usize) -> Result<Option<Best>> {
        let Some(cases) = self.cases(left)? else {
            return Ok(None);
        };
        let mut best: Option<(f64, Field, Poly, Vec<Poly>)> = None;
        let mut bounds = vec![];
        let mut offer = |field: &Field, value: &Poly, at: &[Place], y: &[Poly]| {
            let near = field.float(value);
            if best
                .as_ref()
                .is_none_or(|b| near < b.0 - 1e-9 * b.0.abs().max(1.0))
            {
                let own = |p: &Place| match p {
                    Place::Fixed(q) => Poly::constant(q.clone()),
                    Place::Open(j) => y[*j].clone(),
                };
                best = Some((
                    near,
                    field.clone(),
                    value.clone(),
                    at.iter().map(own).collect(),
                ));
            }
        };
        let mut rest = cases.iter().filter(|c| c.s.is_ok()).count();
        for c in &cases {
            match &c.s {
                Err(value) => offer(
                    &Field::default(),
                    &Poly::constant(value.clone()),
                    &c.at,
                    &[],
                ),
                Ok(s) => {
                    // Every open case may use its part of the work.
                    let found = super::lend(left, rest + 1, |left| s.solve(left));
                    rest -= 1;
                    let Ok(Some(Found {
                        value,
                        field,
                        point,
                        proof,
                    })) = found
                    else {
                        return Ok(None);
                    };
                    if let Some(y) = point {
                        offer(&field, &value, &c.at, &y);
                    }
                    bounds.push(CaseBound {
                        value: field.write(&value),
                        proof,
                    });
                }
            }
        }
        let Some((_, field, value, mut point)) = best else {
            return Ok(None);
        };
        for (y, a, x, b) in self.written.iter().rev() {
            let mut p = Poly::constant(a.clone());
            p.combine(&point[*x], b);
            point[*y] = p;
        }
        Ok(Some(Best {
            value,
            field,
            point,
            cases: bounds,
        }))
    }

    /// Proofs that no case is below a value.
    pub fn above(&self, value: &Q, left: &mut usize) -> Result<Option<Vec<CaseBound>>> {
        let Some(cases) = self.cases(left)? else {
            return Ok(None);
        };
        let mut bounds = vec![];
        let mut rest = cases.iter().filter(|c| c.s.is_ok()).count();
        for c in &cases {
            let s = match &c.s {
                Err(own) if own < value => return Ok(None),
                Err(_) => continue,
                Ok(s) => s,
            };
            let found = super::lend(left, rest + 1, |left| s.above(value, left));
            rest -= 1;
            let Ok(Some(found)) = found else {
                return Ok(None);
            };
            let far = found.value.minus(&Poly::constant(value.clone()));
            if found.field.sign(&far).is_none_or(Ordering::is_lt) {
                return Ok(None);
            }
            bounds.push(CaseBound {
                value: found.field.write(&found.value),
                proof: found.proof,
            });
        }
        Ok(Some(bounds))
    }

    /// The question for a proof that needs no cases: unknowns of one group are
    /// at an end or share one value.
    pub fn sums(&self, left: &mut usize) -> Result<Sums> {
        let [g] = &self.groups[..] else {
            return Err(refused("a bound for several groups of alike unknowns"));
        };
        let n = g.unknowns.len();
        let fixed = |p: &Wide| {
            let (c, terms) = line(p)?;
            let by = &terms.first()?.1;
            let all = terms.len() == n && terms.iter().all(|t| t.1 == *by);
            all.then(|| -c / by)
        };
        let sum = self.s.equal.iter().find_map(fixed);
        let sum = sum.ok_or_else(|| refused("a bound for alike unknowns without a fixed sum"))?;
        // The others at one end leave this for an unknown.
        let far = |end: &Q| &sum - end * Q::from_integer((n - 1).into());
        let ends = match (&g.low, &g.high) {
            (Some(low), Some(high)) => [low.clone(), high.clone()],
            (Some(low), None) => [low.clone(), far(low)],
            (None, Some(high)) => [far(high), high.clone()],
            _ => return Err(refused("a bound for alike unknowns without an end")),
        };
        let unknown = |i: &usize| {
            let own = self.written.iter().filter(|w| w.0 == *i && w.2 == *i);
            own.fold(Poly::unknown(*i), |mut p, (_, a, _, b)| {
                p.add(Monomial::ONE, -a);
                p.scaled(&b.recip())
            })
        };
        // At points with j unknowns apart from zero the later sums are zero, so
        // these points give one multiple after the other.
        let at: HashMap<usize, usize> = (g.unknowns.iter().enumerate())
            .map(|(k, i)| (*i, k))
            .collect();
        let mut parts = vec![];
        for j in 1..=n {
            spend(left, self.s.objective.0.len())?;
            let count = Q::from_integer((j - 1).into());
            let one = Q::from_integer((1 + u8::from(sum == count)).into());
            let mut x = vec![one.clone(); j - 1];
            x.push(&sum - one * count);
            let term = |(m, c): (&Term, &Q)| {
                m.iter().try_fold(c.clone(), |c, (i, k)| {
                    Some(c * Pow::pow(x.get(*at.get(i)?)?, *k))
                })
            };
            let mut value: Q = self.s.objective.0.iter().filter_map(term).sum();
            let mut sums = vec![Q::one()];
            for x in &x {
                sums.push(Q::zero());
                for k in (1..sums.len()).rev() {
                    let more = x * &sums[k - 1];
                    sums[k] += more;
                }
            }
            for (c, e) in parts.iter().zip(&sums) {
                value -= c * e;
            }
            // The first sum is the same everywhere.
            if j == 1 {
                parts = vec![value, Q::zero()];
            } else {
                parts.push(value / &sums[j]);
            }
        }
        Ok(Sums {
            unknowns: g.unknowns.iter().map(unknown).collect(),
            ends,
            sum,
            parts,
        })
    }

    /// Points of every case, as numbers for all unknowns.
    pub fn samples(&self, dice: &mut Dice, left: &mut usize) -> Result<Vec<Vec<f64>>> {
        let mut out = vec![];
        for c in self.cases(left)?.into_iter().flatten() {
            let open = match &c.s {
                Err(_) => vec![vec![]],
                Ok(s) => Finder::plain(s).samples(dice, left)?,
            };
            for y in open {
                let own = |p: &Place| match p {
                    Place::Fixed(q) => float(q),
                    Place::Open(j) => y[*j],
                };
                let mut x: Vec<f64> = c.at.iter().map(own).collect();
                for (to, a, from, b) in self.written.iter().rev() {
                    x[*to] = float(a) + float(b) * x[*from];
                }
                out.push(x);
            }
        }
        Ok(out)
    }

    /// Whether every case has at least this value.
    pub fn proves(
        &self,
        field: &Field,
        value: &Poly,
        bounds: &[CaseBound],
        left: &mut usize,
    ) -> Result<bool> {
        let Some(cases) = self.cases(left)? else {
            return Ok(false);
        };
        let mut bounds = bounds.iter();
        for c in &cases {
            let mut field = field.clone();
            let own = match &c.s {
                Err(own) => Poly::constant(own.clone()),
                Ok(s) => {
                    let bound = bounds.next().ok_or(BAD)?;
                    let own = field.read(&bound.value)?;
                    if !s.proves(field.clone(), &own, &bound.proof, left)? {
                        return Ok(false);
                    }
                    own
                }
            };
            if field.sign(&own.minus(value)).is_none_or(Ordering::is_lt) {
                return Ok(false);
            }
        }
        Ok(!cases.is_empty() && bounds.next().is_none())
    }
}

/// How many unknowns are at the lower end, at the upper end, and how often
/// each value inside occurs.
type Choice = (usize, usize, Vec<usize>);

impl Group {
    fn choices(&self) -> Vec<Choice> {
        let n = self.unknowns.len();
        let k = self.inner.min(n);
        let most = |end: &Option<Q>, n: usize| if end.is_some() { n } else { 0 };
        let mut out = vec![];
        // With fewer than k inside, others at an end can count as inside.
        for a in 0..=most(&self.low, n - k) {
            for b in 0..=most(&self.high, n - k - a) {
                let parts = if k == 0 && a + b < n {
                    vec![]
                } else {
                    partitions(n - a - b, k)
                };
                out.extend(parts.into_iter().map(|p| (a, b, p)));
            }
        }
        out
    }
}
