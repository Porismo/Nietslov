//! An exact point that attains a bound. Unknowns that only occur through equal
//! sums over several copies are coordinates of points. A positive semidefinite
//! table of dot products, of rank at most the number of copies, proves that
//! such points exist without writing down their coordinates.
use super::{spend, surd::Surd, Poly, System};
use crate::{goal::PointTable, Rational as Q, Result};
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// Rational multiples of square roots of distinct square-free integers.
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct Roots(BTreeMap<u64, Q>);

// n = s * s * d with d square-free.
fn square_free(n: &crate::Int) -> Option<(u64, u64)> {
    let mut n = n.to_u64().filter(|n| *n > 0 && *n < 1 << 40)?;
    let (mut s, mut d, mut p) = (1, 1, 2);
    while p * p <= n {
        while n % (p * p) == 0 {
            n /= p * p;
            s *= p;
        }
        if n % p == 0 {
            n /= p;
            d *= p;
        }
        p += 1;
    }
    Some((s, d * n))
}

impl Roots {
    pub fn rational(q: Q) -> Self {
        Self::root(q, 1)
    }
    fn root(q: Q, d: u64) -> Self {
        let mut x = Self::default();
        x.add(d, q);
        x
    }
    /// The nonnegative square root of a rational number.
    fn sqrt(q: &Q) -> Option<Self> {
        if q.is_zero() {
            return Some(Self::default());
        }
        let (s, d) = square_free(&(q.numer() * q.denom()))?;
        Some(Self::root(Q::from_integer(s.into()) / q.denom(), d))
    }
    fn add(&mut self, d: u64, q: Q) {
        let x = self.0.entry(d).or_insert_with(Q::zero);
        *x += q;
        if x.is_zero() {
            self.0.remove(&d);
        }
    }
    fn plus(&mut self, o: &Self, scale: &Q) {
        for (d, q) in &o.0 {
            self.add(*d, q * scale);
        }
    }
    fn times(&self, o: &Self) -> Option<Self> {
        let mut out = Self::default();
        for (d, a) in &self.0 {
            for (e, b) in &o.0 {
                let (s, f) = square_free(&(crate::Int::from(*d) * *e))?;
                out.add(f, a * b * Q::from_integer(s.into()));
            }
        }
        Some(out)
    }
    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }
    // Decide mixed signs only where one root is involved.
    fn positive(&self) -> Option<bool> {
        if self.0.is_empty() {
            return Some(false);
        }
        if self.0.values().all(Signed::is_positive) {
            return Some(true);
        }
        if self.0.values().all(Signed::is_negative) {
            return Some(false);
        }
        self.surd().map(|s| s.is_positive())
    }
    pub fn surd(&self) -> Option<Surd> {
        let one = self.0.get(&1).cloned().unwrap_or_else(Q::zero);
        let mut other = self.0.iter().filter(|x| *x.0 != 1);
        let x = other.next().map(|(d, q)| (*d, q.clone()));
        if other.next().is_some() {
            return None;
        }
        Some(x.map_or_else(|| one.clone().into(), |(d, q)| Surd::new(one.clone(), q, d)))
    }
    pub fn from_surd(s: &Surd) -> Self {
        let (a, b, d) = s.parts();
        let mut x = Self::rational(a.clone());
        if d > 0 {
            x.add(d, b.clone());
        }
        x
    }
    pub fn read(s: &str) -> Result<Self> {
        let number = crate::goal::projection::number;
        let bad = "invalid number";
        let mut x = Self::default();
        if s == "0" {
            return Ok(x);
        }
        for part in s.split(" + ") {
            let (q, d) = match part.split_once("*sqrt(") {
                Some((q, d)) => (
                    q,
                    d.strip_suffix(')')
                        .and_then(|d| d.parse().ok())
                        .ok_or(bad)?,
                ),
                None => (part, 1),
            };
            let q = number(q)?;
            if q.is_zero() || x.0.contains_key(&d) || square_free(&d.into()) != Some((1, d)) {
                return Err(bad.into());
            }
            x.add(d, q);
        }
        Ok(x)
    }
    // Prefer short exact forms close to the number.
    fn near(x: f64, roots: &[u64], left: &mut usize) -> Result<Self> {
        let short = |q: &Q, limit: u64| q.denom().bits() + q.numer().bits() <= limit;
        let q = super::search::rational(x, 1e-9);
        if short(&q, 26) {
            return Ok(Self::rational(q));
        }
        let r = super::search::rational(x * x, 1e-9);
        if short(&r, 30) {
            if let Some(mut y) = Self::sqrt(&r) {
                if x < 0.0 {
                    y.0.values_mut().for_each(|q| *q = -&*q);
                }
                return Ok(y);
            }
        }
        for &d in roots {
            let s = super::search::recognize(x, d, 1e-9, left)?;
            if s.root() > 0 {
                return Ok(Self::from_surd(&s));
            }
        }
        Ok(Self::rational(q))
    }
}

impl std::fmt::Display for Roots {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.0.is_empty() {
            return write!(f, "0");
        }
        for (i, (d, q)) in self.0.iter().enumerate() {
            if i > 0 {
                write!(f, " + ")?;
            }
            if *d == 1 {
                write!(f, "{q}")?;
            } else {
                write!(f, "{q}*sqrt({d})")?;
            }
        }
        Ok(())
    }
}

/// `axes[k][i]` is coordinate k of point i.
pub(super) struct Copies {
    axes: Vec<Vec<usize>>,
}

/// The axes of some points and the products of each two of them.
type Table = (Vec<Vec<usize>>, Vec<Vec<Surd>>);

pub(super) struct Point {
    values: BTreeMap<usize, Roots>,
    tables: Vec<Table>,
}

/// A term of a piece by row, unknowns and coefficient.
type Term = (usize, usize, usize, String);

impl System {
    fn all(&self) -> impl Iterator<Item = &Poly> {
        self.equal
            .iter()
            .chain(&self.least)
            .chain(&self.apart)
            .chain([&self.objective])
    }

    /// Groups of pieces that every row treats alike and only by squares and
    /// products inside each piece.
    fn copies(&self, left: &mut usize) -> Result<Vec<Copies>> {
        let parts = self.parts();
        let mut flat: BTreeSet<usize> = (0..self.width())
            .filter(|&v| v >= self.given || self.nonnegative[v])
            .map(|v| parts[v])
            .collect();
        let mut terms: BTreeMap<usize, Vec<Term>> = BTreeMap::new();
        for (r, p) in self.all().enumerate() {
            spend(left, p.len())?;
            for (m, c) in p {
                let (a, b) = match m[..] {
                    [] => continue,
                    [(v, 2)] => (v, v),
                    [(v, 1), (w, 1)] => (v, w),
                    _ => {
                        flat.insert(parts[m[0].0]);
                        continue;
                    }
                };
                terms
                    .entry(parts[a])
                    .or_default()
                    .push((r, a, b, c.to_string()));
            }
        }
        let mut groups: BTreeMap<Vec<Term>, Vec<Vec<usize>>> = BTreeMap::new();
        for (part, terms) in terms {
            if flat.contains(&part) {
                continue;
            }
            // Sort unknowns by how the rows see them, not by name.
            let mut color: BTreeMap<usize, u64> =
                terms.iter().flat_map(|t| [(t.1, 0), (t.2, 0)]).collect();
            for _ in 0..4 {
                spend(left, terms.len() * 2)?;
                let mut seen: BTreeMap<usize, Vec<(usize, u64, bool, &String)>> = BTreeMap::new();
                for (r, a, b, c) in &terms {
                    seen.entry(*a).or_default().push((*r, color[b], a == b, c));
                    if a != b {
                        seen.entry(*b).or_default().push((*r, color[a], false, c));
                    }
                }
                let mut next = BTreeMap::new();
                for (v, mut s) in seen {
                    s.sort();
                    let mut h = 0xcbf2_9ce4_8422_2325u64;
                    for byte in format!("{:?}{:?}", color[&v], s).bytes() {
                        h = (h ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3);
                    }
                    next.insert(v, h);
                }
                color = next;
            }
            let mut order: Vec<usize> = color.keys().copied().collect();
            order.sort_by_key(|v| (color[v], *v));
            let place: BTreeMap<usize, usize> =
                order.iter().enumerate().map(|(i, v)| (*v, i)).collect();
            let mut shape: Vec<_> = terms
                .into_iter()
                .map(|(r, a, b, c)| (r, place[&a].min(place[&b]), place[&a].max(place[&b]), c))
                .collect();
            shape.sort();
            groups.entry(shape).or_default().push(order);
        }
        Ok(groups
            .into_values()
            .filter(|axes| axes.len() > 1)
            .map(|axes| Copies { axes })
            .collect())
    }

    /// Round a numeric point to one that satisfies every row exactly.
    pub(super) fn exact(&self, x: &[f64], value: &Surd, left: &mut usize) -> Result<Option<Point>> {
        let copies = self.copies(left)?;
        let mut roots = vec![];
        if value.root() > 0 {
            roots.push(value.root());
        }
        for d in [2, 3, 5, 6, 7, 10] {
            if !roots.contains(&d) {
                roots.push(d);
            }
        }
        // Two unknowns can be the two roots of one short quadratic.
        let mut pairs: BTreeMap<usize, Roots> = BTreeMap::new();
        let short = |q: &Q| q.numer().bits() + q.denom().bits() <= 26;
        let near = |v: f64| super::search::rational(v, 1e-9);
        spend(left, self.given * self.given)?;
        for i in 0..self.given {
            for j in (i + 1..self.given).filter(|&j| (x[i] - x[j]).abs() > 1e-6) {
                let (s, p) = (near(x[i] + x[j]), near(x[i] * x[j]));
                if !short(&s) || !short(&p) || short(&near(x[i])) || short(&near(x[i] * x[i])) {
                    continue;
                }
                let half = &s / Q::from_integer(2.into());
                let Some(r) = Roots::sqrt(&(&half * &half - p)) else {
                    continue;
                };
                let Some(&d) = r.0.keys().next().filter(|d| **d != 1) else {
                    continue;
                };
                if !roots.contains(&d) {
                    roots.insert(0, d);
                }
                for (v, up) in [(i, x[i] > x[j]), (j, x[j] > x[i])] {
                    let mut y = Roots::rational(half.clone());
                    y.plus(&r, &Q::from_integer(if up { 1 } else { -1 }.into()));
                    pairs.entry(v).or_insert(y);
                }
            }
        }
        let mut centered = x.to_vec();
        for axis in copies.iter().flat_map(|c| &c.axes) {
            let mean = axis.iter().map(|&v| x[v]).sum::<f64>() / axis.len() as f64;
            axis.iter().for_each(|&v| centered[v] -= mean);
        }
        for (use_tables, x) in [(false, x), (true, x), (true, &centered[..])] {
            if use_tables && copies.is_empty() {
                break;
            }
            let mut p = Point {
                values: BTreeMap::new(),
                tables: vec![],
            };
            let mut inside = BTreeSet::new();
            if use_tables {
                for c in &copies {
                    let m = c.axes[0].len();
                    let mut table = vec![vec![Surd::zero(); m]; m];
                    for i in 0..m {
                        for j in 0..=i {
                            let g: f64 = c.axes.iter().map(|a| x[a[i]] * x[a[j]]).sum();
                            let g = Roots::near(g, &roots, left)?.surd();
                            let g = g.unwrap_or_else(Surd::zero);
                            table[i][j] = g.clone();
                            table[j][i] = g;
                        }
                    }
                    inside.extend(c.axes.iter().flatten().copied());
                    p.tables.push((c.axes.clone(), table));
                }
            }
            for v in (0..self.given).filter(|v| !inside.contains(v)) {
                let y = match pairs.get(&v) {
                    Some(y) => y.clone(),
                    None => Roots::near(x[v], &roots, left)?,
                };
                p.values.insert(v, y);
            }
            if self.attains(&mut p, value, left)? {
                return Ok(Some(p));
            }
        }
        Ok(None)
    }

    /// Fill in the named sums, then check every row and the objective.
    pub(super) fn attains(&self, p: &mut Point, value: &Surd, left: &mut usize) -> Result<bool> {
        let mut dots: BTreeMap<(usize, usize), (usize, usize, usize)> = BTreeMap::new();
        for (t, (axes, table)) in p.tables.iter().enumerate() {
            let m = table.len();
            spend(left, m.pow(3) + m * m * axes.len())?;
            if !semidefinite(table, axes.len()) {
                return Ok(false);
            }
            for (k, axis) in axes.iter().enumerate() {
                for i in 0..m {
                    for j in 0..m {
                        // Only the first copy carries the whole sum.
                        let at = if k == 0 { t } else { usize::MAX };
                        dots.insert((axis[i], axis[j]), (at, i, j));
                    }
                }
            }
        }
        let evaluate = |p: &Point, q: &Poly| -> Option<Roots> {
            let mut sum = Roots::default();
            for (m, c) in q {
                let mut y = Roots::from_surd(c);
                let pair = match m[..] {
                    [(v, 2)] => dots.get(&(v, v)),
                    [(v, 1), (w, 1)] => dots.get(&(v, w)),
                    _ => None,
                };
                if let Some(&(t, i, j)) = pair {
                    if t == usize::MAX {
                        continue;
                    }
                    y = y.times(&Roots::from_surd(&p.tables[t].1[i][j]))?;
                } else {
                    for &(v, k) in m {
                        let x = p.values.get(&v)?;
                        for _ in 0..k {
                            y = y.times(x)?;
                        }
                    }
                }
                sum.plus(&y, &Q::one());
            }
            Some(sum)
        };
        spend(left, self.all().map(Poly::len).sum::<usize>() * 4)?;
        for (i, name) in self.names.iter().enumerate() {
            let Some(v) = evaluate(p, name) else {
                return Ok(false);
            };
            p.values.insert(self.given + i, v);
        }
        for (v, x) in &p.values {
            let ok = if self.positive[*v] {
                x.positive() == Some(true)
            } else {
                !self.nonnegative[*v] || x.is_zero() || x.positive() == Some(true)
            };
            if !ok {
                return Ok(false);
            }
        }
        for (i, q) in self.equal.iter().enumerate() {
            let free = self.scale == Some(i) && !self.tied;
            if !free && !evaluate(p, q).is_some_and(|x| x.is_zero()) {
                return Ok(false);
            }
        }
        for (q, strict) in self.least.iter().zip(&self.strict) {
            let Some(x) = evaluate(p, q) else {
                return Ok(false);
            };
            if x.positive() != Some(true) && (*strict || !x.is_zero()) {
                return Ok(false);
            }
        }
        for q in &self.apart {
            if evaluate(p, q).is_none_or(|x| x.is_zero()) {
                return Ok(false);
            }
        }
        Ok(evaluate(p, &self.objective).and_then(|x| x.surd()).as_ref() == Some(value))
    }

    /// Read a stated point. The tables must match groups found here again.
    pub(super) fn stated(
        &self,
        vars: &[String],
        example: &BTreeMap<String, String>,
        tables: &[PointTable],
        left: &mut usize,
    ) -> Result<Option<Point>> {
        let mut p = Point {
            values: BTreeMap::new(),
            tables: vec![],
        };
        let id: BTreeMap<&String, usize> = vars.iter().enumerate().map(|(i, v)| (v, i)).collect();
        for (v, x) in example {
            let Some(&i) = id.get(v) else {
                return Ok(None);
            };
            p.values.insert(i, Roots::read(x)?);
        }
        let mut inside = BTreeSet::new();
        if !tables.is_empty() {
            let copies = self.copies(left)?;
            if copies.len() != tables.len() {
                return Ok(None);
            }
            for (c, t) in copies.into_iter().zip(tables) {
                let names: Vec<Vec<String>> = c
                    .axes
                    .iter()
                    .map(|a| a.iter().map(|&v| vars[v].clone()).collect())
                    .collect();
                let m = c.axes[0].len();
                if names != t.coordinates
                    || t.products.len() != m
                    || t.products.iter().any(|r| r.len() != m)
                {
                    return Ok(None);
                }
                let table = t
                    .products
                    .iter()
                    .map(|r| r.iter().map(|x| Surd::read(x)).collect())
                    .collect::<Result<Vec<Vec<_>>>>()?;
                inside.extend(c.axes.iter().flatten().copied());
                p.tables.push((c.axes, table));
            }
        }
        let whole = (0..self.given).all(|v| inside.contains(&v) != p.values.contains_key(&v));
        Ok(whole.then_some(p))
    }
}

impl Point {
    pub fn write(&self, vars: &[String]) -> (BTreeMap<String, String>, Vec<PointTable>) {
        let example = self
            .values
            .range(..vars.len())
            .map(|(v, x)| (vars[*v].clone(), x.to_string()))
            .collect();
        let tables = self
            .tables
            .iter()
            .map(|(axes, t)| PointTable {
                coordinates: axes
                    .iter()
                    .map(|a| a.iter().map(|&v| vars[v].clone()).collect())
                    .collect(),
                products: t
                    .iter()
                    .map(|r| r.iter().map(ToString::to_string).collect())
                    .collect(),
            })
            .collect();
        (example, tables)
    }
}

// Symmetric elimination: no negative pivot and at most `rank` positive ones.
fn semidefinite(table: &[Vec<Surd>], rank: usize) -> bool {
    let mut a = table.to_vec();
    let n = a.len();
    if (0..n).any(|i| (0..i).any(|j| a[i][j] != a[j][i])) {
        return false;
    }
    let root = a
        .iter()
        .flatten()
        .map(Surd::root)
        .find(|d| *d > 0)
        .unwrap_or(0);
    if a.iter().flatten().any(|x| ![0, root].contains(&x.root())) {
        return false;
    }
    let mut pivots = 0;
    for k in 0..n {
        if a[k][k].is_negative() {
            return false;
        }
        if a[k][k].is_zero() {
            if a[k][k + 1..].iter().any(|x| !x.is_zero()) {
                return false;
            }
            continue;
        }
        pivots += 1;
        let row = a[k].clone();
        for i in k + 1..n {
            let f = &row[i] / &row[k];
            for j in k + 1..n {
                a[i][j] -= &f * &row[j];
            }
        }
    }
    pivots <= rank
}
