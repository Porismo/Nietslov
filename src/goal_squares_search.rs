//! Search for a sum of squares: solve a semidefinite program in floating
//! point, recognise a short value and the directions in which every solution
//! vanishes, then round inside what remains and solve the rows exactly.
use super::{
    ideal::Ideal,
    numeric::{spectrum, Aim, Entry, Outcome, Program},
    polynomial::{float, simplest, Monomial, Poly},
    semidefinite, spend, Statement,
};
use crate::{Int, Rational as Q, Result};
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Rows of the largest program that is still tried.
const ROWS: usize = 1500;
/// The prime 2^61 - 1.
const P: u64 = (1 << 61) - 1;

/// Combination of the monomials of one block.
type Row = Vec<(usize, Q)>;
type Cell = (usize, usize, usize);

struct Block {
    rows: Vec<usize>,
    factor: Poly,
    basis: Vec<Monomial>,
    // Normal forms of factor * basis[i] * basis[j] for i <= j.
    products: Vec<Poly>,
}

pub(super) struct Relaxation {
    blocks: Vec<Block>,
    claim: Poly,
    unit: Poly,
}

/// Squares by block: the rows, the polynomials and their matrix.
pub(super) type Certificate = Vec<(Vec<usize>, Vec<Poly>, Vec<Vec<Q>>)>;

pub(super) struct Numeric {
    pub bound: f64,
    pub other: f64,
    pub converged: bool,
    pub moments: BTreeMap<Monomial, f64>,
    outcome: Outcome,
    scale: Vec<Vec<f64>>,
}

/// Vectors over the integers modulo two that leave every row unchanged when
/// the marked unknowns change sign. An equation may change sign as a whole.
fn sign_changes(s: &Statement, live: &[usize]) -> Vec<u128> {
    let mut rows: Vec<u128> = vec![];
    for p in s.least.iter().chain([&s.objective]) {
        rows.extend(p.0.keys().map(|m| m.signs()));
    }
    for p in &s.equal {
        let mut keys = p.0.keys().map(|m| m.signs());
        if let Some(first) = keys.next() {
            rows.extend(keys.map(|k| k ^ first));
        }
    }
    let mut pivots: Vec<(u32, u128)> = vec![];
    for mut r in rows {
        for (bit, q) in &pivots {
            if r >> bit & 1 == 1 {
                r ^= q;
            }
        }
        if r != 0 {
            let bit = 127 - r.leading_zeros();
            for (_, q) in &mut pivots {
                if *q >> bit & 1 == 1 {
                    *q ^= r;
                }
            }
            pivots.push((bit, r));
        }
    }
    live.iter()
        .map(|i| 4 * *i as u32)
        .filter(|b| pivots.iter().all(|(p, _)| p != b))
        .map(|b| {
            let tied = pivots.iter().filter(|(_, q)| q >> b & 1 == 1);
            tied.fold(1u128 << b, |g, (p, _)| g | 1 << p)
        })
        .collect()
}

fn index(i: usize, j: usize) -> usize {
    let (i, j) = (i.min(j), i.max(j));
    j * (j + 1) / 2 + i
}

impl Relaxation {
    /// Squares up to `degree`, times products of up to `level` inequality
    /// rows. None if a program would be too large or cannot say anything.
    pub fn new(
        s: &Statement,
        ideal: &mut Ideal,
        degree: u32,
        level: usize,
        power: u32,
        left: &mut usize,
    ) -> Result<Option<Self>> {
        let live = s.live();
        let weight = s.weight(power);
        if weight.degree() + s.objective.degree() > degree {
            return Ok(None);
        }
        let mut factors = vec![(vec![], Poly::constant(Q::one()))];
        let mut from = 0;
        for _ in 0..level {
            let until = factors.len();
            for k in from..until {
                let (rows, p): (Vec<usize>, Poly) = factors[k].clone();
                for i in rows.last().map_or(0, |i| i + 1)..s.least.len() {
                    let g = &s.least[i];
                    let new = g.degree() > 0 && !s.least[..i].contains(g);
                    if new && p.degree() + g.degree() <= degree {
                        let mut rows = rows.clone();
                        rows.push(i);
                        factors.push((rows, p.product(g, left)?));
                    }
                }
            }
            from = until;
        }
        let group = sign_changes(s, &live);
        let free = s.equal.iter().chain(&s.least).all(Poly::is_zero);
        let mut blocks: Vec<Block> = vec![];
        for (rows, factor) in factors {
            let Some(mut all) = ideal.standard(&live, (degree - factor.degree()) / 2, ROWS) else {
                return Ok(None);
            };
            if free {
                all = inside(all, &s.objective.times(&weight));
            }
            let mut parts: BTreeMap<u32, Vec<Monomial>> = BTreeMap::new();
            for m in all {
                let sign = |(k, g): (usize, &u128)| ((m.signs() & g).count_ones() & 1) << k;
                parts
                    .entry(group.iter().enumerate().map(sign).sum())
                    .or_default()
                    .push(m);
            }
            blocks.extend(parts.into_values().map(|basis| Block {
                rows: rows.clone(),
                factor: factor.clone(),
                basis,
                products: vec![],
            }));
        }
        let mut seen = BTreeSet::new();
        for b in &mut blocks {
            for j in 0..b.basis.len() {
                for i in 0..=j {
                    let m = b.basis[i].times(b.basis[j]);
                    let mut p = Poly::default();
                    p.shifted(&b.factor, m, &Q::one());
                    let p = ideal.reduce(&p, left)?;
                    seen.extend(p.0.keys().copied());
                    b.products.push(p);
                }
            }
            if seen.len() > ROWS {
                return Ok(None);
            }
        }
        let claim = ideal.reduce(&s.objective.times(&weight), left)?;
        let unit = ideal.reduce(&weight, left)?;
        if claim.0.keys().chain(unit.0.keys()).any(|m| !seen.contains(m)) {
            return Ok(None);
        }
        let mut out = Self {
            blocks,
            claim,
            unit,
        };
        out.drop_forced();
        Ok(Some(out))
    }

    // Where the right side is zero and only diagonal entries of one sign
    // occur, all of them are zero.
    fn drop_forced(&mut self) {
        let mut rows: BTreeMap<Monomial, Vec<(Cell, bool)>> = BTreeMap::new();
        for (k, b) in self.blocks.iter().enumerate() {
            for j in 0..b.basis.len() {
                for i in 0..=j {
                    for (m, c) in &b.products[index(i, j)].0 {
                        if !self.claim.0.contains_key(m) && !self.unit.0.contains_key(m) {
                            rows.entry(*m).or_default().push(((k, i, j), c.is_positive()));
                        }
                    }
                }
            }
        }
        let mut dead: BTreeSet<(usize, usize)> = BTreeSet::new();
        loop {
            let before = dead.len();
            for cells in rows.values_mut() {
                cells.retain(|((k, i, j), _)| !dead.contains(&(*k, *i)) && !dead.contains(&(*k, *j)));
                let one = cells.iter().all(|c| c.0 .1 == c.0 .2 && c.1 == cells[0].1);
                if one {
                    dead.extend(cells.iter().map(|c| (c.0 .0, c.0 .1)));
                }
            }
            if dead.len() == before {
                break;
            }
        }
        for (k, b) in self.blocks.iter_mut().enumerate() {
            let keep: Vec<_> = (0..b.basis.len()).filter(|i| !dead.contains(&(k, *i))).collect();
            if keep.len() < b.basis.len() {
                let mut products = vec![];
                for (at, &j) in keep.iter().enumerate() {
                    for &i in &keep[..=at] {
                        products.push(std::mem::take(&mut b.products[index(i, j)]));
                    }
                }
                b.products = products;
                b.basis = keep.iter().map(|&i| b.basis[i]).collect();
            }
        }
        self.blocks.retain(|b| !b.basis.is_empty());
    }

    pub fn rows(&self) -> usize {
        let keys = self.blocks.iter().flat_map(|b| &b.products);
        keys.flat_map(|p| p.0.keys()).collect::<BTreeSet<_>>().len()
    }

    fn whole(&self) -> Vec<Vec<Row>> {
        let one = |b: &Block| (0..b.basis.len()).map(|i| vec![(i, Q::one())]).collect();
        self.blocks.iter().map(one).collect()
    }

    /// Solve for the best bound. `size` is a typical size of each unknown.
    pub fn numeric(&self, size: &[f64], left: &mut usize) -> Result<Option<Numeric>> {
        let scale: Vec<Vec<f64>> = (self.blocks.iter())
            .map(|b| b.basis.iter().map(|m| m.at(size)).collect())
            .collect();
        let mut rows: BTreeMap<Monomial, BTreeMap<Cell, f64>> = BTreeMap::new();
        for m in self.claim.0.keys().chain(self.unit.0.keys()) {
            rows.entry(*m).or_default();
        }
        for (k, b) in self.blocks.iter().enumerate() {
            for j in 0..b.basis.len() {
                for i in 0..=j {
                    for (m, c) in &b.products[index(i, j)].0 {
                        rows.entry(*m).or_default().insert((k, i, j), float(c));
                    }
                }
            }
        }
        // One row with the unit gives the value in terms of the matrices.
        let Some(pivot) = self.unit.0.keys().next().copied() else {
            return Ok(None);
        };
        let head = float(&self.unit.get(pivot));
        let first = rows.remove(&pivot).unwrap();
        let gather = |row: &BTreeMap<Cell, f64>, by: f64| -> Vec<(usize, Vec<Entry>)> {
            let mut out: Vec<(usize, Vec<Entry>)> = vec![];
            for (&(k, i, j), v) in row {
                let v = v * by / scale[k][i] / scale[k][j];
                match out.last_mut() {
                    Some((b, list)) if *b == k => list.push((i, j, v)),
                    _ => out.push((k, vec![(i, j, v)])),
                }
            }
            out
        };
        let start = float(&self.claim.get(pivot)) / head;
        let mut program = Program {
            sizes: self.blocks.iter().map(|b| b.basis.len()).collect(),
            rows: vec![],
            right: vec![],
            cost: gather(&first, 1.0 / head),
        };
        let mut keys = vec![];
        for (m, mut row) in rows {
            let ratio = float(&self.unit.get(m)) / head;
            if ratio != 0.0 {
                for (c, v) in &first {
                    *row.entry(*c).or_default() -= ratio * v;
                }
            }
            let right = float(&self.claim.get(m)) - ratio * float(&self.claim.get(pivot));
            row.retain(|_, v| v.abs() > 1e-300);
            if row.is_empty() {
                if right.abs() > 1e-12 {
                    return Ok(None);
                }
                continue;
            }
            let by = m.at(size);
            let mut row = gather(&row, by);
            let top = (row.iter().flat_map(|r| &r.1)).fold(0.0f64, |a, e| a.max(e.2.abs()));
            row.iter_mut().flat_map(|r| &mut r.1).for_each(|e| e.2 /= top);
            program.rows.push(row);
            program.right.push(right * by / top);
            keys.push((m, top / by));
        }
        let o = program.solve(Aim::Least, 1e-9, 120, left)?;
        let mut moments = BTreeMap::from([(pivot, 1.0)]);
        for ((m, w), y) in keys.into_iter().zip(&o.y) {
            moments.insert(m, -y / w);
        }
        Ok(Some(Numeric {
            bound: start - o.primal,
            other: start - o.dual,
            converged: o.miss < 1e-4 && o.slack < 1e-4 && o.gap < 1e-3,
            moments,
            outcome: o,
            scale,
        }))
    }

    pub fn sizes(&self) -> Vec<usize> {
        self.blocks.iter().map(|b| b.basis.len()).collect()
    }

    /// Short values near the bound.
    pub fn guesses(&self, n: &Numeric) -> Vec<Q> {
        let v = n.bound;
        let mut values: Vec<Q> = vec![];
        for tolerance in [3e-8, 1e-6, 1e-5, 1e-4] {
            let t = tolerance * v.abs().max(1.0);
            if let Some(q) = simplest(v - t, v + t) {
                // A fraction this close by chance would have a larger one.
                let d = float(&Q::from_integer(q.denom().clone()));
                if d * d * t < 1.0 && !values.contains(&q) {
                    values.push(q);
                }
            }
        }
        values.truncate(3);
        values
    }

    /// An exact certificate for one of the values.
    pub fn exact(&self, n: &Numeric, values: &[Q], size: &[f64], left: &mut usize) -> Result<Option<(Q, Certificate)>> {
        let spread = n.outcome.ratios(&self.blocks);
        let mut tried = BTreeSet::new();
        for value in values {
            for (cut, tolerance) in cuts(&spread, true) {
                let Some(kernels) = kernels(&spread, &n.scale, cut, tolerance) else {
                    continue;
                };
                if !tried.insert((value.clone(), format!("{kernels:?}"))) {
                    continue;
                }
                let bases = self.whole().iter().zip(&kernels).map(|(b, k)| k.apply(b)).collect();
                if let Some(c) = self.round(value, bases, size, 0, left)? {
                    return Ok(Some((value.clone(), c)));
                }
            }
        }
        Ok(None)
    }

    /// Prove a value slightly below the bound. No direction vanishes there.
    pub fn below(&self, value: &Q, size: &[f64], left: &mut usize) -> Result<Option<Certificate>> {
        self.round(value, self.whole(), size, 4, left)
    }

    // Normal forms of all products of two basis polynomials, by monomial.
    fn table(&self, bases: &[Vec<Row>], left: &mut usize) -> Result<BTreeMap<Monomial, Vec<(Cell, Q)>>> {
        let mut out: BTreeMap<Monomial, Vec<(Cell, Q)>> = BTreeMap::new();
        for (k, (b, basis)) in self.blocks.iter().zip(bases).enumerate() {
            for (j, second) in basis.iter().enumerate() {
                let mut half: HashMap<usize, Poly> = HashMap::new();
                for (i, first) in basis[..=j].iter().enumerate() {
                    let mut p = Poly::default();
                    for (s, c) in first {
                        if !half.contains_key(s) {
                            let mut h = Poly::default();
                            for (t, d) in second {
                                let q = &b.products[index(*s, *t)];
                                spend(left, q.0.len())?;
                                h.combine(q, d);
                            }
                            half.insert(*s, h);
                        }
                        spend(left, half[s].0.len())?;
                        p.combine(&half[s], c);
                    }
                    for (m, c) in p.0 {
                        out.entry(m).or_default().push(((k, i, j), c));
                    }
                }
            }
        }
        Ok(out)
    }

    fn round(
        &self,
        value: &Q,
        bases: Vec<Vec<Row>>,
        size: &[f64],
        depth: usize,
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let mut target = self.claim.clone();
        target.combine(&self.unit, &-value);
        let table = self.table(&bases, left)?;
        if target.0.keys().any(|m| !table.contains_key(m)) {
            return Ok(None);
        }
        let mut cells: BTreeMap<Cell, usize> = BTreeMap::new();
        for row in table.values() {
            for (c, _) in row {
                let next = cells.len();
                cells.entry(*c).or_insert(next);
            }
        }
        let names: BTreeMap<usize, Cell> = cells.iter().map(|(c, i)| (*i, *c)).collect();
        // Off the diagonal an entry counts twice.
        let twice = |c: &Cell| if c.1 == c.2 { 1 } else { 2 };
        let mut system = System::default();
        for (m, row) in &table {
            let weigh = |(c, v): &(Cell, Q)| (cells[c], v * Q::from_integer(twice(c).into()));
            system.rows.push(row.iter().map(weigh).collect());
            system.right.push(target.get(*m));
        }
        let Some(order) = system.order(left)? else {
            return Ok(None);
        };
        let scale: Vec<Vec<f64>> = (self.blocks.iter().zip(&bases))
            .map(|(b, basis)| {
                let one = |row: &Row| {
                    let part = |(i, c): &(usize, Q)| (float(c) * b.basis[*i].at(size)).powi(2);
                    row.iter().map(part).sum::<f64>().sqrt().max(1e-9)
                };
                basis.iter().map(one).collect()
            })
            .collect();
        let mut program = Program {
            sizes: bases.iter().map(Vec::len).collect(),
            rows: vec![],
            right: vec![],
            cost: vec![],
        };
        if program.sizes.iter().all(|n| *n == 0) {
            return Ok(target.is_zero().then(Vec::new));
        }
        let lists: Vec<_> = table.values().collect();
        for &r in order.rows() {
            let mut row: Vec<(usize, Vec<Entry>)> = vec![];
            for ((k, i, j), v) in lists[r] {
                let v = float(v) / scale[*k][*i] / scale[*k][*j];
                match row.iter_mut().find(|b| b.0 == *k) {
                    Some((_, list)) => list.push((*i, *j, v)),
                    None => row.push((*k, vec![(*i, *j, v)])),
                }
            }
            let top = (row.iter().flat_map(|r| &r.1)).fold(0.0f64, |a, e| a.max(e.2.abs()));
            row.iter_mut().flat_map(|r| &mut r.1).for_each(|e| e.2 /= top);
            program.rows.push(row);
            program.right.push(float(&system.right[r]) / top);
        }
        let mut o = program.solve(Aim::Centre, 1e-10, 80, left)?;
        if o.miss > 1e-6 {
            // Without a cost the certificates may run off to infinity.
            let trace = |(k, n): (usize, &usize)| (k, (0..*n).map(|i| (i, i, 1.0)).collect());
            program.cost = program.sizes.iter().enumerate().map(trace).collect();
            let other = program.solve(Aim::Centre, 1e-10, 80, left)?;
            if other.miss < o.miss {
                o = other;
            }
        }
        if o.miss > 1e-4 {
            return Ok(None);
        }
        let spread = o.sizes(&program.sizes);
        let all = || spread.iter().flatten().map(|x| x.0);
        let lowest = all().fold(f64::INFINITY, f64::min);
        if o.miss < 1e-6 && lowest > 1e-9 {
            for bits in [6, 12, 20, 30, 44] {
                let unit: Int = Int::one() << bits;
                let mut x: BTreeMap<usize, Q> = BTreeMap::new();
                for (c, &(k, i, j)) in &names {
                    if !order.pivots.contains(c) {
                        let v = o.x[k][i * program.sizes[k] + j] / scale[k][i] / scale[k][j];
                        let v = (v * f64::from(bits).exp2()).round();
                        let Some(v) = num_traits::FromPrimitive::from_f64(v) else {
                            return Ok(None);
                        };
                        x.insert(*c, Q::new(v, unit.clone()));
                    }
                }
                system.fill(&order, &mut x, left)?;
                let gram: Vec<Vec<Vec<Q>>> = (program.sizes.iter().enumerate())
                    .map(|(k, &n)| {
                        let at = |i: usize, j: usize| {
                            let c = cells.get(&(k, i.min(j), i.max(j)));
                            c.and_then(|c| x.get(c)).cloned().unwrap_or_else(Q::zero)
                        };
                        (0..n).map(|i| (0..n).map(|j| at(i, j)).collect()).collect()
                    })
                    .collect();
                spend(left, program.sizes.iter().map(|n| n * n * n).sum())?;
                if gram.iter().all(|g| semidefinite(g)) {
                    let parts = self.blocks.iter().zip(&bases).zip(gram);
                    let write = |b: &Block, row: &Row| {
                        let mut p = Poly::default();
                        row.iter().for_each(|(i, c)| p.add(b.basis[*i], c.clone()));
                        p
                    };
                    return Ok(Some(
                        parts
                            .filter(|((_, basis), _)| !basis.is_empty())
                            .map(|((b, basis), g)| {
                                let polys = basis.iter().map(|r| write(b, r)).collect();
                                (b.rows.clone(), polys, g)
                            })
                            .collect(),
                    ));
                }
            }
        }
        if depth >= 4 || lowest > 1e-3 {
            return Ok(None);
        }
        // What is left has no interior either. Reduce once more.
        let mut tried = BTreeSet::new();
        for (cut, tolerance) in cuts(&spread, false) {
            let Some(kernels) = kernels(&spread, &scale, cut, tolerance) else {
                continue;
            };
            if kernels.iter().all(|k| k.pivots.is_empty()) || !tried.insert(format!("{kernels:?}")) {
                continue;
            }
            let next = bases.iter().zip(&kernels).map(|(b, k)| k.apply(b)).collect();
            if let Some(c) = self.round(value, next, size, depth + 1, left)? {
                return Ok(Some(c));
            }
        }
        Ok(None)
    }
}

/// Only monomials whose square can meet the Newton polytope.
fn inside(mut all: Vec<Monomial>, p: &Poly) -> Vec<Monomial> {
    let mut support: BTreeSet<Monomial> = p.0.keys().copied().collect();
    support.insert(Monomial::ONE);
    loop {
        let mut pairs = BTreeSet::new();
        for (j, b) in all.iter().enumerate() {
            pairs.extend(all[..j].iter().map(|a| a.times(*b)));
        }
        let before = all.len();
        all.retain(|m| {
            let square = m.times(*m);
            support.contains(&square) || pairs.contains(&square)
        });
        if all.len() == before {
            return all;
        }
    }
}

/// Directions of one block in which every solution is zero: the pivot
/// coordinates, and every other coordinate in terms of them.
#[derive(Debug)]
struct Kernel {
    pivots: Vec<usize>,
    others: Vec<(usize, Vec<Q>)>,
}

impl Kernel {
    /// The combinations of a basis that vanish on the kernel.
    fn apply(&self, basis: &[Row]) -> Vec<Row> {
        if self.pivots.is_empty() {
            return basis.to_vec();
        }
        let mut out = vec![];
        for (i, by) in &self.others {
            let mut row: BTreeMap<usize, Q> = basis[*i].iter().cloned().collect();
            for (p, c) in self.pivots.iter().zip(by).filter(|x| !x.1.is_zero()) {
                for (k, v) in &basis[*p] {
                    *row.entry(*k).or_insert_with(Q::zero) -= c * v;
                }
            }
            out.push(row.into_iter().filter(|x| !x.1.is_zero()).collect());
        }
        out
    }
}

type Spread = Vec<Vec<(f64, Vec<f64>)>>;

impl Outcome {
    /// Size of X against Z in every eigendirection of X. The two trade
    /// places at the boundary, so their ratio separates best.
    fn ratios(&self, blocks: &[Block]) -> Spread {
        let one = |((x, z), b): ((&Vec<f64>, &Vec<f64>), &Block)| {
            let n = b.basis.len();
            let ratio = |(w, v): (f64, Vec<f64>)| {
                let q: f64 = (0..n)
                    .map(|i| v[i] * z[i * n..i * n + n].iter().zip(&v).map(|(a, b)| a * b).sum::<f64>())
                    .sum();
                (w.max(1e-30) / q.max(1e-30), v)
            };
            spectrum(x, n).into_iter().map(ratio).collect()
        };
        self.x.iter().zip(&self.z).zip(blocks).map(one).collect()
    }

    fn sizes(&self, sizes: &[usize]) -> Spread {
        let mut all: Spread = self.x.iter().zip(sizes).map(|(x, n)| spectrum(x, *n)).collect();
        let top = all.iter().flatten().map(|x| x.0).fold(1e-300, f64::max);
        for x in all.iter_mut().flatten() {
            x.0 = (x.0 / top).max(1e-30);
        }
        all
    }
}

/// Where to cut, widest gaps first, each with a loose and a strict reading.
fn cuts(spread: &Spread, ratio: bool) -> Vec<(f64, f64)> {
    let mut all: Vec<f64> = spread.iter().flatten().map(|x| x.0).collect();
    all.sort_by(f64::total_cmp);
    let mut gaps: Vec<(f64, f64)> = vec![];
    for w in all.windows(2) {
        let near = if ratio {
            w[1] > 1e-7 && w[0] < 1e9
        } else {
            w[1] > 1e-9 && w[0] < 1e-1
        };
        if near {
            gaps.push(((w[1] / w[0]).log10(), (w[0] * w[1]).sqrt()));
        }
    }
    gaps.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut cut: Vec<f64> = gaps.iter().take(4).filter(|g| g.0 > 0.8).map(|g| g.1).collect();
    if !ratio || cut.is_empty() {
        cut.extend([1e-4, 1e-5, 1e-3, 1e-6, 1e-2]);
    }
    let read = |t: f64| cut.iter().map(move |c| (*c, t)).collect::<Vec<_>>();
    [read(3e-4), read(5e-3)].concat()
}

fn kernels(spread: &Spread, scale: &[Vec<f64>], cut: f64, tolerance: f64) -> Option<Vec<Kernel>> {
    let one = |(block, scale): (&Vec<(f64, Vec<f64>)>, &Vec<f64>)| {
        let own = block.iter().filter(|x| x.0 < cut);
        let own = own.map(|(_, v)| v.iter().zip(scale).map(|(a, b)| a * b).collect());
        kernel(own.collect(), scale.len(), tolerance)
    };
    spread.iter().zip(scale).map(one).collect()
}

// Bring the vectors to echelon form and read every entry as a short fraction.
fn kernel(mut v: Vec<Vec<f64>>, n: usize, tolerance: f64) -> Option<Kernel> {
    let mut pivots = vec![];
    for i in 0..n {
        let k = pivots.len();
        if k == v.len() {
            break;
        }
        let top = v[k..].iter().flat_map(|r| &r[i..]).fold(0.0f64, |a, x| a.max(x.abs()));
        let t = (k..v.len()).max_by(|a, b| v[*a][i].abs().total_cmp(&v[*b][i].abs()))?;
        if v[t][i] == 0.0 || v[t][i].abs() < 0.02 * top {
            continue;
        }
        v.swap(k, t);
        let by = v[k][i];
        v[k].iter_mut().for_each(|x| *x /= by);
        let row = v[k].clone();
        for (t, other) in v.iter_mut().enumerate() {
            let c = other[i];
            if t != k && c != 0.0 {
                other.iter_mut().zip(&row).for_each(|(x, y)| *x -= c * y);
            }
        }
        pivots.push(i);
    }
    if pivots.len() < v.len() {
        return None;
    }
    let mut others = vec![];
    for i in (0..n).filter(|i| !pivots.contains(i)) {
        let mut row = vec![];
        for r in &v {
            let t = tolerance * r[i].abs().max(1.0);
            let q = simplest(r[i] - t, r[i] + t)?;
            if q.denom() > &Int::from(400) {
                return None;
            }
            row.push(q);
        }
        others.push((i, row));
    }
    Some(Kernel { pivots, others })
}

/// Sparse linear equations over the rationals.
#[derive(Default)]
struct System {
    rows: Vec<Vec<(usize, Q)>>,
    right: Vec<Q>,
}

/// One unknown for every independent row. The rest may take any value.
struct Order {
    /// Rows whose unknown occurs in no row that is listed later or in `core`.
    peeled: Vec<(usize, usize)>,
    core: Vec<usize>,
    inner: Vec<usize>,
    pivots: BTreeSet<usize>,
    all: Vec<usize>,
}

impl Order {
    fn rows(&self) -> &[usize] {
        &self.all
    }
}

fn modulo(q: &Q) -> Option<u64> {
    let p = Int::from(P);
    let part = |n: &Int| (((n % &p) + &p) % &p).to_u64();
    let (a, b) = (part(q.numer())?, part(q.denom())?);
    (b != 0).then(|| multiply(a, invert(b)))
}
fn multiply(a: u64, b: u64) -> u64 {
    (u128::from(a) * u128::from(b) % u128::from(P)) as u64
}
fn invert(a: u64) -> u64 {
    let (mut k, mut b, mut out) = (P - 2, a, 1);
    while k > 0 {
        if k & 1 == 1 {
            out = multiply(out, b);
        }
        b = multiply(b, b);
        k >>= 1;
    }
    out
}

impl System {
    /// None if the rows contradict each other.
    fn order(&self, left: &mut usize) -> Result<Option<Order>> {
        let width = 1 + self.rows.iter().flatten().map(|x| x.0).max().unwrap_or(0);
        let mut users = vec![vec![]; width];
        for (r, row) in self.rows.iter().enumerate() {
            row.iter().for_each(|x| users[x.0].push(r));
        }
        let mut count: Vec<_> = users.iter().map(Vec::len).collect();
        let mut open = vec![true; self.rows.len()];
        let mut queue: Vec<usize> = (0..width).filter(|&c| count[c] == 1).collect();
        let mut peeled = vec![];
        while let Some(c) = queue.pop() {
            let Some(&r) = users[c].iter().find(|r| open[**r]) else {
                continue;
            };
            open[r] = false;
            peeled.push((r, c));
            for (d, _) in &self.rows[r] {
                count[*d] -= 1;
                if count[*d] == 1 {
                    queue.push(*d);
                }
            }
        }
        // The rest needs elimination. Modulo a large prime it stays small.
        let side = usize::MAX;
        let mut found: BTreeMap<usize, BTreeMap<usize, u64>> = BTreeMap::new();
        let mut core = vec![];
        for r in (0..self.rows.len()).filter(|r| open[*r]) {
            let mut row: BTreeMap<usize, u64> = BTreeMap::new();
            let right = (side, self.right[r].clone());
            for (c, v) in self.rows[r].iter().chain([&right]) {
                let Some(v) = modulo(v) else { return Ok(None) };
                if v != 0 {
                    row.insert(*c, v);
                }
            }
            let subtract = |row: &mut BTreeMap<usize, u64>, by: u64, other: &BTreeMap<usize, u64>| {
                for (c, v) in other {
                    let x = row.entry(*c).or_default();
                    *x = (*x + P - multiply(by, *v)) % P;
                    if *x == 0 {
                        row.remove(c);
                    }
                }
            };
            let hits: Vec<_> = row.keys().filter(|c| found.contains_key(c)).copied().collect();
            for c in hits {
                if let Some(v) = row.get(&c).copied() {
                    spend(left, found[&c].len())?;
                    subtract(&mut row, v, &found[&c]);
                }
            }
            let Some(c) = row.keys().copied().filter(|c| *c != side).min_by_key(|c| users[*c].len()) else {
                if row.is_empty() {
                    continue;
                }
                return Ok(None);
            };
            let by = invert(row[&c]);
            row.values_mut().for_each(|v| *v = multiply(*v, by));
            for other in found.values_mut() {
                if let Some(v) = other.get(&c).copied() {
                    spend(left, row.len())?;
                    subtract(other, v, &row);
                }
            }
            found.insert(c, row);
            core.push(r);
        }
        let inner: Vec<usize> = found.into_keys().collect();
        let pivots = peeled.iter().map(|x| x.1).chain(inner.iter().copied()).collect();
        let mut all: Vec<usize> = peeled.iter().map(|x| x.0).chain(core.iter().copied()).collect();
        all.sort_unstable();
        Ok(Some(Order {
            peeled,
            core,
            inner,
            pivots,
            all,
        }))
    }

    fn open(&self, r: usize, x: &BTreeMap<usize, Q>, left: &mut usize) -> Result<Q> {
        let mut sum = self.right[r].clone();
        spend(left, self.rows[r].len())?;
        for (c, v) in &self.rows[r] {
            if let Some(x) = x.get(c) {
                if !x.is_zero() {
                    sum -= v * x;
                }
            }
        }
        Ok(sum)
    }

    /// Give every chosen unknown the value that its row asks for.
    fn fill(&self, order: &Order, x: &mut BTreeMap<usize, Q>, left: &mut usize) -> Result<()> {
        let mut rows = vec![];
        for &r in &order.core {
            let own = self.rows[r].iter().filter(|y| order.inner.contains(&y.0));
            rows.push((own.cloned().collect(), self.open(r, x, left)?));
        }
        for (c, v) in solve(rows, left)? {
            x.insert(c, v);
        }
        for &(r, c) in order.peeled.iter().rev() {
            let v = self.rows[r].iter().find(|y| y.0 == c).unwrap();
            let value = self.open(r, x, left)? / &v.1;
            x.insert(c, value);
        }
        Ok(())
    }
}

// Sparse elimination that starts with the shortest rows.
fn solve(rows: Vec<(BTreeMap<usize, Q>, Q)>, left: &mut usize) -> Result<Vec<(usize, Q)>> {
    let mut rows = rows;
    let mut open: BTreeSet<usize> = (0..rows.len()).collect();
    let mut steps: Vec<(usize, usize)> = vec![];
    while let Some(&r) = open.iter().min_by_key(|r| rows[**r].0.len()) {
        open.remove(&r);
        let mut count: BTreeMap<usize, usize> = rows[r].0.keys().map(|c| (*c, 0)).collect();
        for k in &open {
            for c in rows[*k].0.keys() {
                if let Some(n) = count.get_mut(c) {
                    *n += 1;
                }
            }
        }
        let c = count.into_iter().min_by_key(|x| x.1).ok_or("singular system")?.0;
        let (row, right) = rows[r].clone();
        for &k in &open {
            let Some(v) = rows[k].0.get(&c) else { continue };
            let by = v / &row[&c];
            spend(left, row.len())?;
            for (d, w) in &row {
                let x = rows[k].0.entry(*d).or_insert_with(Q::zero);
                *x -= &by * w;
                if x.is_zero() {
                    rows[k].0.remove(d);
                }
            }
            rows[k].1 -= &by * &right;
        }
        steps.push((r, c));
    }
    let mut out: BTreeMap<usize, Q> = BTreeMap::new();
    for (r, c) in steps.into_iter().rev() {
        let (row, right) = &rows[r];
        let mut sum = right.clone();
        for (d, w) in row.iter().filter(|x| *x.0 != c) {
            sum -= w * &out[d];
        }
        out.insert(c, sum / &row[&c]);
    }
    Ok(out.into_iter().collect())
}
