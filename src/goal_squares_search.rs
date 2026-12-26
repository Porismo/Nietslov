//! Write a sum of squares as a semidefinite program and solve it in floating
//! point. Its value is a bound, its moments show where the bound is met.
use super::{
    ideal::Ideal,
    numeric::{Aim, Entry, Outcome, Program},
    polynomial::{float, Monomial, Poly},
    Statement,
};
use crate::{Rational as Q, Result};
use num_traits::{One, Signed};
use std::collections::{BTreeMap, BTreeSet};

/// Rows and products of the largest program that is still tried.
const ROWS: usize = 1500;
const BLOCKS: usize = 1500;

/// Block, row and column of an entry in the upper half.
pub(super) type Cell = (usize, usize, usize);

/// Squares times the product of some inequality rows.
pub(super) struct Block {
    pub rows: Vec<usize>,
    pub factor: Poly,
    pub basis: Vec<Monomial>,
    // Normal forms of factor * basis[i] * basis[j] for i <= j.
    pub products: Vec<Poly>,
    pub table: Option<Table>,
}

/// Sums over many elements in place of products: a table that is positive
/// semidefinite, or a row that holds, only over all of them.
pub(super) struct Table {
    pub zone: u32,
    pub mean: Option<usize>,
    /// The kind of element that each basis polynomial speaks of.
    pub kinds: Vec<usize>,
    /// Typical size of each sum.
    pub heavy: Vec<f64>,
}

impl Block {
    /// Typical sizes of the basis.
    pub fn scale(&self, size: &[f64]) -> Vec<f64> {
        let one = |(i, m): (usize, &Monomial)| m.at(size) * self.table.as_ref().map_or(1.0, |t| t.heavy[i]);
        self.basis.iter().enumerate().map(one).collect()
    }

    /// Keep these places of the basis.
    fn retain(&mut self, keep: &[usize]) {
        if keep.len() == self.basis.len() {
            return;
        }
        let mut products = vec![];
        for (at, &j) in keep.iter().enumerate() {
            for &i in &keep[..=at] {
                products.push(std::mem::take(&mut self.products[index(i, j)]));
            }
        }
        self.products = products;
        self.basis = keep.iter().map(|&i| self.basis[i]).collect();
        if let Some(t) = &mut self.table {
            t.kinds = keep.iter().map(|&i| t.kinds[i]).collect();
            t.heavy = keep.iter().map(|&i| t.heavy[i]).collect();
        }
    }

    /// Rows over all elements can make one row of a table a combination of
    /// the rows before it. Without it the table says the same.
    fn drop_dependent(&mut self) {
        let n = self.basis.len();
        // Work modulo a prime. An unlucky number only costs a basis element.
        const P: u128 = (1 << 61) - 1;
        let power = |mut b: u128, mut e: u128| {
            let mut out = 1;
            while e > 0 {
                if e & 1 == 1 {
                    out = out * b % P;
                }
                b = b * b % P;
                e >>= 1;
            }
            out
        };
        let small = |c: &Q| {
            let part = |x: &crate::Int| {
                let r = x % crate::Int::from(P as u64);
                let r = num_traits::ToPrimitive::to_i128(&r).unwrap_or(0);
                r.rem_euclid(P as i128) as u128
            };
            part(c.numer()) * power(part(c.denom()), P - 2) % P
        };
        // Entry (i, j) of each monomial, by monomial and i.
        let mut rows: BTreeMap<(Monomial, usize), Vec<(usize, u128)>> = BTreeMap::new();
        for j in 0..n {
            for i in 0..=j {
                for (m, c) in &self.products[index(i, j)].0 {
                    let c = small(c);
                    rows.entry((*m, i)).or_default().push((j, c));
                    if i != j {
                        rows.entry((*m, j)).or_default().push((i, c));
                    }
                }
            }
        }
        // Columns of low degree lead, so that high ones depend on them.
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_key(|i| self.basis[*i].degree());
        let mut leaders: Vec<Option<Vec<u128>>> = vec![None; n];
        let mut open = n;
        for list in rows.into_values() {
            if open == 0 {
                return;
            }
            let mut row = vec![0u128; n];
            list.into_iter().for_each(|(j, c)| row[j] = c);
            for &k in &order {
                if row[k] == 0 {
                    continue;
                }
                match &leaders[k] {
                    Some(l) => {
                        let by = P - row[k];
                        row.iter_mut().zip(l).for_each(|(x, y)| *x = (*x + by * y) % P);
                    }
                    None => {
                        let by = power(row[k], P - 2);
                        row.iter_mut().for_each(|x| *x = *x * by % P);
                        leaders[k] = Some(row);
                        open -= 1;
                        break;
                    }
                }
            }
        }
        let keep: Vec<usize> = (0..n).filter(|k| leaders[*k].is_some()).collect();
        self.retain(&keep);
    }
}

pub(super) struct Relaxation {
    pub blocks: Vec<Block>,
    pub claim: Poly,
    pub unit: Poly,
}

pub(super) struct Numeric {
    pub bound: f64,
    pub other: f64,
    pub converged: bool,
    pub moments: BTreeMap<Monomial, f64>,
    pub outcome: Outcome,
    pub scale: Vec<Vec<f64>>,
}

/// Vectors over the integers modulo two that leave every row unchanged when
/// the marked unknowns change sign. An equation may change sign as a whole.
pub(super) fn sign_changes(s: &Statement, live: &[usize]) -> Vec<u32> {
    let mut rows: Vec<u32> = vec![];
    for p in s.least.iter().chain([&s.objective]) {
        rows.extend(p.0.keys().map(|m| m.signs()));
    }
    for p in &s.equal {
        let mut keys = p.0.keys().map(|m| m.signs());
        if let Some(first) = keys.next() {
            rows.extend(keys.map(|k| k ^ first));
        }
    }
    let mut pivots: Vec<(u32, u32)> = vec![];
    for mut r in rows {
        for (bit, q) in &pivots {
            if r >> bit & 1 == 1 {
                r ^= q;
            }
        }
        if r != 0 {
            let bit = r.ilog2();
            for (_, q) in &mut pivots {
                if *q >> bit & 1 == 1 {
                    *q ^= r;
                }
            }
            pivots.push((bit, r));
        }
    }
    live.iter()
        .map(|i| *i as u32)
        .filter(|b| pivots.iter().all(|(p, _)| p != b))
        .map(|b| {
            let tied = pivots.iter().filter(|(_, q)| q >> b & 1 == 1);
            tied.fold(1 << b, |g, (p, _)| g | 1 << p)
        })
        .collect()
}

/// Sets of unknowns that rows and terms couple directly, completed so that no
/// cycle of them stays open. Equations only couple the unknowns of each term.
pub(super) fn cliques(s: &Statement) -> Vec<Vec<usize>> {
    let live = s.live();
    let mut near: BTreeMap<usize, BTreeSet<usize>> = live.iter().map(|&i| (i, BTreeSet::new())).collect();
    let mut couple = |group: Vec<usize>| {
        for i in &group {
            near.get_mut(i).unwrap().extend(group.iter().filter(|k| *k != i));
        }
    };
    for p in &s.least {
        couple(live.iter().filter(|i| p.uses(**i)).copied().collect());
    }
    for m in s.equal.iter().chain([&s.objective]).flat_map(|p| p.0.keys()) {
        couple(m.powers().map(|x| x.0).collect());
    }
    let mut out: Vec<Vec<usize>> = vec![];
    while let Some(i) = near.iter().min_by_key(|x| x.1.len()).map(|x| *x.0) {
        let own = near.remove(&i).unwrap();
        for k in &own {
            let other = near.get_mut(k).unwrap();
            other.extend(own.iter().filter(|j| *j != k));
            other.remove(&i);
        }
        let mut own: Vec<usize> = own.into_iter().chain([i]).collect();
        own.sort_unstable();
        if !out.iter().any(|c| own.iter().all(|i| c.contains(i))) {
            out.push(own);
        }
    }
    out
}

/// The place of an entry among the products of a block.
pub(super) fn index(i: usize, j: usize) -> usize {
    let (i, j) = (i.min(j), i.max(j));
    j * (j + 1) / 2 + i
}

impl Relaxation {
    /// Squares up to `degree`, times products of up to `level` inequality
    /// rows, and the given tables. None if a program would be too large or
    /// cannot say anything.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        s: &Statement,
        cliques: &[Vec<usize>],
        tables: Vec<Block>,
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
        let group = sign_changes(s, &live);
        let free = tables.is_empty() && s.equal.iter().chain(&s.least).all(Poly::is_zero);
        let mut blocks: Vec<Block> = vec![];
        for clique in cliques {
            let inside = |p: &Poly| (0..s.names.len()).all(|i| !p.uses(i) || clique.contains(&i));
            let own: Vec<usize> = (0..s.least.len())
                .filter(|&i| {
                    let g = &s.least[i];
                    g.degree() > 0 && !s.least[..i].contains(g) && inside(g)
                })
                .collect();
            let mut factors = vec![(vec![], Poly::constant(Q::one()))];
            let mut from = 0;
            for _ in 0..level {
                let until = factors.len();
                for k in from..until {
                    let (rows, p): (Vec<usize>, Poly) = factors[k].clone();
                    for &i in own.iter().filter(|i| rows.last().is_none_or(|l| l < i)) {
                        if p.degree() + s.least[i].degree() <= degree {
                            let mut rows = rows.clone();
                            rows.push(i);
                            factors.push((rows, p.product(&s.least[i], left)?));
                        }
                    }
                    if factors.len() > BLOCKS {
                        return Ok(None);
                    }
                }
                from = until;
            }
            for (rows, factor) in factors {
                let half = (degree - factor.degree()) / 2;
                let Some(mut all) = ideal.standard(clique, half, ROWS) else {
                    return Ok(None);
                };
                if free {
                    all = polytope(all, &s.objective.times(&weight));
                }
                let mut parts: BTreeMap<u32, Vec<Monomial>> = BTreeMap::new();
                for m in all {
                    let sign = |(k, g): (usize, &u32)| ((m.signs() & g).count_ones() & 1) << k;
                    parts
                        .entry(group.iter().enumerate().map(sign).sum())
                        .or_default()
                        .push(m);
                }
                for basis in parts.into_values() {
                    if !blocks.iter().any(|b| b.rows == rows && b.basis == basis) {
                        blocks.push(Block {
                            rows: rows.clone(),
                            factor: factor.clone(),
                            basis,
                            products: vec![],
                            table: None,
                        });
                    }
                }
            }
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
        for mut b in tables {
            for p in &mut b.products {
                *p = ideal.reduce(p, left)?;
                seen.extend(p.0.keys().copied());
            }
            b.drop_dependent();
            blocks.push(b);
        }
        if seen.len() > ROWS {
            return Ok(None);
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
            b.retain(&keep);
        }
        self.blocks.retain(|b| !b.basis.is_empty());
    }

    pub fn rows(&self) -> usize {
        let keys = self.blocks.iter().flat_map(|b| &b.products);
        keys.flat_map(|p| p.0.keys()).collect::<BTreeSet<_>>().len()
    }

    /// Solve for the best bound. `size` is a typical size of each unknown.
    pub fn numeric(&self, size: &[f64], left: &mut usize) -> Result<Option<Numeric>> {
        let scale: Vec<Vec<f64>> = self.blocks.iter().map(|b| b.scale(size)).collect();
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
}

/// Only monomials whose square can meet the Newton polytope.
fn polytope(mut all: Vec<Monomial>, p: &Poly) -> Vec<Monomial> {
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
