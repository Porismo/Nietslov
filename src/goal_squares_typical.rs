//! Bounds from typical pairs, and their replay.
use super::{
    crowd::Crowd,
    number::{rational, Field},
    place::{spans, Placed, Seeker},
    point::{Dice, Finder},
    polynomial::{Monomial, Poly},
    round::{Certificate, Piece},
    scalar::{Extension, Rationals, Scalars},
    search::{Numeric, Relaxation},
    spend,
    steps::{Stage, Step},
    view::layout,
    weave, SquareBlock, Squares, BAD, DEGREE,
};
use crate::{goal::PointTable, Rational as Q, Result};
use num_traits::One;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap};

/// Statements about many alike elements as a whole.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Averages {
    pub tables: Vec<AverageTable>,
    /// A row over all elements, a kind of element, and a polynomial in the
    /// numbers of its first element.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub rows: Vec<(usize, usize, String)>,
}

/// A positive semidefinite combination of zonal polynomials of all pairs, or
/// of an inequality over all elements.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct AverageTable {
    pub zone: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub row: Option<usize>,
    /// For each kind of element a polynomial in its numbers.
    pub basis: Vec<BTreeMap<usize, String>>,
    pub gram: Vec<Vec<String>>,
}

/// A best value with points that reach it.
pub(super) struct Known {
    pub value: Poly,
    pub placed: Placed,
    pub proof: Squares,
}

/// Rows of the lower half as a symmetric matrix.
pub(super) fn symmetric(lower: &[Vec<String>], n: usize, names: &[String]) -> Result<Vec<Vec<Poly>>> {
    if lower.len() != n || lower.iter().enumerate().any(|(i, r)| r.len() != i + 1) {
        return Err(BAD.into());
    }
    let mut gram = vec![vec![Poly::default(); n]; n];
    for (i, row) in lower.iter().enumerate() {
        for (j, c) in row.iter().enumerate() {
            gram[i][j] = Poly::read(c, names)?;
            gram[j][i] = gram[i][j].clone();
        }
    }
    Ok(gram)
}

impl Crowd {
    /// Raise the degree until the bound meets a configuration.
    pub fn best(&self, left: &mut usize) -> Result<Option<Known>> {
        let mut dice = Dice::new(1);
        let samples = Finder::new(&self.s).samples(&mut dice);
        let (_, plain, _) = layout(&samples, self.s.names.len(), &[]);
        self.show(&plain);
        let own = self.s.objective.degree().max(2);
        let mut seeker: Option<Seeker> = None;
        let mut last = f64::NEG_INFINITY;
        for degree in own..DEGREE {
            for level in 1..=2 {
                let start = std::time::Instant::now();
                let Some(r) = self.relax(degree, level, left)? else { continue };
                trace!("typical degree {degree} level {level}: blocks {:?} rows {} built {:?}", r.sizes(), r.rows(), start.elapsed());
                let mut size = plain.clone();
                let Some(mut n) = r.numeric(&size, left)? else { continue };
                trace!("  first bound {} other {} miss {:.1e} slack {:.1e} gap {:.1e} converged {}", n.bound, n.other, n.outcome.miss, n.outcome.slack, n.outcome.gap, n.converged);
                let better = n.typical(&size);
                if better.iter().zip(&size).any(|(a, b)| !(0.4..2.5).contains(&(a / b))) {
                    if let Some(m) = r.numeric(&better, left)? {
                        if m.converged || !n.converged {
                            (n, size) = (m, better);
                        }
                    }
                }
                trace!("  bound {} other {} miss {:.1e} slack {:.1e} gap {:.1e} size {size:.2?} converged {} {:?}", n.bound, n.other, n.outcome.miss, n.outcome.slack, n.outcome.gap, n.converged, start.elapsed());
                // A larger relaxation that says no more is not worth a search.
                if !n.converged || n.bound < last + 1e-7 * last.abs().max(1.0) && last.is_finite() {
                    continue;
                }
                last = n.bound;
                let globals: Vec<f64> = (self.globals.iter())
                    .map(|g| n.moments.get(&Monomial::power(*g, 1)).copied().unwrap_or(0.0))
                    .collect();
                if seeker.is_none() || !globals.is_empty() {
                    seeker = Seeker::new(self, globals);
                }
                let Some(seeker) = &mut seeker else { return Ok(None) };
                let Some(placed) = seeker.reach(n.bound, left)? else { continue };
                trace!("  placed {:?} {:?}", placed.points.iter().map(|x| (x.0.iter().map(|x| placed.field.write(x)).collect::<Vec<_>>(), x.1)).collect::<Vec<_>>(), start.elapsed());
                let value = self.average_of(&placed.field, &placed.points, left)?;
                let proof = self.prove(&r, &n, &size, degree, &placed, &value, left)?;
                trace!("  certificate {} {:?}", proof.is_some(), start.elapsed());
                let Some(proof) = proof else { continue };
                if self.proves(placed.field.clone(), &value, &proof, left)? {
                    return Ok(Some(Known { value, placed, proof }));
                }
                trace!("  not proved");
            }
        }
        Ok(None)
    }

    fn show(&self, size: &[f64]) {
        trace!("kinds {:?} dimension {} means {}", self.kinds.iter().map(|k| k.size).collect::<Vec<_>>(), self.dimension, self.means.len());
        let s = &self.s;
        trace!("  names {:?} size {size:.2?}", s.names);
        for p in &s.equal { trace!("  0 = {}", p.write(&s.names)); }
        for p in &s.least { trace!("  0 <= {}", p.write(&s.names)); }
        trace!("  least {}", s.objective.write(&s.names));
    }

    /// An exact certificate. The points show where its squares vanish.
    #[allow(clippy::too_many_arguments)]
    fn prove(
        &self,
        r: &Relaxation,
        n: &Numeric,
        size: &[f64],
        degree: u32,
        placed: &Placed,
        value: &Poly,
        left: &mut usize,
    ) -> Result<Option<Squares>> {
        let mut stage = Stage::new(self.s.clone(), Field::default());
        if let Some(q) = rational(value) {
            let c = self.within(&Rationals, &q, r, n, size, placed, left)?;
            return c.map(|c| self.write(&stage, &Poly::constant(q), c, degree, left)).transpose().map(Option::flatten);
        }
        let mut high = degree;
        for number in placed.field.roots_of(value) {
            stage.apply(Step::Root { number }, left)?;
            high += stage.s.equal.last().map_or(0, Poly::degree) - 1;
        }
        let named: Vec<usize> = stage.named.values().copied().collect();
        let Some(k) = Extension::new(stage.field.clone(), named) else { return Ok(None) };
        let own = k.split(&placed.field, value).filter(|v| v.len() == 1);
        let Some(q) = own.and_then(|mut v| v.remove(&Monomial::ONE)) else { return Ok(None) };
        let c = self.within(&k, &q, r, n, size, placed, left)?;
        c.map(|c| self.write(&stage, &k.level(&q), c, high, left)).transpose().map(Option::flatten)
    }

    #[allow(clippy::too_many_arguments)]
    fn within<S: Scalars>(
        &self,
        scalars: &S,
        value: &S::N,
        r: &Relaxation,
        n: &Numeric,
        size: &[f64],
        placed: &Placed,
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let mut faces = r.faces();
        for (x, _) in &placed.points {
            r.touch(scalars, &mut faces, &placed.field, x, left)?;
        }
        let count: usize = placed.points.iter().map(|x| x.1).sum();
        let mut known: HashMap<Monomial, Poly> = HashMap::new();
        let mut average = |m: Monomial, left: &mut usize| -> Result<Poly> {
            if let Some(v) = known.get(&m) {
                return Ok(v.clone());
            }
            let mut sum = Poly::default();
            for (x, n) in &placed.points {
                let v = placed.field.value(&Poly::term(m, Q::one()), x, left)?;
                sum.combine(&v, &Q::new((*n).into(), count.into()));
            }
            known.insert(m, sum.clone());
            Ok(sum)
        };
        r.touch_tables(scalars, &mut faces, &placed.field, &mut average, left)?;
        if let Some(c) = r.within(scalars, value, &faces, size, left)? {
            return Ok(Some(c));
        }
        r.exact(scalars, value, n, size, left)
    }

    fn write(&self, stage: &Stage, value: &Poly, blocks: Certificate, degree: u32, left: &mut usize) -> Result<Option<Squares>> {
        let s = &stage.s;
        let mut rest = s.objective.minus(value);
        let mut squares = vec![];
        let mut averages = Averages::default();
        for Piece { rows, table, basis, gram } in blocks {
            let lower = gram.iter().enumerate();
            let lower = lower.map(|(i, r)| r[..=i].iter().map(|p| p.write(&s.names)).collect()).collect();
            if let Some((zone, row)) = table {
                rest = rest.minus(&self.table(zone, row, &basis, &gram, left)?);
                let line = |b: &BTreeMap<usize, Poly>| b.iter().map(|(a, p)| (*a, p.write(&s.names))).collect();
                averages.tables.push(AverageTable {
                    zone,
                    row,
                    basis: basis.iter().map(line).collect(),
                    gram: lower,
                });
                continue;
            }
            let basis: Vec<Poly> = basis.into_iter().map(|mut b| b.remove(&0).unwrap_or_default()).collect();
            let mut sum = weave(&basis, &gram, left)?;
            for r in &rows {
                sum = sum.product(&s.least[*r], left)?;
            }
            rest = rest.minus(&sum);
            squares.push(SquareBlock {
                rows,
                basis: basis.iter().map(|p| p.write(&s.names)).collect(),
                gram: lower,
            });
        }
        let Some((ideal, means)) = self.rules(s, degree, left)? else { return Ok(None) };
        let Some(multipliers) = ideal.multipliers(&rest, left)? else { return Ok(None) };
        let mut equations = vec![];
        let mut rows: BTreeMap<(usize, usize), Poly> = BTreeMap::new();
        for (i, p) in multipliers {
            if i < s.equal.len() {
                equations.push((i, p.write(&s.names)));
            } else if let Some((k, a, q)) = means.get(i - s.equal.len()) {
                rows.entry((*k, *a)).or_default().combine(&p.times(&Poly::term(*q, Q::one())), &Q::one());
            }
        }
        averages.rows = rows.into_iter().map(|((k, a), p)| (k, a, p.write(&s.names))).collect();
        Ok(Some(Squares {
            steps: stage.steps.clone(),
            squares,
            equations,
            averages: Some(averages),
            ..Squares::default()
        }))
    }

    /// The sum of gram[i][j] times the entry for basis elements i and j.
    fn table(
        &self,
        zone: u32,
        row: Option<usize>,
        basis: &[BTreeMap<usize, Poly>],
        gram: &[Vec<Poly>],
        left: &mut usize,
    ) -> Result<Poly> {
        let mut sum = Poly::default();
        for (j, second) in basis.iter().enumerate() {
            for (i, first) in basis[..=j].iter().enumerate() {
                let mut entry = Poly::default();
                for (b, w) in second {
                    for (a, m) in first {
                        let part = match row {
                            None => self.entry(zone, (*a, m), (*b, w)),
                            Some(k) => {
                                let row = self.means.get(k).filter(|m| !m.equal).ok_or(BAD)?;
                                let own = (a == b).then(|| self.mean(row, *a, &m.times(w))).flatten();
                                own.ok_or(BAD)?
                            }
                        };
                        spend(left, 8 * part.0.len())?;
                        entry.combine(&part, &Q::one());
                    }
                }
                let by = if i == j { Q::one() } else { Q::from_integer(2.into()) };
                sum.combine(&entry.product(&gram[i][j], left)?, &by);
            }
        }
        Ok(sum)
    }

    /// Repeat the steps and expand the identity for the average over all
    /// choices of typical elements.
    pub fn proves(&self, field: Field, value: &Poly, proof: &Squares, left: &mut usize) -> Result<bool> {
        let Some(averages) = &proof.averages else { return Ok(false) };
        let mut stage = Stage::new(self.s.clone(), field);
        for step in &proof.steps {
            if !matches!(step, Step::Root { .. }) {
                return Ok(false);
            }
            stage.apply(step.clone(), left)?;
        }
        let Some(level) = stage.level(value) else { return Ok(false) };
        let s = &stage.s;
        let roots: Vec<usize> = stage.named.values().copied().collect();
        let small = |p: &Poly| p.degree() <= DEGREE;
        let mut rest = s.objective.minus(&level);
        for block in &proof.squares {
            let Some(sum) = stage.block(block, left)? else { return Ok(false) };
            rest = rest.minus(&sum);
        }
        for t in &averages.tables {
            let mut basis = vec![];
            for b in &t.basis {
                let mut line = BTreeMap::new();
                for (a, p) in b {
                    let p = Poly::read(p, &s.names)?;
                    let own = if *a < self.kinds.len() { self.alone(*a) } else { return Ok(false) };
                    let known = |x: usize| own.contains(&x) || roots.contains(&x);
                    if !p.0.keys().flat_map(|m| m.powers()).all(|x| known(x.0)) || p.degree() * 2 + t.zone * 2 > DEGREE {
                        return Ok(false);
                    }
                    line.insert(*a, p);
                }
                basis.push(line);
            }
            let kinds = basis.iter().flat_map(|b| b.keys());
            if t.row.is_some() && (t.zone > 0 || kinds.collect::<std::collections::BTreeSet<_>>().len() > 1) {
                return Ok(false);
            }
            let gram = symmetric(&t.gram, basis.len(), &s.names)?;
            spend(left, basis.len().pow(3))?;
            if t.zone > 0 && self.dimension < 2 || !stage.positive(&gram) {
                return Ok(false);
            }
            rest = rest.minus(&self.table(t.zone, t.row, &basis, &gram, left)?);
        }
        for (k, a, w) in &averages.rows {
            let w = Poly::read(w, &s.names)?;
            let row = self.means.get(*k).filter(|m| m.equal).ok_or(BAD)?;
            let own = if *a < self.kinds.len() { self.alone(*a) } else { return Ok(false) };
            if !w.0.keys().flat_map(|m| m.powers()).all(|x| own.contains(&x.0) || roots.contains(&x.0)) {
                return Ok(false);
            }
            rest = rest.minus(&self.mean(row, *a, &w).ok_or(BAD)?);
        }
        for (i, w) in &proof.equations {
            let w = Poly::read(w, &s.names)?;
            rest = rest.minus(&w.product(s.equal.get(*i).ok_or(BAD)?, left)?);
        }
        if !small(&rest) {
            return Ok(false);
        }
        Ok(self.fold(&rest).is_zero() && proof.power == 0)
    }

    /// Declared unknowns by name, and the table of dot products.
    pub fn example(&self, placed: &Placed) -> (BTreeMap<String, String>, Vec<String>, Vec<PointTable>) {
        let (w, field) = (&self.whole, &placed.field);
        let mut values: BTreeMap<usize, &Poly> = BTreeMap::new();
        for g in &self.globals {
            let id = w.s.names.iter().position(|n| *n == self.s.names[*g]);
            id.map(|i| values.insert(i, &placed.points[0].0[*g]));
        }
        let (_, open) = &self.dots[&(0, 0)];
        let n = self.kinds[0].size;
        // Elements by their place in the kind.
        let mut at = vec![0; n];
        w.place.iter().enumerate().for_each(|(i, p)| at[p.1] = i);
        for j in 0..n {
            for i in 0..j {
                let x = &placed.points[placed.pairs[j * (j - 1) / 2 + i]].0;
                let key = (at[i].min(at[j]), at[i].max(at[j]));
                for (id, k) in w.shared.get(&key).into_iter().flatten().zip(open) {
                    values.insert(*id, &x[*k]);
                }
            }
        }
        let count = w.s.names.iter().filter(|n| !n.starts_with('~')).count();
        let example = values.range(..count).map(|(i, x)| (w.s.names[*i].clone(), field.write(x))).collect();
        let hidden = values.range(count..).map(|(_, x)| field.write(x)).collect();
        let mut tables = vec![];
        if let Some(p) = &w.points {
            let length = self.kinds[0].norm[0].clone().unwrap_or_default();
            let dot = self.dots[&(0, 0)].0.unwrap_or(0);
            let entry = |i: usize, j: usize| {
                let (a, b) = (w.place[i].1, w.place[j].1);
                if i == j {
                    return field.write(&length);
                }
                let (a, b) = (a.min(b), a.max(b));
                field.write(&placed.points[placed.pairs[b * (b - 1) / 2 + a]].0[dot])
            };
            tables.push(PointTable {
                coordinates: (0..self.dimension).map(|k| p.0.iter().map(|p| w.s.names[p[k]].clone()).collect()).collect(),
                products: (0..n).map(|i| (0..n).map(|j| entry(i, j)).collect()).collect(),
            });
        }
        (example, hidden, tables)
    }

    /// Whether recorded numbers meet every row, and the objective there.
    pub fn attains(
        &self,
        field: &mut Field,
        example: &BTreeMap<String, String>,
        hidden: &[String],
        tables: &[PointTable],
        left: &mut usize,
    ) -> Result<Option<Poly>> {
        let w = &self.whole;
        let base = w.s.names.len();
        let mut at: HashMap<usize, Poly> = HashMap::new();
        let place: HashMap<&String, usize> = w.s.names.iter().enumerate().map(|(i, n)| (n, i)).collect();
        for (n, v) in example {
            at.insert(*place.get(n).ok_or(BAD)?, field.read(v)?);
        }
        let own = w.s.names.iter().enumerate().filter(|n| n.1.starts_with('~'));
        let own: Vec<usize> = own.map(|x| x.0).collect();
        if own.len() != hidden.len() {
            return Ok(None);
        }
        for (i, v) in own.into_iter().zip(hidden) {
            at.insert(i, field.read(v)?);
        }
        let inside = w.points.as_ref().map_or(0, |p| p.0.iter().map(Vec::len).sum());
        if at.len() + inside != base || tables.len() != usize::from(w.points.is_some()) {
            return Ok(None);
        }
        if let (Some(p), [t]) = (&w.points, tables) {
            let n = p.0.len();
            let names = |k: usize| p.0.iter().map(move |p| &w.s.names[p[k]]);
            let same = t.coordinates.len() == self.dimension
                && (t.coordinates.iter().enumerate()).all(|(k, c)| c.iter().eq(names(k)));
            if !same || t.products.len() != n || t.products.iter().any(|r| r.len() != n) {
                return Ok(None);
            }
            let mut known: HashMap<&String, Poly> = HashMap::new();
            let mut table: Vec<Vec<Poly>> = vec![];
            for r in &t.products {
                let mut row = vec![];
                for v in r {
                    spend(left, 1)?;
                    if !known.contains_key(v) {
                        known.insert(v, field.read(v)?);
                    }
                    row.push(known[v].clone());
                }
                table.push(row);
            }
            if (0..n).any(|i| (0..i).any(|j| table[i][j] != table[j][i])) {
                return Ok(None);
            }
            if !spans(field, &|i, j| table[i][j].clone(), n, self.dimension, left)? {
                return Ok(None);
            }
            for (j, row) in table.into_iter().enumerate() {
                for (i, v) in row.into_iter().enumerate().take(j + 1) {
                    at.insert(base + super::wide::pair(i, j), v);
                }
            }
        }
        w.value(field, &at, left)
    }
}
