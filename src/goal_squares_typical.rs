//! Bounds from typical pairs, and their replay.
use super::{
    crowd::Crowd,
    number::{rational, Field},
    place::{spans, Placed, Seeker},
    point::{Dice, Finder},
    polynomial::{bounded, price, Monomial, Poly},
    round::{Certificate, Piece},
    scalar::{Extension, Rationals, Scalars},
    search::{Numeric, Relaxation},
    spend,
    steps::{Stage, Step},
    tied::{CrowdSum, Tied},
    view::layout,
    weave, SquareBlock, Squares, BAD, DEGREE, WIDTH,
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
    /// More points than dimensions satisfy a linear relation whose weights
    /// have the sum zero. This is the sum of the squares of the weights.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub weights: Option<String>,
    /// More inequalities over all elements, each with a proof of its own.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sums: Vec<CrowdSum>,
    /// How many elements a bound on chosen elements lets count.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub chosen: Option<super::chosen::Choose>,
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
    pub basis: Vec<Vec<(usize, String)>>,
    pub gram: Vec<Vec<String>>,
}

/// The same placing with elements `i` and `k` of one kind of `n` trading
/// places.
fn swapped(placed: &Placed, i: usize, k: usize, n: usize) -> Placed {
    let at = |a: usize, b: usize| {
        let (a, b) = (a.min(b), a.max(b));
        b * (b - 1) / 2 + a
    };
    let to = |a: usize| {
        if a == i {
            k
        } else if a == k {
            i
        } else {
            a
        }
    };
    let mut pairs = placed.pairs.clone();
    for b in 1..n {
        for a in 0..b {
            pairs[at(a, b)] = placed.pairs[at(to(a), to(b))];
        }
    }
    Placed {
        field: placed.field.clone(),
        points: placed.points.clone(),
        pairs,
    }
}

/// The same points with numbers that all pairs share added.
fn widened(placed: &Placed, values: &[Poly]) -> Placed {
    let points = placed.points.iter();
    Placed {
        field: placed.field.clone(),
        points: points
            .map(|(x, n)| (x.iter().chain(values).cloned().collect(), *n))
            .collect(),
        pairs: placed.pairs.clone(),
    }
}

/// Keeps a proof of this degree and level, or finds another one.
type Settle<'a> =
    dyn FnMut((u32, usize), Option<Squares>, &mut usize) -> Result<Option<Squares>> + 'a;

/// The highest degree of a proof.
pub(super) const TOP: u32 = 24;

/// The different numbers of a table, and the place of each entry among them.
type Places = (Vec<Poly>, Vec<Vec<usize>>);

/// A program with its numerical solution, for these sizes of the unknowns.
pub(super) struct Solved {
    pub r: Relaxation,
    pub n: Numeric,
    pub size: Vec<f64>,
}

/// A best value with points that reach it.
pub(super) struct Known {
    pub value: Poly,
    pub placed: Placed,
    pub proof: Squares,
}

/// Rows of the lower half as a symmetric matrix.
pub(super) fn symmetric(
    lower: &[Vec<String>],
    n: usize,
    names: &[String],
) -> Result<Vec<Vec<Poly>>> {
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
    /// The number of pairs of the first kind.
    pub fn amount(&self) -> usize {
        self.kinds[0].size * (self.kinds[0].size - 1) / 2
    }

    /// Find the best points first. Then raise the degree until the bound
    /// meets them. A product asks for terms that are all alike.
    pub fn best(
        &self,
        alike: bool,
        known: Option<Placed>,
        left: &mut usize,
    ) -> Result<Option<Known>> {
        let mut dice = Dice::new(1);
        let plain = self.sizes(&mut dice, left)?;
        let lowest = self.s.objective.degree().max(2);
        if let Some(placed) = known {
            return self.proven(alike, placed, &plain, lowest, &mut dice, left);
        }
        let Some(mut seeker) = Seeker::new(self, alike) else {
            return Ok(None);
        };
        // No points are better than the bound of the lowest degree. Once the
        // search reaches it in floating point it stops, and if no exact
        // bound holds there, it goes on.
        let mut floor = match alike {
            false => self.floor(lowest, &plain, left)?,
            true => None,
        };
        let mut own = *left / 2;
        loop {
            own = own.min(*left);
            let all = own;
            let placed = seeker.best(floor, &mut own, &mut |p, left| self.fits(p, left));
            *left -= all - own;
            let Some(placed) = placed? else {
                return Ok(None);
            };
            let early = floor.is_some() && seeker.stopped();
            let known = self.proven(alike, placed, &plain, lowest, &mut dice, left)?;
            if known.is_some() || !early {
                return Ok(known);
            }
            floor = None;
        }
    }

    /// The bound of the program of this degree in floating point, if it has
    /// one. Points below it do not exist.
    pub(super) fn floor(
        &self,
        degree: u32,
        plain: &[f64],
        left: &mut usize,
    ) -> Result<Option<f64>> {
        let program =
            |left: &mut usize| self.program((degree, 1), plain, f64::NEG_INFINITY, &[], left);
        match super::lend(left, 8, program) {
            Ok(Some(p)) => Ok((p.n.converged && p.n.bound.is_finite()).then_some(p.n.bound)),
            Ok(None) => Ok(None),
            Err(e) if e == super::SPENT => Ok(None),
            Err(e) => Err(e),
        }
    }

    /// The exact bound that these points meet, from degree `lowest` on.
    fn proven(
        &self,
        alike: bool,
        placed: Placed,
        plain: &[f64],
        lowest: u32,
        dice: &mut Dice,
        left: &mut usize,
    ) -> Result<Option<Known>> {
        let value = self.average_of(&placed.field, &placed.points, left)?;
        if alike {
            for (x, _) in &placed.points {
                if placed.field.value(&self.s.objective, x, left)? != value {
                    return Ok(None);
                }
            }
        }
        let mut tied = Tied::new(self, &placed, dice, left)?;
        // The row that the objective is no worse than at the points steadies
        // the bound. A value that needs roots asks for zero once they are
        // numbers that all pairs share and the value is taken away.
        let aimed = rational(&value).map(|q| self.aimed(&q));
        let rooted = match aimed {
            Some(_) => None,
            None => self.rooted(&placed.field, &value, left)?,
        };
        let widened = rooted.as_ref().map(|(_, roots)| widened(&placed, roots));
        let (aim, at, mark) = match (&aimed, &rooted, &widened) {
            (Some(c), _, _) => (c, &placed, value.clone()),
            (None, Some((c, _)), Some(at)) => (c, at, Poly::default()),
            _ => return Ok(None),
        };
        let goal = placed.field.float(&value);
        let mut settle = |at: (u32, usize), proof: Option<Squares>, left: &mut usize| {
            let proof = match (proof, &mut tied) {
                (None, Some(t)) => t.prove(self, at, &value, goal, left)?,
                (proof, _) => proof,
            };
            let Some(proof) = proof else { return Ok(None) };
            let holds = self.proves(placed.field.clone(), &value, &proof, left)?;
            Ok(holds.then_some(proof))
        };
        let found = aim.bound(lowest, plain, at, &mark, &mut settle, left)?;
        Ok(found.map(|proof| Known {
            value,
            placed,
            proof,
        }))
    }

    /// An exact proof that the objective is at least `value`, whose points
    /// are `placed`, from degree `lowest` on. `settle` gets the proof of each
    /// degree and level, if there is one, and gives back the one to keep.
    fn bound(
        &self,
        lowest: u32,
        plain: &[f64],
        placed: &Placed,
        value: &Poly,
        settle: &mut Settle,
        left: &mut usize,
    ) -> Result<Option<Squares>> {
        let goal = placed.field.float(value);
        let mut plain = plain.to_vec();
        for x in plain.len()..self.s.names.len() {
            let at = placed.points.first().map(|p| &p.0[x]);
            plain.push(at.map_or(1.0, |v| placed.field.float(v).abs().max(1.0)));
        }
        for degree in lowest..=TOP {
            for level in 1..=2 {
                let mut proof = None;
                if let Some(p) = self.program((degree, level), &plain, goal, &[], left)? {
                    proof = self.prove(&p, degree, placed, value, left)?;
                }
                if let Some(proof) = settle((degree, level), proof, left)? {
                    return Ok(Some(proof));
                }
            }
        }
        Ok(None)
    }

    /// Whether placed points meet every row of the question, rows over all
    /// elements too, with the value that the search found.
    pub fn fits(&self, placed: &mut Placed, left: &mut usize) -> Result<bool> {
        let before = *left;
        if self.attained(placed, left)? {
            return Ok(true);
        }
        // Only rows that were read as not strict tell alike points apart.
        // Then two of them may trade places. The example decides. Each trade
        // costs as much as the first check, and all of them together may
        // cost half of what is left.
        let n = self.kinds[0].size;
        let trades = n * n.saturating_sub(1) / 2;
        let relaxed = self.whole.as_ref().is_some_and(|w| w.relaxed);
        if !relaxed || self.kinds.len() != 1 || placed.pairs.len() != trades {
            return Ok(false);
        }
        if trades.saturating_mul(before - *left) > *left / 2 {
            return Ok(false);
        }
        for k in 1..n {
            for i in 0..k {
                let other = swapped(placed, i, k, n);
                if self.attained(&other, left)? {
                    *placed = other;
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Whether the example of a placing meets every row, with its value.
    fn attained(&self, placed: &Placed, left: &mut usize) -> Result<bool> {
        let value = placed
            .field
            .float(&self.average_of(&placed.field, &placed.points, left)?);
        let (example, hidden, points) = self.example(placed);
        let mut field = Field::default();
        let found = self.attains(&mut field, &example, &hidden, &points, left)?;
        Ok(found.is_some_and(|(v, _)| {
            let v = field.float(&v);
            (v - value).abs() <= 1e-9 * v.abs().max(1.0)
        }))
    }

    /// Typical sizes of the unknowns of a pair.
    pub fn sizes(&self, dice: &mut Dice, left: &mut usize) -> Result<Vec<f64>> {
        let samples = Finder::plain(&self.s).samples(dice, left)?;
        Ok(layout(&samples, self.s.names.len(), &[]).1)
    }

    /// Solve the program of this degree and level. None if its bound stays
    /// below the goal.
    pub fn program(
        &self,
        (degree, level): (u32, usize),
        plain: &[f64],
        goal: f64,
        tuples: &[Vec<f64>],
        left: &mut usize,
    ) -> Result<Option<Solved>> {
        let Some(r) = self.relax(degree, level, tuples, left)? else {
            return Ok(None);
        };
        // Only the shares of tuples come after the unknowns of a pair.
        let filled = |mut size: Vec<f64>| {
            size.truncate(self.s.names.len());
            size.resize(WIDTH, 1.0);
            size
        };
        let mut size = filled(plain.to_vec());
        let Some(mut n) = r.numeric(&size, left)? else {
            return Ok(None);
        };
        let better = filled(n.typical(&size));
        let far = |(a, b): (&f64, &f64)| !(0.4..2.5).contains(&(a / b));
        if better.iter().zip(&size).any(far) {
            if let Some(m) = r.numeric(&better, left)? {
                if m.converged || !n.converged {
                    (n, size) = (m, better);
                }
            }
        }
        // Rough numbers below the goal can still round to a proof.
        let short = n.bound < goal - 1e-3 * goal.abs().max(1.0);
        let good = n.bound.is_finite() && !(n.converged && short);
        Ok(good.then_some(Solved { r, n, size }))
    }

    /// An exact certificate. The points show where its squares vanish.
    pub fn prove(
        &self,
        p: &Solved,
        degree: u32,
        placed: &Placed,
        value: &Poly,
        left: &mut usize,
    ) -> Result<Option<Squares>> {
        let mut stage = Stage::new(self.s.clone(), Field::default());
        if let Some(q) = rational(value) {
            let c = self.within(&Rationals, &q, p, placed, left)?;
            return c
                .map(|c| self.write(&stage, &Poly::constant(q), c, degree, left))
                .transpose()
                .map(Option::flatten);
        }
        let mut high = degree;
        for number in placed.field.roots_of(value) {
            stage.apply(Step::Root { number }, left)?;
            high += stage.s.equal.last().map_or(0, Poly::degree) - 1;
        }
        let named: Vec<usize> = stage.named.values().copied().collect();
        let Some(k) = Extension::new(stage.field.clone(), named) else {
            return Ok(None);
        };
        let own = k.split(&placed.field, value).filter(|v| v.len() == 1);
        let Some(q) = own.and_then(|mut v| v.remove(&Monomial::ONE)) else {
            return Ok(None);
        };
        let c = self.within(&k, &q, p, placed, left)?;
        c.map(|c| self.write(&stage, &k.level(&q), c, high, left))
            .transpose()
            .map(Option::flatten)
    }

    fn within<S: Scalars>(
        &self,
        scalars: &S,
        value: &S::N,
        Solved { r, n, size }: &Solved,
        placed: &Placed,
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let mut faces = r.faces();
        for (x, _) in &placed.points {
            r.touch(
                scalars,
                &mut faces,
                (&placed.field, x),
                &BTreeMap::new(),
                left,
            )?;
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
        if let Some(c) = r.within(scalars, value, &faces, n, size, left)? {
            return Ok(Some(c));
        }
        if let Some(c) = r.exact(scalars, value, n, size, false, left)? {
            return Ok(Some(c));
        }
        r.narrow(scalars, value, &faces, size, left)
    }

    pub fn write(
        &self,
        stage: &Stage,
        value: &Poly,
        blocks: Certificate,
        degree: u32,
        left: &mut usize,
    ) -> Result<Option<Squares>> {
        let s = &stage.s;
        let mut rest = s.objective.minus(value);
        let mut squares = vec![];
        let mut averages = Averages::default();
        for Piece {
            rows,
            table,
            basis,
            gram,
        } in blocks
        {
            // A piece that adds nothing says nothing.
            if gram.iter().flatten().all(Poly::is_zero) {
                continue;
            }
            let lower = gram.iter().enumerate();
            let lower = lower
                .map(|(i, r)| r[..=i].iter().map(|p| p.write(&s.names)).collect())
                .collect();
            if let Some((zone, row)) = table {
                rest = rest.minus(&self.table(zone, row, &basis, &gram, left)?);
                let line = |b: &BTreeMap<usize, Poly>| {
                    b.iter().map(|(a, p)| (*a, p.write(&s.names))).collect()
                };
                averages.tables.push(AverageTable {
                    zone,
                    row,
                    basis: basis.iter().map(line).collect(),
                    gram: lower,
                });
                continue;
            }
            let basis: Vec<Poly> = basis
                .into_iter()
                .map(|mut b| b.remove(&0).unwrap_or_default())
                .collect();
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
        let Some((ideal, means)) = self.rules(s, degree, left)? else {
            return Ok(None);
        };
        let Some(multipliers) = ideal.multipliers(&rest, left)? else {
            return Ok(None);
        };
        let mut equations = vec![];
        let mut rows: BTreeMap<(usize, usize), Poly> = BTreeMap::new();
        for (i, p) in multipliers {
            if i < s.equal.len() {
                equations.push((i, p.write(&s.names)));
            } else if let Some((k, a, q)) = means.get(i - s.equal.len()) {
                rows.entry((*k, *a))
                    .or_default()
                    .combine(&p.times(&Poly::term(*q, Q::one())), &Q::one());
            }
        }
        averages.rows = rows
            .into_iter()
            .map(|((k, a), p)| (k, a, p.write(&s.names)))
            .collect();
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
                        let both = price(m.0.values(), w.0.values());
                        let part = match row {
                            None => {
                                let size = zone as usize + 1;
                                spend(left, size * (size + both))?;
                                self.entry(zone, (*a, m), (*b, w))
                            }
                            Some(k) => {
                                let row = self.means.get(k).filter(|m| !m.equal).ok_or(BAD)?;
                                spend(left, row.size() * both)?;
                                let own =
                                    (a == b).then(|| self.mean(row, *a, &m.times(w))).flatten();
                                own.ok_or(BAD)?
                            }
                        };
                        spend(left, 8 * part.0.len())?;
                        entry.combine(&part, &Q::one());
                    }
                }
                let by = if i == j {
                    Q::one()
                } else {
                    Q::from_integer(2.into())
                };
                sum.combine(&entry.product(&gram[i][j], left)?, &by);
            }
        }
        Ok(sum)
    }

    /// Repeat the steps and expand the identity for the average over all
    /// choices of typical elements.
    pub fn proves(
        &self,
        field: Field,
        value: &Poly,
        proof: &Squares,
        left: &mut usize,
    ) -> Result<bool> {
        let Some(averages) = &proof.averages else {
            return Ok(false);
        };
        if averages.weights.is_some() || !averages.sums.is_empty() {
            let size = averages.weights.as_ref();
            let size = size
                .map(|t| super::super::projection::number(t))
                .transpose()?;
            let tied = self.tied(size.as_ref(), &averages.sums, left)?;
            return tied.replays(field, value, proof, left);
        }
        if let Some(q) = rational(value) {
            return self.aimed(&q).replays(field, value, proof, left);
        }
        if let Some((c, _)) = self.rooted(&field, value, left)? {
            if c.replays(Field::default(), &Poly::default(), proof, left)? {
                return Ok(true);
            }
        }
        self.replays(field, value, proof, left)
    }

    /// The same crowd for a value that needs roots: they become numbers that
    /// all elements share, held by their equations, the objective is less
    /// the value, and a row says that it is at most zero. An identity then
    /// holds at every root of these equations, the true ones too. Also the
    /// roots as numbers of the field.
    pub fn rooted(
        &self,
        field: &Field,
        value: &Poly,
        left: &mut usize,
    ) -> Result<Option<(Self, Vec<Poly>)>> {
        let numbers = field.roots_of(value);
        if numbers.is_empty() {
            return Ok(None);
        }
        let mut stage = Stage::new(self.s.clone(), field.clone());
        for number in numbers {
            stage.apply(Step::Root { number }, left)?;
        }
        let Some(level) = stage.level(value) else {
            return Ok(None);
        };
        let mut roots: Vec<(usize, usize)> = stage.named.iter().map(|(r, i)| (*i, *r)).collect();
        roots.sort_unstable();
        let mut globals = self.globals.clone();
        globals.extend(roots.iter().map(|x| x.0));
        let mut s = stage.s;
        s.objective = s.objective.minus(&level);
        let shifted = Self {
            dimension: self.dimension,
            kinds: self.kinds.clone(),
            s,
            globals,
            dots: self.dots.clone(),
            means: self.means.clone(),
            whole: None,
        };
        let values = roots.iter().map(|x| Poly::unknown(x.1)).collect();
        Ok(Some((shifted.aimed(&Q::default()), values)))
    }

    /// The same with the rows of this crowd alone.
    pub fn replays(
        &self,
        field: Field,
        value: &Poly,
        proof: &Squares,
        left: &mut usize,
    ) -> Result<bool> {
        let Some(averages) = &proof.averages else {
            return Ok(false);
        };
        let mut stage = Stage::new(self.s.clone(), field);
        for step in &proof.steps {
            if !matches!(step, Step::Root { .. }) {
                return Ok(false);
            }
            stage.apply(step.clone(), left)?;
        }
        let Some(level) = stage.level(value) else {
            return Ok(false);
        };
        let s = &stage.s;
        let roots: Vec<usize> = stage.named.values().copied().collect();
        let small = |p: &Poly| p.degree() <= DEGREE;
        let mut rest = s.objective.minus(&level);
        for block in &proof.squares {
            let Some(sum) = stage.block(block, left)? else {
                return Ok(false);
            };
            rest.combine(&sum, &-Q::one());
            bounded(rest.0.len())?;
        }
        for t in &averages.tables {
            if t.zone > DEGREE {
                return Ok(false);
            }
            let mut basis = vec![];
            for b in &t.basis {
                let mut line = BTreeMap::new();
                for (a, p) in b {
                    let p = Poly::read(p, &s.names)?;
                    let own = if *a < self.kinds.len() {
                        self.alone(*a)
                    } else {
                        return Ok(false);
                    };
                    let known = |x: usize| own.contains(&x) || roots.contains(&x);
                    if !p.0.keys().flat_map(|m| m.powers()).all(|x| known(x.0))
                        || p.degree() * 2 + t.zone * 2 > DEGREE
                    {
                        return Ok(false);
                    }
                    if line.insert(*a, p).is_some() {
                        return Ok(false);
                    }
                }
                basis.push(line);
            }
            let kinds = basis.iter().flat_map(|b| b.keys());
            if t.row.is_some()
                && (t.zone > 0 || kinds.collect::<std::collections::BTreeSet<_>>().len() > 1)
            {
                return Ok(false);
            }
            let gram = symmetric(&t.gram, basis.len(), &s.names)?;
            if t.zone > 0 && self.dimension < 2 || !stage.positive(&gram, left)? {
                return Ok(false);
            }
            let sum = self.table(t.zone, t.row, &basis, &gram, left)?;
            rest.combine(&sum, &-Q::one());
            bounded(rest.0.len())?;
        }
        for (k, a, w) in &averages.rows {
            let w = Poly::read(w, &s.names)?;
            let row = self.means.get(*k).filter(|m| m.equal).ok_or(BAD)?;
            let own = if *a < self.kinds.len() {
                self.alone(*a)
            } else {
                return Ok(false);
            };
            if !w
                .0
                .keys()
                .flat_map(|m| m.powers())
                .all(|x| own.contains(&x.0) || roots.contains(&x.0))
            {
                return Ok(false);
            }
            spend(left, row.size() * w.0.len())?;
            rest.combine(&self.mean(row, *a, &w).ok_or(BAD)?, &-Q::one());
            bounded(rest.0.len())?;
        }
        for (i, w) in &proof.equations {
            let w = Poly::read(w, &s.names)?.product(s.equal.get(*i).ok_or(BAD)?, left)?;
            rest.combine(&w, &-Q::one());
            bounded(rest.0.len())?;
        }
        if !small(&rest) {
            return Ok(false);
        }
        Ok(self.fold(&rest).is_zero() && proof.power == 0)
    }

    /// Declared unknowns by name, and the table of dot products.
    pub fn example(
        &self,
        placed: &Placed,
    ) -> (BTreeMap<String, String>, Vec<String>, Vec<PointTable>) {
        let field = &placed.field;
        let Some(w) = &self.whole else {
            return self.table_of(placed);
        };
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
        let example = values
            .range(..count)
            .map(|(i, x)| (w.s.names[*i].clone(), field.write(x)))
            .collect();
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
                coordinates: (0..self.dimension)
                    .map(|k| p.0.iter().map(|p| w.s.names[p[k]].clone()).collect())
                    .collect(),
                products: (0..n)
                    .map(|i| (0..n).map(|j| entry(i, j)).collect())
                    .collect(),
            });
        }
        (example, hidden, tables)
    }

    /// The same if the question names only the points: the shared numbers,
    /// then the numbers of every new pair of the table.
    fn table_of(
        &self,
        placed: &Placed,
    ) -> (BTreeMap<String, String>, Vec<String>, Vec<PointTable>) {
        let field = &placed.field;
        let n = self.kinds[0].size;
        let (dot, open) = &self.dots[&(0, 0)];
        let length = self.kinds[0].norm[0].clone().unwrap_or_default();
        let place = |i: usize, j: usize| placed.pairs[i.max(j) * (i.max(j) - 1) / 2 + i.min(j)];
        let at = |k: usize, x: usize| field.write(&placed.points[k].0[x]);
        let mut hidden: Vec<String> = self.globals.iter().map(|g| at(0, *g)).collect();
        let mut seen = vec![false; placed.points.len()];
        for j in 0..n {
            for k in (0..j).map(|i| place(i, j)) {
                if !std::mem::replace(&mut seen[k], true) {
                    hidden.extend(open.iter().map(|x| at(k, *x)));
                }
            }
        }
        let dots: Vec<String> = (0..placed.points.len())
            .map(|k| at(k, dot.unwrap_or(0)))
            .collect();
        let length = field.write(&length);
        let entry = |i: usize, j: usize| {
            if i == j {
                length.clone()
            } else {
                dots[place(i, j)].clone()
            }
        };
        let products = (0..n)
            .map(|i| (0..n).map(|j| entry(i, j)).collect())
            .collect();
        let table = PointTable {
            coordinates: vec![],
            products,
        };
        (BTreeMap::new(), hidden, vec![table])
    }

    /// The table of dot products as exact numbers, if there are such points.
    fn read_table(
        &self,
        field: &mut Field,
        t: &PointTable,
        n: usize,
        left: &mut usize,
    ) -> Result<Option<Places>> {
        if t.products.len() != n || t.products.iter().any(|r| r.len() != n) {
            return Ok(None);
        }
        // Each entry by the place of its number, the same for equal numbers.
        let mut known: HashMap<&String, usize> = HashMap::new();
        let mut places: HashMap<Poly, usize> = HashMap::new();
        let mut values = vec![];
        let mut index: Vec<Vec<usize>> = vec![];
        for r in &t.products {
            let mut row = vec![];
            for v in r {
                spend(left, 1)?;
                if !known.contains_key(v) {
                    let p = field.read(v)?;
                    let next = places.len();
                    let k = *places.entry(p.clone()).or_insert(next);
                    if k == next {
                        values.push(p);
                    }
                    known.insert(v, k);
                }
                row.push(known[v]);
            }
            index.push(row);
        }
        if (0..n).any(|i| (0..i).any(|j| index[i][j] != index[j][i])) {
            return Ok(None);
        }
        let real = spans(field, &values, &|i, j| index[i][j], n, self.dimension, left)?;
        Ok(real.then_some((values, index)))
    }

    /// The same if the question names only the points.
    fn table_attains(
        &self,
        field: &mut Field,
        hidden: &[String],
        tables: &[PointTable],
        left: &mut usize,
    ) -> Result<Option<(Poly, bool)>> {
        let [t] = tables else { return Ok(None) };
        let n = self.kinds[0].size;
        let (Some(dot), open) = &self.dots[&(0, 0)] else {
            return Ok(None);
        };
        let mut rest = vec![];
        for v in hidden {
            rest.push(field.read(v)?);
        }
        let mut rest = rest.into_iter();
        let Some((values, index)) = self.read_table(field, t, n, left)? else {
            return Ok(None);
        };
        if !t.coordinates.is_empty() {
            return Ok(None);
        }
        let mut start = vec![Poly::default(); self.s.names.len()];
        for g in &self.globals {
            start[*g] = rest.next().ok_or(BAD)?;
        }
        let norms: Vec<Poly> = self.kinds[0].norm.iter().flatten().cloned().collect();
        let [a, b] = &norms[..] else { return Ok(None) };
        let mut seen: Vec<([usize; 3], usize, Poly)> = vec![];
        for j in 0..n {
            for i in 0..j {
                spend(left, 1)?;
                let key = [index[i][i], index[j][j], index[i][j]];
                if let Some(k) = seen.iter_mut().find(|x| x.0 == key) {
                    k.1 += 1;
                    continue;
                }
                if seen.len() > 64 {
                    return Ok(None);
                }
                let mut x = start.clone();
                // The lengths are unknowns or known numbers.
                let [first, second, both] = key.map(|k| values[k].clone());
                (x[0], x[1], x[*dot]) = (first, second, both);
                for k in open {
                    x[*k] = rest.next().ok_or(BAD)?;
                }
                let fits = field.value(a, &x, left)? == x[0] && field.value(b, &x, left)? == x[1];
                if !fits || !self.s.attained(field, &x, left)? {
                    return Ok(None);
                }
                seen.push((key, 1, field.value(&self.s.objective, &x, left)?));
            }
        }
        if rest.next().is_some() {
            return Ok(None);
        }
        let mut sum = Poly::default();
        for (_, k, v) in &seen {
            sum.combine(v, &Q::new((*k).into(), self.amount().into()));
        }
        let alike = seen.iter().all(|x| x.2 == seen[0].2);
        Ok(Some((sum, alike)))
    }

    /// Whether recorded numbers meet every row. Then the objective there, and
    /// whether every pair has the same.
    pub fn attains(
        &self,
        field: &mut Field,
        example: &BTreeMap<String, String>,
        hidden: &[String],
        tables: &[PointTable],
        left: &mut usize,
    ) -> Result<Option<(Poly, bool)>> {
        let Some(w) = &self.whole else {
            return if example.is_empty() {
                self.table_attains(field, hidden, tables, left)
            } else {
                Ok(None)
            };
        };
        let base = w.s.names.len();
        let mut at: HashMap<usize, Poly> = HashMap::new();
        let place: HashMap<&String, usize> =
            w.s.names.iter().enumerate().map(|(i, n)| (n, i)).collect();
        for (n, v) in example {
            at.insert(*place.get(n).ok_or(BAD)?, field.read(v)?);
        }
        let own =
            w.s.names
                .iter()
                .enumerate()
                .filter(|n| n.1.starts_with('~'));
        let own: Vec<usize> = own.map(|x| x.0).collect();
        if own.len() != hidden.len() {
            return Ok(None);
        }
        for (i, v) in own.into_iter().zip(hidden) {
            at.insert(i, field.read(v)?);
        }
        let inside = w
            .points
            .as_ref()
            .map_or(0, |p| p.0.iter().map(Vec::len).sum());
        if at.len() + inside != base || tables.len() != usize::from(w.points.is_some()) {
            return Ok(None);
        }
        if let (Some(p), [t]) = (&w.points, tables) {
            let n = p.0.len();
            let names = |k: usize| p.0.iter().map(move |p| &w.s.names[p[k]]);
            let same = t.coordinates.len() == self.dimension
                && (t.coordinates.iter().enumerate()).all(|(k, c)| c.iter().eq(names(k)));
            let table = if same {
                self.read_table(field, t, n, left)?
            } else {
                None
            };
            let Some((values, index)) = table else {
                return Ok(None);
            };
            for (j, row) in index.iter().enumerate() {
                for (i, k) in row.iter().enumerate().take(j + 1) {
                    at.insert(base + super::wide::pair(i, j), values[*k].clone());
                }
            }
        }
        Ok(w.value(field, &at, left)?.map(|v| (v, false)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_elements_trade_places() {
        // Pairs (0,1), (0,2), (1,2), (0,3), (1,3), (2,3) hold their own pair.
        let placed = Placed {
            field: Field::default(),
            points: vec![],
            pairs: (0..6).collect(),
        };
        // With 1 and 3 traded, (0,1) holds what (0,3) held, and so on.
        assert_eq!(swapped(&placed, 1, 3, 4).pairs, [3, 1, 5, 0, 4, 2]);
        assert_eq!(swapped(&placed, 0, 1, 4).pairs, [0, 2, 1, 4, 3, 5]);
        let back = swapped(&swapped(&placed, 1, 3, 4), 1, 3, 4);
        assert_eq!(back.pairs, placed.pairs);
    }
}
