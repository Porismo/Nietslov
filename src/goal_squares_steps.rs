//! Steps that change a statement but not its best value. A search chooses
//! them, a replay repeats them and checks the reason for each.
use super::{
    number::Field,
    polynomial::{Monomial, Poly},
    scalar::{invert, multiply, Rationals, Scalars},
    spend, weave, SquareBlock, Statement, BAD, DEGREE, SPENT, WIDTH,
};
use crate::{goal::projection::number, Rational as Q, Result};
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Step {
    /// Two opposite inequalities are an equation.
    Opposite { first: usize, second: usize },
    /// An equation gives an unknown in terms of the others.
    Solve { equation: usize, unknown: String },
    /// The objective loses these multiples of products of equations, given
    /// by the power of each. All of them are zero.
    Express {
        terms: Vec<(String, Vec<(usize, u32)>)>,
    },
    /// A new unknown is the inverse of a row that is never zero.
    Inverse {
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        strict: bool,
        row: usize,
    },
    /// A new unknown is this irrational number.
    Root { number: String },
    /// Linear motions that keep every row, the objective and a weighted sum
    /// of squares. Such an orbit has a point where the listed unknown is
    /// largest, so there its velocities are zero. Later motions fix all
    /// unknowns that were listed before.
    Turn {
        #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
        weights: BTreeMap<String, String>,
        moves: Vec<Move>,
    },
    /// All rows and the objective survive a common positive factor on powers
    /// of the unknowns. The sum of these nonnegative unknowns becomes one.
    Scale {
        powers: BTreeMap<String, i32>,
        sum: Vec<String>,
    },
    /// Squares, times rows, and multiples of equations that add up to zero.
    /// No term is negative, so every one of them is zero.
    Vanish {
        squares: Vec<SquareBlock>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        equations: Vec<(usize, String)>,
    },
    /// This row is a positive multiple of the objective plus a constant. It
    /// is not negative, so its square is least where the objective is.
    Square { row: usize },
    /// The same for a higher power.
    Power { row: usize, power: u32 },
    /// This row, or this equation, is a power of the unknown times a factor,
    /// less something that is not negative. The signs of the unknowns show
    /// that and the sign of one of the two. The other one has it as well,
    /// which is a new row.
    Sign {
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        equation: bool,
        row: usize,
        unknown: String,
    },
    /// Squares, times rows, and multiples of equations add up to the
    /// objective less this value. The difference is a new row.
    Floor {
        value: String,
        squares: Vec<SquareBlock>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        equations: Vec<(usize, String)>,
    },
    /// Rows and objective are constant in this direction, so one unknown that
    /// it moves is zero from now on.
    Slide {
        unknown: String,
        direction: BTreeMap<String, String>,
    },
    /// Any two of these unknowns can change places, so they may ascend.
    Sort { unknowns: Vec<String> },
    /// These unknowns are measured from here. No step follows this one.
    Shift { from: BTreeMap<String, String> },
}

/// Velocities of the unknowns, each a sum of multiples of unknowns.
type Motion = BTreeMap<String, BTreeMap<String, String>>;

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Move {
    pub unknown: String,
    pub motions: Vec<Motion>,
}

type Matrix = BTreeMap<usize, Line<usize>>;
/// A row of a sparse matrix.
pub(super) type Line<K> = BTreeMap<K, Q>;

/// Reduced echelon form, by first column. It ends early at full rank.
pub(super) fn echelon<K: Copy + Ord>(
    rows: impl Iterator<Item = Line<K>>,
    width: usize,
    left: &mut usize,
) -> Result<BTreeMap<K, Line<K>>> {
    let mut done = BTreeMap::<K, Line<K>>::new();
    for mut row in rows {
        let hits: Vec<K> = row
            .keys()
            .filter(|c| done.contains_key(c))
            .copied()
            .collect();
        for c in hits {
            if let Some(v) = row.get(&c).cloned() {
                subtract(&mut row, &v, &done[&c]);
            }
        }
        let Some((&c, v)) = row.iter().next() else {
            continue;
        };
        let by = v.recip();
        row.values_mut().for_each(|v| *v *= &by);
        spend(left, done.len() * row.len())?;
        for other in done.values_mut() {
            if let Some(v) = other.get(&c).cloned() {
                subtract(other, &v, &row);
            }
        }
        done.insert(c, row);
        if done.len() == width {
            break;
        }
    }
    Ok(done)
}

/// The derivative of p in this direction.
fn along(p: &Poly, by: &BTreeMap<usize, Q>) -> Poly {
    let mut sum = Poly::default();
    for (i, c) in by {
        sum.combine(&p.derivative(*i), c);
    }
    sum
}

/// c > 0 and d with p = c * f + d.
fn rising(p: &Poly, f: &Poly) -> Option<(Q, Q)> {
    let (m, v) = f.0.iter().find(|x| *x.0 != Monomial::ONE)?;
    let c = p.get(*m) / v;
    let rest = p.minus(&f.scaled(&c));
    (c.is_positive() && rest.degree() == 0).then(|| (c, rest.get(Monomial::ONE)))
}

/// A statement after some steps.
#[derive(Clone)]
pub(super) struct Stage {
    pub s: Statement,
    pub field: Field,
    /// The unknowns that stand for roots of the field.
    pub named: BTreeMap<usize, usize>,
    /// In this order, each unknown in terms of those that remain.
    pub solved: Vec<(usize, Poly)>,
    pub steps: Vec<Step>,
    /// The objective is the square of this multiple of the original one plus
    /// this constant, or another power of it.
    pub squared: Option<(Q, Q)>,
    pub power: u32,
}

impl Stage {
    pub fn new(s: Statement, field: Field) -> Self {
        Self {
            s,
            field,
            named: BTreeMap::new(),
            solved: vec![],
            steps: vec![],
            squared: None,
            power: 2,
        }
    }

    /// An unknown that a step may change. A number stays what it is, and an
    /// unknown that was solved for has its value elsewhere.
    fn unknown(&self, name: &str) -> Result<usize> {
        let i = self.s.names.iter().position(|n| n == name).ok_or(BAD)?;
        let fixed = self.named.values().any(|k| *k == i) || self.solved.iter().any(|x| x.0 == i);
        (!fixed).then_some(i).ok_or_else(|| BAD.into())
    }

    fn fresh(&mut self) -> Result<usize> {
        self.s.fresh()?;
        Ok(self.s.names.len() - 1)
    }

    pub fn apply(&mut self, step: Step, left: &mut usize) -> Result<()> {
        if matches!(self.steps.last(), Some(Step::Shift { .. })) {
            return Err(BAD.into());
        }
        match &step {
            Step::Opposite { first, second } => {
                let row = |i: &usize| self.s.least.get(*i).ok_or(BAD);
                let (p, q) = (row(first)?.primitive(), row(second)?.primitive());
                if p != q.scaled(&-Q::one()) {
                    return Err(BAD.into());
                }
                self.s.equal.push(p);
            }
            Step::Solve { equation, unknown } => {
                let i = self.unknown(unknown)?;
                let p = self.s.equal.get(*equation).ok_or(BAD)?;
                let by = explicit(p, i).ok_or(BAD)?;
                for p in self.s.rows_mut() {
                    *p = p.substitute(i, &by, left)?;
                }
                for (_, p) in &mut self.solved {
                    *p = p.substitute(i, &by, left)?;
                }
                self.solved.push((i, by));
            }
            Step::Express { terms } => {
                for (c, powers) in terms {
                    let mut p = Poly::constant(number(c)?);
                    let some = powers.iter().any(|x| x.1 > 0);
                    if !some || powers.iter().any(|x| x.1 > DEGREE) {
                        return Err(BAD.into());
                    }
                    for (i, k) in powers {
                        let row = self.s.equal.get(*i).ok_or(BAD)?;
                        for _ in 0..*k {
                            p = p.product(row, left)?;
                        }
                    }
                    self.s.objective = self.s.objective.minus(&p);
                }
            }
            Step::Inverse { strict, row } => {
                let p = if *strict {
                    if !self.s.strict.get(*row).copied().unwrap_or(false) {
                        return Err(BAD.into());
                    }
                    self.s.least.get(*row).ok_or(BAD)?.clone()
                } else {
                    self.s.apart.get(*row).ok_or(BAD)?.clone()
                };
                let i = self.fresh()?;
                let mut q = p.product(&Poly::unknown(i), left)?;
                q.add(Monomial::ONE, -Q::one());
                self.s.equal.push(q);
                if *strict {
                    self.s.least.push(Poly::unknown(i));
                    self.s.strict.push(true);
                }
            }
            Step::Root { number } => {
                let x = self.field.read(number)?;
                let r = self.field.index(&x).ok_or(BAD)?;
                let i = self.fresh()?;
                let mut p = Poly::default();
                for (k, c) in self.field.equation(r).iter().enumerate() {
                    let c = renamed(c, &self.named).ok_or(BAD)?;
                    let power = Poly::term(Monomial::power(i, k as u32), Q::one());
                    p.combine(&c.product(&power, left)?, &Q::one());
                }
                self.s.equal.push(p);
                self.named.insert(r, i);
            }
            Step::Turn { weights, moves } => {
                if self.steps.iter().any(|s| matches!(s, Step::Turn { .. })) {
                    return Err(BAD.into());
                }
                let mut size = vec![Q::one(); self.s.names.len()];
                for (n, w) in weights {
                    size[self.unknown(n)?] = number(w)?;
                }
                if !size.iter().all(Q::is_positive) {
                    return Err(BAD.into());
                }
                let mut fixed = vec![];
                let mut rows = vec![];
                for m in moves {
                    let i = self.unknown(&m.unknown)?;
                    for motion in &m.motions {
                        let mut a = Matrix::new();
                        for (n, row) in motion {
                            let to = a.entry(self.unknown(n)?).or_default();
                            for (k, c) in row {
                                to.insert(self.unknown(k)?, number(c)?);
                            }
                        }
                        if !self.keeps(&a, &size, left)? || fixed.iter().any(|i| a.contains_key(i))
                        {
                            return Err(BAD.into());
                        }
                        rows.push(velocity(&a, i));
                    }
                    fixed.push(i);
                }
                self.s.equal.extend(rows);
            }
            Step::Scale { powers, sum } => {
                let mut by = vec![0; self.s.names.len()];
                for (n, k) in powers {
                    by[self.unknown(n)?] = *k;
                }
                let mut p = Poly::constant(-Q::one());
                let mut positive = false;
                let mut same = vec![];
                for n in sum {
                    let i = self.unknown(n)?;
                    let x = Poly::unknown(i);
                    let row = self.s.least.iter().position(|p| *p == x).ok_or(BAD)?;
                    positive |= self.s.strict[row];
                    same.push(by[i]);
                    p.combine(&x, &Q::one());
                }
                same.dedup();
                let even = same.len() == 1 && same[0] != 0;
                if !positive || !even || !self.scales(&by) {
                    return Err(BAD.into());
                }
                self.s.equal.push(p);
            }
            Step::Vanish { squares, equations } => {
                let mut sum = Poly::default();
                let mut zero = vec![];
                for block in squares {
                    let (factor, basis, gram) = self.parts(block, left)?.ok_or(BAD)?;
                    let all = weave(&basis, &gram, left)?.product(&factor, left)?;
                    sum.combine(&all, &Q::one());
                    for row in &gram {
                        let mut p = Poly::default();
                        for (c, b) in row.iter().zip(&basis) {
                            p.combine(&b.product(c, left)?, &Q::one());
                        }
                        zero.push(p.product(&factor, left)?);
                    }
                }
                for (i, by) in equations {
                    let by = Poly::read(by, &self.s.names)?;
                    let row = self.s.equal.get(*i).ok_or(BAD)?;
                    sum.combine(&by.product(row, left)?, &Q::one());
                }
                if !sum.is_zero() {
                    return Err(BAD.into());
                }
                for p in zero {
                    let p = p.primitive();
                    let known = |q: &Poly| *q == p || *q == p.scaled(&-Q::one());
                    if !p.is_zero() && !self.s.equal.iter().any(known) {
                        self.s.equal.push(p);
                    }
                }
            }
            Step::Slide { unknown, direction } => {
                let i = self.unknown(unknown)?;
                let mut by = BTreeMap::new();
                for (n, c) in direction {
                    by.insert(self.unknown(n)?, number(c)?);
                }
                let moves = by.get(&i).is_some_and(|c| !c.is_zero());
                if !moves || self.s.rows().any(|p| !along(p, &by).is_zero()) {
                    return Err(BAD.into());
                }
                for p in self.s.rows_mut() {
                    *p = p.substitute(i, &Poly::default(), left)?;
                }
                self.solved.push((i, Poly::default()));
            }
            Step::Sort { unknowns } => {
                let all = unknowns
                    .iter()
                    .map(|n| self.unknown(n))
                    .collect::<Result<Vec<_>>>()?;
                if !self.s.exchanges(&all) {
                    return Err(BAD.into());
                }
                for pair in all.windows(2) {
                    let gap = Poly::unknown(pair[1]).minus(&Poly::unknown(pair[0]));
                    self.s.least.push(gap);
                    self.s.strict.push(false);
                }
            }
            Step::Square { row } => self.raise(*row, 2, left)?,
            Step::Power { row, power } if *power > 2 => self.raise(*row, *power, left)?,
            Step::Power { .. } => return Err(BAD.into()),
            Step::Sign {
                equation,
                row,
                unknown,
            } => {
                let i = self.unknown(unknown)?;
                let known = self.s.signs();
                let found = self.s.forced(&known, (*equation, *row), i, left)?;
                let (p, strict) = found.ok_or(BAD)?;
                self.s.least.push(p);
                self.s.strict.push(strict);
            }
            Step::Floor {
                value,
                squares,
                equations,
            } => {
                let mut row = self.s.objective.clone();
                row.add(Monomial::ONE, -number(value)?);
                let mut rest = row.clone();
                for block in squares {
                    let sum = self.block(block, left)?.ok_or(BAD)?;
                    rest.combine(&sum, &-Q::one());
                }
                for (i, by) in equations {
                    let by = Poly::read(by, &self.s.names)?;
                    let p = self.s.equal.get(*i).ok_or(BAD)?;
                    rest.combine(&by.product(p, left)?, &-Q::one());
                }
                if !rest.is_zero() {
                    return Err(BAD.into());
                }
                self.s.least.push(row);
                self.s.strict.push(false);
            }
            Step::Shift { from } => {
                for (n, c) in from {
                    let i = self.unknown(n)?;
                    self.s.shift(i, &number(c)?, left)?;
                }
            }
        }
        self.steps.push(step);
        Ok(())
    }

    /// Put a power of a row in place of the objective.
    fn raise(&mut self, row: usize, power: u32, left: &mut usize) -> Result<()> {
        let p = self.s.least.get(row).ok_or(BAD)?;
        let by = rising(p, &self.s.objective).filter(|_| self.squared.is_none());
        self.squared = Some(by.ok_or(BAD)?);
        self.power = power;
        let mut all = p.clone();
        for _ in 1..power {
            all = all.product(p, left)?;
        }
        self.s.objective = all;
        Ok(())
    }

    /// If the objective is a polynomial in what the equations fix, replace
    /// it by its value.
    pub fn express(&mut self, left: &mut usize) -> Result<bool> {
        const TERMS: usize = 200;
        let s = &self.s;
        let split = |p: &Poly| {
            let c = p.get(Monomial::ONE);
            (p.minus(&Poly::constant(c.clone())), c)
        };
        let (f, _) = split(&s.objective);
        let rows: Vec<(usize, Poly, Q)> = (s.equal.iter().enumerate())
            .filter(|x| x.1.degree() > 0)
            .map(|(i, p)| (i, split(p)))
            .map(|(i, (p, c))| (i, p, c))
            .collect();
        if f.is_zero() || rows.is_empty() || rows.len() > WIDTH {
            return Ok(f.is_zero());
        }
        // Exact Dixon p-adic fast path when the objective and every equation are
        // affine-linear (eliminates single-prime 10^9 denominator reconstruction failures).
        if f.degree() == 1 && rows.iter().all(|(_, p, _)| p.degree() == 1) {
            let nvars = s.names.len();
            spend(left, rows.len() * nvars)?;
            let to_row = |p: &Poly| -> Vec<Q> {
                let mut v = vec![Q::zero(); nvars];
                for (m, c) in &p.0 {
                    if let Some((var, 1)) = m.powers().next() {
                        v[var] = c.clone();
                    }
                }
                v
            };
            let mat: Vec<Vec<Q>> = rows.iter().map(|(_, p, _)| to_row(p)).collect();
            let query = to_row(&f);
            if let Ok(fac) = crate::linear::factor(&mat, &[query]) {
                if let Some(Some(weights)) = fac.queries.into_iter().next() {
                    let terms: Vec<(String, Vec<(usize, u32)>)> = fac
                        .ports
                        .into_iter()
                        .zip(weights)
                        .filter(|(_, w)| !w.is_zero())
                        .map(|(k, w)| (w.to_string(), vec![(rows[k].0, 1)]))
                        .collect();
                    let mut next = self.clone();
                    next.apply(Step::Express { terms }, left)?;
                    if next.s.objective.degree() == 0 {
                        *self = next;
                        return Ok(true);
                    }
                }
            }
            return Ok(false);
        }
        // Products of the rows, of the right degree if all are homogeneous.
        let top = f.degree();
        let even = |p: &Poly| p.0.keys().all(|m| m.degree() == p.degree());
        let same = even(&f) && rows.iter().all(|r| even(&r.1));
        let mut all = vec![(Monomial::ONE, 0)];
        for (k, (_, p, _)) in rows.iter().enumerate() {
            let mut at = 0;
            while at < all.len() {
                let (m, d) = all[at];
                if d + p.degree() <= top && all.len() < 8 * TERMS {
                    all.push((m.times(Monomial::power(k, 1)), d + p.degree()));
                }
                at += 1;
            }
        }
        let used: BTreeSet<Monomial> = all
            .into_iter()
            .filter(|x| x.1 == top || !same && x.1 > 0)
            .map(|x| x.0)
            .collect();
        let used: Vec<Monomial> = used.into_iter().collect();
        if used.is_empty() || used.len() > TERMS {
            return Ok(false);
        }
        // Compare values at small points, modulo a prime.
        let p = Rationals.prime();
        let image = |q: &Poly| -> Option<Vec<(u64, Monomial)>> {
            q.0.iter()
                .map(|(m, c)| Some((Rationals.image(c)?, *m)))
                .collect()
        };
        let Some(target) = image(&f) else {
            return Ok(false);
        };
        let Some(parts) = rows.iter().map(|r| image(&r.1)).collect::<Option<Vec<_>>>() else {
            return Ok(false);
        };
        let at = |q: &Vec<(u64, Monomial)>, x: &[u64]| {
            let raise = |v, (i, k): (usize, u32)| (0..k).fold(v, |v, _| multiply(v, x[i], p));
            q.iter()
                .fold(0, |sum, (c, m)| (sum + m.powers().fold(*c, raise)) % p)
        };
        let mut seed = 1u64;
        let mut done: Vec<(usize, Vec<u64>)> = vec![];
        let n = used.len();
        for _ in 0..n + 8 {
            let mut next = || {
                seed = seed
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                seed >> 40
            };
            let x: Vec<u64> = s.names.iter().map(|_| next()).collect();
            spend(left, f.0.len() + n * n)?;
            let y: Vec<u64> = parts.iter().map(|q| at(q, &x)).collect();
            let value = |m: &Monomial| at(&vec![(1, *m)], &y);
            let mut row: Vec<u64> = used.iter().map(value).chain([at(&target, &x)]).collect();
            let subtract = |row: &mut [u64], c: u64, other: &[u64]| {
                for (a, b) in row.iter_mut().zip(other) {
                    *a = (*a + p - multiply(c, *b, p)) % p;
                }
            };
            for (c, other) in &done {
                let by = row[*c];
                subtract(&mut row, by, other);
            }
            let Some(c) = row.iter().position(|v| *v != 0) else {
                continue;
            };
            if c == n {
                return Ok(false);
            }
            let by = invert(row[c], p);
            row.iter_mut().for_each(|v| *v = multiply(*v, by, p));
            for (_, other) in &mut done {
                let by = other[c];
                subtract(other, by, &row);
            }
            done.push((c, row));
        }
        // The same polynomial in the equations themselves.
        let mut form = Poly::default();
        for (c, row) in &done {
            let Some(q) = fraction(row[n], p) else {
                return Ok(false);
            };
            form.add(used[*c], q);
        }
        for (k, (_, _, c)) in rows.iter().enumerate() {
            let mut by = Poly::unknown(k);
            by.add(Monomial::ONE, -c);
            form = form.substitute(k, &by, left)?;
        }
        let term = |(m, c): (&Monomial, &Q)| {
            (
                c.to_string(),
                m.powers().map(|(k, e)| (rows[k].0, e)).collect(),
            )
        };
        let terms = form
            .0
            .iter()
            .filter(|x| *x.0 != Monomial::ONE)
            .map(term)
            .collect();
        let mut next = self.clone();
        next.apply(Step::Express { terms }, left)?;
        let done = next.s.objective.degree() == 0;
        if done {
            *self = next;
        }
        Ok(done)
    }

    /// Whether the rows, the objective and the weighted squares are constant
    /// along this motion.
    fn keeps(&self, a: &Matrix, size: &[Q], left: &mut usize) -> Result<bool> {
        for (i, row) in a {
            for (k, c) in row {
                let back = a
                    .get(k)
                    .and_then(|r| r.get(i))
                    .cloned()
                    .unwrap_or_else(Q::zero);
                if !(&size[*i] * c + &size[*k] * back).is_zero() {
                    return Ok(false);
                }
            }
        }
        for p in self.s.rows() {
            let mut sum = Poly::default();
            for i in a.keys().filter(|i| p.uses(**i)) {
                sum.combine(
                    &p.derivative(*i).product(&velocity(a, *i), left)?,
                    &Q::one(),
                );
            }
            if !sum.is_zero() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether every row only gains a factor, and the objective gains none.
    fn scales(&self, by: &[i32]) -> bool {
        // The powers come from the proof. They must not overflow.
        let one = |(i, k): (usize, u32)| i64::from(by[i]) * i64::from(k);
        let degree = |m: &Monomial| m.powers().map(one).sum::<i64>();
        let mut rows = self
            .s
            .equal
            .iter()
            .chain(&self.s.least)
            .chain(&self.s.apart);
        rows.all(|p| {
            let mut all = p.0.keys().map(degree);
            let first = all.next();
            all.all(|k| Some(k) == first)
        }) && self.s.objective.0.keys().all(|m| degree(m) == 0)
    }

    /// Use opposite inequalities and solve equations for single unknowns, as
    /// long as no degree grows. With `sparse` only trivial ones are used.
    pub fn settle(&mut self, sparse: bool, left: &mut usize) -> Result<()> {
        for second in 0..self.s.least.len() {
            let p = self.s.least[second].primitive().scaled(&-Q::one());
            spend(left, self.s.least.len())?;
            let first = self.s.least[..second]
                .iter()
                .position(|q| q.primitive() == p);
            if let Some(first) = first.filter(|_| !p.is_zero()) {
                self.apply(Step::Opposite { first, second }, left)?;
            }
        }
        let top = self.s.rows().map(Poly::degree).max().unwrap_or(0);
        let mut at = 0;
        while at < self.s.equal.len() {
            let p = &self.s.equal[at];
            let own = p.0.keys().filter(|m| m.degree() == 1);
            let own = own.map(|m| m.powers().next().unwrap().0);
            let choice = own
                .filter_map(|i| Some((i, explicit(p, i)?)))
                .max_by_key(|x| x.0);
            let choice = choice.filter(|(_, by)| !sparse || by.degree() <= 1 && by.0.len() <= 1);
            if let Some((i, by)) = choice {
                let mut next = self.clone();
                let unknown = self.s.names[i].clone();
                match next.apply(
                    Step::Solve {
                        equation: at,
                        unknown,
                    },
                    left,
                ) {
                    Err(e) if e == SPENT => return Err(e),
                    Ok(()) if by.degree() <= 1 || next.s.rows().all(|p| p.degree() <= top) => {
                        *self = next;
                        at = 0;
                        continue;
                    }
                    _ => {}
                }
            }
            at += 1;
        }
        Ok(())
    }

    /// Give the unknowns that were solved for their values.
    pub fn complete(&self, field: &Field, x: &mut [Poly], left: &mut usize) -> Result<()> {
        for (i, by) in &self.solved {
            x[*i] = field.value(by, x, left)?;
        }
        Ok(())
    }

    /// The row whose square can stand for the objective. It holds the best
    /// constant bound that is given.
    pub fn floor(&self) -> Option<usize> {
        let s = &self.s;
        let rows = s.least.iter().enumerate();
        rows.filter_map(|(i, p)| rising(p, &s.objective).map(|(c, d)| (d / c, i)))
            .min()
            .map(|x| x.1)
    }

    /// A value of the original objective as a value of this one. A row that
    /// is not negative is at least any number whose square, or other power,
    /// is no larger.
    pub fn value(&self, value: &Poly, left: &mut usize) -> Result<Poly> {
        let Some((c, d)) = &self.squared else {
            return Ok(value.clone());
        };
        let mut w = value.scaled(c);
        w.add(Monomial::ONE, d.clone());
        (1..self.power).try_fold(w.clone(), |v, _| self.field.product(&v, &w, left))
    }

    /// A number in terms of the unknowns that stand for its roots.
    pub fn level(&self, value: &Poly) -> Option<Poly> {
        renamed(value, &self.named)
    }

    /// The number behind such a term.
    pub fn number(&self, p: &Poly) -> Option<Poly> {
        renamed(p, &self.named.iter().map(|(r, i)| (*i, *r)).collect())
    }

    /// Whether a symmetric matrix of such numbers is positive semidefinite.
    pub fn positive(&self, a: &[Vec<Poly>], left: &mut usize) -> Result<bool> {
        let line = |r: &Vec<Poly>| r.iter().map(|p| self.number(p)).collect::<Option<Vec<_>>>();
        let a: Option<Vec<_>> = a.iter().map(line).collect();
        a.map_or(Ok(false), |a| self.field.positive(&a, left))
    }

    /// Remove continuous symmetries of the unknowns.
    pub fn turn(&mut self, left: &mut usize) -> Result<()> {
        let n = self.s.names.len();
        let mut sizes = vec![vec![Q::one(); n]];
        // Squares in one row can show the weights that a motion keeps.
        for p in self.s.rows() {
            let square = |i: usize| p.get(Monomial::power(i, 2));
            let w: Vec<Q> = (0..n).map(square).collect();
            let sign = if w.iter().any(Q::is_negative) {
                -Q::one()
            } else {
                Q::one()
            };
            let w: Vec<Q> = w.iter().map(|w| w * &sign).collect();
            if w.iter().filter(|w| w.is_positive()).count() > 1 && !w.iter().any(Q::is_negative) {
                let w: Vec<Q> = w
                    .into_iter()
                    .map(|w| if w.is_zero() { Q::one() } else { w })
                    .collect();
                if !sizes.contains(&w) {
                    sizes.push(w);
                }
            }
        }
        sizes.truncate(6);
        // The weights that leave the most freedom.
        let mut best = (vec![], vec![]);
        for size in sizes {
            let all = self.motions(&size, left)?;
            if all.len() > best.1.len() {
                best = (size, all);
            }
        }
        let (size, mut all) = best;
        if !all.is_empty() {
            let mut moves = vec![];
            // Velocities that are zero already.
            let mut zero: Vec<BTreeMap<usize, Q>> = vec![];
            while !all.is_empty() {
                let row = |a: &Matrix, i: usize| a.get(&i).cloned().unwrap_or_default();
                let fresh = |i: usize| -> Vec<usize> {
                    let rows = zero.iter().cloned().chain(all.iter().map(|a| row(a, i)));
                    independent(rows.collect())
                        .into_iter()
                        .filter_map(|k| k.checked_sub(zero.len()))
                        .collect()
                };
                // The unknown whose velocities give the most new equations.
                let Some(i) = (0..n).max_by_key(|i| (fresh(*i).len(), std::cmp::Reverse(*i)))
                else {
                    break;
                };
                let chosen = fresh(i);
                if chosen.is_empty() {
                    break;
                }
                zero.extend(chosen.iter().map(|k| row(&all[*k], i)));
                let motion = |k: &usize| -> Motion {
                    let name = |i: &usize| self.s.names[*i].clone();
                    let line = |r: &BTreeMap<usize, Q>| {
                        r.iter().map(|(k, c)| (name(k), c.to_string())).collect()
                    };
                    all[*k].iter().map(|(i, r)| (name(i), line(r))).collect()
                };
                moves.push(Move {
                    unknown: self.s.names[i].clone(),
                    motions: chosen.iter().map(motion).collect(),
                });
                all = fixing(all, i);
            }
            if !moves.is_empty() {
                let name = |i: usize| self.s.names[i].clone();
                let weights = size.iter().enumerate().filter(|w| !w.1.is_one());
                let weights = weights.map(|(i, w)| (name(i), w.to_string())).collect();
                return self.apply(Step::Turn { weights, moves }, left);
            }
        }
        Ok(())
    }

    /// Fix one unknown for every direction in which nothing changes.
    pub fn slide(&mut self, left: &mut usize) -> Result<()> {
        let live = self.s.live();
        let mut rows: BTreeMap<(usize, Monomial), BTreeMap<usize, Q>> = BTreeMap::new();
        for (r, p) in self.s.rows().enumerate() {
            for &i in &live {
                for (m, c) in p.derivative(i).0 {
                    rows.entry((r, m)).or_default().insert(i, c);
                }
            }
        }
        let done = echelon(rows.into_values(), live.len(), left)?;
        for i in live.iter().filter(|i| !done.contains_key(i)) {
            let mut direction = BTreeMap::from([(self.s.names[*i].clone(), "1".to_string())]);
            for (k, row) in &done {
                if let Some(c) = row.get(i) {
                    direction.insert(self.s.names[*k].clone(), (-c).to_string());
                }
            }
            let unknown = self.s.names[*i].clone();
            self.apply(Step::Slide { unknown, direction }, left)?;
        }
        Ok(())
    }

    /// Let the largest set of alike unknowns ascend. Order tells apart what
    /// symmetry makes equal on average.
    pub fn sorted(&self, left: &mut usize) -> Result<Option<Self>> {
        let all = self.s.alike(left)?;
        if all.len() < 3 {
            return Ok(None);
        }
        let unknowns = all.iter().map(|i| self.s.names[*i].clone()).collect();
        let mut next = self.clone();
        next.apply(Step::Sort { unknowns }, left)?;
        next.slide(left)?;
        next.settle(false, left)?;
        Ok(Some(next))
    }

    /// A basis of all motions that keep the weighted squares, the rows and
    /// the objective.
    fn motions(&self, size: &[Q], left: &mut usize) -> Result<Vec<Matrix>> {
        let live = self.s.live();
        let mut pairs = vec![];
        for (at, &i) in live.iter().enumerate() {
            pairs.extend(live[at + 1..].iter().map(|&k| (i, k)));
        }
        let unit = |(i, k): (usize, usize)| -> Matrix {
            let c = -(&size[i] / &size[k]);
            BTreeMap::from([
                (i, BTreeMap::from([(k, Q::one())])),
                (k, BTreeMap::from([(i, c)])),
            ])
        };
        // One column for every pair, one row for every monomial that a
        // combination of the motions must not produce.
        let mut rows: BTreeMap<(usize, Monomial), BTreeMap<usize, Q>> = BTreeMap::new();
        for (r, p) in self.s.rows().enumerate() {
            let slopes: BTreeMap<usize, Poly> =
                live.iter().map(|&i| (i, p.derivative(i))).collect();
            for (c, pair) in pairs.iter().enumerate() {
                let a = unit(*pair);
                let mut sum = Poly::default();
                for i in [pair.0, pair.1] {
                    if slopes[&i].degree() < DEGREE {
                        sum.combine(&slopes[&i].product(&velocity(&a, i), left)?, &Q::one());
                    }
                }
                for (m, v) in sum.0 {
                    rows.entry((r, m)).or_default().insert(c, v);
                }
            }
        }
        // One solution for every free column.
        let done = echelon(rows.into_values(), pairs.len(), left)?;
        let mut out = vec![];
        for free in (0..pairs.len()).filter(|c| !done.contains_key(c)) {
            let mut a = Matrix::new();
            let mut add = |c: usize, by: &Q| {
                for (i, row) in unit(pairs[c]) {
                    for (k, v) in row {
                        a.entry(i).or_default().insert(k, v * by);
                    }
                }
            };
            add(free, &Q::one());
            for (c, row) in &done {
                if let Some(v) = row.get(&free) {
                    add(*c, &-v);
                }
            }
            out.push(a);
        }
        Ok(out)
    }

    /// Fix a common factor of nonnegative unknowns.
    pub fn scale(&mut self, left: &mut usize) -> Result<()> {
        let live = self.s.live();
        // Exponent differences inside a row, and exponents of the objective,
        // must not see the factor.
        let mut rows: Vec<BTreeMap<usize, Q>> = vec![];
        let line = |m: &Monomial| -> BTreeMap<usize, Q> {
            m.powers()
                .map(|(i, k)| (i, Q::from_integer(k.into())))
                .collect()
        };
        for p in self
            .s
            .equal
            .iter()
            .chain(&self.s.least)
            .chain(&self.s.apart)
        {
            let mut all = p.0.keys();
            if let Some(first) = all.next() {
                for m in all {
                    let mut d = line(m);
                    subtract(&mut d, &Q::one(), &line(first));
                    rows.push(d);
                }
            }
        }
        rows.extend(self.s.objective.0.keys().map(line));
        let mut done: BTreeMap<usize, BTreeMap<usize, Q>> = BTreeMap::new();
        for mut row in rows {
            for (c, other) in &done {
                if let Some(v) = row.get(c).cloned() {
                    subtract(&mut row, &v, other);
                }
            }
            let Some((&c, v)) = row.iter().next() else {
                continue;
            };
            let by = v.recip();
            row.values_mut().for_each(|v| *v *= &by);
            for other in done.values_mut() {
                if let Some(v) = other.get(&c).cloned() {
                    subtract(other, &v, &row);
                }
            }
            done.insert(c, row);
        }
        for free in live.iter().filter(|c| !done.contains_key(c)) {
            let mut by = BTreeMap::from([(*free, Q::one())]);
            for (c, row) in &done {
                if let Some(v) = row.get(free) {
                    by.insert(*c, -v);
                }
            }
            let common = by.values().fold(crate::Int::one(), |a, v| {
                num_integer::Integer::lcm(&a, v.denom())
            });
            let whole = |v: &Q| {
                num_traits::ToPrimitive::to_i32(&(v * Q::from_integer(common.clone())).to_integer())
            };
            let Some(by) = by
                .iter()
                .map(|(i, v)| Some((*i, whole(v)?)))
                .collect::<Option<BTreeMap<_, _>>>()
            else {
                continue;
            };
            // The largest set of nonnegative unknowns with one exponent.
            let sign = |i: &usize| self.s.least.iter().position(|p| *p == Poly::unknown(*i));
            let mut sets: BTreeMap<i32, Vec<usize>> = BTreeMap::new();
            for (i, k) in by.iter().filter(|x| *x.1 != 0 && sign(x.0).is_some()) {
                sets.entry(*k).or_default().push(*i);
            }
            let strict = |v: &Vec<usize>| v.iter().any(|i| self.s.strict[sign(i).unwrap()]);
            let best = sets.into_values().filter(strict).max_by_key(Vec::len);
            if let Some(sum) = best {
                let name = |i: &usize| self.s.names[*i].clone();
                let step = Step::Scale {
                    powers: by.iter().map(|(i, k)| (name(i), *k)).collect(),
                    sum: sum.iter().map(name).collect(),
                };
                self.apply(step, left)?;
                return self.scale(left);
            }
        }
        Ok(())
    }
}

fn subtract<K: Copy + Ord>(row: &mut Line<K>, by: &Q, other: &Line<K>) {
    for (c, v) in other {
        let x = row.entry(*c).or_insert_with(Q::zero);
        *x -= by * v;
        if x.is_zero() {
            row.remove(c);
        }
    }
}

/// The places of a largest independent choice of rows.
fn independent(rows: Vec<BTreeMap<usize, Q>>) -> Vec<usize> {
    let mut done: Vec<(usize, BTreeMap<usize, Q>)> = vec![];
    let mut out = vec![];
    for (at, mut row) in rows.into_iter().enumerate() {
        for (c, other) in &done {
            if let Some(v) = row.get(c).cloned() {
                subtract(&mut row, &v, other);
            }
        }
        if let Some((&c, v)) = row.iter().next() {
            let by = v.recip();
            row.values_mut().for_each(|v| *v *= &by);
            done.push((c, row));
            out.push(at);
        }
    }
    out
}

/// Combinations of the matrices whose row i is zero.
fn fixing(mut all: Vec<Matrix>, i: usize) -> Vec<Matrix> {
    let mut out = vec![];
    while let Some(a) = all.pop() {
        let Some((c, v)) = a
            .get(&i)
            .and_then(|r| r.iter().next())
            .map(|(c, v)| (*c, v.clone()))
        else {
            out.push(a);
            continue;
        };
        for b in &mut all {
            let Some(w) = b.get(&i).and_then(|r| r.get(&c)).cloned() else {
                continue;
            };
            let by = w / &v;
            for (k, row) in &a {
                let own = b.entry(*k).or_default();
                subtract(own, &by, row);
                if own.is_empty() {
                    b.remove(k);
                }
            }
        }
    }
    out
}

/// The velocity of unknown i.
fn velocity(a: &Matrix, i: usize) -> Poly {
    let mut p = Poly::default();
    for (k, c) in a.get(&i).into_iter().flatten() {
        p.add(Monomial::power(*k, 1), c.clone());
    }
    p
}

/// What an equation says about an unknown that occurs once, by itself.
fn explicit(p: &Poly, i: usize) -> Option<Poly> {
    let one = Monomial::power(i, 1);
    let c = p.0.get(&one)?;
    if p.0.keys().any(|m| *m != one && m.get(i) > 0) {
        return None;
    }
    let mut by = p.scaled(&-c.recip());
    by.add(one, Q::one());
    Some(by)
}

/// A number with an unknown for every root that it uses.
fn renamed(p: &Poly, named: &BTreeMap<usize, usize>) -> Option<Poly> {
    let mut out = Poly::default();
    for (m, c) in &p.0 {
        let mut n = Monomial::ONE;
        for (i, k) in m.powers() {
            n = n.times(Monomial::power(*named.get(&i)?, k));
        }
        out.add(n, c.clone());
    }
    Some(out)
}

/// The short fraction with this image modulo p.
fn fraction(v: u64, p: u64) -> Option<Q> {
    let (mut a, mut b) = ((i128::from(p), 0i128), (i128::from(v), 1i128));
    while b.0 * b.0 * 2 > i128::from(p) {
        let q = a.0 / b.0;
        (a, b) = (b, (a.0 - q * b.0, a.1 - q * b.1));
    }
    let short = b.1 != 0 && b.1 * b.1 * 2 < i128::from(p);
    short.then(|| Q::new(b.0.into(), b.1.into()))
}
