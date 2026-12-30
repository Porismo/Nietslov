//! Points where a bound is reached. They are found in floating point,
//! refined to hundreds of binary digits and then read as exact numbers.
//! The caller checks every point that comes out of here.
use super::{
    guide::Guide,
    number::Field,
    numeric::{cholesky, spectrum},
    polynomial::{float, simplest, Monomial, Poly, Sum, Terms},
    spend, Statement, FAST,
};
use crate::{Int, Rational as Q, Result};
use num_traits::{FromPrimitive, One, Signed, Zero};
use std::cell::Cell;

const BITS: u64 = 480;

/// The same polynomial with floating-point coefficients.
struct Fast(Vec<(f64, Vec<(usize, i32)>)>);

impl Fast {
    fn new(p: &Sum) -> Self {
        Self(
            p.terms()
                .map(|(m, c)| (float(c), m.map(|(i, k)| (i, k as i32)).collect()))
                .collect(),
        )
    }
    fn at(&self, x: &[f64]) -> f64 {
        let term =
            |(c, m): &(f64, Vec<(usize, i32)>)| m.iter().fold(*c, |v, &(i, k)| v * x[i].powi(k));
        self.0.iter().map(term).sum()
    }
    /// The size of its terms. Rounding errors are proportional to it.
    fn weight(&self, x: &[f64]) -> f64 {
        let term = |(c, m): &(f64, Vec<(usize, i32)>)| {
            m.iter().fold(c.abs(), |v, &(i, k)| v * x[i].abs().powi(k))
        };
        self.0.iter().map(term).sum()
    }
    /// Steps of one evaluation.
    fn price(&self) -> usize {
        self.0.iter().map(|t| 8 * t.1.len() + 1).sum()
    }
}

/// A polynomial, its derivatives and the multiplier in front of it.
pub(super) struct Part {
    by: Option<usize>,
    exact: Sum,
    fast: Fast,
    slopes: Vec<(usize, Fast)>,
}

impl Part {
    pub fn new(width: usize, p: &impl Terms) -> Self {
        System::part(width, None, Sum::of(p))
    }
    pub fn at(&self, x: &[f64]) -> f64 {
        self.fast.at(x)
    }
    pub fn slope(&self, x: &[f64]) -> Vec<(usize, f64)> {
        self.slopes.iter().map(|(i, d)| (*i, d.at(x))).collect()
    }
}

/// Sums of multipliers times polynomials that all have to vanish.
struct System {
    width: usize,
    height: usize,
    rows: Vec<Vec<Part>>,
}

impl System {
    fn part(width: usize, by: Option<usize>, p: Sum) -> Part {
        let slopes = (0..width).filter(|&i| p.uses(i));
        Part {
            by,
            fast: Fast::new(&p),
            slopes: slopes.map(|i| (i, Fast::new(&p.derivative(i)))).collect(),
            exact: p,
        }
    }

    /// The point is stationary: the slope of the objective is a combination
    /// of the slopes of the rows that are zero there. `value` is a typical
    /// value of the objective.
    fn stationary(s: &Statement<Sum>, active: &[&Sum], value: f64) -> Self {
        let width = s.names.len();
        let mut rows = vec![];
        let large = value.abs().max(1.0).log2().min(500.0) as u32;
        let by = Q::new(Int::one(), Int::one() << large);
        for i in 0..width {
            let d = s.objective.derivative(i).scaled(&by);
            let mut row = vec![Self::part(width, None, d)];
            for (k, p) in active.iter().enumerate() {
                let d = p.derivative(i);
                if !d.is_zero() {
                    row.push(Self::part(width, Some(k), d));
                }
            }
            rows.push(row);
        }
        rows.extend(
            active
                .iter()
                .map(|p| vec![Self::part(width, None, (*p).clone())]),
        );
        Self {
            width,
            height: active.len(),
            rows,
        }
    }

    /// Steps of one evaluation with all slopes.
    fn price(&self) -> usize {
        let part = |p: &Part| p.fast.price() + p.slopes.iter().map(|s| s.1.price()).sum::<usize>();
        self.rows.iter().flatten().map(part).sum()
    }

    fn at(&self, z: &[f64]) -> Vec<f64> {
        let part = |p: &Part| p.fast.at(z) * p.by.map_or(1.0, |k| z[self.width + k]);
        self.rows.iter().map(|r| r.iter().map(part).sum()).collect()
    }

    /// The largest rounding error to expect.
    fn noise(&self, z: &[f64]) -> f64 {
        let part = |p: &Part| p.fast.weight(z) * p.by.map_or(1.0, |k| z[self.width + k].abs());
        let rows = self.rows.iter().map(|r| r.iter().map(part).sum::<f64>());
        1e-14 * rows.fold(0.0, f64::max)
    }

    fn slope(&self, z: &[f64]) -> Vec<Vec<f64>> {
        let row = |r: &Vec<Part>| {
            let mut out = vec![0.0; self.width + self.height];
            for p in r {
                let by = p.by.map_or(1.0, |k| z[self.width + k]);
                for (i, d) in &p.slopes {
                    out[*i] += by * d.at(z);
                }
                if let Some(k) = p.by {
                    out[self.width + k] += p.fast.at(z);
                }
            }
            out
        };
        self.rows.iter().map(row).collect()
    }

    // The same sums with BITS binary digits after the point.
    fn precise(&self, z: &[Int]) -> Vec<Int> {
        let row = |r: &Vec<Part>| {
            let part = |p: &Part| {
                let v = precise(&p.exact, z);
                p.by.map_or(v.clone(), |k| (v * &z[self.width + k]) >> BITS)
            };
            r.iter().map(part).sum()
        };
        self.rows.iter().map(row).collect()
    }
}

fn precise(p: &Sum, x: &[Int]) -> Int {
    let mut sum = Int::zero();
    for (m, c) in p.terms() {
        let mut v = (c.numer() << BITS) / c.denom();
        for (i, k) in m {
            for _ in 0..k {
                v = (v * &x[i]) >> BITS;
            }
        }
        sum += v;
    }
    sum
}

fn size(v: &[f64]) -> f64 {
    v.iter().map(|x| x * x).sum::<f64>().sqrt()
}

/// Reduce the residuals by damped least squares steps. `price` is the effort
/// of one evaluation.
fn descend(
    mut x: Vec<f64>,
    (rounds, goal, price): (usize, f64, usize),
    residual: impl Fn(&[f64]) -> Vec<f64>,
    slope: impl Fn(&[f64]) -> Vec<Vec<f64>>,
    left: &mut usize,
) -> Result<(Vec<f64>, f64)> {
    let n = x.len();
    let mut damp = 1e-2;
    let mut r = residual(&x);
    let mut best = size(&r);
    for _ in 0..rounds {
        if best.is_nan() || best < goal {
            break;
        }
        let j = slope(&x);
        spend(left, (price + (j.len() + n) * n * n) / FAST + 1)?;
        let mut a = vec![0.0; n * n];
        let mut b = vec![0.0; n];
        for (row, v) in j.iter().zip(&r) {
            for i in 0..n {
                if row[i] != 0.0 {
                    b[i] -= row[i] * v;
                    for k in 0..n {
                        a[i * n + k] += row[i] * row[k];
                    }
                }
            }
        }
        let mut moved = false;
        for _ in 0..12 {
            let mut t = a.clone();
            (0..n).for_each(|i| t[i * n + i] += damp);
            let step = cholesky(&t, n).map(|l| triangular(&l, &b, n));
            if let Some(d) = step {
                let next: Vec<f64> = x.iter().zip(&d).map(|(a, b)| a + b).collect();
                let s = residual(&next);
                let now = size(&s);
                if now < best {
                    // Rounding errors allow no more.
                    let slow =
                        now > 0.999_999 * best && best < 1e-6 || now > 0.5 * best && best < 1e-12;
                    (x, r, best) = (next, s, now);
                    damp = (damp * 0.1f64).max(1e-14 * best);
                    moved = !slow;
                    break;
                }
            }
            damp = (damp * 8.0).max(1e-16);
        }
        if !moved {
            break;
        }
    }
    Ok((x, best))
}

pub(super) fn triangular(l: &[f64], b: &[f64], n: usize) -> Vec<f64> {
    let mut t = b.to_vec();
    for i in 0..n {
        for k in 0..i {
            t[i] -= l[i * n + k] * t[k];
        }
        t[i] /= l[i * n + i];
    }
    for i in (0..n).rev() {
        for k in i + 1..n {
            t[i] -= l[k * n + i] * t[k];
        }
        t[i] /= l[i * n + i];
    }
    t
}

/// A fraction this close by chance would have a larger denominator. The other
/// number has a relative error of `slack`.
pub(super) fn short(q: &Q, near: f64, slack: f64) -> bool {
    let t = slack * near.abs().max(1.0);
    let d = float(&Q::from_integer(q.denom().clone()));
    (float(q) - near).abs() < 10.0 * t && d * d * t < 1.0
}

/// Repeatable pseudo-random numbers.
pub(in crate::goal) struct Dice(u64);

impl Dice {
    pub fn new(seed: u64) -> Self {
        Self(seed ^ 0x9e37_79b9_7f4a_7c15)
    }
    pub fn unit(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64
    }
    pub fn normal(&mut self) -> f64 {
        let r = (-2.0 * self.unit().max(1e-300).ln()).sqrt();
        r * (std::f64::consts::TAU * self.unit()).cos()
    }
}

pub(super) struct Finder {
    s: Statement<Sum>,
    equal: Vec<Sum>,
    rows: Vec<System>,
    price: usize,
    /// Whether a point with the right value was only excluded by a strict row.
    pub edge: Cell<bool>,
    /// The relative error of a bound.
    pub slack: f64,
}

impl Finder {
    /// `size` holds typical sizes of the unknowns. Each row is divided by
    /// its own typical size, so that no row outweighs the others.
    pub fn new<P: Terms>(s: &Statement<P>, size: &[f64]) -> Self {
        let n = s.names.len();
        let even = |p: &P| {
            let p = Sum::of(p);
            let typical = Fast::new(&p).weight(size);
            if typical > 0.0 && typical.is_finite() {
                let k = typical.log2().round() as i32;
                return p.scaled(&Q::from_integer(2.into()).pow(-k));
            }
            p
        };
        let s = Statement {
            names: s.names.clone(),
            equal: s.equal.iter().map(even).collect(),
            least: s.least.iter().map(even).collect(),
            strict: s.strict.clone(),
            apart: s.apart.iter().map(Sum::of).collect(),
            objective: Sum::of(&s.objective),
            open: vec![],
            exact: vec![],
            ..Statement::default()
        };
        let one = |p: &Sum| System {
            width: n,
            height: 0,
            rows: vec![vec![System::part(n, None, p.clone())]],
        };
        let equal = s.equal.iter().filter(|p| !p.is_zero());
        let rows: Vec<_> = (equal.clone().chain(&s.least).chain([&s.objective]))
            .map(one)
            .collect();
        Self {
            equal: equal.cloned().collect(),
            price: rows.iter().map(System::price).sum(),
            rows,
            s,
            edge: Cell::new(false),
            slack: 1e-6,
        }
    }

    /// Walk to a point that meets all rows and gives the objective a value
    /// close to the bound. A guide holds only up to rounding errors, so the
    /// last steps go without it.
    pub fn approach(
        &self,
        mut start: Vec<f64>,
        bound: f64,
        guide: Option<&Guide>,
        left: &mut usize,
    ) -> Result<Option<Vec<f64>>> {
        let (equal, count) = (self.equal.len(), self.rows.len());
        let scale = bound.abs().max(1.0);
        let shape = |k: usize, v: f64| {
            if k + 1 == count {
                (v - bound) / scale
            } else if k < equal {
                v
            } else {
                v.min(0.0)
            }
        };
        let residual = |x: &[f64]| -> Vec<f64> {
            let row = |(k, r): (usize, &System)| shape(k, r.at(x)[0]);
            self.rows.iter().enumerate().map(row).collect()
        };
        let slope = |x: &[f64]| -> Vec<Vec<f64>> {
            let row = |(k, r): (usize, &System)| {
                let mut row = r.slope(x).remove(0);
                if k + 1 == count {
                    row.iter_mut().for_each(|v| *v /= scale);
                } else if k >= equal && r.at(x)[0] > 0.0 {
                    row.fill(0.0);
                }
                row
            };
            self.rows.iter().enumerate().map(row).collect()
        };
        if let Some(g) = guide {
            let more = |x: &[f64]| residual(x).into_iter().chain(g.at(x)).collect();
            let steep = |x: &[f64]| slope(x).into_iter().chain(g.slope(x)).collect();
            start = descend(start, (60, 1e-6, self.price + g.price), more, steep, left)?.0;
        }
        let (x, miss) = descend(start, (200, 1e-11, self.price), residual, slope, left)?;
        Ok((miss < 1e-5).then_some(x))
    }

    /// Without an idea of the sizes.
    pub fn plain<P: Terms>(s: &Statement<P>) -> Self {
        Self::new(s, &vec![1.0; s.names.len()])
    }

    pub fn width(&self) -> usize {
        self.s.names.len()
    }

    /// The objective.
    pub fn value(&self, x: &[f64]) -> f64 {
        self.rows.last().map_or(0.0, |r| r.at(x)[0])
    }

    /// Walk to a point that meets all rows.
    pub fn meet(&self, start: Vec<f64>, left: &mut usize) -> Result<Option<Vec<f64>>> {
        let own = &self.rows[..self.rows.len() - 1];
        let equal = self.equal.len();
        let shape = |k: usize, v: f64| if k < equal { v } else { v.min(0.0) };
        let residual = |x: &[f64]| -> Vec<f64> {
            own.iter()
                .enumerate()
                .map(|(k, r)| shape(k, r.at(x)[0]))
                .collect()
        };
        let slope = |x: &[f64]| -> Vec<Vec<f64>> {
            let row = |(k, r): (usize, &System)| {
                let mut row = r.slope(x).remove(0);
                if k >= equal && r.at(x)[0] > 0.0 {
                    row.fill(0.0);
                }
                row
            };
            own.iter().enumerate().map(row).collect()
        };
        let (x, miss) = descend(start, (100, 1e-9, self.price), residual, slope, left)?;
        Ok((miss < 1e-5).then_some(x))
    }

    fn feasible(&self, x: &[f64], slack: f64) -> bool {
        self.s.least.iter().all(|p| p.at(x) > -slack)
    }

    /// Whether a point meets the rows and the bound up to rounding errors.
    fn close(&self, x: &[f64], bound: f64) -> bool {
        let large = x.iter().fold(1.0f64, |a, v| a.max(v.abs()));
        let slack = |p: &Fast| {
            1e-9 * p
                .0
                .iter()
                .map(|t| t.0.abs() * large.powi(t.1.iter().map(|x| x.1).sum()))
                .sum::<f64>()
        };
        let (last, rows) = self.rows.split_last().unwrap();
        let near = (last.at(x)[0] - bound).abs() < 1e-5 * bound.abs().max(1.0);
        let holds = |(k, r): (usize, &System)| {
            let (p, v) = (&r.rows[0][0].fast, r.at(x)[0]);
            v > -slack(p) && (k >= self.equal.len() || v < slack(p))
        };
        near && rows.iter().enumerate().all(holds)
    }

    /// The point, if short fractions near its coordinates are optimal.
    fn fractions(
        &self,
        x: &[f64],
        bound: f64,
        left: &mut usize,
    ) -> Result<Option<(Field, Vec<Poly>)>> {
        let s = &self.s;
        for t in [1e-7, 1e-5, 1e-3] {
            let near = |v: &f64| simplest(v - t, v + t).filter(|q| q.denom() < &Int::from(5000));
            if let Some(x) = x.iter().map(near).collect::<Option<Vec<_>>>() {
                spend(left, self.price / FAST + 1)?;
                if !self.close(&x.iter().map(float).collect::<Vec<_>>(), bound) {
                    continue;
                }
                let x: Vec<Poly> = x.into_iter().map(Poly::constant).collect();
                let field = Field::default();
                // Any fraction near the optimum has almost the same value.
                // Only the optimum itself makes it short.
                let value = field.value(&s.objective, &x, left)?;
                let short =
                    super::number::rational(&value).is_some_and(|v| short(&v, bound, self.slack));
                if short && self.meets(&field, &x, left)? {
                    return Ok(Some((field, x)));
                }
            }
        }
        Ok(None)
    }

    /// Exact coordinates near a point that is almost optimal.
    pub fn exact(
        &self,
        x: &[f64],
        bound: f64,
        left: &mut usize,
    ) -> Result<Option<(Field, Vec<Poly>)>> {
        let s = &self.s;
        // Most points are short fractions already.
        if let Some(found) = self.fractions(x, bound, left)? {
            return Ok(Some(found));
        }
        for tolerance in [1e-5, 1e-3] {
            // An inequality without a slope here holds nearby in any case.
            let least = &self.rows[self.equal.len()..self.rows.len() - 1];
            let holds = |r: &System| r.at(x)[0].abs() < tolerance && size(&r.slope(x)[0]) > 1e-4;
            let active: Vec<&Sum> = (self.equal.iter())
                .chain(
                    s.least
                        .iter()
                        .zip(least)
                        .filter(|p| holds(p.1))
                        .map(|p| p.0),
                )
                .collect();
            let mut system = System::stationary(s, &active, bound);
            let mut z = x.to_vec();
            z.extend(multipliers(&system, x));
            let Some(mut z) = self.polish(&system, z, bound, left)? else {
                continue;
            };
            self.pin(&mut system, &mut z, bound, left)?;
            if let Some(found) = self.fractions(&z[..s.names.len()], bound, left)? {
                return Ok(Some(found));
            }
            let Some(z) = refine(&system, &z, left)? else {
                continue;
            };
            let z = &z[..s.names.len()];
            // The coordinates may need more roots than the value.
            let mut field = Field::default();
            recognise(&mut field, &precise(&s.objective, z), left)?;
            let mut out = vec![];
            for v in z {
                match recognise(&mut field, v, left)? {
                    Some(p) => out.push(p),
                    None => break,
                }
            }
            if out.len() == s.names.len() && self.good(&field, &out, bound, left)? {
                return Ok(Some((field, out)));
            }
        }
        Ok(None)
    }

    fn good(&self, field: &Field, x: &[Poly], bound: f64, left: &mut usize) -> Result<bool> {
        let value = field.value(&self.s.objective, x, left)?;
        let near = (field.float(&value) - bound).abs() < 1e-4 * bound.abs().max(1.0);
        Ok(near && self.meets(field, x, left)?)
    }

    fn meets(&self, field: &Field, x: &[Poly], left: &mut usize) -> Result<bool> {
        let inside = self.s.meets(field, x, left)?;
        if inside == Some(false) {
            self.edge.set(true);
        }
        Ok(inside == Some(true))
    }

    fn polish(
        &self,
        system: &System,
        z: Vec<f64>,
        bound: f64,
        left: &mut usize,
    ) -> Result<Option<Vec<f64>>> {
        let n = self.s.names.len();
        let limits = (100, 1e-14, system.price());
        let (z, miss) = descend(z, limits, |z| system.at(z), |z| system.slope(z), left)?;
        let value = self.s.objective.at(&z);
        let near = (value - bound).abs() < 1e-4 * bound.abs().max(1.0);
        let fits = miss < system.noise(&z).clamp(1e-9, 1e-5);
        Ok((fits && near && self.feasible(&z[..n], 1e-9)).then_some(z))
    }

    /// Whether no strict row comes close to zero.
    fn clear(&self, x: &[f64]) -> bool {
        let strict = self.s.least.iter().zip(&self.s.strict).filter(|r| *r.1);
        let mut all = strict.map(|r| r.0).chain(&self.s.apart);
        all.all(|p| p.at(x).abs() > 1e-6)
    }

    /// Give simple values to coordinates that can still move. No strict row
    /// may become zero on the way.
    fn pin(
        &self,
        system: &mut System,
        z: &mut Vec<f64>,
        bound: f64,
        left: &mut usize,
    ) -> Result<()> {
        let n = self.s.names.len();
        let inside = self.clear(z);
        // The slopes and their inverse, until the system changes.
        let mut known = None;
        for i in 0..n {
            if known.is_none() {
                let j = system.slope(z);
                spend(left, 4 * z.len() * j.len() * j.len() / FAST + 1)?;
                known = Some((inverse(j.clone(), z.len(), 1e-8), j));
            }
            let (back, j) = known.as_ref().unwrap();
            // A coordinate is fixed if the rows give it back.
            let part = |k: usize| back[i].iter().zip(j).map(|(a, r)| a * r[k]).sum::<f64>();
            if (0..z.len()).all(|k| (part(k) - f64::from(u8::from(k == i))).abs() < 1e-6) {
                continue;
            }
            let v = z[i];
            let near = [1.0, 2.0, 8.0, 64.0].map(|k: f64| (k * v).round() / k);
            // A simple value that is already there needs only a few steps.
            let there = near.iter().filter(|c| (*c - v).abs() < 1e-3);
            let zero = [0.0];
            let choices = zero.iter().chain(there).chain(&near).chain(&[1.0, -1.0]);
            let choices: Vec<f64> = choices.copied().collect();
            for (k, &c) in choices.iter().enumerate() {
                if choices[..k].contains(&c) || !self.allows(i, c, inside) {
                    continue;
                }
                let p = Sum::from(i, Q::from_f64(c).unwrap());
                system.rows.push(vec![System::part(n, None, p)]);
                let mut start = z.clone();
                start[i] = c;
                let next = self.polish(system, start, bound, left)?;
                if let Some(next) = next.filter(|x| !inside || self.clear(x)) {
                    *z = next;
                    known = None;
                    break;
                }
                system.rows.pop();
            }
        }
        Ok(())
    }

    /// Whether the rows about this coordinate alone hold at a value.
    fn allows(&self, i: usize, v: f64, inside: bool) -> bool {
        let mut x = vec![0.0; self.s.names.len()];
        x[i] = v;
        let alone = |p: &Sum| p.uses(i) && (0..x.len()).all(|k| k == i || !p.uses(k));
        let mut rows = self.s.least.iter().zip(&self.s.strict);
        rows.all(|(p, strict)| {
            let least = if inside && *strict { 1e-6 } else { -1e-9 };
            !alone(p) || p.at(&x) > least
        })
    }
}

/// The best multipliers for a given point, by least squares.
fn multipliers(system: &System, x: &[f64]) -> Vec<f64> {
    let mut z = x.to_vec();
    z.resize(system.width + system.height, 0.0);
    let (r, j) = (system.at(&z), system.slope(&z));
    let own: Vec<Vec<f64>> = j[..system.width]
        .iter()
        .map(|r| r[system.width..].to_vec())
        .collect();
    let by = |row: &Vec<f64>| -row.iter().zip(&r).map(|(a, b)| a * b).sum::<f64>();
    inverse(own, system.height, 1e-12).iter().map(by).collect()
}

/// A matrix that takes the values of the rows to unknowns that fit them best.
/// Reflections keep directions that the rows hardly tell apart, down to a
/// relative size of `cut`. Squares of the rows would lose them.
fn inverse(mut a: Vec<Vec<f64>>, n: usize, cut: f64) -> Vec<Vec<f64>> {
    let m = a.len();
    let mut b: Vec<Vec<f64>> = (0..m)
        .map(|i| (0..m).map(|k| f64::from(u8::from(i == k))).collect())
        .collect();
    let mut order: Vec<usize> = (0..n).collect();
    let (mut rank, mut top) = (0, 0.0);
    while rank < m.min(n) {
        let k = rank;
        let size = |c: usize| {
            a[k..]
                .iter()
                .map(|r| r[order[c]] * r[order[c]])
                .sum::<f64>()
                .sqrt()
        };
        let (best, long) =
            (k..n)
                .map(|c| (c, size(c)))
                .fold((k, 0.0), |p, q| if q.1 > p.1 { q } else { p });
        top = f64::max(top, long);
        if long <= cut * top {
            break;
        }
        order.swap(k, best);
        let c = order[k];
        let mut v: Vec<f64> = a[k..].iter().map(|r| r[c]).collect();
        v[0] += if v[0] > 0.0 { long } else { -long };
        let by = 2.0 / v.iter().map(|x| x * x).sum::<f64>();
        for part in [&mut a, &mut b] {
            let mut sums = vec![0.0; part[k].len()];
            for (v, r) in v.iter().zip(&part[k..]) {
                sums.iter_mut().zip(r).for_each(|(s, x)| *s += by * v * x);
            }
            for (v, r) in v.iter().zip(&mut part[k..]) {
                r.iter_mut().zip(&sums).for_each(|(x, s)| *x -= v * s);
            }
        }
        rank += 1;
    }
    let mut out = vec![vec![0.0; m]; n];
    for k in (0..rank).rev() {
        let mut row = std::mem::take(&mut b[k]);
        for &c in &order[k + 1..rank] {
            row.iter_mut()
                .zip(&out[c])
                .for_each(|(x, y)| *x -= a[k][c] * y);
        }
        row.iter_mut().for_each(|x| *x /= a[k][order[k]]);
        out[order[k]] = row;
    }
    out
}

/// Digits for a solution that is known roughly. Its errors can look like
/// weak directions, so a coarser cut may be needed.
fn refine(system: &System, z: &[f64], left: &mut usize) -> Result<Option<Vec<Int>>> {
    for cut in [1e-8, 1e-5, 1e-3] {
        if let Some(z) = refined(system, z, cut, left)? {
            return Ok(Some(z));
        }
    }
    Ok(None)
}

/// Repeat steps with one approximate inverse. Each adds several digits.
fn refined(system: &System, z: &[f64], cut: f64, left: &mut usize) -> Result<Option<Vec<Int>>> {
    let n = z.len();
    let j = system.slope(z);
    let height = j.len();
    let unit = 60f64.exp2();
    let inverse: Option<Vec<Vec<Int>>> = (inverse(j, n, cut).iter())
        .map(|r| {
            r.iter()
                .map(|v| Int::from_f64((v * unit).round()))
                .collect()
        })
        .collect();
    let start = |v: &f64| Some(Int::from_f64((v * unit).round())? << (BITS - 60));
    let start: Option<Vec<Int>> = z.iter().map(start).collect();
    let (Some(inverse), Some(mut z)) = (inverse, start) else {
        return Ok(None);
    };
    let terms = system.rows.iter().flatten().flat_map(|p| p.exact.terms());
    let price = terms
        .map(|(m, _)| m.map(|x| x.1 as usize).sum::<usize>() + 1)
        .sum::<usize>()
        + n * height;
    let mut before = u64::MAX;
    for _ in 0..80 {
        spend(left, long(price, BITS))?;
        let r = system.precise(&z);
        let miss = r.iter().map(Int::bits).max().unwrap_or(0);
        if miss < 40 {
            return Ok(Some(z));
        }
        if miss + 2 > before {
            break;
        }
        before = miss;
        for (v, row) in z.iter_mut().zip(&inverse) {
            *v -= row.iter().zip(&r).map(|(a, b)| a * b).sum::<Int>() >> 60;
        }
    }
    Ok(None)
}

/// The price of some operations on numbers of this many bits.
fn long(count: usize, bits: u64) -> usize {
    let limbs = bits as usize / 64 + 1;
    count * (1 + limbs * limbs / 64)
}

/// Read a number with BITS binary digits as an exact one.
fn recognise(field: &mut Field, v: &Int, left: &mut usize) -> Result<Option<Poly>> {
    if v.bits() < BITS / 2 {
        return Ok(Some(Poly::default()));
    }
    let near = |field: &Field, p: &Poly| {
        field
            .digits(p, BITS)
            .is_some_and(|d| (d - v).bits() < BITS / 2)
    };
    if let Some(p) = quadratic(field, v, left)? {
        return Ok(Some(p));
    }
    // A square root of such a number.
    if let Some(y) = quadratic(field, &((v * v) >> BITS), left)? {
        let Some(root) = field.sqrt(&y) else {
            return Ok(None);
        };
        for p in [root.clone(), root.scaled(&-Q::one())] {
            if near(field, &p) {
                return Ok(Some(p));
            }
        }
    }
    // An equation over the rational numbers.
    let mut powers = vec![Int::one() << BITS];
    for _ in 0..8 {
        powers.push((powers.last().unwrap() * v) >> BITS);
        if powers.len() < 4 {
            continue;
        }
        let Some(c) = relation(&powers, left)? else {
            continue;
        };
        let Some(top) = c.iter().rposition(|c| !c.is_zero()) else {
            return Ok(None);
        };
        let list = c[..=top]
            .iter()
            .map(|k| Poly::constant(Q::new(k.clone(), c[top].clone())));
        let list: Vec<Poly> = list.collect();
        let x = Q::new(v.clone(), Int::one() << BITS);
        for digits in [8, 16, 32, 64] {
            let unit = Q::new(Int::one(), Int::one() << digits);
            let low = (&x / &unit).floor() * &unit;
            if let Some(p) = field.root(list.clone(), low.clone(), low + unit) {
                return Ok(Some(p));
            }
        }
        return Ok(None);
    }
    Ok(None)
}

/// A number of the field, or the root of a quadratic equation over it.
fn quadratic(field: &mut Field, v: &Int, left: &mut usize) -> Result<Option<Poly>> {
    let basis = field.basis();
    let known = basis
        .iter()
        .map(|m| field.digits(m, BITS))
        .collect::<Option<Vec<Int>>>();
    let Some(known) = known else { return Ok(None) };
    let combine = |c: &[Int], by: &Int| {
        let mut p = Poly::default();
        for (m, c) in basis.iter().zip(c) {
            p.combine(m, &Q::new(c.clone(), by.clone()));
        }
        p
    };
    let list: Vec<Int> = [v].into_iter().chain(&known).cloned().collect();
    if let Some(c) = relation(&list, left)?.filter(|c| !c[0].is_zero()) {
        return Ok(Some(combine(&c[1..], &-&c[0])));
    }
    if known.len() > 8 {
        return Ok(None);
    }
    let mut list = vec![(v * v) >> BITS];
    list.extend(known.iter().map(|k| (k * v) >> BITS));
    list.extend(known.iter().cloned());
    let Some(c) = relation(&list, left)?.filter(|c| !c[0].is_zero()) else {
        return Ok(None);
    };
    let half = combine(&c[1..=known.len()], &(&c[0] * Int::from(-2)));
    let rest = combine(&c[known.len() + 1..], &-&c[0]);
    let mut inside = field.times(&half, &half);
    inside.combine(&rest, &Q::one());
    let Some(root) = field.sqrt(&inside) else {
        return Ok(None);
    };
    Ok([Q::one(), -Q::one()].into_iter().find_map(|sign| {
        let mut p = half.clone();
        p.combine(&root, &sign);
        ((field.digits(&p, BITS)? - v).bits() < BITS / 2).then_some(p)
    }))
}

/// A short integer combination of the numbers that vanishes. The digits come
/// in a few at a time, so the reduced rows stay small.
fn relation(list: &[Int], left: &mut usize) -> Result<Option<Vec<Int>>> {
    let n = list.len();
    let mut rows: Vec<Vec<Int>> = (0..n)
        .map(|i| (0..n).map(|j| Int::from(u8::from(i == j))).collect())
        .collect();
    let mut digits = 0;
    loop {
        digits += 48;
        for row in &mut rows {
            let sum: Int = row.iter().zip(list).map(|(c, x)| c * x).sum();
            row.push(sum >> (BITS - digits));
        }
        shorten(&mut rows, left)?;
        rows.iter_mut().for_each(|r| r.truncate(n));
        let bits = rows[0].iter().map(Int::bits).max().unwrap_or(0);
        // By chance the entries would share all digits between them.
        if bits * n as u64 > BITS / 3 || digits + 48 > BITS {
            return Ok(None);
        }
        let miss: Int = rows[0].iter().zip(list).map(|(c, x)| c * x).sum();
        if miss.bits() < bits + BITS / 4 {
            return Ok(Some(rows.swap_remove(0)));
        }
    }
}

/// The same without a limit.
pub(super) fn reduce(b: &mut [Vec<Int>]) {
    let _ = shorten(b, &mut { usize::MAX });
}

/// Reduce the rows of a lattice basis with exact integers.
pub(super) fn shorten(b: &mut [Vec<Int>], left: &mut usize) -> Result<()> {
    let n = b.len();
    let dot = |a: &[Int], b: &[Int]| a.iter().zip(b).map(|(x, y)| x * y).sum::<Int>();
    // d holds the leading minors, l the scaled projections.
    let mut d = vec![Int::one(); n + 1];
    let mut l = vec![vec![Int::zero(); n]; n];
    let project = |b: &[Vec<Int>], d: &mut [Int], l: &mut [Vec<Int>], k: usize| {
        for j in 0..=k {
            let mut u = dot(&b[k], &b[j]);
            for i in 0..j {
                u = (&d[i + 1] * u - &l[k][i] * &l[j][i]) / &d[i];
            }
            if j < k {
                l[k][j] = u;
            } else {
                d[k + 1] = u;
            }
        }
    };
    project(b, &mut d, &mut l, 0);
    let (mut k, mut seen) = (1, 0);
    while k < n {
        if k > seen {
            seen = k;
            project(b, &mut d, &mut l, k);
            spend(left, long(k * k * 2 + k * b[k].len(), d[k].bits()))?;
        }
        spend(left, long(2 * k + 4 * (seen - k) + 4, d[k].bits()))?;
        for j in (0..k).rev() {
            let twice = &l[k][j] * Int::from(2);
            if twice.abs() > d[j + 1] {
                spend(left, long(j + 3, d[j + 1].bits()) + b[k].len())?;
                let q = num_integer::Integer::div_floor(
                    &(twice + &d[j + 1]),
                    &(&d[j + 1] * Int::from(2)),
                );
                let (head, tail) = b.split_at_mut(k);
                tail[0]
                    .iter_mut()
                    .zip(&head[j])
                    .for_each(|(x, y)| *x -= &q * y);
                let v = &q * &d[j + 1];
                l[k][j] -= v;
                for i in 0..j {
                    let v = &q * &l[j][i];
                    l[k][i] -= v;
                }
            }
        }
        // Compare the next minor with three quarters of this one.
        let u = &l[k][k - 1];
        let new = (&d[k - 1] * &d[k + 1] + u * u) / &d[k];
        if &new * Int::from(4) < &d[k] * Int::from(3) {
            b.swap(k, k - 1);
            let (head, tail) = l.split_at_mut(k);
            head[k - 1][..k - 1].swap_with_slice(&mut tail[0][..k - 1]);
            let u = l[k][k - 1].clone();
            for row in l.iter_mut().take(seen + 1).skip(k + 1) {
                let t = row[k].clone();
                row[k] = (&d[k + 1] * &row[k - 1] - &u * &t) / &d[k];
                row[k - 1] = (&new * &t + &u * &row[k]) / &d[k + 1];
            }
            d[k] = new;
            k = (k - 1).max(1);
        } else {
            k += 1;
        }
    }
    Ok(())
}

/// An unknown that an equation gives in terms of the others.
pub(super) struct Tie {
    unknown: usize,
    by: Sum,
    rest: Sum,
}

impl Tie {
    /// Equations for the open unknowns and for all that the question does not
    /// name, such as the inverse of a divisor. A program may leave such an
    /// unknown without a limit, and then its moments mean nothing.
    pub fn all(s: &Statement, open: &[usize], left: &mut usize) -> Result<Vec<Self>> {
        let own = |i: &usize| s.names[*i].starts_with('~') || open.contains(i);
        let mut open: Vec<usize> = s.live().into_iter().filter(own).collect();
        let mut out = vec![];
        loop {
            spend(left, open.len() * s.equal.len())?;
            let fits = |p: &&Poly, i: usize| {
                p.uses(i)
                    && p.0.keys().all(|m| m.get(i) < 2)
                    && open.iter().all(|j| *j == i || !p.uses(*j))
            };
            let next = |(k, i): (usize, &usize)| {
                let p = s.equal.iter().find(|p| fits(p, *i))?;
                Some((k, p))
            };
            let Some((k, p)) = open.iter().enumerate().find_map(next) else {
                return Ok(out);
            };
            let unknown = open.remove(k);
            let (mut by, mut rest) = (Poly::default(), Poly::default());
            let one = Monomial::power(unknown, 1);
            for (m, c) in &p.0 {
                match m.get(unknown) {
                    0 => rest.add(*m, -c),
                    _ => by.add(m.over(one), c.clone()),
                }
            }
            let (by, rest) = (Sum::of(&by), Sum::of(&rest));
            out.push(Self { unknown, by, rest });
        }
    }
}

/// Where optimal points may lie: their middle, the spread of each unknown
/// alone, and the axes along which they spread jointly.
pub(super) struct Region {
    middle: Vec<f64>,
    spread: Vec<f64>,
    axes: Vec<Vec<f64>>,
    ties: Vec<Tie>,
}

impl Region {
    /// `joint` holds the second moments around the middle.
    pub fn new(middle: Vec<f64>, mut joint: Vec<f64>, ties: Vec<Tie>) -> Self {
        let n = middle.len();
        for t in &ties {
            for k in 0..n {
                joint[t.unknown * n + k] = 0.0;
                joint[k * n + t.unknown] = 0.0;
            }
        }
        let all = spectrum(&joint, n);
        let top = all.last().map_or(0.0, |x| x.0);
        let axes = all
            .into_iter()
            .filter(|(w, _)| *w > 1e-6 * top && *w > 1e-12);
        let mut region = Self {
            spread: (0..n).map(|i| joint[i * n + i].max(0.0).sqrt()).collect(),
            axes: axes
                .map(|(w, v)| v.iter().map(|x| x * w.sqrt()).collect())
                .collect(),
            middle,
            ties,
        };
        region.middle = region.tied(region.middle.clone());
        region
    }
    /// The same range for each of n unknowns.
    pub fn even(n: usize, ties: Vec<Tie>) -> Self {
        Self {
            middle: vec![0.0; n],
            spread: vec![1.0; n],
            axes: vec![],
            ties,
        }
    }
    fn tied(&self, mut x: Vec<f64>) -> Vec<f64> {
        for t in &self.ties {
            let v = t.rest.at(&x) / t.by.at(&x);
            if v.abs() < 1e6 {
                x[t.unknown] = v;
            }
        }
        x
    }
    /// Typical sizes of the unknowns.
    pub fn size(&self) -> Vec<f64> {
        let all = self.middle.iter().zip(&self.spread);
        all.map(|(m, d)| m.hypot(*d).clamp(1e-3, 1e6)).collect()
    }
    /// Each unknown on its own.
    pub fn apart(&self, by: f64, dice: &mut Dice) -> Vec<f64> {
        let all = self.middle.iter().zip(&self.spread);
        let one = |(m, d): (&f64, &f64)| m + by * (d + 0.02) * dice.normal();
        self.tied(all.map(one).collect())
    }
    /// All unknowns together. This meets a pair of opposite points and a
    /// circle of points exactly.
    pub fn together(&self, dice: &mut Dice) -> Vec<f64> {
        let z: Vec<f64> = self.axes.iter().map(|_| dice.normal()).collect();
        let by = (z.len() as f64).sqrt() / size(&z).max(1e-9);
        let mut x = self.middle.clone();
        for (v, z) in self.axes.iter().zip(z) {
            x.iter_mut().zip(v).for_each(|(x, v)| *x += by * z * v);
        }
        self.tied(x)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn digits(field: &mut Field, text: &str) -> Int {
        let p = field.read(text).unwrap();
        field.digits(&p, BITS).unwrap()
    }
    #[test]
    fn reads_numbers() {
        for text in [
            "-355/113",
            "2/7 + -3/5*sqrt(11)",
            "0 + 1*sqrt(2 + 1/3*sqrt(5))",
            "0",
        ] {
            let v = digits(&mut Field::default(), text);
            let mut field = Field::default();
            let p = recognise(&mut field, &v, &mut { 1 << 24 })
                .unwrap()
                .unwrap_or_else(|| panic!("{text}"));
            assert!((field.digits(&p, BITS).unwrap() - v).bits() < 100, "{text}");
        }
        let mut field = Field::default();
        let v = digits(&mut Field::default(), "0 + 1*root([-1, -1, 0, 1], 1, 2)");
        let p = recognise(&mut field, &v, &mut { 1 << 24 })
            .unwrap()
            .unwrap();
        assert_eq!(field.times(&field.times(&p, &p), &p), {
            let mut q = p.clone();
            q.add(Monomial::ONE, Q::one());
            q
        });
    }
}
