//! Points of one length that reach a bound. A search in floating point
//! proposes them, their few different dot products are read as exact numbers,
//! and exact arithmetic checks the table of all dot products.
use super::{
    crowd::Crowd,
    number::{rational, Field},
    point::{reduce, Dice},
    polynomial::{float, simplest, Monomial, Poly},
    spend,
};
use crate::{Int, Rational as Q, Result};
use num_traits::{FromPrimitive, One, ToPrimitive, Zero};
use std::collections::BTreeMap;

/// Exact points, given by their dot products.
pub(super) struct Placed {
    pub field: Field,
    /// The typical pairs that occur, with their number.
    pub points: Vec<(Vec<Poly>, usize)>,
    /// Which of them holds for the pair i < j, at `pair(i, j - 1)`.
    pub pairs: Vec<usize>,
}

/// The energy of a pair as a function of its dot product, by cubic pieces.
struct Pull {
    radius: f64,
    values: Vec<(f64, f64)>,
}

const PIECES: usize = 4096;

impl Pull {
    fn new(radius: f64, f: impl Fn(f64) -> Option<f64>) -> Option<Self> {
        let step = 2.0 * radius / PIECES as f64;
        let near = 1e-5 * radius;
        let at = |i: usize| {
            let t = -radius + step * i as f64;
            // One-sided at the ends, and flat where the energy ends.
            let (a, b) = ((t - near).max(-radius), (t + near).min(radius - 0.5 * step));
            let slope = |a: f64, b: f64| Some((f(b)? - f(a)?) / (b - a));
            Some((f(t)?, slope(a, b)?))
        };
        let mut values: Vec<(f64, f64)> = vec![];
        for i in 0..=PIECES {
            let next = if i < PIECES { at(i) } else { None };
            let last = values.last().copied();
            values.push(
                next.filter(|v| v.0.is_finite() && v.1.is_finite())
                    .or(last.map(|(v, d)| (v + step * d, d)))?,
            );
        }
        Some(Self { radius, values })
    }

    fn at(&self, t: f64) -> (f64, f64) {
        let step = 2.0 * self.radius / PIECES as f64;
        let x = ((t + self.radius) / step).clamp(0.0, PIECES as f64 - 1e-9);
        let i = x as usize;
        let u = x - i as f64;
        let ((a, c), (b, d)) = (self.values[i], self.values[i + 1]);
        let (c, d) = (c * step, d * step);
        let (p, q) = (3.0 * (b - a) - 2.0 * c - d, c + d - 2.0 * (b - a));
        (
            a + u * (c + u * (p + u * q)),
            (c + u * (2.0 * p + 3.0 * u * q)) / step,
        )
    }
}

/// Points on a sphere, one after another.
struct Points {
    x: Vec<f64>,
    d: usize,
    radius: f64,
    /// Orbits under maps of the coordinates. Only their first points move on
    /// their own.
    orbits: Option<Orbits>,
}

/// Points that maps of the coordinates permute. Point i is the first point
/// s of its orbit with its coordinates moved: x_i[k] = x_s[map[k]].
#[derive(Clone)]
struct Orbits {
    /// The first point of each orbit and the size of the orbit.
    seeds: Vec<(usize, usize)>,
    maps: Vec<(usize, Vec<usize>)>,
}

/// A point with rational coordinates on the unit sphere near the direction
/// of p: the stereographic projection from the pole away from p, read to
/// `bits` binary digits, and back.
fn on_sphere(p: &[f64], bits: u32) -> Option<Vec<Q>> {
    let size = dot(p, p).sqrt();
    let (&last, rest) = p.split_last()?;
    (size > 0.0).then_some(())?;
    let side = if last > 0.0 { 1.0 } else { -1.0 };
    let unit = Q::new(Int::one(), Int::one() << bits);
    let mut s = vec![];
    for x in rest {
        let v = (x / size / (1.0 + side * last / size) * f64::from(bits).exp2()).round();
        s.push(Q::from_integer(Int::from_f64(v)?) * &unit);
    }
    let norm: Q = s.iter().map(|x| x * x).sum();
    let (one, two) = (Q::one(), Q::from_integer(2.into()));
    let below = (&one + &norm).recip();
    let mut out: Vec<Q> = s.iter().map(|x| x * &two * &below).collect();
    let pole = (one - norm) * below;
    out.push(if side > 0.0 { pole } else { -pole });
    Some(out)
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

impl Points {
    fn normal(&mut self) {
        for p in self.x.chunks_mut(self.d) {
            let by = (self.radius / dot(p, p).max(1e-300)).sqrt();
            p.iter_mut().for_each(|v| *v *= by);
        }
        self.follow();
    }

    /// The other points of each orbit follow its first one.
    fn follow(&mut self) {
        let (d, Some(o)) = (self.d, &self.orbits) else {
            return;
        };
        for (i, (first, map)) in o.maps.iter().enumerate() {
            for (k, at) in map.iter().enumerate() {
                self.x[i * d + k] = self.x[first * d + at];
            }
        }
    }

    /// The points that move on their own.
    fn moving(&self) -> Vec<usize> {
        match &self.orbits {
            Some(o) => o.seeds.iter().map(|s| s.0).collect(),
            None => (0..self.x.len() / self.d).collect(),
        }
    }

    /// Their coordinates.
    fn free(&self) -> Vec<f64> {
        let d = self.d;
        let at = |i: &usize| self.x[i * d..(i + 1) * d].iter().copied();
        self.moving().iter().flat_map(at).collect()
    }

    fn set(&mut self, free: &[f64]) {
        let d = self.d;
        for (i, p) in self.moving().into_iter().zip(free.chunks(d)) {
            self.x[i * d..(i + 1) * d].copy_from_slice(p);
        }
        self.follow();
    }

    /// The dot product of two moves, in which the first point of an orbit
    /// counts for all of its points. A walk then takes the same steps as with
    /// every point on its own.
    fn inner(&self, a: &[f64], b: &[f64]) -> f64 {
        let Some(o) = &self.orbits else {
            return dot(a, b);
        };
        let d = self.d;
        let part = |(k, s): (usize, &(usize, usize))| {
            s.1 as f64 * dot(&a[k * d..(k + 1) * d], &b[k * d..(k + 1) * d])
        };
        o.seeds.iter().enumerate().map(part).sum()
    }

    /// The energy and its slope along the sphere, for the points that move.
    fn energy(&self, pull: &Pull, slope: &mut [f64]) -> f64 {
        let d = self.d;
        slope.fill(0.0);
        let mut sum = 0.0;
        if let Some(o) = &self.orbits {
            // Every point of an orbit sees the others alike.
            for ((first, size), own) in o.seeds.iter().zip(slope.chunks_mut(d)) {
                let p = &self.x[first * d..(first + 1) * d];
                let mut part = 0.0;
                for (j, q) in self.x.chunks(d).enumerate() {
                    if j != *first {
                        let (e, by) = pull.at(dot(p, q));
                        part += e;
                        own.iter_mut().zip(q).for_each(|(g, q)| *g += by * q);
                    }
                }
                sum += 0.5 * *size as f64 * part;
            }
        } else {
            for (i, p) in self.x.chunks(d).enumerate() {
                let (before, own) = slope.split_at_mut(i * d);
                let own = &mut own[..d];
                for (q, other) in self.x.chunks(d).zip(before.chunks_mut(d)) {
                    let (e, by) = pull.at(dot(p, q));
                    sum += e;
                    for k in 0..d {
                        own[k] += by * q[k];
                        other[k] += by * p[k];
                    }
                }
            }
        }
        for (i, g) in self.moving().into_iter().zip(slope.chunks_mut(d)) {
            let p = &self.x[i * d..(i + 1) * d];
            let c = dot(p, g) / self.radius;
            g.iter_mut().zip(p).for_each(|(g, x)| *g -= c * x);
        }
        sum
    }

    /// Walk downhill with the curvature seen on the last steps.
    fn settle(&mut self, pull: &Pull, rounds: usize, left: &mut usize) -> Result<f64> {
        self.normal();
        let all = self.x.len();
        let price = match &self.orbits {
            Some(o) => o.seeds.len() * all / 8 + 1,
            None => all * all / self.d / 16 + 1,
        };
        let mut x = self.free();
        let m = x.len();
        let mut g = vec![0.0; m];
        let mut e = self.energy(pull, &mut g);
        let mut seen: Vec<(Vec<f64>, Vec<f64>, f64)> = vec![];
        // Rounds in a row that lower the energy by no more than rounding
        // and leave the squared gradient above half its last mark.
        let (mut mark, mut idle) = (f64::INFINITY, 0);
        for _ in 0..rounds {
            let size = self.inner(&g, &g);
            if size <= 1e-22 * (1.0 + e * e) || idle >= 10 {
                break;
            }
            let smaller = size < 0.5 * mark;
            if smaller {
                mark = size;
            }
            let mut q = g.clone();
            let mut used = vec![];
            for (s, y, by) in seen.iter().rev() {
                let a = by * self.inner(s, &q);
                used.push(a);
                q.iter_mut().zip(y).for_each(|(q, y)| *q -= a * y);
            }
            let by = seen
                .last()
                .map_or(0.1 * (self.radius / size).sqrt(), |(s, y, _)| {
                    self.inner(s, y) / self.inner(y, y)
                });
            q.iter_mut().for_each(|v| *v *= by);
            for ((s, y, by), a) in seen.iter().zip(used.iter().rev()) {
                let b = by * self.inner(y, &q);
                q.iter_mut().zip(s).for_each(|(q, s)| *q += (a - b) * s);
            }
            let mut fall = -self.inner(&g, &q);
            if fall >= 0.0 {
                seen.clear();
                let by = 0.1 * (self.radius / size).sqrt();
                q = g.iter().map(|v| v * by).collect();
                fall = -self.inner(&g, &q);
            }
            let old = x.clone();
            let mut next = vec![0.0; m];
            let mut step = 1.0;
            let mut moved = false;
            for _ in 0..30 {
                spend(left, price)?;
                let trial: Vec<f64> = old.iter().zip(&q).map(|(x, q)| x - step * q).collect();
                self.set(&trial);
                self.normal();
                let now = self.energy(pull, &mut next);
                if now <= e + 1e-4 * step * fall {
                    x = self.free();
                    let s: Vec<f64> = x.iter().zip(&old).map(|(a, b)| a - b).collect();
                    let y: Vec<f64> = next.iter().zip(&g).map(|(a, b)| a - b).collect();
                    let both = self.inner(&s, &y);
                    if both > 1e-14 * self.inner(&y, &y) {
                        seen.push((s, y, 1.0 / both));
                    }
                    if seen.len() > 10 {
                        seen.remove(0);
                    }
                    let fell = e - now > 4.0 * f64::EPSILON * e.abs().max(1.0);
                    idle = if fell || smaller { 0 } else { idle + 1 };
                    e = now;
                    moved = true;
                    break;
                }
                step *= 0.4;
            }
            if !moved {
                self.set(&old);
                break;
            }
            g = next;
        }
        Ok(e)
    }
}

/// Groups of maps of the places of the coordinates. The places fall into
/// blocks of m, and in every block alike place k goes to k u + s modulo m,
/// with the multipliers u from one cyclic subgroup of the units. Their orbits
/// hold all n points: large ones, and one small orbit of points that the
/// multiplications fix. Largest first.
fn groups(n: usize, d: usize) -> Vec<(usize, Vec<usize>)> {
    let mut groups: Vec<(usize, Vec<usize>)> = vec![];
    if n > d {
        for m in (3..=d).filter(|m| d % m == 0) {
            for unit in 2..m {
                let mut powers = vec![1];
                while powers.last() != Some(&0) && powers.len() < m {
                    let next = powers.last().unwrap() * unit % m;
                    if next == 1 {
                        break;
                    }
                    powers.push(next);
                }
                let whole = powers.len() < m && powers.last().unwrap() * unit % m == 1;
                let same = |g: &(usize, Vec<usize>)| {
                    g.0 == m && g.1.len() == powers.len() && powers.iter().all(|p| g.1.contains(p))
                };
                let size = m * powers.len();
                if whole && !groups.iter().any(same) && n >= size && [0, m].contains(&(n % size)) {
                    groups.push((m, powers));
                }
            }
        }
    }
    groups.sort_by_key(|(m, g)| std::cmp::Reverse((m * g.len(), *m)));
    groups
}

/// The start of one search on a sphere: random points, or orbits of random
/// points under the maps of one group.
fn start(
    n: usize,
    d: usize,
    radius: f64,
    group: Option<&(usize, Vec<usize>)>,
    dice: &mut Dice,
) -> Points {
    let random =
        |count: usize, dice: &mut Dice| (0..count).map(|_| dice.normal()).collect::<Vec<f64>>();
    let Some((m, powers)) = group else {
        let x = random(n * d, dice);
        return Points {
            x,
            d,
            radius,
            orbits: None,
        };
    };
    let m = *m;
    let place = |k: usize, u: usize, s: usize| k / m * m + (k % m * u + s) % m;
    let mut x = vec![];
    let mut o = Orbits {
        seeds: vec![],
        maps: vec![],
    };
    while x.len() < n * d {
        let small = n * d - x.len() == m * d;
        let mut p = random(d, dice);
        if small {
            // The average over the multiplications.
            p = (0..d)
                .map(|k| powers.iter().map(|u| p[place(k, *u, 0)]).sum())
                .collect();
        }
        let first = x.len() / d;
        let by = &powers[..if small { 1 } else { powers.len() }];
        o.seeds.push((first, by.len() * m));
        for u in by {
            for s in 0..m {
                let map: Vec<usize> = (0..d).map(|k| place(k, *u, s)).collect();
                x.extend(map.iter().map(|k| p[*k]));
                o.maps.push((first, map));
            }
        }
    }
    Points {
        x,
        d,
        radius,
        orbits: Some(o),
    }
}

/// A number that is zero or a root of a short linear or quadratic equation.
pub(super) fn read(field: &mut Field, v: f64) -> Option<Poly> {
    let near = 1e-7;
    if let Some(q) = simplest(v - near, v + near).filter(|q| q.denom() < &Int::from(1000)) {
        return Some(Poly::constant(q));
    }
    let unit = 32f64.exp2();
    let row = |i: usize| {
        let mut row = vec![Int::zero(); 4];
        row[i] = Int::one();
        row[3] = Int::from_f64((v.powi(i as i32) * unit).round())?;
        Some(row)
    };
    let mut rows = (0..3).map(row).collect::<Option<Vec<_>>>()?;
    reduce(&mut rows);
    let c: Vec<i64> = rows[0][..3]
        .iter()
        .map(ToPrimitive::to_i64)
        .collect::<Option<_>>()?;
    if c[2] == 0 || c.iter().any(|c| c.abs() > 400) {
        return None;
    }
    let q = |a: i64, b: i64| Q::new(a.into(), b.into());
    let half = q(-c[1], 2 * c[2]);
    let inside = &half * &half - q(c[0], c[2]);
    let root = field.sqrt(&Poly::constant(inside))?;
    let sign = if v > float(&half) {
        Q::one()
    } else {
        -Q::one()
    };
    let mut out = Poly::constant(half);
    out.combine(&root, &sign);
    Some(out)
}

/// Whether the table whose entry i, j is `values[at(i, j)]` is one of dot
/// products of points in `rank` dimensions: a few of its rows span it, and
/// their part is positive.
pub(super) fn spans(
    field: &Field,
    values: &[Poly],
    at: &dyn Fn(usize, usize) -> usize,
    n: usize,
    rank: usize,
    left: &mut usize,
) -> Result<bool> {
    let index: Vec<Vec<usize>> = (0..n).map(|i| (0..n).map(|j| at(i, j)).collect()).collect();
    let entry = |i: usize, j: usize| &values[index[i][j]];
    let floats: Vec<f64> = values.iter().map(|p| field.float(p)).collect();
    let mut near: Vec<Vec<f64>> = (index.iter())
        .map(|r| r.iter().map(|k| floats[*k]).collect())
        .collect();
    spend(left, 4 * n * n)?;
    let top = (0..n).fold(0.0f64, |a, i| a.max(near[i][i]));
    // Choose the rows by elimination in floating point.
    let mut chosen: Vec<usize> = vec![];
    while let Some(k) = (0..n).max_by(|a, b| near[*a][*a].total_cmp(&near[*b][*b])) {
        let by = near[k][k];
        if by < 1e-6 * top {
            break;
        }
        if chosen.len() == rank {
            return Ok(false);
        }
        chosen.push(k);
        let pivot = near[k].clone();
        for (i, row) in near.iter_mut().enumerate() {
            let c = pivot[i] / by;
            row.iter_mut().zip(&pivot).for_each(|(x, y)| *x -= c * y);
        }
    }
    let r = chosen.len();
    let part: Vec<Vec<Poly>> = chosen
        .iter()
        .map(|&i| chosen.iter().map(|&j| entry(i, j).clone()).collect())
        .collect();
    if !field.positive(&part, left)? {
        return Ok(false);
    }
    // The inverse of the part, then every entry from the chosen rows.
    let mut rows: Vec<Vec<Poly>> = (0..r)
        .map(|i| {
            let unit = (0..r).map(|j| Poly::constant(Q::from_integer(u8::from(i == j).into())));
            part[i].iter().cloned().chain(unit).collect()
        })
        .collect();
    spend(left, 8 * r * r * r)?;
    for k in 0..r {
        let Some(p) = (k..r).find(|&i| !rows[i][k].is_zero()) else {
            return Ok(false);
        };
        rows.swap(k, p);
        let Some(by) = field.inverse(&rows[k][k]) else {
            return Ok(false);
        };
        for x in &mut rows[k] {
            *x = field.product(x, &by, left)?;
        }
        let pivot = rows[k].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i != k && !row[k].is_zero() {
                let c = row[k].scaled(&-Q::one());
                for (x, y) in row.iter_mut().zip(&pivot) {
                    x.combine(&field.product(&c, y, left)?, &Q::one());
                }
            }
        }
    }
    let inverse: Vec<Vec<Poly>> = rows.into_iter().map(|r2| r2[r..].to_vec()).collect();
    let exact: Option<Vec<Q>> = values.iter().map(rational).collect();
    let small: Option<Vec<Vec<Q>>> = inverse
        .iter()
        .map(|r| r.iter().map(rational).collect())
        .collect();
    spend(left, 2 * n * n * r)?;
    if let (Some(exact), Some(inverse)) = (exact, small) {
        // Whole numbers after a common denominator is cleared.
        let clear = |m: &[Vec<Q>]| {
            let by = m
                .iter()
                .flatten()
                .fold(Int::one(), |l, q| num_integer::lcm(l, q.denom().clone()));
            let list: Option<Vec<Vec<i128>>> = m
                .iter()
                .map(|r| {
                    r.iter()
                        .map(|q| (q.numer() * (&by / q.denom())).to_i128())
                        .collect()
                })
                .collect();
            Some((by.to_i128()?, list?))
        };
        let whole = clear(std::slice::from_ref(&exact));
        if let (Some((a, whole)), Some((b, inverse))) = (whole, clear(&inverse)) {
            let table = |i: usize, j: usize| whole[0][index[i][j]];
            // table / a = (rows / a) * (inverse / b) * (rows / a)
            let ok = (0..n).all(|j| {
                let own: Option<Vec<i128>> = inverse
                    .iter()
                    .map(|r| {
                        r.iter().zip(&chosen).try_fold(0i128, |s, (x, k)| {
                            s.checked_add(x.checked_mul(table(*k, j))?)
                        })
                    })
                    .collect();
                own.is_some_and(|own| {
                    (0..=j).all(|i| {
                        let sum = own.iter().zip(&chosen).try_fold(0i128, |s, (x, k)| {
                            s.checked_add(x.checked_mul(table(*k, i))?)
                        });
                        sum.is_some()
                            && sum == a.checked_mul(b).and_then(|c| c.checked_mul(table(i, j)))
                    })
                })
            });
            return Ok(ok);
        }
    }
    let mut along = |x: &[Poly], i: usize, mut sum: Poly| -> Result<Poly> {
        spend(left, 4 * r)?;
        for (x, k) in x.iter().zip(&chosen) {
            sum.combine(&field.product(x, entry(*k, i), left)?, &Q::one());
        }
        Ok(sum)
    };
    for j in 0..n {
        let own: Vec<Poly> = (inverse.iter())
            .map(|r| along(r, j, Poly::default()))
            .collect::<Result<_>>()?;
        for i in 0..=j {
            if !along(&own, i, entry(i, j).scaled(&-Q::one()))?.is_zero() {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn near(a: f64, b: f64) -> bool {
    (a - b).abs() < 1e-7 * b.abs().max(1.0)
}

/// Search for points on one sphere with the lowest value.
pub(super) struct Seeker<'a> {
    crowd: &'a Crowd,
    dot: usize,
    radius: f64,
    /// Values of the shared numbers.
    globals: Vec<f64>,
    soft: Vec<Pull>,
    /// How many of them the search uses first. The others add the rows of a
    /// pair, which push where they break.
    plain: usize,
    /// Whether the search has turned to them.
    pushing: bool,
    /// Whether the last search stopped at the floor that it was given.
    early: bool,
    dice: Dice,
    tries: usize,
    /// Totals with all dot products, the points and the pull that placed
    /// them.
    found: Vec<Found>,
}

const TRIES: usize = 48;

struct Found {
    total: f64,
    dots: Vec<f64>,
    x: Vec<f64>,
    orbits: Option<Orbits>,
    pull: usize,
}

impl<'a> Seeker<'a> {
    /// A search for the lowest average. For a product of terms that should
    /// be alike the logarithm of each term pulls instead.
    pub fn new(crowd: &'a Crowd, alike: bool) -> Option<Self> {
        let (dot, radius) = crowd.sphere()?;
        let globals = vec![0.0; crowd.globals.len()];
        let mut out = Self {
            crowd,
            dot,
            radius,
            globals,
            soft: vec![],
            plain: 0,
            pushing: false,
            early: false,
            dice: Dice::new(1),
            tries: 0,
            found: vec![],
        };
        let s = &crowd.s;
        let count = out.count();
        if !out.shared() {
            // The objective pulls.
            let energy = |v: f64| {
                let e = s.objective.at(&out.whole(v)?);
                if !alike {
                    return Some(e / count);
                }
                (e < 0.0).then(|| -(-e).ln() / count)
            };
            let plain: Vec<Pull> = Pull::new(radius, energy).into_iter().collect();
            // The same with the rows of a pair, harder and harder, against
            // an objective whose values spread by one.
            let mut pushed = vec![];
            if let ([first], false) = (&plain[..], s.least.is_empty()) {
                let (low, high) = first
                    .values
                    .iter()
                    .fold((f64::INFINITY, f64::NEG_INFINITY), |(a, b), v| {
                        (a.min(v.0), b.max(v.0))
                    });
                let spread = if high > low { high - low } else { 1.0 };
                for by in [1e1, 1e3, 1e5] {
                    let energy = |v: f64| {
                        let x = out.whole(v)?;
                        let broken: f64 = s
                            .least
                            .iter()
                            .map(|p| (p.at(&x) / radius).min(0.0).powi(2))
                            .sum();
                        Some(energy(v)? / spread + by * broken)
                    };
                    pushed.extend(Pull::new(radius, energy));
                }
            }
            out.plain = plain.len();
            out.soft = plain;
            out.soft.extend(pushed);
            return (!out.soft.is_empty()).then_some(out);
        }
        // Rows with the shared number push softly.
        if crowd.globals.len() != 1 {
            return None;
        }
        let rows = s.least.iter().filter(|p| p.uses(crowd.globals[0]));
        let active: Vec<&Poly> = rows.collect();
        for sharp in [5.0, 20.0, 2.0] {
            let own = |x: &[f64]| {
                active
                    .iter()
                    .map(|p| (-sharp * p.at(x) / radius).min(40.0).exp())
                    .sum()
            };
            out.soft
                .extend(Pull::new(radius, |v| out.whole(v).map(|x| own(&x))));
        }
        out.plain = out.soft.len();
        (!out.soft.is_empty()).then_some(out)
    }

    /// Whether only shared numbers occur in the objective.
    fn shared(&self) -> bool {
        let own = |m: &Monomial| m.powers().all(|x| self.crowd.globals.contains(&x.0));
        self.crowd.s.objective.0.keys().all(own)
    }

    fn count(&self) -> f64 {
        let n = self.crowd.kinds[0].size as f64;
        n * (n - 1.0) / 2.0
    }

    /// All numbers of a pair with this dot product.
    fn whole(&self, v: f64) -> Option<Vec<f64>> {
        let mut x = vec![0.0; self.crowd.s.names.len()];
        self.crowd
            .globals
            .iter()
            .zip(&self.globals)
            .for_each(|(g, v)| x[*g] = *v);
        x[self.dot] = v;
        self.crowd.solve(&mut x, &self.crowd.dots[&(0, 0)].1)?;
        Some(x)
    }

    /// Exact points with the lowest value found that `fits` accepts. No
    /// points are below `floor`, so the search may stop once it is reached.
    pub fn best(
        &mut self,
        floor: Option<f64>,
        left: &mut usize,
        fits: &mut dyn FnMut(&mut Placed, &mut usize) -> Result<bool>,
    ) -> Result<Option<Placed>> {
        if let Some(f) = floor {
            let stop = f + 1e-7 * f.abs().max(1.0);
            if self.shapes(stop, left)? || self.until(stop, left)? {
                if let Some(out) = self.read(left, fits)? {
                    self.early = true;
                    return Ok(Some(out));
                }
            }
        }
        self.early = false;
        self.until(f64::NEG_INFINITY, left)?;
        self.read(left, fits)
    }

    /// Whether the last search stopped at its floor.
    pub fn stopped(&self) -> bool {
        self.early
    }

    /// Exact points among the lowest found ones that `fits` accepts.
    fn read(
        &mut self,
        left: &mut usize,
        fits: &mut dyn FnMut(&mut Placed, &mut usize) -> Result<bool>,
    ) -> Result<Option<Placed>> {
        let low = self.low();
        let list: Vec<usize> = (0..self.found.len())
            .filter(|k| near(self.found[*k].total, low))
            .take(6)
            .collect();
        for &k in &list {
            if let Some(out) = self.exact(k, fits, left)? {
                return Ok(Some(out));
            }
        }
        // Equally good points may move freely. A small pull towards large
        // dot products picks a simple one among them.
        for k in list.into_iter().take(3) {
            if self.simplest(k, left)? {
                let last = self.found.len() - 1;
                if near(self.found[last].total, low) {
                    if let Some(out) = self.exact(last, fits, left)? {
                        return Ok(Some(out));
                    }
                }
            }
        }
        Ok(None)
    }

    fn exact(
        &self,
        k: usize,
        fits: &mut dyn FnMut(&mut Placed, &mut usize) -> Result<bool>,
        left: &mut usize,
    ) -> Result<Option<Placed>> {
        let Found { total, dots, .. } = &self.found[k];
        let mut globals = vec![];
        if self.shared() {
            globals.push(self.stop(dots).unwrap_or(0.0));
        }
        let out = self
            .crowd
            .exact_place(dots, &globals, *total, self.dot, left)?;
        let Some(mut out) = out else {
            return Ok(None);
        };
        Ok(fits(&mut out, left)?.then_some(out))
    }

    /// Settle the points found at `k` again with a pull towards a large sum
    /// of fourth powers of the dot products that fades away. Whether the
    /// points count as found.
    fn simplest(&mut self, k: usize, left: &mut usize) -> Result<bool> {
        let (d, radius) = (self.crowd.dimension, self.radius);
        let (x, orbits) = (self.found[k].x.clone(), self.found[k].orbits.clone());
        let pull = self.found[k].pull;
        let mut p = Points {
            x,
            d,
            radius,
            orbits,
        };
        let base = &self.soft[pull];
        let (low, high) = base
            .values
            .iter()
            .fold((f64::INFINITY, f64::NEG_INFINITY), |(a, b), v| {
                (a.min(v.0), b.max(v.0))
            });
        let spread = (high - low).max(1e-9);
        for by in [1e-2, 1e-4, 1e-6, 0.0] {
            let pull = Pull::new(radius, |t| {
                Some(base.at(t).0 - by * spread * (t / radius).powi(4))
            });
            let Some(pull) = pull else { return Ok(false) };
            p.settle(&pull, 3000, left)?;
        }
        self.measure(&p, pull)
    }

    /// Search until the lowest value is below `stop` or no longer changes.
    /// Whether it is below.
    pub fn until(&mut self, stop: f64, left: &mut usize) -> Result<bool> {
        loop {
            // Rows of a pair push once no points met them by the objective
            // alone.
            if self.tries == TRIES && self.found.is_empty() && self.soft.len() > self.plain {
                self.pushing = true;
            }
            let last = if self.pushing { 2 * TRIES } else { TRIES };
            if self.tries >= last || self.low() < stop {
                break;
            }
            // The same lowest value again and again will not change.
            let same = self
                .found
                .iter()
                .filter(|x| near(x.total, self.low()))
                .count();
            if self.tries >= 12 && same >= 6 {
                break;
            }
            self.search(left)?;
        }
        Ok(self.low() < stop)
    }

    /// Points near the lowest found ones whose directions have rational
    /// coordinates to `bits` binary digits. Where those points have room to
    /// spare, so do these. Their exact value too.
    pub fn rounded(&self, bits: u32, left: &mut usize) -> Result<Option<(Placed, Poly)>> {
        let (n, d) = (self.crowd.kinds[0].size, self.crowd.dimension);
        let best = self.found.iter().min_by(|a, b| a.total.total_cmp(&b.total));
        let length = self.crowd.kinds[0].norm[0].as_ref().and_then(rational);
        let (Some(best), Some(length)) = (best, length) else {
            return Ok(None);
        };
        if n * n > 1 << 13 {
            return Ok(None);
        }
        spend(left, n * n * d * (bits as usize + 4))?;
        let unit: Option<Vec<Vec<Q>>> = best.x.chunks(d).map(|p| on_sphere(p, bits)).collect();
        let Some(unit) = unit else { return Ok(None) };
        let mut groups: BTreeMap<Q, (usize, usize)> = BTreeMap::new();
        let mut order = vec![];
        let mut dots = vec![];
        for (j, b) in unit.iter().enumerate() {
            for a in &unit[..j] {
                let v = a.iter().zip(b).map(|(x, y)| x * y).sum::<Q>() * &length;
                dots.push(float(&v));
                let next = groups.len();
                let g = groups.entry(v).or_insert((next, 0));
                g.1 += 1;
                order.push(g.0);
            }
        }
        let mut values = vec![(Poly::default(), 0); groups.len()];
        for (v, (k, count)) in groups {
            values[k] = (Poly::constant(v), count);
        }
        let mut globals = vec![];
        if self.shared() {
            globals.push(self.stop(&dots).unwrap_or(0.0));
        }
        self.crowd
            .assemble(Field::default(), values, order, &globals, self.dot, left)
    }

    pub fn low(&self) -> f64 {
        self.found
            .iter()
            .map(|x| x.total)
            .fold(f64::INFINITY, f64::min)
    }

    /// The best value of the only shared number for these dot products.
    fn stop(&self, dots: &[f64]) -> Option<f64> {
        let [g] = self.crowd.globals[..] else {
            return None;
        };
        let s = &self.crowd.s;
        let rise = s.objective.derivative(g).at(&vec![0.0; s.names.len()]);
        let mut best: Option<f64> = None;
        for v in dots {
            let mut x = self.whole(*v)?;
            for p in s.least.iter().filter(|p| p.uses(g)) {
                x[g] = 1.0;
                let one = p.at(&x);
                x[g] = 0.0;
                let zero = p.at(&x);
                let at = zero / (zero - one);
                // The row bounds the number from the side it wants to go.
                if (one - zero) * rise > 0.0 {
                    let better = if rise > 0.0 { f64::max } else { f64::min };
                    best = Some(best.map_or(at, |b| better(b, at)));
                }
            }
        }
        best
    }

    /// Starts that a group permutes cost little, since only one point of
    /// each orbit moves on its own: as many of them as an orbit holds points
    /// on average cost about as much as two random starts. Given a floor,
    /// that many starts of each group come first, the groups in turn, and
    /// they count only once one of them meets it.
    fn shapes(&mut self, stop: f64, left: &mut usize) -> Result<bool> {
        let (n, d) = (self.crowd.kinds[0].size, self.crowd.dimension);
        let groups = groups(n, d);
        let orbits =
            |(m, g): &(usize, Vec<usize>)| n / (m * g.len()) + usize::from(n % (m * g.len()) == *m);
        let starts: Vec<usize> = groups.iter().map(|g| n / orbits(g)).collect();
        let mut dice = Dice::new(2);
        let mut k = 0;
        for round in 0..starts.iter().copied().max().unwrap_or(0) {
            for (group, _) in groups.iter().zip(&starts).filter(|g| round < *g.1) {
                let mut p = start(n, d, self.radius, Some(group), &mut dice);
                let pull = k % self.plain;
                k += 1;
                p.settle(&self.soft[pull], 1500, left)?;
                let before = self.found.len();
                if self.measure(&p, pull)? && self.found[before].total < stop {
                    return Ok(true);
                }
                self.found.truncate(before);
            }
        }
        Ok(false)
    }

    fn search(&mut self, left: &mut usize) -> Result<()> {
        let (n, d) = (self.crowd.kinds[0].size, self.crowd.dimension);
        // After two random starts come two that one group permutes.
        let groups = groups(n, d);
        let k = self.tries;
        let group = groups
            .get(k / 4 % groups.len().max(1))
            .filter(|_| k % 4 >= 2);
        let mut p = start(n, d, self.radius, group, &mut self.dice);
        let pulls = if self.pushing {
            self.plain..self.soft.len()
        } else {
            let k = self.tries % self.plain;
            k..k + 1
        };
        let pull = pulls.end - 1;
        for k in pulls {
            p.settle(&self.soft[k], 1500, left)?;
        }
        self.tries += 1;
        self.measure(&p, pull)?;
        Ok(())
    }

    /// Keep points that meet every row of a pair, with their value.
    fn measure(&mut self, p: &Points, pull: usize) -> Result<bool> {
        let d = p.d;
        let mut dots: Vec<f64> = vec![];
        for (j, b) in p.x.chunks(d).enumerate() {
            dots.extend(p.x.chunks(d).take(j).map(|a| dot(a, b)));
        }
        let count = self.count();
        let mut total = 0.0;
        if self.shared() {
            let Some(g) = self.stop(&dots) else {
                return Ok(false);
            };
            self.globals = vec![g];
        }
        for v in &dots {
            let Some(x) = self.whole(*v) else {
                return Ok(false);
            };
            let slack = 1e-6 * self.radius.max(1.0);
            if self.crowd.s.least.iter().any(|p| p.at(&x) < -slack) {
                return Ok(false);
            }
            total += self.crowd.s.objective.at(&x) / count;
        }
        self.found.push(Found {
            total,
            dots,
            x: p.x.clone(),
            orbits: p.orbits.clone(),
            pull,
        });
        Ok(true)
    }
}

impl Crowd {
    /// Whether all elements are points of one known length and nothing else.
    pub fn sphere(&self) -> Option<(usize, f64)> {
        let [k] = &self.kinds[..] else { return None };
        let t = self.dots.get(&(0, 0))?.0?;
        let radius = rational(k.norm[0].as_ref()?)?;
        (k.own[0].is_empty() && self.dimension > 1).then(|| (t, float(&radius)))
    }

    /// The numbers of a pair, from its dot product and the shared numbers.
    /// Rows with one open number give it.
    fn solve(&self, x: &mut [f64], open: &[usize]) -> Option<()> {
        for (at, &i) in open.iter().enumerate() {
            let later = &open[at + 1..];
            let mut found: Option<Vec<f64>> = None;
            for p in self
                .s
                .equal
                .iter()
                .filter(|p| p.uses(i) && !later.iter().any(|j| p.uses(*j)))
            {
                let mut c = [0.0; super::DEGREE as usize + 1];
                for (m, v) in &p.0 {
                    let k = m.get(i);
                    c[k as usize] += float(v) * m.over(Monomial::power(i, k)).at(x);
                }
                let known: Vec<usize> = (0..c.len()).filter(|k| c[*k].abs() > 1e-12).collect();
                let roots = match known[..] {
                    [] => continue,
                    [_] => vec![0.0],
                    [a, b] => {
                        let v = -c[a] / c[b];
                        let mut list = if v > 0.0 {
                            vec![v.powf(1.0 / (b - a) as f64)]
                        } else {
                            vec![]
                        };
                        list.extend((a > 0).then_some(0.0));
                        list
                    }
                    _ => return None,
                };
                found = Some(match found {
                    None => roots,
                    Some(old) => old
                        .into_iter()
                        .filter(|v| roots.iter().any(|w| (v - w).abs() < 1e-7))
                        .collect(),
                });
            }
            // Among several values the best one counts.
            let mut best: Option<(f64, f64)> = None;
            for v in found? {
                x[i] = v;
                let own = |p: &&super::Poly| p.uses(i) && !later.iter().any(|j| p.uses(*j));
                if self.s.least.iter().filter(own).all(|p| p.at(x) > -1e-7) {
                    let e = self.s.objective.at(x);
                    if best.is_none_or(|b| e < b.0) {
                        best = Some((e, v));
                    }
                }
            }
            x[i] = best?.1;
        }
        Some(())
    }

    fn exact_place(
        &self,
        dots: &[f64],
        globals: &[f64],
        bound: f64,
        t: usize,
        left: &mut usize,
    ) -> Result<Option<Placed>> {
        let mut order: Vec<usize> = (0..dots.len()).collect();
        order.sort_by(|a, b| dots[*a].total_cmp(&dots[*b]));
        let mut pairs = vec![0; dots.len()];
        let mut groups: Vec<(f64, usize)> = vec![];
        let mut last = f64::NEG_INFINITY;
        for k in order {
            if dots[k] - last > 1e-5 {
                groups.push((0.0, 0));
            }
            last = dots[k];
            let g = groups.last_mut().unwrap();
            (g.0, g.1) = (g.0 + dots[k], g.1 + 1);
            pairs[k] = groups.len() - 1;
        }
        if groups.len() > 40 {
            return Ok(None);
        }
        let mut field = Field::default();
        let mut values = vec![];
        for (sum, count) in groups {
            let Some(v) = read(&mut field, sum / count as f64) else {
                return Ok(None);
            };
            values.push((v, count));
        }
        let placed = self.assemble(field, values, pairs, globals, t, left)?;
        let Some((placed, value)) = placed else {
            return Ok(None);
        };
        // Exact numbers may count where floating point is only near, so the
        // value may be better than the search said, never worse.
        let close = placed.field.float(&value) - bound <= 1e-6 * bound.abs().max(1.0);
        Ok(close.then_some(placed))
    }

    /// Exact points from the different dot products, with the number of
    /// pairs for each, and which one each pair has. Their value too.
    fn assemble(
        &self,
        mut field: Field,
        values: Vec<(Poly, usize)>,
        pairs: Vec<usize>,
        globals: &[f64],
        t: usize,
        left: &mut usize,
    ) -> Result<Option<(Placed, Poly)>> {
        let open = &self.dots[&(0, 0)].1;
        let mut points = vec![];
        for (v, count) in values {
            let mut x = vec![Poly::default(); self.s.names.len()];
            x[t] = v;
            points.push((x, 2 * count));
        }
        if !self.complete(&mut field, &mut points, globals, open)? {
            return Ok(None);
        }
        for (x, _) in &points {
            if !self.s.attained(&field, x, left)? {
                return Ok(None);
            }
        }
        let value = self.average_of(&field, &points, left)?;
        let n = self.kinds[0].size;
        let mut values: Vec<Poly> = points.iter().map(|p| p.0[t].clone()).collect();
        values.push(self.kinds[0].norm[0].clone().unwrap_or_default());
        let at = |i: usize, j: usize| match (i.min(j), i.max(j)) {
            (i, j) if i == j => points.len(),
            (i, j) => pairs[j * (j - 1) / 2 + i],
        };
        if !spans(&field, &values, &at, n, self.dimension, left)? {
            return Ok(None);
        }
        let placed = Placed {
            field,
            points,
            pairs,
        };
        Ok(Some((placed, value)))
    }

    /// The objective over all pairs.
    pub fn average_of(
        &self,
        field: &Field,
        points: &[(Vec<Poly>, usize)],
        left: &mut usize,
    ) -> Result<Poly> {
        let count: usize = points.iter().map(|x| x.1).sum();
        let mut sum = Poly::default();
        for (x, n) in points {
            let v = field.value(&self.s.objective, x, left)?;
            sum.combine(&v, &Q::new((*n).into(), count.into()));
        }
        Ok(sum)
    }

    /// Exact values of the numbers of each pair and of the shared numbers.
    fn complete(
        &self,
        field: &mut Field,
        points: &mut [(Vec<Poly>, usize)],
        globals: &[f64],
        open: &[usize],
    ) -> Result<bool> {
        // Coefficients of the powers of one unknown, if all else is known.
        let parts =
            |p: &Poly, i: usize, x: &[Poly], field: &Field| -> Result<BTreeMap<u32, Poly>> {
                let mut out: BTreeMap<u32, Poly> = BTreeMap::new();
                let left = &mut usize::MAX.clone();
                for (m, c) in &p.0 {
                    let k = m.get(i);
                    let v = field.value(
                        &Poly::term(m.over(Monomial::power(i, k)), c.clone()),
                        x,
                        left,
                    )?;
                    out.entry(k).or_default().combine(&v, &Q::one());
                }
                out.retain(|_, v| !v.is_zero());
                Ok(out)
            };
        // A shared number is where the first row stops it.
        for (&g, &near) in self.globals.iter().zip(globals) {
            let mut best: Option<(f64, Poly)> = None;
            for p in self
                .s
                .least
                .iter()
                .chain(&self.s.equal)
                .filter(|p| p.uses(g) && !open.iter().any(|i| p.uses(*i)))
            {
                for (x, _) in points.iter() {
                    let c = parts(p, g, x, field)?;
                    let (Some(a), true) = (c.get(&1), c.keys().all(|k| *k < 2)) else {
                        continue;
                    };
                    let Some(by) = field.inverse(&a.scaled(&-Q::one())) else {
                        continue;
                    };
                    let v = field.times(&c.get(&0).cloned().unwrap_or_default(), &by);
                    let miss = (field.float(&v) - near).abs();
                    if best.as_ref().is_none_or(|b| miss < b.0) {
                        best = Some((miss, v));
                    }
                }
            }
            let Some((miss, v)) = best else {
                return Ok(false);
            };
            if miss > 1e-4 * near.abs().max(1.0) {
                return Ok(false);
            }
            points.iter_mut().for_each(|x| x.0[g] = v.clone());
        }
        for (x, _) in points.iter_mut() {
            let mut near: Vec<f64> = x.iter().map(|p| field.float(p)).collect();
            if self.solve(&mut near, open).is_none() {
                return Ok(false);
            }
            for (at, &i) in open.iter().enumerate() {
                let later = &open[at + 1..];
                let mut found = None;
                for p in self
                    .s
                    .equal
                    .iter()
                    .filter(|p| p.uses(i) && !later.iter().any(|j| p.uses(*j)))
                {
                    let c = parts(p, i, x, field)?;
                    let keys: Vec<u32> = c.keys().copied().collect();
                    let value = match keys[..] {
                        [] => continue,
                        _ if near[i] == 0.0 => Some(Poly::default()),
                        [a, b] => {
                            let by = field.inverse(&c[&b].scaled(&-Q::one()));
                            let v = by.map(|by| field.times(&c[&a], &by));
                            match (b - a, v) {
                                (1, v) => v,
                                (2, Some(v)) => field.sqrt(&v),
                                (k, Some(v)) => {
                                    let mut list = vec![Poly::default(); k as usize + 1];
                                    list[0] = v.scaled(&-Q::one());
                                    list[k as usize] = Poly::constant(Q::one());
                                    let up = Q::from_float(near[i] * 1.01).unwrap_or_else(Q::one);
                                    let low = Q::from_float(near[i] * 0.99).unwrap_or_else(Q::zero);
                                    field.root(list, low, up)
                                }
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    found = found.or(value);
                }
                let Some(v) = found else { return Ok(false) };
                x[i] = v;
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rational_directions_lie_on_the_sphere_near_the_point() {
        for p in [
            [3.0, -4.0, 12.0],
            [0.3, 0.1, -0.9],
            [1.0, 0.0, 0.0],
            [0.0, 0.0, -2.0],
            [1e-9, 2e-9, 1.0],
        ] {
            let size = dot(&p, &p).sqrt();
            for bits in [4, 10, 20, 40] {
                let u = on_sphere(&p, bits).unwrap();
                assert_eq!(u.iter().map(|x| x * x).sum::<Q>(), Q::one(), "{p:?}");
                let miss = (u.iter().zip(&p))
                    .map(|(a, b)| (float(a) - b / size).powi(2))
                    .sum::<f64>()
                    .sqrt();
                assert!(miss <= 4.0 / f64::from(bits).exp2(), "{p:?} {bits}: {miss}");
            }
        }
        assert!(on_sphere(&[0.0, 0.0], 8).is_none());
        assert!(on_sphere(&[f64::NAN, 1.0], 8).is_none());
    }

    #[test]
    fn a_walk_of_the_first_points_of_orbits_is_a_walk_of_all_points() {
        // 15 points in 6 dimensions: orbits of 6, 6 and 3 points under the
        // maps k -> u k + s with u in 1, 2 of two blocks of 3 places alike.
        assert!(groups(15, 6).contains(&(3, vec![1, 2])));
        let pull = Pull::new(1.0, |t| Some(t.powi(4) + 0.3 * t)).unwrap();
        let mut p = start(15, 6, 1.0, Some(&(3, vec![1, 2])), &mut Dice::new(5));
        p.normal();
        let all = |p: &Points| Points {
            x: p.x.clone(),
            d: 6,
            radius: 1.0,
            orbits: None,
        };
        let mut whole = all(&p);
        let (mut own, mut every) = (vec![0.0; 3 * 6], vec![0.0; 15 * 6]);
        let (e, f) = (p.energy(&pull, &mut own), whole.energy(&pull, &mut every));
        assert!((e - f).abs() <= 1e-9 * f.abs(), "{e} {f}");
        let first: Vec<usize> = p.moving();
        assert_eq!(first, [0, 6, 12]);
        for (k, i) in first.iter().enumerate() {
            let miss = (0..6).map(|j| (own[k * 6 + j] - every[i * 6 + j]).abs());
            assert!(miss.fold(0.0, f64::max) <= 1e-9);
        }
        let size = dot(&every, &every);
        assert!((p.inner(&own, &own) - size).abs() <= 1e-9 * size);
        // The same steps, and the points stay in their orbits.
        let mut left = 1 << 40;
        let e = p.settle(&pull, 5, &mut left).unwrap();
        let f = whole.settle(&pull, 5, &mut left).unwrap();
        assert!((e - f).abs() <= 1e-6 * f.abs(), "{e} {f}");
        let miss = p.x.iter().zip(&whole.x).map(|(a, b)| (a - b).abs());
        assert!(miss.fold(0.0, f64::max) <= 1e-6);
        let walked = p.x.clone();
        p.follow();
        assert_eq!(p.x, walked);
    }
}
