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
            values.push(next.filter(|v| v.0.is_finite() && v.1.is_finite()).or(last.map(|(v, d)| (v + step * d, d)))?);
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
        (a + u * (c + u * (p + u * q)), (c + u * (2.0 * p + 3.0 * u * q)) / step)
    }
}

/// Points on a sphere, one after another.
struct Points {
    x: Vec<f64>,
    d: usize,
    radius: f64,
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
    }

    /// The energy and its slope along the sphere.
    fn energy(&self, pull: &Pull, slope: &mut [f64]) -> f64 {
        let d = self.d;
        slope.fill(0.0);
        let mut sum = 0.0;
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
        for (p, g) in self.x.chunks(d).zip(slope.chunks_mut(d)) {
            let c = dot(p, g) / self.radius;
            g.iter_mut().zip(p).for_each(|(g, x)| *g -= c * x);
        }
        sum
    }

    /// Walk downhill with the curvature seen on the last steps.
    fn settle(&mut self, pull: &Pull, rounds: usize, left: &mut usize) -> Result<f64> {
        self.normal();
        let m = self.x.len();
        let price = m * m / self.d / 16 + 1;
        let mut g = vec![0.0; m];
        let mut e = self.energy(pull, &mut g);
        let mut seen: Vec<(Vec<f64>, Vec<f64>, f64)> = vec![];
        for _ in 0..rounds {
            let size = dot(&g, &g);
            if size <= 1e-22 * (1.0 + e * e) {
                break;
            }
            let mut q = g.clone();
            let mut used = vec![];
            for (s, y, by) in seen.iter().rev() {
                let a = by * dot(s, &q);
                used.push(a);
                q.iter_mut().zip(y).for_each(|(q, y)| *q -= a * y);
            }
            let by = seen.last().map_or(0.1 * (self.radius / size).sqrt(), |(s, y, _)| dot(s, y) / dot(y, y));
            q.iter_mut().for_each(|v| *v *= by);
            for ((s, y, by), a) in seen.iter().zip(used.iter().rev()) {
                let b = by * dot(y, &q);
                q.iter_mut().zip(s).for_each(|(q, s)| *q += (a - b) * s);
            }
            let mut fall = -dot(&g, &q);
            if fall >= 0.0 {
                seen.clear();
                let by = 0.1 * (self.radius / size).sqrt();
                q = g.iter().map(|v| v * by).collect();
                fall = -dot(&g, &q);
            }
            let old = self.x.clone();
            let mut next = vec![0.0; m];
            let mut step = 1.0;
            let mut moved = false;
            for _ in 0..30 {
                spend(left, price)?;
                self.x = old.iter().zip(&q).map(|(x, q)| x - step * q).collect();
                self.normal();
                let now = self.energy(pull, &mut next);
                if now <= e + 1e-4 * step * fall {
                    let s: Vec<f64> = self.x.iter().zip(&old).map(|(a, b)| a - b).collect();
                    let y: Vec<f64> = next.iter().zip(&g).map(|(a, b)| a - b).collect();
                    let both = dot(&s, &y);
                    if both > 1e-14 * dot(&y, &y) {
                        seen.push((s, y, 1.0 / both));
                    }
                    if seen.len() > 10 {
                        seen.remove(0);
                    }
                    e = now;
                    moved = true;
                    break;
                }
                step *= 0.4;
            }
            if !moved {
                self.x = old;
                break;
            }
            g = next;
        }
        Ok(e)
    }
}

/// The start of one search. After random points come points that the shifts
/// of the coordinates and some multiplications of their places permute.
fn start(n: usize, d: usize, tries: usize, dice: &mut Dice) -> Vec<f64> {
    let random = |count: usize, dice: &mut Dice| (0..count).map(|_| dice.normal()).collect::<Vec<f64>>();
    let mut groups = vec![];
    if n > d {
        for unit in 2..d {
            let mut powers = vec![1];
            while powers.last() != Some(&0) && powers.len() < d {
                let next = powers.last().unwrap() * unit % d;
                if next == 1 {
                    break;
                }
                powers.push(next);
            }
            let whole = powers.len() < d && powers.last().unwrap() * unit % d == 1;
            let same = |g: &Vec<usize>| powers.iter().all(|p| g.contains(p)) && g.len() == powers.len();
            // Large orbits, and one small orbit of points that the
            // multiplications fix.
            let size = d * powers.len();
            if whole && !groups.iter().any(same) && n >= size && [0, d].contains(&(n % size)) {
                groups.push(powers);
            }
        }
    }
    groups.sort_by_key(|g| std::cmp::Reverse(g.len()));
    if tries % 4 < 2 || groups.is_empty() {
        return random(n * d, dice);
    }
    let powers = &groups[tries / 4 % groups.len()];
    let mut x = vec![];
    while x.len() < n * d {
        let small = n * d - x.len() == d * d;
        let mut p = random(d, dice);
        if small {
            // The average over the multiplications.
            p = (0..d).map(|k| powers.iter().map(|u| p[k * u % d]).sum()).collect();
        }
        for u in &powers[..if small { 1 } else { powers.len() }] {
            for s in 0..d {
                x.extend((0..d).map(|k| p[(k * u + s) % d]));
            }
        }
    }
    x
}

/// A number that is zero or a root of a short linear or quadratic equation.
fn read(field: &mut Field, v: f64) -> Option<Poly> {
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
    let c: Vec<i64> = rows[0][..3].iter().map(ToPrimitive::to_i64).collect::<Option<_>>()?;
    if c[2] == 0 || c.iter().any(|c| c.abs() > 400) {
        return None;
    }
    let q = |a: i64, b: i64| Q::new(a.into(), b.into());
    let half = q(-c[1], 2 * c[2]);
    let inside = &half * &half - q(c[0], c[2]);
    let root = field.sqrt(&Poly::constant(inside))?;
    let sign = if v > float(&half) { Q::one() } else { -Q::one() };
    let mut out = Poly::constant(half);
    out.combine(&root, &sign);
    Some(out)
}

/// Whether the table with these entries is one of dot products of points in
/// `rank` dimensions: a few of its rows span it, and their part is positive.
pub(super) fn spans(
    field: &Field,
    entry: &dyn Fn(usize, usize) -> Poly,
    n: usize,
    rank: usize,
    left: &mut usize,
) -> Result<bool> {
    let table: Vec<Vec<Poly>> = (0..n).map(|i| (0..n).map(|j| entry(i, j)).collect()).collect();
    let mut floats: std::collections::HashMap<String, f64> = std::collections::HashMap::new();
    let mut near: Vec<Vec<f64>> = vec![];
    for row in &table {
        near.push(row.iter().map(|p| *floats.entry(format!("{p:?}")).or_insert_with(|| field.float(p))).collect());
    }
    spend(left, 4 * n * n)?;
    let whole = near.clone();
    let top = (0..n).fold(0.0f64, |a, i| a.max(near[i][i]));
    // Choose the rows by elimination in floating point.
    let mut chosen: Vec<usize> = vec![];
    loop {
        let Some(k) = (0..n).max_by(|a, b| near[*a][*a].total_cmp(&near[*b][*b])) else { break };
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
    let part: Vec<Vec<Poly>> = chosen.iter().map(|&i| chosen.iter().map(|&j| table[i][j].clone()).collect()).collect();
    if !field.positive(&part) {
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
        let Some(p) = (k..r).find(|&i| !rows[i][k].is_zero()) else { return Ok(false) };
        rows.swap(k, p);
        let Some(by) = field.inverse(&rows[k][k]) else { return Ok(false) };
        rows[k].iter_mut().for_each(|x| *x = field.times(x, &by));
        let pivot = rows[k].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i != k && !row[k].is_zero() {
                let c = row[k].scaled(&-Q::one());
                row.iter_mut().zip(&pivot).for_each(|(x, y)| x.combine(&field.times(&c, y), &Q::one()));
            }
        }
    }
    let inverse: Vec<Vec<Poly>> = rows.into_iter().map(|r2| r2[r..].to_vec()).collect();
    drop(whole);
    let exact: Option<Vec<Vec<Q>>> = table.iter().map(|r| r.iter().map(rational).collect()).collect();
    let small: Option<Vec<Vec<Q>>> = inverse.iter().map(|r| r.iter().map(rational).collect()).collect();
    spend(left, 2 * n * n * r)?;
    if let (Some(table), Some(inverse)) = (exact, small) {
        // Whole numbers after a common denominator is cleared.
        let clear = |m: &[Vec<Q>]| {
            let by = m.iter().flatten().fold(Int::one(), |l, q| num_integer::lcm(l, q.denom().clone()));
            let list: Option<Vec<Vec<i128>>> =
                m.iter().map(|r| r.iter().map(|q| (q.numer() * (&by / q.denom())).to_i128()).collect()).collect();
            Some((by.to_i128()?, list?))
        };
        if let (Some((a, table)), Some((b, inverse))) = (clear(&table), clear(&inverse)) {
            // table / a = (rows / a) * (inverse / b) * (rows / a)
            let ok = (0..n).all(|j| {
                let own: Option<Vec<i128>> = inverse
                    .iter()
                    .map(|r| r.iter().zip(&chosen).try_fold(0i128, |s, (x, k)| s.checked_add(x.checked_mul(table[*k][j])?)))
                    .collect();
                own.is_some_and(|own| {
                    (0..=j).all(|i| {
                        let sum = own.iter().zip(&chosen).try_fold(0i128, |s, (x, k)| s.checked_add(x.checked_mul(table[*k][i])?));
                        sum.is_some() && sum == a.checked_mul(b).and_then(|c| c.checked_mul(table[i][j]))
                    })
                })
            });
            return Ok(ok);
        }
    }
    for j in 0..n {
        let own: Vec<Poly> = (inverse.iter())
            .map(|r| {
                let mut sum = Poly::default();
                r.iter().zip(&chosen).for_each(|(x, k)| sum.combine(&field.times(x, &table[*k][j]), &Q::one()));
                sum
            })
            .collect();
        for i in 0..=j {
            spend(left, 8 * r)?;
            let mut sum = table[i][j].scaled(&-Q::one());
            own.iter().zip(&chosen).for_each(|(x, k)| sum.combine(&field.times(x, &table[*k][i]), &Q::one()));
            if !field.reduce(sum).is_zero() {
                return Ok(false);
            }
        }
    }
    Ok(true)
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
            for p in self.s.equal.iter().filter(|p| p.uses(i) && !later.iter().any(|j| p.uses(*j))) {
                let mut c = [0.0; 16];
                for (m, v) in &p.0 {
                    let k = m.get(i);
                    c[k as usize] += float(v) * m.over(Monomial::power(i, k)).at(x);
                }
                let known: Vec<usize> = (0..16).filter(|k| c[*k].abs() > 1e-12).collect();
                let roots = match known[..] {
                    [] => continue,
                    [_] => vec![0.0],
                    [a, b] => {
                        let v = -c[a] / c[b];
                        let mut list = if v > 0.0 { vec![v.powf(1.0 / (b - a) as f64)] } else { vec![] };
                        list.extend((a > 0).then_some(0.0));
                        list
                    }
                    _ => return None,
                };
                found = Some(match found {
                    None => roots,
                    Some(old) => old.into_iter().filter(|v| roots.iter().any(|w| (v - w).abs() < 1e-7)).collect(),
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

    /// Exact points on a sphere whose value is the bound. `globals` holds the
    /// shared numbers where the bound is met, `active` the inequality rows
    /// that its proof uses.
    pub fn place(
        &self,
        bound: f64,
        globals: &[f64],
        active: &[usize],
        dice: &mut Dice,
        left: &mut usize,
    ) -> Result<Option<Placed>> {
        let Some((t, radius)) = self.sphere() else { return Ok(None) };
        let (n, d) = (self.kinds[0].size, self.dimension);
        let open = &self.dots[&(0, 0)].1;
        let base = {
            let mut x = vec![0.0; self.s.names.len()];
            x[..globals.len()].copy_from_slice(globals);
            x
        };
        let whole = |v: f64| {
            let mut x = base.clone();
            x[t] = v;
            self.solve(&mut x, open).map(|_| x)
        };
        let shared = self.s.objective.0.keys().all(|m| m.powers().all(|x| self.globals.contains(&x.0)));
        let count = (n * (n - 1) / 2) as f64;
        let mut row = |x: &[f64], sharp: f64| -> f64 {
            let own = |i: &usize| (-sharp * self.s.least[*i].at(x) / radius).min(40.0).exp();
            active.iter().map(own).sum()
        };
        // Rows that matter push softly. The objective pulls if it can.
        let mut pulls = vec![];
        for sharp in [5.0, 20.0, 2.0] {
            let energy = |v: f64| {
                let x = whole(v)?;
                let own = if shared { 0.0 } else { self.s.objective.at(&x) / count };
                Some(own + if shared { row(&x, sharp) } else { 0.0 })
            };
            pulls.extend(Pull::new(radius, energy));
            if !shared {
                break;
            }
        }
        // Then no row may be broken.
        let hard = Pull::new(radius, |v| {
            let x = whole(v)?;
            let miss = |i: &usize| (self.s.least[*i].at(&x) / radius).min(0.0).powi(2);
            Some(active.iter().map(miss).sum::<f64>())
        });
        if pulls.is_empty() {
            return Ok(None);
        }
        let _ = &mut row;
        let mut seen: Vec<f64> = vec![];
        for tries in 0..48 {
            let mut p = Points { x: start(n, d, tries, dice), d, radius };
            p.settle(&pulls[tries % pulls.len()], 1500, left)?;
            if let Some(hard) = hard.as_ref().filter(|_| shared) {
                p.settle(hard, 300, left)?;
            }
            let mut dots: Vec<f64> = vec![];
            for (j, b) in p.x.chunks(d).enumerate() {
                dots.extend(p.x.chunks(d).take(j).map(|a| dot(a, b)));
            }
            let mut total = 0.0;
            for v in &dots {
                match whole(*v) {
                    Some(x) => total += self.s.objective.at(&x) / count,
                    None => total = f64::NAN,
                }
            }
            let ok = |x: Vec<f64>| self.s.least.iter().all(|p| p.at(&x) > -1e-6 * radius.max(1.0));
            let fits = dots.iter().all(|v| whole(*v).is_some_and(ok));
            trace!("    place {tries}: total {total:.9} of {bound:.9} fits {fits}");
            if !fits || (total - bound).abs() > 1e-6 * bound.abs().max(1.0) {
                // The same result again and again will not change.
                seen.push(total);
                let same = seen.iter().filter(|v| (**v - total).abs() < 1e-7 * total.abs().max(1.0)).count();
                if same >= 12 && fits && tries >= 12 {
                    break;
                }
                continue;
            }
            if let Some(out) = self.exact_place(&dots, globals, bound, t, open, left)? {
                return Ok(Some(out));
            }
        }
        Ok(None)
    }

    fn exact_place(
        &self,
        dots: &[f64],
        globals: &[f64],
        bound: f64,
        t: usize,
        open: &[usize],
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
        trace!("    {} different dot products", groups.len());
        if groups.len() > 40 {
            return Ok(None);
        }
        let mut field = Field::default();
        let mut points = vec![];
        for (sum, count) in groups {
            let Some(v) = read(&mut field, sum / count as f64) else {
                trace!("    cannot read {}", sum / count as f64);
                return Ok(None);
            };
            let mut x = vec![Poly::default(); self.s.names.len()];
            x[t] = v;
            points.push((x, 2 * count));
        }
        if !self.complete(&mut field, &mut points, globals, open)? {
            trace!("    cannot complete");
            return Ok(None);
        }
        for (x, _) in &points {
            if !self.s.attained(&field, x, left)? {
                trace!("    a row fails at {:?}", x.iter().map(|x| field.write(x)).collect::<Vec<_>>());
                return Ok(None);
            }
        }
        let value = self.average_of(&field, &points, left)?;
        if (field.float(&value) - bound).abs() > 1e-6 * bound.abs().max(1.0) {
            return Ok(None);
        }
        let n = self.kinds[0].size;
        let length = self.kinds[0].norm[0].clone().unwrap_or_default();
        let entry = |i: usize, j: usize| {
            if i == j {
                return length.clone();
            }
            let (i, j) = (i.min(j), i.max(j));
            points[pairs[j * (j - 1) / 2 + i]].0[t].clone()
        };
        if !spans(&field, &entry, n, self.dimension, left)? {
            trace!("    not a table of points");
            return Ok(None);
        }
        Ok(Some(Placed { field, points, pairs }))
    }

    /// The objective over all pairs.
    pub fn average_of(&self, field: &Field, points: &[(Vec<Poly>, usize)], left: &mut usize) -> Result<Poly> {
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
        let parts = |p: &Poly, i: usize, x: &[Poly], field: &Field| -> Result<BTreeMap<u32, Poly>> {
            let mut out: BTreeMap<u32, Poly> = BTreeMap::new();
            let left = &mut usize::MAX.clone();
            for (m, c) in &p.0 {
                let k = m.get(i);
                let v = field.value(&Poly::term(m.over(Monomial::power(i, k)), c.clone()), x, left)?;
                out.entry(k).or_default().combine(&v, &Q::one());
            }
            out.retain(|_, v| !v.is_zero());
            Ok(out)
        };
        // A shared number is where the first row stops it.
        for (g, &near) in globals.iter().enumerate() {
            let mut best: Option<(f64, Poly)> = None;
            for p in self.s.least.iter().chain(&self.s.equal).filter(|p| p.uses(g) && !open.iter().any(|i| p.uses(*i))) {
                for (x, _) in points.iter() {
                    let c = parts(p, g, x, field)?;
                    let (Some(a), true) = (c.get(&1), c.keys().all(|k| *k < 2)) else { continue };
                    let Some(by) = field.inverse(&a.scaled(&-Q::one())) else { continue };
                    let v = field.times(&c.get(&0).cloned().unwrap_or_default(), &by);
                    let miss = (field.float(&v) - near).abs();
                    if best.as_ref().is_none_or(|b| miss < b.0) {
                        best = Some((miss, v));
                    }
                }
            }
            let Some((miss, v)) = best else { return Ok(false) };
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
                for p in self.s.equal.iter().filter(|p| p.uses(i) && !later.iter().any(|j| p.uses(*j))) {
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
use std::collections::BTreeMap;
