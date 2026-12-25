//! Floating point proposals: a good local point, the weights of the rows there
//! and nearby rational numbers. Nothing here is evidence.
use super::{spend, surd::Surd, Poly, System};
use crate::{Rational as Q, Result};
use num_traits::ToPrimitive;

type Term = (f64, Vec<(usize, i32)>);
type Fast = Vec<Term>;

fn fast(p: &Poly) -> Fast {
    p.iter()
        .map(|(m, c)| {
            let (a, b, d) = c.parts();
            let c =
                a.to_f64().unwrap_or(f64::NAN) + b.to_f64().unwrap_or(f64::NAN) * (d as f64).sqrt();
            (c, m.iter().map(|&(v, k)| (v, k as i32)).collect())
        })
        .collect()
}
fn at(p: &Fast, x: &[f64]) -> f64 {
    p.iter()
        .map(|(c, m)| m.iter().fold(*c, |a, &(v, k)| a * x[v].powi(k)))
        .sum()
}
fn slope(p: &Fast, x: &[f64], scale: f64, g: &mut [f64]) {
    for (c, m) in p {
        for (i, &(v, k)) in m.iter().enumerate() {
            let mut t = c * k as f64 * x[v].powi(k - 1);
            for (j, &(w, l)) in m.iter().enumerate() {
                if i != j {
                    t *= x[w].powi(l);
                }
            }
            g[v] += scale * t;
        }
    }
}
fn bend(p: &Fast, x: &[f64], scale: f64, h: &mut [Vec<f64>]) {
    for (c, m) in p {
        for (i, &(v, k)) in m.iter().enumerate() {
            for (j, &(w, l)) in m.iter().enumerate() {
                let mut t = if i == j {
                    if k < 2 {
                        continue;
                    }
                    c * (k * (k - 1)) as f64 * x[v].powi(k - 2)
                } else {
                    c * (k * l) as f64 * x[v].powi(k - 1) * x[w].powi(l - 1)
                };
                for (q, &(u, e)) in m.iter().enumerate() {
                    if q != i && q != j {
                        t *= x[u].powi(e);
                    }
                }
                h[v][w] += scale * t;
            }
        }
    }
}
fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

// The shortest least-squares solution of rows * x = rhs, lightly damped.
fn least(rows: &[Vec<f64>], rhs: &[f64], damp: f64) -> Vec<f64> {
    let m = rows.len();
    let n = rows.first().map_or(0, Vec::len);
    let wide = m <= n;
    let size = m.min(n);
    let mut a = vec![vec![0.0; size]; size];
    if wide {
        for i in 0..m {
            for j in 0..=i {
                a[i][j] = dot(&rows[i], &rows[j]);
            }
        }
    } else {
        for r in rows {
            for i in 0..n {
                if r[i] != 0.0 {
                    for j in 0..=i {
                        a[i][j] += r[i] * r[j];
                    }
                }
            }
        }
    }
    let top = (0..size).map(|i| a[i][i]).fold(1e-30, f64::max);
    for (i, row) in a.iter_mut().enumerate() {
        row[i] += damp * top;
    }
    for i in 0..size {
        for j in 0..=i {
            let s = a[i][j] - dot(&a[i][..j], &a[j][..j]);
            a[i][j] = if i == j {
                s.max(1e-300).sqrt()
            } else {
                s / a[j][j]
            };
        }
    }
    let solve = |b: &[f64]| {
        let mut y = b.to_vec();
        for i in 0..size {
            y[i] = (y[i] - dot(&a[i][..i], &y[..i])) / a[i][i];
        }
        for i in (0..size).rev() {
            let s: f64 = (i + 1..size).map(|k| a[k][i] * y[k]).sum();
            y[i] = (y[i] - s) / a[i][i];
        }
        y
    };
    let back = |b: &[f64]| -> Vec<f64> {
        let mut out = vec![0.0; n];
        for (r, w) in rows.iter().zip(b) {
            for (o, x) in out.iter_mut().zip(r) {
                *o += w * x;
            }
        }
        out
    };
    let once = |rhs: &[f64]| {
        if wide {
            back(&solve(rhs))
        } else {
            solve(&back(rhs))
        }
    };
    // Two refinements remove most of the damping.
    let mut x = once(rhs);
    for _ in 0..3 {
        let r: Vec<_> = rows.iter().zip(rhs).map(|(r, b)| b - dot(r, &x)).collect();
        for (x, d) in x.iter_mut().zip(once(&r)) {
            *x += d;
        }
    }
    x
}

pub(super) fn rational(x: f64, tolerance: f64) -> Q {
    let eps = tolerance * x.abs().max(1.0);
    let (mut a, mut b, mut c, mut d) = (1i128, 0i128, x.floor() as i128, 1i128);
    let mut r = x - x.floor();
    for _ in 0..40 {
        if (c as f64 / d as f64 - x).abs() <= eps || r.abs() < 1e-14 || d > 1 << 50 {
            break;
        }
        r = 1.0 / r;
        let k = r.floor();
        r -= k;
        if k > 1e15 {
            break;
        }
        let k = k as i128;
        (a, b, c, d) = (c, d, k * c + a, k * d + b);
    }
    Q::new(c.into(), d.into())
}

/// A short number a + b * sqrt(d), rational if possible.
pub(super) fn recognize(x: f64, d: u64, tolerance: f64) -> Surd {
    let q = rational(x, tolerance);
    let bits = |q: &Q| q.numer().bits() + q.denom().bits();
    if d == 0 || bits(&q) <= 20 {
        return q.into();
    }
    let r = (d as f64).sqrt();
    let zero = || Q::from_integer(0.into());
    let b = rational(x / r, tolerance);
    let mut best = if bits(&b) < bits(&q) {
        (bits(&b), zero(), b)
    } else {
        (bits(&q), q, zero())
    };
    if best.0 > 20 {
        for k in 1..=60i64 {
            for m in (-60..=60i64).filter(|m| *m != 0) {
                let b = Q::new(m.into(), k.into());
                let a = rational(x - m as f64 / k as f64 * r, tolerance);
                let size = bits(&a) + bits(&b) + 4;
                if size < best.0 && size <= 24 {
                    best = (size, a, b);
                }
            }
        }
    }
    Surd::new(best.1, best.2, d)
}

/// Minimize a sum of exponentials under linear rows by damped Newton steps.
pub(super) fn geometric(
    n: usize,
    rules: &[(Vec<(usize, f64)>, f64)],
    terms: &[(Vec<(usize, f64)>, f64)],
) -> Option<Vec<f64>> {
    let m = rules.len();
    let mut dense = vec![vec![0.0; n]; m];
    for (row, (e, _)) in dense.iter_mut().zip(rules) {
        for &(v, k) in e {
            row[v] = k;
        }
    }
    let rhs: Vec<_> = rules.iter().map(|r| r.1).collect();
    let mut y = if m == 0 {
        vec![0.0; n]
    } else {
        least(&dense, &rhs, 1e-13)
    };
    let sum = |y: &[f64]| -> f64 {
        terms
            .iter()
            .map(|(e, c)| (c + e.iter().map(|&(v, k)| k * y[v]).sum::<f64>()).exp())
            .sum()
    };
    for _ in 0..200 {
        let mut k = vec![vec![0.0; n + m]; n + m];
        let mut b = vec![0.0; n + m];
        let mut total = 0.0;
        for (e, c) in terms {
            let t = (c + e.iter().map(|&(v, k)| k * y[v]).sum::<f64>()).exp();
            total += t;
            for &(v, a) in e {
                b[v] -= t * a;
                for &(w, c) in e {
                    k[v][w] += t * a * c;
                }
            }
        }
        if !total.is_finite() {
            return None;
        }
        for (v, row) in k.iter_mut().enumerate() {
            row.iter_mut().for_each(|x| *x /= total);
            b[v] /= total;
        }
        for (i, r) in dense.iter().enumerate() {
            for v in 0..n {
                k[v][n + i] = r[v];
                k[n + i][v] = r[v];
            }
            b[n + i] = rhs[i] - dot(r, &y);
        }
        let step = least(&k, &b, 1e-13);
        let size = step[..n].iter().fold(0.0f64, |a, x| a.max(x.abs()));
        let before = sum(&y);
        let mut f = (2.0 / size).min(1.0);
        while f > 1e-9 {
            let z: Vec<_> = y.iter().zip(&step).map(|(y, s)| y + f * s).collect();
            if sum(&z) <= before * (1.0 + 1e-13) {
                y = z;
                break;
            }
            f /= 2.0;
        }
        if size < 1e-13 || f <= 1e-9 {
            break;
        }
    }
    y.iter().all(|y| y.is_finite()).then_some(y)
}

/// Use the directions that no row sees to set some coordinates to zero.
pub(super) fn gauge(mut rows: Vec<Vec<f64>>, mut y: Vec<f64>) -> Vec<f64> {
    let n = y.len();
    let mut pivots = vec![];
    let mut r = 0;
    for v in 0..n {
        let Some(p) =
            (r..rows.len()).max_by(|&a, &b| rows[a][v].abs().total_cmp(&rows[b][v].abs()))
        else {
            break;
        };
        if rows[p][v].abs() < 1e-9 {
            continue;
        }
        rows.swap(r, p);
        let head = rows[r].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            let f = if i == r {
                1.0 - 1.0 / head[v]
            } else {
                row[v] / head[v]
            };
            for (x, h) in row.iter_mut().zip(&head) {
                *x -= f * h;
            }
        }
        pivots.push(v);
        r += 1;
    }
    for v in (0..n).filter(|v| !pivots.contains(v)) {
        let shift = y[v];
        y[v] = 0.0;
        for (row, &p) in rows.iter().zip(&pivots) {
            y[p] += shift * row[v];
        }
    }
    y
}

pub(super) struct Found {
    pub value: f64,
    pub weights: Vec<(usize, f64)>,
    pub shares: Vec<(usize, f64)>,
    pub x: Vec<f64>,
}

pub(super) type Candidate = (Surd, Vec<(usize, Surd)>, Vec<(usize, Surd)>);

impl Found {
    /// Nearby exact values, first without a root and then with likely ones.
    pub fn candidates(&self) -> Vec<Candidate> {
        let mut out = vec![];
        let mut roots = vec![0];
        let some = self.weights.iter().take(4).map(|w| w.1);
        for x in [self.value].into_iter().chain(some) {
            let q = rational(x * x, 1e-9);
            let Some(mut n) = (q.numer() * q.denom())
                .to_u64()
                .filter(|n| *n > 0 && *n < 1 << 32)
            else {
                continue;
            };
            let mut k = 2;
            while k * k <= n {
                while n % (k * k) == 0 {
                    n /= k * k;
                }
                k += 1;
            }
            if n > 1 && !roots.contains(&n) {
                roots.push(n);
            }
        }
        for d in [2, 3, 5, 6] {
            if !roots.contains(&d) {
                roots.push(d);
            }
        }
        for d in roots {
            for t in [1e-6, 1e-7, 1e-8, 1e-9] {
                let list = |w: &[(usize, f64)]| -> Vec<(usize, Surd)> {
                    w.iter()
                        .map(|&(i, w)| (i, recognize(w, d, t)))
                        .filter(|w| !w.1.is_zero())
                        .collect()
                };
                let c = (
                    recognize(self.value, d, t),
                    list(&self.weights),
                    list(&self.shares),
                );
                if !out.contains(&c) {
                    out.push(c);
                }
            }
        }
        out
    }
}

struct Numeric {
    n: usize,
    f: Fast,
    rows: Vec<Fast>,
    equal: usize,
    // Rows from here on are only the declared signs.
    declared: usize,
    // Limits of single unknowns. The descent never leaves them.
    limits: Vec<(f64, f64)>,
    in_limits: Vec<bool>,
}

impl Numeric {
    fn place(&self, z: &[f64]) -> Vec<f64> {
        z.iter()
            .zip(&self.limits)
            .map(|(z, &(l, h))| match (l.is_finite(), h.is_finite()) {
                (true, true) => (l + h) / 2.0 + (h - l) / 2.0 * z.sin(),
                (true, false) => l + z * z,
                (false, true) => h - z * z,
                _ => *z,
            })
            .collect()
    }
    fn unplace(&self, x: &[f64]) -> Vec<f64> {
        x.iter()
            .zip(&self.limits)
            .map(|(x, &(l, h))| match (l.is_finite(), h.is_finite()) {
                (true, true) => ((x - (l + h) / 2.0) / ((h - l) / 2.0).max(1e-12))
                    .clamp(-0.99, 0.99)
                    .asin(),
                (true, false) => (x - l).max(1e-3).sqrt(),
                (false, true) => (h - x).max(1e-3).sqrt(),
                _ => *x,
            })
            .collect()
    }

    fn merit(&self, z: &[f64], y: &[f64], r: f64, weight: f64, g: &mut [f64]) -> f64 {
        let x = &self.place(z)[..];
        g.fill(0.0);
        let mut v = 0.0;
        if weight != 0.0 {
            slope(&self.f, x, weight, g);
            v = weight * at(&self.f, x);
        }
        for (i, row) in self.rows.iter().enumerate() {
            if self.in_limits[i] {
                continue;
            }
            let c = at(row, x) - y[i] / r;
            if i >= self.equal && c > 0.0 {
                continue;
            }
            v += r / 2.0 * c * c;
            slope(row, x, r * c, g);
        }
        for ((g, z), &(l, h)) in g.iter_mut().zip(z).zip(&self.limits) {
            *g *= match (l.is_finite(), h.is_finite()) {
                (true, true) => (h - l) / 2.0 * z.cos(),
                (true, false) => 2.0 * z,
                (false, true) => -2.0 * z,
                _ => 1.0,
            };
        }
        v
    }

    fn descend(&self, x: &mut Vec<f64>, y: &[f64], r: f64, weight: f64, steps: usize) {
        let mut g = vec![0.0; self.n];
        let mut v = self.merit(x, y, r, weight, &mut g);
        let mut past: std::collections::VecDeque<(Vec<f64>, Vec<f64>, f64)> = Default::default();
        for _ in 0..steps {
            if dot(&g, &g).sqrt() < 1e-10 * (1.0 + v.abs()) {
                return;
            }
            let mut d: Vec<_> = g.iter().map(|g| -g).collect();
            let mut keep = vec![];
            for (s, t, q) in past.iter().rev() {
                let a = q * dot(s, &d);
                d.iter_mut().zip(t).for_each(|(d, t)| *d -= a * t);
                keep.push(a);
            }
            let h = past
                .back()
                .map_or(1.0 / dot(&g, &g).sqrt().max(1.0), |(_, t, q)| {
                    1.0 / (q * dot(t, t))
                });
            d.iter_mut().for_each(|d| *d *= h);
            for ((s, t, q), a) in past.iter().zip(keep.iter().rev()) {
                let b = q * dot(t, &d);
                d.iter_mut().zip(s).for_each(|(d, s)| *d += (a - b) * s);
            }
            let mut down = dot(&d, &g);
            if down >= 0.0 {
                d = g.iter().map(|g| -g).collect();
                down = -dot(&g, &g);
                past.clear();
            }
            let mut a = 1.0;
            let mut h = vec![0.0; self.n];
            let (z, w) = loop {
                let z: Vec<_> = x.iter().zip(&d).map(|(x, d)| x + a * d).collect();
                let w = self.merit(&z, y, r, weight, &mut h);
                if w <= v + 1e-4 * a * down {
                    break (z, w);
                }
                a /= 2.0;
                if a < 1e-14 {
                    return;
                }
            };
            let s: Vec<_> = z.iter().zip(&*x).map(|(a, b)| a - b).collect();
            let t: Vec<_> = h.iter().zip(&g).map(|(a, b)| a - b).collect();
            let st = dot(&s, &t);
            if st > 1e-14 * dot(&t, &t) {
                past.push_back((s, t, 1.0 / st));
                if past.len() > 12 {
                    past.pop_front();
                }
            }
            (*x, v, g) = (z, w, h);
        }
    }

    fn gap(&self, x: &[f64]) -> f64 {
        self.rows
            .iter()
            .enumerate()
            .map(|(i, r)| {
                if i < self.equal {
                    at(r, x).abs()
                } else {
                    (-at(r, x)).max(0.0)
                }
            })
            .fold(0.0, f64::max)
    }

    // Shortest weights that balance the slopes. Inequalities push one way.
    fn weights(&self, x: &[f64]) -> (Vec<f64>, f64) {
        let mut g = vec![0.0; self.n];
        slope(&self.f, x, 1.0, &mut g);
        let mut on: Vec<usize> = (0..self.rows.len())
            .filter(|&i| i < self.equal || at(&self.rows[i], x) < 1e-6)
            .collect();
        loop {
            let mut a = vec![vec![0.0; on.len()]; self.n];
            for (j, &i) in on.iter().enumerate() {
                let mut c = vec![0.0; self.n];
                slope(&self.rows[i], x, 1.0, &mut c);
                for (a, c) in a.iter_mut().zip(c) {
                    a[j] = c;
                }
            }
            let mut out = vec![0.0; self.rows.len()];
            if on.is_empty() {
                return (out, dot(&g, &g).sqrt());
            }
            let w = least(&a, &g, 1e-12);
            let bad = on
                .iter()
                .zip(&w)
                .filter(|(&i, &w)| i >= self.equal && w < -1e-7)
                .min_by(|a, b| a.1.total_cmp(b.1));
            if let Some((&i, _)) = bad {
                on.retain(|&j| j != i);
                continue;
            }
            let miss: f64 = a
                .iter()
                .zip(&g)
                .map(|(a, g)| (dot(a, &w) - g).powi(2))
                .sum();
            for (&i, w) in on.iter().zip(w) {
                out[i] = w;
            }
            return (out, miss.sqrt());
        }
    }

    // Newton on slopes and active rows together.
    fn polish(&self, x: &mut [f64], y: &mut [f64]) {
        let n = self.n;
        let on: Vec<usize> = (0..self.rows.len())
            .filter(|&i| i < self.equal || y[i].abs() > 1e-6 || at(&self.rows[i], x).abs() < 1e-7)
            .collect();
        let miss = |x: &[f64], y: &[f64]| {
            let mut b = vec![0.0; n];
            slope(&self.f, x, -1.0, &mut b);
            for &i in &on {
                slope(&self.rows[i], x, y[i], &mut b);
            }
            b.extend(on.iter().map(|&i| -at(&self.rows[i], x)));
            b
        };
        let mut b = miss(x, y);
        for _ in 0..12 {
            let mut k = vec![vec![0.0; n + on.len()]; n + on.len()];
            bend(&self.f, x, 1.0, &mut k);
            for (j, &i) in on.iter().enumerate() {
                bend(&self.rows[i], x, -y[i], &mut k);
                let mut c = vec![0.0; n];
                slope(&self.rows[i], x, 1.0, &mut c);
                for v in 0..n {
                    k[v][n + j] = -c[v];
                    k[n + j][v] = c[v];
                }
            }
            let d = least(&k, &b, 1e-13);
            let z: Vec<_> = x.iter().zip(&d).map(|(x, d)| x + d).collect();
            let mut w = y.to_vec();
            for (&i, d) in on.iter().zip(&d[n..]) {
                w[i] += d;
            }
            let c = miss(&z, &w);
            if !(dot(&c, &c) < dot(&b, &b)) {
                return;
            }
            x.copy_from_slice(&z);
            y.copy_from_slice(&w);
            b = c;
        }
    }
}

pub(super) fn propose(s: &System, left: &mut usize) -> Result<Option<Found>> {
    let n = s.width();
    let mut rows: Vec<_> = s.equal.iter().chain(&s.least).map(fast).collect();
    let declared = rows.len();
    // Bring large rows to a common size. The rows of names stay as they are.
    let first = s.equal.len() - usize::from(s.scale.is_some()) - (n - s.given);
    let sizes: Vec<f64> = rows
        .iter_mut()
        .enumerate()
        .map(|(i, r)| {
            if (first..first + n - s.given).contains(&i) {
                return 1.0;
            }
            let top = r.iter().fold(1e-9f64, |a, t| a.max(t.0.abs()));
            r.iter_mut().for_each(|t| t.0 /= top);
            top
        })
        .collect();
    rows.extend(
        (0..n)
            .filter(|&v| s.nonnegative[v])
            .map(|v| vec![(1.0, vec![(v, 1)])]),
    );
    let mut limits = vec![(f64::NEG_INFINITY, f64::INFINITY); n];
    let mut in_limits = vec![false; rows.len()];
    for (i, row) in rows.iter().enumerate().skip(s.equal.len()) {
        let slope = match row[..] {
            [(c, ref m)] if m.len() == 1 && m[0].1 == 1 => Some((0.0, c, m[0].0)),
            [(b, ref k), (c, ref m)] if k.is_empty() && m.len() == 1 && m[0].1 == 1 => {
                Some((b, c, m[0].0))
            }
            _ => None,
        };
        if let Some((b, c, v)) = slope {
            let l: &mut (f64, f64) = &mut limits[v];
            if c > 0.0 {
                l.0 = l.0.max(-b / c);
            } else {
                l.1 = l.1.min(-b / c);
            }
            in_limits[i] = true;
        }
    }
    if limits.iter().any(|l| l.0 > l.1) {
        return Ok(None);
    }
    let q = Numeric {
        n,
        f: fast(&s.objective),
        rows,
        equal: s.equal.len(),
        declared,
        limits,
        in_limits,
    };
    let size: usize = q.rows.iter().chain([&q.f]).map(Vec::len).sum();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut random = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 11) as f64 / (1u64 << 53) as f64
    };
    let mut best: Option<(f64, Vec<f64>, Vec<f64>)> = None;
    for round in 0..8 {
        spend(left, size * 2_000)?;
        let wide = [1.0, 0.5, 2.0, 1.0][round % 4];
        let mut x: Vec<f64> = (0..n)
            .map(|v| {
                let (l, h) = q.limits[v];
                match (l.is_finite(), h.is_finite()) {
                    (true, true) => l + (h - l) * random(),
                    (true, false) => l + wide * (0.2 + random()),
                    (false, true) => h - wide * (0.2 + random()),
                    _ => wide * (2.0 * random() - 1.0),
                }
            })
            .collect();
        // Start every named sum at its own value.
        for i in s.given..n {
            let row = &q.rows[first + i - s.given];
            x[i] = 0.0;
            x[i] = at(row, &x);
        }
        let mut y = vec![0.0; q.rows.len()];
        // Reach the rows first, then weigh the objective against them.
        let mut z = q.unplace(&x);
        q.descend(&mut z, &y, 1.0, 0.0, 400);
        x = q.place(&z);
        let mut g = vec![0.0; n];
        slope(&q.f, &x, 1.0, &mut g);
        let weight = 1.0 / dot(&g, &g).sqrt().clamp(1.0, 1e12);
        let mut r = 10.0;
        let mut before = f64::INFINITY;
        for _ in 0..40 {
            q.descend(&mut z, &y, r, weight, 400);
            x = q.place(&z);
            let gap = q.gap(&x);
            if !gap.is_finite() {
                break;
            }
            for (i, row) in q.rows.iter().enumerate().filter(|r| !q.in_limits[r.0]) {
                y[i] -= r * at(row, &x);
                if i >= q.equal {
                    y[i] = y[i].max(0.0);
                }
            }
            if gap < 1e-9 {
                break;
            }
            if gap > before / 4.0 {
                r = (r * 4.0).min(1e8);
            }
            before = gap;
        }
        y.iter_mut().for_each(|y| *y /= weight);
        if std::env::var_os("NIETSLOV_TRACE").is_some() {
            eprintln!("round {round} gap {:e} value {}", q.gap(&x), at(&q.f, &x));
        }
        if !(q.gap(&x) < 1e-4) {
            continue;
        }
        q.polish(&mut x, &mut y);
        let v = at(&q.f, &x);
        if q.gap(&x) < 1e-6
            && best
                .as_ref()
                .is_none_or(|b| v < b.0 - 1e-9 * (1.0 + v.abs()))
        {
            best = Some((v, x, y));
        }
    }
    let Some((value, x, _)) = best else {
        return Ok(None);
    };
    let (w, miss) = q.weights(&x);
    if std::env::var_os("NIETSLOV_TRACE").is_some() {
        eprintln!("slope left {miss:e} gap {:e} x {x:.4?}", q.gap(&x));
    }
    // Rows inside one piece may be used freely there, so they need no weight.
    let parts = s.parts();
    let weights: Vec<_> = w[..q.declared]
        .iter()
        .copied()
        .enumerate()
        .filter(|(i, w)| {
            let row = &q.rows[*i];
            let first = row.iter().flat_map(|t| &t.1).next().map(|x| parts[x.0]);
            w.abs() > 1e-9
                && row
                    .iter()
                    .flat_map(|t| &t.1)
                    .any(|x| Some(parts[x.0]) != first)
        })
        .collect();
    // What every piece is worth at the point.
    let mut worth = vec![0.0; n];
    let used = [(1.0, &q.f)]
        .into_iter()
        .chain(weights.iter().map(|&(i, w)| (-w, &q.rows[i])));
    for (scale, row) in used {
        for (c, m) in row {
            if let Some(&(v, _)) = m.first() {
                worth[parts[v]] += scale * m.iter().fold(*c, |a, &(v, k)| a * x[v].powi(k));
            }
        }
    }
    let shares = worth
        .iter()
        .enumerate()
        .filter(|(_, w)| w.abs() > 1e-7)
        .map(|(i, w)| (i, -w))
        .collect();
    let weights = weights
        .into_iter()
        .map(|(i, w)| (i, w / sizes[i]))
        .collect();
    Ok(Some(Found {
        value,
        weights,
        shares,
        x,
    }))
}
