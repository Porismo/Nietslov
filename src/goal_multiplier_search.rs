//! Floating point proposals: a good local point, the weights of the rows there
//! and nearby rational numbers. Nothing here is evidence.
use super::{spend, surd::Surd, Poly, System};
use crate::{goal::squares::FAST, Rational as Q, Result};
use num_integer::Integer;
use num_traits::ToPrimitive;
use std::{cell::Cell, sync::LazyLock};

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
#[inline]
fn pow_small(x: f64, k: i32) -> f64 {
    match k {
        0 => 1.0,
        1 => x,
        2 => x * x,
        3 => x * x * x,
        4 => {
            let x2 = x * x;
            x2 * x2
        }
        _ => x.powi(k),
    }
}

fn at(p: &Fast, x: &[f64]) -> f64 {
    p.iter()
        .map(|(c, m)| m.iter().fold(*c, |a, &(v, k)| a * pow_small(x[v], k)))
        .sum()
}

// Single-pass Baur-Strassen (1983) value + gradient accumulation in O(|m|)
// per term instead of O(|m|^2) repeated `powi` loops.
fn val_and_slope(p: &Fast, x: &[f64], scale: f64, g: &mut [f64]) -> f64 {
    let mut sum = 0.0;
    for (c, m) in p {
        match m.as_slice() {
            [] => sum += *c,
            &[(v, k)] => {
                let b = pow_small(x[v], k - 1);
                sum += c * b * x[v];
                g[v] += scale * c * (k as f64) * b;
            }
            &[(v0, k0), (v1, k1)] => {
                let b0 = pow_small(x[v0], k0 - 1);
                let p0 = b0 * x[v0];
                let b1 = pow_small(x[v1], k1 - 1);
                let p1 = b1 * x[v1];
                sum += c * p0 * p1;
                g[v0] += scale * c * (k0 as f64) * b0 * p1;
                g[v1] += scale * c * (k1 as f64) * p0 * b1;
            }
            ms => {
                let len = ms.len();
                let mut pref = [1.0f64; 16];
                let mut bases = [1.0f64; 16];
                if len <= 16 {
                    let mut acc = 1.0;
                    for (i, &(v, k)) in ms.iter().enumerate() {
                        pref[i] = acc;
                        let b = pow_small(x[v], k - 1);
                        bases[i] = b;
                        acc *= b * x[v];
                    }
                    sum += c * acc;
                    let mut suf = *c * scale;
                    for i in (0..len).rev() {
                        let (v, k) = ms[i];
                        g[v] += suf * pref[i] * (k as f64) * bases[i];
                        suf *= bases[i] * x[v];
                    }
                } else {
                    let mut pref_v = Vec::with_capacity(len);
                    let mut base_v = Vec::with_capacity(len);
                    let mut acc = 1.0;
                    for &(v, k) in ms {
                        pref_v.push(acc);
                        let b = pow_small(x[v], k - 1);
                        base_v.push(b);
                        acc *= b * x[v];
                    }
                    sum += c * acc;
                    let mut suf = *c * scale;
                    for i in (0..len).rev() {
                        let (v, k) = ms[i];
                        g[v] += suf * pref_v[i] * (k as f64) * base_v[i];
                        suf *= base_v[i] * x[v];
                    }
                }
            }
        }
    }
    sum
}

fn slope(p: &Fast, x: &[f64], scale: f64, g: &mut [f64]) {
    let _ = val_and_slope(p, x, scale, g);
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

/// A fraction in lowest terms.
type Pair = (i128, i128);

fn bits((n, d): Pair) -> u32 {
    256 - n.unsigned_abs().leading_zeros() - d.leading_zeros()
}

fn exact((n, d): Pair) -> Q {
    Q::new(n.into(), d.into())
}

/// The first continued fraction of `x` within the tolerance, or a worse one
/// with more than `most` bits.
fn convergent(x: f64, tolerance: f64, most: u32) -> Pair {
    let eps = tolerance * x.abs().max(1.0);
    let (mut a, mut b, mut c, mut d) = (1i128, 0i128, x.floor() as i128, 1i128);
    let mut r = x - x.floor();
    for _ in 0..40 {
        if (c as f64 / d as f64 - x).abs() <= eps
            || r.abs() < 1e-14
            || d > 1 << 50
            || bits((c, d)) > most
        {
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
    (c, d)
}

pub(super) fn rational(x: f64, tolerance: f64) -> Q {
    exact(convergent(x, tolerance, u32::MAX))
}

/// All fractions with at most 60 above and below, precomputed as
/// `(value, bits, numer, denom)` and sorted by `bits` ascending so `recognize`
/// avoids `i128` float conversions and terminates early once `bits > most`.
static SMALL: LazyLock<Vec<(f64, u32, i8, i8)>> = LazyLock::new(|| {
    let mut out: Vec<(f64, u32, i8, i8)> = (1..=60i128)
        .flat_map(|k| {
            (-60..=60i128)
                .filter(move |m| *m != 0 && m.gcd(&k) == 1)
                .map(move |m| (m as f64 / k as f64, bits((m, k)), m as i8, k as i8))
        })
        .collect();
    out.sort_unstable_by_key(|&(_, b, m, k)| (b, k, m));
    out
});

#[inline]
fn bits_i64(n: i64, d: i64) -> u32 {
    128 - n.unsigned_abs().leading_zeros() - d.leading_zeros()
}

/// Fast native `i64` continued-fraction convergent for small bit bounds (`most <= 24`),
/// eliminating software `i128` float conversions (`__floattidf` / `__fixdfti`).
#[inline]
fn convergent_small(x: f64, tolerance: f64, most: u32) -> Option<(i64, i64, u32)> {
    if !x.is_finite() {
        return None;
    }
    let fl = x.floor();
    // Initial numerator alone must fit within `most - 1` bits (since d = 1 takes 1 bit).
    if most < 2 || fl.abs() >= (1u64 << (most - 1)) as f64 {
        return None;
    }
    let eps = tolerance * x.abs().max(1.0);
    let (mut a, mut b, mut c, mut d) = (1i64, 0i64, fl as i64, 1i64);
    let mut r = x - fl;
    for _ in 0..40 {
        let cur_bits = bits_i64(c, d);
        if cur_bits > most {
            return None;
        }
        if (c as f64 / d as f64 - x).abs() <= eps || r.abs() < 1e-14 {
            return Some((c, d, cur_bits));
        }
        r = 1.0 / r;
        let kf = r.floor();
        r -= kf;
        if kf > (1u64 << most) as f64 {
            return Some((c, d, cur_bits));
        }
        let k = kf as i64;
        let nc = k.checked_mul(c).and_then(|v| v.checked_add(a))?;
        let nd = k.checked_mul(d).and_then(|v| v.checked_add(b))?;
        (a, b, c, d) = (c, d, nc, nd);
    }
    let cur_bits = bits_i64(c, d);
    (cur_bits <= most).then_some((c, d, cur_bits))
}

/// A short number a + b * sqrt(d), rational if possible.
pub(super) fn recognize(x: f64, d: u64, tolerance: f64, left: &mut usize) -> Result<Surd> {
    let q = convergent(x, tolerance, u32::MAX);
    if d == 0 || bits(q) <= 20 {
        return Ok(exact(q).into());
    }
    let r = (d as f64).sqrt();
    let b = convergent(x / r, tolerance, u32::MAX);
    let mut best = if bits(b) < bits(q) {
        (bits(b), (0, 1), b)
    } else {
        (bits(q), q, (0, 1))
    };
    if best.0 > 20 {
        spend(left, SMALL.len() * 16 / FAST)?;
        for &(bf, b_bits, bm, bk) in SMALL.iter() {
            let most = 24.min(best.0 - 1) - 4;
            if b_bits > most {
                break;
            }
            let rem = most - b_bits;
            if let Some((an, ad, a_bits)) = convergent_small(x - bf * r, tolerance, rem) {
                best = (
                    a_bits + b_bits + 4,
                    (i128::from(an), i128::from(ad)),
                    (i128::from(bm), i128::from(bk)),
                );
            }
        }
    }
    Ok(Surd::new(exact(best.1), exact(best.2), d))
}

pub(super) struct Found {
    pub value: f64,
    pub weights: Vec<(usize, f64)>,
    pub shares: Vec<(usize, f64)>,
    pub x: Vec<f64>,
}

pub(super) type Candidate = (Surd, Vec<(usize, Surd)>, Vec<(usize, Surd)>);

impl Found {
    /// Ways to round to exact values: a root to use and a tolerance. The first
    /// ones have no root, then come the roots that the numbers suggest.
    pub fn roundings(&self) -> impl Iterator<Item = (u64, f64)> {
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
        let with = |d| [1e-6, 1e-7, 1e-8, 1e-9].map(|t| (d, t));
        roots.into_iter().flat_map(with)
    }

    /// The value, the weights and the shares, rounded in one of these ways.
    pub fn rounded(&self, (d, t): (u64, f64), left: &mut usize) -> Result<Candidate> {
        let mut list = |w: &[(usize, f64)]| -> Result<Vec<(usize, Surd)>> {
            let mut out = vec![];
            for &(i, w) in w {
                let w = recognize(w, d, t, left)?;
                if !w.is_zero() {
                    out.push((i, w));
                }
            }
            Ok(out)
        };
        let (weights, shares) = (list(&self.weights)?, list(&self.shares)?);
        Ok((recognize(self.value, d, t, left)?, weights, shares))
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
    /// The factors of all terms, and the steps taken since the last payment.
    size: usize,
    steps: Cell<usize>,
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

    fn count(&self, steps: usize) {
        self.steps.set(self.steps.get() + steps);
    }

    fn place_into(&self, z: &[f64], out: &mut [f64]) {
        for ((o, &z), &(l, h)) in out.iter_mut().zip(z).zip(&self.limits) {
            *o = match (l.is_finite(), h.is_finite()) {
                (true, true) => (l + h) / 2.0 + (h - l) / 2.0 * z.sin(),
                (true, false) => l + z * z,
                (false, true) => h - z * z,
                _ => z,
            };
        }
    }

    fn merit_into(
        &self,
        z: &[f64],
        y: &[f64],
        r: f64,
        weight: f64,
        g: &mut [f64],
        x: &mut [f64],
    ) -> f64 {
        self.count(self.size + self.n);
        self.place_into(z, x);
        g.fill(0.0);
        let mut v = 0.0;
        if weight != 0.0 {
            v = weight * val_and_slope(&self.f, x, weight, g);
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

    /// Up to 400 steps, until the slope is as small as `near`.
    fn descend(&self, x: &mut Vec<f64>, y: &[f64], (r, weight): (f64, f64), near: f64) {
        let mut g = vec![0.0; self.n];
        let mut x_buf = vec![0.0; self.n];
        let mut v = self.merit_into(x, y, r, weight, &mut g, &mut x_buf);
        let mut past: std::collections::VecDeque<(Vec<f64>, Vec<f64>, f64)> = Default::default();
        for _ in 0..400 {
            if dot(&g, &g).sqrt() < near * (1.0 + v.abs()) {
                return;
            }
            self.count(4 * self.n * (past.len() + 1));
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
            let mut z = vec![0.0; self.n];
            let w = loop {
                for ((zi, &xi), &di) in z.iter_mut().zip(x.iter()).zip(&d) {
                    *zi = xi + a * di;
                }
                let w = self.merit_into(&z, y, r, weight, &mut h, &mut x_buf);
                if w <= v + 1e-4 * a * down {
                    break w;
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
    fn weights(&self, x: &[f64]) -> Vec<f64> {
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
                return out;
            }
            self.count(self.n * on.len() * on.len());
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
            for (&i, w) in on.iter().zip(w) {
                out[i] = w;
            }
            return out;
        }
    }

    /// Newton on slopes and active rows together. Says whether the point is
    /// good to the last digits, with rows that balance the objective there.
    fn polish(&self, x: &mut [f64], y: &mut [f64]) -> bool {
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
            self.count(k.len().pow(3));
            let d = least(&k, &b, 1e-13);
            let z: Vec<_> = x.iter().zip(&d).map(|(x, d)| x + d).collect();
            let mut w = y.to_vec();
            for (&i, d) in on.iter().zip(&d[n..]) {
                w[i] += d;
            }
            let c = miss(&z, &w);
            let smaller = dot(&c, &c) < dot(&b, &b);
            if !smaller {
                break;
            }
            x.copy_from_slice(&z);
            y.copy_from_slice(&w);
            b = c;
        }
        let mut g = vec![0.0; n];
        slope(&self.f, x, 1.0, &mut g);
        dot(&b[..n], &b[..n]).sqrt() < 1e-7 * (1.0 + dot(&g, &g).sqrt())
            && self.gap(x) < 1e-9
            && y[self.equal..].iter().all(|y| *y > -1e-7)
    }
}

/// The search for good points, start by start.
pub(super) struct Search<'a> {
    s: &'a System,
    q: Numeric,
    /// Where the rows of the names begin, and what each row was divided by.
    first: usize,
    sizes: Vec<f64>,
    seed: u64,
    starts: std::ops::Range<usize>,
    best: f64,
}

impl<'a> Search<'a> {
    pub fn new(s: &'a System) -> Option<Self> {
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
            return None;
        }
        let f = fast(&s.objective);
        let size = rows.iter().chain([&f]).flatten().map(|t| t.1.len() + 1);
        let q = Numeric {
            n,
            size: size.sum(),
            f,
            rows,
            equal: s.equal.len(),
            declared,
            limits,
            in_limits,
            steps: Cell::new(0),
        };
        Some(Self {
            s,
            q,
            first,
            sizes,
            seed: 0x9e37_79b9_7f4a_7c15,
            starts: 0..8,
            best: f64::INFINITY,
        })
    }

    fn random(&mut self) -> f64 {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        (self.seed >> 11) as f64 / (1u64 << 53) as f64
    }

    /// Pay for the steps since the last time.
    fn pay(&self, left: &mut usize) -> Result<()> {
        spend(left, self.q.steps.take() / FAST + 1)
    }

    /// The next point that is better than all before.
    pub fn next(&mut self, left: &mut usize) -> Result<Option<Found>> {
        while let Some(start) = self.starts.next() {
            let found = self.start([1.0, 0.5, 2.0, 1.0][start % 4], left)?;
            self.pay(left)?;
            let Some((v, x)) = found else {
                continue;
            };
            if v < self.best - 1e-9 * (1.0 + v.abs()) {
                self.best = v;
                let found = self.found(v, x);
                self.pay(left)?;
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// Reach the rows from a random point, then weigh the objective against
    /// them. Rough steps are enough far away, and Newton's steps finish.
    fn start(&mut self, wide: f64, left: &mut usize) -> Result<Option<(f64, Vec<f64>)>> {
        let (n, given) = (self.q.n, self.s.given);
        let mut x: Vec<f64> = (0..n)
            .map(|v| {
                let (l, h) = self.q.limits[v];
                match (l.is_finite(), h.is_finite()) {
                    (true, true) => l + (h - l) * self.random(),
                    (true, false) => l + wide * (0.2 + self.random()),
                    (false, true) => h - wide * (0.2 + self.random()),
                    _ => wide * (2.0 * self.random() - 1.0),
                }
            })
            .collect();
        let q = &self.q;
        // Start every named sum at its own value.
        for i in given..n {
            let row = &q.rows[self.first + i - given];
            x[i] = 0.0;
            x[i] = at(row, &x);
        }
        let mut y = vec![0.0; q.rows.len()];
        let mut z = q.unplace(&x);
        q.descend(&mut z, &y, (1.0, 0.0), 1e-3);
        x = q.place(&z);
        let mut g = vec![0.0; n];
        slope(&q.f, &x, 1.0, &mut g);
        let weight = 1.0 / dot(&g, &g).sqrt().clamp(1.0, 1e12);
        let (mut r, mut near) = (10.0, 1e-2);
        let (mut before, mut least, mut stalled) = (f64::INFINITY, f64::INFINITY, 0);
        for _ in 0..40 {
            self.pay(left)?;
            q.descend(&mut z, &y, (r, weight), near);
            x = q.place(&z);
            let gap = q.gap(&x);
            if !gap.is_finite() {
                return Ok(None);
            }
            for (i, row) in q.rows.iter().enumerate().filter(|r| !q.in_limits[r.0]) {
                y[i] -= r * at(row, &x);
                if i >= q.equal {
                    y[i] = y[i].max(0.0);
                }
            }
            stalled = if gap < 0.9 * least { 0 } else { stalled + 1 };
            least = least.min(gap);
            if stalled > 9 && gap > 1e-4 {
                return Ok(None);
            }
            let closer = gap < before / 4.0;
            if gap < 1e-9 || gap < 1e-5 && closer {
                let mut x = x.clone();
                let mut y: Vec<f64> = y.iter().map(|y| y / weight).collect();
                if q.polish(&mut x, &mut y) {
                    return Ok(Some((at(&q.f, &x), x)));
                }
            }
            if gap < 1e-9 {
                break;
            }
            if closer {
                near = near.min(gap * 0.1);
            } else {
                r = (r * 4.0).min(1e8);
                near *= 0.1;
            }
            near = near.max(1e-10);
            before = gap;
        }
        // Rows can fail to balance at the best point, for example where they
        // only touch. The point itself may still be good.
        if q.gap(&x) < 1e-4 {
            y.iter_mut().for_each(|y| *y /= weight);
            q.polish(&mut x, &mut y);
        }
        Ok((q.gap(&x) < 1e-6).then(|| (at(&q.f, &x), x)))
    }

    fn found(&self, value: f64, x: Vec<f64>) -> Found {
        let (q, n) = (&self.q, self.q.n);
        let w = q.weights(&x);
        // Rows inside one piece may be used freely there, so they need no weight.
        let parts = self.s.parts();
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
            .map(|(i, w)| (i, w / self.sizes[i]))
            .collect();
        Found {
            value,
            weights,
            shares,
            x,
        }
    }
}
