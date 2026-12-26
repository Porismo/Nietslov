//! Semidefinite programs in floating point, by a primal-dual interior point
//! method. Nothing here is trusted: a result only proposes exact numbers.
use super::spend;
use crate::Result;

pub(super) type Matrix = Vec<f64>;
/// An entry (i, j) with i <= j. Off the diagonal it stands for both halves.
pub(super) type Entry = (usize, usize, f64);

/// Minimise cost * X where row r * X is `right[r]` and every block of X is
/// positive semidefinite. A row lists its entries by block.
pub(super) struct Program {
    pub sizes: Vec<usize>,
    pub rows: Vec<Vec<(usize, Vec<Entry>)>>,
    pub right: Vec<f64>,
    pub cost: Vec<(usize, Vec<Entry>)>,
}

pub(super) struct Outcome {
    pub x: Vec<Matrix>,
    pub y: Vec<f64>,
    pub z: Vec<Matrix>,
    pub primal: f64,
    pub dual: f64,
    /// How far X misses the rows, Z its equation, and both values each other.
    pub miss: f64,
    pub slack: f64,
    pub gap: f64,
}

pub(super) enum Aim {
    Least,
    /// Any point that keeps away from the boundary.
    Centre,
}

// Eight sums at a time let the compiler use vector instructions.
fn dot(a: &[f64], b: &[f64]) -> f64 {
    let mut sum = [0.0; 8];
    let (x, y) = (a.chunks_exact(8), b.chunks_exact(8));
    let tail: f64 = x
        .remainder()
        .iter()
        .zip(y.remainder())
        .map(|(p, q)| p * q)
        .sum();
    for (p, q) in x.zip(y) {
        for k in 0..8 {
            sum[k] += p[k] * q[k];
        }
    }
    sum.iter().sum::<f64>() + tail
}

fn axpy(out: &mut [f64], c: f64, x: &[f64]) {
    for (o, v) in out.iter_mut().zip(x) {
        *o += c * v;
    }
}

pub(super) fn cholesky(a: &[f64], n: usize) -> Option<Matrix> {
    let mut l = vec![0.0; n * n];
    for i in 0..n {
        let (head, row) = l.split_at_mut(i * n);
        for j in 0..=i {
            let s = a[i * n + j];
            if i == j {
                let s = s - dot(&row[..i], &row[..i]);
                if s.is_nan() || s <= 0.0 {
                    return None;
                }
                row[i] = s.sqrt();
            } else {
                let other = &head[j * n..j * n + n];
                row[j] = (s - dot(&row[..j], &other[..j])) / other[j];
            }
        }
    }
    Some(l)
}

fn inverse(l: &[f64], n: usize) -> Matrix {
    // Rows of the inverse of the triangular factor, then their products.
    let mut low = vec![0.0; n * n];
    for i in 0..n {
        let (head, row) = low.split_at_mut(i * n);
        for k in 0..i {
            axpy(&mut row[..=k], -l[i * n + k], &head[k * n..=k * n + k]);
        }
        row[i] = 1.0;
        let d = l[i * n + i].recip();
        row[..=i].iter_mut().for_each(|v| *v *= d);
    }
    let mut out = vec![0.0; n * n];
    for k in 0..n {
        let row = &low[k * n..=k * n + k];
        for i in 0..=k {
            axpy(&mut out[i * n..=i * n + k], row[i], row);
        }
    }
    out
}

fn multiply(a: &[f64], b: &[f64], n: usize) -> Matrix {
    let mut c = vec![0.0; n * n];
    for i in 0..n {
        for k in 0..n {
            let v = a[i * n + k];
            if v != 0.0 {
                axpy(&mut c[i * n..i * n + n], v, &b[k * n..k * n + n]);
            }
        }
    }
    c
}

fn symmetric(a: &mut [f64], n: usize) {
    for i in 0..n {
        for j in 0..i {
            let v = 0.5 * (a[i * n + j] + a[j * n + i]);
            a[i * n + j] = v;
            a[j * n + i] = v;
        }
    }
}

fn inner(row: &[(usize, Vec<Entry>)], x: &[Matrix], sizes: &[usize]) -> f64 {
    let mut s = 0.0;
    for (b, entries) in row {
        let (n, x) = (sizes[*b], &x[*b]);
        for &(i, j, v) in entries {
            s += if i == j {
                v * x[i * n + i]
            } else {
                v * (x[i * n + j] + x[j * n + i])
            };
        }
    }
    s
}

fn norm(row: &[(usize, Vec<Entry>)]) -> f64 {
    let square = |e: &Entry| e.2 * e.2 * if e.0 == e.1 { 1.0 } else { 2.0 };
    row.iter()
        .flat_map(|r| &r.1)
        .map(square)
        .sum::<f64>()
        .sqrt()
}

fn largest<'a>(x: impl IntoIterator<Item = &'a f64>) -> f64 {
    x.into_iter().fold(0.0, |a, v| a.max(v.abs()))
}

/// The longest step, up to one, that keeps every block positive.
fn reach(x: &[Matrix], d: &[Matrix], sizes: &[usize]) -> f64 {
    let inside = |a: f64| {
        x.iter().zip(d).zip(sizes).all(|((x, d), &n)| {
            let t: Matrix = x.iter().zip(d).map(|(p, q)| p + a * q).collect();
            cholesky(&t, n).is_some()
        })
    };
    if inside(1.0) {
        return 1.0;
    }
    let (mut low, mut high) = (0.0, 1.0);
    for _ in 0..14 {
        let middle = 0.5 * (low + high);
        if inside(middle) {
            low = middle;
        } else {
            high = middle;
        }
    }
    if low == 0.0 {
        let mut a = 1e-4;
        for _ in 0..20 {
            if inside(a) {
                return a;
            }
            a *= 0.2;
        }
    }
    low
}

/// A factor of a semidefinite matrix. Dependent rows are skipped.
struct Factor {
    m: usize,
    full: Matrix,
    low: Matrix,
    dead: Vec<bool>,
}

impl Factor {
    fn new(mut full: Matrix, m: usize) -> Self {
        let top = (0..m).map(|i| full[i * m + i]).fold(0.0, f64::max);
        for i in 0..m {
            full[i * m + i] += 1e-15 * top + 1e-14 * full[i * m + i];
        }
        let mut low = vec![0.0; m * m];
        let mut dead = vec![false; m];
        for i in 0..m {
            let (head, tail) = low.split_at_mut(i * m);
            let row = &mut tail[..m];
            for j in 0..i {
                if !dead[j] {
                    let other = &head[j * m..=j * m + j];
                    row[j] = (full[i * m + j] - dot(&row[..j], &other[..j])) / other[j];
                }
            }
            let s = full[i * m + i] - dot(&row[..i], &row[..i]);
            if s > 1e-13 * full[i * m + i] {
                row[i] = s.sqrt();
            } else {
                dead[i] = true;
                row[..i].fill(0.0);
                row[i] = 1.0;
            }
        }
        Self { m, full, low, dead }
    }
    fn once(&self, right: &[f64]) -> Vec<f64> {
        let m = self.m;
        let mut t = right.to_vec();
        for i in 0..m {
            t[i] = if self.dead[i] {
                0.0
            } else {
                (t[i] - dot(&self.low[i * m..i * m + i], &t[..i])) / self.low[i * m + i]
            };
        }
        for i in (0..m).rev() {
            t[i] = if self.dead[i] {
                0.0
            } else {
                t[i] / self.low[i * m + i]
            };
            let v = t[i];
            axpy(&mut t[..i], -v, &self.low[i * m..i * m + i]);
        }
        t
    }
    fn solve(&self, right: &[f64]) -> Vec<f64> {
        let m = self.m;
        let mut t = self.once(right);
        for _ in 0..2 {
            let rest: Vec<_> = (0..m)
                .map(|i| right[i] - dot(&self.full[i * m..i * m + m], &t))
                .collect();
            axpy(&mut t, 1.0, &self.once(&rest));
        }
        t
    }
}

impl Program {
    fn adjoint(&self, y: &[f64]) -> Vec<Matrix> {
        let mut out: Vec<_> = self.sizes.iter().map(|n| vec![0.0; n * n]).collect();
        for (row, &w) in self.rows.iter().zip(y) {
            for (b, entries) in row {
                let n = self.sizes[*b];
                for &(i, j, v) in entries {
                    out[*b][i * n + j] += w * v;
                    if i != j {
                        out[*b][j * n + i] += w * v;
                    }
                }
            }
        }
        out
    }

    fn costs(&self) -> Vec<Matrix> {
        let mut out: Vec<_> = self.sizes.iter().map(|n| vec![0.0; n * n]).collect();
        for (b, entries) in &self.cost {
            let n = self.sizes[*b];
            for &(i, j, v) in entries {
                out[*b][i * n + j] += v;
                if i != j {
                    out[*b][j * n + i] += v;
                }
            }
        }
        out
    }

    fn apply(&self, x: &[Matrix]) -> Vec<f64> {
        self.rows.iter().map(|r| inner(r, x, &self.sizes)).collect()
    }

    // Entry (r, s) is row r * X * row s * inverse of Z.
    fn schur(&self, x: &[Matrix], inv: &[Matrix]) -> Matrix {
        let m = self.rows.len();
        let mut out = vec![0.0; m * m];
        let mut users = vec![vec![]; self.sizes.len()];
        for (r, row) in self.rows.iter().enumerate() {
            for (at, (b, _)) in row.iter().enumerate() {
                users[*b].push((r, at));
            }
        }
        for (b, users) in users.iter().enumerate() {
            let n = self.sizes[b];
            let (x, inv) = (&x[b], &inv[b]);
            for (k, &(s, at)) in users.iter().enumerate() {
                let entries = &self.rows[s][at].1;
                let mut u = vec![0.0; n * n];
                if 2 * entries.len() <= n {
                    let mut add = |p: usize, q: usize, v: f64| {
                        for i in 0..n {
                            let t = v * x[i * n + p];
                            axpy(&mut u[i * n..i * n + n], t, &inv[q * n..q * n + n]);
                        }
                    };
                    for &(p, q, v) in entries {
                        add(p, q, v);
                        if p != q {
                            add(q, p, v);
                        }
                    }
                } else {
                    let mut t = vec![0.0; n * n];
                    for &(p, q, v) in entries {
                        axpy(&mut t[p * n..p * n + n], v, &inv[q * n..q * n + n]);
                        if p != q {
                            axpy(&mut t[q * n..q * n + n], v, &inv[p * n..p * n + n]);
                        }
                    }
                    u = multiply(x, &t, n);
                }
                for &(r, at) in &users[k..] {
                    let mut sum = 0.0;
                    for &(i, j, v) in &self.rows[r][at].1 {
                        sum += if i == j {
                            v * u[i * n + i]
                        } else {
                            v * (u[i * n + j] + u[j * n + i])
                        };
                    }
                    out[r * m + s] += sum;
                }
            }
        }
        for r in 0..m {
            for s in 0..r {
                out[s * m + r] = out[r * m + s];
            }
        }
        out
    }

    /// Small steps of one iteration, in thousands.
    pub fn effort(&self) -> usize {
        let m = self.rows.len();
        let entries: usize = self.rows.iter().flatten().map(|r| r.1.len()).sum();
        let blocks: usize = self.sizes.iter().map(|n| n * n * n * 16).sum();
        let largest = self.sizes.iter().max().copied().unwrap_or(0);
        (m * m * m / 3 + m * entries + entries * largest * largest + blocks) / 1024 + 1
    }

    pub fn solve(
        &self,
        aim: Aim,
        tolerance: f64,
        rounds: usize,
        left: &mut usize,
    ) -> Result<Outcome> {
        let centre = matches!(aim, Aim::Centre);
        let (m, sizes) = (self.rows.len(), &self.sizes);
        let total = sizes.iter().sum::<usize>() as f64;
        let effort = self.effort();
        let (mut big, mut high) = (total.sqrt().max(10.0), total.sqrt().max(10.0));
        high = high.max(norm(&self.cost));
        for (row, b) in self.rows.iter().zip(&self.right) {
            let k = norm(row);
            big = big.max(total.sqrt() * (1.0 + b.abs()) / (1.0 + k));
            high = high.max(k);
        }
        let identity = |a: f64| -> Vec<Matrix> {
            let one = |&n: &usize| (0..n * n).map(move |i| if i % (n + 1) == 0 { a } else { 0.0 });
            sizes.iter().map(|n| one(n).collect()).collect()
        };
        let (mut x, mut y, mut z) = (identity(big), vec![0.0; m], identity(high));
        let cost = self.costs();
        let (right, scale) = (1.0 + largest(&self.right), 1.0 + norm(&self.cost));
        let mut best: Option<(f64, Outcome)> = None;
        let mut settled = 0;
        for _ in 0..rounds {
            spend(left, effort)?;
            let factors: Option<Vec<_>> =
                z.iter().zip(sizes).map(|(z, &n)| cholesky(z, n)).collect();
            let Some(factors) = factors else { break };
            let inv: Vec<_> = factors
                .iter()
                .zip(sizes)
                .map(|(l, &n)| inverse(l, n))
                .collect();
            let rest: Vec<_> = (self.right.iter().zip(self.apply(&x)))
                .map(|(b, a)| b - a)
                .collect();
            let back = self.adjoint(&y);
            let open: Vec<Matrix> = (0..sizes.len())
                .map(|b| {
                    let parts = cost[b].iter().zip(&z[b]).zip(&back[b]);
                    parts.map(|((c, z), a)| c - z - a).collect()
                })
                .collect();
            let mean = x.iter().zip(&z).map(|(a, b)| dot(a, b)).sum::<f64>() / total;
            // The value of X as if it met the rows exactly.
            let dual = dot(&self.right, &y);
            let primal = inner(&self.cost, &x, sizes) + dot(&rest, &y);
            let miss = largest(&rest) / right;
            let slack = largest(open.iter().flatten()) / scale;
            let gap = (primal - dual).abs() / (1.0 + primal.abs() + dual.abs());
            let score = if centre {
                miss
            } else {
                miss.max(slack).max(gap)
            };
            if !score.is_finite() {
                break;
            }
            if centre || best.as_ref().is_none_or(|b| score < b.0) {
                let now = Outcome {
                    x: x.clone(),
                    y: y.clone(),
                    z: z.clone(),
                    primal,
                    dual,
                    miss,
                    slack,
                    gap,
                };
                best = Some((score, now));
            }
            if centre {
                if miss < tolerance && slack < 1e-6 {
                    settled += 1;
                    if settled > 4 {
                        break;
                    }
                }
            } else if score < tolerance {
                break;
            }
            let factor = Factor::new(self.schur(&x, &inv), m);
            let around = |d: &[Matrix], e: &[Matrix]| -> Vec<Matrix> {
                let parts = d.iter().zip(e).zip(&inv).zip(sizes);
                parts
                    .map(|(((d, e), inv), &n)| multiply(&multiply(d, e, n), inv, n))
                    .collect()
            };
            let ahead = self.apply(&around(&x, &open));
            let traces = self.apply(&inv);
            let direction = |target: f64, second: Option<(&[Matrix], &[Matrix])>| {
                let extra = second.map(|(dx, dz)| around(dx, dz));
                let mut right: Vec<f64> = (0..m)
                    .map(|k| self.right[k] - target * traces[k] + ahead[k])
                    .collect();
                if let Some(e) = &extra {
                    axpy(&mut right, 1.0, &self.apply(e));
                }
                let dy = factor.solve(&right);
                let mut dz = open.clone();
                for (d, a) in dz.iter_mut().zip(self.adjoint(&dy)) {
                    axpy(d, -1.0, &a);
                }
                let mut dx = around(&x, &dz);
                for (b, d) in dx.iter_mut().enumerate() {
                    for i in 0..d.len() {
                        d[i] = target * inv[b][i] - x[b][i] - d[i];
                        if let Some(e) = &extra {
                            d[i] -= e[b][i];
                        }
                    }
                    symmetric(d, sizes[b]);
                }
                (dx, dy, dz)
            };
            let (dx, dy, dz) = if centre && settled > 0 {
                direction(mean, None)
            } else {
                let (ax, _, az) = direction(0.0, None);
                let (p, d) = (reach(&x, &ax, sizes), reach(&z, &az, sizes));
                let mut after = 0.0;
                for b in 0..sizes.len() {
                    for i in 0..x[b].len() {
                        after += (x[b][i] + p * ax[b][i]) * (z[b][i] + d * az[b][i]);
                    }
                }
                let ratio = (after / total / mean).max(0.0);
                let mut pull = ratio * ratio * ratio;
                if p.min(d) < 0.2 {
                    pull = pull.max(0.3);
                }
                pull = pull.clamp(if centre { 0.1 } else { 1e-6 }, 1.0);
                direction(pull * mean, Some((&ax, &az)))
            };
            let near = |a: f64| if a >= 1.0 { 1.0 } else { 0.95 * a };
            let (p, d) = (near(reach(&x, &dx, sizes)), near(reach(&z, &dz, sizes)));
            for b in 0..sizes.len() {
                axpy(&mut x[b], p, &dx[b]);
                axpy(&mut z[b], d, &dz[b]);
            }
            axpy(&mut y, d, &dy);
            if p < 1e-9 && d < 1e-9
                || largest(x.iter().flatten()) > 1e13
                || largest(z.iter().flatten()) > 1e13
            {
                break;
            }
        }
        best.map(|b| b.1)
            .ok_or_else(|| "no numerical result".into())
    }
}

impl Program {
    /// The matrices of y with more digits, where their ranks are known and
    /// `right` * y has this value. Gives a basis of the range of each.
    pub fn sharpen(
        &self,
        y: &[f64],
        ranks: &[usize],
        value: f64,
        left: &mut usize,
    ) -> Result<Option<Vec<Vec<Vec<f64>>>>> {
        let (m, sizes, cost) = (self.rows.len(), &self.sizes, self.costs());
        let count = |b: usize| (sizes[b] - ranks[b]) * (sizes[b] - ranks[b] + 1) / 2;
        let all = 1 + (0..sizes.len()).map(count).sum::<usize>();
        let entries = |(b, list): &(usize, Vec<Entry>)| list.len() * count(*b);
        let effort = self.rows.iter().flatten().map(entries).sum::<usize>() + all * m * all.min(m);
        let unit = norm(&[(0, self.right.iter().map(|v| (0, 0, *v)).collect())]).max(1e-300);
        let mut y = y.to_vec();
        let mut best: Option<(f64, Vec<Vec<Vec<f64>>>)> = None;
        for _ in 0..10 {
            spend(left, effort / 1024 + 1)?;
            let back = self.adjoint(&y);
            let matrix =
                |b: usize| -> Matrix { cost[b].iter().zip(&back[b]).map(|(c, a)| c - a).collect() };
            let list: Vec<_> = (0..sizes.len())
                .map(|b| spectrum(&matrix(b), sizes[b]))
                .collect();
            let top = list
                .iter()
                .flatten()
                .map(|v| v.0.abs())
                .fold(1e-300, f64::max);
            // The eigenvalues that have to vanish, and the value.
            let mut open = vec![(value - dot(&self.right, &y)) / unit];
            let mut table = vec![self.right.iter().map(|v| v / unit).collect::<Vec<f64>>()];
            let mut miss = open[0].abs() / top;
            for (b, own) in list.iter().enumerate() {
                let low = &own[..sizes[b] - ranks[b]];
                miss = low.iter().fold(miss, |a, v| a.max(v.0.abs() / top));
                let first = table.len();
                for (q, v) in low.iter().enumerate() {
                    open.extend((0..=q).map(|p| if p == q { v.0 } else { 0.0 }));
                    table.extend((0..=q).map(|_| vec![0.0; m]));
                }
                for (r, row) in self.rows.iter().enumerate() {
                    for (i, j, v) in row
                        .iter()
                        .filter(|x| x.0 == b)
                        .flat_map(|x| x.1.iter().copied())
                    {
                        let mut at = first;
                        for (q, (_, second)) in low.iter().enumerate() {
                            for (_, one) in &low[..=q] {
                                let both = one[i] * second[j]
                                    + if i == j { 0.0 } else { one[j] * second[i] };
                                table[at][r] += v * both;
                                at += 1;
                            }
                        }
                    }
                }
            }
            if best
                .as_ref()
                .is_some_and(|b| miss.is_nan() || miss > 0.5 * b.0)
            {
                break;
            }
            let range = |(own, r): (Vec<(f64, Vec<f64>)>, &usize)| {
                own.into_iter().rev().take(*r).map(|x| x.1).collect()
            };
            best = Some((miss, list.into_iter().zip(ranks).map(range).collect()));
            if miss < 1e-15 {
                break;
            }
            // The shortest step that makes them vanish to first order.
            let step = if all <= m {
                let square = |i: usize| table.iter().map(|b| dot(&table[i], b)).collect::<Vec<_>>();
                let w = Factor::new((0..all).flat_map(square).collect(), all).solve(&open);
                let mut step = vec![0.0; m];
                table
                    .iter()
                    .zip(w)
                    .for_each(|(row, w)| axpy(&mut step, w, row));
                step
            } else {
                let mut square = vec![0.0; m * m];
                let mut right = vec![0.0; m];
                for (row, e) in table.iter().zip(&open) {
                    axpy(&mut right, *e, row);
                    (0..m)
                        .filter(|i| row[*i] != 0.0)
                        .for_each(|i| axpy(&mut square[i * m..i * m + m], row[i], row));
                }
                Factor::new(square, m).solve(&right)
            };
            axpy(&mut y, 1.0, &step);
        }
        Ok(best.filter(|b| b.0 < 1e-11).map(|b| b.1))
    }
}

/// Ascending eigenvalues and their vectors, by rotations.
pub(super) fn spectrum(a: &[f64], n: usize) -> Vec<(f64, Vec<f64>)> {
    let mut a = a.to_vec();
    let mut v: Vec<Vec<f64>> = (0..n)
        .map(|i| (0..n).map(|j| f64::from(i == j)).collect())
        .collect();
    for _ in 0..60 {
        let all = dot(&a, &a);
        let on: f64 = (0..n).map(|i| a[i * n + i] * a[i * n + i]).sum();
        if all - on <= 1e-28 * all {
            break;
        }
        for p in 0..n {
            for q in p + 1..n {
                let pivot = a[p * n + q];
                if pivot == 0.0 {
                    continue;
                }
                let turn = (a[q * n + q] - a[p * n + p]) / (2.0 * pivot);
                let sign = if turn < 0.0 { -1.0 } else { 1.0 };
                let t = sign / (turn.abs() + (turn * turn + 1.0).sqrt());
                let c = 1.0 / (t * t + 1.0).sqrt();
                let s = t * c;
                for k in 0..n {
                    let (x, y) = (a[k * n + p], a[k * n + q]);
                    a[k * n + p] = c * x - s * y;
                    a[k * n + q] = s * x + c * y;
                }
                for k in 0..n {
                    let (x, y) = (a[p * n + k], a[q * n + k]);
                    a[p * n + k] = c * x - s * y;
                    a[q * n + k] = s * x + c * y;
                }
                for k in 0..n {
                    let (x, y) = (v[p][k], v[q][k]);
                    v[p][k] = c * x - s * y;
                    v[q][k] = s * x + c * y;
                }
            }
        }
    }
    let mut out: Vec<_> = (0..n)
        .map(|i| (a[i * n + i], std::mem::take(&mut v[i])))
        .collect();
    out.sort_by(|x, y| x.0.total_cmp(&y.0));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn least_trace() {
        // Least x + y with x * y >= 1 is 2.
        let p = Program {
            sizes: vec![2],
            rows: vec![vec![(0, vec![(0, 1, 0.5)])]],
            right: vec![1.0],
            cost: vec![(0, vec![(0, 0, 1.0), (1, 1, 1.0)])],
        };
        let o = p.solve(Aim::Least, 1e-9, 60, &mut 1_000_000).unwrap();
        assert!((o.primal - 2.0).abs() < 1e-7 && (o.dual - 2.0).abs() < 1e-7);
        let e = spectrum(&o.x[0], 2);
        assert!(e[0].0.abs() < 1e-7 && (e[1].0 - 2.0).abs() < 1e-7);
    }
}
