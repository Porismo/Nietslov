//! Semidefinite programs in floating point, by a primal-dual interior point
//! method. Nothing here is trusted: a result only proposes exact numbers.
use super::{scalar::Scalars, spend};
use crate::Result;
use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// The numbers that a program is solved in.
pub(super) trait Real:
    Copy
    + PartialOrd
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Div<Output = Self>
    + Neg<Output = Self>
{
    /// More than the size of a rounding error.
    const UNIT: f64;
    /// The work of a small step.
    const PRICE: usize;
    /// Twice the digits that a vector may show at best.
    const READ: i32;
    fn of(v: f64) -> Self;
    fn float(self) -> f64;
    fn sqrt(self) -> Self;
    fn dot(a: &[Self], b: &[Self]) -> Self;
    fn number<S: Scalars>(scalars: &S, a: &S::N) -> Self;
    /// A short exact number that is hardly there by chance.
    fn near<S: Scalars>(
        self,
        scalars: &S,
        tolerance: f64,
        left: &mut usize,
    ) -> Result<Option<S::N>>;
}

pub(super) type Matrix<T = f64> = Vec<T>;
/// An entry (i, j) with i <= j. Off the diagonal it stands for both halves.
pub(super) type Entry<T = f64> = (usize, usize, T);

/// Minimise cost * X where row r * X is `right[r]` and every block of X is
/// positive semidefinite. A row lists its entries by block.
pub(super) struct Program<T = f64> {
    pub sizes: Vec<usize>,
    pub rows: Vec<Vec<(usize, Vec<Entry<T>>)>>,
    pub right: Vec<T>,
    pub cost: Vec<(usize, Vec<Entry<T>>)>,
}

pub(super) struct Outcome<T = f64> {
    pub x: Vec<Matrix<T>>,
    pub y: Vec<T>,
    pub z: Vec<Matrix<T>>,
    pub primal: f64,
    /// How far X misses the rows, Z its equation, and both values each other.
    pub miss: f64,
    pub slack: f64,
    pub gap: f64,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Aim {
    Least,
    /// Any point that keeps away from the boundary.
    Centre,
    /// The least value, unless it is clearly on one side of one.
    Below,
}

impl Real for f64 {
    const UNIT: f64 = 1e-15;
    const PRICE: usize = 1;
    const READ: i32 = 24;
    fn of(v: f64) -> f64 {
        v
    }
    fn float(self) -> f64 {
        self
    }
    fn sqrt(self) -> f64 {
        f64::sqrt(self)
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
    fn number<S: Scalars>(scalars: &S, a: &S::N) -> f64 {
        scalars.float(a)
    }
    fn near<S: Scalars>(
        self,
        scalars: &S,
        tolerance: f64,
        left: &mut usize,
    ) -> Result<Option<S::N>> {
        scalars.near(self, tolerance, left)
    }
}

fn axpy<T: Real>(out: &mut [T], c: T, x: &[T]) {
    for (o, v) in out.iter_mut().zip(x) {
        *o = *o + c * *v;
    }
}

fn cholesky_into<T: Real>(a: &[T], n: usize, l: &mut [T], by: &mut [T]) -> bool {
    let zero = T::of(0.0);
    for i in 0..n {
        let (head, row) = l.split_at_mut(i * n);
        for j in 0..=i {
            let s = a[i * n + j];
            if i == j {
                let s = s - T::dot(&row[..i], &row[..i]);
                if s.partial_cmp(&zero) != Some(Ordering::Greater) {
                    return false;
                }
                row[i] = s.sqrt();
                by[i] = T::of(1.0) / row[i];
            } else {
                let other = &head[j * n..j * n + n];
                row[j] = (s - T::dot(&row[..j], &other[..j])) * by[j];
            }
        }
    }
    true
}

pub(super) fn cholesky<T: Real>(a: &[T], n: usize) -> Option<Matrix<T>> {
    let zero = T::of(0.0);
    let mut l = vec![zero; n * n];
    // Dividing by the diagonal is slow, so it is done once.
    let mut by = vec![zero; n];
    cholesky_into(a, n, &mut l, &mut by).then_some(l)
}

fn inverse_into<T: Real>(l: &[T], n: usize, low: &mut [T], out: &mut [T]) {
    // Rows of the inverse of the triangular factor, then their products.
    let (zero, one) = (T::of(0.0), T::of(1.0));
    let nn = n * n;
    low[..nn].fill(zero);
    out[..nn].fill(zero);
    for i in 0..n {
        let (head, row) = low[..nn].split_at_mut(i * n);
        for k in 0..i {
            axpy(&mut row[..=k], -l[i * n + k], &head[k * n..=k * n + k]);
        }
        row[i] = one;
        let d = one / l[i * n + i];
        row[..=i].iter_mut().for_each(|v| *v = *v * d);
    }
    for k in 0..n {
        let row = &low[k * n..=k * n + k];
        for i in 0..=k {
            axpy(&mut out[i * n..=i * n + k], row[i], row);
        }
    }
}

fn multiply_into<T: Real>(a: &[T], b: &[T], n: usize, c: &mut [T]) {
    let zero = T::of(0.0);
    c[..n * n].fill(zero);
    for i in 0..n {
        for k in 0..n {
            let v = a[i * n + k];
            if v != zero {
                axpy(&mut c[i * n..i * n + n], v, &b[k * n..k * n + n]);
            }
        }
    }
}

fn around_into<T: Real>(
    d: &[Matrix<T>],
    e: &[Matrix<T>],
    inv: &[Matrix<T>],
    sizes: &[usize],
    tmp: &mut [T],
    out: &mut [Matrix<T>],
) {
    for b in 0..sizes.len() {
        let n = sizes[b];
        multiply_into(&d[b], &e[b], n, tmp);
        multiply_into(tmp, &inv[b], n, &mut out[b]);
    }
}

fn symmetric<T: Real>(a: &mut [T], n: usize) {
    for i in 0..n {
        for j in 0..i {
            let v = T::of(0.5) * (a[i * n + j] + a[j * n + i]);
            a[i * n + j] = v;
            a[j * n + i] = v;
        }
    }
}

fn inner<T: Real>(row: &[(usize, Vec<Entry<T>>)], x: &[Matrix<T>], sizes: &[usize]) -> T {
    let mut s = T::of(0.0);
    for (b, entries) in row {
        let (n, x) = (sizes[*b], &x[*b]);
        for &(i, j, v) in entries {
            s = s + if i == j {
                v * x[i * n + i]
            } else {
                v * (x[i * n + j] + x[j * n + i])
            };
        }
    }
    s
}

fn norm<T: Real>(row: &[(usize, Vec<Entry<T>>)]) -> f64 {
    let square = |e: &Entry<T>| e.2.float().powi(2) * if e.0 == e.1 { 1.0 } else { 2.0 };
    row.iter()
        .flat_map(|r| &r.1)
        .map(square)
        .sum::<f64>()
        .sqrt()
}

fn largest<'a, T: Real + 'a>(x: impl IntoIterator<Item = &'a T>) -> f64 {
    x.into_iter().fold(0.0, |a, v| a.max(v.float().abs()))
}

/// How often to halve the range of the longest step. A step stops short of
/// the edge anyway, so a rough length is enough.
const LOOKS: u32 = 6;

/// Reusable scratch buffers for zero-allocation line-search and Schur assembly.
struct Scratch<T> {
    t: Vec<T>,
    l: Vec<T>,
    by: Vec<T>,
    u: Vec<T>,
}

impl<T: Real> Scratch<T> {
    fn new(max_n: usize) -> Self {
        let zero = T::of(0.0);
        Self {
            t: vec![zero; max_n * max_n],
            l: vec![zero; max_n * max_n],
            by: vec![zero; max_n],
            u: vec![zero; max_n * max_n],
        }
    }
}

/// The longest step, up to one, that keeps every block positive.
fn reach<T: Real>(
    x: &[Matrix<T>],
    d: &[Matrix<T>],
    sizes: &[usize],
    scratch: &mut Scratch<T>,
) -> f64 {
    let mut inside = |a: f64| {
        let a = T::of(a);
        x.iter().zip(d).zip(sizes).all(|((x, d), &n)| {
            let nn = n * n;
            let t = &mut scratch.t[..nn];
            for ((dst, p), q) in t.iter_mut().zip(x).zip(d) {
                *dst = *p + a * *q;
            }
            cholesky_into(t, n, &mut scratch.l[..nn], &mut scratch.by[..n])
        })
    };
    if inside(1.0) {
        return 1.0;
    }
    let (mut low, mut high) = (0.0, 1.0);
    for _ in 0..LOOKS {
        let middle = 0.5 * (low + high);
        if inside(middle) {
            low = middle;
        } else {
            high = middle;
        }
    }
    if low == 0.0 {
        let mut a = 0.5 * high;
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
struct Factor<T> {
    m: usize,
    full: Matrix<T>,
    low: Matrix<T>,
    /// One divided by the diagonal, or nothing for a dependent row.
    by: Vec<Option<T>>,
}

impl<T: Real> Factor<T> {
    fn new(mut full: Matrix<T>, m: usize) -> Self {
        let zero = T::of(0.0);
        let top = (0..m)
            .map(|i| full[i * m + i])
            .fold(zero, |a, v| if v > a { v } else { a });
        let (unit, own) = (T::of(T::UNIT) * top, T::of(10.0 * T::UNIT));
        for i in 0..m {
            full[i * m + i] = full[i * m + i] + unit + own * full[i * m + i];
        }
        let mut low = vec![zero; m * m];
        let mut by: Vec<Option<T>> = vec![None; m];
        for i in 0..m {
            let (head, tail) = low.split_at_mut(i * m);
            let row = &mut tail[..m];
            for j in 0..i {
                if let Some(by) = by[j] {
                    let other = &head[j * m..=j * m + j];
                    row[j] = (full[i * m + j] - T::dot(&row[..j], &other[..j])) * by;
                }
            }
            let s = full[i * m + i] - T::dot(&row[..i], &row[..i]);
            if s > T::of(100.0 * T::UNIT) * full[i * m + i] {
                row[i] = s.sqrt();
                by[i] = Some(T::of(1.0) / row[i]);
            } else {
                row[..i].fill(zero);
                row[i] = T::of(1.0);
            }
        }
        Self { m, full, low, by }
    }
    fn once(&self, right: &[T]) -> Vec<T> {
        let (m, zero) = (self.m, T::of(0.0));
        let mut t = right.to_vec();
        for i in 0..m {
            let row = &self.low[i * m..i * m + i];
            t[i] = self.by[i].map_or(zero, |by| (t[i] - T::dot(row, &t[..i])) * by);
        }
        for i in (0..m).rev() {
            t[i] = self.by[i].map_or(zero, |by| t[i] * by);
            let v = t[i];
            axpy(&mut t[..i], -v, &self.low[i * m..i * m + i]);
        }
        t
    }
    fn solve(&self, right: &[T]) -> Vec<T> {
        let m = self.m;
        let mut t = self.once(right);
        for _ in 0..2 {
            let rest: Vec<_> = (0..m)
                .map(|i| right[i] - T::dot(&self.full[i * m..i * m + m], &t))
                .collect();
            axpy(&mut t, T::of(1.0), &self.once(&rest));
        }
        t
    }
}

impl<T: Real> Program<T> {
    fn adjoint_into(&self, y: &[T], out: &mut [Matrix<T>]) {
        let zero = T::of(0.0);
        for blk in out.iter_mut() {
            blk.fill(zero);
        }
        for (row, &w) in self.rows.iter().zip(y) {
            for (b, entries) in row {
                let (n, to) = (self.sizes[*b], &mut out[*b]);
                for &(i, j, v) in entries {
                    to[i * n + j] = to[i * n + j] + w * v;
                    if i != j {
                        to[j * n + i] = to[j * n + i] + w * v;
                    }
                }
            }
        }
    }

    fn adjoint(&self, y: &[T]) -> Vec<Matrix<T>> {
        let zero = |n: &usize| vec![T::of(0.0); n * n];
        let mut out: Vec<_> = self.sizes.iter().map(zero).collect();
        self.adjoint_into(y, &mut out);
        out
    }

    fn costs(&self) -> Vec<Matrix<T>> {
        let zero = |n: &usize| vec![T::of(0.0); n * n];
        let mut out: Vec<_> = self.sizes.iter().map(zero).collect();
        for (b, entries) in &self.cost {
            let (n, to) = (self.sizes[*b], &mut out[*b]);
            for &(i, j, v) in entries {
                to[i * n + j] = to[i * n + j] + v;
                if i != j {
                    to[j * n + i] = to[j * n + i] + v;
                }
            }
        }
        out
    }

    fn apply_into(&self, x: &[Matrix<T>], out: &mut [T]) {
        for (dst, r) in out.iter_mut().zip(&self.rows) {
            *dst = inner(r, x, &self.sizes);
        }
    }

    fn block_users(&self) -> Vec<Vec<(usize, usize)>> {
        let mut users = vec![vec![]; self.sizes.len()];
        for (r, row) in self.rows.iter().enumerate() {
            for (at, (b, _)) in row.iter().enumerate() {
                users[*b].push((r, at));
            }
        }
        users
    }

    // Entry (r, s) is row r * X * row s * inverse of Z.
    fn schur(
        &self,
        x: &[Matrix<T>],
        inv: &[Matrix<T>],
        users: &[Vec<(usize, usize)>],
        scratch: &mut Scratch<T>,
    ) -> Matrix<T> {
        let (m, zero) = (self.rows.len(), T::of(0.0));
        let mut out = vec![zero; m * m];
        for (b, users) in users.iter().enumerate() {
            let n = self.sizes[b];
            let nn = n * n;
            let (x, inv) = (&x[b], &inv[b]);
            for (k, &(s, at)) in users.iter().enumerate() {
                let entries = &self.rows[s][at].1;
                let u = &mut scratch.u[..nn];
                if 2 * entries.len() <= n {
                    u.fill(zero);
                    let mut add = |p: usize, q: usize, v: T| {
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
                    let t = &mut scratch.t[..nn];
                    t.fill(zero);
                    for &(p, q, v) in entries {
                        axpy(&mut t[p * n..p * n + n], v, &inv[q * n..q * n + n]);
                        if p != q {
                            axpy(&mut t[q * n..q * n + n], v, &inv[p * n..p * n + n]);
                        }
                    }
                    multiply_into(x, t, n, u);
                }
                for &(r, at) in &users[k..] {
                    let mut sum = zero;
                    for &(i, j, v) in &self.rows[r][at].1 {
                        sum = sum
                            + if i == j {
                                v * u[i * n + i]
                            } else {
                                v * (u[i * n + j] + u[j * n + i])
                            };
                    }
                    out[r * m + s] = out[r * m + s] + sum;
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
        let all = m * m * m / 3 + m * entries + entries * largest * largest + blocks;
        all * T::PRICE / 1024 + 1
    }

    pub fn solve(
        &self,
        aim: Aim,
        tolerance: f64,
        rounds: usize,
        left: &mut usize,
    ) -> Result<Outcome<T>> {
        let centre = aim == Aim::Centre;
        let (m, sizes, zero, one) = (self.rows.len(), &self.sizes, T::of(0.0), T::of(1.0));
        let total = sizes.iter().sum::<usize>() as f64;
        let effort = self.effort();
        let (mut big, mut high) = (total.sqrt().max(10.0), total.sqrt().max(10.0));
        high = high.max(norm(&self.cost));
        for (row, b) in self.rows.iter().zip(&self.right) {
            let k = norm(row);
            big = big.max(total.sqrt() * (1.0 + b.float().abs()) / (1.0 + k));
            high = high.max(k);
        }
        let identity = |a: f64| -> Vec<Matrix<T>> {
            let at = |i: usize, n: usize| if i % (n + 1) == 0 { T::of(a) } else { zero };
            let block = |&n: &usize| (0..n * n).map(|i| at(i, n)).collect();
            sizes.iter().map(block).collect()
        };
        let (mut x, mut y, mut z) = (identity(big), vec![zero; m], identity(high));
        let cost = self.costs();
        let users = self.block_users();
        let max_n = sizes.iter().copied().max().unwrap_or(0);
        let mut scratch = Scratch::new(max_n);
        let zero_blocks =
            || -> Vec<Matrix<T>> { sizes.iter().map(|&n| vec![zero; n * n]).collect() };
        let mut factors = zero_blocks();
        let mut inv = zero_blocks();
        let mut back = zero_blocks();
        let mut open = zero_blocks();
        let mut ahead_blocks = zero_blocks();
        let mut rest = vec![zero; m];
        let mut applied = vec![zero; m];
        let mut ahead = vec![zero; m];
        let mut traces = vec![zero; m];
        let mut dir_tmp = vec![zero; max_n * max_n];
        let mut dir_right = vec![zero; m];
        let mut extra_applied = vec![zero; m];
        let mut extra_blocks = zero_blocks();
        let mut ax = zero_blocks();
        let mut az = zero_blocks();
        let mut dx = zero_blocks();
        let mut dz = zero_blocks();
        let (right, scale) = (1.0 + largest(&self.right), 1.0 + norm(&self.cost));
        let mut best: Option<(f64, Outcome<T>)> = None;
        let mut settled = 0;
        for _ in 0..rounds {
            spend(left, effort)?;
            let mut spd = true;
            for b in 0..sizes.len() {
                let n = sizes[b];
                if !cholesky_into(&z[b], n, &mut factors[b], &mut scratch.by) {
                    spd = false;
                    break;
                }
            }
            if !spd {
                break;
            }
            for b in 0..sizes.len() {
                inverse_into(&factors[b], sizes[b], &mut scratch.t, &mut inv[b]);
            }
            self.apply_into(&x, &mut applied);
            for k in 0..m {
                rest[k] = self.right[k] - applied[k];
            }
            self.adjoint_into(&y, &mut back);
            for b in 0..sizes.len() {
                for ((o, (&c, &zv)), &av) in open[b]
                    .iter_mut()
                    .zip(cost[b].iter().zip(&z[b]))
                    .zip(&back[b])
                {
                    *o = c - zv - av;
                }
            }
            let pairs = x.iter().zip(&z).map(|(a, b)| T::dot(a, b));
            let mean = pairs.fold(zero, |a, b| a + b) / T::of(total);
            // The value of X as if it met the rows exactly.
            let dual = T::dot(&self.right, &y);
            let primal = inner(&self.cost, &x, sizes) + T::dot(&rest, &y);
            let miss = largest(&rest) / right;
            let slack = largest(open.iter().flatten()) / scale;
            let gap = (primal - dual).float().abs();
            let gap = gap / (1.0 + primal.float().abs() + dual.float().abs());
            let score = if centre {
                miss
            } else {
                miss.max(slack).max(gap)
            };
            if !score.is_finite() {
                break;
            }
            if centre || best.as_ref().is_none_or(|b| score < b.0) {
                match &mut best {
                    Some((best_score, now)) => {
                        *best_score = score;
                        for (dst, src) in now.x.iter_mut().zip(&x) {
                            dst.copy_from_slice(src);
                        }
                        now.y.copy_from_slice(&y);
                        for (dst, src) in now.z.iter_mut().zip(&z) {
                            dst.copy_from_slice(src);
                        }
                        now.primal = primal.float();
                        now.miss = miss;
                        now.slack = slack;
                        now.gap = gap;
                    }
                    None => {
                        best = Some((
                            score,
                            Outcome {
                                x: x.clone(),
                                y: y.clone(),
                                z: z.clone(),
                                primal: primal.float(),
                                miss,
                                slack,
                                gap,
                            },
                        ));
                    }
                }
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
            } else if aim == Aim::Below && miss.max(slack) < 1e-16 {
                let (low, high) = ((one - primal).float(), (dual - one).float());
                if high > 1e-9 || low > 1e-9 && (primal - dual).float() < 0.5 * low {
                    break;
                }
            }
            let factor = Factor::new(self.schur(&x, &inv, &users, &mut scratch), m);
            around_into(&x, &open, &inv, sizes, &mut dir_tmp, &mut ahead_blocks);
            self.apply_into(&ahead_blocks, &mut ahead);
            self.apply_into(&inv, &mut traces);
            let mut direction = |target: T,
                                 second: Option<[&[Matrix<T>]; 2]>,
                                 out_dx: &mut [Matrix<T>],
                                 out_dz: &mut [Matrix<T>]|
             -> Vec<T> {
                let has_extra = if let Some([sdx, sdz]) = second {
                    around_into(sdx, sdz, &inv, sizes, &mut dir_tmp, &mut extra_blocks);
                    true
                } else {
                    false
                };
                for k in 0..m {
                    dir_right[k] = self.right[k] - target * traces[k] + ahead[k];
                }
                if has_extra {
                    self.apply_into(&extra_blocks, &mut extra_applied);
                    axpy(&mut dir_right, T::of(1.0), &extra_applied);
                }
                let dy = factor.solve(&dir_right);
                self.adjoint_into(&dy, &mut back);
                for b in 0..sizes.len() {
                    for ((dst, &op), &av) in out_dz[b].iter_mut().zip(&open[b]).zip(&back[b]) {
                        *dst = op - av;
                    }
                }
                around_into(&x, out_dz, &inv, sizes, &mut dir_tmp, out_dx);
                for (b, d) in out_dx.iter_mut().enumerate() {
                    if has_extra {
                        for i in 0..d.len() {
                            d[i] = target * inv[b][i] - x[b][i] - d[i] - extra_blocks[b][i];
                        }
                    } else {
                        for i in 0..d.len() {
                            d[i] = target * inv[b][i] - x[b][i] - d[i];
                        }
                    }
                    symmetric(d, sizes[b]);
                }
                dy
            };
            let dy = if centre && settled > 0 {
                direction(mean, None, &mut dx, &mut dz)
            } else {
                direction(zero, None, &mut ax, &mut az);
                let (p, d) = (
                    reach(&x, &ax, sizes, &mut scratch),
                    reach(&z, &az, sizes, &mut scratch),
                );
                let (by, own) = (T::of(p), T::of(d));
                let mut after = zero;
                for b in 0..sizes.len() {
                    for i in 0..x[b].len() {
                        after = after + (x[b][i] + by * ax[b][i]) * (z[b][i] + own * az[b][i]);
                    }
                }
                let ratio = (after / mean).float().max(0.0) / total;
                let mut pull = ratio * ratio * ratio;
                if p.min(d) < 0.2 {
                    pull = pull.max(0.3);
                }
                pull = pull.clamp(if centre { 0.1 } else { 1e-6 }, 1.0);
                direction(T::of(pull) * mean, Some([&ax, &az]), &mut dx, &mut dz)
            };
            let near = |a: f64| if a >= 1.0 { 1.0 } else { 0.95 * a };
            let (p, d) = (
                near(reach(&x, &dx, sizes, &mut scratch)),
                near(reach(&z, &dz, sizes, &mut scratch)),
            );
            for b in 0..sizes.len() {
                axpy(&mut x[b], T::of(p), &dx[b]);
                axpy(&mut z[b], T::of(d), &dz[b]);
            }
            axpy(&mut y, T::of(d), &dy);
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

    /// A solution that keeps away from the boundary, and how far, at most by
    /// one. Without such room, Z is large where every X has to vanish.
    pub fn apart(mut self, left: &mut usize) -> Result<(Outcome<T>, f64)> {
        let (last, one) = (self.sizes.len(), T::of(1.0));
        for (row, right) in self.rows.iter_mut().zip(&mut self.right) {
            let on = row.iter().flat_map(|r| &r.1).filter(|e| e.0 == e.1);
            let trace = on.fold(T::of(0.0), |a, e| a + e.2);
            row.push((last, vec![(0, 0, -trace)]));
            *right = *right - trace;
        }
        self.sizes.push(1);
        self.cost = vec![(last, vec![(0, 0, one)])];
        let mut o = self.solve(Aim::Below, 10.0 * T::UNIT.sqrt(), 400, left)?;
        let room = one - o.x.pop().map_or(one, |x| x[0]);
        o.z.pop();
        for (x, n) in o.x.iter_mut().zip(&self.sizes) {
            (0..*n).for_each(|i| x[i * n + i] = x[i * n + i] + room);
        }
        Ok((o, room.float()))
    }
}

impl Program<f64> {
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
            let mut open = vec![(value - f64::dot(&self.right, &y)) / unit];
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
                let square = |i: usize| {
                    table
                        .iter()
                        .map(|b| f64::dot(&table[i], b))
                        .collect::<Vec<_>>()
                };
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

/// Ascending eigenvalues and their vectors, via Rutishauser symmetric
/// upper-triangle Jacobi rotations with flat eigenvector storage.
pub(super) fn spectrum<T: Real>(a: &[T], n: usize) -> Vec<(T, Vec<T>)> {
    let (zero, one, two, half) = (T::of(0.0), T::of(1.0), T::of(2.0), T::of(0.5));
    let mut a = a.to_vec();
    for p in 0..n {
        for q in p + 1..n {
            a[p * n + q] = half * (a[p * n + q] + a[q * n + p]);
        }
    }
    let mut v = vec![zero; n * n];
    for i in 0..n {
        v[i * n + i] = one;
    }
    let small = T::of(10.0 * T::UNIT) * T::of(10.0 * T::UNIT);
    for _ in 0..60 {
        let mut off_half = zero;
        let mut diag2 = zero;
        for p in 0..n {
            let d = a[p * n + p];
            diag2 = diag2 + d * d;
            for q in p + 1..n {
                let x = a[p * n + q];
                off_half = off_half + x * x;
            }
        }
        let off2 = two * off_half;
        if off2 <= small * (diag2 + off2) {
            break;
        }
        for p in 0..n {
            for q in p + 1..n {
                let pivot = a[p * n + q];
                if pivot == zero {
                    continue;
                }
                let turn = (a[q * n + q] - a[p * n + p]) / (two * pivot);
                let (sign, size) = if turn < zero {
                    (-one, -turn)
                } else {
                    (one, turn)
                };
                let t = sign / (size + (turn * turn + one).sqrt());
                let c = one / (t * t + one).sqrt();
                let s = t * c;
                let h = t * pivot;
                a[p * n + p] = a[p * n + p] - h;
                a[q * n + q] = a[q * n + q] + h;
                a[p * n + q] = zero;
                for k in 0..p {
                    let (x, y) = (a[k * n + p], a[k * n + q]);
                    a[k * n + p] = c * x - s * y;
                    a[k * n + q] = s * x + c * y;
                }
                for k in p + 1..q {
                    let (x, y) = (a[p * n + k], a[k * n + q]);
                    a[p * n + k] = c * x - s * y;
                    a[k * n + q] = s * x + c * y;
                }
                for k in q + 1..n {
                    let (x, y) = (a[p * n + k], a[q * n + k]);
                    a[p * n + k] = c * x - s * y;
                    a[q * n + k] = s * x + c * y;
                }
                let (lo, hi) = v.split_at_mut(q * n);
                let vp = &mut lo[p * n..p * n + n];
                let vq = &mut hi[..n];
                for (x, y) in vp.iter_mut().zip(vq.iter_mut()) {
                    let (xv, yv) = (*x, *y);
                    *x = c * xv - s * yv;
                    *y = s * xv + c * yv;
                }
            }
        }
    }
    let mut out: Vec<_> = (0..n)
        .map(|i| (a[i * n + i], v[i * n..(i + 1) * n].to_vec()))
        .collect();
    out.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap_or(Ordering::Equal));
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
        assert!((o.primal - 2.0).abs() < 1e-7 && o.gap < 1e-7);
        let e = spectrum(&o.x[0], 2);
        assert!(e[0].0.abs() < 1e-7 && (e[1].0 - 2.0).abs() < 1e-7);
    }
}
