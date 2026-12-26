//! A numerical search for the largest determinant that the rows allow. It
//! only proposes numbers: exact arithmetic decides what they are worth.
use super::{spend, Domain, Graph, Id, Node};
use crate::Result;
use std::collections::VecDeque;

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn axpy(out: &mut [f64], c: f64, x: &[f64]) {
    out.iter_mut().zip(x).for_each(|(o, x)| *o += c * x);
}

/// The logarithm of the size of a determinant, and the inverse table.
fn invert(a: &[f64], n: usize) -> Option<(f64, Vec<f64>)> {
    let entry = |i: usize, j: usize| {
        if j < n {
            a[i * n + j]
        } else {
            f64::from(j - n == i)
        }
    };
    let mut rows: Vec<Vec<f64>> = (0..n)
        .map(|i| (0..2 * n).map(|j| entry(i, j)).collect())
        .collect();
    let mut size = 0.0;
    for k in 0..n {
        let p = (k..n).max_by(|i, j| rows[*i][k].abs().total_cmp(&rows[*j][k].abs()))?;
        rows.swap(k, p);
        let by = rows[k][k];
        if by.abs() < 1e-150 || !by.is_finite() {
            return None;
        }
        size += by.abs().ln();
        rows[k].iter_mut().for_each(|x| *x /= by);
        let pivot = rows[k].clone();
        for (_, row) in rows.iter_mut().enumerate().filter(|(i, _)| *i != k) {
            let c = -row[k];
            axpy(row, c, &pivot);
        }
    }
    Some((
        size,
        rows.iter().flat_map(|r| r[n..].iter().copied()).collect(),
    ))
}

/// Numbers spread like a bell curve, the same for the same start.
fn spread(n: usize, start: u64) -> Vec<f64> {
    let mut state = 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(start + 1);
    let mut unit = || {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = (state ^ state >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ z >> 31) >> 11) as f64 / (1u64 << 53) as f64
    };
    (0..n)
        .map(|_| (-2.0 * (1.0 - unit()).ln()).sqrt() * (std::f64::consts::TAU * unit()).cos())
        .collect()
}

/// Go down until the slope vanishes. The last steps shape the next one.
fn descend(
    mut f: impl FnMut(&[f64]) -> Result<Option<(f64, Vec<f64>)>>,
    x: &mut Vec<f64>,
    rounds: usize,
) -> Result<f64> {
    let Some((mut v, mut g)) = f(x)? else {
        return Ok(f64::INFINITY);
    };
    let mut steps: VecDeque<(Vec<f64>, Vec<f64>, f64)> = VecDeque::new();
    for _ in 0..rounds {
        let size = dot(&g, &g).sqrt();
        if size < 1e-11 {
            break;
        }
        let mut d = g.clone();
        let mut by = vec![];
        for (s, y, r) in steps.iter().rev() {
            let a = r * dot(s, &d);
            axpy(&mut d, -a, y);
            by.push(a);
        }
        let scale = steps
            .back()
            .map_or(1.0 / size.max(1.0), |(_, y, r)| 1.0 / (r * dot(y, y)));
        d.iter_mut().for_each(|d| *d *= scale);
        for ((s, y, r), a) in steps.iter().zip(by.iter().rev()) {
            let b = r * dot(y, &d);
            axpy(&mut d, a - b, s);
        }
        let mut slope = dot(&g, &d);
        if slope.is_nan() || slope <= 0.0 {
            steps.clear();
            d = g.iter().map(|g| g / size.max(1.0)).collect();
            slope = dot(&g, &d);
        }
        let mut step = 1.0;
        let next = loop {
            let mut y = x.clone();
            axpy(&mut y, -step, &d);
            if let Some((w, h)) = f(&y)? {
                // Near the bottom only the slope still tells good from bad.
                let level = w <= v + 1e-12 * v.abs().max(1.0) && dot(&h, &h) < size * size;
                if w <= v - 1e-4 * step * slope || level {
                    break Some((y, w, h));
                }
            }
            step /= 2.0;
            if step < 1e-14 {
                break None;
            }
        };
        let Some((y, w, h)) = next else { break };
        let s: Vec<f64> = y.iter().zip(x.iter()).map(|(a, b)| a - b).collect();
        let t: Vec<f64> = h.iter().zip(&g).map(|(a, b)| a - b).collect();
        let along = dot(&s, &t);
        if along > 1e-300 {
            steps.push_back((s, t, along.recip()));
            if steps.len() > 16 {
                steps.pop_front();
            }
        }
        (*x, v, g) = (y, w, h);
    }
    Ok(dot(&g, &g).sqrt())
}

impl Graph {
    /// A point with a large determinant and the entries of the table there.
    pub(super) fn climb(
        &self,
        ids: &[Id],
        start: u64,
        left: &mut usize,
    ) -> Result<Option<(Vec<f64>, Vec<f64>)>> {
        let m = ids.len().isqrt();
        let mut need = vec![false; self.nodes.len()];
        ids.iter().for_each(|&i| need[i] = true);
        self.rows
            .iter()
            .for_each(|&(a, _, b)| (need[a], need[b]) = (true, true));
        self.reach(&mut need);
        let (mut equal, mut least) = (vec![], vec![]);
        for &(a, op, b) in &self.rows {
            match op {
                "=" => equal.push((a, b)),
                ">" | ">=" => least.push((a, b)),
                "<" | "<=" => least.push((b, a)),
                _ => {}
            }
        }
        let signed = |i: &usize| matches!(self.domains[*i], Domain::Positive | Domain::Nonnegative);
        let signs: Vec<usize> = (0..self.domains.len()).filter(signed).collect();
        let cost = need.iter().filter(|n| **n).count() + m * m * m;
        let mut force = 10.0;
        let mut pull = vec![0.0; equal.len()];
        let mut push = vec![0.0; least.len() + signs.len()];
        let mut x = spread(self.domains.len(), start);
        signs.iter().for_each(|&i| x[i] = x[i].abs());
        let mut last = f64::INFINITY;
        for _ in 0..40 {
            let value = |x: &[f64]| -> Result<Option<(f64, Vec<f64>)>> {
                spend(left, cost)?;
                let out = self.near(&need, x);
                let table: Vec<f64> = ids.iter().map(|&i| out[i]).collect();
                let Some((size, inverse)) = invert(&table, m) else {
                    return Ok(None);
                };
                let mut sum = -size;
                let mut seeds = vec![0.0; self.nodes.len()];
                ids.iter()
                    .enumerate()
                    .for_each(|(k, &i)| seeds[i] -= inverse[k % m * m + k / m]);
                for (&(a, b), p) in equal.iter().zip(&pull) {
                    let h = out[a] - out[b];
                    sum += h * (p + force / 2.0 * h);
                    seeds[a] += p + force * h;
                    seeds[b] -= p + force * h;
                }
                let mut wall = |g: f64, p: f64| {
                    let t = (p - force * g).max(0.0);
                    sum += (t * t - p * p) / (2.0 * force);
                    t
                };
                for (&(a, b), p) in least.iter().zip(&push) {
                    let t = wall(out[a] - out[b], *p);
                    seeds[a] -= t;
                    seeds[b] += t;
                }
                let walls = signs.iter().zip(&push[least.len()..]);
                let walls: Vec<f64> = walls.map(|(&i, p)| wall(x[i], *p)).collect();
                let mut slope = self.slopes(&need, &out, seeds);
                signs.iter().zip(walls).for_each(|(&i, t)| slope[i] -= t);
                let fine = sum.is_finite() && slope.iter().all(|s| s.is_finite());
                Ok(fine.then_some((sum, slope)))
            };
            let size = descend(value, &mut x, 400)?;
            let out = self.near(&need, &x);
            let mut miss = 0.0f64;
            for (&(a, b), p) in equal.iter().zip(&mut pull) {
                let h = out[a] - out[b];
                *p += force * h;
                miss = miss.max(h.abs());
            }
            let gaps = least.iter().map(|&(a, b)| out[a] - out[b]);
            for (g, p) in gaps.chain(signs.iter().map(|&i| x[i])).zip(&mut push) {
                miss = miss.max(g.min(*p / force).abs());
                *p = (*p - force * g).max(0.0);
            }
            if miss < 1e-11 && size < 1e-7 {
                return Ok(Some((x, ids.iter().map(|&i| out[i]).collect())));
            }
            if !miss.is_finite() {
                break;
            }
            if miss > last / 4.0 {
                force = (4.0 * force).min(1e5);
            }
            last = miss;
        }
        Ok(None)
    }

    /// Every needed expression at a point.
    fn near(&self, need: &[bool], x: &[f64]) -> Vec<f64> {
        let mut out = vec![0.0; self.nodes.len()];
        for (i, node) in self.nodes.iter().enumerate().filter(|(i, _)| need[*i]) {
            out[i] = match node {
                Node::Var(v) => x[*v],
                Node::Num(n) => *n as f64,
                Node::Binary(op, a, b) => {
                    let (a, b) = (out[*a], out[*b]);
                    match op {
                        '+' => a + b,
                        '-' => a - b,
                        '*' => a * b,
                        '/' => a / b,
                        '>' => a.max(b),
                        '<' => a.min(b),
                        _ => f64::NAN,
                    }
                }
                Node::Power(a, k) => out[*a].powi(*k as i32),
                Node::Det(_) | Node::Call(..) => f64::NAN,
            };
        }
        out
    }

    /// Slopes of a weighted sum of expressions in every unknown.
    fn slopes(&self, need: &[bool], out: &[f64], mut seeds: Vec<f64>) -> Vec<f64> {
        let mut slope = vec![0.0; self.domains.len()];
        for (i, node) in self
            .nodes
            .iter()
            .enumerate()
            .rev()
            .filter(|(i, _)| need[*i])
        {
            let s = seeds[i];
            if s == 0.0 {
                continue;
            }
            match node {
                Node::Var(v) => slope[*v] += s,
                Node::Binary(op, a, b) => {
                    let (x, y) = (out[*a], out[*b]);
                    let (p, q) = match op {
                        '+' => (1.0, 1.0),
                        '-' => (1.0, -1.0),
                        '*' => (y, x),
                        '/' => (1.0 / y, -x / (y * y)),
                        '>' => (f64::from(x >= y), f64::from(x < y)),
                        _ => (f64::from(x < y), f64::from(x >= y)),
                    };
                    seeds[*a] += s * p;
                    seeds[*b] += s * q;
                }
                Node::Power(a, k) => seeds[*a] += s * f64::from(*k) * out[*a].powi(*k as i32 - 1),
                Node::Num(_) | Node::Det(_) | Node::Call(..) => {}
            }
        }
        slope
    }
}
