//! Two-phase simplex over the rationals. A dictionary row is
//! basic = last entry − dot(coefficients, nonbasic). Only the nonbasic
//! columns are stored, including those of artificial variables after pivots.
use super::{spend, Result, Q};
use num_traits::{One, Signed, Zero};
#[path = "goal_corner.rs"]
mod corner;
use corner::{best, Corner};
struct Dictionary {
    rows: Vec<Vec<Q>>,
    basic: Vec<usize>,
    free: Vec<usize>,
}
impl Dictionary {
    fn new(mut rows: Vec<Vec<Q>>, cost: Vec<Q>) -> Self {
        let (m, n) = (rows.len(), cost.len() - 1);
        let mut phase = vec![Q::zero(); n + 1];
        for r in &rows {
            for (v, a) in phase.iter_mut().zip(r) {
                *v -= a;
            }
        }
        rows.push(phase);
        rows.push(cost);
        Dictionary {
            rows,
            basic: (n..n + m).collect(),
            free: (0..n).collect(),
        }
    }
    fn point(&self) -> Vec<Q> {
        let n = self.free.len();
        let mut point = vec![Q::zero(); n];
        for (i, &id) in self.basic.iter().enumerate() {
            if id < n {
                point[id] = self.rows[i][n].clone();
            }
        }
        point
    }
    /// The multipliers of the rows that prove the point best.
    fn multipliers(&self) -> Vec<Q> {
        let n = self.free.len();
        let cost = self.rows.last().unwrap();
        // Each artificial started as an identity column. Its reduced cost
        // is the multiplier of the corresponding row.
        let mut weights = vec![Q::zero(); self.basic.len()];
        for (j, &id) in self.free.iter().enumerate().filter(|x| *x.1 >= n) {
            weights[id - n] = -&cost[j];
        }
        weights
    }

    fn pivot(&mut self, i: usize, j: usize, left: &mut usize) -> Result<()> {
        let n = self.free.len();
        spend(left, n + 1 + self.rows.len())?;
        let (before, tail) = self.rows.split_at_mut(i);
        let (pivot, after) = tail.split_first_mut().unwrap();
        let p = std::mem::replace(&mut pivot[j], Q::one());
        let mut active = vec![];
        for (k, v) in pivot.iter_mut().enumerate() {
            if !v.is_zero() {
                *v /= &p;
                active.push(k);
            }
        }
        for r in before.iter_mut().chain(after) {
            if r[j].is_zero() {
                continue;
            }
            spend(left, active.len())?;
            let a = std::mem::take(&mut r[j]);
            for &k in &active {
                r[k] -= &a * &pivot[k];
            }
        }
        std::mem::swap(&mut self.basic[i], &mut self.free[j]);
        Ok(())
    }
    // Bland's order breaks ties even on degenerate faces. Artificial
    // variables that have left the basis stay at zero.
    fn improve(&mut self, objective: usize, left: &mut usize) -> Result<bool> {
        let n = self.free.len();
        loop {
            spend(left, n)?;
            let Some(j) = (0..n)
                .filter(|&j| self.free[j] < n && self.rows[objective][j].is_negative())
                .min_by_key(|&j| self.free[j])
            else {
                return Ok(true);
            };
            spend(left, self.basic.len())?;
            let Some((_, _, i)) = self
                .basic
                .iter()
                .enumerate()
                .filter(|(i, _)| self.rows[*i][j].is_positive())
                .map(|(i, &id)| (&self.rows[i][n] / &self.rows[i][j], id, i))
                .min()
            else {
                return Ok(false);
            };
            self.pivot(i, j, left)?;
        }
    }
    fn optimize(&mut self, left: &mut usize) -> Result<bool> {
        let (m, n) = (self.basic.len(), self.free.len());
        // Maximize minus the sum of the initial artificial coordinates.
        if !self.improve(m, left)? || !self.rows[m][n].is_zero() {
            return Ok(false);
        }
        // A zero basic artificial must leave before optimizing the true cost.
        // If no original column remains in its row, that equation is redundant.
        for i in 0..m {
            if self.basic[i] >= n {
                spend(left, n)?;
                if let Some(j) = (0..n).find(|&j| self.free[j] < n && !self.rows[i][j].is_zero()) {
                    self.pivot(i, j, left)?;
                }
            }
        }
        self.improve(m + 1, left)
    }
}

pub(in crate::goal) enum CornerOutcome {
    Optimal([Vec<Q>; 2]),
    Infeasible(Vec<Q>),
    Unsure,
}

/// Fast float-guided Dixon p-adic LP solver without exact simplex fallback.
/// Certifies both optimal corners (`Optimal([point, weights])`) and Phase-I
/// Farkas infeasibility (`Infeasible(weights)`), falling back to `Unsure`
/// whenever unbounded or numerically uncertain.
pub(in crate::goal) fn corner_solve(
    mut rows: Vec<Vec<Q>>,
    cost: Vec<Q>,
    left: &mut usize,
) -> Result<CornerOutcome> {
    let below = |r: &Vec<Q>| r.last().is_some_and(Signed::is_negative);
    let below: Vec<bool> = rows.iter().map(below).collect();
    for (r, _) in rows.iter_mut().zip(&below).filter(|x| *x.1) {
        r.iter_mut().for_each(|x| *x = -std::mem::take(x));
    }
    match best(&rows, &cost, left)? {
        Corner::Best([point, mut weights]) => {
            for (w, _) in weights.iter_mut().zip(&below).filter(|x| *x.1) {
                *w = -std::mem::take(w);
            }
            Ok(CornerOutcome::Optimal([point, weights]))
        }
        Corner::Infeasible(mut weights) => {
            for (w, _) in weights.iter_mut().zip(&below).filter(|x| *x.1) {
                *w = -std::mem::take(w);
            }
            Ok(CornerOutcome::Infeasible(weights))
        }
        Corner::Nothing | Corner::Unsure => Ok(CornerOutcome::Unsure),
    }
}

/// A point x >= 0 with Ax = b and the least cost, if one is found, and the
/// multipliers of the rows that prove it best. Every row ends with its right
/// side, and `cost` with a zero.
pub(in crate::goal) fn cheapest(
    mut rows: Vec<Vec<Q>>,
    cost: Vec<Q>,
    left: &mut usize,
) -> Result<Option<[Vec<Q>; 2]>> {
    let below = |r: &Vec<Q>| r.last().is_some_and(Signed::is_negative);
    let below: Vec<bool> = rows.iter().map(below).collect();
    for (r, _) in rows.iter_mut().zip(&below).filter(|x| *x.1) {
        r.iter_mut().for_each(|x| *x = -std::mem::take(x));
    }
    let [point, mut weights] = match best(&rows, &cost, left)? {
        Corner::Best(found) => found,
        Corner::Infeasible(_) | Corner::Nothing => return Ok(None),
        Corner::Unsure => {
            spend(left, (rows.len() + 2) * cost.len())?;
            let mut d = Dictionary::new(rows, cost);
            if !d.optimize(left)? {
                return Ok(None);
            }
            [d.point(), d.multipliers()]
        }
    };
    for (w, _) in weights.iter_mut().zip(&below).filter(|x| *x.1) {
        *w = -std::mem::take(w);
    }
    Ok(Some([point, weights]))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Small programs of every kind: with one best corner or many, with rows
    /// that others imply, without a point and without a least value.
    #[test]
    fn floats_and_exact_steps_find_the_same_value() {
        let mut state = 1u64;
        let mut dice = |n: u64| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) % n
        };
        let mut seen = [0; 4];
        for _ in 0..3000 {
            let (m, n) = (1 + dice(5) as usize, 1 + dice(7) as usize);
            let mut entry = |zeros: u64| {
                let v = (dice(9) as i64 - 3) * i64::from(dice(4) >= zeros);
                Q::new(v.into(), (1 + dice(2)).into())
            };
            let mut rows: Vec<Vec<Q>> = (0..m)
                .map(|_| (0..=n).map(|_| entry(1)).collect())
                .collect();
            if m > 2 {
                rows[2] = rows[0].iter().zip(&rows[1]).map(|(a, b)| a + b).collect();
            }
            rows.iter_mut().for_each(|r| r[n] = r[n].abs());
            let mut cost: Vec<Q> = (0..=n).map(|_| entry(0)).collect();
            cost[n] = Q::zero();
            let mut left = usize::MAX;
            let mut d = Dictionary::new(rows.clone(), cost.clone());
            let exact = d.optimize(&mut left).unwrap().then(|| d.point());
            let dot = |a: &[Q], b: &[Q]| -> Q { a.iter().zip(b).map(|(a, b)| a * b).sum() };
            match best(&rows, &cost, &mut left).unwrap() {
                Corner::Best([x, y]) => {
                    seen[0] += 1;
                    assert_eq!(dot(&cost, &x), dot(&cost, &exact.unwrap()));
                    let right: Vec<Q> = rows.iter().map(|r| r[n].clone()).collect();
                    assert_eq!(dot(&cost, &x), dot(&right, &y));
                }
                Corner::Infeasible(w) => {
                    seen[1] += 1;
                    assert_eq!(exact, None);
                    let rhs: Q = rows.iter().zip(&w).map(|(r, wi)| &r[n] * wi).sum();
                    assert!(rhs.is_positive(), "Farkas RHS must be positive");
                    for j in 0..n {
                        let col: Q = rows.iter().zip(&w).map(|(r, wi)| &r[j] * wi).sum();
                        assert!(!col.is_positive(), "Farkas column {j} must be <= 0");
                    }
                }
                Corner::Nothing => {
                    seen[2] += 1;
                    assert_eq!(exact, None);
                }
                Corner::Unsure => seen[3] += 1,
            }
        }
        assert!(
            seen[0] > 500 && seen[1] > 200 && seen[1] + seen[2] > 500 && seen[3] < 20,
            "{seen:?}"
        );
    }
}
