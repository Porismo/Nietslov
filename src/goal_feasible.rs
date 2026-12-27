//! Affine conditions together: a point inside all of them, or weights with
//! which they add up to a contradiction. One linear program answers either.
use super::{Guard, Int, Problem, Result, Terms, Test, Q};
use crate::goal::input::cheapest;
use num_traits::{One, Signed, Zero};

pub(super) fn charge(left: &mut usize, entries: usize) -> Result<()> {
    *left = left.checked_sub(entries).ok_or("budget exhausted")?;
    Ok(())
}

pub(super) fn affine(terms: &Terms) -> bool {
    terms.iter().all(|(m, _)| m.iter().sum::<usize>() <= 1)
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Sign {
    Zero,
    Nonnegative,
    Positive,
}

/// An affine expression and the sign that it must have. The coefficients of
/// the unknowns come first and the constant last.
#[derive(Clone, Debug)]
pub(super) struct Row {
    pub of: Vec<Q>,
    pub sign: Sign,
}

/// A point that meets every row. A row that is zero there is zero at every
/// point that meets them all.
pub(super) fn inside(rows: &[Row], left: &mut usize) -> Result<Option<Vec<Q>>> {
    let Some(n) = rows.first().map(|r| r.of.len() - 1) else {
        return Ok(None);
    };
    // Points can be added up and stretched if the constant grows as well. So
    // one of them lets every row reach 1 that is positive anywhere.
    let bounds: Vec<&Row> = rows.iter().filter(|r| r.sign != Sign::Zero).collect();
    let (scale, m) = (2 * n, bounds.len());
    let width = scale + 1 + 3 * m;
    charge(left, (rows.len() + m) * (width + 1))?;
    let mut program = vec![];
    let mut k = 0;
    for r in rows {
        let mut line = vec![Q::zero(); width + 1];
        for (i, c) in r.of[..n].iter().enumerate() {
            (line[2 * i], line[2 * i + 1]) = (c.clone(), -c);
        }
        (line[scale], line[width]) = (r.of[n].clone(), -&r.of[n]);
        if r.sign != Sign::Zero {
            let own = scale + 1 + 3 * k;
            let mut most = vec![Q::zero(); width + 1];
            for i in [own, own + 1] {
                line[i] = -Q::one();
            }
            for i in [own, own + 2, width] {
                most[i] = Q::one();
            }
            program.push(most);
            k += 1;
        }
        program.push(line);
    }
    let mut cost = vec![Q::zero(); width + 1];
    (0..m).for_each(|k| cost[scale + 1 + 3 * k] = -Q::one());
    let Some([x, _]) = cheapest(program, cost, left)? else {
        return Ok(None);
    };
    let by = Q::one() + &x[scale];
    let point: Vec<Q> = (0..n).map(|i| (&x[2 * i] - &x[2 * i + 1]) / &by).collect();
    let met = |r: &Row| {
        let sum: Q = r.of[..n].iter().zip(&point).map(|(c, x)| c * x).sum();
        let sum = sum + &r.of[n];
        match r.sign {
            Sign::Zero => sum.is_zero(),
            Sign::Nonnegative => !sum.is_negative(),
            Sign::Positive => sum.is_positive(),
        }
    };
    Ok(rows.iter().all(met).then_some(point))
}

/// Weights that show that no point meets all rows. With them the rows add up
/// to a negative number, or to zero although one of them is positive. Only a
/// row that is zero can have a negative weight.
pub(super) fn refuted(rows: &[Row], left: &mut usize) -> Result<Option<Vec<Q>>> {
    let Some(n) = rows.first().map(|r| r.of.len() - 1) else {
        return Ok(None);
    };
    // Two columns for each row, and one for the negative number.
    let width = 2 * rows.len() + 1;
    charge(left, (n + 2) * (width + 1))?;
    let mut program = vec![vec![Q::zero(); width + 1]; n + 2];
    let mut cost = vec![Q::one(); width + 1];
    for (j, r) in rows.iter().enumerate() {
        for (line, c) in program.iter_mut().zip(&r.of) {
            line[2 * j] = c.clone();
            if r.sign == Sign::Zero {
                line[2 * j + 1] = -c;
            }
        }
        if r.sign == Sign::Positive {
            program[n + 1][2 * j] = Q::one();
        }
    }
    for i in [n, n + 1] {
        program[i][width - 1] = Q::one();
    }
    program[n + 1][width] = Q::one();
    (cost[width - 1], cost[width]) = (Q::zero(), Q::zero());
    let found = cheapest(program, cost, left)?;
    Ok(found.map(|[w, _]| w[..width - 1].chunks(2).map(|w| &w[0] - &w[1]).collect()))
}

impl Problem {
    pub(super) fn affine_row(terms: &Terms, den: &Int, n: usize) -> Vec<Q> {
        let mut row = vec![Q::zero(); n + 1];
        for (m, c) in terms {
            let j = m.iter().position(|&e| e == 1).unwrap_or(n);
            row[j] += Q::new(c.clone(), den.clone());
        }
        row
    }

    /// A row for every affine condition: the equations first, then the
    /// inequalities. The second list says which inequality each row is.
    pub(super) fn affine_rows(&self, left: &mut usize) -> Result<(Vec<Row>, Vec<usize>)> {
        let n = self.vars.len();
        let (mut rows, mut guards) = (vec![], vec![]);
        for (ts, den) in self.rows.iter().filter(|(ts, _)| affine(ts)) {
            let (of, sign) = (Self::affine_row(ts, den, n), Sign::Zero);
            rows.push(Row { of, sign });
        }
        for (i, g) in self.guards.iter().enumerate() {
            let sign = match g.test {
                Test::Positive => Sign::Positive,
                Test::Nonnegative => Sign::Nonnegative,
                _ => continue,
            };
            if affine(&g.terms) {
                let of = Self::affine_row(&g.terms, &g.den, n);
                rows.push(Row { of, sign });
                guards.push(i);
            }
        }
        charge(left, rows.len() * (n + 1))?;
        Ok((rows, guards))
    }

    /// Whether the affine conditions together exclude this value of an affine
    /// target.
    pub(in crate::goal) fn unreachable(&self, value: &Q, left: &mut usize) -> Result<bool> {
        let Some((_, target, den)) = self.target.as_ref().filter(|(_, ts, _)| affine(ts)) else {
            return Ok(false);
        };
        let (mut rows, guards) = self.affine_rows(left)?;
        if guards.is_empty() {
            return Ok(false);
        }
        let n = self.vars.len();
        let mut of = Self::affine_row(target, den, n);
        of[n] -= value;
        rows.push(Row {
            of,
            sign: Sign::Zero,
        });
        Ok(refuted(&rows, left)?.is_some())
    }

    /// A point of the affine space that meets every inequality.
    pub(in crate::goal) fn feasible_point(
        &self,
        origin: &[Q],
        directions: &[Vec<Q>],
        left: &mut usize,
    ) -> Result<Option<Vec<Q>>> {
        let (rows, guards) = self.affine_rows(left)?;
        let n = self.vars.len();
        // Integrality and disequality are checked on the actual point.
        let open = |g: &Guard| matches!(g.test, Test::Positive | Test::Nonnegative);
        if guards.is_empty() || guards.len() < self.guards.iter().filter(|g| open(g)).count() {
            return Ok(None);
        }
        charge(left, guards.len() * (directions.len() + 1) * (n + 1))?;
        let along = |r: &[Q], d: &[Q]| -> Q { r.iter().zip(d).map(|(a, b)| a * b).sum() };
        let rows: Vec<Row> = rows[rows.len() - guards.len()..]
            .iter()
            .map(|r| {
                let of = directions.iter().map(|d| along(&r.of[..n], d));
                let last = along(&r.of[..n], origin) + &r.of[n];
                Row {
                    of: of.chain([last]).collect(),
                    sign: r.sign,
                }
            })
            .collect();
        let Some(t) = inside(&rows, left)? else {
            return Ok(None);
        };
        let mut point = origin[..n].to_vec();
        for (x, v) in t.iter().zip(directions) {
            for (a, b) in point.iter_mut().zip(v) {
                *a += x * b;
            }
        }
        // Witness search can never authorize a missing equation or guard.
        Ok((self.satisfies(&point) && self.admissible(&point, left)?).then_some(point))
    }
}
