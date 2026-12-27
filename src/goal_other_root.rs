//! Count the whole solutions in a box of a polynomial equation in which
//! every unknown appears squared, with a constant coefficient on its square
//! that divides its other coefficients. The two values of one unknown then
//! add up to a polynomial in the others, so the other value leads from one
//! solution to another. Steps that make a solution smaller end at one where
//! none does. Cutting the box finds all of those, and climbing back from
//! them, step by step inside the box, finds every other solution.
use super::{Answer, Predicate, Problem, Result, Q};
use crate::goal::ResourceUsage;
use num_integer::Roots;
use num_traits::{ToPrimitive, Zero};
use std::cmp::Ordering;
use std::collections::HashSet;

const LIMIT: &str = "other root arithmetic limit";
const EXHAUSTED: &str = "budget exhausted";

/// Integer coefficients by exponents.
type Poly = Vec<(Vec<u32>, i128)>;

pub(in crate::goal) struct Steps {
    ranges: Vec<(i128, i128)>,
    row: usize,
    filters: Vec<Predicate>,
    poly: Poly,
    /// For each unknown, the sum of its two values, and their product
    /// times the size of the coefficient on its square.
    sums: Vec<Poly>,
    products: Vec<(Poly, i128)>,
    /// For each unknown, so many times the square of the distance of its two
    /// values, and how many times.
    gaps: Vec<(Poly, i128)>,
    /// Interchangeable unknowns over the same range.
    same: bool,
}

fn charge(left: &mut usize) -> Result<()> {
    *left = left.checked_sub(1).ok_or(EXHAUSTED)?;
    Ok(())
}

fn equations(f: &Predicate, out: &mut Vec<usize>) {
    match f {
        Predicate::All(xs) => xs.iter().for_each(|x| equations(x, out)),
        Predicate::Atom(i, "=") => out.push(*i),
        _ => {}
    }
}

fn power(x: i128, k: u32) -> Result<i128> {
    x.checked_pow(k).ok_or_else(|| LIMIT.into())
}

fn monomial(m: &[u32], c: i128, x: &[i128]) -> Result<i128> {
    m.iter().zip(x).try_fold(c, |v, (&k, &t)| {
        v.checked_mul(power(t, k)?).ok_or_else(|| LIMIT.into())
    })
}

fn at(p: &Poly, x: &[i128]) -> Result<i128> {
    p.iter().try_fold(0i128, |s, (m, c)| {
        s.checked_add(monomial(m, *c, x)?)
            .ok_or_else(|| LIMIT.into())
    })
}

/// The least and the greatest value over a box of positive numbers, where
/// every monomial grows with each unknown.
fn span(p: &Poly, lo: &[i128], hi: &[i128]) -> Result<(i128, i128)> {
    let (mut a, mut b) = (0i128, 0i128);
    for (m, c) in p {
        let (small, large) = (monomial(m, *c, lo)?, monomial(m, *c, hi)?);
        let (low, high) = if *c > 0 {
            (small, large)
        } else {
            (large, small)
        };
        a = a.checked_add(low).ok_or(LIMIT)?;
        b = b.checked_add(high).ok_or(LIMIT)?;
    }
    Ok((a, b))
}

/// One more term. Equal powers are added up.
fn push(p: &mut Poly, m: Vec<u32>, c: i128) -> Option<()> {
    match p.iter_mut().find(|t| t.0 == m) {
        Some(t) => t.1 = t.1.checked_add(c)?,
        None => p.push((m, c)),
    }
    Some(())
}

/// Two values with this sum and, times k, this product. The square of their
/// distance times k.
fn gap(sum: &Poly, (product, k): &(Poly, i128)) -> Option<(Poly, i128)> {
    let mut out = vec![];
    for (a, x) in sum {
        for (b, y) in sum {
            let m = a.iter().zip(b).map(|(i, j)| i + j).collect();
            push(&mut out, m, k.checked_mul(*x)?.checked_mul(*y)?)?;
        }
    }
    for (m, c) in product {
        push(&mut out, m.clone(), c.checked_mul(-4)?)?;
    }
    Some((out, *k))
}

/// The polynomial on a box, with every unknown put in that has one value there.
fn settled(p: &Poly, lo: &[i128], hi: &[i128]) -> Option<Poly> {
    let mut out = vec![];
    for (m, c) in p {
        let (mut m, mut c) = (m.clone(), *c);
        for (j, k) in m.iter_mut().enumerate().filter(|(j, _)| lo[*j] == hi[*j]) {
            c = c.checked_mul(lo[j].checked_pow(std::mem::take(k))?)?;
        }
        push(&mut out, m, c)?;
    }
    Some(out)
}

fn swapped(p: &Poly, i: usize) -> Poly {
    let mut q: Poly = p
        .iter()
        .map(|(m, c)| {
            let mut m = m.clone();
            m.swap(i, i + 1);
            (m, *c)
        })
        .collect();
    q.sort();
    q
}

impl Steps {
    pub(super) fn compile(p: &Problem, domains: &[&str], filters: Vec<Predicate>) -> Option<Self> {
        let n = domains.len();
        if !(1..=8).contains(&n) {
            return None;
        }
        let ranges = domains
            .iter()
            .map(|s| {
                let (lo, hi) = s.split_once("..")?;
                let a = lo.trim().parse::<i64>().ok()?;
                let b = hi.trim().parse::<i64>().ok()?;
                (a > 0 && a <= b).then_some((a.into(), b.into()))
            })
            .collect::<Option<Vec<(i128, i128)>>>()?;
        let mut rows = vec![];
        filters.iter().for_each(|f| equations(f, &mut rows));
        rows.into_iter().find_map(|row| Self::steps(p, row, n)).map(
            |(row, poly, sums, products)| {
                let mut sorted = poly.clone();
                sorted.sort();
                let same = ranges.windows(2).all(|w| w[0] == w[1])
                    && (0..n - 1).all(|i| swapped(&sorted, i) == sorted);
                let gaps = sums.iter().zip(&products);
                Self {
                    ranges,
                    row,
                    filters,
                    gaps: gaps.filter_map(|(s, q)| gap(s, q)).collect(),
                    poly,
                    sums,
                    products,
                    same,
                }
            },
        )
    }

    #[allow(clippy::type_complexity)]
    fn steps(
        p: &Problem,
        row: usize,
        n: usize,
    ) -> Option<(usize, Poly, Vec<Poly>, Vec<(Poly, i128)>)> {
        let poly = p.rows.get(row)?.0.iter().map(|(m, c)| {
            let m = m
                .iter()
                .map(|&k| u32::try_from(k).ok())
                .collect::<Option<Vec<_>>>()?;
            (m.len() == n).then_some((m, c.to_i128()?))
        });
        let poly = poly.collect::<Option<Poly>>()?;
        let (mut sums, mut products) = (vec![], vec![]);
        for i in 0..n {
            // The square must stand alone, with a constant coefficient.
            let square = |m: &[u32]| m[i] == 2 && m.iter().map(|&k| u64::from(k)).sum::<u64>() == 2;
            let a = poly.iter().find(|(m, _)| square(m))?.1;
            if a == 0
                || poly
                    .iter()
                    .any(|(m, _)| m[i] > 2 || m[i] == 2 && !square(m))
            {
                return None;
            }
            let lower = |m: &[u32]| {
                let mut m = m.to_vec();
                m[i] = 0;
                m
            };
            let sum = poly.iter().filter(|(m, _)| m[i] == 1).map(|(m, c)| {
                let s = c.checked_neg()?.checked_div(a)?;
                (c.checked_rem(a)? == 0).then(|| (lower(m), s))
            });
            sums.push(sum.collect::<Option<Poly>>()?);
            let product = poly.iter().filter(|(m, _)| m[i] == 0);
            let product = product.map(|(m, c)| Some((m.clone(), c.checked_mul(a.signum())?)));
            products.push((product.collect::<Option<Poly>>()?, a.checked_abs()?));
        }
        Some((row, poly, sums, products))
    }

    pub(super) fn count(
        &self,
        p: &Problem,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<Answer> {
        let mut seen = HashSet::new();
        let mut todo = vec![];
        let mut tables = usage.tables();
        let size = std::mem::size_of::<Vec<i128>>() + 16 * self.ranges.len();
        let mut add = |x: Vec<i128>, todo: &mut Vec<Vec<i128>>| -> Result<()> {
            if !seen.contains(&x) {
                tables.reserve(size)?;
                seen.insert(x.clone());
                todo.push(x);
            }
            Ok(())
        };
        for x in self.lowest(left)? {
            if self.same {
                for x in permutations(&x, left)? {
                    add(x, &mut todo)?;
                }
            } else {
                add(x, &mut todo)?;
            }
        }
        let mut count = 0u64;
        while let Some(x) = todo.pop() {
            charge(left)?;
            if self.accepts(p, &x) {
                count += 1;
            }
            for (i, s) in self.sums.iter().enumerate() {
                charge(left)?;
                let y = at(s, &x)?.checked_sub(x[i]).ok_or(LIMIT)?;
                let (lo, hi) = self.ranges[i];
                if y != x[i] && lo <= y && y <= hi {
                    let mut z = x.clone();
                    z[i] = y;
                    add(z, &mut todo)?;
                }
            }
        }
        Ok(Answer::Count {
            count: count.to_string(),
        })
    }

    fn accepts(&self, p: &Problem, x: &[i128]) -> bool {
        let values: Vec<_> = x.iter().map(|&t| Q::from_integer(t.into())).collect();
        let compare = |i: usize| {
            if i == self.row {
                return Ordering::Equal;
            }
            Problem::evaluate_terms(&p.rows[i].0, &values).cmp(&Q::zero())
        };
        self.filters.iter().all(|f| f.test(&compare))
    }

    /// Every solution in the box without a step down inside it, among
    /// others, and if the unknowns are interchangeable only sorted ones.
    fn lowest(&self, left: &mut usize) -> Result<Vec<Vec<i128>>> {
        let (lo, hi): (Vec<_>, Vec<_>) = self.ranges.iter().copied().unzip();
        let mut todo = vec![(lo, hi)];
        let mut out = vec![];
        while let Some((mut lo, mut hi)) = todo.pop() {
            charge(left)?;
            if self.same {
                for j in 1..lo.len() {
                    lo[j] = lo[j].max(lo[j - 1]);
                }
                for j in (1..hi.len()).rev() {
                    hi[j - 1] = hi[j - 1].min(hi[j]);
                }
            }
            if lo.iter().zip(&hi).any(|(a, b)| a > b) {
                continue;
            }
            let (low, high) = span(&self.poly, &lo, &hi)?;
            if low > 0 || high < 0 || self.apart(&lo, &hi) || self.descends(&lo, &hi)? {
                continue;
            }
            if lo == hi {
                if at(&self.poly, &lo)? == 0 {
                    out.push(lo);
                }
                continue;
            }
            // Halve the widest ratio, so that large ranges shrink fast.
            let j = (0..lo.len())
                .filter(|&j| hi[j] > lo[j])
                .max_by(|&j, &k| (hi[j] * lo[k]).cmp(&(hi[k] * lo[j])))
                .ok_or(LIMIT)?;
            let mid = lo[j].max((hi[j] - 1).min((lo[j].checked_mul(hi[j]).ok_or(LIMIT)?).sqrt()));
            let (mut left_hi, mut right_lo) = (hi.clone(), lo.clone());
            left_hi[j] = mid;
            right_lo[j] = mid + 1;
            todo.push((lo, left_hi));
            todo.push((right_lo, hi));
        }
        Ok(out)
    }

    /// Is there an unknown without a whole value in the box? The square of the
    /// distance of its two values depends on the others alone. It is never
    /// negative, and if the box leaves it one value, that is a square.
    fn apart(&self, lo: &[i128], hi: &[i128]) -> bool {
        self.gaps.iter().any(|(gap, k)| {
            let gap = settled(gap, lo, hi);
            // Beyond the arithmetic nothing is known.
            let Some(Ok((low, high))) = gap.map(|g| span(&g, lo, hi)) else {
                return false;
            };
            let square = || high % k == 0 && (high / k).sqrt().pow(2) == high / k;
            high < 0 || low == high && !square()
        })
    }

    /// Does every point of the box have a smaller other value of some
    /// unknown, still inside the range?
    fn descends(&self, lo: &[i128], hi: &[i128]) -> Result<bool> {
        for (i, (s, (q, k))) in self.sums.iter().zip(&self.products).enumerate() {
            let (s_low, s_high) = span(s, lo, hi)?;
            let (q_low, q_high) = span(q, lo, hi)?;
            let floor = self.ranges[i].0;
            // The other value is s - x, and x times it is q / k.
            let square = lo[i]
                .checked_mul(lo[i])
                .and_then(|v| v.checked_mul(*k))
                .ok_or(LIMIT)?;
            let smaller = s_high < 2 * lo[i] || q_high < square;
            let inside = s_low.checked_sub(hi[i]).ok_or(LIMIT)? >= floor || floor == 1 && q_low > 0;
            if smaller && inside {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// Every distinct order of the values.
fn permutations(x: &[i128], left: &mut usize) -> Result<Vec<Vec<i128>>> {
    let mut x = x.to_vec();
    x.sort_unstable();
    let mut out = vec![x.clone()];
    // The next order in turn, until the values fall.
    loop {
        charge(left)?;
        let Some(i) = (1..x.len()).rev().find(|&i| x[i - 1] < x[i]) else {
            return Ok(out);
        };
        let j = (i..x.len()).rev().find(|&j| x[j] > x[i - 1]).ok_or(LIMIT)?;
        x.swap(i - 1, j);
        x[i..].reverse();
        out.push(x.clone());
    }
}
