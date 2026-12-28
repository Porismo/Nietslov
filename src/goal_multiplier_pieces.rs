//! Exact proofs that one small piece is nonnegative. A piece may use the rows
//! that lie entirely inside it.
use super::{add, constant, spend, support, surd::Surd as Q, times, Poly, System};
use crate::Result;
use std::collections::BTreeMap;

/// What is left of the constant, and the polynomial of each piece. Numbers
/// after the rows give each piece its share of the constant.
pub(super) fn apart(
    parts: &[usize],
    rest: Poly,
    shares: &[(usize, Q)],
) -> (Q, BTreeMap<usize, Poly>) {
    let mut spare = Q::zero();
    let mut pieces: BTreeMap<usize, Poly> = BTreeMap::new();
    for (m, c) in rest {
        match m.first() {
            None => spare = c,
            Some(&(v, _)) => {
                pieces.entry(parts[v]).or_default().insert(m, c);
            }
        }
    }
    for (part, c) in shares {
        spare -= c;
        add(pieces.entry(*part).or_default(), vec![], c.clone());
    }
    (spare, pieces)
}

pub(super) fn nonnegative(
    s: &System,
    rest: Poly,
    shares: &[(usize, Q)],
    left: &mut usize,
) -> Result<bool> {
    let parts = s.parts();
    let (spare, pieces) = apart(&parts, rest, shares);
    if spare.is_negative() {
        return Ok(false);
    }
    let mut known: Vec<Poly> = vec![];
    for (part, p) in pieces {
        // Copies of a piece, such as the coordinates of a point, need one proof.
        let inside = |q: &&Poly| {
            let v = support(q);
            !v.is_empty() && v.iter().all(|&v| parts[v] == part)
        };
        let ids: BTreeMap<usize, usize> = support(&p)
            .into_iter()
            .enumerate()
            .map(|(i, v)| (v, i))
            .collect();
        let shape: Poly = p
            .iter()
            .map(|(m, c)| (m.iter().map(|&(v, k)| (ids[&v], k)).collect(), c.clone()))
            .collect();
        if known.contains(&shape) {
            continue;
        }
        if quadratic(&p, left)? {
            known.push(shape);
            continue;
        }
        let piece = Piece {
            poly: p,
            equal: s.equal.iter().filter(inside).cloned().collect(),
            least: s.least.iter().filter(inside).cloned().collect(),
        };
        if !piece.holds(s, left, 0)? {
            return Ok(false);
        }
    }
    Ok(true)
}

// Complete squares one unknown at a time.
pub(super) fn quadratic(p: &Poly, left: &mut usize) -> Result<bool> {
    if super::degree(p) > 2 {
        return Ok(false);
    }
    let ids: BTreeMap<usize, usize> = support(p)
        .into_iter()
        .enumerate()
        .map(|(i, v)| (v, i + 1))
        .collect();
    let n = ids.len() + 1;
    let half = &Q::one() / &Q::int(2);
    let mut a = vec![vec![Q::zero(); n]; n];
    for (m, c) in p {
        let axes: Vec<_> = m
            .iter()
            .flat_map(|&(v, k)| std::iter::repeat_n(ids[&v], k as usize))
            .collect();
        let (i, j) = match axes[..] {
            [] => (0, 0),
            [i] => (0, i),
            [i, j] => (i, j),
            _ => return Ok(false),
        };
        if i == j {
            a[i][i] += c;
        } else {
            a[i][j] += c * &half;
            a[j][i] += c * &half;
        }
    }
    spend(left, n * n * n)?;
    for k in (0..n).rev() {
        if a[k][k].is_negative() {
            return Ok(false);
        }
        if a[k][k].is_zero() {
            if a[k][..k].iter().any(|x| !x.is_zero()) {
                return Ok(false);
            }
            continue;
        }
        let row = a[k].clone();
        for i in 0..k {
            if row[i].is_zero() {
                continue;
            }
            let f = &row[i] / &row[k];
            for j in 0..k {
                let d = &f * &row[j];
                a[i][j] -= d;
            }
        }
    }
    Ok(true)
}

struct Piece {
    poly: Poly,
    equal: Vec<Poly>,
    least: Vec<Poly>,
}

// Coefficients in one unknown, lowest power first.
pub(super) fn along(p: &Poly, v: usize) -> Vec<Poly> {
    let mut out: Vec<Poly> = vec![];
    for (m, c) in p {
        let k = m.iter().find(|x| x.0 == v).map_or(0, |x| x.1 as usize);
        let rest = m.iter().copied().filter(|x| x.0 != v).collect();
        if out.len() <= k {
            out.resize(k + 1, Poly::new());
        }
        add(&mut out[k], rest, c.clone());
    }
    out
}

// The sign of a polynomial whose terms all agree on the declared domain.
fn sign(s: &System, p: &Poly) -> Option<bool> {
    let strict = |p: &Poly| p.keys().any(|m| m.iter().all(|&(v, _)| s.positive[v]));
    let fixed = p
        .keys()
        .flatten()
        .all(|&(v, k)| s.nonnegative[v] || k % 2 == 0);
    (fixed && strict(p)).then_some(())?;
    if p.values().all(|c| c.is_positive()) {
        Some(true)
    } else if p.values().all(|c| c.is_negative()) {
        Some(false)
    } else {
        None
    }
}

/// A row that gives one unknown as a fraction with a positive divisor.
pub(super) struct Fraction {
    pub unknown: usize,
    pub num: Poly,
    pub den: Poly,
    /// The divisor times the unknown less the numerator is the row, or minus
    /// the row.
    pub plus: bool,
}

impl Fraction {
    pub fn new(s: &System, row: &Poly, unknown: usize) -> Option<Self> {
        let c = along(row, unknown);
        let [rest, by] = &c[..] else { return None };
        let plus = sign(s, by)?;
        let flip = |p: &Poly, on: bool| -> Poly {
            p.iter()
                .map(|(m, c)| (m.clone(), if on { -c } else { c.clone() }))
                .collect()
        };
        Some(Self {
            unknown,
            num: flip(rest, plus),
            den: flip(by, !plus),
            plus,
        })
    }

    /// The same without the unknown, times this power of the divisor.
    pub fn put(&self, p: &Poly, left: &mut usize) -> Result<(usize, Poly)> {
        let parts = along(p, self.unknown);
        let top = parts.len().saturating_sub(1);
        let mut out = Poly::new();
        let mut n = constant(Q::one());
        for (k, part) in parts.iter().enumerate() {
            let mut t = times(part, &n, left)?;
            for _ in k..top {
                t = times(&t, &self.den, left)?;
            }
            super::combine(&mut out, &t, &Q::one());
            n = times(&n, &self.num, left)?;
        }
        Ok((top, out))
    }
}

impl Piece {
    fn holds(&self, s: &System, left: &mut usize, depth: usize) -> Result<bool> {
        spend(left, self.poly.len() + 1)?;
        let vars = support(&self.poly);
        if vars.is_empty() {
            return Ok(self.poly.values().all(|c| !c.is_negative()));
        }
        if depth > 8 {
            return Ok(false);
        }
        // A rule that gives one unknown removes it.
        for (i, row) in self.equal.iter().enumerate() {
            for v in support(row) {
                let Some(by) = Fraction::new(s, row, v) else {
                    continue;
                };
                let mut next = Piece {
                    poly: by.put(&self.poly, left)?.1,
                    equal: vec![],
                    least: vec![],
                };
                for (j, r) in self.equal.iter().enumerate() {
                    if j != i {
                        next.equal.push(by.put(r, left)?.1);
                    }
                }
                for r in &self.least {
                    next.least.push(by.put(r, left)?.1);
                }
                // Its own sign is a condition on the others.
                if s.nonnegative[v] {
                    next.least.push(by.num);
                }
                if next.holds(s, left, depth + 1)? {
                    return Ok(true);
                }
            }
        }
        // An unknown of degree one with only a sign: check both ends.
        for &v in &vars {
            let c = along(&self.poly, v);
            let free = self
                .equal
                .iter()
                .chain(&self.least)
                .all(|r| !support(r).contains(&v));
            if c.len() != 2 || !free || !s.nonnegative[v] {
                continue;
            }
            for p in c {
                let part = Piece {
                    poly: p,
                    equal: self.equal.clone(),
                    least: self.least.clone(),
                };
                if !part.holds(s, left, depth + 1)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if vars.len() == 1 {
            return line(s, *vars.first().unwrap(), self, left);
        }
        Ok(false)
    }
}

pub(super) type Line = Vec<Q>;
fn trim(mut p: Line) -> Line {
    while p.last().is_some_and(Q::is_zero) {
        p.pop();
    }
    p
}
pub(super) fn divide(a: &Line, b: &Line) -> (Line, Line) {
    let mut r = a.clone();
    let mut q = vec![Q::zero(); (a.len() + 1).saturating_sub(b.len())];
    while r.len() >= b.len() {
        let k = r.len() - b.len();
        let c = r.last().unwrap() / b.last().unwrap();
        for (i, x) in b.iter().enumerate() {
            r[k + i] -= &c * x;
        }
        r.pop();
        q[k] = c;
    }
    (trim(q), trim(r))
}
fn gcd(a: &Line, b: &Line) -> Line {
    let (mut a, mut b) = (a.clone(), b.clone());
    while !b.is_empty() {
        let r = divide(&a, &b).1;
        a = b;
        b = r;
    }
    let c = a.last().cloned().unwrap_or_else(Q::one);
    a.into_iter().map(|x| x / &c).collect()
}
fn slope(p: &Line) -> Line {
    trim(
        p.iter()
            .enumerate()
            .skip(1)
            .map(|(k, c)| c * Q::int(k))
            .collect(),
    )
}
pub(super) fn at(p: &Line, x: &Q) -> Q {
    p.iter().rev().fold(Q::zero(), |a, c| a * x + c)
}

// The coefficients of a polynomial in this unknown only.
pub(super) fn read(p: &Poly, v: usize) -> Line {
    let one = |c: &Poly| c.get(&vec![]).cloned().unwrap_or_else(Q::zero);
    trim(along(p, v).iter().map(one).collect())
}

/// The factors of a polynomial that have no multiple root. The first one
/// takes the leading coefficient, and factor k counts k + 1 times.
pub(super) fn factors(mut rest: Line) -> Vec<Line> {
    let g = gcd(&rest, &slope(&rest));
    let mut free = divide(&rest, &g).0;
    rest = g;
    let mut out = vec![];
    while free.len() > 1 {
        let next = gcd(&free, &rest);
        out.push(divide(&free, &next).0);
        rest = divide(&rest, &next).0;
        free = next;
    }
    if out.is_empty() {
        out.push(free);
    }
    out
}

pub(super) fn product(a: &Line, b: &Line) -> Line {
    let mut out = vec![Q::zero(); (a.len() + b.len()).saturating_sub(1)];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out
}

// Is the polynomial nonnegative on the interval that the rows leave?
fn line(s: &System, v: usize, piece: &Piece, left: &mut usize) -> Result<bool> {
    let mut lo = s.nonnegative[v].then(Q::zero);
    let mut hi: Option<Q> = None;
    for r in &piece.least {
        if support(r).into_iter().ne([v]) || super::degree(r) != 1 {
            continue;
        }
        let r = read(r, v);
        let x = -&r[0] / &r[1];
        if r[1].is_positive() {
            lo = Some(lo.map_or(x.clone(), |l| l.max(x)));
        } else {
            hi = Some(hi.map_or(x.clone(), |h| h.min(x)));
        }
    }
    let mut p = read(&piece.poly, v);
    spend(left, p.len().pow(3) * 8 + 1)?;
    if p.is_empty() {
        return Ok(true);
    }
    if let (Some(l), Some(h)) = (&lo, &hi) {
        if l >= h {
            return Ok(l > h || !at(&p, l).is_negative());
        }
    }
    // Strip the ends, then keep the factors of odd multiplicity.
    let mut turn = false;
    for (end, upper) in [(&lo, false), (&hi, true)] {
        if let Some(e) = end {
            while p.len() > 1 && at(&p, e).is_zero() {
                p = divide(&p, &vec![-e, Q::one()]).0;
                turn ^= upper;
            }
        }
    }
    let sample = |k: i64| -> Q {
        let k = Q::int(k);
        match (&lo, &hi) {
            (Some(l), Some(h)) => l + (h - l) / (k + Q::int(2)),
            (Some(l), None) => l + k + Q::one(),
            (None, Some(h)) => h - k - Q::one(),
            (None, None) => k,
        }
    };
    let mut k = 0;
    while at(&p, &sample(k)).is_zero() {
        k += 1;
    }
    if at(&p, &sample(k)).is_negative() != turn {
        return Ok(false);
    }
    let odd = factors(p)
        .iter()
        .step_by(2)
        .fold(vec![Q::one()], |a, b| product(&a, b));
    // Sturm: no sign change may lie strictly inside.
    let mut chain = vec![odd.clone(), slope(&odd)];
    while chain.last().is_some_and(|p| !p.is_empty()) {
        let k = chain.len();
        let r = divide(&chain[k - 2], &chain[k - 1]).1;
        chain.push(r.into_iter().map(|x| -x).collect());
    }
    chain.pop();
    let changes = |signs: Vec<i8>| {
        let s: Vec<_> = signs.into_iter().filter(|x| *x != 0).collect();
        s.windows(2).filter(|w| w[0] != w[1]).count()
    };
    let sgn = |q: &Q| {
        if q.is_zero() {
            0
        } else if q.is_positive() {
            1i8
        } else {
            -1
        }
    };
    let count = |end: &Option<Q>, up: bool| {
        changes(
            chain
                .iter()
                .map(|p| match end {
                    Some(x) => sgn(&at(p, x)),
                    None => {
                        let l = sgn(p.last().unwrap());
                        if up || p.len() % 2 == 1 {
                            l
                        } else {
                            -l
                        }
                    }
                })
                .collect(),
        )
    };
    Ok(count(&lo, false) == count(&hi, true))
}
