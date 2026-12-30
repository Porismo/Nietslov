//! Exact real algebraic numbers.
//!
//! Polynomials are factored into primitive irreducibles before isolation so
//! rational roots are exact immediately and every irrational `Real` carries
//! its minimal polynomial. Real roots of each irreducible factor are isolated
//! using Vincent-Collins-Akritas (1976) Descartes sign-variation subdivision
//! (pure bit-shifts and `+1` Taylor shifts, zero Sturm chain swell).
use super::{feasible::charge, Int, Q};
use crate::{
    goal::AlgebraicNumber,
    questions::{divide, primitive, Poly},
    Result,
};
use num_integer::{Integer, Roots};
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;

pub(in crate::goal) fn trim(mut p: Poly) -> Poly {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
    p
}

pub(in crate::goal) fn derivative(p: &[Int]) -> Poly {
    let terms = p.iter().enumerate().skip(1);
    terms.map(|(i, c)| c * Int::from(i)).collect()
}

pub(super) fn product(a: &[Int], b: &[Int]) -> Poly {
    let mut out = vec![Int::zero(); (a.len() + b.len()).saturating_sub(1)];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    trim(out)
}

/// x*a - y*b.
pub(super) fn difference(x: &Int, a: &[Int], y: &Int, b: &[Int]) -> Poly {
    let mut out = vec![Int::zero(); a.len().max(b.len())];
    for (o, c) in out.iter_mut().zip(a) {
        *o += x * c;
    }
    for (o, c) in out.iter_mut().zip(b) {
        *o -= y * c;
    }
    trim(out)
}

pub(super) fn words(x: &Int) -> usize {
    1 + x.bits() as usize / 64
}

pub(super) fn longest(p: &[Int]) -> usize {
    p.iter().map(words).max().unwrap_or(1)
}

/// The work of evaluating a polynomial, one unit for short numbers.
pub(super) fn effort(p: &[Int], x: &Q) -> usize {
    let point = words(x.numer()).max(words(x.denom()));
    let steps = p.len().saturating_mul(point);
    1 + steps.saturating_mul(p.len() * (point + longest(p))) / 32768
}

// The value at a/b times the power of b that clears its denominator.
fn scaled(p: &[Int], x: &Q) -> Int {
    let mut power = Int::one();
    p.iter().rev().fold(Int::zero(), |v, c| {
        let v = v * x.numer() + c * &power;
        power *= x.denom();
        v
    })
}

fn clearing(p: &[Int], den: &Int) -> Int {
    den.pow(p.len().saturating_sub(1) as u32)
}

pub(in crate::goal) fn at(p: &[Int], x: &Q) -> Q {
    Q::new(scaled(p, x), clearing(p, x.denom()))
}

pub(in crate::goal) fn sign(p: &[Int], x: &Q) -> i8 {
    scaled(p, x).cmp(&Int::zero()) as i8
}

/// The greatest common divisor, primitive with a positive leading coefficient.
/// Delegates to the unified HEUGCD / multi-prime CRT univariate GCD engine.
pub(in crate::goal) fn shared(a: &[Int], b: &[Int], left: &mut usize) -> Result<Poly> {
    crate::goal::factor::gcd_univariate(a, b, left)
}

/// Drop every factor that the second polynomial has too.
pub(in crate::goal) fn without(p: Poly, q: &[Int], left: &mut usize) -> Result<Poly> {
    let g = shared(&p, q, left)?;
    if g.len() < 2 {
        return Ok(p);
    }
    divide(&p, &g).ok_or_else(|| "inexact polynomial division".into())
}

/// `lower` itself if both ends agree. Otherwise an irrational number, the
/// only root of its irreducible primitive minimal polynomial strictly between
/// `lower` and `upper`.
#[derive(Clone, Debug)]
pub(in crate::goal) struct Real {
    pub poly: Poly,
    pub lower: Q,
    pub upper: Q,
}

impl From<Q> for Real {
    fn from(x: Q) -> Self {
        Self {
            poly: vec![-x.numer(), x.denom().clone()],
            lower: x.clone(),
            upper: x,
        }
    }
}

impl Real {
    pub fn exact(&self) -> Option<&Q> {
        (self.lower == self.upper).then_some(&self.lower)
    }

    pub fn refine(&mut self, left: &mut usize) -> Result<()> {
        if self.exact().is_some() {
            return Ok(());
        }
        let mid = (&self.lower + &self.upper) / Int::from(2);
        charge(left, effort(&self.poly, &mid))?;
        let first = match sign(&self.poly, &self.lower) {
            0 => sign(&derivative(&self.poly), &self.lower),
            s => s,
        };
        match sign(&self.poly, &mid) {
            0 => *self = mid.into(),
            s if s == first => self.lower = mid,
            _ => self.upper = mid,
        }
        Ok(())
    }

    pub fn compare(&mut self, other: &mut Self, left: &mut usize) -> Result<Ordering> {
        if let (Some(a), Some(b)) = (self.exact(), other.exact()) {
            return Ok(a.cmp(b));
        }
        let mut distinct = false;
        loop {
            if self.upper <= other.lower {
                return Ok(Ordering::Less);
            }
            if other.upper <= self.lower {
                return Ok(Ordering::Greater);
            }
            if !distinct {
                // Both irrational Reals carry their irreducible primitive minimal polynomial.
                // Equal irrationals must share the exact same minimal polynomial AND have a
                // sign change on the overlap interval (irreducible deg >= 2 never vanishes at Q).
                if self.exact().is_none() && other.exact().is_none() && self.poly == other.poly {
                    let lo = (&self.lower).max(&other.lower);
                    let hi = (&self.upper).min(&other.upper);
                    charge(left, effort(&self.poly, lo) + effort(&self.poly, hi))?;
                    if sign(&self.poly, lo) * sign(&self.poly, hi) < 0 {
                        return Ok(Ordering::Equal);
                    }
                }
                distinct = true;
            }
            self.refine(left)?;
            other.refine(left)?;
        }
    }

    /// Whether the number is a root of the polynomial.
    /// For an irrational `Real` with irreducible primitive `self.poly`, this is
    /// an exact Gauss-lemma divisibility check with zero Sturm chains or GCDs.
    pub fn root_of(&self, p: &[Int], left: &mut usize) -> Result<bool> {
        if let Some(x) = self.exact() {
            return Ok(sign(p, x) == 0);
        }
        let p = trim(p.to_vec());
        if p.is_empty() {
            return Ok(true);
        }
        if p.len() < self.poly.len() {
            return Ok(false);
        }
        let cost = 1 + (p.len() * self.poly.len() * longest(&p) * longest(&self.poly)) / 1024;
        charge(left, cost)?;
        Ok(divide(&p, &self.poly).is_some())
    }

    /// A rational strictly between two numbers in increasing order.
    pub fn between(&mut self, other: &mut Self, left: &mut usize) -> Result<Q> {
        loop {
            if self.upper < other.lower {
                return Ok((&self.upper + &other.lower) / Int::from(2));
            }
            if self.upper == other.lower && self.exact().is_none() && other.exact().is_none() {
                return Ok(self.upper.clone());
            }
            self.refine(left)?;
            other.refine(left)?;
        }
    }

    /// The greatest integer that is not greater.
    pub fn floor(&mut self, left: &mut usize) -> Result<Int> {
        while self.exact().is_none() && self.lower.floor() + Q::one() < self.upper {
            self.refine(left)?;
        }
        Ok(self.lower.floor().to_integer())
    }

    /// scale*x + shift for a nonzero scale.
    pub fn moved(&self, scale: &Q, shift: &Q) -> Self {
        let ends = [&self.lower, &self.upper].map(|x| x * scale + shift);
        if self.exact().is_some() {
            return ends[0].clone().into();
        }
        // Horner in (y - shift)/scale, cleared of denominators.
        let mut p: Vec<Q> = vec![];
        for c in self.poly.iter().rev() {
            let mut next = vec![Q::zero(); p.len() + 1];
            for (i, x) in p.iter().enumerate() {
                next[i + 1] += x / scale;
                next[i] -= x * shift / scale;
            }
            next[0] += c;
            p = next;
        }
        let den = p.iter().fold(Int::one(), |a, x| a.lcm(x.denom()));
        let [a, b] = ends;
        Self {
            poly: primitive(p.iter().map(|x| (x * &den).to_integer()).collect()),
            lower: a.clone().min(b.clone()),
            upper: a.max(b),
        }
    }

    /// Refine the interval enough to read off six decimals.
    pub fn narrow(mut self, left: &mut usize) -> Result<Self> {
        while &self.upper - &self.lower > Q::new(Int::one(), Int::from(1_000_000)) {
            self.refine(left)?;
        }
        Ok(self)
    }

    /// Closed text for a rational number or a quadratic irrational.
    pub fn text(&self) -> Option<String> {
        if let Some(x) = self.exact() {
            return Some(x.to_string());
        }
        let [c, b, a] = self.poly.as_slice() else {
            return None;
        };
        // (-b ± s√r)/(2a) with a squarefree r as far as small primes tell.
        let mut r = b * b - Int::from(4) * a * c;
        let mut s = Int::one();
        for q in (2..1000).map(Int::from) {
            let square = &q * &q;
            while r.is_multiple_of(&square) {
                r /= &square;
                s *= &q;
            }
        }
        let root = Roots::sqrt(&r);
        if &root * &root == r {
            return None;
        }
        let (mut shift, mut den) = (-b, Int::from(2) * a);
        let g = shift.gcd(&den).gcd(&s);
        shift /= &g;
        den /= &g;
        s /= &g;
        // The center separates the two roots.
        let center = Q::new(shift.clone(), den.clone());
        let mut x = self.clone();
        let mut left = 1 << 12;
        while x.lower < center && center < x.upper {
            x.refine(&mut left).ok()?;
        }
        let minus = x.upper <= center;
        let radical = if s.is_one() {
            format!("sqrt({r})")
        } else {
            format!("{s}*sqrt({r})")
        };
        let sum = match (shift.is_zero(), minus) {
            (true, false) => radical,
            (true, true) => format!("-{radical}"),
            (false, false) => format!("{shift}+{radical}"),
            (false, true) => format!("{shift}-{radical}"),
        };
        Some(if den.is_one() {
            sum
        } else if shift.is_zero() {
            format!("{sum}/{den}")
        } else {
            format!("({sum})/{den}")
        })
    }
}

// The center c and the polynomial h with p(x) = h((x - c)^2), if there is one.
fn halved(p: &[Int]) -> Option<(Q, Poly)> {
    let n = p.len() - 1;
    if n < 2 || n % 2 == 1 {
        return None;
    }
    let center = Q::new(-&p[n - 1], &p[n] * Int::from(n));
    let whole = Real {
        poly: p.to_vec(),
        lower: Q::zero(),
        upper: Q::one(),
    };
    let even = whole.moved(&Q::one(), &-&center).poly;
    let odd = even.iter().skip(1).step_by(2);
    (odd.clone().all(Zero::is_zero)).then(|| (center, even.into_iter().step_by(2).collect()))
}

impl Real {
    /// The number in square roots, if they suffice.
    pub fn closed(&self, left: &mut usize) -> Result<Option<String>> {
        if let Some(text) = self.text() {
            return Ok(Some(text));
        }
        let Some((center, half)) = halved(&self.poly) else {
            return Ok(None);
        };
        // The square of the distance to the center is one of these roots.
        let mut x = self.moved(&Q::one(), &-&center);
        let mut squares = roots(&half, left)?;
        let square = loop {
            let ends = [&x.lower * &x.lower, &x.upper * &x.upper];
            let (lo, hi) = (ends.iter().min().unwrap(), ends.iter().max().unwrap());
            let apart = x.lower.is_positive() || x.upper.is_negative();
            let mut near = (squares.iter()).filter(|y| y.lower <= *hi && *lo <= y.upper);
            if let (true, Some(y), None) = (apart, near.next(), near.next()) {
                break y.clone();
            }
            x.refine(left)?;
            for y in &mut squares {
                y.refine(left)?;
            }
        };
        let sign = if x.upper.is_positive() { "+" } else { "-" };
        Ok(square.closed(left)?.map(|s| match center.is_zero() {
            true => format!("{}sqrt({s})", sign.trim_start_matches('+')),
            false => format!("{center}{sign}sqrt({s})"),
        }))
    }

    /// The number as an answer states it.
    pub fn number(self, left: &mut usize) -> Result<AlgebraicNumber> {
        let x = self.narrow(left)?;
        Ok(AlgebraicNumber {
            closed: x.closed(left)?,
            polynomial: x.poly.iter().map(ToString::to_string).collect(),
            lower: x.lower.to_string(),
            upper: x.upper.to_string(),
        })
    }
}

/// In-place Ruffini-Horner Taylor shift `p(t) -> p(t + 1)` using pure additions.
fn shift_plus_one(p: &mut [Int]) {
    let d = p.len().saturating_sub(1);
    for i in 0..d {
        for j in (i..d).rev() {
            let next = p[j + 1].clone();
            p[j] += next;
        }
    }
}

/// Remove the maximal shared power of 2 from all nonzero coefficients of `p`.
fn strip_twos(p: &mut [Int]) {
    let mut min_tz = u64::MAX;
    for c in p.iter() {
        if let Some(tz) = c.trailing_zeros() {
            min_tz = min_tz.min(tz);
            if min_tz == 0 {
                return;
            }
        }
    }
    if min_tz > 0 && min_tz < u64::MAX {
        let shift = min_tz as usize;
        for c in p.iter_mut() {
            if !c.is_zero() {
                *c >>= shift;
            }
        }
    }
}

/// Descartes sign variations of `(t + 1)^d * h(1 / (t + 1))`, bounding the number
/// of roots of `h` in `(0, 1)` (exact when `0` or `1` for squarefree `h` with `h(0), h(1) != 0`).
fn variations_01(h: &[Int]) -> usize {
    let mut r: Vec<Int> = h.iter().rev().cloned().collect();
    shift_plus_one(&mut r);
    let mut prev = 0i8;
    let mut changes = 0usize;
    for c in &r {
        let s = c.cmp(&Int::zero()) as i8;
        if s != 0 {
            if prev != 0 && s != prev {
                changes += 1;
            }
            prev = s;
        }
    }
    changes
}

/// Tight power-of-2 Fujiwara upper bound exponent `k` such that every positive
/// real root of `f` lies strictly below `2^k`.
fn bound_exp(f: &[Int]) -> usize {
    let d = f.len() - 1;
    let lc_bits = f[d].bits() as usize;
    let mut k = 0usize;
    for (i, c) in f[..d].iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        // Require 2 * |c| < |lc| * (2^(k-1))^(d - i), guaranteeing sum_{i<d} |c_i/lc| B^{i-d} < 1.
        let gap = d - i;
        let num_bits = c.bits() as usize + 2;
        let diff = num_bits.saturating_sub(lc_bits);
        let needed = 1 + diff.div_ceil(gap);
        k = k.max(needed);
    }
    k
}

fn dyadic_q(num: Int, shift_exp: i64) -> Q {
    if shift_exp >= 0 {
        Q::from_integer(num << (shift_exp as usize))
    } else {
        Q::new(num, Int::one() << ((-shift_exp) as usize))
    }
}

/// Isolate all positive real roots of a primitive irreducible polynomial `f` of
/// degree `>= 2` (so `f(q) != 0` for all `q ∈ Q`) via Vincent-Collins-Akritas (1976).
fn isolate_positive_irreducible(f: &[Int], left: &mut usize) -> Result<Vec<(Q, Q)>> {
    let d = f.len() - 1;
    // Quick Descartes check on f itself: 0 sign variations => 0 positive roots.
    {
        let mut prev = 0i8;
        let mut v = 0usize;
        for c in f {
            let s = c.cmp(&Int::zero()) as i8;
            if s != 0 {
                if prev != 0 && s != prev {
                    v += 1;
                }
                prev = s;
            }
        }
        if v == 0 {
            return Ok(vec![]);
        }
    }
    let k = bound_exp(f);
    let mut h0: Poly = f.iter().enumerate().map(|(i, c)| c << (k * i)).collect();
    strip_twos(&mut h0);

    let mut out = Vec::new();
    // Stack holds `(h, a, depth)` representing interval `(a * 2^(k - depth), (a + 1) * 2^(k - depth))`.
    let mut stack: Vec<(Poly, Int, usize)> = vec![(h0, Int::zero(), 0)];
    while let Some((h, a, depth)) = stack.pop() {
        charge(left, 1 + (d * d * longest(&h)) / 1024)?;
        let v = variations_01(&h);
        if v == 0 {
            continue;
        }
        if v == 1 {
            let exp = (k as i64) - (depth as i64);
            let lo = dyadic_q(a.clone(), exp);
            let hi = dyadic_q(a + Int::one(), exp);
            out.push((lo, hi));
            continue;
        }
        // Bisect (0, 1) into (0, 1/2) and (1/2, 1) with pure shifts and additions.
        let mut h_left: Poly = h.iter().enumerate().map(|(i, c)| c << (d - i)).collect();
        let mut h_right = h_left.clone();
        shift_plus_one(&mut h_right);
        strip_twos(&mut h_left);
        strip_twos(&mut h_right);
        let a2 = a << 1;
        // Push right child first so DFS pops left-to-right (sorted ascending!).
        stack.push((h_right, &a2 + Int::one(), depth + 1));
        stack.push((h_left, a2, depth + 1));
    }
    Ok(out)
}

/// Isolate all real roots of an irreducible primitive `f` of degree `>= 2`.
fn isolate_irreducible(f: Poly, left: &mut usize) -> Result<Vec<Real>> {
    // Negative roots of f(x) are negated positive roots of f(-x).
    let neg_f: Poly = f
        .iter()
        .enumerate()
        .map(|(i, c)| if i % 2 == 1 { -c } else { c.clone() })
        .collect();
    let neg_intervals = isolate_positive_irreducible(&neg_f, left)?;
    let pos_intervals = isolate_positive_irreducible(&f, left)?;
    let mut out = Vec::with_capacity(neg_intervals.len() + pos_intervals.len());
    for (lo, hi) in neg_intervals.into_iter().rev() {
        out.push(Real {
            poly: f.clone(),
            lower: -hi,
            upper: -lo,
        });
    }
    for (lo, hi) in pos_intervals {
        out.push(Real {
            poly: f.clone(),
            lower: lo,
            upper: hi,
        });
    }
    Ok(out)
}

/// Every real root in increasing order, each carrying its irreducible primitive
/// minimal polynomial.
pub(in crate::goal) fn roots(p: &[Int], left: &mut usize) -> Result<Vec<Real>> {
    let p = primitive(trim(p.to_vec()));
    if p.len() < 2 {
        return Ok(vec![]);
    }
    charge(left, 1)?;
    let (_, factors) = crate::goal::factor::factor_univariate(&p, left)?;
    let mut out: Vec<Real> = Vec::new();
    for (f, _mult) in factors {
        if f.len() == 2 {
            // Linear factor f[1]*x + f[0] -> exact rational root -f[0] / f[1].
            out.push(Real::from(Q::new(-&f[0], f[1].clone())));
        } else if f.len() > 2 {
            out.extend(isolate_irreducible(f, left)?);
        }
    }
    // Sort distinct irreducible roots without redundant Sturm chains.
    // Insertion sort with exact `compare` handles overlapping intervals of distinct factors cleanly.
    let mut sorted: Vec<Real> = Vec::with_capacity(out.len());
    for mut x in out {
        let mut idx = sorted.len();
        while idx > 0 {
            if x.compare(&mut sorted[idx - 1], left)?.is_lt() {
                idx -= 1;
            } else {
                break;
            }
        }
        sorted.insert(idx, x);
    }
    Ok(sorted)
}

/// Every real root in increasing order, without a value if it is irrational.
pub(in crate::goal) fn real_roots(p: &[Int], left: &mut usize) -> Result<Vec<Option<Q>>> {
    Ok(roots(p, left)?.iter().map(|x| x.exact().cloned()).collect())
}

/// The values of a polynomial on an interval lie between these two. Over
/// a common denominator d the steps stay in integers: after k steps the
/// ends are the value times d^(k-1).
pub(in crate::goal) fn range(p: &[Int], lo: &Q, hi: &Q) -> (Q, Q) {
    let d = lo.denom().lcm(hi.denom());
    let [l, h] = [lo, hi].map(|x| x.numer() * (&d / x.denom()));
    let (mut a, mut b, mut power) = (Int::zero(), Int::zero(), Int::one());
    for c in p.iter().rev() {
        let ends = [&a * &l, &a * &h, &b * &l, &b * &h];
        let shift = c * &power;
        a = ends.iter().min().unwrap() + &shift;
        b = ends.iter().max().unwrap() + &shift;
        power *= &d;
    }
    let scale = clearing(p, &d);
    (Q::new(a, scale.clone()), Q::new(b, scale))
}
