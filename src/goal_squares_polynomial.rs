//! Sparse polynomials in at most 32 unknowns. Two integers hold a byte for
//! every exponent, so a product of monomials is two additions.
use crate::{Rational as Q, Result};
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::{
    cmp::Ordering,
    collections::{btree_map::Entry, BTreeMap},
};

pub(in crate::goal) const WIDTH: usize = 32;
pub(in crate::goal) const DEGREE: u32 = 60;
const SIDE: usize = 16;
// Every second byte.
const LANES: u128 = u128::MAX / 0xffff * 0xff;
const GUARD: u128 = u128::MAX / 0xffff * 0x100;
const BAD: &str = "invalid polynomial";

#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub(in crate::goal) struct Monomial([u128; 2]);

impl Monomial {
    pub const ONE: Self = Self([0; 2]);
    pub fn power(i: usize, k: u32) -> Self {
        let mut m = Self::ONE;
        m.0[i / SIDE] = u128::from(k) << (8 * (i % SIDE));
        m
    }
    pub fn get(self, i: usize) -> u32 {
        (self.0[i / SIDE] >> (8 * (i % SIDE))) as u32 & 0xff
    }
    pub fn degree(self) -> u32 {
        let sum: u128 = self.0.iter().map(|w| (w & LANES) + (w >> 8 & LANES)).sum();
        (sum.wrapping_mul(GUARD >> 8) >> 112) as u32
    }
    pub fn times(self, o: Self) -> Self {
        Self([self.0[0] + o.0[0], self.0[1] + o.0[1]])
    }
    pub fn over(self, o: Self) -> Self {
        Self([self.0[0] - o.0[0], self.0[1] - o.0[1]])
    }
    pub fn divides(self, o: Self) -> bool {
        // A larger exponent borrows the guard bit above its byte.
        let fits = |a: u128, b: u128| ((b & LANES | GUARD) - (a & LANES)) & GUARD == GUARD;
        self.0.iter().zip(&o.0).all(|(a, b)| fits(*a, *b) && fits(a >> 8, b >> 8))
    }
    pub fn join(self, o: Self) -> Self {
        o.powers().fold(self, |m, (i, k)| m.times(Self::power(i, k.saturating_sub(m.get(i)))))
    }
    /// The exponents modulo two.
    pub fn signs(self) -> u32 {
        self.powers().fold(0, |g, (i, k)| g | (k & 1) << i)
    }
    pub fn powers(self) -> impl Iterator<Item = (usize, u32)> {
        let mut rest = self.0;
        std::iter::from_fn(move || {
            let w = rest.iter().position(|w| *w != 0)?;
            let i = rest[w].trailing_zeros() as usize / 8;
            let k = (rest[w] >> (8 * i)) as u32 & 0xff;
            rest[w] &= !(0xff << (8 * i));
            Some((SIDE * w + i, k))
        })
    }
    pub fn at(self, x: &[f64]) -> f64 {
        self.powers().map(|(i, k)| x[i].powi(k as i32)).product()
    }
}
// Graded, so a rewriting rule never raises the degree.
impl Ord for Monomial {
    fn cmp(&self, o: &Self) -> Ordering {
        let rest = || (o.0[1], o.0[0]).cmp(&(self.0[1], self.0[0]));
        self.degree().cmp(&o.degree()).then_with(rest)
    }
}
impl PartialOrd for Monomial {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(in crate::goal) struct Poly(pub BTreeMap<Monomial, Q>);

pub(in crate::goal) fn float(q: &Q) -> f64 {
    q.to_f64().unwrap_or(f64::NAN)
}

impl Poly {
    pub fn constant(q: Q) -> Self {
        Self::term(Monomial::ONE, q)
    }
    pub fn unknown(i: usize) -> Self {
        Self::term(Monomial::power(i, 1), Q::one())
    }
    pub fn term(m: Monomial, q: Q) -> Self {
        let mut p = Self::default();
        p.add(m, q);
        p
    }
    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }
    pub fn degree(&self) -> u32 {
        self.0.last_key_value().map_or(0, |(m, _)| m.degree())
    }
    pub fn get(&self, m: Monomial) -> Q {
        self.0.get(&m).cloned().unwrap_or_else(Q::zero)
    }
    pub fn add(&mut self, m: Monomial, c: Q) {
        if c.is_zero() {
            return;
        }
        match self.0.entry(m) {
            Entry::Vacant(e) => {
                e.insert(c);
            }
            Entry::Occupied(mut e) => {
                *e.get_mut() += c;
                if e.get().is_zero() {
                    e.remove();
                }
            }
        }
    }
    pub fn combine(&mut self, o: &Self, c: &Q) {
        self.shifted(o, Monomial::ONE, c);
    }
    /// Add c * m * o.
    pub fn shifted(&mut self, o: &Self, m: Monomial, c: &Q) {
        for (k, v) in &o.0 {
            self.add(k.times(m), v * c);
        }
    }
    pub fn scaled(&self, c: &Q) -> Self {
        let mut p = Self::default();
        p.combine(self, c);
        p
    }
    pub fn minus(&self, o: &Self) -> Self {
        let mut p = self.clone();
        p.combine(o, &-Q::one());
        p
    }
    /// Only for degrees that the caller has bounded.
    pub fn times(&self, o: &Self) -> Self {
        debug_assert!(self.degree() + o.degree() <= DEGREE);
        let mut p = Self::default();
        for (m, c) in &self.0 {
            p.shifted(o, *m, c);
        }
        p
    }
    pub fn product(&self, o: &Self, left: &mut usize) -> Result<Self> {
        if self.degree() + o.degree() > DEGREE {
            return Err("polynomial degree limit".into());
        }
        super::spend(left, self.0.len() * o.0.len())?;
        Ok(self.times(o))
    }
    pub fn uses(&self, i: usize) -> bool {
        self.0.keys().any(|m| m.get(i) > 0)
    }
    pub fn derivative(&self, i: usize) -> Self {
        let mut p = Self::default();
        for (m, c) in &self.0 {
            let k = m.get(i);
            if k > 0 {
                p.add(m.over(Monomial::power(i, 1)), c * Q::from_integer(k.into()));
            }
        }
        p
    }
    /// Write `by` for unknown i.
    pub fn substitute(&self, i: usize, by: &Self, left: &mut usize) -> Result<Self> {
        if !self.uses(i) {
            return Ok(self.clone());
        }
        let mut powers = vec![Self::constant(Q::one())];
        let mut p = Self::default();
        for (m, c) in &self.0 {
            let k = m.get(i);
            while powers.len() <= k as usize {
                powers.push(powers.last().unwrap().product(by, left)?);
            }
            let rest = Self::term(m.over(Monomial::power(i, k)), c.clone());
            p.combine(&rest.product(&powers[k as usize], left)?, &Q::one());
        }
        Ok(p)
    }
    pub fn at(&self, x: &[f64]) -> f64 {
        self.0.iter().map(|(m, c)| float(c) * m.at(x)).sum()
    }
    pub fn write(&self, names: &[String]) -> String {
        if self.is_zero() {
            return "0".into();
        }
        let term = |(m, c): (&Monomial, &Q)| {
            let mut factors = vec![];
            if m.degree() == 0 || !c.is_one() {
                factors.push(c.to_string());
            }
            for (i, k) in m.powers() {
                factors.push(match k {
                    1 => names[i].clone(),
                    _ => format!("{}^{k}", names[i]),
                });
            }
            factors.join("*")
        };
        self.0.iter().map(term).collect::<Vec<_>>().join(" + ")
    }
    /// Only the spelling of `write` is accepted.
    pub fn read(s: &str, names: &[String]) -> Result<Self> {
        let mut p = Self::default();
        if s == "0" {
            return Ok(p);
        }
        for term in s.split(" + ") {
            let (mut c, mut m) = (Q::one(), Monomial::ONE);
            for (at, factor) in term.split('*').enumerate() {
                if at == 0 && factor.starts_with(|c: char| c == '-' || c.is_ascii_digit()) {
                    c = crate::goal::projection::number(factor)?;
                    continue;
                }
                let (name, k) = match factor.split_once('^') {
                    Some((name, k)) => (name, k.parse::<u32>().map_err(|_| BAD)?),
                    None => (factor, 1),
                };
                let i = names.iter().position(|n| n == name).ok_or(BAD)?;
                if k == 0 || m.get(i) > 0 || m.degree() + k > DEGREE {
                    return Err(BAD.into());
                }
                m = m.times(Monomial::power(i, k));
            }
            if c.is_zero() || p.0.contains_key(&m) {
                return Err(BAD.into());
            }
            p.add(m, c);
        }
        Ok(p)
    }
    /// The same polynomial up to a positive factor.
    pub fn primitive(&self) -> Self {
        match self.0.last_key_value() {
            Some((_, c)) => self.scaled(&c.abs().recip()),
            None => Self::default(),
        }
    }
}

/// What a question can be read into.
pub(in crate::goal) trait Ring: Clone + Default + Ord {
    /// The number of unknowns that fit.
    const WIDTH: usize;
    fn unknown(i: usize) -> Self;
    fn constant(q: Q) -> Self;
    /// Add a multiple of another polynomial.
    fn combine(&mut self, o: &Self, c: &Q);
    fn product(&self, o: &Self, left: &mut usize) -> Result<Self>;
    /// The value of a polynomial without unknowns.
    fn rational(&self) -> Option<Q>;
    /// What remains without the constant, scaled to start with one, then the
    /// factor and the constant. None without unknowns.
    fn shape(&self) -> Option<(Self, Q, Q)>;
}

impl Ring for Poly {
    const WIDTH: usize = WIDTH;
    fn unknown(i: usize) -> Self {
        Self::unknown(i)
    }
    fn constant(q: Q) -> Self {
        Self::constant(q)
    }
    fn combine(&mut self, o: &Self, c: &Q) {
        self.combine(o, c);
    }
    fn product(&self, o: &Self, left: &mut usize) -> Result<Self> {
        self.product(o, left)
    }
    fn rational(&self) -> Option<Q> {
        super::rational(self)
    }
    fn shape(&self) -> Option<(Self, Q, Q)> {
        let more = self.get(Monomial::ONE);
        let rest = self.minus(&Self::constant(more.clone()));
        let by = rest.0.values().next()?.clone();
        Some((rest.scaled(&by.recip()), by, more))
    }
}

/// The simplest fraction between two numbers.
pub(in crate::goal) fn simplest(lower: f64, upper: f64) -> Option<Q> {
    if !(lower <= upper && lower.abs() < 1e15 && upper.abs() < 1e15) {
        return None;
    }
    if lower <= 0.0 && upper >= 0.0 {
        return Some(Q::zero());
    }
    if upper < 0.0 {
        return simplest(-upper, -lower).map(|q| -q);
    }
    // Follow the common continued fraction of both ends.
    let (mut a, mut b) = (lower, upper);
    let (mut p, mut q) = ([0i128, 1], [1i128, 0]);
    for _ in 0..40 {
        let whole = a.ceil();
        let (step, last) = if whole <= b {
            (whole, true)
        } else {
            (a.floor(), false)
        };
        let k = step as i128;
        p = [p[1], k.checked_mul(p[1])?.checked_add(p[0])?];
        q = [q[1], k.checked_mul(q[1])?.checked_add(q[0])?];
        if last {
            return Some(Q::new(p[1].into(), q[1].into()));
        }
        (a, b) = (1.0 / (b - step), 1.0 / (a - step));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn packed_exponents() {
        let m = Monomial::power(0, 7).times(Monomial::power(31, 53));
        assert_eq!((m.degree(), m.get(0), m.get(31), m.signs()), (60, 7, 53, 1 | 1 << 31));
        let (a, b) = (Monomial::power(3, 9), Monomial::power(3, 8));
        assert!(b.divides(a) && !a.divides(b) && !a.divides(m));
        assert_eq!(a.join(m).powers().collect::<Vec<_>>(), [(0, 7), (3, 9), (31, 53)]);
        // The last unknown is the smallest one of its degree.
        assert!(Monomial::power(0, 1) > Monomial::power(1, 1));
        assert!(Monomial::power(1, 2) > Monomial::power(0, 1));
    }
    #[test]
    fn text_round_trip() {
        let names = ["x".to_string(), "y1".to_string()];
        let p = Poly::read("-3/2 + x*y1^2 + 5*x^3", &names).unwrap();
        assert_eq!(p.write(&names), "-3/2 + x*y1^2 + 5*x^3");
        for bad in ["", "z", "x*x", "x^0", "0*x", "x + x", "1/0", "x^61", "2*3"] {
            assert!(Poly::read(bad, &names).is_err(), "{bad}");
        }
    }
    #[test]
    fn short_fractions() {
        let q = |a: i64, b: i64| Some(Q::new(a.into(), b.into()));
        assert_eq!(simplest(0.33, 0.34), q(1, 3));
        assert_eq!(simplest(-2.51, -2.49), q(-5, 2));
        assert_eq!(simplest(-1.0, 0.5), q(0, 1));
        assert_eq!(simplest(f64::NAN, 1.0), None);
    }
}
