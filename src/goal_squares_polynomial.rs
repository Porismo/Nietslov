//! Sparse polynomials in at most 63 unknowns. Four integers hold a byte for
//! the degree and one for every exponent, so a product of monomials is four
//! additions.
use crate::{Rational as Q, Result};
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::{
    cmp::Ordering,
    collections::{btree_map::Entry, BTreeMap},
};

pub(in crate::goal) const WIDTH: usize = WORDS * SIDE - 1;
pub(in crate::goal) const DEGREE: u32 = 60;
/// The longest polynomial.
const TERMS: usize = 1 << 18;
const WORDS: usize = 4;
const SIDE: usize = 16;
// Every second byte.
const LANES: u128 = u128::MAX / 0xffff * 0xff;
const GUARD: u128 = u128::MAX / 0xffff * 0x100;
const BAD: &str = "invalid polynomial";

#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub(in crate::goal) struct Monomial([u128; WORDS]);

impl Monomial {
    pub const ONE: Self = Self([0; WORDS]);
    pub fn power(i: usize, k: u32) -> Self {
        let mut m = Self::ONE;
        m.0[0] = k.into();
        m.0[(i + 1) / SIDE] |= u128::from(k) << (8 * ((i + 1) % SIDE));
        m
    }
    pub fn get(self, i: usize) -> u32 {
        (self.0[(i + 1) / SIDE] >> (8 * ((i + 1) % SIDE))) as u32 & 0xff
    }
    pub fn degree(self) -> u32 {
        self.0[0] as u32 & 0xff
    }
    pub fn times(self, o: Self) -> Self {
        Self(std::array::from_fn(|w| self.0[w] + o.0[w]))
    }
    pub fn over(self, o: Self) -> Self {
        Self(std::array::from_fn(|w| self.0[w] - o.0[w]))
    }
    pub fn divides(self, o: Self) -> bool {
        // A larger exponent borrows the guard bit above its byte.
        let fits = |a: u128, b: u128| ((b & LANES | GUARD) - (a & LANES)) & GUARD == GUARD;
        self.0
            .iter()
            .zip(&o.0)
            .all(|(a, b)| fits(*a, *b) && fits(a >> 8, b >> 8))
    }
    pub fn join(self, o: Self) -> Self {
        // SWAR byte-wise max across all 63 exponent lanes (portable safe Rust).
        let max_half = |a: u128, b: u128| {
            let diff = (a | GUARD) - b;
            let ge = diff & GUARD;
            let mask = ge - (ge >> 8);
            b ^ ((a ^ b) & mask)
        };
        let mut out = [0u128; WORDS];
        for w in 0..WORDS {
            let (a, b) = (self.0[w], o.0[w]);
            let lo = max_half(a & LANES, b & LANES);
            let hi = max_half((a >> 8) & LANES, (b >> 8) & LANES);
            out[w] = lo | (hi << 8);
        }
        // Recompute total degree in byte 0 of word 0 by summing all 63 exponent
        // bytes in u16 lanes (no overflow possible: max lane sum <= 4 * 510).
        out[0] &= !0xff;
        let mut sum: u128 = 0;
        for w in out {
            sum += (w & LANES) + ((w >> 8) & LANES);
        }
        sum += sum >> 64;
        sum += sum >> 32;
        sum += sum >> 16;
        out[0] |= sum & 0xff;
        Self(out)
    }
    /// The exponents modulo two.
    pub fn signs(self) -> u64 {
        // Pack the LSB of each of 8 bytes in a u64 into bits 0..8 via one multiply.
        #[inline]
        fn pack8(x: u64) -> u64 {
            ((x & 0x0101_0101_0101_0101).wrapping_mul(0x0102_0408_1020_4080)) >> 56
        }
        let mut bits = 0u64;
        for (w, &word) in self.0.iter().enumerate() {
            let lo = pack8(word as u64);
            let hi = pack8((word >> 64) as u64);
            bits |= (lo | (hi << 8)) << (16 * w);
        }
        // Byte 0 of word 0 is the total degree; variables 0..63 occupy bytes 1..64.
        bits >> 1
    }
    pub fn powers(self) -> impl Iterator<Item = (usize, u32)> {
        let mut rest = self.0;
        rest[0] &= !0xff;
        std::iter::from_fn(move || {
            let w = rest.iter().position(|w| *w != 0)?;
            let i = rest[w].trailing_zeros() as usize / 8;
            let k = (rest[w] >> (8 * i)) as u32 & 0xff;
            rest[w] &= !(0xff << (8 * i));
            Some((SIDE * w + i - 1, k))
        })
    }
    pub fn at(self, x: &[f64]) -> f64 {
        self.powers().map(|(i, k)| x[i].powi(k as i32)).product()
    }
}
// Graded, so a rewriting rule never raises the degree.
impl Ord for Monomial {
    fn cmp(&self, o: &Self) -> Ordering {
        let rest = || o.0.iter().rev().cmp(self.0.iter().rev());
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

/// Operations for all products of two lists of numbers. Long numbers take
/// time with the square of their length.
pub(in crate::goal) fn price<'a>(
    a: impl Iterator<Item = &'a Q>,
    b: impl Iterator<Item = &'a Q>,
) -> usize {
    // The count, the length and the squared length in words.
    let add = |s: [usize; 3], q: &Q| {
        let w = ((q.numer().bits() + q.denom().bits()) / 64) as usize;
        [s[0] + 1, s[1] + w, s[2] + w * w]
    };
    let (a, b) = (a.fold([0; 3], add), b.fold([0; 3], add));
    let parts = [
        a[0].saturating_mul(b[0]),
        a[2].saturating_mul(b[0]),
        a[1].saturating_mul(b[1]).saturating_mul(2),
        a[0].saturating_mul(b[2]),
    ];
    parts.into_iter().fold(0, usize::saturating_add)
}

/// Refuse what would fill the memory.
pub(super) fn bounded(terms: usize) -> Result<()> {
    if terms > TERMS {
        return Err("polynomial length limit".into());
    }
    Ok(())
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
    /// Only for degrees that the caller has bounded. A degree has one byte.
    pub fn times(&self, o: &Self) -> Self {
        debug_assert!(self.degree() + o.degree() < 256);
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
        super::spend(left, price(self.0.values(), o.0.values()))?;
        let mut p = Self::default();
        for (m, c) in &self.0 {
            p.shifted(o, *m, c);
            bounded(p.0.len())?;
        }
        Ok(p)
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
        write(self, names)
    }
    /// Only the spelling of `write` is accepted.
    pub fn read(s: &str, names: &[String]) -> Result<Self> {
        let mut p = Self::default();
        for (m, c) in read(s, names)? {
            let m = m
                .into_iter()
                .fold(Monomial::ONE, |m, (i, k)| m.times(Monomial::power(i, k)));
            if p.0.insert(m, c).is_some() {
                return Err(BAD.into());
            }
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

/// Unknowns in ascending order with their powers.
pub(super) type Term = Vec<(usize, u32)>;

/// A sum of products of powers.
pub(in crate::goal) trait Terms {
    fn terms(&self) -> impl Iterator<Item = (impl Iterator<Item = (usize, u32)>, &Q)>;
}

impl Terms for Poly {
    fn terms(&self) -> impl Iterator<Item = (impl Iterator<Item = (usize, u32)>, &Q)> {
        self.0.iter().map(|(m, c)| (m.powers(), c))
    }
}

/// A plain list of terms, for any number of unknowns.
#[derive(Clone, Debug, Default)]
pub(super) struct Sum(Vec<(Term, Q)>);

impl Terms for Sum {
    fn terms(&self) -> impl Iterator<Item = (impl Iterator<Item = (usize, u32)>, &Q)> {
        self.0.iter().map(|(m, c)| (m.iter().copied(), c))
    }
}

impl Sum {
    pub fn of(p: &impl Terms) -> Self {
        Self(p.terms().map(|(m, c)| (m.collect(), c.clone())).collect())
    }
    /// Unknown i minus a number.
    pub fn from(i: usize, c: Q) -> Self {
        Self(vec![(vec![(i, 1)], Q::one()), (vec![], -c)])
    }
    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }
    pub fn scaled(mut self, by: &Q) -> Self {
        self.0.iter_mut().for_each(|t| t.1 *= by);
        self
    }
    pub fn uses(&self, i: usize) -> bool {
        self.0.iter().any(|t| t.0.iter().any(|x| x.0 == i))
    }
    pub fn derivative(&self, i: usize) -> Self {
        let one = |(m, c): &(Term, Q)| {
            let k = m.iter().find(|x| x.0 == i)?.1;
            let lower = m.iter().map(|&(j, l)| (j, if j == i { l - 1 } else { l }));
            Some((
                lower.filter(|x| x.1 > 0).collect(),
                c * Q::from_integer(k.into()),
            ))
        };
        Self(self.0.iter().filter_map(one).collect())
    }
    pub fn at(&self, x: &[f64]) -> f64 {
        let term = |(m, c): &(Term, Q)| {
            m.iter()
                .fold(float(c), |v, &(i, k)| v * x[i].powi(k as i32))
        };
        self.0.iter().map(term).sum()
    }
}

pub(super) fn write(p: &impl Terms, names: &[String]) -> String {
    let mut out = String::new();
    for (m, c) in p.terms() {
        let mut factors = vec![];
        for (i, k) in m {
            factors.push(match k {
                1 => names[i].clone(),
                _ => format!("{}^{k}", names[i]),
            });
        }
        if factors.is_empty() || !c.is_one() {
            factors.insert(0, c.to_string());
        }
        if !out.is_empty() {
            out += " + ";
        }
        out += &factors.join("*");
    }
    if out.is_empty() {
        out += "0";
    }
    out
}

/// Only the spelling of `write` is accepted. A term may still occur twice.
pub(super) fn read(s: &str, names: &[String]) -> Result<Vec<(Term, Q)>> {
    let mut out = vec![];
    if s == "0" {
        return Ok(out);
    }
    for term in s.split(" + ") {
        let (mut c, mut m) = (Q::one(), BTreeMap::new());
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
            if k == 0 || k > DEGREE || m.insert(i, k).is_some() || m.values().sum::<u32>() > DEGREE
            {
                return Err(BAD.into());
            }
        }
        if c.is_zero() {
            return Err(BAD.into());
        }
        out.push((m.into_iter().collect(), c));
    }
    Ok(out)
}

/// What a question can be read into.
pub(in crate::goal) trait Ring: Clone + Default + Ord + Terms {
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
        let last = WIDTH - 1;
        let m = Monomial::power(0, 7).times(Monomial::power(last, 53));
        assert_eq!(
            (m.degree(), m.get(0), m.get(last), m.signs()),
            (60, 7, 53, 1 | 1 << last)
        );
        let (a, b) = (Monomial::power(3, 9), Monomial::power(3, 8));
        assert!(b.divides(a) && !a.divides(b) && !a.divides(m));
        assert_eq!(
            a.join(m).powers().collect::<Vec<_>>(),
            [(0, 7), (3, 9), (last, 53)]
        );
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
    fn swar_join_and_signs_match_reference() {
        let mut seed = 0x517c_c1b7_2722_0a95u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let rand_mono = |next: &mut dyn FnMut() -> u64| {
            let mut m = Monomial::ONE;
            let mut rem = DEGREE;
            let terms = (next() % 8) as usize;
            for _ in 0..terms {
                if rem == 0 {
                    break;
                }
                let var = (next() as usize) % WIDTH;
                let max_add = rem.min(12);
                let k = ((next() as u32) % max_add) + 1;
                if m.get(var) + k <= DEGREE && m.degree() + k <= DEGREE {
                    m = m.times(Monomial::power(var, k));
                    rem -= k;
                }
            }
            m
        };
        for _ in 0..2000 {
            let a = rand_mono(&mut next);
            let b = rand_mono(&mut next);
            let ref_join = b.powers().fold(a, |m, (i, k)| {
                m.times(Monomial::power(i, k.saturating_sub(m.get(i))))
            });
            assert_eq!(a.join(b), ref_join);
            assert_eq!(b.join(a), ref_join);
            let ref_signs = a.powers().fold(0u64, |g, (i, k)| g | u64::from(k & 1) << i);
            assert_eq!(a.signs(), ref_signs);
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
