//! Numbers with a hundred digits. Where a program has no room at all, its
//! solution is only as good as the square root of the smallest step, and
//! double precision ends too early to show what has to vanish.
use super::{numeric::Real, scalar::Scalars};
use crate::Int;
use num_bigint::{BigUint, Sign};
use num_traits::ToPrimitive;
use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};

const SIZE: usize = 6;
const BITS: usize = 64 * SIZE;
const ZERO: Long = Long {
    limbs: [0; SIZE],
    exponent: i32::MIN / 4,
    negative: false,
};

/// The limbs are a number from 1/2 to 1, lowest first, or all zero.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Long {
    limbs: [u64; SIZE],
    exponent: i32,
    negative: bool,
}

fn lower(x: &[u64; SIZE], by: usize) -> [u64; SIZE] {
    let (skip, bits) = (by / 64, by % 64);
    let mut out = [0; SIZE];
    for i in skip..SIZE {
        out[i - skip] = x[i] >> bits;
        if bits > 0 && i + 1 < SIZE {
            out[i - skip] |= x[i + 1] << (64 - bits);
        }
    }
    out
}

impl Long {
    fn normal(self) -> Self {
        let Some(top) = self.limbs.iter().rposition(|x| *x != 0) else {
            return ZERO;
        };
        let (skip, bits) = (SIZE - 1 - top, self.limbs[top].leading_zeros());
        let mut limbs = [0; SIZE];
        for i in 0..=top {
            limbs[i + skip] = self.limbs[i] << bits;
            if bits > 0 && i > 0 {
                limbs[i + skip] |= self.limbs[i - 1] >> (64 - bits);
            }
        }
        let exponent = self.exponent - 64 * skip as i32 - bits as i32;
        Self {
            limbs,
            exponent,
            ..self
        }
    }

    /// n / 2^bits.
    fn read(n: &Int, bits: u64) -> Self {
        let size = n.bits();
        let by = size as i64 - BITS as i64;
        let part = if by > 0 {
            n.magnitude() >> by as u64
        } else {
            n.magnitude() << (-by) as u64
        };
        let mut limbs = [0; SIZE];
        (limbs.iter_mut().zip(part.to_u64_digits())).for_each(|(x, y)| *x = y);
        if size == 0 {
            return ZERO;
        }
        Self {
            limbs,
            exponent: size as i32 - bits as i32,
            negative: n.sign() == Sign::Minus,
        }
    }

    /// The nearest integer below self * 2^bits, without its sign.
    fn digits(self, bits: u64) -> Int {
        let bytes: Vec<u8> = self.limbs.iter().flat_map(|x| x.to_le_bytes()).collect();
        let by = i64::from(self.exponent) + bits as i64 - BITS as i64;
        let n = BigUint::from_bytes_le(&bytes);
        let n = if by >= 0 { n << by as u64 } else { n >> (-by) as u64 };
        let sign = if self.negative { Sign::Minus } else { Sign::Plus };
        Int::from_biguint(sign, n)
    }

    fn recip(self) -> Self {
        let short = Self {
            exponent: 0,
            negative: false,
            ..self
        };
        let mut x = Self::of(short.float().recip());
        for _ in 0..3 {
            x = x * (Self::of(2.0) - short * x);
        }
        Self {
            exponent: x.exponent - self.exponent,
            negative: self.negative,
            ..x
        }
    }
}

impl Real for Long {
    const UNIT: f64 = 1e-112;
    const PRICE: usize = 16;
    const READ: i32 = 70;
    fn of(v: f64) -> Self {
        if v == 0.0 {
            return ZERO;
        }
        // A whole number of 53 digits times a power of two.
        let bits = v.to_bits();
        let (power, rest) = ((bits >> 52 & 0x7ff) as i32, bits & ((1 << 52) - 1));
        let whole = if power == 0 { rest } else { rest | 1 << 52 };
        let mut limbs = [0; SIZE];
        limbs[SIZE - 1] = whole;
        Self {
            limbs,
            exponent: power.max(1) - 1075 + 64,
            negative: v < 0.0,
        }
        .normal()
    }
    fn float(self) -> f64 {
        let top = self.limbs[SIZE - 1] as f64 * (-64f64).exp2();
        let v = top * f64::from(self.exponent.max(-2000)).exp2();
        if self.negative {
            -v
        } else {
            v
        }
    }
    fn sqrt(self) -> Self {
        if self == ZERO {
            return ZERO;
        }
        let odd = self.exponent.rem_euclid(2);
        let short = Self {
            exponent: odd,
            ..self
        };
        let mut x = Self::of(short.float().sqrt().recip());
        for _ in 0..3 {
            x = x * (Self::of(3.0) - short * x * x) * Self::of(0.5);
        }
        let root = short * x;
        Self {
            exponent: root.exponent + (self.exponent - odd) / 2,
            ..root
        }
    }
    fn dot(a: &[Self], b: &[Self]) -> Self {
        a.iter().zip(b).fold(ZERO, |sum, (x, y)| sum + *x * *y)
    }
    fn number<S: Scalars>(scalars: &S, a: &S::N) -> Self {
        let bits = BITS as u64 + 64;
        match scalars.digits(a, bits) {
            Some(n) => Self::read(&n, bits),
            None => Self::of(scalars.float(a)),
        }
    }
    fn near<S: Scalars>(self, scalars: &S, tolerance: f64) -> Option<S::N> {
        let unit = tolerance * self.float().abs().max(1.0);
        let bits = -unit.log2();
        let bits = (bits > 0.0).then(|| bits.to_u64())??;
        scalars.short(&self.digits(bits), bits)
    }
}

impl PartialOrd for Long {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        let d = *self - *other;
        Some(match d {
            ZERO => Ordering::Equal,
            d if d.negative => Ordering::Less,
            _ => Ordering::Greater,
        })
    }
}

impl Neg for Long {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            negative: self != ZERO && !self.negative,
            ..self
        }
    }
}

impl Sub for Long {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        self + -other
    }
}

impl Add for Long {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        let (mut a, b) = if self.exponent < other.exponent {
            (other, self)
        } else {
            (self, other)
        };
        let by = (a.exponent - b.exponent) as usize;
        if by >= BITS {
            return a;
        }
        let low = lower(&b.limbs, by);
        let mut over = false;
        if a.negative == b.negative {
            for (x, y) in a.limbs.iter_mut().zip(low) {
                let (s, one) = x.overflowing_add(y);
                let (s, two) = s.overflowing_add(u64::from(over));
                (*x, over) = (s, one | two);
            }
            if over {
                a.limbs = lower(&a.limbs, 1);
                a.limbs[SIZE - 1] |= 1 << 63;
                a.exponent += 1;
            }
            return a;
        }
        for (x, y) in a.limbs.iter_mut().zip(low) {
            let (s, one) = x.overflowing_sub(y);
            let (s, two) = s.overflowing_sub(u64::from(over));
            (*x, over) = (s, one | two);
        }
        if over {
            // Only for equal exponents: the other one was larger.
            a.negative = !a.negative;
            for x in &mut a.limbs {
                (*x, over) = (!*x).overflowing_add(u64::from(over));
            }
        }
        a.normal()
    }
}

impl Mul for Long {
    type Output = Self;
    fn mul(self, other: Self) -> Self {
        if self == ZERO || other == ZERO {
            return ZERO;
        }
        let mut wide = [0u64; 2 * SIZE];
        for (i, x) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, y) in other.limbs.iter().enumerate() {
                let t = u128::from(*x) * u128::from(*y)
                    + u128::from(wide[i + j])
                    + u128::from(carry);
                (wide[i + j], carry) = (t as u64, (t >> 64) as u64);
            }
            wide[i + SIZE] = carry;
        }
        // The product of two such numbers is at least a quarter.
        let bits = wide[2 * SIZE - 1].leading_zeros();
        let mut limbs = [0; SIZE];
        for (i, x) in limbs.iter_mut().enumerate() {
            *x = wide[i + SIZE];
            if bits == 1 {
                *x = *x << 1 | wide[i + SIZE - 1] >> 63;
            }
        }
        Self {
            limbs,
            exponent: self.exponent + other.exponent - bits as i32,
            negative: self.negative != other.negative,
        }
    }
}

impl Div for Long {
    type Output = Self;
    fn div(self, other: Self) -> Self {
        self * other.recip()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_hundred_digits() {
        let of = Long::of;
        let small = |x: Long| x.float().abs() < 1e-113;
        for v in [2.0, 3.0, 0.1, 7e-9, 12345.678, 1e40, 5e-40] {
            let (x, r) = (of(v), of(v).sqrt());
            assert_eq!(x.float(), v);
            assert!(small(r * r / x - of(1.0)) && small(of(1.0) / x * x - of(1.0)));
            assert!(small((x + of(1.0) - of(1.0) - x) / (x + of(1.0))));
            assert_eq!((-x).float(), -v);
            assert!(-x < x && x < x + x && x - x == ZERO && x > ZERO);
        }
        // 1/3 + 1/7 = 10/21, also from digits.
        let q = |a: f64, b: f64| of(a) / of(b);
        assert!(small(q(1.0, 3.0) + q(1.0, 7.0) - q(10.0, 21.0)));
        assert!(small(q(1.0, 3.0) - q(1.0, 7.0) - q(4.0, 21.0)));
        assert!(small(q(1.0, 7.0) - q(1.0, 3.0) + q(4.0, 21.0)));
        let n = q(-5.0, 7.0).digits(400);
        assert!(small(Long::read(&n, 400) + q(5.0, 7.0)));
        assert_eq!(Long::read(&Int::from(-6), 1).float(), -3.0);
        assert_eq!(of(-3.0).digits(1), Int::from(-6));
    }
}
