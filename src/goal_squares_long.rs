//! Numbers with many digits. Where a program has no room at all, its solution
//! is only as good as the square root of the smallest step, and double
//! precision ends too early to show what has to vanish.
use super::{numeric::Real, scalar::Scalars};
use crate::{Int, Result};
use num_bigint::{BigUint, Sign};
use num_traits::ToPrimitive;
use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// The limbs are a number from 1/2 to 1, lowest first, or all zero. Each holds
/// 19 digits.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Long<const N: usize> {
    limbs: [u64; N],
    exponent: i32,
    negative: bool,
}

fn lower<const N: usize>(x: &[u64; N], by: usize) -> [u64; N] {
    let (skip, bits) = (by / 64, by % 64);
    let mut out = [0; N];
    for i in skip..N {
        out[i - skip] = x[i] >> bits;
        if bits > 0 && i + 1 < N {
            out[i - skip] |= x[i + 1] << (64 - bits);
        }
    }
    out
}

/// How often 50 binary digits have to double.
fn doublings(n: usize) -> u32 {
    (64 * n as u32).div_ceil(50).next_power_of_two().ilog2()
}

/// 2^-(64 * n - 12).
const fn unit(n: usize) -> f64 {
    let (mut out, mut k) = (1.0, 12);
    while k < 64 * n {
        out *= 0.5;
        k += 1;
    }
    out
}

impl<const N: usize> Long<N> {
    const ZERO: Self = Self {
        limbs: [0; N],
        exponent: i32::MIN / 4,
        negative: false,
    };

    #[inline(always)]
    fn is_zero(self) -> bool {
        self.limbs[N - 1] == 0
    }

    #[inline]
    fn normal(self) -> Self {
        if self.limbs[N - 1] >> 63 != 0 {
            return self;
        }
        let Some(top) = self.limbs.iter().rposition(|x| *x != 0) else {
            return Self::ZERO;
        };
        let (skip, bits) = (N - 1 - top, self.limbs[top].leading_zeros());
        let mut limbs = [0; N];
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
        let by = size as i64 - 64 * N as i64;
        let part = if by > 0 {
            n.magnitude() >> by as u64
        } else {
            n.magnitude() << (-by) as u64
        };
        let mut limbs = [0; N];
        (limbs.iter_mut().zip(part.to_u64_digits())).for_each(|(x, y)| *x = y);
        if size == 0 {
            return Self::ZERO;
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
        let by = i64::from(self.exponent) + bits as i64 - 64 * N as i64;
        let n = BigUint::from_bytes_le(&bytes);
        let n = if by >= 0 {
            n << by as u64
        } else {
            n >> (-by) as u64
        };
        let sign = if self.negative {
            Sign::Minus
        } else {
            Sign::Plus
        };
        Int::from_biguint(sign, n)
    }

    fn recip(self) -> Self {
        let short = Self {
            exponent: 0,
            negative: false,
            ..self
        };
        let mut x = Self::of(short.float().recip());
        for _ in 0..doublings(N) {
            x = x * (Self::of(2.0) - short * x);
        }
        Self {
            exponent: x.exponent - self.exponent,
            negative: self.negative,
            ..x
        }
    }
}

impl<const N: usize> Real for Long<N> {
    const UNIT: f64 = unit(N);
    const PRICE: usize = 4 * N + N * N;
    const READ: i32 = 15 * N as i32;
    fn of(v: f64) -> Self {
        if v == 0.0 {
            return Self::ZERO;
        }
        // A whole number of 53 digits times a power of two.
        let bits = v.to_bits();
        let (power, rest) = ((bits >> 52 & 0x7ff) as i32, bits & ((1 << 52) - 1));
        let whole = if power == 0 { rest } else { rest | 1 << 52 };
        let mut limbs = [0; N];
        limbs[N - 1] = whole;
        Self {
            limbs,
            exponent: power.max(1) - 1075 + 64,
            negative: v < 0.0,
        }
        .normal()
    }
    fn float(self) -> f64 {
        let top = self.limbs[N - 1] as f64 * (-64f64).exp2();
        let v = top * f64::from(self.exponent.max(-2000)).exp2();
        if self.negative {
            -v
        } else {
            v
        }
    }
    fn sqrt(self) -> Self {
        if self == Self::ZERO {
            return Self::ZERO;
        }
        let odd = self.exponent.rem_euclid(2);
        let short = Self {
            exponent: odd,
            ..self
        };
        let mut x = Self::of(short.float().sqrt().recip());
        for _ in 0..doublings(N) {
            x = x * (Self::of(3.0) - short * x * x) * Self::of(0.5);
        }
        let root = short * x;
        Self {
            exponent: root.exponent + (self.exponent - odd) / 2,
            ..root
        }
    }
    fn dot(a: &[Self], b: &[Self]) -> Self {
        a.iter()
            .zip(b)
            .fold(Self::ZERO, |sum, (x, y)| sum + *x * *y)
    }
    fn number<S: Scalars>(scalars: &S, a: &S::N) -> Self {
        let bits = 64 * N as u64 + 64;
        match scalars.digits(a, bits) {
            Some(n) => Self::read(&n, bits),
            None => Self::of(scalars.float(a)),
        }
    }
    fn near<S: Scalars>(
        self,
        scalars: &S,
        tolerance: f64,
        left: &mut usize,
    ) -> Result<Option<S::N>> {
        let unit = tolerance * self.float().abs().max(1.0);
        let bits = -unit.log2();
        let bits = (bits > 0.0).then(|| bits.to_u64()).flatten();
        bits.map_or(Ok(None), |bits| {
            scalars.short(&self.digits(bits), bits, left)
        })
    }
}

impl<const N: usize> PartialOrd for Long<N> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        let d = *self - *other;
        Some(if d == Self::ZERO {
            Ordering::Equal
        } else if d.negative {
            Ordering::Less
        } else {
            Ordering::Greater
        })
    }
}

impl<const N: usize> Neg for Long<N> {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            negative: self != Self::ZERO && !self.negative,
            ..self
        }
    }
}

impl<const N: usize> Sub for Long<N> {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        self + -other
    }
}

impl<const N: usize> Add for Long<N> {
    type Output = Self;
    #[inline]
    fn add(self, other: Self) -> Self {
        if self.is_zero() {
            return other;
        }
        if other.is_zero() {
            return self;
        }
        let (mut a, b) = if self.exponent < other.exponent {
            (other, self)
        } else {
            (self, other)
        };
        let by = (a.exponent - b.exponent) as usize;
        if by >= 64 * N {
            return a;
        }
        let low = if by == 0 {
            b.limbs
        } else {
            lower(&b.limbs, by)
        };
        let mut over = false;
        if a.negative == b.negative {
            for (x, y) in a.limbs.iter_mut().zip(low) {
                let (s, one) = x.overflowing_add(y);
                let (s, two) = s.overflowing_add(u64::from(over));
                (*x, over) = (s, one | two);
            }
            if over {
                for i in 0..N - 1 {
                    a.limbs[i] = (a.limbs[i] >> 1) | (a.limbs[i + 1] << 63);
                }
                a.limbs[N - 1] = (a.limbs[N - 1] >> 1) | (1 << 63);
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

impl<const N: usize> Mul for Long<N> {
    type Output = Self;
    #[inline]
    fn mul(self, other: Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::ZERO;
        }
        // Compute only the upper half and top two low limbs (`i + j >= N - 2`);
        // dropped ultra-low partial products affect `low[N-1]` by < 2^-61 and
        // cannot affect `high[0..N]` or the single rounding/shift bit `low[N-1] >> 63`.
        let (mut low, mut high) = ([0u64; N], [0u64; N]);
        let low_cut = N.saturating_sub(2);
        for (i, &xi) in self.limbs.iter().enumerate() {
            let x = u128::from(xi);
            let mut carry = 0u64;
            let j_start = low_cut.saturating_sub(i);
            let split = N - i;
            for (dst, &yj) in low[i + j_start..N]
                .iter_mut()
                .zip(&other.limbs[j_start..split])
            {
                let t = x * u128::from(yj) + u128::from(*dst) + u128::from(carry);
                *dst = t as u64;
                carry = (t >> 64) as u64;
            }
            for (dst, &yj) in high[..i].iter_mut().zip(&other.limbs[split..N]) {
                let t = x * u128::from(yj) + u128::from(*dst) + u128::from(carry);
                *dst = t as u64;
                carry = (t >> 64) as u64;
            }
            high[i] = carry;
        }
        // The product of two such numbers is at least a quarter.
        let bits = high[N - 1].leading_zeros();
        let mut limbs = high;
        if bits == 1 {
            let mut below = low[N - 1];
            for (x, v) in limbs.iter_mut().zip(high) {
                *x = v << 1 | below >> 63;
                below = v;
            }
        }
        Self {
            limbs,
            exponent: self.exponent + other.exponent - bits as i32,
            negative: self.negative != other.negative,
        }
    }
}

impl<const N: usize> Div for Long<N> {
    type Output = Self;
    #[allow(clippy::suspicious_arithmetic_impl)]
    fn div(self, other: Self) -> Self {
        self * other.recip()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[allow(clippy::eq_op)]
    fn agrees<const N: usize>(tolerance: f64) {
        let of = Long::<N>::of;
        let small = |x: Long<N>| x.float().abs() < tolerance;
        for v in [2.0, 3.0, 0.1, 7e-9, 12345.678, 1e40, 5e-40] {
            let (x, r) = (of(v), of(v).sqrt());
            assert_eq!(x.float(), v);
            assert!(small(r * r / x - of(1.0)) && small(of(1.0) / x * x - of(1.0)));
            assert!(small((x + of(1.0) - of(1.0) - x) / (x + of(1.0))));
            assert_eq!((-x).float(), -v);
            assert!(-x < x && x < x + x && x - x == of(0.0) && x > of(0.0));
        }
        let q = |a: f64, b: f64| of(a) / of(b);
        assert!(small(q(1.0, 3.0) + q(1.0, 7.0) - q(10.0, 21.0)));
        assert!(small(q(1.0, 3.0) - q(1.0, 7.0) - q(4.0, 21.0)));
        assert!(small(q(1.0, 7.0) - q(1.0, 3.0) + q(4.0, 21.0)));
        let n = q(-5.0, 7.0).digits(64 * N as u64);
        assert!(small(Long::read(&n, 64 * N as u64) + q(5.0, 7.0)));
        assert_eq!(Long::<N>::read(&Int::from(-6), 1).float(), -3.0);
        assert_eq!(of(-3.0).digits(1), Int::from(-6));
    }
    #[test]
    fn all_digits_are_right() {
        agrees::<4>(1e-74);
        agrees::<8>(1e-150);
    }
}
