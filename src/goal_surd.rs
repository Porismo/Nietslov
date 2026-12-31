//! Exact numbers a + b * sqrt(d) for one shared positive integer d.
use crate::{Int, Rational as Q};
use num_traits::{One, Signed, Zero};
use std::{
    cmp::Ordering,
    fmt,
    ops::{Add, AddAssign, Div, Mul, Neg, Sub, SubAssign},
};

#[derive(Clone, Debug)]
pub struct Surd {
    a: Q,
    b: Q,
    // Zero for a rational number.
    d: u64,
}

impl Surd {
    pub fn new(a: Q, b: Q, d: u64) -> Self {
        if b.is_zero() || d == 0 {
            return a.into();
        }
        Self { a, b, d }
    }
    pub fn int(n: impl Into<Int>) -> Self {
        Q::from_integer(n.into()).into()
    }
    pub fn rational(&self) -> Option<&Q> {
        self.b.is_zero().then_some(&self.a)
    }
    pub fn parts(&self) -> (&Q, &Q, u64) {
        (&self.a, &self.b, self.d)
    }
    pub fn root(&self) -> u64 {
        self.d
    }
    fn sign(&self) -> Ordering {
        let ord_q = |q: &Q| {
            if q.is_zero() {
                Ordering::Equal
            } else if q.is_positive() {
                Ordering::Greater
            } else {
                Ordering::Less
            }
        };
        if self.d == 0 {
            return ord_q(&self.a);
        }
        let (a, b) = (ord_q(&self.a), ord_q(&self.b));
        if b == Ordering::Equal || a == b {
            return a;
        }
        if a == Ordering::Equal {
            return b;
        }
        let gap = &self.a * &self.a - &self.b * &self.b * Q::from_integer(self.d.into());
        match ord_q(&gap) {
            Ordering::Greater => a,
            Ordering::Less => b,
            Ordering::Equal => Ordering::Equal,
        }
    }
    pub fn is_zero(&self) -> bool {
        self.a.is_zero() && self.b.is_zero()
    }
    pub fn is_positive(&self) -> bool {
        if self.d == 0 {
            return self.a.is_positive();
        }
        self.sign() == Ordering::Greater
    }
    pub fn is_negative(&self) -> bool {
        if self.d == 0 {
            return self.a.is_negative();
        }
        self.sign() == Ordering::Less
    }
    pub fn zero() -> Self {
        Q::zero().into()
    }
    pub fn one() -> Self {
        Q::one().into()
    }
    pub fn read(s: &str) -> crate::Result<Self> {
        let number = crate::goal::projection::number;
        let Some((a, rest)) = s.split_once(" + ") else {
            return Ok(number(s)?.into());
        };
        let bad = "invalid number";
        let (b, d) = rest.split_once("*sqrt(").ok_or(bad)?;
        let d: u64 = d
            .strip_suffix(')')
            .and_then(|d| d.parse().ok())
            .ok_or(bad)?;
        // A square would make two spellings of one number.
        if d < 2 || (2..=d.isqrt()).any(|k| d % (k * k) == 0) || d > 1 << 32 {
            return Err(bad.into());
        }
        Ok(Self::new(number(a)?, number(b)?, d))
    }
}

impl From<Q> for Surd {
    fn from(a: Q) -> Self {
        Self {
            a,
            b: Q::zero(),
            d: 0,
        }
    }
}
impl fmt::Display for Surd {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.rational() {
            Some(a) => write!(f, "{a}"),
            None => write!(f, "{} + {}*sqrt({})", self.a, self.b, self.d),
        }
    }
}
impl PartialEq for Surd {
    fn eq(&self, o: &Self) -> bool {
        // Different roots are independent over the rationals.
        self.d == o.d && self.a == o.a && self.b == o.b
    }
}
impl Eq for Surd {}
impl PartialOrd for Surd {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Surd {
    fn cmp(&self, o: &Self) -> Ordering {
        (self - o).sign()
    }
}

// Roots never mix: every caller works with one d at a time.
fn shared(x: &Surd, y: &Surd) -> u64 {
    assert!(x.d == 0 || y.d == 0 || x.d == y.d, "mixed roots");
    x.d.max(y.d)
}
impl Add for &Surd {
    type Output = Surd;
    fn add(self, o: Self) -> Surd {
        if self.d == 0 && o.d == 0 {
            return (&self.a + &o.a).into();
        }
        Surd::new(&self.a + &o.a, &self.b + &o.b, shared(self, o))
    }
}
impl Sub for &Surd {
    type Output = Surd;
    fn sub(self, o: Self) -> Surd {
        if self.d == 0 && o.d == 0 {
            return (&self.a - &o.a).into();
        }
        Surd::new(&self.a - &o.a, &self.b - &o.b, shared(self, o))
    }
}
impl Mul for &Surd {
    type Output = Surd;
    fn mul(self, o: Self) -> Surd {
        if self.d == 0 && o.d == 0 {
            return (&self.a * &o.a).into();
        }
        let d = shared(self, o);
        let a = &self.a * &o.a + &self.b * &o.b * Q::from_integer(d.into());
        Surd::new(a, &self.a * &o.b + &self.b * &o.a, d)
    }
}
impl Div for &Surd {
    type Output = Surd;
    fn div(self, o: Self) -> Surd {
        if self.d == 0 && o.d == 0 {
            return (&self.a / &o.a).into();
        }
        if o.d == 0 {
            return Surd::new(&self.a / &o.a, &self.b / &o.a, self.d);
        }
        let norm = &o.a * &o.a - &o.b * &o.b * Q::from_integer(o.d.into());
        self * &Surd::new(&o.a / &norm, -&o.b / &norm, o.d)
    }
}
impl Neg for &Surd {
    type Output = Surd;
    fn neg(self) -> Surd {
        Surd {
            a: -&self.a,
            b: -&self.b,
            d: self.d,
        }
    }
}
impl Neg for Surd {
    type Output = Surd;
    fn neg(self) -> Surd {
        -&self
    }
}
macro_rules! owned {
    ($($t:ident $f:ident),*) => {$(
        impl $t for Surd { type Output = Surd; fn $f(self, o: Self) -> Surd { (&self).$f(&o) } }
        impl $t<&Surd> for Surd { type Output = Surd; fn $f(self, o: &Surd) -> Surd { (&self).$f(o) } }
        impl $t<Surd> for &Surd { type Output = Surd; fn $f(self, o: Surd) -> Surd { self.$f(&o) } }
    )*};
}
owned!(Add add, Sub sub, Mul mul, Div div);
impl AddAssign<&Surd> for Surd {
    fn add_assign(&mut self, o: &Surd) {
        if self.d == 0 && o.d == 0 {
            self.a += &o.a;
            return;
        }
        *self = &*self + o;
    }
}
impl AddAssign for Surd {
    fn add_assign(&mut self, o: Surd) {
        if self.d == 0 && o.d == 0 {
            self.a += o.a;
            return;
        }
        *self += &o;
    }
}
impl SubAssign<&Surd> for Surd {
    fn sub_assign(&mut self, o: &Surd) {
        if self.d == 0 && o.d == 0 {
            self.a -= &o.a;
            return;
        }
        *self = &*self - o;
    }
}
impl SubAssign for Surd {
    fn sub_assign(&mut self, o: Surd) {
        if self.d == 0 && o.d == 0 {
            self.a -= o.a;
            return;
        }
        *self -= &o;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_order_and_division() {
        let q = |a: i64, b: i64| Q::new(a.into(), b.into());
        let x = Surd::new(q(-7, 5), q(1, 1), 2);
        assert!(x.is_positive());
        assert!(Surd::new(q(-3, 2), q(1, 1), 2).is_negative());
        assert_eq!(&(&x / &x), &Surd::one());
        assert_eq!(Surd::read(&x.to_string()).unwrap(), x);
        assert!(Surd::read("1 + 1*sqrt(8)").is_err());
    }
}
