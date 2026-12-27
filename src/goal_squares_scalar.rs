//! The numbers of a certificate: rational ones, or those of a field that the
//! best value needs. Linear systems over either have the same solver.
use super::{
    number::Field,
    polynomial::{self, price, Monomial, Poly},
    semidefinite, spend,
};
use crate::{Int, Rational as Q, Result};
use num_traits::{FromPrimitive, One, ToPrimitive, Zero};
use std::{collections::BTreeMap, iter::once};

pub(super) trait Scalars {
    type N: Clone + std::fmt::Debug + PartialEq;
    fn number(&self, q: &Q) -> Self::N;
    fn vanishes(&self, a: &Self::N) -> bool;
    /// a += b * c. The caller counts one operation. Long numbers and roots
    /// take more.
    fn gather(&self, a: &mut Self::N, b: &Self::N, c: &Self::N, left: &mut usize) -> Result<()>;
    fn minus(&self, a: &Self::N, b: &Self::N) -> Self::N;
    fn inverse(&self, a: &Self::N, left: &mut usize) -> Result<Option<Self::N>>;
    fn float(&self, a: &Self::N) -> f64;
    /// The number times 2^bits, up to a few units.
    fn digits(&self, a: &Self::N, bits: u64) -> Option<Int>;
    /// Numbers whose rational combinations give all the others.
    fn basis(&self) -> &[Self::N];
    /// A short number near this value that is hardly there by chance.
    fn near(&self, v: f64, tolerance: f64, left: &mut usize) -> Result<Option<Self::N>>;
    /// A prime, and the image of a number modulo this prime.
    fn prime(&self) -> u64;
    fn image(&self, a: &Self::N) -> Option<u64>;
    /// Coordinates of a number of a larger field.
    fn split(&self, own: &Field, a: &Poly) -> Option<BTreeMap<Monomial, Self::N>>;
    /// A number in terms of the unknowns that stand for its roots.
    fn level(&self, a: &Self::N) -> Poly;
    fn positive(&self, a: &[Vec<Self::N>], left: &mut usize) -> Result<bool>;

    fn times(&self, a: &Self::N, b: &Self::N, left: &mut usize) -> Result<Self::N> {
        let mut out = self.number(&Q::zero());
        self.gather(&mut out, a, b, left)?;
        Ok(out)
    }

    /// The same for v / 2^bits, where all digits count.
    fn short(&self, v: &Int, bits: u64, left: &mut usize) -> Result<Option<Self::N>> {
        let mut list = vec![v.clone()];
        for b in self.basis() {
            let Some(b) = self.digits(b, bits) else {
                return Ok(None);
            };
            list.push(b);
        }
        let n = list.len();
        let unit = |i: usize| (0..n).map(move |j| Int::from(u8::from(i == j)));
        let mut rows: Vec<Vec<Int>> = (0..n)
            .map(|i| unit(i).chain([list[i].clone()]).collect())
            .collect();
        super::point::shorten(&mut rows, left)?;
        let c = rows.swap_remove(0);
        let size = |c: &Int| c.to_f64().unwrap_or(f64::MAX).abs();
        let top = c[..n].iter().map(size).fold(1.0, f64::max);
        // About so many equations of this length hold for any value.
        let chance = 0.25 * ((2.0 * top).log2() * n as f64 - bits as f64).exp2();
        if c[0].is_zero() || chance > 0.01 {
            return Ok(None);
        }
        let mut out = self.number(&Q::zero());
        for (b, k) in self.basis().iter().zip(&c[1..]) {
            let by = self.number(&-Q::new(k.clone(), c[0].clone()));
            self.gather(&mut out, b, &by, left)?;
        }
        Ok(Some(out))
    }
}

pub(super) struct Rationals;

impl Scalars for Rationals {
    type N = Q;
    fn number(&self, q: &Q) -> Q {
        q.clone()
    }
    fn vanishes(&self, a: &Q) -> bool {
        a.is_zero()
    }
    fn gather(&self, a: &mut Q, b: &Q, c: &Q, left: &mut usize) -> Result<()> {
        spend(left, price(once(b), once(c)) - 1)?;
        let v = b * c;
        spend(left, price(once(&*a), once(&v)) - 1)?;
        *a += v;
        Ok(())
    }
    fn minus(&self, a: &Q, b: &Q) -> Q {
        a - b
    }
    fn inverse(&self, a: &Q, _: &mut usize) -> Result<Option<Q>> {
        Ok((!a.is_zero()).then(|| a.recip()))
    }
    fn float(&self, a: &Q) -> f64 {
        polynomial::float(a)
    }
    fn digits(&self, a: &Q, bits: u64) -> Option<Int> {
        Some((a.numer() << bits) / a.denom())
    }
    fn basis(&self) -> &[Q] {
        static ONE: std::sync::LazyLock<[Q; 1]> = std::sync::LazyLock::new(|| [Q::one()]);
        &*ONE
    }
    fn near(&self, v: f64, tolerance: f64, _: &mut usize) -> Result<Option<Q>> {
        let t = tolerance * v.abs().max(1.0);
        let short = |q: &Q| {
            let d = polynomial::float(&Q::from_integer(q.denom().clone()));
            d * d * tolerance < 0.05
        };
        Ok(polynomial::simplest(v - t, v + t).filter(short))
    }
    fn prime(&self) -> u64 {
        (1 << 61) - 1
    }
    fn image(&self, a: &Q) -> Option<u64> {
        modulo(a, self.prime())
    }
    fn split(&self, _: &Field, a: &Poly) -> Option<BTreeMap<Monomial, Q>> {
        Some(a.0.clone())
    }
    fn level(&self, a: &Q) -> Poly {
        Poly::constant(a.clone())
    }
    fn positive(&self, a: &[Vec<Q>], left: &mut usize) -> Result<bool> {
        semidefinite(a, left)
    }
}

/// The numbers that some roots generate.
pub(super) struct Extension {
    field: Field,
    basis: Vec<Poly>,
    // The unknown that stands for each root.
    named: Vec<usize>,
    prime: u64,
    images: Vec<u64>,
}

impl Extension {
    pub fn new(field: Field, named: Vec<usize>) -> Option<Self> {
        let basis = field.basis();
        if basis.len() > 16 || named.len() != field.len() {
            return None;
        }
        // A prime that has a root for every equation.
        let odd = (1u64 << 59..1 << 61).rev().step_by(2);
        let (prime, images) = odd.filter(|p| prime(*p)).take(400).find_map(|p| {
            let mut images = vec![];
            for i in 0..field.len() {
                let f: Option<Vec<u64>> = field
                    .equation(i)
                    .iter()
                    .map(|c| image(c, &images, p))
                    .collect();
                images.push(zero(f?, p)?);
            }
            Some((p, images))
        })?;
        Some(Self {
            field,
            basis,
            named,
            prime,
            images,
        })
    }
}

impl Scalars for Extension {
    type N = Poly;
    fn number(&self, q: &Q) -> Poly {
        Poly::constant(q.clone())
    }
    fn vanishes(&self, a: &Poly) -> bool {
        a.is_zero()
    }
    fn gather(&self, a: &mut Poly, b: &Poly, c: &Poly, left: &mut usize) -> Result<()> {
        let v = self.field.product(b, c, left)?;
        spend(left, price(a.0.values(), once(&Q::one())))?;
        a.combine(&v, &Q::one());
        Ok(())
    }
    fn minus(&self, a: &Poly, b: &Poly) -> Poly {
        a.minus(b)
    }
    fn inverse(&self, a: &Poly, left: &mut usize) -> Result<Option<Poly>> {
        self.field.inverted(a, left)
    }
    fn float(&self, a: &Poly) -> f64 {
        self.field.float(a)
    }
    fn digits(&self, a: &Poly, bits: u64) -> Option<Int> {
        self.field.digits(a, bits)
    }
    fn basis(&self) -> &[Poly] {
        &self.basis
    }
    fn near(&self, v: f64, tolerance: f64, left: &mut usize) -> Result<Option<Poly>> {
        if let Some(q) = Rationals.near(v, tolerance, left)? {
            return Ok(Some(self.number(&q)));
        }
        let bits = -(tolerance * v.abs().max(1.0)).log2().ceil();
        let whole = Int::from_f64((v * bits.exp2()).round()).filter(|_| bits > 0.0);
        whole.map_or(Ok(None), |v| self.short(&v, bits as u64, left))
    }
    fn prime(&self) -> u64 {
        self.prime
    }
    fn image(&self, a: &Poly) -> Option<u64> {
        image(a, &self.images, self.prime)
    }
    fn split(&self, own: &Field, a: &Poly) -> Option<BTreeMap<Monomial, Poly>> {
        let place: Vec<usize> = (0..self.field.len())
            .map(|i| own.find(&self.field, i))
            .collect::<Option<_>>()?;
        let mut out: BTreeMap<Monomial, Poly> = BTreeMap::new();
        for (m, c) in &a.0 {
            let (mut inner, mut rest) = (Monomial::ONE, *m);
            for (i, k) in place.iter().enumerate() {
                let power = m.get(*k);
                inner = inner.times(Monomial::power(i, power));
                rest = rest.over(Monomial::power(*k, power));
            }
            out.entry(rest).or_default().add(inner, c.clone());
        }
        Some(out)
    }
    fn level(&self, a: &Poly) -> Poly {
        let mut out = Poly::default();
        for (m, c) in &a.0 {
            let name = |n: Monomial, (i, k)| n.times(Monomial::power(self.named[i], k));
            out.add(m.powers().fold(Monomial::ONE, name), c.clone());
        }
        out
    }
    fn positive(&self, a: &[Vec<Poly>], left: &mut usize) -> Result<bool> {
        self.field.positive(a, left)
    }
}

fn modulo(q: &Q, p: u64) -> Option<u64> {
    let big = Int::from(p);
    let part = |n: &Int| (((n % &big) + &big) % &big).to_u64();
    let (a, b) = (part(q.numer())?, part(q.denom())?);
    (b != 0).then(|| multiply(a, invert(b, p), p))
}

pub(super) fn multiply(a: u64, b: u64, p: u64) -> u64 {
    (u128::from(a) * u128::from(b) % u128::from(p)) as u64
}

fn power(mut b: u64, mut k: u64, p: u64) -> u64 {
    let mut out = 1;
    while k > 0 {
        if k & 1 == 1 {
            out = multiply(out, b, p);
        }
        b = multiply(b, b, p);
        k >>= 1;
    }
    out
}

pub(super) fn invert(a: u64, p: u64) -> u64 {
    power(a, p - 2, p)
}

fn prime(p: u64) -> bool {
    let twos = (p - 1).trailing_zeros();
    // These bases decide every number below 2^64.
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
        .into_iter()
        .all(|b| {
            let mut x = power(b, (p - 1) >> twos, p);
            x == 1
                || (0..twos).any(|_| {
                    let hit = x == p - 1;
                    x = multiply(x, x, p);
                    hit
                })
        })
}

fn image(a: &Poly, x: &[u64], p: u64) -> Option<u64> {
    a.0.iter().try_fold(0, |sum, (m, c)| {
        let at = |v, (i, k): (usize, u32)| multiply(v, power(x[i], u64::from(k), p), p);
        Some((sum + m.powers().fold(modulo(c, p)?, at)) % p)
    })
}

/// A root of a monic polynomial modulo a prime, coefficients ascending.
fn zero(f: Vec<u64>, p: u64) -> Option<u64> {
    let trim = |mut f: Vec<u64>| {
        while f.last() == Some(&0) {
            f.pop();
        }
        f
    };
    let rest = |mut f: Vec<u64>, g: &[u64]| {
        while f.len() >= g.len() {
            let c = multiply(*f.last().unwrap(), invert(*g.last().unwrap(), p), p);
            let at = f.len() - g.len();
            for (i, v) in g.iter().enumerate() {
                f[at + i] = (f[at + i] + p - multiply(c, *v, p)) % p;
            }
            f = trim(f);
        }
        f
    };
    let common = |mut f: Vec<u64>, mut g: Vec<u64>| {
        while !g.is_empty() {
            (f, g) = (g.clone(), rest(f, &g));
        }
        f
    };
    // b^k - c modulo g.
    let raised = |mut b: Vec<u64>, mut k: u64, c: Vec<u64>, g: &[u64]| {
        let product = |a: &[u64], b: &[u64]| {
            let mut out = vec![0; a.len() + b.len()];
            for (i, x) in a.iter().enumerate() {
                for (j, y) in b.iter().enumerate() {
                    out[i + j] = (out[i + j] + multiply(*x, *y, p)) % p;
                }
            }
            rest(trim(out), g)
        };
        let mut out = vec![1];
        while k > 0 {
            if k & 1 == 1 {
                out = product(&out, &b);
            }
            b = product(&b, &b);
            k >>= 1;
        }
        out.resize(out.len().max(c.len()), 0);
        out.iter_mut()
            .zip(&c)
            .for_each(|(x, y)| *x = (*x + p - y) % p);
        trim(out)
    };
    // Keep the linear factors, then split them until one is left.
    let mut g = common(f.clone(), raised(vec![0, 1], p, vec![0, 1], &f));
    for shift in 1..64 {
        match g.len() {
            0 | 1 => return None,
            2 => return Some(multiply(p - g[0], invert(g[1], p), p) % p),
            _ => {}
        }
        let h = common(g.clone(), raised(vec![shift, 1], (p - 1) / 2, vec![1], &g));
        if h.len() > 1 && h.len() < g.len() {
            g = h;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn arithmetic_in_an_extension() {
        let mut f = Field::default();
        f.read("0 + 1*sqrt(3)").unwrap();
        f.read("root([-2, 0, 0, 1], 1, 2)").unwrap();
        let k = Extension::new(f, vec![5, 6]).unwrap();
        let mut a = Poly::unknown(0);
        a.add(Monomial::power(1, 2), Q::new(2.into(), 3.into()));
        a.add(Monomial::ONE, Q::from_integer(7.into()));
        let left = &mut 10_000;
        let b = k.inverse(&a, left).unwrap().unwrap();
        assert_eq!(k.times(&a, &b, left), Ok(Poly::constant(Q::one())));
        assert!(*left < 9_800 && k.times(&a, &b, &mut 9).is_err());
        let (x, y) = (k.image(&a).unwrap(), k.image(&b).unwrap());
        assert_eq!(multiply(x, y, k.prime()), 1);
        assert!((k.float(&a) * k.float(&b) - 1.0).abs() < 1e-12);
        let r = k.images[0];
        assert_eq!(multiply(r, r, k.prime), 3);
        assert_eq!(k.inverse(&Poly::default(), left), Ok(None));
    }
}
