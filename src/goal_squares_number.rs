//! Real numbers made from rational ones by square roots and by roots of
//! polynomials. A number is a polynomial in the roots it needs, reduced by
//! their equations, so equality is exact. Signs come from outward rounding.
use super::{
    polynomial::{price, Monomial, Poly, Terms},
    spend,
};
use crate::{Int, Rational as Q, Result};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::{cmp::Ordering, collections::BTreeMap};

const BAD: &str = "invalid number";
const ROOTS: usize = 16;
const TALLEST: usize = 8;

/// The only root of a monic polynomial between two rational numbers. The
/// coefficients ascend and use earlier roots only.
#[derive(Clone, Debug)]
struct Root {
    text: String,
    polynomial: Vec<Poly>,
    between: (Q, Q),
    // With FINE binary digits.
    near: Interval,
}

#[derive(Clone, Debug, Default)]
pub(in crate::goal) struct Field {
    roots: Vec<Root>,
}

// Both ends are multiples of 2^-bits.
#[derive(Clone, Debug)]
struct Interval(Int, Int);
const FINE: u64 = 640;

impl Interval {
    fn of(q: &Q, bits: u64) -> Self {
        let scaled = q * Q::from_integer(Int::one() << bits);
        Self(scaled.floor().to_integer(), scaled.ceil().to_integer())
    }
    fn plus(&self, o: &Self) -> Self {
        Self(&self.0 + &o.0, &self.1 + &o.1)
    }
    fn times(&self, o: &Self, bits: u64) -> Self {
        let ends = [
            &self.0 * &o.0,
            &self.0 * &o.1,
            &self.1 * &o.0,
            &self.1 * &o.1,
        ];
        let (low, high) = (ends.iter().min().unwrap(), ends.iter().max().unwrap());
        // Shifting rounds down.
        Self(low >> bits, (high >> bits) + 1)
    }
    fn sign(&self) -> Option<Ordering> {
        if self.0.is_positive() {
            Some(Ordering::Greater)
        } else if self.1.is_negative() {
            Some(Ordering::Less)
        } else if self.0.is_zero() && self.1.is_zero() {
            Some(Ordering::Equal)
        } else {
            None
        }
    }
}

fn evaluate(p: &Poly, x: &[Interval], bits: u64) -> Interval {
    let mut sum = Interval(Int::zero(), Int::zero());
    for (m, c) in &p.0 {
        let mut term = Interval::of(c, bits);
        for (i, k) in m.powers() {
            for _ in 0..k {
                term = term.times(&x[i], bits);
            }
        }
        sum = sum.plus(&term);
    }
    sum
}

/// Enclosures of the coefficients of a polynomial in one more root.
fn enclosed(p: &[Poly], earlier: &[Interval], bits: u64) -> Vec<Interval> {
    p.iter().map(|c| evaluate(c, earlier, bits)).collect()
}

fn horner(p: &[Interval], x: &Interval, bits: u64) -> Interval {
    let zero = Interval(Int::zero(), Int::zero());
    p.iter()
        .rev()
        .fold(zero, |sum, c| sum.times(x, bits).plus(c))
}

/// n = s * s * d. Only squares of small primes and of the rest are found, so
/// d can keep a square of two large primes.
fn square_free(n: &Int) -> Option<(Int, Int)> {
    let mut n = n.to_u128().filter(|n| *n > 0)?;
    let (mut s, mut d, mut p) = (1u128, 1u128, 2);
    while p < 1 << 14 && p * p <= n {
        while n % (p * p) == 0 {
            n /= p * p;
            s *= p;
        }
        if n % p == 0 {
            n /= p;
            d *= p;
        }
        p += 1;
    }
    let r = n.isqrt();
    if r * r == n {
        (s, n) = (s * r, 1);
    }
    Some((s.into(), Int::from(d) * n))
}

impl Field {
    /// Enclosures of all roots, with at most FINE binary digits.
    fn enclosures(&self, bits: u64) -> Vec<Interval> {
        let one = |r: &Root| Interval(&r.near.0 >> (FINE - bits), (&r.near.1 >> (FINE - bits)) + 1);
        self.roots.iter().map(one).collect()
    }

    /// Enclose the only root between two bounds.
    fn enclose(&self, p: &[Poly], lower: &Q, upper: &Q) -> Option<Interval> {
        let x: Vec<Interval> = self.roots.iter().map(|r| r.near.clone()).collect();
        if p.len() == 3 && p[1].is_zero() && lower.is_zero() {
            let Interval(low, high) = evaluate(&p[0].scaled(&-Q::one()), &x, FINE);
            let root = |v: Int| (v.max(Int::zero()) << FINE).sqrt();
            return Some(Interval(root(low), root(high) + 1));
        }
        let (mut low, mut high) = (Interval::of(lower, FINE).0, Interval::of(upper, FINE).1);
        let p = enclosed(p, &x, FINE);
        let at = |v: &Int| horner(&p, &Interval(v.clone(), v.clone()), FINE).sign();
        let up = at(&high)?;
        while &high - &low > Int::one() {
            let middle: Int = (&low + &high) >> 1;
            match at(&middle) {
                Some(s) if s == up => high = middle,
                Some(Ordering::Equal) => (low, high) = (middle.clone(), middle),
                Some(_) => low = middle,
                // Too close to tell: keep the enclosure as it is.
                None => break,
            }
        }
        Some(Interval(low, high))
    }

    /// The sign, unless the number is too close to zero to decide.
    pub fn sign(&self, p: &Poly) -> Option<Ordering> {
        let p = self.reduce(p.clone());
        if let Some(q) = rational(&p) {
            return Some(q.cmp(&Q::zero()));
        }
        let at = |bits| evaluate(&p, &self.enclosures(bits), bits).sign();
        [64, 192, FINE].into_iter().find_map(at)
    }

    fn reduced(&self, mut p: Poly, left: &mut usize) -> Result<Poly> {
        for (i, r) in self.roots.iter().enumerate().rev() {
            let d = r.polynomial.len() as u32 - 1;
            while let Some(k) = p.0.keys().map(|m| m.get(i)).max().filter(|k| *k >= d) {
                spend(left, p.0.len())?;
                let mut next = Poly::default();
                let mut top = Poly::default();
                for (m, c) in std::mem::take(&mut p.0) {
                    if m.get(i) < k {
                        next.0.insert(m, c);
                    } else {
                        top.0.insert(m.over(Monomial::power(i, d)), -c);
                    }
                }
                for (j, q) in r.polynomial[..d as usize].iter().enumerate() {
                    spend(left, price(top.0.values(), q.0.values()))?;
                    let part = top.times(q);
                    next.shifted(&part, Monomial::power(i, j as u32), &Q::one());
                }
                p = next;
            }
        }
        Ok(p)
    }

    /// A product within the budget.
    pub fn product(&self, a: &Poly, b: &Poly, left: &mut usize) -> Result<Poly> {
        spend(left, price(a.0.values(), b.0.values()))?;
        self.reduced(a.times(b), left)
    }

    pub fn reduce(&self, p: Poly) -> Poly {
        self.reduced(p, &mut { usize::MAX }).expect("no limit")
    }

    /// Only for numbers that a search made. A text can name longer ones.
    pub fn times(&self, a: &Poly, b: &Poly) -> Poly {
        self.reduce(a.times(b))
    }

    /// The value of a polynomial at a point.
    pub fn value(&self, p: &impl Terms, x: &[Poly], left: &mut usize) -> Result<Poly> {
        let mut sum = Poly::default();
        for (m, c) in p.terms() {
            spend(left, 16)?;
            let mut y = Poly::constant(c.clone());
            for (i, k) in m {
                for _ in 0..k {
                    y = self.product(&y, &x[i], left)?;
                }
            }
            sum.combine(&y, &Q::one());
        }
        Ok(sum)
    }

    /// Products of roots that span all numbers of the field.
    pub fn basis(&self) -> Vec<Poly> {
        let mut out = vec![Monomial::ONE];
        for (i, r) in self.roots.iter().enumerate() {
            let d = r.polynomial.len() as u32 - 1;
            out = (0..d)
                .flat_map(|k| out.iter().map(move |m| m.times(Monomial::power(i, k))))
                .collect();
        }
        out.into_iter().map(|m| Poly::term(m, Q::one())).collect()
    }

    /// One divided by the number, if it is not zero.
    pub fn inverse(&self, a: &Poly) -> Option<Poly> {
        self.inverted(a, &mut { usize::MAX }).expect("no limit")
    }

    /// The same within the budget.
    pub fn inverted(&self, a: &Poly, left: &mut usize) -> Result<Option<Poly>> {
        if let Some(q) = rational(a) {
            return Ok((!q.is_zero()).then(|| Poly::constant(q.recip())));
        }
        // Solve a * x = 1 for the coordinates of x.
        let mut rows = vec![];
        for b in self.basis() {
            rows.push((self.product(a, &b, left)?, b));
        }
        for k in 0..rows.len() {
            let Some(&m) = rows[k].0 .0.keys().next() else {
                return Ok(None);
            };
            let by = rows[k].0.get(m).recip();
            rows[k] = (rows[k].0.scaled(&by), rows[k].1.scaled(&by));
            let (p, x) = rows[k].clone();
            for (i, row) in rows.iter_mut().enumerate() {
                let c = -row.0.get(m);
                if i != k && !c.is_zero() {
                    let all = p.0.values().chain(x.0.values());
                    spend(left, price(all, std::iter::once(&c)))?;
                    row.0.combine(&p, &c);
                    row.1.combine(&x, &c);
                }
            }
        }
        let own = rows.into_iter().find(|r| r.0.degree() == 0);
        Ok(own.map(|r| r.1))
    }

    /// The number times 2^bits, up to a few units.
    pub fn digits(&self, p: &Poly, bits: u64) -> Option<Int> {
        let Interval(low, high) = evaluate(p, &self.enclosures(bits + 64), bits + 64);
        ((&high - &low).bits() < 64).then(|| (low + high) >> 65)
    }

    pub fn float(&self, p: &Poly) -> f64 {
        let Interval(low, high) = evaluate(p, &self.enclosures(96), 96);
        super::polynomial::float(&Q::new(low + high, Int::one() << 97))
    }

    /// The nonnegative square root.
    pub fn sqrt(&mut self, p: &Poly) -> Option<Poly> {
        self.rooted(p, square_free)
    }

    /// The same also for numbers that are too large to look for squares in
    /// them. The proof of an example has no other choice.
    pub fn any_sqrt(&mut self, p: &Poly) -> Option<Poly> {
        self.rooted(p, |n| {
            let root = n.sqrt();
            let whole = &root * &root == *n;
            let whole = whole.then(|| (root, Int::one()));
            square_free(n)
                .or(whole)
                .or_else(|| Some((Int::one(), n.clone())))
        })
    }

    fn rooted(&mut self, p: &Poly, split: impl Fn(&Int) -> Option<(Int, Int)>) -> Option<Poly> {
        let p = self.reduce(p.clone());
        let mut outside = Q::one();
        let mut inside = p.clone();
        if let Some(q) = rational(&p) {
            if q.is_zero() {
                return Some(Poly::default());
            }
            let (s, d) = split(&(q.numer() * q.denom()))?;
            let done = d.is_one();
            outside = Q::new(s, q.denom().clone());
            inside = Poly::constant(Q::from_integer(d));
            if done {
                return Some(Poly::constant(outside));
            }
            if let Some(p) = self.product_of_roots(&inside) {
                return Some(p.scaled(&outside));
            }
        }
        if self.sign(&inside)? != Ordering::Greater {
            return None;
        }
        let text = format!("sqrt({})", self.write(&inside));
        let bits = 16;
        let top = evaluate(&inside, &self.enclosures(bits), bits).1;
        let upper = Q::new(top, Int::one() << bits) + Q::from_integer(2.into());
        let polynomial = vec![inside.scaled(&-Q::one()), Poly::default(), one()];
        let i = self.adjoin(text, polynomial, &Q::zero(), &upper)?;
        Some(Poly::term(Monomial::power(i, 1), outside))
    }

    /// The integer whose square root this root is.
    fn radicand(&self, i: usize) -> Option<Int> {
        let inside = self.roots[i].text.strip_prefix("sqrt(")?;
        inside.strip_suffix(')')?.parse().ok()
    }

    /// The square root of an integer in terms of earlier ones: sqrt(6) is
    /// sqrt(2) * sqrt(3). A root of its own would hide that they are equal.
    fn product_of_roots(&self, inside: &Poly) -> Option<Poly> {
        let d = rational(inside)?.to_integer();
        let known: Vec<(usize, Int)> = (0..self.roots.len())
            .filter_map(|i| Some((i, self.radicand(i)?)))
            .take(10)
            .collect();
        (1usize..1 << known.len()).find_map(|set| {
            let used = || (0..known.len()).filter(|k| set >> k & 1 == 1);
            let by = used().fold(Int::one(), |by, k| by * &known[k].1);
            let root = (&d * &by).sqrt();
            let m = used().fold(Monomial::ONE, |m, k| {
                m.times(Monomial::power(known[k].0, 1))
            });
            (&root * &root == &d * &by).then(|| Poly::term(m, Q::new(root, by)))
        })
    }

    /// The only root of a monic polynomial between two bounds.
    pub fn root(&mut self, polynomial: Vec<Poly>, lower: Q, upper: Q) -> Option<Poly> {
        let d = polynomial.len().checked_sub(1)?;
        if !(2..=TALLEST).contains(&d) || polynomial[d] != one() || lower >= upper {
            return None;
        }
        let polynomial: Vec<_> = polynomial.into_iter().map(|p| self.reduce(p)).collect();
        // The ends have opposite signs and the slope keeps one sign between.
        let bits = 256;
        let x = self.enclosures(bits);
        let near = enclosed(&polynomial, &x, bits);
        let at = |q: &Q| horner(&near, &Interval::of(q, bits), bits).sign();
        let slope: Vec<_> = (1..=d)
            .map(|k| polynomial[k].scaled(&Q::from_integer(k.into())))
            .collect();
        let all = Interval(Interval::of(&lower, bits).0, Interval::of(&upper, bits).1);
        let steep = horner(&enclosed(&slope, &x, bits), &all, bits).sign()?;
        let ends = (at(&lower)?, at(&upper)?);
        if steep == Ordering::Equal
            || !matches!(
                ends,
                (Ordering::Less, Ordering::Greater) | (Ordering::Greater, Ordering::Less)
            )
        {
            return None;
        }
        let list: Vec<_> = polynomial.iter().map(|p| self.write(p)).collect();
        let text = format!("root([{}], {lower}, {upper})", list.join(", "));
        let i = self.adjoin(text, polynomial, &lower, &upper)?;
        Some(Poly::unknown(i))
    }

    /// The place of a root, which is enclosed only once.
    fn adjoin(
        &mut self,
        text: String,
        polynomial: Vec<Poly>,
        lower: &Q,
        upper: &Q,
    ) -> Option<usize> {
        if let Some(i) = self.roots.iter().position(|o| o.text == text) {
            return Some(i);
        }
        if self.roots.len() == ROOTS {
            return None;
        }
        let near = self.enclose(&polynomial, lower, upper)?;
        self.roots.push(Root {
            text,
            polynomial,
            between: (lower.clone(), upper.clone()),
            near,
        });
        Some(self.roots.len() - 1)
    }

    /// A rational number, or a rational number plus multiples of roots. Square
    /// roots of integers become one, so equal numbers made from them have the
    /// same text.
    pub fn write(&self, p: &Poly) -> String {
        let mut terms = BTreeMap::<(usize, String), Q>::new();
        for (m, c) in &p.0 {
            let (mut inside, mut by, mut names) = (Int::one(), c.clone(), vec![]);
            for (i, k) in m.powers() {
                match self.radicand(i).filter(|_| k == 1) {
                    Some(d) => {
                        let common = inside.gcd(&d);
                        inside = inside / &common * (d / &common);
                        by *= Q::from_integer(common);
                    }
                    None if k == 1 => names.push(format!("*{}", self.roots[i].text)),
                    None => names.push(format!("*{}^{k}", self.roots[i].text)),
                }
            }
            if !inside.is_one() {
                names.push(format!("*sqrt({inside})"));
            }
            names.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
            let name = names.concat();
            *terms.entry((name.len(), name)).or_default() += by;
        }
        let constant = terms.remove(&(0, String::new())).unwrap_or_default();
        let mut out = constant.to_string();
        for ((_, name), c) in terms.iter().filter(|t| !t.1.is_zero()) {
            out += &format!(" + {c}{name}");
        }
        out
    }

    /// Which root this number is, if it is one of them.
    pub fn index(&self, p: &Poly) -> Option<usize> {
        (0..self.roots.len()).find(|&i| *p == Poly::unknown(i))
    }

    /// All roots that a number needs, earlier ones first.
    pub fn roots_of(&self, p: &Poly) -> Vec<String> {
        let mut need = vec![false; self.roots.len()];
        let mark = |p: &Poly, need: &mut Vec<bool>| {
            p.0.keys()
                .flat_map(|m| m.powers())
                .for_each(|(i, _)| need[i] = true);
        };
        mark(p, &mut need);
        for i in (0..need.len()).rev() {
            if need[i] {
                self.roots[i]
                    .polynomial
                    .iter()
                    .for_each(|p| mark(p, &mut need));
            }
        }
        let name = |i: usize| format!("0 + 1*{}", self.roots[i].text);
        (0..need.len()).filter(|&i| need[i]).map(name).collect()
    }

    /// The place of a root of another field.
    pub fn find(&self, o: &Self, i: usize) -> Option<usize> {
        self.roots.iter().position(|r| r.text == o.roots[i].text)
    }

    /// The coefficients of the equation of a root.
    pub fn equation(&self, i: usize) -> &[Poly] {
        &self.roots[i].polynomial
    }

    /// The bounds that tell a root from the others of its polynomial. The
    /// nonnegative square root needs no upper one.
    pub fn between(&self, i: usize) -> (&Q, Option<&Q>) {
        let Root { text, between, .. } = &self.roots[i];
        (
            &between.0,
            (!text.starts_with("sqrt(")).then_some(&between.1),
        )
    }

    /// Rational numbers with this many binary digits, close below and above
    /// a root.
    pub fn bounds(&self, i: usize, bits: u64) -> (Q, Q) {
        let bits = bits.min(FINE);
        let Interval(low, high) = &self.roots[i].near;
        let short = |n: Int| Q::new(n, Int::one() << bits);
        (
            short(low >> (FINE - bits)),
            short((high >> (FINE - bits)) + 1),
        )
    }

    pub fn len(&self) -> usize {
        self.roots.len()
    }

    /// Whether a symmetric matrix of numbers is positive. Rational bounds
    /// decide, so a matrix at the edge can be refused.
    pub fn positive(&self, a: &[Vec<Poly>], left: &mut usize) -> Result<bool> {
        let n = a.len();
        let bits = 192;
        let x = self.enclosures(bits);
        let unit = Q::new(Int::one(), Int::one() << (bits + 1));
        let mut near = vec![vec![Q::zero(); n]; n];
        for i in 0..n {
            for j in 0..n {
                if let Some(q) = rational(&a[i][j]) {
                    near[i][j] += q;
                    continue;
                }
                // The diagonal pays for half of the width.
                let Interval(low, high) = evaluate(&a[i][j], &x, bits);
                near[i][i] -= Q::from_integer(&high - &low) * &unit;
                near[i][j] += Q::from_integer(low + high) * &unit;
            }
        }
        super::semidefinite(&near, left)
    }

    /// Only sums of products of different roots, each below the power that
    /// its equation reduces. So nothing grows while a text is read.
    pub fn read(&mut self, text: &str) -> Result<Poly> {
        if text.len() > 65536 {
            return Err(BAD.into());
        }
        let mut rest = text;
        let p = self.sum(&mut rest, 0)?;
        if rest.is_empty() {
            Ok(p)
        } else {
            Err(BAD.into())
        }
    }

    fn sum(&mut self, rest: &mut &str, depth: usize) -> Result<Poly> {
        let mut p = self.term(rest, depth)?;
        while let Some(tail) = rest.strip_prefix(" + ") {
            *rest = tail;
            p.combine(&self.term(rest, depth)?, &Q::one());
        }
        Ok(p)
    }

    /// Whether the equations of the roots change nothing.
    fn short(&self, p: Poly) -> Result<Poly> {
        let low = |(i, k): (usize, u32)| k + 1 < self.roots[i].polynomial.len() as u32;
        let short = p.0.keys().all(|m| m.powers().all(low));
        short.then_some(p).ok_or_else(|| BAD.into())
    }

    fn term(&mut self, rest: &mut &str, depth: usize) -> Result<Poly> {
        let mut p = self.factor(rest, depth)?;
        while let Some(tail) = rest.strip_prefix('*') {
            *rest = tail;
            let q = self.factor(rest, depth)?;
            p = self.short(p.times(&q))?;
        }
        Ok(p)
    }

    fn factor(&mut self, rest: &mut &str, depth: usize) -> Result<Poly> {
        if depth > 6 {
            return Err(BAD.into());
        }
        let bad = || BAD.to_string();
        if let Some(tail) = rest.strip_prefix("sqrt(") {
            *rest = tail;
            let inside = self.sum(rest, depth + 1)?;
            *rest = rest.strip_prefix(')').ok_or_else(bad)?;
            let p = self.sqrt(&inside).ok_or_else(bad)?;
            return self.raised(p, rest);
        }
        if let Some(tail) = rest.strip_prefix("root([") {
            *rest = tail;
            let mut list = vec![self.sum(rest, depth + 1)?];
            while let Some(tail) = rest.strip_prefix(", ") {
                *rest = tail;
                list.push(self.sum(rest, depth + 1)?);
                if list.len() > TALLEST + 1 {
                    return Err(bad());
                }
            }
            *rest = rest.strip_prefix("], ").ok_or_else(bad)?;
            let lower = fraction(rest)?;
            *rest = rest.strip_prefix(", ").ok_or_else(bad)?;
            let upper = fraction(rest)?;
            *rest = rest.strip_prefix(')').ok_or_else(bad)?;
            let p = self.root(list, lower, upper).ok_or_else(bad)?;
            return self.raised(p, rest);
        }
        fraction(rest).map(Poly::constant)
    }

    fn raised(&self, p: Poly, rest: &mut &str) -> Result<Poly> {
        let Some(tail) = rest.strip_prefix('^') else {
            return Ok(p);
        };
        let n = tail.bytes().take_while(u8::is_ascii_digit).count();
        let k: u32 = tail[..n].parse().map_err(|_| BAD)?;
        *rest = &tail[n..];
        if k == 0 || k as usize > TALLEST {
            return Err(BAD.into());
        }
        self.short((1..k).fold(p.clone(), |q, _| q.times(&p)))
    }
}

fn one() -> Poly {
    Poly::constant(Q::one())
}

pub(in crate::goal) fn rational(p: &Poly) -> Option<Q> {
    (p.degree() == 0).then(|| p.get(Monomial::ONE))
}

fn fraction(rest: &mut &str) -> Result<Q> {
    let part = |c: u8| c.is_ascii_digit() || c == b'/' || c == b'-';
    let n = rest.bytes().take_while(|&c| part(c)).count();
    let q = crate::goal::projection::number(&rest[..n])?;
    *rest = &rest[n..];
    Ok(q)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn q(a: i64, b: i64) -> Q {
        Q::new(a.into(), b.into())
    }
    #[test]
    fn nested_square_roots() {
        let mut f = Field::default();
        // The cosine of 36 degrees squared is (3 + sqrt(5)) / 8.
        let r = f.sqrt(&Poly::constant(q(5, 1))).unwrap();
        let mut p = r.scaled(&q(1, 8));
        p.add(Monomial::ONE, q(3, 8));
        let c = f.sqrt(&p).unwrap();
        assert_eq!(f.write(&c), "0 + 1*sqrt(3/8 + 1/8*sqrt(5))");
        assert_eq!(f.times(&c, &c), p);
        let mut g = Field::default();
        let again = g.read(&f.write(&c)).unwrap();
        assert_eq!(g.write(&again), f.write(&c));
        // Slightly below and above.
        let mut low = c.clone();
        low.add(Monomial::ONE, q(-80901, 100000));
        assert_eq!(f.sign(&low), Some(Ordering::Greater));
        low.add(Monomial::ONE, q(-1, 100000));
        assert_eq!(f.sign(&low), Some(Ordering::Less));
        assert_eq!(
            f.sqrt(&Poly::constant(q(12, 25))).map(|p| f.write(&p)),
            Some("0 + 2/5*sqrt(3)".into())
        );
        assert!(f.sqrt(&Poly::constant(q(-1, 2))).is_none());
    }
    #[test]
    fn equal_sums_of_roots_have_one_text() {
        let root = |f: &mut Field, n: i64| f.sqrt(&Poly::constant(q(n, 1))).unwrap();
        let mut texts = std::collections::BTreeSet::new();
        for order in [[2, 3, 6], [6, 2, 3], [3, 6, 2], [6, 3, 2]] {
            let mut f = Field::default();
            let r = order.map(|n| root(&mut f, n));
            assert_eq!(f.len(), 2);
            let mut sum = Poly::constant(q(1, 1));
            for (r, n) in r.iter().zip(order) {
                sum.combine(r, &q(1, n));
            }
            let text = f.write(&sum);
            let mut g = Field::default();
            let again = g.read(&text).unwrap();
            assert_eq!(g.write(&again), text);
            texts.insert(text);
        }
        let one = "1 + 1/2*sqrt(2) + 1/3*sqrt(3) + 1/6*sqrt(6)";
        assert_eq!(texts.into_iter().collect::<Vec<_>>(), [one]);
        let mut f = Field::default();
        let (a, b) = (root(&mut f, 10), root(&mut f, 15));
        assert_eq!(f.write(&f.times(&a, &b)), "0 + 5*sqrt(6)");
        assert_eq!(root(&mut f, 24), f.times(&a, &b).scaled(&q(2, 5)));
    }
    #[test]
    fn cubic_root_and_refusals() {
        let mut f = Field::default();
        let x = f.read("root([-2, 0, 0, 1], 1, 2)").unwrap();
        // A power that the equation reduces is not a spelling of `write`.
        for bad in ["^0", "^3", "^2*root([-2, 0, 0, 1], 1, 2)"] {
            let text = format!("0 + 1*root([-2, 0, 0, 1], 1, 2){bad}");
            assert!(f.read(&text).is_err(), "{text}");
        }
        let cube = f.times(&f.times(&x, &x), &x);
        assert_eq!(rational(&cube), Some(q(2, 1)));
        assert!((f.float(&x) - 2f64.cbrt()).abs() < 1e-15);
        for bad in [
            "root([-2, 0, 0, 1], 2, 3)",
            // Two roots, or a slope that vanishes in between.
            "root([-1, 0, 1], -2, 2)",
            "root([-1, 0, 1], -1/2, 2)",
            "sqrt(-1)",
            "1 +2",
            "sqrt(2",
            "2/0",
            "",
        ] {
            assert!(Field::default().read(bad).is_err(), "{bad}");
        }
        assert_eq!(
            Field::default().read("0 + 1*sqrt(4)").map(|p| rational(&p)),
            Ok(Some(q(2, 1)))
        );
    }
}
