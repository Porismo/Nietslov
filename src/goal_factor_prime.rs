//! Factors of a polynomial in one unknown with whole coefficients. Modulo a
//! prime the factors split by their degrees, and those of one degree by
//! chance. Lifted to a power of the prime above every coefficient that a
//! factor can have, products of a few of them are the candidates, and exact
//! division decides. Smaller products come first, so every factor found is
//! irreducible.
use crate::{
    questions::{divide, primitive, Poly},
    Int, Result,
};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

pub(super) const SPENT: &str = "budget exhausted";
/// Primes to compare before the one with the fewest factors is lifted, and
/// fewer for a degree above `LONG`, where each costs the cube of the degree.
const PRIMES: usize = 6;
const LONG: usize = 64;

pub(super) fn spend(left: &mut usize, n: usize) -> Result<()> {
    *left = left.checked_sub(n).ok_or(SPENT)?;
    Ok(())
}

/// The machine words of a number.
pub(super) fn words(x: &Int) -> usize {
    1 + x.bits() as usize / 64
}

fn longest(p: &[Int]) -> usize {
    p.iter().map(words).max().unwrap_or(1)
}

fn trim(mut p: Poly) -> Poly {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
    p
}

pub(super) fn derivative(p: &[Int]) -> Poly {
    let terms = p.iter().enumerate().skip(1);
    terms.map(|(i, c)| c * Int::from(i)).collect()
}

/// Exact division, or none.
pub(super) fn over(p: &[Int], by: &[Int], left: &mut usize) -> Result<Option<Poly>> {
    if p.is_empty() {
        return Ok(Some(vec![]));
    }
    let steps = (p.len() + 1).saturating_sub(by.len());
    spend(left, steps * by.len() * longest(p) * longest(by))?;
    Ok(divide(p, by))
}

fn difference(a: &[Int], b: &[Int]) -> Poly {
    let mut out = a.to_vec();
    out.resize(a.len().max(b.len()), Int::zero());
    for (x, y) in out.iter_mut().zip(b) {
        *x -= y;
    }
    trim(out)
}

/// A primitive polynomial with a positive leading coefficient as a product of
/// powers of polynomials without square factors, coprime to each other.
pub(super) fn powers(f: &[Int], left: &mut usize) -> Result<Vec<(Poly, usize)>> {
    let inexact = || "inexact division".to_string();
    let d = derivative(f);
    let g = common(f, &d, left)?;
    let mut c = over(f, &g, left)?.ok_or_else(inexact)?;
    let own = over(&d, &g, left)?.ok_or_else(inexact)?;
    let mut e = difference(&own, &derivative(&c));
    let mut out = vec![];
    for k in 1.. {
        if c.len() < 2 {
            break;
        }
        let a = common(&c, &e, left)?;
        c = over(&c, &a, left)?.ok_or_else(inexact)?;
        let own = over(&e, &a, left)?.ok_or_else(inexact)?;
        e = difference(&own, &derivative(&c));
        if a.len() > 1 {
            out.push((a, k));
        }
    }
    Ok(out)
}

/// Coefficients modulo a prime from the constant upwards, without zeros at
/// the top. The prime is below 2^32, so that products fit.
type Fp = Vec<u64>;
/// A prime, the factors of each degree modulo it and how many there are.
type Split = (u64, Vec<(usize, Fp)>, usize);

fn tidy(mut a: Fp) -> Fp {
    while a.last() == Some(&0) {
        a.pop();
    }
    a
}

fn power(mut a: u64, mut e: u64, p: u64) -> u64 {
    let mut out = 1;
    while e > 0 {
        if e & 1 == 1 {
            out = out * a % p;
        }
        a = a * a % p;
        e >>= 1;
    }
    out
}

fn inverse(a: u64, p: u64) -> u64 {
    power(a, p - 2, p)
}

fn scale(a: &[u64], k: u64, p: u64) -> Fp {
    tidy(a.iter().map(|x| x * k % p).collect())
}

fn monic(a: Fp, p: u64) -> Fp {
    match a.last() {
        Some(&lead) => scale(&a, inverse(lead, p), p),
        None => a,
    }
}

fn reduce(f: &[Int], p: u64) -> Fp {
    let m = Int::from(p);
    let own = f
        .iter()
        .map(|c| c.mod_floor(&m).to_u64().unwrap_or_default());
    tidy(own.collect())
}

fn minus(a: &[u64], b: &[u64], p: u64) -> Fp {
    let mut out = a.to_vec();
    out.resize(a.len().max(b.len()), 0);
    for (x, y) in out.iter_mut().zip(b) {
        *x = (*x + p - y) % p;
    }
    tidy(out)
}

fn times(a: &[u64], b: &[u64], p: u64, left: &mut usize) -> Result<Fp> {
    if a.is_empty() || b.is_empty() {
        return Ok(vec![]);
    }
    spend(left, a.len() * b.len())?;
    let mut out = vec![0; a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] = (out[i + j] + x * y) % p;
        }
    }
    Ok(tidy(out))
}

/// Quotient and remainder by a polynomial that is not zero.
fn divided(a: &[u64], m: &[u64], p: u64, left: &mut usize) -> Result<(Fp, Fp)> {
    let n = m.len();
    if a.len() < n {
        return Ok((vec![], a.to_vec()));
    }
    spend(left, (a.len() - n + 1) * n)?;
    let lead = inverse(m[n - 1], p);
    let (mut r, mut q) = (a.to_vec(), vec![0; a.len() - n + 1]);
    for i in (0..q.len()).rev() {
        let c = r[i + n - 1] * lead % p;
        q[i] = c;
        if c != 0 {
            for (j, y) in m.iter().enumerate() {
                r[i + j] = (r[i + j] + (p - c) * y) % p;
            }
        }
    }
    r.truncate(n - 1);
    Ok((tidy(q), tidy(r)))
}

fn rest(a: &[u64], m: &[u64], p: u64, left: &mut usize) -> Result<Fp> {
    Ok(divided(a, m, p, left)?.1)
}

fn gcd(mut a: Fp, mut b: Fp, p: u64, left: &mut usize) -> Result<Fp> {
    while !b.is_empty() {
        let r = rest(&a, &b, p, left)?;
        (a, b) = (b, r);
    }
    Ok(monic(a, p))
}

fn power_mod(a: &[u64], mut e: u64, m: &[u64], p: u64, left: &mut usize) -> Result<Fp> {
    let (mut out, mut a) = (vec![1], rest(a, m, p, left)?);
    while e > 0 {
        if e & 1 == 1 {
            out = rest(&times(&out, &a, p, left)?, m, p, left)?;
        }
        e >>= 1;
        if e > 0 {
            a = rest(&times(&a, &a, p, left)?, m, p, left)?;
        }
    }
    Ok(out)
}

/// The inverse of a modulo m, for coprime a and m.
fn invert(a: &[u64], m: &[u64], p: u64, left: &mut usize) -> Result<Fp> {
    let (mut r0, mut r1) = (m.to_vec(), rest(a, m, p, left)?);
    let (mut s0, mut s1) = (vec![], vec![1]);
    while !r1.is_empty() {
        let (q, r) = divided(&r0, &r1, p, left)?;
        let s = minus(&s0, &times(&q, &s1, p, left)?, p);
        (r0, r1, s0, s1) = (r1, r, s1, s);
    }
    match r0[..] {
        [c] => Ok(scale(&s0, inverse(c, p), p)),
        _ => Err("factors that are not coprime".into()),
    }
}

/// x^(i*p) modulo f for every i below the degree of f.
fn frobenius(f: &[u64], p: u64, left: &mut usize) -> Result<Vec<Fp>> {
    let step = power_mod(&[0, 1], p, f, p, left)?;
    let mut rows = vec![vec![1]];
    for i in 1..f.len() - 1 {
        let next = rest(&times(&rows[i - 1], &step, p, left)?, f, p, left)?;
        rows.push(next);
    }
    Ok(rows)
}

/// h^p modulo f, from the rows of `frobenius`.
fn raised(rows: &[Fp], h: &[u64], p: u64, left: &mut usize) -> Result<Fp> {
    let mut out = vec![0; rows.len()];
    for (c, row) in h.iter().zip(rows).filter(|(c, _)| **c != 0) {
        spend(left, row.len())?;
        for (x, y) in out.iter_mut().zip(row) {
            *x = (*x + c * y) % p;
        }
    }
    Ok(tidy(out))
}

/// The product of the factors of each degree, for a monic f of degree two
/// or more without square factors.
fn degrees(f: &[u64], p: u64, left: &mut usize) -> Result<Vec<(usize, Fp)>> {
    let rows = frobenius(f, p, left)?;
    let (mut rest, mut h, mut out) = (f.to_vec(), vec![0, 1], vec![]);
    let mut d = 0;
    while rest.len() > 2 * (d + 1) {
        d += 1;
        h = raised(&rows, &h, p, left)?;
        let g = gcd(rest.clone(), minus(&h, &[0, 1], p), p, left)?;
        if g.len() > 1 {
            rest = divided(&rest, &g, p, left)?.0;
            out.push((d, g));
        }
    }
    if rest.len() > 1 {
        out.push((rest.len() - 1, rest));
    }
    Ok(out)
}

fn roll(dice: &mut u64) -> u64 {
    *dice ^= *dice << 13;
    *dice ^= *dice >> 7;
    *dice ^= *dice << 17;
    *dice
}

/// The monic factors of degree d of their product g, for an odd prime. A
/// random a splits g by whether a^((p^d-1)/2) is 1 at the roots of a factor.
fn equal(g: Fp, d: usize, p: u64, dice: &mut u64, left: &mut usize) -> Result<Vec<Fp>> {
    let n = g.len() - 1;
    if n == d {
        return Ok(vec![g]);
    }
    loop {
        spend(left, n)?;
        let a = tidy((0..n).map(|_| roll(dice) % p).collect());
        if a.len() < 2 {
            continue;
        }
        // a^((p^d-1)/2) is the norm a * a^p * ... * a^(p^(d-1)) to the power (p-1)/2.
        let (mut t, mut norm) = (a.clone(), a);
        for _ in 1..d {
            t = power_mod(&t, p, &g, p, left)?;
            norm = rest(&times(&norm, &t, p, left)?, &g, p, left)?;
        }
        let b = power_mod(&norm, (p - 1) / 2, &g, p, left)?;
        let h = gcd(g.clone(), minus(&b, &[1], p), p, left)?;
        if h.len() > 1 && h.len() < g.len() {
            let other = divided(&g, &h, p, left)?.0;
            let mut out = equal(h, d, p, dice, left)?;
            out.extend(equal(other, d, p, dice, left)?);
            return Ok(out);
        }
    }
}

/// Whether n is a prime, for n below 2^31. These four bases decide that.
fn prime(n: u64) -> bool {
    let (mut d, mut s) = (n - 1, 0);
    while d % 2 == 0 {
        (d, s) = (d / 2, s + 1);
    }
    [2, 3, 5, 7].iter().all(|&a| {
        if n % a == 0 {
            return n == a;
        }
        let mut x = power(a, d, n);
        (0..s).any(|k| {
            let hit = x == n - 1 || (k == 0 && x == 1);
            x = x * x % n;
            hit
        })
    })
}

/// Primes below 2^31 from the top. Large ones lift in few steps.
fn primes() -> impl Iterator<Item = u64> {
    (3..1 << 31).rev().step_by(2).filter(|n| prime(*n))
}

/// The primitive greatest common divisor, with a positive leading
/// coefficient. Modulo a prime that divides neither leading coefficient its
/// image divides the gcd there. Images of the least degree are put together
/// until the result divides both, which proves it.
fn common(a: &[Int], b: &[Int], left: &mut usize) -> Result<Poly> {
    let (a, b) = (primitive(trim(a.to_vec())), primitive(trim(b.to_vec())));
    if a.is_empty() || b.is_empty() {
        return Ok(if a.is_empty() { b } else { a });
    }
    if a.len() == 1 || b.len() == 1 {
        return Ok(vec![Int::one()]);
    }
    let lead = a[a.len() - 1].gcd(&b[b.len() - 1]);
    let (mut image, mut modulus, mut least): (Poly, Int, usize) = (vec![], Int::one(), usize::MAX);
    for p in primes() {
        spend(
            left,
            (a.len() * longest(&a) + b.len() * longest(&b)) * words(&modulus),
        )?;
        let (x, y) = (reduce(&a, p), reduce(&b, p));
        if x.len() != a.len() || y.len() != b.len() {
            continue;
        }
        let g = gcd(x, y, p, left)?;
        if g.len() == 1 {
            return Ok(vec![Int::one()]);
        }
        if g.len() - 1 > least {
            continue;
        }
        if g.len() - 1 < least {
            (image, modulus, least) = (vec![Int::zero(); g.len()], Int::one(), g.len() - 1);
        }
        // The image of lead times the monic gcd, joined to the others.
        let g = scale(&g, reduce(std::slice::from_ref(&lead), p)[0], p);
        let back = Int::from(inverse((&modulus % p).to_u64().unwrap_or_default(), p));
        let prime = Int::from(p);
        for (x, c) in image.iter_mut().zip(g.iter().chain(std::iter::repeat(&0))) {
            let step = ((Int::from(*c) - &*x) * &back).mod_floor(&prime);
            *x += &modulus * step;
        }
        modulus *= &prime;
        let half = &modulus / 2;
        let centred = image
            .iter()
            .map(|x| if x > &half { x - &modulus } else { x.clone() });
        let h = primitive(centred.collect());
        if over(&a, &h, left)?.is_some() && over(&b, &h, left)?.is_some() {
            return Ok(h);
        }
    }
    Err("no prime keeps the factors apart".into())
}

/// The degrees that products of some of the factors can have.
fn sums(degrees: impl Iterator<Item = usize>, n: usize) -> Vec<bool> {
    let mut can = vec![false; n + 1];
    can[0] = true;
    for d in degrees {
        for s in (d..=n).rev() {
            can[s] |= can[s - d];
        }
    }
    can
}

fn times_mod(a: &[Int], b: &[Int], m: &Int, left: &mut usize) -> Result<Poly> {
    spend(left, a.len() * b.len() * words(m) * words(m))?;
    let mut out = vec![Int::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    Ok(out.into_iter().map(|x| x.mod_floor(m)).collect())
}

/// f = lead * u_1 * ... * u_r modulo p, lifted to a power m of p that
/// exceeds `bound`. The factors stay monic, with coefficients from 0 to m-1.
fn lift(f: &[Int], u: &[Fp], p: u64, bound: &Int, left: &mut usize) -> Result<(Vec<Poly>, Int)> {
    let lead = f.last().unwrap();
    let below = inverse(reduce(std::slice::from_ref(lead), p)[0], p);
    // Each s_i times the other factors is 1/lead modulo u_i. Their sum is
    // 1/lead, because its degree is less than that of the product.
    let mut s = vec![];
    for (i, own) in u.iter().enumerate() {
        let mut others = vec![1];
        for v in u.iter().enumerate().filter(|(j, _)| *j != i).map(|x| x.1) {
            others = rest(&times(&others, v, p, left)?, own, p, left)?;
        }
        s.push(scale(&invert(&others, own, p, left)?, below, p));
    }
    let to_int = |v: &Fp| v.iter().map(|&c| Int::from(c)).collect::<Poly>();
    let mut lifted: Vec<Poly> = u.iter().map(to_int).collect();
    let prime = Int::from(p);
    let mut m = prime.clone();
    while &m <= bound {
        let next = &m * &prime;
        let mut product = vec![lead.mod_floor(&next)];
        for g in &lifted {
            product = times_mod(&product, g, &next, left)?;
        }
        // The error is a multiple of m. Its next digit corrects every factor.
        let mut error = vec![0; f.len()];
        for (i, x) in f.iter().enumerate() {
            let y = product.get(i).cloned().unwrap_or_default();
            let (digit, below) = (x - y).mod_floor(&next).div_rem(&m);
            if !below.is_zero() {
                return Err("inexact lifting".into());
            }
            error[i] = digit.to_u64().unwrap_or_default();
        }
        let error = tidy(error);
        for ((g, own), si) in lifted.iter_mut().zip(u).zip(&s) {
            let step = rest(&times(&error, si, p, left)?, own, p, left)?;
            for (c, d) in g.iter_mut().zip(step) {
                *c += &m * Int::from(d);
            }
        }
        m = next;
    }
    Ok((lifted, m))
}

/// The next set of k indices below n, in increasing order.
pub(super) fn next_set(pick: &mut [usize], n: usize) -> bool {
    let k = pick.len();
    for i in (0..k).rev() {
        if pick[i] < n - k + i {
            pick[i] += 1;
            for j in i + 1..k {
                pick[j] = pick[j - 1] + 1;
            }
            return true;
        }
    }
    false
}

/// The factor that some lifted factors give, if they give one.
fn candidate(
    f: &[Int],
    lifted: &[Poly],
    pick: &[usize],
    m: &Int,
    left: &mut usize,
) -> Result<Option<Poly>> {
    let half = m / 2;
    let centred = |x: Int| if x > half { x - m } else { x };
    let lead = f.last().unwrap();
    // A factor times lead over its own leading coefficient has a constant
    // term that divides lead times the constant term of f.
    let mut c = lead.mod_floor(m);
    for &i in pick {
        spend(left, words(m) * words(m))?;
        c = (c * &lifted[i][0]).mod_floor(m);
    }
    let c = centred(c);
    if c.is_zero() || !(lead * &f[0]).is_multiple_of(&c) {
        return Ok(None);
    }
    let mut g = vec![lead.mod_floor(m)];
    for &i in pick {
        g = times_mod(&g, &lifted[i], m, left)?;
    }
    let g = primitive(g.into_iter().map(centred).collect());
    Ok(over(f, &g, left)?.map(|_| g))
}

/// The factors over the integers, from the products of a few lifted factors.
fn recombine(
    f: &[Int],
    mut lifted: Vec<Poly>,
    m: &Int,
    can: &[bool],
    left: &mut usize,
) -> Result<Vec<Poly>> {
    let (mut f, mut out, mut size) = (f.to_vec(), vec![], 1);
    while 2 * size <= lifted.len() {
        let mut pick: Vec<usize> = (0..size).collect();
        let found = loop {
            // A half and the other half give the same two factors.
            let half = 2 * size == lifted.len() && pick[0] != 0;
            let degree = pick.iter().map(|&i| lifted[i].len() - 1).sum::<usize>();
            if !half && can[degree] {
                if let Some(g) = candidate(&f, &lifted, &pick, m, left)? {
                    break Some((g, pick));
                }
            }
            if !next_set(&mut pick, lifted.len()) {
                break None;
            }
        };
        let Some((g, pick)) = found else {
            size += 1;
            continue;
        };
        f = divide(&f, &g).ok_or("inexact division")?;
        for &i in pick.iter().rev() {
            lifted.remove(i);
        }
        out.push(g);
    }
    if f.len() > 1 {
        out.push(f);
    }
    Ok(out)
}

/// The irreducible factors of a primitive f without square factors, with a
/// positive leading coefficient and a constant term that is not zero. Each
/// prime whose factors leave only the whole degree proves f irreducible.
pub(super) fn irreducible(f: &[Int], left: &mut usize) -> Result<Vec<Poly>> {
    let n = f.len() - 1;
    if n <= 1 {
        return Ok(vec![f.to_vec()]);
    }
    let mut can = vec![true; n + 1];
    let mut best: Option<Split> = None;
    let mut tried = 0;
    for p in primes() {
        if tried == if n > LONG { PRIMES / 2 } else { PRIMES } {
            break;
        }
        spend(left, f.len() * longest(f))?;
        let g = reduce(f, p);
        if g.len() != f.len() {
            continue;
        }
        let g = monic(g, p);
        let d = tidy(
            g.iter()
                .enumerate()
                .skip(1)
                .map(|(i, c)| i as u64 % p * c % p)
                .collect(),
        );
        if d.is_empty() || gcd(g.clone(), d, p, left)?.len() > 1 {
            continue;
        }
        tried += 1;
        let parts = degrees(&g, p, left)?;
        let count = parts.iter().map(|(d, g)| (g.len() - 1) / d).sum::<usize>();
        let each = parts.iter().flat_map(|(d, g)| vec![*d; (g.len() - 1) / d]);
        for (all, own) in can.iter_mut().zip(sums(each, n)) {
            *all &= own;
        }
        if !can[1..n].contains(&true) {
            return Ok(vec![f.to_vec()]);
        }
        if best.as_ref().is_none_or(|b| count < b.2) {
            best = Some((p, parts, count));
        }
    }
    let (p, parts, _) = best.ok_or("no prime keeps the factors apart")?;
    let mut dice = 0x9e37_79b9_7f4a_7c15;
    let mut u = vec![];
    for (d, g) in parts {
        u.extend(equal(g, d, p, &mut dice, left)?);
    }
    // A factor times lead over its own leading coefficient has coefficients
    // of at most 2^n times the length of f.
    let length = f.iter().map(|c| c * c).sum::<Int>().sqrt() + Int::one();
    let bound = Int::from(2) * f[n].abs() * (Int::one() << n) * length;
    let (lifted, m) = lift(f, &u, p, &bound, left)?;
    recombine(f, lifted, &m, &can, left)
}
