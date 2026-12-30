//! Factors and exact greatest common divisors of polynomials in one unknown
//! with whole coefficients.
//!
//! Uses Char-Geddes-Gonnet HEUGCD + multi-prime CRT for polynomial GCD,
//! Collins / Brown-Traub Subresultant PRS for exact resultants, Frobenius-
//! cached Cantor-Zassenhaus splitting over F_p, balanced binary-tree quadratic
//! Hensel lifting (Zassenhaus), and tight Landau-Mignotte degree-halved
//! recombination.
use crate::{
    questions::{divide, primitive, Poly},
    Int, Result,
};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::sync::OnceLock;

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
/// powers of polynomials without square factors, coprime to each other (Yun's
/// characteristic-zero squarefree decomposition).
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
/// the top. The prime is below 2^31, so that products fit in u64 and sums of
/// products fit in u128 without overflow.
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
    let mut acc = vec![0u128; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        if x == 0 {
            continue;
        }
        let x = x as u128;
        for (j, &y) in b.iter().enumerate() {
            acc[i + j] += x * (y as u128);
        }
    }
    let pm = p as u128;
    let out: Fp = acc.into_iter().map(|v| (v % pm) as u64).collect();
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
            let neg = p - c;
            for (j, &y) in m.iter().enumerate() {
                r[i + j] = (r[i + j] + neg * y) % p;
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

/// Bezout cofactors `(s, t)` with `s * a + t * b = 1 (mod p)`, `deg s < deg b`,
/// `deg t < deg a`, for coprime `a, b`.
fn bezout_fp(a: &[u64], b: &[u64], p: u64, left: &mut usize) -> Result<(Fp, Fp)> {
    let (mut r0, mut r1) = (a.to_vec(), b.to_vec());
    let (mut s0, mut s1) = (vec![1], vec![]);
    let (mut t0, mut t1) = (vec![], vec![1]);
    while !r1.is_empty() {
        let (q, r) = divided(&r0, &r1, p, left)?;
        let s = minus(&s0, &times(&q, &s1, p, left)?, p);
        let t = minus(&t0, &times(&q, &t1, p, left)?, p);
        (r0, r1, s0, s1, t0, t1) = (r1, r, s1, s, t1, t);
    }
    match r0[..] {
        [c] => {
            let inv = inverse(c, p);
            let mut s = scale(&s0, inv, p);
            let mut t = scale(&t0, inv, p);
            if s.len() >= b.len() {
                let (q, sr) = divided(&s, b, p, left)?;
                s = sr;
                let qa = times(&q, a, p, left)?;
                let mut tn = t;
                tn.resize(tn.len().max(qa.len()), 0);
                for (x, y) in tn.iter_mut().zip(qa) {
                    *x = (*x + y) % p;
                }
                t = tidy(tn);
            }
            Ok((s, t))
        }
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
    let mut acc = vec![0u128; rows.len()];
    for (&c, row) in h.iter().zip(rows).filter(|(c, _)| **c != 0) {
        spend(left, row.len())?;
        let c = c as u128;
        for (x, &y) in acc.iter_mut().zip(row) {
            *x += c * (y as u128);
        }
    }
    let pm = p as u128;
    Ok(tidy(acc.into_iter().map(|v| (v % pm) as u64).collect()))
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
/// Reuses the Frobenius matrix for `d >= 2` instead of repeated `power_mod`.
fn equal(g: Fp, d: usize, p: u64, dice: &mut u64, left: &mut usize) -> Result<Vec<Fp>> {
    let n = g.len() - 1;
    if n == d {
        return Ok(vec![g]);
    }
    let frob = if d >= 2 {
        Some(frobenius(&g, p, left)?)
    } else {
        None
    };
    loop {
        spend(left, n)?;
        let a = tidy((0..n).map(|_| roll(dice) % p).collect());
        if a.len() < 2 {
            continue;
        }
        // a^((p^d-1)/2) is the norm a * a^p * ... * a^(p^(d-1)) to the power (p-1)/2.
        let (mut t, mut norm) = (a.clone(), a);
        if let Some(rows) = &frob {
            for _ in 1..d {
                t = raised(rows, &t, p, left)?;
                norm = rest(&times(&norm, &t, p, left)?, &g, p, left)?;
            }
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

static CACHED_PRIMES: OnceLock<Vec<u64>> = OnceLock::new();

/// Primes below 2^31 from the top, cached so repeated calls avoid Miller-Rabin.
fn primes() -> impl Iterator<Item = u64> {
    let cached = CACHED_PRIMES.get_or_init(|| {
        (3..1u64 << 31)
            .rev()
            .step_by(2)
            .filter(|n| prime(*n))
            .take(256)
            .collect()
    });
    let last = *cached.last().unwrap();
    cached
        .iter()
        .copied()
        .chain((3..last).rev().step_by(2).filter(|n| prime(*n)))
}

/// Char-Geddes-Gonnet (1984) heuristic integer evaluation GCD for small-to-medium
/// integer polynomials, verified by exact polynomial division.
fn heugcd(a: &[Int], b: &[Int], left: &mut usize) -> Result<Option<Poly>> {
    let max_len = a.len().max(b.len());
    if max_len > 16 || longest(a).max(longest(b)) > 2 {
        return Ok(None);
    }
    let max_a = a.iter().map(Signed::abs).max().unwrap_or_default();
    let max_b = b.iter().map(Signed::abs).max().unwrap_or_default();
    let xi = Int::from(2) * max_a.min(max_b) + Int::from(2);
    let est_words = (max_len * words(&xi)).max(1);
    if est_words > 24 {
        return Ok(None);
    }
    spend(left, max_len * est_words)?;
    let eval = |p: &[Int]| -> Int { p.iter().rev().fold(Int::zero(), |acc, c| acc * &xi + c) };
    let va = eval(a);
    let vb = eval(b);
    if va.is_zero() || vb.is_zero() {
        return Ok(None);
    }
    let mut g = va.gcd(&vb);
    let half = &xi / Int::from(2);
    let mut coeffs = Vec::with_capacity(a.len().min(b.len()));
    while !g.is_zero() {
        let mut rem = g.mod_floor(&xi);
        if rem > half {
            rem -= &xi;
        }
        g = (g - &rem) / &xi;
        coeffs.push(rem);
        if coeffs.len() > a.len().min(b.len()) {
            return Ok(None);
        }
    }
    let h = primitive(trim(coeffs));
    if h.is_empty() {
        return Ok(None);
    }
    if over(a, &h, left)?.is_some() && over(b, &h, left)?.is_some() {
        Ok(Some(h))
    } else {
        Ok(None)
    }
}

/// The primitive greatest common divisor, with a positive leading
/// coefficient. Uses fast single-prime coprimality, Char-Geddes-Gonnet HEUGCD,
/// and stabilization-checked multi-prime CRT reconstruction.
pub(crate) fn common(a: &[Int], b: &[Int], left: &mut usize) -> Result<Poly> {
    let (a, b) = (primitive(trim(a.to_vec())), primitive(trim(b.to_vec())));
    if a.is_empty() || b.is_empty() {
        return Ok(if a.is_empty() { b } else { a });
    }
    if a.len() == 1 || b.len() == 1 {
        return Ok(vec![Int::one()]);
    }
    if a == b {
        spend(left, a.len())?;
        return Ok(a);
    }
    let lead = a[a.len() - 1].gcd(&b[b.len() - 1]);
    let norm_a = a.iter().map(|c| c * c).sum::<Int>().sqrt() + Int::one();
    let norm_b = b.iter().map(|c| c * c).sum::<Int>().sqrt() + Int::one();
    let deg_min = (a.len() - 1).min(b.len() - 1);
    let mignotte = Int::from(2) * &lead * (Int::one() << deg_min) * norm_a.min(norm_b);

    let (mut image, mut modulus, mut least): (Poly, Int, usize) = (vec![], Int::one(), usize::MAX);
    let mut prev_h: Option<Poly> = None;
    let mut tried_heu = false;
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
        if !tried_heu {
            tried_heu = true;
            if let Some(h) = heugcd(&a, &b, left)? {
                return Ok(h);
            }
        }
        if g.len() - 1 > least {
            continue;
        }
        if g.len() - 1 < least {
            (image, modulus, least) = (vec![Int::zero(); g.len()], Int::one(), g.len() - 1);
            prev_h = None;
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
        let check_now = prev_h.as_ref() == Some(&h) || modulus > mignotte || prev_h.is_none();
        if check_now && over(&a, &h, left)?.is_some() && over(&b, &h, left)?.is_some() {
            return Ok(h);
        }
        prev_h = Some(h);
    }
    Err("no prime keeps the factors apart".into())
}

/// Exact univariate resultant `Res(a, b) ∈ Z` via Collins (1967) / Brown-Traub (1971)
/// Subresultant PRS (fraction-free, `O(mn)` steps with minimal coefficient swell).
pub(crate) fn subresultant_resultant_z(a: &[Int], b: &[Int], left: &mut usize) -> Result<Int> {
    let mut a = trim(a.to_vec());
    let mut b = trim(b.to_vec());
    if a.is_empty() || b.is_empty() {
        return Ok(Int::zero());
    }
    if a.len() == 1 && b.len() == 1 {
        return Ok(Int::one());
    }
    if a.len() == 1 {
        return Ok(a[0].pow((b.len() - 1) as u32));
    }
    if b.len() == 1 {
        return Ok(b[0].pow((a.len() - 1) as u32));
    }
    let content_pos = |p: &[Int]| -> Int { p.iter().fold(Int::zero(), |acc, c| acc.gcd(c)).abs() };
    let ca = content_pos(&a);
    let cb = content_pos(&b);
    for x in &mut a {
        *x /= &ca;
    }
    for x in &mut b {
        *x /= &cb;
    }
    let t = ca.pow((b.len() - 1) as u32) * cb.pow((a.len() - 1) as u32);
    let mut sign = 1i8;
    if a.len() < b.len() {
        if ((a.len() - 1) * (b.len() - 1)) % 2 == 1 {
            sign = -sign;
        }
        std::mem::swap(&mut a, &mut b);
    }
    let mut g = Int::one();
    let mut h = Int::one();
    while b.len() > 1 {
        let da = a.len() - 1;
        let db = b.len() - 1;
        let delta = da - db;
        if (da * db) % 2 == 1 {
            sign = -sign;
        }
        // Standard pseudo-remainder lc(b)^(delta + 1) * a mod b.
        let lc_b = b[db].clone();
        let mut r = a;
        let target_steps = delta + 1;
        let mut steps_done = 0usize;
        while r.len() >= b.len() {
            let shift = r.len() - b.len();
            let lead = r.last().unwrap().clone();
            spend(left, r.len() * longest(&r) * words(&lc_b))?;
            for x in &mut r {
                *x *= &lc_b;
            }
            for (x, y) in r[shift..].iter_mut().zip(&b) {
                *x -= &lead * y;
            }
            r = trim(r);
            steps_done += 1;
        }
        if r.is_empty() {
            return Ok(Int::zero());
        }
        if steps_done < target_steps {
            let mult = lc_b.pow((target_steps - steps_done) as u32);
            spend(left, r.len() * longest(&r) * words(&mult))?;
            for x in &mut r {
                *x *= &mult;
            }
        }
        let div = &g * h.pow(delta as u32);
        spend(left, r.len() * longest(&r) * words(&div))?;
        for x in &mut r {
            let (q, rem) = x.div_rem(&div);
            if !rem.is_zero() {
                return Err("inexact subresultant division".into());
            }
            *x = q;
        }
        a = b;
        b = r;
        g = a.last().unwrap().clone();
        if delta == 1 {
            h = g.clone();
        } else if delta > 1 {
            let num = g.pow(delta as u32);
            let den = h.pow((delta - 1) as u32);
            let (q, rem) = num.div_rem(&den);
            if !rem.is_zero() {
                return Err("inexact subresultant h update".into());
            }
            h = q;
        }
    }
    let da = a.len() - 1;
    let num = b[0].pow(da as u32);
    let den = h.pow((da - 1) as u32);
    let (res, rem) = num.div_rem(&den);
    if !rem.is_zero() {
        return Err("inexact subresultant final division".into());
    }
    let out = t * res;
    Ok(if sign < 0 { -out } else { out })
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
    if a.is_empty() || b.is_empty() {
        return Ok(vec![]);
    }
    spend(left, a.len() * b.len() * words(m) * words(m))?;
    let mut out = vec![Int::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        if x.is_zero() {
            continue;
        }
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    Ok(trim(out.into_iter().map(|x| x.mod_floor(m)).collect()))
}

fn add_mod(a: &[Int], b: &[Int], m: &Int) -> Poly {
    let mut out = a.to_vec();
    out.resize(a.len().max(b.len()), Int::zero());
    for (x, y) in out.iter_mut().zip(b) {
        *x = (&*x + y).mod_floor(m);
    }
    trim(out)
}

/// Exact division of `a` by monic `d` modulo `m` (zero modular inversions).
fn divmod_monic_mod(a: &[Int], d: &[Int], m: &Int, left: &mut usize) -> Result<(Poly, Poly)> {
    let dn = d.len();
    let mut r: Poly = a.iter().map(|c| c.mod_floor(m)).collect();
    r = trim(r);
    if r.len() < dn {
        return Ok((vec![], r));
    }
    spend(left, (r.len() - dn + 1) * dn * words(m) * words(m))?;
    let mut q = vec![Int::zero(); r.len() - dn + 1];
    for i in (0..q.len()).rev() {
        let c = r[i + dn - 1].mod_floor(m);
        q[i] = c.clone();
        if !c.is_zero() {
            for (j, y) in d.iter().enumerate() {
                r[i + j] = (&r[i + j] - &c * y).mod_floor(m);
            }
        }
    }
    r.truncate(dn - 1);
    Ok((trim(q), trim(r)))
}

/// Quadratic Hensel lifting of a coprime monic pair `(a0, b0)` with Bezout
/// cofactors `s0 * a0 + t0 * b0 = 1 (mod p)` to modulus `target_m = p^(2^k)`.
fn lift_pair(
    h_full: &[Int],
    pair: (&Fp, &Fp),
    bezout: (&Fp, &Fp),
    p: u64,
    target_m: &Int,
    left: &mut usize,
) -> Result<(Poly, Poly)> {
    let (a0, b0) = pair;
    let (s0, t0) = bezout;
    let to_int = |v: &Fp| v.iter().map(|&c| Int::from(c)).collect::<Poly>();
    let mut a = to_int(a0);
    let mut b = to_int(b0);
    let mut s = to_int(s0);
    let mut t = to_int(t0);
    let mut m = Int::from(p);
    while &m < target_m {
        let next = &m * &m;
        let prod = times_mod(&a, &b, &next, left)?;
        let mut e_prime = vec![Int::zero(); h_full.len()];
        for (i, x) in h_full.iter().enumerate() {
            let y = prod.get(i).cloned().unwrap_or_default();
            let (q, rem) = (x - y).mod_floor(&next).div_rem(&m);
            if !rem.is_zero() {
                return Err("inexact lifting".into());
            }
            e_prime[i] = q;
        }
        let e_prime = trim(e_prime);
        let te = times_mod(&t, &e_prime, &m, left)?;
        let (q, da) = divmod_monic_mod(&te, &a, &m, left)?;
        let se = times_mod(&s, &e_prime, &m, left)?;
        let qb = times_mod(&q, &b, &m, left)?;
        let db = add_mod(&se, &qb, &m);
        for (i, d) in da.into_iter().enumerate() {
            if i < a.len() {
                a[i] = (&a[i] + &m * d).mod_floor(&next);
            }
        }
        for (i, d) in db.into_iter().enumerate() {
            if i < b.len() {
                b[i] = (&b[i] + &m * d).mod_floor(&next);
            }
        }
        if &next < target_m {
            // Lift Bezout cofactors (s, t) from m to m^2.
            let sa = times_mod(&s, &a, &next, left)?;
            let tb = times_mod(&t, &b, &next, left)?;
            let len = sa.len().max(tb.len()).max(1);
            let mut e2_prime = vec![Int::zero(); len];
            for (i, slot) in e2_prime.iter_mut().enumerate() {
                let mut v =
                    sa.get(i).cloned().unwrap_or_default() + tb.get(i).cloned().unwrap_or_default();
                if i == 0 {
                    v -= Int::one();
                }
                let (q2, rem2) = v.mod_floor(&next).div_rem(&m);
                if !rem2.is_zero() {
                    return Err("inexact bezout lifting".into());
                }
                *slot = q2;
            }
            let e2_prime = trim(e2_prime);
            let te2 = times_mod(&t, &e2_prime, &m, left)?;
            let (q2, dt) = divmod_monic_mod(&te2, &a, &m, left)?;
            let se2 = times_mod(&s, &e2_prime, &m, left)?;
            let q2b = times_mod(&q2, &b, &m, left)?;
            let ds = add_mod(&se2, &q2b, &m);
            s.resize(b.len().saturating_sub(1), Int::zero());
            for (i, d) in ds.into_iter().enumerate() {
                if i < s.len() {
                    s[i] = (&s[i] - &m * d).mod_floor(&next);
                }
            }
            s = trim(s);
            t.resize(a.len().saturating_sub(1), Int::zero());
            for (i, d) in dt.into_iter().enumerate() {
                if i < t.len() {
                    t[i] = (&t[i] - &m * d).mod_floor(&next);
                }
            }
            t = trim(t);
        }
        m = next;
    }
    Ok((a, b))
}

fn product_fp(factors: &[Fp], p: u64, left: &mut usize) -> Result<Fp> {
    let mut out = vec![1];
    for g in factors {
        out = times(&out, g, p, left)?;
    }
    Ok(out)
}

fn lift_tree(
    h_cur: Poly,
    u: &[Fp],
    p: u64,
    target_m: &Int,
    left: &mut usize,
    out: &mut Vec<Poly>,
) -> Result<()> {
    if u.len() == 1 {
        out.push(h_cur);
        return Ok(());
    }
    let mid = u.len() / 2;
    let a0 = product_fp(&u[..mid], p, left)?;
    let b0 = product_fp(&u[mid..], p, left)?;
    let (s0, t0) = bezout_fp(&a0, &b0, p, left)?;
    let (a_lifted, b_lifted) = lift_pair(&h_cur, (&a0, &b0), (&s0, &t0), p, target_m, left)?;
    lift_tree(a_lifted, &u[..mid], p, target_m, left, out)?;
    lift_tree(b_lifted, &u[mid..], p, target_m, left, out)
}

/// f = lead * u_1 * ... * u_r modulo p, lifted via balanced binary-tree
/// quadratic Hensel lifting to `m = p^(2^k) > bound`.
fn lift(f: &[Int], u: &[Fp], p: u64, bound: &Int, left: &mut usize) -> Result<(Vec<Poly>, Int)> {
    let prime = Int::from(p);
    let mut m = prime;
    while &m <= bound {
        m = &m * &m;
    }
    if u.len() == 1 {
        let lead = f.last().unwrap();
        let inv = lead.modinv(&m).ok_or("inexact lifting")?;
        let monic_f = f.iter().map(|c| (c * &inv).mod_floor(&m)).collect();
        return Ok((vec![monic_f], m));
    }
    let lead = f.last().unwrap();
    let inv_lead = lead.modinv(&m).ok_or("inexact lifting")?;
    let h_root: Poly = f.iter().map(|c| (c * &inv_lead).mod_floor(&m)).collect();
    let mut lifted = Vec::with_capacity(u.len());
    lift_tree(h_root, u, p, &m, left, &mut lifted)?;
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
    coeff_bound: &Int,
    left: &mut usize,
) -> Result<Option<Poly>> {
    let half = m / 2;
    let centred = |x: Int| if x > half { x - m } else { x };
    let lead = f.last().unwrap();
    // Filter 1: constant term of lead * g must divide lead * f[0].
    let mut c = lead.mod_floor(m);
    // Filter 2: trace coefficient (x^(d-1)) of lead * g is lead * sum(u_i[d_i - 1]) mod m.
    let mut trace = Int::zero();
    for &i in pick {
        spend(left, words(m) * words(m))?;
        c = (c * &lifted[i][0]).mod_floor(m);
        let di = lifted[i].len() - 1;
        trace += &lifted[i][di - 1];
    }
    let c = centred(c);
    if c.is_zero() || !(lead * &f[0]).is_multiple_of(&c) {
        return Ok(None);
    }
    let trace_c = centred((lead * trace).mod_floor(m));
    if trace_c.abs() > *coeff_bound {
        return Ok(None);
    }
    let mut g = vec![lead.mod_floor(m)];
    for &i in pick {
        g = times_mod(&g, &lifted[i], m, left)?;
    }
    let g = primitive(g.into_iter().map(centred).collect());
    Ok(over(f, &g, left)?.map(|_| g))
}

/// The factors over the integers, from products of lifted factors with degree <= deg(f)/2.
/// Because every proper factorization has a factor of degree <= deg(f)/2, testing only
/// degree <= deg(f)/2 makes Mignotte's tighter `2^(n/2)` bound exact.
fn recombine(
    f: &[Int],
    mut lifted: Vec<Poly>,
    m: &Int,
    coeff_bound: &Int,
    can: &[bool],
    left: &mut usize,
) -> Result<Vec<Poly>> {
    let (mut f, mut out, mut size) = (f.to_vec(), vec![], 1);
    while size < lifted.len() {
        let cur_deg = f.len() - 1;
        let max_deg = cur_deg / 2;
        if size > lifted.len() - 1 {
            break;
        }
        let mut pick: Vec<usize> = (0..size).collect();
        let found = loop {
            let degree = pick.iter().map(|&i| lifted[i].len() - 1).sum::<usize>();
            let half = 2 * degree == cur_deg && pick[0] != 0;
            if degree <= max_deg && !half && can[degree] {
                if let Some(g) = candidate(&f, &lifted, &pick, m, coeff_bound, left)? {
                    break Some((g, pick));
                }
            }
            if !next_set(&mut pick, lifted.len()) {
                break None;
            }
        };
        let Some((g, pick)) = found else {
            size += 1;
            // Once remaining subset cardinality exceeds the max factors that can fit
            // in degree <= cur_deg / 2, no smaller-degree factor can exist.
            let min_deg_sum: usize = {
                let mut ds: Vec<usize> = lifted.iter().map(|u| u.len() - 1).collect();
                ds.sort_unstable();
                ds.into_iter().take(size).sum()
            };
            if min_deg_sum > max_deg {
                break;
            }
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
    // Tight Landau-Mignotte (1974) bound for factors of degree <= n / 2:
    // every coefficient of lc(f) * g has magnitude <= |lc(f)| * 2^(n/2) * ||f||_2.
    let length = f.iter().map(|c| c * c).sum::<Int>().sqrt() + Int::one();
    let coeff_bound = f[n].abs() * (Int::one() << (n / 2)) * length;
    let bound = Int::from(2) * &coeff_bound;
    let (lifted, m) = lift(f, &u, p, &bound, left)?;
    recombine(f, lifted, &m, &coeff_bound, &can, left)
}
