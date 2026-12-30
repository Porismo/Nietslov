//! Factors in several unknowns, through one. A shift of the unknowns gives
//! the polynomial a constant term, and so every factor. Then t^w for each
//! unknown, where every w exceeds the degrees that the unknowns before it
//! can reach, keeps the terms of every factor apart. Products of some factors
//! of the image are the candidates, and the degrees decide which of them are
//! images of factors.
use super::prime::{irreducible, next_set, over, powers, spend, words};
use crate::{polynomial::Terms, questions::Poly, Int, Result};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

/// Entries of the dense table: the degree in each unknown plus one, multiplied.
pub(super) const SIZE: usize = 1024;

/// The position of a term in the dense table.
fn place(m: &[usize], radix: &[usize]) -> usize {
    let mut out = 0;
    for (e, r) in m.iter().zip(radix).rev() {
        out = out * r + e;
    }
    out
}

fn powers_of(mut at: usize, radix: &[usize]) -> Vec<usize> {
    let mut out = Vec::with_capacity(radix.len());
    for r in radix {
        out.push(at % r);
        at /= r;
    }
    out
}

/// The degree in each unknown.
fn reach(table: &[Int], radix: &[usize]) -> Vec<usize> {
    let mut out = vec![0; radix.len()];
    for (at, _) in table.iter().enumerate().filter(|(_, c)| !c.is_zero()) {
        for (d, e) in out.iter_mut().zip(powers_of(at, radix)) {
            *d = (*d).max(e);
        }
    }
    out
}

/// The lines of the table along one unknown, by their first entry.
fn lines(size: usize, radix: &[usize], i: usize) -> impl Iterator<Item = usize> {
    let step: usize = radix[..i].iter().product();
    let r = radix[i];
    (0..size).filter(move |at| at / step % r == 0)
}

/// Put x + c for the unknown x of axis i.
fn shift(table: &mut [Int], radix: &[usize], i: usize, c: &Int, left: &mut usize) -> Result<()> {
    let step: usize = radix[..i].iter().product();
    let d = radix[i] - 1;
    for start in lines(table.len(), radix, i) {
        let line = |k: usize| start + k * step;
        let own = (0..=d).map(|k| words(&table[line(k)])).max().unwrap_or(1);
        spend(left, d * d * (own + d * words(c)))?;
        for j in 0..d {
            for k in (j..d).rev() {
                let next = &table[line(k + 1)] * c;
                table[line(k)] += next;
            }
        }
    }
    Ok(())
}

/// Values for the unknowns at which the polynomial is not zero, zero where
/// that can be. For each unknown, d + 1 values leave a nonzero polynomial
/// in the others when its degree is d.
fn point(table: &[Int], radix: &[usize], left: &mut usize) -> Result<Vec<Int>> {
    let (mut table, mut out) = (table.to_vec(), vec![]);
    for i in 0..radix.len() {
        let step: usize = radix[..i].iter().product();
        let found = (0..radix[i] as i64).find_map(|k| {
            let v = Int::from(if k % 2 == 1 { (k + 1) / 2 } else { -k / 2 });
            let mut own = vec![Int::zero(); table.len()];
            for start in lines(table.len(), radix, i) {
                if spend(left, radix[i] * words(&v)).is_err() {
                    return Some(Err(()));
                }
                let mut sum = Int::zero();
                for k in (0..radix[i]).rev() {
                    sum = sum * &v + &table[start + k * step];
                }
                own[start] = sum;
            }
            own.iter().any(|c| !c.is_zero()).then_some(Ok((v, own)))
        });
        let (v, own) = found.ok_or("no point")?.map_err(|()| super::prime::SPENT)?;
        table = own;
        out.push(v);
    }
    Ok(out)
}

fn times(a: &[Int], b: &[Int], left: &mut usize) -> Result<Poly> {
    let (x, y) = (a.iter(), b.iter());
    let own = x.map(words).max().unwrap_or(1) * y.map(words).max().unwrap_or(1);
    spend(left, a.len() * b.len() * own)?;
    let mut out = vec![Int::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    Ok(out)
}

/// The quotient, if g is the image of a factor of the polynomial whose image
/// is f. Then the degrees in each unknown of g and of the quotient add up to
/// at most those of f, so their product is f.
fn fits(f: &[Int], g: &[Int], radix: &[usize], left: &mut usize) -> Result<Option<Poly>> {
    let Some(q) = over(f, g, left)? else {
        return Ok(None);
    };
    let (own, other, all) = (reach(g, radix), reach(&q, radix), reach(f, radix));
    let fit = own
        .iter()
        .zip(&other)
        .zip(&all)
        .all(|((a, b), c)| a + b <= *c);
    Ok(fit.then_some(q))
}

/// The images of the factors with their multiplicities, from the factors of
/// the image. Products of fewer of them come first, so each is irreducible.
fn rebuild(
    mut image: Poly,
    items: &[(Poly, usize)],
    radix: &[usize],
    left: &mut usize,
) -> Result<Vec<(Poly, usize)>> {
    let mut count: Vec<usize> = items.iter().map(|x| x.1).collect();
    let (mut out, mut size) = (vec![], 1);
    while 2 * size <= count.iter().sum() {
        let flat: Vec<usize> = (0..items.len()).flat_map(|j| vec![j; count[j]]).collect();
        let mut pick: Vec<usize> = (0..size).collect();
        let found = loop {
            // Of equal factors the first ones, so every product comes once.
            let first = pick
                .iter()
                .all(|&k| k == 0 || flat[k - 1] != flat[k] || pick.contains(&(k - 1)));
            if first {
                let mut g = vec![Int::one()];
                for &k in &pick {
                    g = times(&g, &items[flat[k]].0, left)?;
                }
                if let Some(q) = fits(&image, &g, radix, left)? {
                    break Some((g, q, pick));
                }
            }
            if !next_set(&mut pick, flat.len()) {
                break None;
            }
        };
        let Some((g, q, pick)) = found else {
            size += 1;
            continue;
        };
        let mut uses = vec![0; items.len()];
        for k in pick {
            uses[flat[k]] += 1;
        }
        let (mut quotient, mut times) = (q, 0);
        loop {
            image = quotient;
            times += 1;
            for (c, u) in count.iter_mut().zip(&uses) {
                *c -= u;
            }
            if uses.iter().zip(&count).any(|(u, c)| u > c) {
                break;
            }
            match fits(&image, &g, radix, left)? {
                Some(q) => quotient = q,
                None => break,
            }
        }
        out.push((g, times));
    }
    if image.len() > 1 {
        out.push((image, 1));
    }
    Ok(out)
}

/// The terms of a table, as the primitive polynomial with a positive last term.
fn terms(table: &[Int], radix: &[usize]) -> Terms {
    let own = table.iter().enumerate().filter(|(_, c)| !c.is_zero());
    let mut out: Terms = own
        .map(|(at, c)| (powers_of(at, radix), c.clone()))
        .collect();
    out.sort();
    let gcd = out.iter().fold(Int::zero(), |g, (_, c)| g.gcd(c));
    let by = gcd * out.last().map_or(Int::one(), |(_, c)| c.signum());
    for (_, c) in &mut out {
        *c /= &by;
    }
    out
}

/// The content with the sign of the last term, and the irreducible factors
/// with their multiplicities. Each factor has whole coefficients without a
/// common divisor and a positive last term, and the terms are in order.
pub(super) fn split(f: &Terms, n: usize, left: &mut usize) -> Result<(Int, Vec<(Terms, usize)>)> {
    let mut f: Terms = f.iter().filter(|(_, c)| !c.is_zero()).cloned().collect();
    f.sort();
    let Some((_, last)) = f.last() else {
        return Err("expected a polynomial that is not zero".into());
    };
    let content = f.iter().fold(Int::zero(), |g, (_, c)| g.gcd(c)) * last.signum();
    let mut out = vec![];
    for i in 0..n {
        let low = f.iter().map(|(m, _)| m[i]).min().unwrap_or(0);
        if low > 0 {
            for (m, _) in &mut f {
                m[i] -= low;
            }
            let mut m = vec![0; n];
            m[i] = 1;
            out.push((vec![(m, Int::one())], low));
        }
    }
    // Univariate fast path: bypass Kronecker table size cap, shifting, and redundant rebuild.
    if n == 1 {
        let deg = f.iter().map(|(m, _)| m[0]).max().unwrap_or(0);
        if deg > 0 {
            let mut dense = vec![Int::zero(); deg + 1];
            for (m, c) in &f {
                dense[m[0]] = c / &content;
            }
            for (part, k) in powers(&dense, left)? {
                for g in irreducible(&part, left)? {
                    let t: Terms = g
                        .into_iter()
                        .enumerate()
                        .filter(|(_, c)| !c.is_zero())
                        .map(|(d, c)| (vec![d], c))
                        .collect();
                    out.push((t, k));
                }
            }
        }
        return Ok((content, out));
    }
    let radix: Vec<usize> = (0..n)
        .map(|i| 1 + f.iter().map(|(m, _)| m[i]).max().unwrap_or(0))
        .collect();
    let size = radix
        .iter()
        .try_fold(1, |all: usize, r| {
            all.checked_mul(*r).filter(|s| *s <= SIZE)
        })
        .ok_or("too many terms for a factorization")?;
    let mut table = vec![Int::zero(); size];
    for (m, c) in &f {
        table[place(m, &radix)] = c / &content;
    }
    let at = point(&table, &radix, left)?;
    for (i, c) in at.iter().enumerate().filter(|(_, c)| !c.is_zero()) {
        shift(&mut table, &radix, i, c, left)?;
    }
    let mut image = table;
    while image.last().is_some_and(Zero::is_zero) {
        image.pop();
    }
    if image.last().is_some_and(Signed::is_negative) {
        image.iter_mut().for_each(|c| *c = -&*c);
    }
    let mut items = vec![];
    if image.len() > 1 {
        for (part, k) in powers(&image, left)? {
            items.extend(irreducible(&part, left)?.into_iter().map(|g| (g, k)));
        }
    }
    for (mut g, k) in rebuild(image, &items, &radix, left)? {
        g.resize(size, Int::zero());
        for (i, c) in at.iter().enumerate().filter(|(_, c)| !c.is_zero()) {
            shift(&mut g, &radix, i, &-c, left)?;
        }
        out.push((terms(&g, &radix), k));
    }
    Ok((content, out))
}
