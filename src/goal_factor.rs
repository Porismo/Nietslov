//! Irreducible factors over the rationals. The replay multiplies them out and
//! factors each of them again, which leaves it whole.
use super::{
    rules::{may, Rule},
    squares::metered,
    Answer, Problem,
};
use crate::{polynomial::Terms, Int, Rational as Q, Result};
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[path = "goal_factor_prime.rs"]
mod prime;
#[path = "goal_factor_split.rs"]
mod split;

/// A polynomial that is no product of two others with rational coefficients.
/// Its coefficients are whole numbers without a common divisor, its last term
/// is positive, and every term lists the powers of all unknowns in order.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrreducibleFactor {
    pub terms: Vec<(Vec<usize>, String)>,
    pub multiplicity: usize,
}

/// Digits of a number in an answer, at most.
const DIGITS: usize = 4096;

fn degree(t: &Terms) -> usize {
    t.iter().map(|(m, _)| m.iter().sum()).max().unwrap_or(0)
}

/// Lower degrees first, then the terms from the last one down.
fn key(t: &Terms) -> (usize, Terms) {
    (degree(t), t.iter().rev().cloned().collect())
}

pub(super) fn discover(p: &Problem, left: &mut usize) -> Result<Answer> {
    if !may(Rule::Factors) {
        return Err("unresolved factor".into());
    }
    let (terms, den) = &p.rows[0];
    if degree(terms) == 0 {
        return Err("expected a polynomial that is not constant".into());
    }
    let (content, mut factors) = metered(left, |ops| split::split(terms, p.vars.len(), ops))?;
    factors.sort_by_cached_key(|(t, _)| key(t));
    let factors = factors
        .into_iter()
        .map(|(t, multiplicity)| IrreducibleFactor {
            terms: t.into_iter().map(|(m, c)| (m, c.to_string())).collect(),
            multiplicity,
        });
    let answer = Answer::Factors {
        variables: p.vars.clone(),
        scalar: Q::new(content, den.clone()).to_string(),
        factors: factors.collect(),
    };
    // The replay factors every factor again. So does this, so that the work
    // it reports is enough for the replay.
    match verify(p, &answer, left)? {
        true => Ok(answer),
        false => Err("invalid product".into()),
    }
}

/// Univariate integer factorization `(content, Vec<(primitive_factor_ascending, multiplicity)>)`.
pub(super) type UnivariateFactors = (Int, Vec<(Vec<Int>, usize)>);

/// Factor a univariate integer polynomial (ascending coefficients) over `Z[t]`
/// directly via Yun squarefree decomposition + Berlekamp-Zassenhaus (no Kronecker overhead).
pub(super) fn factor_univariate(coeffs: &[Int], left: &mut usize) -> Result<UnivariateFactors> {
    use num_integer::Integer;
    use num_traits::Signed;
    let mut trimmed = coeffs.to_vec();
    while trimmed.last().is_some_and(Zero::is_zero) {
        trimmed.pop();
    }
    if trimmed.is_empty() {
        return Ok((Int::zero(), vec![]));
    }
    if trimmed.len() == 1 {
        return Ok((trimmed[0].clone(), vec![]));
    }
    let lead_sign = trimmed.last().unwrap().signum();
    let content = trimmed.iter().fold(Int::zero(), |g, c| g.gcd(c)) * lead_sign;
    let low = trimmed.iter().take_while(|c| c.is_zero()).count();
    let mut out = Vec::new();
    if low > 0 {
        out.push((vec![Int::zero(), Int::one()], low));
    }
    let rest: Vec<Int> = trimmed[low..].iter().map(|c| c / &content).collect();
    if rest.len() > 1 {
        metered(left, |ops| {
            for (part, mult) in prime::powers(&rest, ops)? {
                for g in prime::irreducible(&part, ops)? {
                    out.push((g, mult));
                }
            }
            Ok::<(), String>(())
        })?;
    }
    Ok((content, out))
}

/// Unified primitive univariate polynomial GCD over `Z[x]` (goal work units).
pub(crate) fn gcd_univariate(a: &[Int], b: &[Int], left: &mut usize) -> Result<Vec<Int>> {
    metered(left, |ops| prime::common(a, b, ops))
}

/// Unified primitive univariate polynomial GCD over `Z[x]` (raw op budget).
pub(crate) fn gcd_univariate_ops(a: &[Int], b: &[Int], ops: &mut usize) -> Result<Vec<Int>> {
    prime::common(a, b, ops)
}

/// Unified exact univariate resultant over `Z` via Collins/Brown-Traub Subresultant PRS.
pub(crate) fn resultant_univariate(a: &[Int], b: &[Int], left: &mut usize) -> Result<Int> {
    metered(left, |ops| prime::subresultant_resultant_z(a, b, ops))
}

fn read(terms: &[(Vec<usize>, String)], n: usize) -> Option<Terms> {
    let mut out = Terms::with_capacity(terms.len());
    for (m, c) in terms {
        let c: Int = (c.len() <= DIGITS).then(|| c.parse().ok()).flatten()?;
        if m.len() != n || c.is_zero() || out.last().is_some_and(|(last, _)| last >= m) {
            return None;
        }
        out.push((m.clone(), c));
    }
    Some(out)
}

fn times(
    a: &BTreeMap<Vec<usize>, Int>,
    b: &Terms,
    ops: &mut usize,
) -> Result<BTreeMap<Vec<usize>, Int>> {
    let mut out = BTreeMap::new();
    for (m, c) in a {
        prime::spend(ops, b.len() * prime::words(c))?;
        for (k, d) in b {
            let power = m.iter().zip(k).map(|(x, y)| x + y).collect();
            *out.entry(power).or_insert_with(Int::zero) += c * d;
        }
    }
    out.retain(|_, c| !c.is_zero());
    Ok(out)
}

/// Whether the factors multiply out to the polynomial and none of them splits.
pub(super) fn verify(p: &Problem, answer: &Answer, left: &mut usize) -> Result<bool> {
    let Answer::Factors {
        variables,
        scalar,
        factors,
    } = answer
    else {
        return Ok(false);
    };
    let (terms, den) = &p.rows[0];
    let n = p.vars.len();
    let scalar: Option<Q> = (scalar.len() <= DIGITS)
        .then(|| scalar.parse().ok())
        .flatten();
    let (Some(scalar), true) = (scalar, *variables == p.vars) else {
        return Ok(false);
    };
    let mut own = vec![];
    for f in factors {
        match read(&f.terms, n) {
            Some(t) if f.multiplicity > 0 && degree(&t) > 0 => own.push((t, f.multiplicity)),
            _ => return Ok(false),
        }
    }
    if scalar.is_zero() || own.windows(2).any(|w| key(&w[0].0) >= key(&w[1].0)) {
        return Ok(false);
    }
    // The degrees add up first, so that no product outgrows the polynomial.
    for i in 0..n {
        let most = |t: &Terms| t.iter().map(|(m, _)| m[i]).max().unwrap_or(0);
        let sum = own.iter().try_fold(0, |s: usize, (t, k)| {
            s.checked_add(most(t).checked_mul(*k)?)
        });
        if sum != Some(most(terms)) {
            return Ok(false);
        }
    }
    metered(left, |ops| {
        let mut product = BTreeMap::from([(vec![0; n], Int::one())]);
        for (t, k) in &own {
            for _ in 0..*k {
                product = times(&product, t, ops)?;
            }
        }
        // terms / den = scalar * product
        let (a, b) = (scalar.numer() * den, scalar.denom());
        let mut given: BTreeMap<_, _> = terms.iter().map(|(m, c)| (m.clone(), c * b)).collect();
        given.retain(|_, c| !c.is_zero());
        if product.len() != given.len()
            || product.iter().any(|(m, c)| given.get(m) != Some(&(c * &a)))
        {
            return Ok(false);
        }
        for (t, _) in &own {
            match split::split(t, n, ops) {
                Ok((content, again)) => {
                    if !content.is_one() || again.len() != 1 || again[0] != (t.clone(), 1) {
                        return Ok(false);
                    }
                }
                Err(e) if e == prime::SPENT => return Err(e),
                Err(_) => return Ok(false),
            }
        }
        Ok(true)
    })
}

#[cfg(test)]
mod tests {
    use super::{prime, split::split};
    use crate::{polynomial::Terms, Int};

    fn poly(terms: &[(&[usize], i64)]) -> Terms {
        let own = terms.iter().map(|(m, c)| (m.to_vec(), Int::from(*c)));
        let mut out: Terms = own.collect();
        out.sort();
        out
    }

    fn factors(f: &Terms, n: usize) -> Vec<(Terms, usize)> {
        let mut out = split(f, n, &mut { usize::MAX }).unwrap().1;
        out.sort();
        out
    }

    #[test]
    fn fourth_powers_split_without_roots() {
        // x^4 + 4 and x^4 + 1: the second splits modulo every prime.
        let f = poly(&[(&[4], 1), (&[0], 4)]);
        let two = factors(&f, 1);
        assert_eq!(
            two,
            [
                (poly(&[(&[0], 2), (&[1], -2), (&[2], 1)]), 1),
                (poly(&[(&[0], 2), (&[1], 2), (&[2], 1)]), 1)
            ]
        );
        let g = poly(&[(&[4], 1), (&[0], 1)]);
        assert_eq!(factors(&g, 1), [(g.clone(), 1)]);
        // x^4 - 10 x^2 + 1 has no factors, but four modulo many primes.
        let h = poly(&[(&[4], 1), (&[2], -10), (&[0], 1)]);
        assert_eq!(factors(&h, 1), [(h.clone(), 1)]);
    }

    #[test]
    fn several_unknowns_with_multiplicities() {
        // 6x^2 + 5xy + y^2 = (2x + y)(3x + y), times x^2 y (x - y)^2.
        let f = poly(&[(&[2, 0], 6), (&[1, 1], 5), (&[0, 2], 1)]);
        assert_eq!(
            factors(&f, 2),
            [
                (poly(&[(&[0, 1], 1), (&[1, 0], 2)]), 1),
                (poly(&[(&[0, 1], 1), (&[1, 0], 3)]), 1)
            ]
        );
        let g = poly(&[(&[5, 1], 6), (&[4, 2], -7), (&[3, 3], -4), (&[2, 4], 5)]);
        let mut expected = vec![
            (poly(&[(&[1, 0], 1)]), 2),
            (poly(&[(&[0, 1], 1)]), 1),
            (poly(&[(&[0, 1], -1), (&[1, 0], 1)]), 2),
            (poly(&[(&[0, 1], 5), (&[1, 0], 6)]), 1),
        ];
        expected.sort();
        assert_eq!(factors(&g, 2), expected);
        // x^4 + 4 y^4 and x^2 + y^2 + 1.
        let s = poly(&[(&[4, 0], 1), (&[0, 4], 4)]);
        assert_eq!(factors(&s, 2).len(), 2);
        let t = poly(&[(&[2, 0], 1), (&[0, 2], 1), (&[0, 0], 1)]);
        assert_eq!(factors(&t, 2), [(t.clone(), 1)]);
    }

    #[test]
    fn work_is_counted() {
        let f = poly(&[(&[12], 1), (&[0], -1)]);
        let mut left = 1 << 30;
        assert_eq!(split(&f, 1, &mut left).unwrap().1.len(), 6);
        let used = (1 << 30) - left;
        assert!(split(&f, 1, &mut (used - 1)).is_err_and(|e| e == prime::SPENT));
        assert!(split(&f, 1, &mut { used }).is_ok());
    }
}
