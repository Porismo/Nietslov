//! Exact Diophantine impossibility and binary-quadratic solver:
//! 1. `Rule::BinaryQuadratic`: exact Lagrange continued-fraction period parity
//!    and convergent witness extraction for binary quadratic integer equations
//!    `a*x^2 + b*x*y + c*y^2 + d*x + e*y + f = 0` (`D = b^2 - 4*a*c > 0`, non-square).
//! 2. `Rule::LocalObstruction`:
//!    Projective and inhomogeneous prime-power Hensel lifting (`mod p^k`), and
//!    ternary quadratic-form reciprocity obstructions on
//!    `scale(t) * f(x) == A(t)*U(x)^2 + B(t)*V(x)^2 + C(t)*W(x)^2` covering
//!    all three faces of a completed conic (including 1-var Mordell shifts
//!    `U^2 + k*1^2 - R_k(t)*1^2` and 2-var diagonalized forms) with certified
//!    real half-line bounds and prime-power local-solution checks.
//!
//! Every negative conclusion carries a compact, independently checkable
//! certificate replayed without search.
use super::{
    factor::factor_univariate,
    rules::{may, Rule},
    squares::{self, Monomial, Poly, DEGREE, WIDTH},
    Answer, Goal, Problem, Projection,
};
use crate::{polynomial::Terms, Int, Rational as Q, Result};
use num_integer::{Integer, Roots};
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

const MAX_CF_PERIOD: usize = 4096;
const MAX_HENSEL_STATES: usize = 4096;
const MAX_MODULUS: u64 = 4096;
const LIMIT: &str = "diophantine limit";

/// One term `content * (prod_i F_i(t)) * S(x)^2` of a ternary conic identity.
#[derive(Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct ConicTerm {
    pub content: String,
    /// Univariate squarefree factors `F_i(t)` (ascending integer coefficients).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub factors: Vec<Vec<String>>,
    /// Squared polynomial `S(x)` written in canonical `Poly::write` format over `p.vars`.
    pub square: String,
    /// Indices of `factors` that are provably nonnegative on all integer solutions
    /// (either directly on the domain, or forced by the sign of the other two terms).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub positive_indices: Vec<usize>,
    /// Optional single factor index whose nonnegativity is deduced because the
    /// other two conic terms share sign and all remaining factors of this term
    /// are nonnegative on the domain.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub forced_positive: Option<usize>,
}

/// Standalone, independently checkable Diophantine impossibility certificate.
#[derive(Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum DiophantineProof {
    /// Lagrange's continued-fraction theorem for `X^2 - D*Y^2 = target` with
    /// `D > 0` non-square and `0 < |target| < sqrt(D)`.
    PellPeriod {
        row: usize,
        d: String,
        target: String,
        period: usize,
        scale: String,
        x_lin: [String; 3],
        y_lin: [String; 3],
    },
    /// Prime-power Hensel obstruction modulo `prime^power`.
    /// When `homogeneous` is true, every nonzero integer solution reduces to a
    /// primitive solution with `not all coords == 0 (mod prime)`, and lifting
    /// all projective charts from `prime` to `prime^power` yields the empty set.
    Hensel {
        prime: u64,
        power: u32,
        homogeneous: bool,
    },
    /// Ternary conic quadratic-reciprocity obstruction:
    ///   `scale(t) * f_row(x) == term[0] + term[1] + term[2]`
    /// where `term[k] = content_k * prod_i F_{k,i}(t) * S_k(x)^2`, `t` is
    /// variable `param`, and every residue class `t mod modulus` is either
    /// locally impossible for `f_row` modulo a prime-power divisor of `modulus`
    /// or killed by Legendre/Jacobi reciprocity on a factor of one of the three terms.
    Jacobi {
        row: usize,
        param: usize,
        modulus: u64,
        /// Univariate polynomial `scale(t)` (ascending integer coefficients).
        scale: Vec<String>,
        /// The three conic terms summing to `scale(t) * f_row(x)`.
        terms: [ConicTerm; 3],
        /// Optional certified real half-line bound on `t`: `Some((b, true))`
        /// means `t > b` for all real solutions, `Some((b, false))` means `t < b`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        domain_bound: Option<(i64, bool)>,
    },
}

fn spend(left: &mut usize, amount: usize) -> Result<()> {
    *left = left.checked_sub(amount).ok_or("budget exhausted")?;
    Ok(())
}

fn parse_int(s: &str) -> Result<Int> {
    if s.len() > 256 {
        return Err(LIMIT.into());
    }
    let z: Int = s
        .parse()
        .map_err(|_| "invalid integer in Diophantine proof")?;
    if z.bits() > 512 {
        return Err(LIMIT.into());
    }
    Ok(z)
}

fn parse_int_vec(vs: &[String]) -> Result<Vec<Int>> {
    if vs.is_empty() || vs.len() > 16 {
        return Err(LIMIT.into());
    }
    let mut out: Vec<Int> = vs.iter().map(|s| parse_int(s)).collect::<Result<_>>()?;
    while out.len() > 1 && out.last().is_some_and(Zero::is_zero) {
        out.pop();
    }
    Ok(out)
}

fn all_whole(p: &Problem) -> bool {
    if p.vars.is_empty() {
        return false;
    }
    let mut whole = vec![false; p.vars.len()];
    for g in &p.guards {
        if let Some(var) = g.whole() {
            whole[var] = true;
        }
    }
    whole.into_iter().all(|b| b)
}

fn row_int_terms(terms: &Terms) -> Option<Terms> {
    let mut g = Int::zero();
    for (_, c) in terms {
        g = g.gcd(c);
    }
    if g.is_zero() {
        return None;
    }
    let mut out: Terms = terms
        .iter()
        .map(|(m, c)| (m.clone(), c / &g))
        .filter(|(_, c)| !c.is_zero())
        .collect();
    out.sort();
    Some(out)
}

fn terms_to_poly(terms: &Terms) -> Option<Poly> {
    let mut out = Poly::default();
    for (m, c) in terms {
        if m.len() > WIDTH || m.iter().sum::<usize>() > DEGREE as usize {
            return None;
        }
        let mut mon = Monomial::ONE;
        for (i, &e) in m.iter().enumerate() {
            if e > 0 {
                mon = mon.times(Monomial::power(i, e as u32));
            }
        }
        out.add(mon, Q::from_integer(c.clone()));
    }
    Some(out)
}

fn poly_to_terms(p: &Poly, n: usize) -> Option<Terms> {
    let mut out = Terms::with_capacity(p.0.len());
    for (m, c) in &p.0 {
        if !c.is_integer() {
            return None;
        }
        let mut exps = vec![0usize; n];
        for (var, e) in m.powers() {
            if var >= n {
                return None;
            }
            exps[var] = e as usize;
        }
        out.push((exps, c.to_integer()));
    }
    out.sort();
    Some(out)
}

fn uni_to_poly(coeffs: &[Int], var: usize) -> Option<Poly> {
    if var >= WIDTH || coeffs.len() > DEGREE as usize + 1 {
        return None;
    }
    let mut out = Poly::default();
    for (d, c) in coeffs.iter().enumerate() {
        if !c.is_zero() {
            out.add(Monomial::power(var, d as u32), Q::from_integer(c.clone()));
        }
    }
    Some(out)
}

fn poly_mul(a: &Poly, b: &Poly, left: &mut usize) -> Result<Poly> {
    spend(left, 1 + a.0.len() * b.0.len() / 8)?;
    let mut out = Poly::default();
    for (ma, ca) in &a.0 {
        for (mb, cb) in &b.0 {
            if ma.degree() + mb.degree() > DEGREE {
                return Err(LIMIT.into());
            }
            let m = ma.times(*mb);
            out.add(m, ca * cb);
        }
    }
    Ok(out)
}

fn poly_add_scaled(a: &Poly, b: &Poly, s: &Q) -> Poly {
    let mut out = a.clone();
    out.combine(b, s);
    out
}

fn jacobi(mut a: i64, mut n: i64) -> i8 {
    debug_assert!(n > 0 && n % 2 == 1);
    a = a.rem_euclid(n);
    let mut t: i8 = 1;
    while a != 0 {
        while a % 2 == 0 {
            a /= 2;
            let r = n % 8;
            if r == 3 || r == 5 {
                t = -t;
            }
        }
        std::mem::swap(&mut a, &mut n);
        if a % 4 == 3 && n % 4 == 3 {
            t = -t;
        }
        a %= n;
    }
    if n == 1 {
        t
    } else {
        0
    }
}

struct AlphaFactored {
    zero: bool,
    neg: bool,
    v2_odd: bool,
    odd_primes: Vec<u64>,
}

fn factor_alpha(a: i64) -> AlphaFactored {
    if a == 0 {
        return AlphaFactored {
            zero: true,
            neg: false,
            v2_odd: false,
            odd_primes: vec![],
        };
    }
    let mut rem = a.unsigned_abs();
    let mut v2 = 0u32;
    while rem % 2 == 0 {
        rem /= 2;
        v2 += 1;
    }
    let mut odd_primes = Vec::new();
    let mut p = 3u64;
    while p * p <= rem {
        let mut e = 0u32;
        while rem % p == 0 {
            rem /= p;
            e += 1;
        }
        if e % 2 == 1 {
            odd_primes.push(p);
        }
        p += 2;
    }
    if rem > 1 {
        odd_primes.push(rem);
    }
    AlphaFactored {
        zero: false,
        neg: a < 0,
        v2_odd: v2 % 2 == 1,
        odd_primes,
    }
}

fn jacobi_big_factored(af: &AlphaFactored, m: &Int) -> Option<i8> {
    if !m.is_positive() || m.is_even() {
        return None;
    }
    if af.zero {
        return Some(if m.is_one() { 1 } else { 0 });
    }
    let mut res: i8 = 1;
    let m8 = (m % Int::from(8)).to_i64()?;
    let m4 = m8 & 3;
    if af.neg && m4 == 3 {
        res = -res;
    }
    if af.v2_odd && (m8 == 3 || m8 == 5) {
        res = -res;
    }
    for &p in &af.odd_primes {
        let mp = (m % Int::from(p)).to_i64()?;
        if mp == 0 {
            return Some(0);
        }
        let j = jacobi(mp, p as i64);
        let flip = if p % 4 == 3 && m4 == 3 { -1 } else { 1 };
        res *= j * flip;
    }
    Some(res)
}

fn squarefree_part_i64(n: i64) -> i64 {
    let sign = if n < 0 { -1 } else { 1 };
    let mut x = n.unsigned_abs();
    let mut out = 1u64;
    let mut p = 2u64;
    while p * p <= x {
        let mut count = 0u32;
        while x % p == 0 {
            x /= p;
            count += 1;
        }
        if count % 2 == 1 {
            out *= p;
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if x > 1 {
        out *= x;
    }
    sign * (out as i64)
}

fn odd_prime_factors_u64(mut x: u64, out: &mut BTreeSet<u64>) {
    if x == 0 {
        return;
    }
    while x % 2 == 0 {
        x /= 2;
    }
    let mut p = 3u64;
    while p * p <= x {
        if x % p == 0 {
            out.insert(p);
            while x % p == 0 {
                x /= p;
            }
        }
        p += 2;
    }
    if x > 1 {
        out.insert(x);
    }
}

fn odd_prime_factors_int(n: &Int, out: &mut BTreeSet<u64>) -> bool {
    let Some(v) = n.abs().to_u64() else {
        return false;
    };
    odd_prime_factors_u64(v, out);
    true
}

fn prime_power_factors(mut n: u64) -> Vec<(u64, u32)> {
    let mut out = Vec::new();
    let mut p = 2u64;
    while p * p <= n {
        if n % p == 0 {
            let mut e = 0u32;
            while n % p == 0 {
                n /= p;
                e += 1;
            }
            out.push((p, e));
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if n > 1 {
        out.push((n, 1));
    }
    out
}

// ============================================================================
// 1. Binary Quadratic / Pell Engine (`Rule::BinaryQuadratic`)
// ============================================================================

/// Convergent-free half-period Pell CF analysis (Shanks 1972 / Lagarias 1980):
/// computes exact CF period `L` and the complete set of achievable norms `|norm| < sqrt(D)`
/// in `ceil(L / 2)` steps using `O(log D)` memory (never materializing convergents).
fn pell_period_and_norms(d: &Int, left: &mut usize) -> Result<(usize, BTreeSet<Int>)> {
    if !d.is_positive() {
        return Err(LIMIT.into());
    }
    let a0 = Roots::sqrt(d);
    if &a0 * &a0 == *d {
        return Err("square discriminant".into());
    }
    let two_a0 = &a0 * Int::from(2);
    let mut m = Int::zero();
    let mut denom = Int::one();
    let mut a = a0.clone();
    let mut half_norms: Vec<(usize, Int)> = Vec::new();
    let bit_cost = 1 + ((d.bits() as usize) / 128);
    for step in 0..=MAX_CF_PERIOD {
        spend(left, bit_cost)?;
        let next_m = &denom * &a - &m;
        let next_d = (d - &next_m * &next_m) / &denom;
        let next_a = (&a0 + &next_m) / &next_d;
        let norm = if step % 2 == 0 {
            -&next_d
        } else {
            next_d.clone()
        };
        half_norms.push((step, norm));
        if next_a == two_a0 {
            // Reached end of short period directly (e.g. L = 1 or L = 2).
            let period = step + 1;
            let mut achievable = BTreeSet::new();
            achievable.insert(Int::one());
            for (_, nm) in &half_norms {
                achievable.insert(nm.clone());
                if period % 2 == 1 {
                    achievable.insert(-nm);
                }
            }
            return Ok((period, achievable));
        }
        // Palindrome symmetry:
        // - If `next_d == denom` at step `k`: ODD period `L = 2*k + 1`.
        // - If `step > 0 && next_m == m`: EVEN period `L = 2*step`.
        if next_d == denom {
            let period = 2 * step + 1;
            let mut achievable = BTreeSet::new();
            achievable.insert(Int::one());
            achievable.insert(-Int::one());
            for (_, nm) in &half_norms {
                achievable.insert(nm.clone());
                achievable.insert(-nm);
            }
            return Ok((period, achievable));
        }
        if step > 0 && next_m == m {
            let period = 2 * step;
            let mut achievable = BTreeSet::new();
            achievable.insert(Int::one());
            for (_, nm) in &half_norms {
                achievable.insert(nm.clone());
            }
            return Ok((period, achievable));
        }
        m = next_m;
        denom = next_d;
        a = next_a;
    }
    Err(LIMIT.into())
}

struct CfData {
    period: usize,
    convergents: Vec<(Int, Int, Int)>,
    fund_pos: (Int, Int),
    neg_one: Option<(Int, Int)>,
}

fn pell_cf(d: &Int, left: &mut usize) -> Result<CfData> {
    if !d.is_positive() {
        return Err(LIMIT.into());
    }
    let a0 = Roots::sqrt(d);
    if &a0 * &a0 == *d {
        return Err("square discriminant".into());
    }
    let two_a0 = &a0 * Int::from(2);
    let mut m = Int::zero();
    let mut denom = Int::one();
    let mut a = a0.clone();

    let mut p_prev2 = Int::zero();
    let mut p_prev1 = Int::one();
    let mut q_prev2 = Int::one();
    let mut q_prev1 = Int::zero();

    let mut convergents = Vec::new();
    let mut neg_one = None;

    for step in 0..=MAX_CF_PERIOD {
        let bits = (p_prev1.bits() + q_prev1.bits()) as usize;
        spend(left, 1 + bits / 128)?;
        if bits > 16_384 {
            return Err(LIMIT.into());
        }
        let p_cur = &a * &p_prev1 + &p_prev2;
        let q_cur = &a * &q_prev1 + &q_prev2;
        let next_m = &denom * &a - &m;
        let next_d = (d - &next_m * &next_m) / &denom;
        let next_a = (&a0 + &next_m) / &next_d;
        let norm = if step % 2 == 0 {
            -&next_d
        } else {
            next_d.clone()
        };
        convergents.push((p_cur.clone(), q_cur.clone(), norm.clone()));
        if next_d.is_one() && step % 2 == 0 && neg_one.is_none() {
            neg_one = Some((p_cur.clone(), q_cur.clone()));
        }
        p_prev2 = p_prev1;
        p_prev1 = p_cur;
        q_prev2 = q_prev1;
        q_prev1 = q_cur;
        m = next_m;
        denom = next_d;
        a = next_a;
        if a == two_a0 {
            let period = step + 1;
            let fund_pos = if period % 2 == 0 {
                (p_prev1, q_prev1)
            } else {
                let u = &p_prev1 * &p_prev1 + d * &q_prev1 * &q_prev1;
                let v = Int::from(2) * &p_prev1 * &q_prev1;
                if neg_one.is_none() {
                    neg_one = Some((p_prev1, q_prev1));
                }
                (u, v)
            };
            return Ok(CfData {
                period,
                convergents,
                fund_pos,
                neg_one,
            });
        }
    }
    Err(LIMIT.into())
}

fn square_divisors(n: &Int) -> Option<Vec<Int>> {
    let abs = n.abs().to_u64()?;
    if abs == 0 {
        return None;
    }
    let mut out = vec![Int::one()];
    let mut x = abs;
    let mut p = 2u64;
    while p * p <= x {
        let mut e = 0u32;
        while x % p == 0 {
            x /= p;
            e += 1;
        }
        if e >= 2 {
            let prev = out.clone();
            let mut pow = Int::one();
            for _ in 1..=(e / 2) {
                pow *= Int::from(p);
                for s in &prev {
                    out.push(s * &pow);
                }
            }
        }
        p += if p == 2 { 1 } else { 2 };
    }
    Some(out)
}

struct BinaryQuadReduction {
    d: Int,
    target: Int,
    scale: Int,
    x_lin: [Int; 3],
    y_lin: [Int; 3],
}

fn reduce_binary_quadratic(terms: &Terms) -> Option<BinaryQuadReduction> {
    let (mut a, mut b, mut c, mut d, mut e, mut f) = (
        Int::zero(),
        Int::zero(),
        Int::zero(),
        Int::zero(),
        Int::zero(),
        Int::zero(),
    );
    for (m, coeff) in terms {
        if m.len() != 2 {
            return None;
        }
        match (m[0], m[1]) {
            (2, 0) => a += coeff,
            (1, 1) => b += coeff,
            (0, 2) => c += coeff,
            (1, 0) => d += coeff,
            (0, 1) => e += coeff,
            (0, 0) => f += coeff,
            _ => return None,
        }
    }
    let disc = &b * &b - Int::from(4) * &a * &c;
    if !disc.is_positive() {
        return None;
    }
    let r = Roots::sqrt(&disc);
    if &r * &r == disc {
        return None;
    }
    if b.is_zero() && d.is_zero() && e.is_zero() {
        if a.abs().is_one() {
            let sign = a.clone();
            return Some(BinaryQuadReduction {
                d: -(&sign * &c),
                target: -(&sign * &f),
                scale: sign,
                x_lin: [Int::one(), Int::zero(), Int::zero()],
                y_lin: [Int::zero(), Int::one(), Int::zero()],
            });
        }
        if c.abs().is_one() {
            let sign = c.clone();
            return Some(BinaryQuadReduction {
                d: -(&sign * &a),
                target: -(&sign * &f),
                scale: sign,
                x_lin: [Int::zero(), Int::one(), Int::zero()],
                y_lin: [Int::one(), Int::zero(), Int::zero()],
            });
        }
        let sign = if a.is_positive() {
            Int::one()
        } else {
            -Int::one()
        };
        let a_pos = &a * &sign;
        let c_adj = &c * &sign;
        let f_adj = &f * &sign;
        return Some(BinaryQuadReduction {
            d: -&a_pos * &c_adj,
            target: -&a_pos * &f_adj,
            scale: &a_pos * &sign,
            x_lin: [a_pos, Int::zero(), Int::zero()],
            y_lin: [Int::zero(), Int::one(), Int::zero()],
        });
    }
    if d.is_zero() && e.is_zero() && !a.is_zero() {
        if b.is_even() {
            let b1 = &b / Int::from(2);
            let d_val = &b1 * &b1 - &a * &c;
            return Some(BinaryQuadReduction {
                d: d_val,
                target: -&a * &f,
                scale: a.clone(),
                x_lin: [a, b1, Int::zero()],
                y_lin: [Int::zero(), Int::one(), Int::zero()],
            });
        }
        return Some(BinaryQuadReduction {
            d: disc,
            target: Int::from(-4) * &a * &f,
            scale: Int::from(4) * &a,
            x_lin: [Int::from(2) * &a, b, Int::zero()],
            y_lin: [Int::zero(), Int::one(), Int::zero()],
        });
    }
    if a.is_zero() {
        if c.is_zero() {
            return None;
        }
        // Swap roles of x and y: c*y^2 + b*y*x + e*y + d*x + f = 0.
        let l = Int::from(2) * &c * &d - &b * &e;
        let target = &l * &l + &disc * (Int::from(4) * &c * &f - &e * &e);
        let scale = Int::from(-4) * &c * &disc;
        return Some(BinaryQuadReduction {
            d: disc.clone(),
            target,
            scale,
            x_lin: [disc, Int::zero(), -l],
            y_lin: [b, Int::from(2) * &c, e],
        });
    }
    let l = Int::from(2) * &a * &e - &b * &d;
    let target = &l * &l + &disc * (Int::from(4) * &a * &f - &d * &d);
    let scale = Int::from(-4) * &a * &disc;
    Some(BinaryQuadReduction {
        d: disc.clone(),
        target,
        scale,
        x_lin: [Int::zero(), disc, -l],
        y_lin: [Int::from(2) * &a, b, d],
    })
}

fn check_pell_identity(
    terms: &Terms,
    scale: &Int,
    d: &Int,
    target: &Int,
    x_lin: &[Int; 3],
    y_lin: &[Int; 3],
) -> bool {
    if scale.is_zero() {
        return false;
    }
    let mut lhs = Poly::default();
    let Some(orig) = terms_to_poly(terms) else {
        return false;
    };
    lhs.combine(&orig, &Q::from_integer(scale.clone()));

    let mk_lin = |lin: &[Int; 3]| -> Poly {
        let mut p = Poly::default();
        if !lin[0].is_zero() {
            p.add(Monomial::power(0, 1), Q::from_integer(lin[0].clone()));
        }
        if !lin[1].is_zero() {
            p.add(Monomial::power(1, 1), Q::from_integer(lin[1].clone()));
        }
        if !lin[2].is_zero() {
            p.add(Monomial::ONE, Q::from_integer(lin[2].clone()));
        }
        p
    };
    let xp = mk_lin(x_lin);
    let yp = mk_lin(y_lin);
    let mut dummy = usize::MAX;
    let (Ok(x2), Ok(y2)) = (
        poly_mul(&xp, &xp, &mut dummy),
        poly_mul(&yp, &yp, &mut dummy),
    ) else {
        return false;
    };
    let mut rhs = x2;
    rhs.combine(&y2, &Q::from_integer(-d));
    rhs.add(Monomial::ONE, Q::from_integer(-target));
    lhs == rhs
}

fn invert_lin(x_lin: &[Int; 3], y_lin: &[Int; 3], big_x: &Int, big_y: &Int) -> Option<(Int, Int)> {
    let det = &x_lin[0] * &y_lin[1] - &x_lin[1] * &y_lin[0];
    if det.is_zero() {
        return None;
    }
    let rx = big_x - &x_lin[2];
    let ry = big_y - &y_lin[2];
    let nx = &rx * &y_lin[1] - &x_lin[1] * &ry;
    let ny = &x_lin[0] * &ry - &rx * &y_lin[0];
    if !(&nx % &det).is_zero() || !(&ny % &det).is_zero() {
        return None;
    }
    Some((nx / &det, ny / &det))
}

fn solve_binary_quadratic(
    p: &Problem,
    left: &mut usize,
) -> Result<Option<(Answer, Option<Projection>)>> {
    if p.task != Goal::Impossible
        || p.vars.len() != 2
        || p.space.is_some()
        || p.finite.is_some()
        || p.periodic.is_some()
        || p.quotient.is_some()
        || !all_whole(p)
    {
        return Ok(None);
    }
    let mut candidates = Vec::new();
    for (row_idx, (terms, _)) in p.rows.iter().enumerate() {
        let Some(int_terms) = row_int_terms(terms) else {
            continue;
        };
        if let Some(red) = reduce_binary_quadratic(&int_terms) {
            candidates.push((row_idx, int_terms, red));
        }
    }
    if candidates.is_empty() {
        return Ok(None);
    }
    if !may(Rule::BinaryQuadratic) {
        return Ok(None);
    }
    for (row_idx, int_terms, red) in candidates {
        if !check_pell_identity(
            &int_terms,
            &red.scale,
            &red.d,
            &red.target,
            &red.x_lin,
            &red.y_lin,
        ) {
            continue;
        }
        // Fast convergent-free half-period norm check first: proves infeasibility
        // in O(L/2) steps and O(log D) memory without computing any convergents!
        let (period, achievable) = match pell_period_and_norms(&red.d, left) {
            Ok(x) => x,
            Err(e) if e == "budget exhausted" => return Err(e),
            Err(_) => continue,
        };
        if !red.target.is_zero() && &red.target * &red.target < red.d {
            if let Some(sdivs) = square_divisors(&red.target) {
                let possible = sdivs
                    .iter()
                    .any(|s| achievable.contains(&(&red.target / (s * s))));
                if !possible {
                    let proof = DiophantineProof::PellPeriod {
                        row: row_idx,
                        d: red.d.to_string(),
                        target: red.target.to_string(),
                        period,
                        scale: red.scale.to_string(),
                        x_lin: red.x_lin.map(|z| z.to_string()),
                        y_lin: red.y_lin.map(|z| z.to_string()),
                    };
                    return Ok(Some((
                        Answer::Empty,
                        Some(Projection {
                            diophantine: Some(Box::new(proof)),
                            ..Projection::default()
                        }),
                    )));
                }
            }
        }
        let cf = match pell_cf(&red.d, left) {
            Ok(c) => c,
            Err(e) if e == "budget exhausted" => return Err(e),
            Err(_) => continue,
        };
        let mut seeds: Vec<(Int, Int)> = Vec::new();
        if let Some(sdivs) = square_divisors(&red.target) {
            for s in &sdivs {
                let s2 = s * s;
                let sub = &red.target / &s2;
                if sub.is_one() {
                    seeds.push((s.clone(), Int::zero()));
                    seeds.push((s * &cf.fund_pos.0, s * &cf.fund_pos.1));
                }
                for (pk, qk, norm) in &cf.convergents {
                    if *norm == sub {
                        seeds.push((s * pk, s * qk));
                    } else if cf.period % 2 == 1 && *norm == -&sub {
                        if let Some((un, vn)) = &cf.neg_one {
                            let bx = pk * un + &red.d * qk * vn;
                            let by = pk * vn + qk * un;
                            seeds.push((s * bx, s * by));
                        }
                    }
                }
            }
        }
        for (sx, sy) in seeds {
            let (mut bx, mut by) = (sx, sy);
            for _pow in 0..4 {
                for &(sgn_x, sgn_y) in &[(1, 1), (1, -1), (-1, 1), (-1, -1)] {
                    let cx = &bx * Int::from(sgn_x);
                    let cy = &by * Int::from(sgn_y);
                    if let Some((x, y)) = invert_lin(&red.x_lin, &red.y_lin, &cx, &cy) {
                        let values = BTreeMap::from([
                            (p.vars[0].clone(), x.to_string()),
                            (p.vars[1].clone(), y.to_string()),
                        ]);
                        if p.witnessed(&values, left)? {
                            return Ok(Some((Answer::Witness { values }, None)));
                        }
                    }
                }
                let nx = &bx * &cf.fund_pos.0 + &red.d * &by * &cf.fund_pos.1;
                let ny = &bx * &cf.fund_pos.1 + &by * &cf.fund_pos.0;
                if nx.bits() > 1024 || ny.bits() > 1024 {
                    break;
                }
                bx = nx;
                by = ny;
            }
        }
    }
    Ok(None)
}

// ============================================================================
// 2. Prime-Power Hensel Lifting (`Rule::LocalObstruction`)
// ============================================================================

fn is_homogeneous_problem(p: &Problem, int_rows: &[Terms]) -> bool {
    if int_rows.is_empty() {
        return false;
    }
    for terms in int_rows {
        let Some((first_m, _)) = terms.first() else {
            return false;
        };
        let deg: usize = first_m.iter().sum();
        if deg == 0 || terms.iter().any(|(m, _)| m.iter().sum::<usize>() != deg) {
            return false;
        }
    }
    p.guards.iter().any(|g| {
        if let Some((_, None)) = g.row() {
            let (terms, _) = g.finite();
            !terms
                .iter()
                .any(|(m, c)| m.iter().all(|&e| e == 0) && !c.is_zero())
        } else {
            false
        }
    })
}

/// Pre-reduced polynomial modulo `u64`, eliminating `BigInt::mod_floor` allocations
/// from inner modular evaluation loops.
type ModTerms = Vec<(Vec<usize>, u64)>;

fn reduce_terms_mod(terms: &Terms, modulus: u64) -> ModTerms {
    let m_int = Int::from(modulus);
    terms
        .iter()
        .filter_map(|(mon, c)| {
            let cm = c.mod_floor(&m_int).to_u64().unwrap_or(0);
            (cm != 0).then(|| (mon.clone(), cm))
        })
        .collect()
}

fn eval_mod_fast(terms: &ModTerms, pt: &[u64], modulus: u64) -> u64 {
    let m128 = modulus as u128;
    let mut acc = 0u128;
    for (mon, c_mod) in terms {
        let mut prod = *c_mod as u128;
        for (&v, &e) in pt.iter().zip(mon) {
            if e == 0 {
                continue;
            }
            let mut base = (v as u128) % m128;
            let mut exp = e;
            while exp > 0 {
                if exp & 1 == 1 {
                    prod = (prod * base) % m128;
                }
                base = (base * base) % m128;
                exp >>= 1;
            }
        }
        acc = (acc + prod) % m128;
    }
    acc as u64
}

/// Check if a root `pt` of `rows_p == 0 (mod prime)` is smooth (full row-rank
/// Jacobian over F_prime with respect to `free_cols`). By Multivariate Hensel's
/// Lemma, any smooth root mod `p` lifts to Z_p (all powers `p^k`), so no
/// prime-power obstruction mod `p^k` can exist.
fn is_smooth_root_mod_p(rows_p: &[ModTerms], free_cols: &[usize], pt: &[u64], prime: u64) -> bool {
    let m = rows_p.len();
    let d = free_cols.len();
    if m == 0 || m > d {
        return false;
    }
    let p128 = prime as u128;
    let pow_mod = |mut base: u128, mut exp: usize| -> u128 {
        let mut acc = 1u128;
        base %= p128;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = (acc * base) % p128;
            }
            base = (base * base) % p128;
            exp >>= 1;
        }
        acc
    };
    let mut jac = vec![vec![0u64; d]; m];
    for (r, terms) in rows_p.iter().enumerate() {
        for (col_idx, &var) in free_cols.iter().enumerate() {
            let mut acc = 0u128;
            for (mon, c_mod) in terms {
                let ev = mon[var];
                if ev == 0 {
                    continue;
                }
                let mut prod = (*c_mod as u128 * (ev as u128 % p128)) % p128;
                if prod == 0 {
                    continue;
                }
                for (i, (&val, &e)) in pt.iter().zip(mon).enumerate() {
                    let ee = if i == var { e - 1 } else { e };
                    if ee > 0 {
                        prod = (prod * pow_mod(val as u128, ee)) % p128;
                    }
                }
                acc = (acc + prod) % p128;
            }
            jac[r][col_idx] = acc as u64;
        }
    }
    // Check row rank of `jac` (m x d) over F_prime via Gaussian elimination.
    let mut row = 0usize;
    for col in 0..d {
        if row == m {
            break;
        }
        let Some(piv) = (row..m).find(|&r| jac[r][col] != 0) else {
            continue;
        };
        jac.swap(row, piv);
        // Compute modular inverse of jac[row][col] mod prime via Fermat's little theorem.
        let inv = pow_mod(jac[row][col] as u128, (prime - 2) as usize);
        for r in (row + 1)..m {
            if jac[r][col] == 0 {
                continue;
            }
            let f = (jac[r][col] as u128 * inv) % p128;
            for c in col..d {
                let sub = (f * jac[row][c] as u128) % p128;
                jac[r][c] = ((jac[r][c] as u128 + p128 - sub) % p128) as u64;
            }
        }
        row += 1;
    }
    row == m
}

/// Incremental prime-power Hensel obstruction search up to `max_pow`: returns
/// `Ok(Some(k))` for the smallest `k <= max_pow` where all lifts vanish, or
/// `Ok(None)` immediately upon finding a Hensel-smooth root mod `p` (which
/// lifts to Z_p for all powers `k >= 1`).
fn find_hensel_power(
    int_rows: &[Terms],
    n: usize,
    prime: u64,
    max_pow: u32,
    homogeneous: bool,
    left: &mut usize,
) -> Result<Option<u32>> {
    if !(2..=97).contains(&prime) || !(1..=4).contains(&max_pow) {
        return Ok(None);
    }
    let mut d = 2u64;
    while d * d <= prime {
        if prime % d == 0 {
            return Ok(None);
        }
        d += 1;
    }
    let Some(final_mod) = prime.checked_pow(max_pow) else {
        return Ok(None);
    };
    if final_mod > 65536 {
        return Ok(None);
    }
    // Pre-reduce polynomials mod p^k once per power level.
    let mut rows_by_pow: Vec<(u64, Vec<ModTerms>)> = Vec::with_capacity(max_pow as usize);
    let mut cur = 1u64;
    for _ in 1..=max_pow {
        cur *= prime;
        let reduced: Vec<ModTerms> = int_rows.iter().map(|r| reduce_terms_mod(r, cur)).collect();
        rows_by_pow.push((cur, reduced));
    }
    if homogeneous {
        let mut max_killed_k = 0u32;
        for lead in 0..n {
            let mut states: Vec<Vec<u64>> = vec![vec![0u64; n]];
            states[0][lead] = 1;
            let mut prev_mod = 1u64;
            let free_cols_all: Vec<usize> = (0..n).filter(|&i| i != lead).collect();
            let mut killed_k = None;
            for k in 1..=max_pow {
                let (cur_mod, ref mod_rows) = rows_by_pow[(k - 1) as usize];
                let mut next_states = Vec::new();
                let free_vars: Vec<usize> = (0..n)
                    .filter(|&i| i != lead && (k >= 2 || i > lead))
                    .collect();
                let branch = prime
                    .checked_pow(free_vars.len() as u32)
                    .unwrap_or(u64::MAX);
                if states.len().saturating_mul(branch as usize) > MAX_HENSEL_STATES * 4 {
                    return Ok(None);
                }
                for st in &states {
                    spend(left, 1 + branch as usize / 8)?;
                    for mut code in 0..branch {
                        let mut cand = st.clone();
                        for &fv in &free_vars {
                            let digit = code % prime;
                            code /= prime;
                            cand[fv] += digit * prev_mod;
                        }
                        if mod_rows
                            .iter()
                            .all(|r| eval_mod_fast(r, &cand, cur_mod) == 0)
                        {
                            // Smooth root mod p lifts to Z_p for all p^k -> no obstruction!
                            if k == 1
                                && is_smooth_root_mod_p(mod_rows, &free_cols_all, &cand, prime)
                            {
                                return Ok(None);
                            }
                            next_states.push(cand);
                            if next_states.len() > MAX_HENSEL_STATES {
                                return Ok(None);
                            }
                        }
                    }
                }
                states = next_states;
                if states.is_empty() {
                    killed_k = Some(k);
                    break;
                }
                prev_mod = cur_mod;
            }
            let Some(k) = killed_k else {
                return Ok(None);
            };
            max_killed_k = max_killed_k.max(k);
        }
        Ok(Some(max_killed_k))
    } else {
        let mut states: Vec<Vec<u64>> = vec![vec![0u64; n]];
        let mut prev_mod = 1u64;
        let free_cols: Vec<usize> = (0..n).collect();
        let branch = prime.checked_pow(n as u32).unwrap_or(u64::MAX);
        if branch > MAX_HENSEL_STATES as u64 {
            return Ok(None);
        }
        for k in 1..=max_pow {
            let (cur_mod, ref mod_rows) = rows_by_pow[(k - 1) as usize];
            if states.len().saturating_mul(branch as usize) > MAX_HENSEL_STATES * 4 {
                return Ok(None);
            }
            let mut next_states = Vec::new();
            for st in &states {
                spend(left, 1 + branch as usize / 8)?;
                for mut code in 0..branch {
                    let mut cand = st.clone();
                    for item in cand.iter_mut().take(n) {
                        let digit = code % prime;
                        code /= prime;
                        *item += digit * prev_mod;
                    }
                    if mod_rows
                        .iter()
                        .all(|r| eval_mod_fast(r, &cand, cur_mod) == 0)
                    {
                        if k == 1 && is_smooth_root_mod_p(mod_rows, &free_cols, &cand, prime) {
                            return Ok(None);
                        }
                        next_states.push(cand);
                        if next_states.len() > MAX_HENSEL_STATES {
                            return Ok(None);
                        }
                    }
                }
            }
            states = next_states;
            if states.is_empty() {
                return Ok(Some(k));
            }
            prev_mod = cur_mod;
        }
        Ok(None)
    }
}

fn check_hensel(
    int_rows: &[Terms],
    n: usize,
    prime: u64,
    power: u32,
    homogeneous: bool,
    left: &mut usize,
) -> Result<bool> {
    Ok(find_hensel_power(int_rows, n, prime, power, homogeneous, left)?.is_some())
}

fn solve_hensel(
    p: &Problem,
    int_rows: &[Terms],
    left: &mut usize,
) -> Result<Option<DiophantineProof>> {
    let n = p.vars.len();
    if n == 0 || n > 4 || int_rows.is_empty() {
        return Ok(None);
    }
    let homogeneous = is_homogeneous_problem(p, int_rows);
    let mut primes: BTreeSet<u64> = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
        .into_iter()
        .collect();
    for terms in int_rows {
        for (_, c) in terms {
            if let Some(v) = c.abs().to_u64() {
                let mut fset = BTreeSet::new();
                odd_prime_factors_u64(v, &mut fset);
                for q in fset {
                    if q <= 43 {
                        primes.insert(q);
                    }
                }
            }
        }
    }
    for &prime in &primes {
        let max_pow = if homogeneous {
            if prime == 2 {
                4
            } else if prime <= 5 {
                3
            } else if prime <= 13 {
                2
            } else {
                1
            }
        } else if n <= 2 {
            if prime == 2 {
                4
            } else if prime <= 5 {
                3
            } else if prime <= 11 {
                2
            } else {
                1
            }
        } else if prime <= 3 {
            2
        } else if prime <= 7 {
            1
        } else {
            continue;
        };
        if !homogeneous && prime.saturating_pow(n as u32) > 512 {
            continue;
        }
        if let Some(power) = find_hensel_power(int_rows, n, prime, max_pow, homogeneous, left)? {
            return Ok(Some(DiophantineProof::Hensel {
                prime,
                power,
                homogeneous,
            }));
        }
    }
    Ok(None)
}

// ============================================================================
// 3. Ternary Conic Quadratic Reciprocity (`Rule::LocalObstruction`)
// ============================================================================

fn uni_trim(v: &mut Vec<Int>) {
    while v.len() > 1 && v.last().is_some_and(Zero::is_zero) {
        v.pop();
    }
    if v.is_empty() {
        v.push(Int::zero());
    }
}

fn uni_add(a: &[Int], b: &[Int]) -> Vec<Int> {
    let len = a.len().max(b.len());
    let mut out = vec![Int::zero(); len];
    for (i, c) in a.iter().enumerate() {
        out[i] += c;
    }
    for (i, c) in b.iter().enumerate() {
        out[i] += c;
    }
    uni_trim(&mut out);
    out
}

fn uni_sub(a: &[Int], b: &[Int]) -> Vec<Int> {
    let len = a.len().max(b.len());
    let mut out = vec![Int::zero(); len];
    for (i, c) in a.iter().enumerate() {
        out[i] += c;
    }
    for (i, c) in b.iter().enumerate() {
        out[i] -= c;
    }
    uni_trim(&mut out);
    out
}

fn uni_mul(a: &[Int], b: &[Int]) -> Vec<Int> {
    let mut out = vec![Int::zero(); a.len() + b.len()];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_zero() {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            if !cb.is_zero() {
                out[i + j] += ca * cb;
            }
        }
    }
    uni_trim(&mut out);
    out
}

fn uni_scale(a: &[Int], s: &Int) -> Vec<Int> {
    let mut out: Vec<Int> = a.iter().map(|c| c * s).collect();
    uni_trim(&mut out);
    out
}

fn uni_is_zero(a: &[Int]) -> bool {
    a.iter().all(Zero::is_zero)
}

fn uni_eval_int(a: &[Int], t: &Int) -> Int {
    a.iter().rev().fold(Int::zero(), |acc, c| acc * t + c)
}

fn uni_resultant(f: &[Int], g: &[Int], left: &mut usize) -> Result<Int> {
    super::factor::resultant_univariate(f, g, left)
}

/// Reduce `num_poly(t)` modulo `f(t)` over `Q[t]`.
/// If the remainder is a nonzero rational constant `r_num / r_den`, returns
/// `Some((scale_L, r_int))` with `scale_L > 0, r_int != 0` such that
/// `scale_L * num_poly(t) == Q_int(t) * f(t) + r_int` in `Z[t]`.
fn poly_mod_const(num_poly: &[Int], f: &[Int]) -> Option<(Int, Int)> {
    let mut rem: Vec<Q> = num_poly
        .iter()
        .map(|c| Q::from_integer(c.clone()))
        .collect();
    while rem.len() > 1 && rem.last().is_some_and(Zero::is_zero) {
        rem.pop();
    }
    let mut f_q: Vec<Q> = f.iter().map(|c| Q::from_integer(c.clone())).collect();
    while f_q.len() > 1 && f_q.last().is_some_and(Zero::is_zero) {
        f_q.pop();
    }
    let df = f_q.len().checked_sub(1)?;
    if df == 0 {
        return None;
    }
    let lead_f = f_q[df].clone();
    let mut q_poly = Vec::new();
    while rem.len() > df {
        let deg_r = rem.len() - 1;
        let coeff = rem[deg_r].clone() / &lead_f;
        let shift = deg_r - df;
        if q_poly.len() <= shift {
            q_poly.resize(shift + 1, Q::zero());
        }
        q_poly[shift] += &coeff;
        for (i, fc) in f_q.iter().enumerate() {
            rem[shift + i] -= &coeff * fc;
        }
        while rem.len() > 1 && rem.last().is_some_and(Zero::is_zero) {
            rem.pop();
        }
    }
    if rem.len() != 1 || rem[0].is_zero() {
        return None;
    }
    let mut scale_l = rem[0].denom().clone();
    for c in &q_poly {
        scale_l = scale_l.lcm(c.denom());
    }
    let r_int = (&rem[0] * &scale_l).to_integer();
    if r_int.is_zero() || scale_l.bits() > 64 || r_int.bits() > 64 {
        return None;
    }
    Some((scale_l, r_int))
}

fn uni_pos_halfline(
    f: &[Int],
    b: i64,
    above: bool,
    strict: bool,
    left: &mut usize,
) -> Result<bool> {
    let mut f = f.to_vec();
    uni_trim(&mut f);
    if f.len() == 1 {
        return Ok(if strict {
            f[0].is_positive()
        } else {
            !f[0].is_negative()
        });
    }
    let val_b = uni_eval_int(&f, &Int::from(b));
    if strict {
        if !val_b.is_positive() {
            return Ok(false);
        }
    } else if val_b.is_negative() {
        return Ok(false);
    }
    let deg = f.len() - 1;
    let lead = &f[deg];
    let at_inf_pos = if above || deg % 2 == 0 {
        lead.is_positive()
    } else {
        lead.is_negative()
    };
    if !at_inf_pos {
        return Ok(false);
    }
    let mut shifted = vec![Int::zero(); f.len()];
    let b_int = Int::from(b);
    let mut pow_s = vec![Int::one()];
    let step = if above {
        vec![b_int, Int::one()]
    } else {
        vec![b_int, -Int::one()]
    };
    for c in &f {
        if !c.is_zero() {
            for (i, ps) in pow_s.iter().enumerate() {
                shifted[i] += c * ps;
            }
        }
        pow_s = uni_mul(&pow_s, &step);
    }
    uni_trim(&mut shifted);
    if shifted.iter().all(|c| !c.is_negative()) && (!strict || shifted[0].is_positive()) {
        return Ok(true);
    }
    if shifted.len() == 3 {
        let (c0, c1, c2) = (&shifted[0], &shifted[1], &shifted[2]);
        let disc = c1 * c1 - Int::from(4) * c2 * c0;
        if disc.is_negative() && c2.is_positive() {
            return Ok(true);
        }
    }
    if deg % 2 == 0 && f[deg].is_positive() {
        let roots = squares::metered(left, |ops| super::input::real_roots(&f, ops))?;
        if roots.is_empty() {
            return Ok(true);
        }
    }
    // Exact completeness for odd or shifted polynomials: if `shifted(0) > 0`
    // and `shifted(+inf) = +inf`, then `shifted(s) > 0` for all `s >= 0` iff
    // every real root of `shifted` is strictly negative.
    if shifted[0].is_positive() {
        let roots = super::input::real::roots(&shifted, left)?;
        let mut zero = super::input::real::Real::from(Q::zero());
        let mut all_neg = true;
        for mut r in roots {
            if !r.compare(&mut zero, left)?.is_lt() {
                all_neg = false;
                break;
            }
        }
        if all_neg {
            return Ok(true);
        }
    }
    Ok(false)
}

fn verify_domain_bound(
    int_row: &Terms,
    n: usize,
    param: usize,
    b: i64,
    gt: bool,
    left: &mut usize,
) -> Result<bool> {
    let above = !gt;
    if n == 2 {
        let u_var = 1 - param;
        let max_u = int_row.iter().map(|(m, _)| m[u_var]).max().unwrap_or(0);
        if max_u != 2 {
            return Ok(false);
        }
        let a = extract_uni_coeff(int_row, param, |m| m[u_var] == 2);
        let c_b = extract_uni_coeff(int_row, param, |m| m[u_var] == 1);
        let c = extract_uni_coeff(int_row, param, |m| m[u_var] == 0);
        let neg_disc = uni_sub(
            &uni_scale(&uni_mul(&a, &c), &Int::from(4)),
            &uni_mul(&c_b, &c_b),
        );
        return uni_pos_halfline(&neg_disc, b, above, true, left);
    }
    if n == 3 {
        let others: Vec<usize> = (0..3).filter(|&i| i != param).collect();
        for &(u_var, v_var) in &[(others[0], others[1]), (others[1], others[0])] {
            let max_uv = int_row
                .iter()
                .map(|(m, _)| m[u_var] + m[v_var])
                .max()
                .unwrap_or(0);
            if max_uv != 2 {
                continue;
            }
            for sgn in [1i64, -1] {
                let s = Int::from(sgn);
                let a = uni_scale(
                    &extract_uni_coeff(int_row, param, |m| m[u_var] == 2 && m[v_var] == 0),
                    &s,
                );
                let b_uv = uni_scale(
                    &extract_uni_coeff(int_row, param, |m| m[u_var] == 1 && m[v_var] == 1),
                    &s,
                );
                let c = uni_scale(
                    &extract_uni_coeff(int_row, param, |m| m[u_var] == 0 && m[v_var] == 2),
                    &s,
                );
                let d = uni_scale(
                    &extract_uni_coeff(int_row, param, |m| m[u_var] == 1 && m[v_var] == 0),
                    &s,
                );
                let e = uni_scale(
                    &extract_uni_coeff(int_row, param, |m| m[u_var] == 0 && m[v_var] == 1),
                    &s,
                );
                let g = uni_scale(
                    &extract_uni_coeff(int_row, param, |m| m[u_var] == 0 && m[v_var] == 0),
                    &s,
                );
                if uni_is_zero(&a) || !uni_pos_halfline(&a, b, above, true, left)? {
                    continue;
                }
                let a2 = uni_sub(
                    &uni_scale(&uni_mul(&a, &c), &Int::from(4)),
                    &uni_mul(&b_uv, &b_uv),
                );
                let b2 = uni_sub(
                    &uni_scale(&uni_mul(&a, &e), &Int::from(4)),
                    &uni_scale(&uni_mul(&b_uv, &d), &Int::from(2)),
                );
                let c2 = uni_sub(
                    &uni_scale(&uni_mul(&a, &g), &Int::from(4)),
                    &uni_mul(&d, &d),
                );
                if uni_is_zero(&b2) {
                    if uni_pos_halfline(&a2, b, above, false, left)?
                        && uni_pos_halfline(&c2, b, above, true, left)?
                    {
                        return Ok(true);
                    }
                } else {
                    let c3 = uni_sub(
                        &uni_scale(&uni_mul(&a2, &c2), &Int::from(4)),
                        &uni_mul(&b2, &b2),
                    );
                    if uni_pos_halfline(&a2, b, above, true, left)?
                        && uni_pos_halfline(&c3, b, above, true, left)?
                    {
                        return Ok(true);
                    }
                }
            }
        }
    }
    Ok(false)
}

/// Check if univariate polynomial `f(t)` is nonnegative on all integer solutions
/// (strictly positive unless at an integer root `t_0` that is checked separately).
fn factor_is_nonneg_on_domain(
    p: &Problem,
    param: usize,
    f: &[Int],
    domain_bound: Option<(i64, bool)>,
    strict: bool,
    left: &mut usize,
) -> Result<bool> {
    let mut f = f.to_vec();
    uni_trim(&mut f);
    if f.len() == 1 {
        return Ok(if strict {
            f[0].is_positive()
        } else {
            !f[0].is_negative()
        });
    }
    let deg = f.len() - 1;
    if let Some((b, gt)) = domain_bound {
        let start = if gt { b + 1 } else { b - 1 };
        if uni_pos_halfline(&f, start, gt, strict, left)? {
            return Ok(true);
        }
    }
    let mut lower_bound: Option<i64> = None;
    for g in &p.guards {
        if let Some((_, Some(is_strict))) = g.row() {
            let (terms, _) = g.finite();
            if terms.len() == 1
                && terms[0].0.iter().sum::<usize>() == 1
                && terms[0].0[param] == 1
                && terms[0].1.is_positive()
            {
                let b = if is_strict { 1 } else { 0 };
                lower_bound = Some(lower_bound.map_or(b, |old| old.max(b)));
            }
        }
    }
    if let Some(lb) = lower_bound {
        if uni_pos_halfline(&f, lb, true, strict, left)? {
            return Ok(true);
        }
    }
    if deg % 2 == 0 && f[deg].is_positive() {
        let roots = squares::metered(left, |ops| super::input::real_roots(&f, ops))?;
        if roots.is_empty() {
            return Ok(true);
        }
    }
    Ok(false)
}

fn uni_integer_roots(f: &[Int]) -> Option<Vec<Int>> {
    let mut f = f.to_vec();
    uni_trim(&mut f);
    if f.len() == 1 {
        return Some(vec![]);
    }
    let mut roots = Vec::new();
    if f[0].is_zero() {
        roots.push(Int::zero());
        while f.len() > 1 && f[0].is_zero() {
            f.remove(0);
        }
        if f.len() == 1 {
            return Some(roots);
        }
    }
    let c0 = f[0].abs().to_u64()?;
    if c0 == 0 || c0 > 1_000_000 {
        return None;
    }
    let mut d = 1u64;
    while d * d <= c0 {
        if c0 % d == 0 {
            for cand in [d, c0 / d] {
                for sgn in [1i64, -1] {
                    let r = Int::from(sgn * cand as i64);
                    if uni_eval_int(&f, &r).is_zero() && !roots.contains(&r) {
                        roots.push(r);
                    }
                }
            }
        }
        d += 1;
    }
    Some(roots)
}

/// Cached per-prime-power local solvability table for `f_row(x) == 0 (mod q)`
/// (and optionally `f_row(x) == 0 ∧ sq(x) == 0 (mod q)`).
struct LocalCache<'a> {
    int_row: &'a Terms,
    n: usize,
    param: usize,
    /// `q -> Vec<bool>` indexed by `r in 0..q`: true if `f_row == 0 (mod q)` has a solution with `x[param] == r`.
    row_tables: BTreeMap<u64, Vec<bool>>,
    /// `(sq_terms, q) -> Vec<bool>` cached across candidate moduli.
    both_tables: BTreeMap<(Terms, u64), Vec<bool>>,
}

impl<'a> LocalCache<'a> {
    fn new(int_row: &'a Terms, n: usize, param: usize) -> Self {
        Self {
            int_row,
            n,
            param,
            row_tables: BTreeMap::new(),
            both_tables: BTreeMap::new(),
        }
    }

    fn max_q(&self) -> u64 {
        if self.n == 2 {
            32
        } else {
            16
        }
    }

    fn row_table(&mut self, q: u64, left: &mut usize) -> Result<&[bool]> {
        if !self.row_tables.contains_key(&q) {
            let other_vars: Vec<usize> = (0..self.n).filter(|&i| i != self.param).collect();
            let total = q.checked_pow(other_vars.len() as u32).unwrap_or(u64::MAX);
            let mut table = vec![true; q as usize];
            if total <= 1024 {
                let row_mod = reduce_terms_mod(self.int_row, q);
                let mut pt = vec![0u64; self.n];
                for (r, slot) in table.iter_mut().enumerate() {
                    spend(left, 1 + total as usize / 16)?;
                    pt[self.param] = r as u64;
                    let mut found = false;
                    for mut code in 0..total {
                        for &ov in &other_vars {
                            pt[ov] = code % q;
                            code /= q;
                        }
                        if eval_mod_fast(&row_mod, &pt, q) == 0 {
                            found = true;
                            break;
                        }
                    }
                    *slot = found;
                }
            }
            self.row_tables.insert(q, table);
        }
        Ok(&self.row_tables[&q])
    }

    /// Check whether `f_row(x) == 0 ∧ sq(x) == 0 (mod q)` has a solution with `x[param] == r (mod q)`.
    fn both_table(&mut self, sq_terms: &Terms, q: u64, left: &mut usize) -> Result<Vec<bool>> {
        let key = (sq_terms.clone(), q);
        if let Some(tbl) = self.both_tables.get(&key) {
            return Ok(tbl.clone());
        }
        let other_vars: Vec<usize> = (0..self.n).filter(|&i| i != self.param).collect();
        let total = q.checked_pow(other_vars.len() as u32).unwrap_or(u64::MAX);
        let mut table = vec![true; q as usize];
        if total <= 1024 {
            let row_mod = reduce_terms_mod(self.int_row, q);
            let sq_mod = reduce_terms_mod(sq_terms, q);
            let mut pt = vec![0u64; self.n];
            for (r, slot) in table.iter_mut().enumerate() {
                spend(left, 1 + total as usize / 16)?;
                pt[self.param] = r as u64;
                let mut found = false;
                for mut code in 0..total {
                    for &ov in &other_vars {
                        pt[ov] = code % q;
                        code /= q;
                    }
                    if eval_mod_fast(&row_mod, &pt, q) == 0 && eval_mod_fast(&sq_mod, &pt, q) == 0 {
                        found = true;
                        break;
                    }
                }
                *slot = found;
            }
        }
        self.both_tables.insert(key, table.clone());
        Ok(table)
    }
}

struct ParsedTerm {
    content: Int,
    factors: Vec<Vec<Int>>,
    /// Full univariate coefficient polynomial `content * prod F_i(t)`.
    coeff_poly: Vec<Int>,
    square: Poly,
    square_terms: Terms,
    square_is_nonzero_const: bool,
    positive_indices: Vec<usize>,
    forced_positive: Option<usize>,
}

struct TermFactorRec {
    term_idx: usize,
    factor_idx: usize,
    alpha_factored: AlphaFactored,
    bad_odd: BTreeSet<u64>,
    need_mod8: bool,
    /// True if `S_{term_idx}(x)` is already guaranteed nonzero on every solution
    /// (constant `S`, or the other two terms strictly share sign with nonzero const square).
    square_always_nonzero: bool,
    /// True if the other two terms strictly share sign with a nonzero constant square,
    /// so `coeff_poly_k(t) != 0` automatically on the domain.
    others_never_zero: bool,
}

fn parse_conic_term(
    p: &Problem,
    term: &ConicTerm,
    param: usize,
    domain_bound: Option<(i64, bool)>,
    left: &mut usize,
) -> Result<ParsedTerm> {
    if term.factors.len() > 8 {
        return Err(LIMIT.into());
    }
    let content = parse_int(&term.content)?;
    if content.is_zero() {
        return Err("zero conic term content".into());
    }
    let factors: Vec<Vec<Int>> = term
        .factors
        .iter()
        .map(|f| parse_int_vec(f))
        .collect::<Result<_>>()?;
    for &idx in &term.positive_indices {
        if idx >= factors.len() {
            return Err("invalid conic positive factor index".into());
        }
        if term.forced_positive != Some(idx)
            && !factor_is_nonneg_on_domain(p, param, &factors[idx], domain_bound, false, left)?
        {
            return Err("conic factor is not provably nonnegative on domain".into());
        }
    }
    if let Some(fp) = term.forced_positive {
        if fp >= factors.len() || !term.positive_indices.contains(&fp) {
            return Err("invalid forced positive factor index".into());
        }
    }
    let mut coeff_poly = vec![content.clone()];
    for f in &factors {
        coeff_poly = uni_mul(&coeff_poly, f);
    }
    let square = Poly::read(&term.square, &p.vars)?;
    let square_terms = poly_to_terms(&square, p.vars.len()).ok_or("non-integer conic square")?;
    let square_is_nonzero_const = square.0.len() == 1
        && square
            .0
            .first_key_value()
            .is_some_and(|(m, c)| *m == Monomial::ONE && !c.is_zero());
    Ok(ParsedTerm {
        content,
        factors,
        coeff_poly,
        square,
        square_terms,
        square_is_nonzero_const,
        positive_indices: term.positive_indices.clone(),
        forced_positive: term.forced_positive,
    })
}

/// Verify that if `terms[k].forced_positive = Some(fp)` is claimed, the other two
/// conic terms share sign on the domain AND all other factors of `terms[k]` are
/// nonnegative on the domain with opposite content sign, forcing `factors[fp] >= 0`!
fn verify_forced_positives(
    p: &Problem,
    param: usize,
    terms: &[ParsedTerm; 3],
    domain_bound: Option<(i64, bool)>,
    left: &mut usize,
) -> Result<bool> {
    for k in 0..3 {
        let Some(fp) = terms[k].forced_positive else {
            continue;
        };
        let i = (k + 1) % 3;
        let j = (k + 2) % 3;
        let neg_ci = uni_scale(&terms[i].coeff_poly, &Int::from(-1));
        let neg_cj = uni_scale(&terms[j].coeff_poly, &Int::from(-1));
        let both_ge =
            factor_is_nonneg_on_domain(p, param, &terms[i].coeff_poly, domain_bound, false, left)?
                && factor_is_nonneg_on_domain(
                    p,
                    param,
                    &terms[j].coeff_poly,
                    domain_bound,
                    false,
                    left,
                )?;
        let both_le = factor_is_nonneg_on_domain(p, param, &neg_ci, domain_bound, false, left)?
            && factor_is_nonneg_on_domain(p, param, &neg_cj, domain_bound, false, left)?;
        // If both other terms >= 0, then `terms[k] = content * prod F_m * S_k^2 <= 0`.
        // Since all other factors `m != fp` are >= 0, `factors[fp] >= 0` iff `content < 0`!
        // If both other terms <= 0, then `terms[k] >= 0`, so `factors[fp] >= 0` iff `content > 0`!
        let sign_ok = (both_ge && terms[k].content.is_negative())
            || (both_le && terms[k].content.is_positive());
        if !sign_ok {
            return Ok(false);
        }
        // Every other factor `m != fp` of term `k` must be directly nonnegative on domain.
        for (m, fm) in terms[k].factors.iter().enumerate() {
            if m != fp && !factor_is_nonneg_on_domain(p, param, fm, domain_bound, false, left)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn build_conic_reciprocity(
    p: &Problem,
    param: usize,
    terms: &[ParsedTerm; 3],
    domain_bound: Option<(i64, bool)>,
    left: &mut usize,
) -> Result<Vec<TermFactorRec>> {
    let mut out = Vec::new();
    for k in 0..3 {
        let i = (k + 1) % 3;
        let j = (k + 2) % 3;
        // Other two terms: `terms[i].coeff_poly * S_i^2 + terms[j].coeff_poly * S_j^2`.
        // Reduction target is `-terms[i].coeff_poly * terms[j].coeff_poly` modulo `F`.
        let neg_prod = uni_scale(
            &uni_mul(&terms[i].coeff_poly, &terms[j].coeff_poly),
            &Int::from(-1),
        );
        if uni_is_zero(&neg_prod) {
            continue;
        }
        // Check if `S_k` is guaranteed nonzero because the other two terms strictly share sign!
        let neg_ci = uni_scale(&terms[i].coeff_poly, &Int::from(-1));
        let neg_cj = uni_scale(&terms[j].coeff_poly, &Int::from(-1));
        let ci_pos =
            factor_is_nonneg_on_domain(p, param, &terms[i].coeff_poly, domain_bound, true, left)?;
        let cj_pos =
            factor_is_nonneg_on_domain(p, param, &terms[j].coeff_poly, domain_bound, true, left)?;
        let ci_neg = factor_is_nonneg_on_domain(p, param, &neg_ci, domain_bound, true, left)?;
        let cj_neg = factor_is_nonneg_on_domain(p, param, &neg_cj, domain_bound, true, left)?;
        let ci_ge = ci_pos
            || factor_is_nonneg_on_domain(
                p,
                param,
                &terms[i].coeff_poly,
                domain_bound,
                false,
                left,
            )?;
        let cj_ge = cj_pos
            || factor_is_nonneg_on_domain(
                p,
                param,
                &terms[j].coeff_poly,
                domain_bound,
                false,
                left,
            )?;
        let ci_le =
            ci_neg || factor_is_nonneg_on_domain(p, param, &neg_ci, domain_bound, false, left)?;
        let cj_le =
            cj_neg || factor_is_nonneg_on_domain(p, param, &neg_cj, domain_bound, false, left)?;
        let others_never_zero = (ci_pos && terms[i].square_is_nonzero_const && cj_ge)
            || (cj_pos && terms[j].square_is_nonzero_const && ci_ge)
            || (ci_neg && terms[i].square_is_nonzero_const && cj_le)
            || (cj_neg && terms[j].square_is_nonzero_const && ci_le);
        let square_always_nonzero = terms[k].square_is_nonzero_const || others_never_zero;

        for &f_idx in &terms[k].positive_indices {
            let f = &terms[k].factors[f_idx];
            let Some((scale_l, r_int)) = poly_mod_const(&neg_prod, f) else {
                continue;
            };
            let prod = &scale_l * &r_int;
            let Some(prod_i64) = prod.to_i64() else {
                continue;
            };
            let alpha = squarefree_part_i64(prod_i64);
            let mut bad_odd = BTreeSet::new();
            if !odd_prime_factors_int(&terms[k].content, &mut bad_odd)
                || !odd_prime_factors_int(&scale_l, &mut bad_odd)
                || !odd_prime_factors_int(&r_int, &mut bad_odd)
            {
                continue;
            }
            if let Some(lead) = f.last() {
                if !odd_prime_factors_int(lead, &mut bad_odd) {
                    continue;
                }
            }
            let mut res_ok = true;
            // Coprime to sibling factors of term `k` AND to `terms[i].coeff_poly`, `terms[j].coeff_poly`.
            for (m_idx, fm) in terms[k].factors.iter().enumerate() {
                if m_idx == f_idx {
                    continue;
                }
                let r_fm = uni_resultant(f, fm, left)?;
                if r_fm.is_zero() || !odd_prime_factors_int(&r_fm, &mut bad_odd) {
                    res_ok = false;
                    break;
                }
            }
            if res_ok {
                for other_c in [&terms[i].coeff_poly, &terms[j].coeff_poly] {
                    let r_oc = uni_resultant(f, other_c, left)?;
                    if r_oc.is_zero() || !odd_prime_factors_int(&r_oc, &mut bad_odd) {
                        res_ok = false;
                        break;
                    }
                }
            }
            if !res_ok || bad_odd.iter().any(|&bp| bp > 199) {
                continue;
            }
            out.push(TermFactorRec {
                term_idx: k,
                factor_idx: f_idx,
                alpha_factored: factor_alpha(alpha),
                bad_odd,
                need_mod8: alpha % 2 == 0,
                square_always_nonzero,
                others_never_zero,
            });
        }
    }
    Ok(out)
}

fn verify_conic_obstruction(
    cache: &mut LocalCache<'_>,
    scale: &[Int],
    terms: &[ParsedTerm; 3],
    recs: &[TermFactorRec],
    domain_bound: Option<(i64, bool)>,
    modulus: u64,
    left: &mut usize,
) -> Result<bool> {
    if modulus == 0 || modulus > MAX_MODULUS || uni_is_zero(scale) || recs.is_empty() {
        return Ok(false);
    }
    let pps = prime_power_factors(modulus);
    let max_q = cache.max_q();
    let mut local_qs: Vec<u64> = Vec::new();
    for &(pr, e) in &pps {
        let mut q = pr;
        for _ in 1..e {
            if let Some(nq) = q.checked_mul(pr) {
                if nq <= max_q {
                    q = nq;
                } else {
                    break;
                }
            }
        }
        if q <= max_q {
            cache.row_table(q, left)?;
            local_qs.push(q);
        }
    }
    let in_domain = |t0: &Int| -> bool {
        match domain_bound {
            Some((b, true)) => *t0 > Int::from(b),
            Some((b, false)) => *t0 < Int::from(b),
            None => true,
        }
    };
    let is_locally_killed = |r_mod: u64, cache: &LocalCache<'_>| -> bool {
        local_qs
            .iter()
            .any(|q| !cache.row_tables[q][(r_mod % q) as usize])
    };
    let is_int_excluded = |t0: &Int, cache: &LocalCache<'_>| -> bool {
        if !in_domain(t0) {
            return true;
        }
        local_qs.iter().any(|q| {
            let rem = t0.mod_floor(&Int::from(*q)).to_usize().unwrap_or(0);
            !cache.row_tables[q][rem]
        })
    };
    // 1. All integer roots of `scale(t) = 0` inside domain must be locally excluded.
    let Some(scale_roots) = uni_integer_roots(scale) else {
        return Ok(false);
    };
    if scale_roots.iter().any(|t0| !is_int_excluded(t0, cache)) {
        return Ok(false);
    }
    // 2. For each term `k` referenced by `recs`:
    //    - Check whether `coeff_poly_k(t)` has any unexcluded integer root in domain (unless others_never_zero).
    //    - Reuse cached `(f_row == 0 ∧ S_k == 0) mod q` if `!square_always_nonzero`.
    let mut term_usable = [false; 3];
    let mut sq_zero_tables: [Vec<(u64, Vec<bool>)>; 3] = [vec![], vec![], vec![]];
    for rec in recs {
        term_usable[rec.term_idx] = true;
    }
    for k in 0..3 {
        if !term_usable[k] {
            continue;
        }
        let first_rec = recs.iter().find(|r| r.term_idx == k).unwrap();
        let always_nz = first_rec.square_always_nonzero;
        let others_never_zero = first_rec.others_never_zero;
        if !others_never_zero {
            let Some(c_roots) = uni_integer_roots(&terms[k].coeff_poly) else {
                term_usable[k] = false;
                continue;
            };
            if c_roots.iter().any(|t0| !is_int_excluded(t0, cache)) {
                term_usable[k] = false;
                continue;
            }
        }
        if !always_nz {
            for &q in &local_qs {
                let tbl = cache.both_table(&terms[k].square_terms, q, left)?;
                sq_zero_tables[k].push((q, tbl));
            }
        }
    }
    if !term_usable.iter().any(|&b| b) {
        return Ok(false);
    }

    let m_i64 = modulus as i64;
    for r in 0..modulus {
        if r % 64 == 0 {
            spend(left, 1)?;
        }
        if is_locally_killed(r, cache) {
            continue;
        }
        let r_i64 = r as i64;
        let mut killed = false;
        for rec in recs {
            if !term_usable[rec.term_idx] {
                continue;
            }
            if !rec.square_always_nonzero {
                let sq_nz_here = sq_zero_tables[rec.term_idx]
                    .iter()
                    .any(|(q, tbl)| !tbl[(r % q) as usize]);
                if !sq_nz_here {
                    continue;
                }
            }
            let factor_poly = &terms[rec.term_idx].factors[rec.factor_idx];
            // Pick a representative `t_rep ≡ r (mod modulus)` inside the domain where `factor_poly(t_rep) > 0`.
            let t_rep = match domain_bound {
                Some((b, true)) => {
                    let mut t = r_i64;
                    while t <= b {
                        t += m_i64;
                    }
                    let mut cand = Int::from(t);
                    for _ in 0..8 {
                        if uni_eval_int(factor_poly, &cand).is_positive() {
                            break;
                        }
                        cand += Int::from(modulus);
                    }
                    cand
                }
                Some((b, false)) => {
                    let mut t = r_i64;
                    while t >= b {
                        t -= m_i64;
                    }
                    let mut cand = Int::from(t);
                    for _ in 0..8 {
                        if uni_eval_int(factor_poly, &cand).is_positive() {
                            break;
                        }
                        cand -= Int::from(modulus);
                    }
                    cand
                }
                None => {
                    let step = if factor_poly.len() % 2 == 0
                        && factor_poly.last().is_some_and(Signed::is_negative)
                    {
                        -Int::from(modulus)
                    } else {
                        Int::from(modulus)
                    };
                    let mut cand = Int::from(r) + &step;
                    for _ in 0..8 {
                        if uni_eval_int(factor_poly, &cand).is_positive() {
                            break;
                        }
                        cand += &step;
                    }
                    cand
                }
            };
            let mut val = uni_eval_int(factor_poly, &t_rep);
            if !val.is_positive() {
                continue;
            }
            let mut v2 = 0u32;
            while val.is_even() {
                val >>= 1;
                v2 += 1;
            }
            let need_pow2 = v2 + if rec.need_mod8 { 3 } else { 2 };
            let Some(req2) = 1u64.checked_shl(need_pow2) else {
                continue;
            };
            if modulus % req2 != 0 {
                continue;
            }
            let mut ok_bad = true;
            for &bp in &rec.bad_odd {
                let bp_int = Int::from(bp);
                let mut vp = 0u32;
                while (&val % &bp_int).is_zero() {
                    val /= &bp_int;
                    vp += 1;
                }
                let Some(req_p) = bp.checked_pow(vp + 1) else {
                    ok_bad = false;
                    break;
                };
                if modulus % req_p != 0 {
                    ok_bad = false;
                    break;
                }
            }
            if ok_bad && jacobi_big_factored(&rec.alpha_factored, &val) == Some(-1) {
                killed = true;
                break;
            }
        }
        if !killed {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Factor `coeff_poly(t)` into `(content, squarefree_factors, even_part_poly)` and build a `ConicTerm`.
fn factor_conic_term(
    p: &Problem,
    param: usize,
    coeff_poly: &[Int],
    base_square: &Poly,
    domain_bound: Option<(i64, bool)>,
    left: &mut usize,
) -> Result<Option<(ConicTerm, ParsedTerm)>> {
    if uni_is_zero(coeff_poly) {
        return Ok(None);
    }
    let (mut content, raw_factors) = match factor_univariate(coeff_poly, left) {
        Ok(x) => x,
        Err(e) if e == "budget exhausted" => return Err(e),
        Err(_) => return Ok(None),
    };
    if content.is_zero() {
        return Ok(None);
    }
    let mut factors: Vec<Vec<Int>> = Vec::new();
    let mut sq = base_square.clone();
    for (f, mult) in raw_factors {
        let even = mult / 2;
        if even > 0 {
            let Some(fp) = uni_to_poly(&f, param) else {
                return Ok(None);
            };
            for _ in 0..even {
                sq = poly_mul(&sq, &fp, left)?;
            }
        }
        if mult % 2 == 1 {
            factors.push(f);
        }
    }
    for f in &mut factors {
        let pos = factor_is_nonneg_on_domain(p, param, f, domain_bound, false, left)?;
        if !pos {
            let neg_f: Vec<Int> = f.iter().map(|c| -c).collect();
            if factor_is_nonneg_on_domain(p, param, &neg_f, domain_bound, false, left)? {
                *f = neg_f;
                content = -content;
            }
        }
    }
    let mut positive_indices = Vec::new();
    for (j, f) in factors.iter().enumerate() {
        if factor_is_nonneg_on_domain(p, param, f, domain_bound, false, left)? {
            positive_indices.push(j);
        }
    }
    let mut full_coeff = vec![content.clone()];
    for f in &factors {
        full_coeff = uni_mul(&full_coeff, f);
    }
    let Some(square_terms) = poly_to_terms(&sq, p.vars.len()) else {
        return Ok(None);
    };
    let square_is_nonzero_const = sq.0.len() == 1
        && sq
            .0
            .first_key_value()
            .is_some_and(|(m, c)| *m == Monomial::ONE && !c.is_zero());
    let ct = ConicTerm {
        content: content.to_string(),
        factors: factors
            .iter()
            .map(|f| f.iter().map(ToString::to_string).collect())
            .collect(),
        square: sq.write(&p.vars),
        positive_indices: positive_indices.clone(),
        forced_positive: None,
    };
    let pt = ParsedTerm {
        content,
        factors,
        coeff_poly: full_coeff,
        square: sq,
        square_terms,
        square_is_nonzero_const,
        positive_indices,
        forced_positive: None,
    };
    Ok(Some((ct, pt)))
}

#[allow(clippy::too_many_arguments)]
fn try_conic_candidate(
    p: &Problem,
    cache: &mut LocalCache<'_>,
    row_idx: usize,
    scale: Vec<Int>,
    raw_terms: [(Vec<Int>, Poly); 3],
    domain_bound: Option<(i64, bool)>,
    left: &mut usize,
) -> Result<Option<DiophantineProof>> {
    if uni_is_zero(&scale) {
        return Ok(None);
    }
    let param = cache.param;
    let Some((mut ct0, pt0)) = factor_conic_term(
        p,
        param,
        &raw_terms[0].0,
        &raw_terms[0].1,
        domain_bound,
        left,
    )?
    else {
        return Ok(None);
    };
    let Some((mut ct1, pt1)) = factor_conic_term(
        p,
        param,
        &raw_terms[1].0,
        &raw_terms[1].1,
        domain_bound,
        left,
    )?
    else {
        return Ok(None);
    };
    let Some((mut ct2, pt2)) = factor_conic_term(
        p,
        param,
        &raw_terms[2].0,
        &raw_terms[2].1,
        domain_bound,
        left,
    )?
    else {
        return Ok(None);
    };
    let mut parsed = [pt0, pt1, pt2];
    let cts = [&mut ct0, &mut ct1, &mut ct2];
    // Deduce any single remaining factor forced >= 0 by the shared sign of the other two terms!
    for k in 0..3 {
        let missing: Vec<usize> = (0..parsed[k].factors.len())
            .filter(|idx| !parsed[k].positive_indices.contains(idx))
            .collect();
        if missing.len() != 1 {
            continue;
        }
        let fp = missing[0];
        let i = (k + 1) % 3;
        let j = (k + 2) % 3;
        let neg_ci = uni_scale(&parsed[i].coeff_poly, &Int::from(-1));
        let neg_cj = uni_scale(&parsed[j].coeff_poly, &Int::from(-1));
        let both_ge =
            factor_is_nonneg_on_domain(p, param, &parsed[i].coeff_poly, domain_bound, false, left)?
                && factor_is_nonneg_on_domain(
                    p,
                    param,
                    &parsed[j].coeff_poly,
                    domain_bound,
                    false,
                    left,
                )?;
        let both_le = factor_is_nonneg_on_domain(p, param, &neg_ci, domain_bound, false, left)?
            && factor_is_nonneg_on_domain(p, param, &neg_cj, domain_bound, false, left)?;
        if !both_ge && !both_le {
            continue;
        }
        // Flip factor `fp` and `content` if needed so `factors[fp] >= 0` is forced!
        let need_neg_content = both_ge;
        if (need_neg_content && parsed[k].content.is_positive())
            || (!need_neg_content && parsed[k].content.is_negative())
        {
            for c in &mut parsed[k].factors[fp] {
                *c = -&*c;
            }
            parsed[k].content = -&parsed[k].content;
            cts[k].content = parsed[k].content.to_string();
            cts[k].factors[fp] = parsed[k].factors[fp]
                .iter()
                .map(ToString::to_string)
                .collect();
        }
        parsed[k].positive_indices.push(fp);
        parsed[k].positive_indices.sort_unstable();
        parsed[k].forced_positive = Some(fp);
        cts[k].positive_indices = parsed[k].positive_indices.clone();
        cts[k].forced_positive = Some(fp);
    }
    let recs = build_conic_reciprocity(p, param, &parsed, domain_bound, left)?;
    if recs.is_empty() {
        return Ok(None);
    }
    let mut base_odd = 1u64;
    let mut any_mod8 = false;
    let mut bad_primes = BTreeSet::new();
    for rec in &recs {
        any_mod8 |= rec.need_mod8;
        for &bp in &rec.bad_odd {
            bad_primes.insert(bp);
        }
    }
    for &bp in &bad_primes {
        if let Some(m) = base_odd.checked_mul(bp) {
            if m <= 256 {
                base_odd = m;
            }
        }
    }
    let mut moduli = Vec::new();
    let pow2s: &[u64] = if any_mod8 {
        &[8, 16, 32, 64]
    } else {
        &[4, 8, 16, 32, 64]
    };
    for &p2 in pow2s {
        if let Some(m) = p2.checked_mul(base_odd) {
            if m <= MAX_MODULUS {
                moduli.push(m);
            }
        }
        for &bp in &bad_primes {
            if bp <= 7 {
                if let Some(m) = p2.checked_mul(base_odd).and_then(|v| v.checked_mul(bp)) {
                    if m <= MAX_MODULUS {
                        moduli.push(m);
                    }
                }
            }
        }
    }
    for extra in [3u64, 5, 7] {
        if base_odd % extra != 0 {
            for &p2 in &[4u64, 8, 16] {
                if let Some(m) = p2.checked_mul(base_odd).and_then(|v| v.checked_mul(extra)) {
                    if m <= MAX_MODULUS {
                        moduli.push(m);
                    }
                }
            }
        }
    }
    moduli.sort_unstable();
    moduli.dedup();
    for modulus in moduli {
        if verify_conic_obstruction(cache, &scale, &parsed, &recs, domain_bound, modulus, left)? {
            // Directly verify the algebraic conic identity without re-running the residue loop.
            let f_poly = terms_to_poly(cache.int_row).ok_or(LIMIT)?;
            let scale_poly = uni_to_poly(&scale, param).ok_or(LIMIT)?;
            let lhs = poly_mul(&scale_poly, &f_poly, left)?;
            let mut rhs = Poly::default();
            for pt in &parsed {
                let cp = uni_to_poly(&pt.coeff_poly, param).ok_or(LIMIT)?;
                let sq2 = poly_mul(&pt.square, &pt.square, left)?;
                let term_p = poly_mul(&cp, &sq2, left)?;
                rhs = poly_add_scaled(&rhs, &term_p, &Q::one());
            }
            if lhs != rhs {
                return Ok(None);
            }
            let proof = DiophantineProof::Jacobi {
                row: row_idx,
                param,
                modulus,
                scale: scale.iter().map(ToString::to_string).collect(),
                terms: [ct0, ct1, ct2],
                domain_bound,
            };
            return Ok(Some(proof));
        }
    }
    Ok(None)
}

fn extract_uni_coeff(terms: &Terms, param: usize, pred: impl Fn(&[usize]) -> bool) -> Vec<Int> {
    let mut out = vec![Int::zero()];
    for (m, c) in terms {
        if pred(m) {
            let d = m[param];
            if out.len() <= d {
                out.resize(d + 1, Int::zero());
            }
            out[d] += c;
        }
    }
    uni_trim(&mut out);
    out
}

fn find_domain_bound(
    int_row: &Terms,
    n: usize,
    param: usize,
    left: &mut usize,
) -> Result<Option<(i64, bool)>> {
    // Exact real-root discriminant bound for binary curves (handles arbitrary offset,
    // e.g. `y^2 = x^3 - 1000` where real solutions require `x > 9`).
    if n == 2 {
        let u_var = 1 - param;
        let max_u = int_row.iter().map(|(m, _)| m[u_var]).max().unwrap_or(0);
        if max_u == 2 {
            let a = extract_uni_coeff(int_row, param, |m| m[u_var] == 2);
            let c_b = extract_uni_coeff(int_row, param, |m| m[u_var] == 1);
            let c = extract_uni_coeff(int_row, param, |m| m[u_var] == 0);
            let neg_disc = uni_sub(
                &uni_scale(&uni_mul(&a, &c), &Int::from(4)),
                &uni_mul(&c_b, &c_b),
            );
            if neg_disc.len() >= 2 {
                if let Ok(mut roots) = super::input::real::roots(&neg_disc, left) {
                    if !roots.is_empty() {
                        let first_r = &mut roots[0];
                        for _ in 0..32 {
                            if &first_r.upper - &first_r.lower <= Q::one() {
                                break;
                            }
                            if first_r.refine(left).is_err() {
                                break;
                            }
                        }
                        if let Some(lo) = first_r.lower.floor().to_integer().to_i64() {
                            for b in [lo.saturating_add(1), lo, lo.saturating_sub(1)] {
                                if verify_domain_bound(int_row, n, param, b, true, left)? {
                                    return Ok(Some((b, true)));
                                }
                            }
                        }
                        let last_idx = roots.len() - 1;
                        let last_r = &mut roots[last_idx];
                        for _ in 0..32 {
                            if &last_r.upper - &last_r.lower <= Q::one() {
                                break;
                            }
                            if last_r.refine(left).is_err() {
                                break;
                            }
                        }
                        if let Some(hi) = last_r.upper.ceil().to_integer().to_i64() {
                            for b in [hi.saturating_sub(1), hi, hi.saturating_add(1)] {
                                if verify_domain_bound(int_row, n, param, b, false, left)? {
                                    return Ok(Some((b, false)));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for gt in [true, false] {
        let range: Vec<i64> = if gt {
            (-3..=3).rev().collect()
        } else {
            (-3..=3).collect()
        };
        for b in range {
            if verify_domain_bound(int_row, n, param, b, gt, left)? {
                return Ok(Some((b, gt)));
            }
        }
    }
    Ok(None)
}

fn solve_jacobi(
    p: &Problem,
    int_rows: &[Terms],
    left: &mut usize,
) -> Result<Option<DiophantineProof>> {
    let n = p.vars.len();
    if !(2..=3).contains(&n) || n > WIDTH {
        return Ok(None);
    }
    let one_poly = Poly::constant(Q::one());
    let one_uni = vec![Int::one()];
    for (row_idx, int_row) in int_rows.iter().enumerate() {
        for param in 0..n {
            let mut cache = LocalCache::new(int_row, n, param);
            if n == 2 {
                let u_var = 1 - param;
                let max_u = int_row.iter().map(|(m, _)| m[u_var]).max().unwrap_or(0);
                if max_u != 2 {
                    continue;
                }
                let domain_bound = find_domain_bound(int_row, n, param, left)?;
                let a = extract_uni_coeff(int_row, param, |m| m[u_var] == 2);
                let b = extract_uni_coeff(int_row, param, |m| m[u_var] == 1);
                let c = extract_uni_coeff(int_row, param, |m| m[u_var] == 0);
                if uni_is_zero(&a) {
                    continue;
                }
                // scale*f = U^2 - R(t)
                let (scale, u_poly, r_t) = if b.iter().all(Integer::is_even) {
                    let b_half: Vec<Int> = b.iter().map(|x| x / Int::from(2)).collect();
                    let (Some(ap), Some(bp)) =
                        (uni_to_poly(&a, param), uni_to_poly(&b_half, param))
                    else {
                        continue;
                    };
                    let mut u_p = poly_mul(&ap, &Poly::unknown(u_var), left)?;
                    u_p = poly_add_scaled(&u_p, &bp, &Q::one());
                    let r = uni_sub(&uni_mul(&b_half, &b_half), &uni_mul(&a, &c));
                    (a.clone(), u_p, r)
                } else {
                    let two_a = uni_scale(&a, &Int::from(2));
                    let (Some(ap), Some(bp)) = (uni_to_poly(&two_a, param), uni_to_poly(&b, param))
                    else {
                        continue;
                    };
                    let mut u_p = poly_mul(&ap, &Poly::unknown(u_var), left)?;
                    u_p = poly_add_scaled(&u_p, &bp, &Q::one());
                    let r = uni_sub(
                        &uni_mul(&b, &b),
                        &uni_scale(&uni_mul(&a, &c), &Int::from(4)),
                    );
                    (uni_scale(&a, &Int::from(4)), u_p, r)
                };
                // Binary quadratics (`deg R(t) <= 2`) are handled by `solve_binary_quadratic`
                // and native integer search; reciprocity factor obstructions target
                // higher-degree curves (`deg R(t) >= 3`, e.g. Mordell cubics/quartics).
                if r_t.len() <= 3 {
                    continue;
                }
                // Try both `m = 1` (`U^2 + k = R(t) + k`) and `m = 2` (`2*U^2 + k = 2*R(t) + k`,
                // which turns `4*t^3 + ...` into `(2t)^3 + ...` with half-integer roots!).
                let mults: &[i64] = if r_t.last().is_some_and(|c| c.abs() == Int::from(4)) {
                    &[1, 2]
                } else {
                    &[1]
                };
                for &m in mults {
                    let m_int = Int::from(m);
                    let m_r = uni_scale(&r_t, &m_int);
                    let m_scale = uni_scale(&scale, &m_int);
                    let m_uni = vec![m_int.clone()];
                    let mut shift_set = BTreeSet::new();
                    for k in 1..=24i64 {
                        shift_set.insert(Int::from(k));
                        shift_set.insert(Int::from(-k));
                    }
                    for r in -5..=5i64 {
                        let k = -uni_eval_int(&m_r, &Int::from(r));
                        if !k.is_zero() && k.abs() <= Int::from(160) {
                            shift_set.insert(k);
                        }
                    }
                    if m == 2 && m_r.len() == 4 {
                        // Half-integer root `t = r / 2` -> `m_r(r/2)` is exact when `8 | lead(m_r)` and `2 | c2`!
                        for r in [-5i64, -3, -1, 1, 3, 5] {
                            let val_times_8 = &m_r[3] * Int::from(r * r * r)
                                + &m_r[2] * Int::from(2 * r * r)
                                + &m_r[1] * Int::from(4 * r)
                                + &m_r[0] * Int::from(8);
                            if (&val_times_8 % Int::from(8)).is_zero() {
                                let k = -(&val_times_8 / Int::from(8));
                                if !k.is_zero() && k.abs() <= Int::from(160) {
                                    shift_set.insert(k);
                                }
                            }
                        }
                    }
                    let mut shifts: Vec<Int> = shift_set.into_iter().collect();
                    shifts.sort_by(|x, y| x.abs().cmp(&y.abs()).then(y.cmp(x)));
                    for k in &shifts {
                        let d_poly = vec![k.clone()];
                        let neg_rhs = uni_scale(&uni_add(&m_r, &d_poly), &Int::from(-1));
                        if let Some(proof) = try_conic_candidate(
                            p,
                            &mut cache,
                            row_idx,
                            m_scale.clone(),
                            [
                                (m_uni.clone(), u_poly.clone()),
                                (d_poly, one_poly.clone()),
                                (neg_rhs, one_poly.clone()),
                            ],
                            domain_bound,
                            left,
                        )? {
                            return Ok(Some(proof));
                        }
                    }
                }
            } else {
                let others: Vec<usize> = (0..3).filter(|&i| i != param).collect();
                let mut checked_bound = false;
                let mut domain_bound = None;
                for &(u_var, v_var) in &[(others[0], others[1]), (others[1], others[0])] {
                    let max_uv = int_row
                        .iter()
                        .map(|(m, _)| m[u_var] + m[v_var])
                        .max()
                        .unwrap_or(0);
                    if max_uv != 2 {
                        continue;
                    }
                    if !checked_bound {
                        domain_bound = find_domain_bound(int_row, n, param, left)?;
                        checked_bound = true;
                    }
                    let a = extract_uni_coeff(int_row, param, |m| m[u_var] == 2 && m[v_var] == 0);
                    if uni_is_zero(&a) {
                        continue;
                    }
                    let b = extract_uni_coeff(int_row, param, |m| m[u_var] == 1 && m[v_var] == 1);
                    let c = extract_uni_coeff(int_row, param, |m| m[u_var] == 0 && m[v_var] == 2);
                    let d = extract_uni_coeff(int_row, param, |m| m[u_var] == 1 && m[v_var] == 0);
                    let e = extract_uni_coeff(int_row, param, |m| m[u_var] == 0 && m[v_var] == 1);
                    let g = extract_uni_coeff(int_row, param, |m| m[u_var] == 0 && m[v_var] == 0);

                    // Special clean diagonal case: b = d = e = 0 -> f = a(t)*u^2 + c(t)*v^2 + g(t)*1^2!
                    if uni_is_zero(&b) && uni_is_zero(&d) && uni_is_zero(&e) {
                        if let Some(proof) = try_conic_candidate(
                            p,
                            &mut cache,
                            row_idx,
                            one_uni.clone(),
                            [
                                (a.clone(), Poly::unknown(u_var)),
                                (c.clone(), Poly::unknown(v_var)),
                                (g.clone(), one_poly.clone()),
                            ],
                            domain_bound,
                            left,
                        )? {
                            return Ok(Some(proof));
                        }
                    }

                    // Complete square in `u_var`:
                    // scale1 * f = 1*U1^2 + a2*v^2 + b2*v + c2
                    let (scale1, u1_poly, a2, b2, c2) =
                        if b.iter().all(Integer::is_even) && d.iter().all(Integer::is_even) {
                            let bh: Vec<Int> = b.iter().map(|x| x / Int::from(2)).collect();
                            let dh: Vec<Int> = d.iter().map(|x| x / Int::from(2)).collect();
                            let (Some(ap), Some(bhp), Some(dhp)) = (
                                uni_to_poly(&a, param),
                                uni_to_poly(&bh, param),
                                uni_to_poly(&dh, param),
                            ) else {
                                continue;
                            };
                            let mut u1 = poly_mul(&ap, &Poly::unknown(u_var), left)?;
                            let bv = poly_mul(&bhp, &Poly::unknown(v_var), left)?;
                            u1 = poly_add_scaled(&u1, &bv, &Q::one());
                            u1 = poly_add_scaled(&u1, &dhp, &Q::one());
                            let a2 = uni_sub(&uni_mul(&a, &c), &uni_mul(&bh, &bh));
                            let b2 = uni_sub(
                                &uni_mul(&a, &e),
                                &uni_scale(&uni_mul(&bh, &dh), &Int::from(2)),
                            );
                            let c2 = uni_sub(&uni_mul(&a, &g), &uni_mul(&dh, &dh));
                            (a.clone(), u1, a2, b2, c2)
                        } else {
                            let two_a = uni_scale(&a, &Int::from(2));
                            let (Some(ap), Some(bp), Some(dp)) = (
                                uni_to_poly(&two_a, param),
                                uni_to_poly(&b, param),
                                uni_to_poly(&d, param),
                            ) else {
                                continue;
                            };
                            let mut u1 = poly_mul(&ap, &Poly::unknown(u_var), left)?;
                            let bv = poly_mul(&bp, &Poly::unknown(v_var), left)?;
                            u1 = poly_add_scaled(&u1, &bv, &Q::one());
                            u1 = poly_add_scaled(&u1, &dp, &Q::one());
                            let a2 = uni_sub(
                                &uni_scale(&uni_mul(&a, &c), &Int::from(4)),
                                &uni_mul(&b, &b),
                            );
                            let b2 = uni_sub(
                                &uni_scale(&uni_mul(&a, &e), &Int::from(4)),
                                &uni_scale(&uni_mul(&b, &d), &Int::from(2)),
                            );
                            let c2 = uni_sub(
                                &uni_scale(&uni_mul(&a, &g), &Int::from(4)),
                                &uni_mul(&d, &d),
                            );
                            (uni_scale(&a, &Int::from(4)), u1, a2, b2, c2)
                        };

                    if uni_is_zero(&b2) {
                        if let Some(proof) = try_conic_candidate(
                            p,
                            &mut cache,
                            row_idx,
                            scale1,
                            [
                                (one_uni.clone(), u1_poly),
                                (a2, Poly::unknown(v_var)),
                                (c2, one_poly.clone()),
                            ],
                            domain_bound,
                            left,
                        )? {
                            return Ok(Some(proof));
                        }
                    } else if !uni_is_zero(&a2) {
                        let (scale2, u2_poly, d2, v2_poly, c3) = if b2.iter().all(Integer::is_even)
                        {
                            let b2h: Vec<Int> = b2.iter().map(|x| x / Int::from(2)).collect();
                            let (Some(a2p), Some(b2hp)) =
                                (uni_to_poly(&a2, param), uni_to_poly(&b2h, param))
                            else {
                                continue;
                            };
                            let mut u2 = poly_mul(&a2p, &Poly::unknown(v_var), left)?;
                            u2 = poly_add_scaled(&u2, &b2hp, &Q::one());
                            let c3 = uni_sub(&uni_mul(&a2, &c2), &uni_mul(&b2h, &b2h));
                            (uni_mul(&scale1, &a2), u2, a2.clone(), u1_poly, c3)
                        } else {
                            let two_a2 = uni_scale(&a2, &Int::from(2));
                            let (Some(a2p), Some(b2p)) =
                                (uni_to_poly(&two_a2, param), uni_to_poly(&b2, param))
                            else {
                                continue;
                            };
                            let mut u2 = poly_mul(&a2p, &Poly::unknown(v_var), left)?;
                            u2 = poly_add_scaled(&u2, &b2p, &Q::one());
                            let c3 = uni_sub(
                                &uni_scale(&uni_mul(&a2, &c2), &Int::from(4)),
                                &uni_mul(&b2, &b2),
                            );
                            (
                                uni_scale(&uni_mul(&scale1, &a2), &Int::from(4)),
                                u2,
                                a2.clone(),
                                u1_poly.scaled(&Q::from_integer(Int::from(2))),
                                c3,
                            )
                        };
                        if let Some(proof) = try_conic_candidate(
                            p,
                            &mut cache,
                            row_idx,
                            scale2,
                            [
                                (one_uni.clone(), u2_poly),
                                (d2, v2_poly),
                                (c3, one_poly.clone()),
                            ],
                            domain_bound,
                            left,
                        )? {
                            return Ok(Some(proof));
                        }
                    }
                }
            }
        }
    }
    Ok(None)
}

// ============================================================================
// Verification, Lean Refusal, and Top-Level Discovery
// ============================================================================

impl DiophantineProof {
    pub(super) fn verify(&self, p: &Problem, answer: &Answer, left: &mut usize) -> Result<()> {
        if p.task != Goal::Impossible
            || *answer != Answer::Empty
            || p.space.is_some()
            || p.finite.is_some()
            || p.periodic.is_some()
            || p.quotient.is_some()
            || !all_whole(p)
        {
            return Err("invalid Diophantine proof target".into());
        }
        match self {
            DiophantineProof::PellPeriod {
                row,
                d,
                target,
                period,
                scale,
                x_lin,
                y_lin,
            } => {
                if p.vars.len() != 2 || *row >= p.rows.len() {
                    return Err("invalid Pell proof dimensions".into());
                }
                let d_z = parse_int(d)?;
                let target_z = parse_int(target)?;
                let scale_z = parse_int(scale)?;
                let xl = [
                    parse_int(&x_lin[0])?,
                    parse_int(&x_lin[1])?,
                    parse_int(&x_lin[2])?,
                ];
                let yl = [
                    parse_int(&y_lin[0])?,
                    parse_int(&y_lin[1])?,
                    parse_int(&y_lin[2])?,
                ];
                if target_z.is_zero() || &target_z * &target_z >= d_z {
                    return Err("Pell target out of Lagrange range".into());
                }
                let int_terms = row_int_terms(&p.rows[*row].0).ok_or("empty Pell row")?;
                if !check_pell_identity(&int_terms, &scale_z, &d_z, &target_z, &xl, &yl) {
                    return Err("invalid Pell polynomial identity".into());
                }
                let (cf_period, achievable) = pell_period_and_norms(&d_z, left)?;
                if cf_period != *period {
                    return Err("Pell continued-fraction period mismatch".into());
                }
                let sdivs = square_divisors(&target_z).ok_or(LIMIT)?;
                if sdivs
                    .iter()
                    .any(|s| achievable.contains(&(&target_z / (s * s))))
                {
                    return Err("Pell target norm is achievable".into());
                }
                Ok(())
            }
            DiophantineProof::Hensel {
                prime,
                power,
                homogeneous,
            } => {
                let int_rows: Vec<Terms> = p
                    .rows
                    .iter()
                    .filter_map(|(t, _)| row_int_terms(t))
                    .collect();
                if int_rows.is_empty() {
                    return Err("empty Hensel system".into());
                }
                if *homogeneous && !is_homogeneous_problem(p, &int_rows) {
                    return Err("invalid homogeneous Hensel claim".into());
                }
                if !check_hensel(&int_rows, p.vars.len(), *prime, *power, *homogeneous, left)? {
                    return Err("Hensel lifting did not rule out solutions".into());
                }
                Ok(())
            }
            DiophantineProof::Jacobi {
                row,
                param,
                modulus,
                scale,
                terms,
                domain_bound,
            } => {
                if *row >= p.rows.len() || *param >= p.vars.len() || p.vars.len() > WIDTH {
                    return Err("invalid Jacobi proof shape".into());
                }
                let scale_z = parse_int_vec(scale)?;
                let int_row = row_int_terms(&p.rows[*row].0).ok_or("empty Jacobi row")?;
                if let Some((b, gt)) = *domain_bound {
                    if !verify_domain_bound(&int_row, p.vars.len(), *param, b, gt, left)? {
                        return Err("invalid Jacobi domain bound".into());
                    }
                }
                let pt0 = parse_conic_term(p, &terms[0], *param, *domain_bound, left)?;
                let pt1 = parse_conic_term(p, &terms[1], *param, *domain_bound, left)?;
                let pt2 = parse_conic_term(p, &terms[2], *param, *domain_bound, left)?;
                let parsed = [pt0, pt1, pt2];
                if !verify_forced_positives(p, *param, &parsed, *domain_bound, left)? {
                    return Err("invalid forced positive conic factor".into());
                }

                // Verify exact polynomial identity: scale(t) * f_row == sum_k coeff_k(t) * S_k(x)^2.
                let f_poly = terms_to_poly(&int_row).ok_or(LIMIT)?;
                let scale_poly = uni_to_poly(&scale_z, *param).ok_or(LIMIT)?;
                let lhs = poly_mul(&scale_poly, &f_poly, left)?;
                let mut rhs = Poly::default();
                for pt in &parsed {
                    let cp = uni_to_poly(&pt.coeff_poly, *param).ok_or(LIMIT)?;
                    let sq2 = poly_mul(&pt.square, &pt.square, left)?;
                    let term_p = poly_mul(&cp, &sq2, left)?;
                    rhs = poly_add_scaled(&rhs, &term_p, &Q::one());
                }
                if lhs != rhs {
                    return Err("invalid Jacobi polynomial identity".into());
                }
                let recs = build_conic_reciprocity(p, *param, &parsed, *domain_bound, left)?;
                let mut cache = LocalCache::new(&int_row, p.vars.len(), *param);
                if !verify_conic_obstruction(
                    &mut cache,
                    &scale_z,
                    &parsed,
                    &recs,
                    *domain_bound,
                    *modulus,
                    left,
                )? {
                    return Err("Jacobi residue obstruction failed verification".into());
                }
                Ok(())
            }
        }
    }

    pub(super) fn lean(&self, _p: &Problem, _answer: &Answer, _left: &mut usize) -> Result<String> {
        match self {
            DiophantineProof::PellPeriod { .. } => {
                Err("a binary quadratic continued-fraction proof has no Lean export".into())
            }
            DiophantineProof::Hensel { .. } => {
                Err("a prime-power Hensel obstruction has no Lean export".into())
            }
            DiophantineProof::Jacobi { .. } => {
                Err("a quadratic-reciprocity obstruction has no Lean export".into())
            }
        }
    }
}

/// Attempt exact Diophantine discovery under `Rule::BinaryQuadratic` and
/// `Rule::LocalObstruction`.
pub(super) fn solve(p: &Problem, left: &mut usize) -> Result<Option<(Answer, Option<Projection>)>> {
    if p.task != Goal::Impossible
        || p.space.is_some()
        || p.finite.is_some()
        || p.periodic.is_some()
        || p.quotient.is_some()
        || p.rows.is_empty()
        || !all_whole(p)
    {
        return Ok(None);
    }
    if let Some(res) = solve_binary_quadratic(p, left)? {
        return Ok(Some(res));
    }
    let n = p.vars.len();
    if !(1..=4).contains(&n) {
        return Ok(None);
    }
    let int_rows: Vec<Terms> = p
        .rows
        .iter()
        .filter_map(|(t, _)| row_int_terms(t))
        .collect();
    if int_rows.is_empty()
        || int_rows
            .iter()
            .all(|r| r.iter().all(|(m, _)| m.iter().sum::<usize>() <= 1))
    {
        return Ok(None);
    }
    if !may(Rule::LocalObstruction) {
        return Ok(None);
    }
    // Projective prime-power Hensel lifting handles homogeneous systems whose
    // origin `(0, ..., 0)` is excluded (single-modulus inhomogeneous obstructions
    // belong to `Rule::Residues`, which also exports them to Lean).
    if is_homogeneous_problem(p, &int_rows) {
        if let Some(proof) = solve_hensel(p, &int_rows, left)? {
            return Ok(Some((
                Answer::Empty,
                Some(Projection {
                    diophantine: Some(Box::new(proof)),
                    ..Projection::default()
                }),
            )));
        }
    }
    if let Some(proof) = solve_jacobi(p, &int_rows, left)? {
        return Ok(Some((
            Answer::Empty,
            Some(Projection {
                diophantine: Some(Box::new(proof)),
                ..Projection::default()
            }),
        )));
    }
    Ok(None)
}
