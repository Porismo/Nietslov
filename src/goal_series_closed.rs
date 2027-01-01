//! Exact hypergeometric telescoping (Gosper's algorithm with Abramov /
//! Man–Wright factorization dispersion and triangular back-substitution) and
//! C-finite linear recurrence closed forms (`Rule::Telescoping`), with
//! independent algebraic replay and standalone Lean 4.37.1 inductive proof
//! export (including factorial sums and quadratic-extension recurrences).
//!
//! 1. **Hypergeometric Sums (`Sum EXPR for i=A..B`)**:
//!    Supports rational (`1/(i*(i+1))`, `1/((2*i-1)*(2*i+1))`), exponential-polynomial
//!    (`i^2 * 2^i`, `(i+1) * 3^i`), and factorial (`i * i!`, `i / (i+1)!`) summands
//!    of the form `(P(i) / Q(i)) * base^i * prod(i + s)! / prod(i + u)!`.
//!    Finds the exact Gosper antidifference `G(i)` with `G(i + 1) - G(i) = t(i)`,
//!    so `sum_{i=A}^B t(i) = G(B + 1) - G(A)`.
//! 2. **C-Finite Linear Recurrences (`Recurrence a(0)=..., a(1)=...; a(n)=...`)**:
//!    Factors the characteristic polynomial via `goal_factor::factor_univariate`,
//!    solves the exact confluent Vandermonde system over `Q` (supporting arbitrary
//!    mixtures of rational roots with multiplicities and quadratic irreducible
//!    factors over `Q(sqrt(d))` for both positive and negative squarefree `d`),
//!    verifies initial conditions and the recurrence identity algebraically, and
//!    exports standalone Lean 4.37.1 proofs for both rational and quadratic-extension
//!    recurrences.
use super::{
    factor::factor_univariate,
    rules::{may, Rule},
    Answer, Problem,
};
use crate::{linear, Int, Rational as Q, Result};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::fmt::Write;

const MAX_DEG: usize = 16;
const LIMIT: &str = "telescoping limit";

/// Structured closed-form antidifference `G(k) - offset` for a hypergeometric sum:
/// `G(k) = (num(k) / den(k)) * base^k * prod(k + s)! / prod(k + u)!`,
/// evaluated at `k = n + 1` so `sum_{i=start}^n t(i) = G(n + 1) - offset`.
#[derive(Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct ClosedForm {
    /// Ascending rational coefficients of numerator polynomial `num(k)`.
    pub num: Vec<String>,
    /// Ascending rational coefficients of denominator polynomial `den(k)`.
    pub den: Vec<String>,
    /// Exponential base `base` (rational string, `"1"` when absent).
    pub base: String,
    /// Numerator factorial shifts `[s, ...]` representing `prod (k + s)!`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fact_num: Vec<i64>,
    /// Denominator factorial shifts `[u, ...]` representing `prod (k + u)!`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fact_den: Vec<i64>,
    /// Exact constant offset `G(start)` subtracted so the empty sum is `0`.
    pub offset: String,
}

/// One term `(poly(n)) * root^n` of a C-finite recurrence closed form.
/// When `radicand == 1`, `root = r_rat` and `poly` has rational coeffs `p_0 + p_1*n + ...`.
/// When `radicand > 1` (squarefree), `root = r_rat + r_surd * sqrt(radicand)` and each
/// coefficient is `c_rat + c_surd * sqrt(radicand)`.
#[derive(Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct RecurrenceTerm {
    pub root_rat: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub root_surd: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub radicand: Option<String>,
    /// Ascending polynomial coefficients in `n`: `(rat, optional surd)`.
    pub coeffs: Vec<(String, Option<String>)>,
}

/// Parsed hypergeometric summand `t(i) = (num(i)/den(i)) * base^i * prod(i+s)! / prod(i+u)!`.
#[derive(Clone, Debug)]
pub(in crate::goal) struct HyperSum {
    pub index: char,
    pub start: Int,
    pub upper: String,
    pub num: Vec<Q>,
    pub den: Vec<Q>,
    pub base: Q,
    pub fact_num: Vec<i64>,
    pub fact_den: Vec<i64>,
}

/// Parsed C-finite linear recurrence `a(n) = sum_{k=1}^order coeffs[k-1] * a(n - k)`
/// with initial values `init[0..order]`, optional evaluation point `at`.
#[derive(Clone, Debug)]
pub(in crate::goal) struct Recurrence {
    pub seq_name: String,
    pub var_name: String,
    pub init: Vec<Q>,
    /// Recurrence coefficients `[c_1, c_2, ..., c_k]` for `a(n) = c_1*a(n-1) + ... + c_k*a(n-k)`.
    pub coeffs: Vec<Q>,
    pub at: Option<u64>,
}

// ============================================================================
// Exact Q[x] univariate polynomial helpers
// ============================================================================

fn q_trim(p: &mut Vec<Q>) {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
}

fn q_add(a: &[Q], b: &[Q]) -> Vec<Q> {
    let mut out = vec![Q::zero(); a.len().max(b.len())];
    for (o, x) in out.iter_mut().zip(a) {
        *o += x;
    }
    for (o, x) in out.iter_mut().zip(b) {
        *o += x;
    }
    q_trim(&mut out);
    out
}

fn q_sub(a: &[Q], b: &[Q]) -> Vec<Q> {
    let mut out = vec![Q::zero(); a.len().max(b.len())];
    for (o, x) in out.iter_mut().zip(a) {
        *o += x;
    }
    for (o, x) in out.iter_mut().zip(b) {
        *o -= x;
    }
    q_trim(&mut out);
    out
}

fn q_mul(a: &[Q], b: &[Q]) -> Vec<Q> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut out = vec![Q::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        if x.is_zero() {
            continue;
        }
        for (j, y) in b.iter().enumerate() {
            if !y.is_zero() {
                out[i + j] += x * y;
            }
        }
    }
    q_trim(&mut out);
    out
}

fn q_scale(a: &[Q], s: &Q) -> Vec<Q> {
    if s.is_zero() {
        return vec![];
    }
    let mut out: Vec<Q> = a.iter().map(|c| c * s).collect();
    q_trim(&mut out);
    out
}

fn q_eval(a: &[Q], x: &Q) -> Q {
    a.iter().rev().fold(Q::zero(), |acc, c| acc * x + c)
}

/// Compute `p(x + shift)` in `O(d^2)` via in-place Ruffini–Horner synthetic Taylor shift.
fn q_shift(p: &[Q], shift: &Q) -> Vec<Q> {
    if p.is_empty() || shift.is_zero() {
        return p.to_vec();
    }
    let mut out = p.to_vec();
    let n = out.len();
    for i in 0..n {
        for j in (i..n.saturating_sub(1)).rev() {
            let add = &out[j + 1] * shift;
            out[j] += add;
        }
    }
    q_trim(&mut out);
    out
}

/// Compute `p(x + shift)` over `Z[x]` in `O(d^2)` via in-place Ruffini–Horner Taylor shift.
fn int_poly_shift(p: &[Int], shift: &Int) -> Vec<Int> {
    if p.is_empty() || shift.is_zero() {
        return p.to_vec();
    }
    let mut out = p.to_vec();
    let n = out.len();
    for i in 0..n {
        for j in (i..n.saturating_sub(1)).rev() {
            let add = &out[j + 1] * shift;
            out[j] += add;
        }
    }
    while out.last().is_some_and(Zero::is_zero) {
        out.pop();
    }
    out
}

fn q_divmod(a: &[Q], b: &[Q]) -> Result<(Vec<Q>, Vec<Q>)> {
    let mut r = a.to_vec();
    q_trim(&mut r);
    let mut b = b.to_vec();
    q_trim(&mut b);
    if b.is_empty() {
        return Err("division by zero polynomial".into());
    }
    let db = b.len() - 1;
    let lead = b[db].clone();
    let mut quo = vec![];
    while r.len() > db {
        let dr = r.len() - 1;
        let coeff = r[dr].clone() / &lead;
        let sh = dr - db;
        if quo.len() <= sh {
            quo.resize(sh + 1, Q::zero());
        }
        quo[sh] += &coeff;
        for i in 0..=db {
            r[sh + i] -= &coeff * &b[i];
        }
        q_trim(&mut r);
    }
    q_trim(&mut quo);
    Ok((quo, r))
}

fn q_gcd_budget(a: &[Q], b: &[Q], left: &mut usize) -> Result<Vec<Q>> {
    let mut r0 = a.to_vec();
    let mut r1 = b.to_vec();
    q_trim(&mut r0);
    q_trim(&mut r1);
    if r0.is_empty() {
        if let Some(lead) = r1.last().cloned() {
            return Ok(q_scale(&r1, &(Q::one() / lead)));
        }
        return Ok(vec![]);
    }
    if r1.is_empty() {
        if let Some(lead) = r0.last().cloned() {
            return Ok(q_scale(&r0, &(Q::one() / lead)));
        }
        return Ok(vec![]);
    }
    let to_z = |p: &[Q]| -> Vec<Int> {
        let den = p.iter().fold(Int::one(), |acc, c| acc.lcm(c.denom()));
        p.iter().map(|c| (c * &den).to_integer()).collect()
    };
    let g = super::factor::gcd_univariate_ops(&to_z(&r0), &to_z(&r1), left)?;
    let mut out: Vec<Q> = g.into_iter().map(Q::from_integer).collect();
    if let Some(lead) = out.last().cloned() {
        out = q_scale(&out, &(Q::one() / lead));
    }
    Ok(out)
}

fn q_cancel_budget(num: &[Q], den: &[Q], left: &mut usize) -> Result<(Vec<Q>, Vec<Q>)> {
    let mut n = num.to_vec();
    let mut d = den.to_vec();
    q_trim(&mut n);
    q_trim(&mut d);
    if n.is_empty() {
        return Ok((vec![], vec![Q::one()]));
    }
    if d.is_empty() {
        return Err("zero denominator".into());
    }
    let g = q_gcd_budget(&n, &d, left)?;
    if g.len() > 1 {
        n = q_divmod(&n, &g)?.0;
        d = q_divmod(&d, &g)?.0;
    }
    // Normalize `d` to monic!
    if let Some(lead) = d.last().cloned() {
        let inv = Q::one() / lead;
        n = q_scale(&n, &inv);
        d = q_scale(&d, &inv);
    }
    Ok((n, d))
}

fn q_cancel(num: &[Q], den: &[Q]) -> Result<(Vec<Q>, Vec<Q>)> {
    let mut ops = 1usize << 20;
    q_cancel_budget(num, den, &mut ops)
}

/// Find all nonnegative integer shifts `h >= 0` such that `gcd(a(i), b(i + h))` is nonconstant.
///
/// Uses Abramov (1975) / Man–Wright (1994) factorization-based dispersion:
/// factor primitive `a_z` and `b_z` over `Z[i]`. For each irreducible pair `(f, g)` of equal
/// degree `d >= 1` and equal leading coefficient `f_d == g_d > 0`, `f(i) == g(i + h)` has the
/// unique rational candidate `h = (f_{d-1} - g_{d-1}) / (d * g_d)`, verified in `O(d^2)`.
fn gosper_shifts(a: &[Q], b: &[Q], left: &mut usize) -> Result<Vec<usize>> {
    if a.len() <= 1 || b.len() <= 1 {
        return Ok(vec![]);
    }
    let to_z = |p: &[Q]| -> Vec<Int> {
        let den = p.iter().fold(Int::one(), |acc, q| acc.lcm(q.denom()));
        p.iter().map(|q| (q * &den).to_integer()).collect()
    };
    let a_z = to_z(a);
    let b_z = to_z(b);
    let (_, a_facs) = factor_univariate(&a_z, left)?;
    let (_, b_facs) = factor_univariate(&b_z, left)?;
    let norm = |p: &[Int]| -> Vec<Int> {
        if p.last().is_some_and(Signed::is_negative) {
            p.iter().map(|c| -c).collect()
        } else {
            p.to_vec()
        }
    };
    let a_irreds: Vec<Vec<Int>> = a_facs.iter().map(|(f, _)| norm(f)).collect();
    let b_irreds: Vec<Vec<Int>> = b_facs.iter().map(|(g, _)| norm(g)).collect();
    let mut shifts = Vec::new();
    for f in &a_irreds {
        let d = f.len() - 1;
        if d == 0 {
            continue;
        }
        for g in &b_irreds {
            if g.len() != f.len() || f[d] != g[d] {
                continue;
            }
            let num = &f[d - 1] - &g[d - 1];
            let den = Int::from(d) * &g[d];
            if num.is_negative() || !(&num % &den).is_zero() {
                continue;
            }
            let h_int = &num / &den;
            let Some(h) = h_int.to_usize() else {
                continue;
            };
            if h > 128 {
                continue;
            }
            *left = left.checked_sub(1 + d * d).ok_or("budget exhausted")?;
            if int_poly_shift(g, &h_int) == *f {
                shifts.push(h);
            }
        }
    }
    shifts.sort_unstable();
    shifts.dedup();
    Ok(shifts)
}

// ============================================================================
// Parsing Hypergeometric Summands for `Sum EXPR for i=A..B`
// ============================================================================

#[derive(Clone, Debug)]
struct HyperVal {
    num: Vec<Q>,
    den: Vec<Q>,
    base: Q,
    fact_num: Vec<i64>,
    fact_den: Vec<i64>,
}

impl HyperVal {
    fn from_poly(p: Vec<Q>) -> Self {
        Self {
            num: p,
            den: vec![Q::one()],
            base: Q::one(),
            fact_num: vec![],
            fact_den: vec![],
        }
    }

    fn is_pure_rational(&self) -> bool {
        self.base.is_one() && self.fact_num.is_empty() && self.fact_den.is_empty()
    }

    fn add(&self, other: &Self) -> Result<Self> {
        if self.base != other.base
            || self.fact_num != other.fact_num
            || self.fact_den != other.fact_den
        {
            return Err("summand is not a single hypergeometric term".into());
        }
        let n = q_add(&q_mul(&self.num, &other.den), &q_mul(&other.num, &self.den));
        let d = q_mul(&self.den, &other.den);
        let (num, den) = q_cancel(&n, &d)?;
        Ok(Self {
            num,
            den,
            base: self.base.clone(),
            fact_num: self.fact_num.clone(),
            fact_den: self.fact_den.clone(),
        })
    }

    fn neg(&self) -> Self {
        Self {
            num: q_scale(&self.num, &-Q::one()),
            den: self.den.clone(),
            base: self.base.clone(),
            fact_num: self.fact_num.clone(),
            fact_den: self.fact_den.clone(),
        }
    }

    fn mul(&self, other: &Self) -> Result<Self> {
        let (num, den) = q_cancel(&q_mul(&self.num, &other.num), &q_mul(&self.den, &other.den))?;
        let mut fn_all = self.fact_num.clone();
        fn_all.extend(&other.fact_num);
        let mut fd_all = self.fact_den.clone();
        fd_all.extend(&other.fact_den);
        // Cancel identical shifts between `fn_all` and `fd_all`.
        let mut kept_num = Vec::new();
        for s in fn_all {
            if let Some(pos) = fd_all.iter().position(|&u| u == s) {
                fd_all.remove(pos);
            } else {
                kept_num.push(s);
            }
        }
        kept_num.sort_unstable();
        fd_all.sort_unstable();
        Ok(Self {
            num,
            den,
            base: &self.base * &other.base,
            fact_num: kept_num,
            fact_den: fd_all,
        })
    }

    fn div(&self, other: &Self) -> Result<Self> {
        if other.num.is_empty() || other.base.is_zero() {
            return Err("division by zero in summand".into());
        }
        let inv = Self {
            num: other.den.clone(),
            den: other.num.clone(),
            base: Q::one() / &other.base,
            fact_num: other.fact_den.clone(),
            fact_den: other.fact_num.clone(),
        };
        self.mul(&inv)
    }

    fn as_const_q(&self) -> Option<Q> {
        if !self.is_pure_rational() || self.den.len() != 1 {
            return None;
        }
        if self.num.is_empty() {
            return Some(Q::zero());
        }
        if self.num.len() == 1 {
            return Some(&self.num[0] / &self.den[0]);
        }
        None
    }

    /// Extract linear integer polynomial `a * i + b` if `self` is pure polynomial of degree <= 1.
    fn as_linear_int(&self) -> Option<(i64, i64)> {
        if !self.is_pure_rational() || self.den.len() != 1 || self.num.len() > 2 {
            return None;
        }
        let d0 = &self.den[0];
        let b_q = self.num.first().cloned().unwrap_or_else(Q::zero) / d0;
        let a_q = self.num.get(1).cloned().unwrap_or_else(Q::zero) / d0;
        if !a_q.is_integer() || !b_q.is_integer() {
            return None;
        }
        Some((a_q.to_integer().to_i64()?, b_q.to_integer().to_i64()?))
    }
}

struct HyperParser<'a> {
    s: &'a str,
    var: char,
    depth: usize,
}

impl<'a> HyperParser<'a> {
    fn trim(&mut self) {
        self.s = self.s.trim_start();
    }

    fn eat(&mut self, c: char) -> bool {
        self.trim();
        if let Some(rest) = self.s.strip_prefix(c) {
            self.s = rest;
            true
        } else {
            false
        }
    }

    fn parse_sum(&mut self) -> Result<HyperVal> {
        self.depth += 1;
        if self.depth > 32 {
            return Err(LIMIT.into());
        }
        let mut acc = self.parse_prod()?;
        loop {
            if self.eat('+') {
                acc = acc.add(&self.parse_prod()?)?;
            } else if self.eat('-') {
                acc = acc.add(&self.parse_prod()?.neg())?;
            } else {
                break;
            }
        }
        self.depth -= 1;
        Ok(acc)
    }

    fn parse_prod(&mut self) -> Result<HyperVal> {
        let mut acc = self.parse_unary()?;
        loop {
            if self.eat('*') {
                acc = acc.mul(&self.parse_unary()?)?;
            } else if self.eat('/') {
                acc = acc.div(&self.parse_unary()?)?;
            } else {
                break;
            }
        }
        Ok(acc)
    }

    fn parse_unary(&mut self) -> Result<HyperVal> {
        if self.eat('-') {
            Ok(self.parse_unary()?.neg())
        } else if self.eat('+') {
            self.parse_unary()
        } else {
            self.parse_power()
        }
    }

    fn parse_power(&mut self) -> Result<HyperVal> {
        let base = self.parse_postfix()?;
        if self.eat('^') {
            let exp = self.parse_unary()?;
            if let Some(kq) = exp.as_const_q() {
                if kq.is_integer() {
                    if let Some(k) = kq.to_integer().to_i64() {
                        if k.unsigned_abs() <= 12 {
                            let mut out = HyperVal::from_poly(vec![Q::one()]);
                            let step = if k >= 0 {
                                base
                            } else {
                                HyperVal::from_poly(vec![Q::one()]).div(&base)?
                            };
                            for _ in 0..k.unsigned_abs() {
                                out = out.mul(&step)?;
                            }
                            return Ok(out);
                        }
                    }
                }
            }
            // Exponential `c^(a*i + b)` with constant positive rational `c`!
            if let (Some(c), Some((a, b))) = (base.as_const_q(), exp.as_linear_int()) {
                if !c.is_zero() && a.unsigned_abs() <= 6 && b.unsigned_abs() <= 12 {
                    let c_pow_b = if b >= 0 {
                        c.pow(b as i32)
                    } else {
                        (Q::one() / &c).pow((-b) as i32)
                    };
                    let c_pow_a = if a >= 0 {
                        c.pow(a as i32)
                    } else {
                        (Q::one() / &c).pow((-a) as i32)
                    };
                    return Ok(HyperVal {
                        num: vec![c_pow_b],
                        den: vec![Q::one()],
                        base: c_pow_a,
                        fact_num: vec![],
                        fact_den: vec![],
                    });
                }
            }
            return Err("unsupported exponent in hypergeometric summand".into());
        }
        Ok(base)
    }

    fn parse_postfix(&mut self) -> Result<HyperVal> {
        let mut val = self.parse_atom()?;
        while self.eat('!') {
            let Some((a, b)) = val.as_linear_int() else {
                return Err("factorial requires linear index argument".into());
            };
            if a == 0 && (0..=20).contains(&b) {
                let mut f = Int::one();
                for k in 2..=(b as u64) {
                    f *= Int::from(k);
                }
                val = HyperVal::from_poly(vec![Q::from_integer(f)]);
            } else if a == 1 && b.unsigned_abs() <= 6 {
                val = HyperVal {
                    num: vec![Q::one()],
                    den: vec![Q::one()],
                    base: Q::one(),
                    fact_num: vec![b],
                    fact_den: vec![],
                };
            } else {
                return Err("unsupported factorial shift".into());
            }
        }
        Ok(val)
    }

    fn parse_atom(&mut self) -> Result<HyperVal> {
        self.trim();
        if self.eat('(') {
            let v = self.parse_sum()?;
            if !self.eat(')') {
                return Err("unclosed parenthesis in summand".into());
            }
            return Ok(v);
        }
        if let Some(rest) = self.s.strip_prefix("factorial") {
            let next_ok = rest.trim_start().starts_with('(');
            if next_ok {
                self.s = rest;
                self.eat('(');
                let arg = self.parse_sum()?;
                if !self.eat(')') {
                    return Err("unclosed factorial(".into());
                }
                let Some((a, b)) = arg.as_linear_int() else {
                    return Err("factorial requires linear index argument".into());
                };
                if a == 1 && b.unsigned_abs() <= 6 {
                    return Ok(HyperVal {
                        num: vec![Q::one()],
                        den: vec![Q::one()],
                        base: Q::one(),
                        fact_num: vec![b],
                        fact_den: vec![],
                    });
                }
                return Err("unsupported factorial shift".into());
            }
        }
        // Variable
        if let Some(ch) = self.s.chars().next() {
            if ch == self.var
                && !self.s[ch.len_utf8()..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                self.s = &self.s[ch.len_utf8()..];
                return Ok(HyperVal::from_poly(vec![Q::zero(), Q::one()]));
            }
        }
        // Integer literal
        let len = self.s.bytes().take_while(|b| b.is_ascii_digit()).count();
        if len > 0 {
            let num: Int = self.s[..len]
                .parse()
                .map_err(|_| "invalid integer in summand")?;
            self.s = &self.s[len..];
            return Ok(HyperVal::from_poly(vec![Q::from_integer(num)]));
        }
        Err("unexpected token in hypergeometric summand".into())
    }
}

/// Try parsing a non-polynomial `Sum EXPR for i=A..B` into `HyperSum`.
pub(in crate::goal) fn parse_hyper_sum(input: &str) -> Option<HyperSum> {
    let text = input.trim();
    let body = text.strip_prefix("Sum ")?;
    let (expr, interval) = body.rsplit_once(" for ")?;
    let (binding, upper_raw) = interval.split_once("..")?;
    let (var_raw, start_raw) = binding.split_once('=')?;
    let var_s = var_raw.trim();
    if var_s.len() != 1 || !var_s.as_bytes()[0].is_ascii_alphabetic() {
        return None;
    }
    let index = var_s.chars().next()?;
    let start_s = start_raw.trim();
    if start_s.is_empty() || start_s.len() > 24 || !start_s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let start: Int = start_s.parse().ok()?;
    let upper_s = upper_raw.trim();
    let numeric_upper =
        !upper_s.is_empty() && upper_s.len() <= 24 && upper_s.bytes().all(|b| b.is_ascii_digit());
    let symbolic_upper = upper_s.len() == 1
        && upper_s.as_bytes()[0].is_ascii_alphabetic()
        && upper_s.chars().next()? != index;
    if !numeric_upper && !symbolic_upper {
        return None;
    }
    let upper = upper_s.to_string();
    let mut parser = HyperParser {
        s: expr.trim(),
        var: index,
        depth: 0,
    };
    let hv = parser.parse_sum().ok()?;
    parser.trim();
    if !parser.s.is_empty() {
        return None;
    }
    // Only take over non-polynomial terms (polynomials stay with `goal_sum::Range`!).
    if hv.is_pure_rational() && hv.den.len() == 1 {
        return None;
    }
    if hv.num.is_empty() || hv.num.len() > MAX_DEG || hv.den.len() > MAX_DEG {
        return None;
    }
    Some(HyperSum {
        index,
        start,
        upper,
        num: hv.num,
        den: hv.den,
        base: hv.base,
        fact_num: hv.fact_num,
        fact_den: hv.fact_den,
    })
}

fn eval_factorial(k: i64) -> Result<Int> {
    if !(0..=128).contains(&k) {
        return Err(LIMIT.into());
    }
    let mut out = Int::one();
    for j in 2..=(k as u64) {
        out *= Int::from(j);
    }
    Ok(out)
}

fn eval_closed_at(cf: &ClosedForm, k: &Int) -> Result<Q> {
    let parse_poly = |vs: &[String]| -> Result<Vec<Q>> {
        vs.iter()
            .map(|s| {
                s.parse::<Q>()
                    .map_err(|_| "invalid rational in ClosedForm".to_string())
            })
            .collect()
    };
    let num = parse_poly(&cf.num)?;
    let den = parse_poly(&cf.den)?;
    let base: Q = cf.base.parse().map_err(|_| "invalid base")?;
    let kq = Q::from_integer(k.clone());
    let dv = q_eval(&den, &kq);
    if dv.is_zero() {
        return Err("antidifference denominator vanishes".into());
    }
    let mut val = q_eval(&num, &kq) / dv;
    if !base.is_one() {
        let ku = k.to_i32().ok_or(LIMIT)?;
        if ku.unsigned_abs() > 10000 {
            return Err(LIMIT.into());
        }
        val *= if ku >= 0 {
            base.pow(ku)
        } else {
            (Q::one() / &base).pow(-ku)
        };
    }
    if !cf.fact_num.is_empty() || !cf.fact_den.is_empty() {
        let ki = k.to_i64().ok_or(LIMIT)?;
        for &s in &cf.fact_num {
            val *= Q::from_integer(eval_factorial(ki + s)?);
        }
        for &u in &cf.fact_den {
            val /= Q::from_integer(eval_factorial(ki + u)?);
        }
    }
    Ok(val)
}

fn format_q_poly(p: &[Q], var: &str) -> String {
    let mut parts = Vec::new();
    for (deg, c) in p.iter().enumerate().rev() {
        if c.is_zero() {
            continue;
        }
        let term = match deg {
            0 => format!("{c}"),
            1 if c.is_one() => var.to_string(),
            1 if *c == -Q::one() => format!("-{var}"),
            1 => format!("{c}*{var}"),
            _ if c.is_one() => format!("{var}^{deg}"),
            _ if *c == -Q::one() => format!("-{var}^{deg}"),
            _ => format!("{c}*{var}^{deg}"),
        };
        parts.push(term);
    }
    if parts.is_empty() {
        "0".into()
    } else {
        parts.join(" + ").replace(" + -", " - ")
    }
}

fn format_closed_formula(cf: &ClosedForm, upper_var: &str) -> Result<String> {
    let parse_poly = |vs: &[String]| -> Result<Vec<Q>> {
        vs.iter()
            .map(|s| s.parse::<Q>().map_err(|_| "invalid rational".to_string()))
            .collect()
    };
    let num = parse_poly(&cf.num)?;
    let den = parse_poly(&cf.den)?;
    let base: Q = cf.base.parse().map_err(|_| "invalid base")?;
    let offset: Q = cf.offset.parse().map_err(|_| "invalid offset")?;
    // Shift `k = upper + 1` so the formula is in terms of `upper_var`!
    let n_num = q_shift(&num, &Q::one());
    let n_den = q_shift(&den, &Q::one());
    // If pure rational with no base/factorials, combine `G(n+1) - offset` into one reduced fraction!
    if base.is_one() && cf.fact_num.is_empty() && cf.fact_den.is_empty() {
        let comb_n = q_sub(&n_num, &q_scale(&n_den, &offset));
        let (cn, cd) = q_cancel(&comb_n, &n_den)?;
        // Clear common denominators for readable output!
        let scale = cn
            .iter()
            .chain(&cd)
            .fold(Int::one(), |acc, q| acc.lcm(q.denom()));
        let sc = Q::from_integer(scale);
        let cn = q_scale(&cn, &sc);
        let cd = q_scale(&cd, &sc);
        let ns = format_q_poly(&cn, upper_var);
        if cd.len() == 1 && cd[0].is_one() {
            return Ok(ns);
        }
        let ds = format_q_poly(&cd, upper_var);
        return Ok(format!("({ns})/({ds})"));
    }
    let scale = n_num
        .iter()
        .chain(&n_den)
        .fold(Int::one(), |acc, q| acc.lcm(q.denom()));
    let sc = Q::from_integer(scale);
    let cn = q_scale(&n_num, &sc);
    let cd = q_scale(&n_den, &sc);
    let mut main = format!("({})", format_q_poly(&cn, upper_var));
    if !(cd.len() == 1 && cd[0].is_one()) {
        write!(main, "/({})", format_q_poly(&cd, upper_var)).unwrap();
    }
    if !base.is_one() {
        write!(main, "*({base})^({upper_var}+1)").unwrap();
    }
    for &s in &cf.fact_num {
        let sh = s + 1;
        if sh == 0 {
            write!(main, "*({upper_var})!").unwrap();
        } else if sh > 0 {
            write!(main, "*({upper_var}+{sh})!").unwrap();
        } else {
            write!(main, "*({upper_var}{sh})!").unwrap();
        }
    }
    for &u in &cf.fact_den {
        let sh = u + 1;
        if sh == 0 {
            write!(main, "/({upper_var})!").unwrap();
        } else if sh > 0 {
            write!(main, "/({upper_var}+{sh})!").unwrap();
        } else {
            write!(main, "/({upper_var}{sh})!").unwrap();
        }
    }
    if offset.is_zero() {
        Ok(main)
    } else if offset.is_positive() {
        Ok(format!("{main} - {offset}"))
    } else {
        Ok(format!("{main} + {}", -offset))
    }
}

impl HyperSum {
    /// Discover exact Gosper antidifference under `Rule::Telescoping`.
    pub(in crate::goal) fn discover(&self, left: &mut usize) -> Result<Answer> {
        if !may(Rule::Telescoping) {
            return Err("telescoping rule disabled".into());
        }
        // Check denominator doesn't vanish at `start`.
        let start_q = Q::from_integer(self.start.clone());
        if q_eval(&self.den, &start_q).is_zero() {
            return Err("summand denominator vanishes at start".into());
        }
        // 1. Term ratio `r(i) = t(i+1) / t(i) = p(i) / q(i)`.
        let mut p = q_scale(
            &q_mul(&q_shift(&self.num, &Q::one()), &self.den),
            &self.base,
        );
        let mut q = q_mul(&q_shift(&self.den, &Q::one()), &self.num);
        for &s in &self.fact_num {
            p = q_mul(&p, &[Q::from_integer(Int::from(s + 1)), Q::one()]);
        }
        for &u in &self.fact_den {
            q = q_mul(&q, &[Q::from_integer(Int::from(u + 1)), Q::one()]);
        }
        let (p, q) = q_cancel_budget(&p, &q, left)?;

        // 2. Gosper normal form `(a, b, c)` with `p/q = (a/b) * (c(i+1)/c(i))`.
        let mut a = p;
        let mut b = q;
        let mut c = vec![Q::one()];
        let shifts = gosper_shifts(&a, &b, left)?;
        for h in shifts {
            let hq = Q::from_integer(Int::from(h));
            loop {
                let g = q_gcd_budget(&a, &q_shift(&b, &hq), left)?;
                if g.len() <= 1 {
                    break;
                }
                a = q_divmod(&a, &g)?.0;
                b = q_divmod(&b, &q_shift(&g, &-&hq))?.0;
                for j in 1..=h {
                    let jq = Q::from_integer(Int::from(j));
                    c = q_mul(&c, &q_shift(&g, &-jq));
                }
            }
        }
        // 3. Degree bound `d` for `a(i) * f(i + 1) - b(i - 1) * f(i) = c(i)`.
        let b_prev = q_shift(&b, &-Q::one());
        let diff = q_sub(&a, &b_prev);
        let sum = q_add(&a, &b_prev);
        let deg = |v: &[Q]| -> i64 { v.len() as i64 - 1 };
        let deg_c = deg(&c);
        let deg_diff = deg(&diff);
        let deg_sum = deg(&sum);
        let d_bound: i64 = if deg_diff >= deg_sum {
            deg_c - deg_diff
        } else {
            let mut d = deg_c - deg_sum + 1;
            if deg_sum >= 1 {
                let du = deg_sum as usize;
                let lc_a = a.get(du).cloned().unwrap_or_else(Q::zero);
                let a_sub = a.get(du - 1).cloned().unwrap_or_else(Q::zero);
                let b_sub = b_prev.get(du - 1).cloned().unwrap_or_else(Q::zero);
                if !lc_a.is_zero() {
                    let k0 = -(a_sub - b_sub) / lc_a;
                    if k0.is_integer() && !k0.is_negative() {
                        if let Some(ki) = k0.to_integer().to_i64() {
                            d = d.max(ki);
                        }
                    }
                }
            }
            d
        };
        if d_bound < 0 || d_bound > MAX_DEG as i64 {
            return Err("no hypergeometric closed form".into());
        }
        let d = d_bound as usize;
        // 4. Solve linear system for `f(i) = sum_{k=0}^d f_k i^k`.
        //    Fast path: when the operator `L(i^k) = a(i)(i+1)^k - b(i-1)i^k` has strictly
        //    increasing leading degrees across `k = 0..=d`, the system is upper-triangular and
        //    solves in `O(d^2)` back-substitution without invoking dense linear algebra.
        let mut basis_polys = Vec::with_capacity(d + 1);
        let mut max_len = c.len();
        for k in 0..=d {
            let mut mon = vec![Q::zero(); k + 1];
            mon[k] = Q::one();
            let lhs = q_sub(&q_mul(&a, &q_shift(&mon, &Q::one())), &q_mul(&b_prev, &mon));
            max_len = max_len.max(lhs.len());
            basis_polys.push(lhs);
        }
        let strictly_triangular = basis_polys.iter().all(|v| !v.is_empty())
            && basis_polys.windows(2).all(|w| w[0].len() < w[1].len());
        let mut f = if strictly_triangular {
            *left = left
                .checked_sub(1 + (d + 1) * (d + 2) / 2)
                .ok_or("budget exhausted")?;
            let mut rem = c.clone();
            let mut sol = vec![Q::zero(); d + 1];
            for k in (0..=d).rev() {
                let top = basis_polys[k].len() - 1;
                if rem.len() > top + 1 {
                    return Err("no hypergeometric closed form".into());
                }
                if rem.len() == top + 1 {
                    let fk = &rem[top] / &basis_polys[k][top];
                    if !fk.is_zero() {
                        rem = q_sub(&rem, &q_scale(&basis_polys[k], &fk));
                        sol[k] = fk;
                    }
                }
            }
            if !rem.is_empty() {
                return Err("no hypergeometric closed form".into());
            }
            sol
        } else {
            *left = left
                .checked_sub(1 + (d + 1) * max_len)
                .ok_or("budget exhausted")?;
            let rows: Vec<Vec<Q>> = basis_polys
                .into_iter()
                .map(|mut v| {
                    v.resize(max_len, Q::zero());
                    v
                })
                .collect();
            let mut target = c.clone();
            target.resize(max_len, Q::zero());
            let mut fit = linear::factor(&rows, &[target])?;
            let Some(sol) = fit.queries.pop().flatten() else {
                return Err("no hypergeometric closed form".into());
            };
            sol
        };
        q_trim(&mut f);
        // 5. Reconstruct `G(i) = (b(i-1) * f(i) * num(i)) / (c(i) * den(i)) * base^i * fact_part(i)`.
        let (g_num, g_den) = q_cancel_budget(
            &q_mul(&q_mul(&b_prev, &f), &self.num),
            &q_mul(&c, &self.den),
            left,
        )?;
        let tmp_cf = ClosedForm {
            num: g_num.iter().map(ToString::to_string).collect(),
            den: g_den.iter().map(ToString::to_string).collect(),
            base: self.base.to_string(),
            fact_num: self.fact_num.clone(),
            fact_den: self.fact_den.clone(),
            offset: "0".into(),
        };
        let offset = eval_closed_at(&tmp_cf, &self.start)?;
        let cf = ClosedForm {
            offset: offset.to_string(),
            ..tmp_cf
        };
        let upper_var = if self.upper.bytes().all(|b| b.is_ascii_digit()) {
            "n"
        } else {
            &self.upper
        };
        let formula = format_closed_formula(&cf, upper_var)?;
        let value = if self.upper.bytes().all(|b| b.is_ascii_digit()) {
            let end: Int = self.upper.parse().map_err(|_| LIMIT)?;
            let v = if end < self.start {
                Q::zero()
            } else {
                eval_closed_at(&cf, &(&end + Int::one()))? - offset
            };
            Some(v.to_string())
        } else {
            None
        };
        let answer = Answer::ClosedSum {
            start: self.start.to_string(),
            upper: self.upper.clone(),
            formula,
            closed_form: cf,
            value,
        };
        if !self.verify(&answer)? {
            return Err("invalid hypergeometric antidifference".into());
        }
        Ok(answer)
    }

    /// Independent zero-search algebraic verification of `G(i + 1) - G(i) == t(i)`.
    pub(in crate::goal) fn verify(&self, answer: &Answer) -> Result<bool> {
        let Answer::ClosedSum {
            start,
            upper,
            closed_form: cf,
            value,
            ..
        } = answer
        else {
            return Ok(false);
        };
        if start != &self.start.to_string() || upper != &self.upper {
            return Ok(false);
        }
        let parse_poly = |vs: &[String]| -> Result<Vec<Q>> {
            if vs.len() > MAX_DEG * 2 {
                return Err(LIMIT.into());
            }
            vs.iter()
                .map(|s| s.parse::<Q>().map_err(|_| "invalid rational".to_string()))
                .collect()
        };
        let g_num = parse_poly(&cf.num)?;
        let g_den = parse_poly(&cf.den)?;
        let cf_base: Q = cf.base.parse().map_err(|_| "invalid base")?;
        let cf_offset: Q = cf.offset.parse().map_err(|_| "invalid offset")?;
        if cf_base != self.base || cf.fact_num != self.fact_num || cf.fact_den != self.fact_den {
            return Ok(false);
        }
        // Check `G(start) == offset`.
        if eval_closed_at(cf, &self.start)? != cf_offset {
            return Ok(false);
        }
        // Check algebraic identity `G(i + 1) - G(i) == t(i)` after factoring out `base^i * fact_part(i)`!
        // `G(i + 1) / (base^i * fact_part(i)) = (g_num(i+1) / g_den(i+1)) * base * prod(i+s+1) / prod(i+u+1)`
        let mut p1 = q_scale(&q_shift(&g_num, &Q::one()), &self.base);
        let mut q1 = q_shift(&g_den, &Q::one());
        for &s in &self.fact_num {
            p1 = q_mul(&p1, &[Q::from_integer(Int::from(s + 1)), Q::one()]);
        }
        for &u in &self.fact_den {
            q1 = q_mul(&q1, &[Q::from_integer(Int::from(u + 1)), Q::one()]);
        }
        // `diff = p1/q1 - g_num/g_den == num/den`
        let diff_n = q_sub(&q_mul(&p1, &g_den), &q_mul(&g_num, &q1));
        let diff_d = q_mul(&q1, &g_den);
        if q_mul(&diff_n, &self.den) != q_mul(&self.num, &diff_d) {
            return Ok(false);
        }
        // Check numeric value if `upper` is numeric.
        if self.upper.bytes().all(|b| b.is_ascii_digit()) {
            let end: Int = self.upper.parse().map_err(|_| LIMIT)?;
            let expected = if end < self.start {
                Q::zero()
            } else {
                eval_closed_at(cf, &(&end + Int::one()))? - cf_offset
            };
            if value.as_deref() != Some(&expected.to_string()) {
                return Ok(false);
            }
        } else if value.is_some() {
            return Ok(false);
        }
        Ok(true)
    }

    /// Export standalone Lean 4.37.1 inductive proof for rational, exponential-polynomial,
    /// and single-factorial hypergeometric sums.
    pub(in crate::goal) fn lean(&self, p: &Problem, answer: &Answer) -> Result<String> {
        let Answer::ClosedSum {
            closed_form: cf,
            value,
            ..
        } = answer
        else {
            return Err("hypergeometric sum has no Lean export".into());
        };
        let parse_poly = |vs: &[String]| -> Result<Vec<Q>> {
            vs.iter()
                .map(|s| s.parse::<Q>().map_err(|_| "invalid rational".to_string()))
                .collect()
        };
        let g_num = parse_poly(&cf.num)?;
        let g_den = parse_poly(&cf.den)?;
        let base: Q = cf.base.parse().map_err(|_| "invalid base")?;
        let offset: Q = cf.offset.parse().map_err(|_| "invalid offset")?;
        let render_rat_poly = |poly: &[Q], var: &str| -> String {
            let terms: Vec<String> = poly
                .iter()
                .enumerate()
                .filter(|(_, c)| !c.is_zero())
                .map(|(d, c)| match d {
                    0 => format!("({c} : Rat)"),
                    1 => format!("({c} : Rat) * {var}"),
                    _ => format!("({c} : Rat) * {var}^{d}"),
                })
                .collect();
            if terms.is_empty() {
                "(0 : Rat)".into()
            } else {
                terms.join(" + ")
            }
        };
        let start = &self.start;
        let end = &self.upper;
        // Case 1: Pure rational hypergeometric sum (`base == 1`, no factorials)!
        if base.is_one() && cf.fact_num.is_empty() && cf.fact_den.is_empty() {
            // Check denominator polynomials never vanish for `x >= start` (all roots < start).
            let start_q = Q::from_integer(start.clone());
            let mut den_pos_ok = true;
            for poly in [&self.den, &g_den] {
                let shifted = q_shift(poly, &start_q);
                // Sufficient positivity check: all coefficients have the same strict sign!
                let all_pos = shifted.iter().all(|c| !c.is_negative())
                    && shifted.first().is_some_and(Signed::is_positive);
                let all_neg = shifted.iter().all(|c| !c.is_positive())
                    && shifted.first().is_some_and(Signed::is_negative);
                if !all_pos && !all_neg {
                    den_pos_ok = false;
                }
            }
            if !den_pos_ok {
                return Err("rational sum with indefinite denominator has no Lean export".into());
            }
            let t_num = render_rat_poly(&self.num, "x");
            let t_den = render_rat_poly(&self.den, "x");
            let m_den_poly = q_shift(&g_den, &Q::one());
            let m_num = render_rat_poly(&q_shift(&g_num, &Q::one()), "x");
            let m_den = render_rat_poly(&m_den_poly, "x");
            let max_den_deg = self.den.len().max(m_den_poly.len()).saturating_sub(1);
            let mut pow_hints = String::new();
            let pow_helper = if max_den_deg >= 2 {
                for k in 2..=max_den_deg {
                    writeln!(pow_hints, "    have hp{k} := pow_nonneg (t : Rat) ht {k}").unwrap();
                }
                let x_cur = format!("(({start} : Rat) + (t : Rat))");
                let x_prev = format!("(({start} : Rat) + (t : Rat) - 1)");
                let x_next = format!("(({start} : Rat) + ((t + 1 : Nat) : Rat) - 1)");
                let d1 = render_rat_poly(&self.den, &x_cur);
                let d2 = render_rat_poly(&m_den_poly, &x_prev);
                let d3 = render_rat_poly(&m_den_poly, &x_next);
                writeln!(pow_hints, "    have hd1 : {d1} ≠ 0 := by grind").unwrap();
                writeln!(pow_hints, "    have hd2 : {d2} ≠ 0 := by grind").unwrap();
                writeln!(pow_hints, "    have hd3 : {d3} ≠ 0 := by grind").unwrap();
                "theorem pow_nonneg (x : Rat) (h : (0 : Rat) ≤ x) : ∀ k : Nat, (0 : Rat) ≤ x ^ k\n| 0 => by grind\n| k + 1 => by\n  rw [Lean.Grind.Semiring.pow_succ]\n  exact Rat.mul_nonneg (pow_nonneg x h k) h\n"
            } else {
                ""
            };
            let claim = if let Some(v) = value {
                p.theorem(
                    "",
                    &format!("total ({end} + 1 - start) = ({v} : Rat)"),
                    "by\n  rw [uniform]\n  decide +kernel",
                )
            } else {
                p.theorem(
                    " (n : Nat)",
                    "total (n + 1 - start) = if n < start then 0 else model (n : Rat)",
                    "uniform n",
                )
            };
            return Ok(format!(
                "import Std
set_option maxHeartbeats 8000000
def term (x : Rat) : Rat := ({t_num}) / ({t_den})
def start : Nat := {start}
def total : Nat → Rat
| 0 => 0
| t + 1 => total t + term ((start : Rat) + (t : Rat))
def model (x : Rat) : Rat := ({m_num}) / ({m_den}) - ({offset} : Rat)
theorem natCast_nonneg (t : Nat) : (0 : Rat) ≤ (t : Rat) := by
  induction t with
  | zero => decide
  | succ t ih => grind
{pow_helper}theorem identity (t : Nat) : total t = model ((start : Rat) + (t : Rat) - 1) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [total, ih]
    unfold model term start
    have ht := natCast_nonneg t
{pow_hints}    grind
theorem uniform (n : Nat) : total (n + 1 - start) = if n < start then 0 else model (n : Rat) := by
  split
  · rw [show n + 1 - start = 0 by omega, total]
  · rw [identity]
    have h : start + (n + 1 - start) = n + 1 := by omega
    have := congrArg (fun (t : Nat) => (t : Rat)) h
    congr 1
    grind
{claim}
#print axioms certified\n"
            ));
        }
        // Case 2: Exponential-polynomial sum (`den == 1`, `g_den` constant, no factorials)!
        if !base.is_one()
            && self.den.len() == 1
            && g_den.len() == 1
            && cf.fact_num.is_empty()
            && cf.fact_den.is_empty()
        {
            let t_poly =
                render_rat_poly(&q_scale(&self.num, &(Q::one() / &self.den[0])), "(k : Rat)");
            let m_poly = render_rat_poly(&q_scale(&g_num, &(Q::one() / &g_den[0])), "(k : Rat)");
            let claim = if let Some(v) = value {
                p.theorem(
                    "",
                    &format!("total ({end} + 1 - start) = ({v} : Rat)"),
                    "by\n  rw [uniform]\n  decide +kernel",
                )
            } else {
                p.theorem(
                    " (n : Nat)",
                    "total (n + 1 - start) = if n < start then 0 else model (n + 1)",
                    "uniform n",
                )
            };
            return Ok(format!(
                "import Std
set_option maxHeartbeats 8000000
def term (k : Nat) : Rat := ({t_poly}) * ({base} : Rat) ^ k
def start : Nat := {start}
def total : Nat → Rat
| 0 => 0
| t + 1 => total t + term (start + t)
def model (k : Nat) : Rat := ({m_poly}) * ({base} : Rat) ^ k - ({offset} : Rat)
theorem identity (t : Nat) : total t = model (start + t) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [total, ih]
    unfold model term
    have h1 : start + (t + 1) = (start + t) + 1 := by omega
    rw [h1]
    have hp : ({base} : Rat) ^ ((start + t) + 1) = ({base} : Rat) ^ (start + t) * ({base} : Rat) :=
      Lean.Grind.Semiring.pow_succ ({base} : Rat) (start + t)
    rw [hp]
    grind
theorem uniform (n : Nat) : total (n + 1 - start) = if n < start then 0 else model (n + 1) := by
  split
  · rw [show n + 1 - start = 0 by omega, total]
  · rw [identity]
    have h : start + (n + 1 - start) = n + 1 := by omega
    rw [h]
{claim}
#print axioms certified\n"
            ));
        }
        // Case 3: Single-factorial hypergeometric sum (numerator or denominator factorial,
        // optional exponential base, constant denominators, nonnegative shift)!
        if self.den.len() == 1 && g_den.len() == 1 && cf.fact_num.len() + cf.fact_den.len() == 1 {
            let is_num_fact = cf.fact_num.len() == 1;
            let shift = if is_num_fact {
                cf.fact_num[0]
            } else {
                cf.fact_den[0]
            };
            if shift >= 0 {
                let s = shift as u64;
                let t_poly =
                    render_rat_poly(&q_scale(&self.num, &(Q::one() / &self.den[0])), "(k : Rat)");
                let m_poly =
                    render_rat_poly(&q_scale(&g_num, &(Q::one() / &g_den[0])), "(k : Rat)");
                let base_mul = if base.is_one() {
                    String::new()
                } else {
                    format!(" * ({base} : Rat) ^ k")
                };
                let fact_arg = if s == 0 {
                    "k".to_string()
                } else {
                    format!("(k + {s})")
                };
                let fact_op = if is_num_fact { "*" } else { "/" };
                let pow_step = if base.is_one() {
                    String::new()
                } else {
                    format!(
                        "    have hp : ({base} : Rat) ^ ((start + t) + 1) = ({base} : Rat) ^ (start + t) * ({base} : Rat) :=\n      Lean.Grind.Semiring.pow_succ ({base} : Rat) (start + t)\n    rw [hp]\n"
                    )
                };
                let arg_k = if s == 0 {
                    "(start + t)".to_string()
                } else {
                    format!("((start + t) + {s})")
                };
                let arg_k1 = if s == 0 {
                    "((start + t) + 1)".to_string()
                } else {
                    format!("(((start + t) + 1) + {s})")
                };
                let shift_step = if s == 0 {
                    format!(
                        "    have hf : fact {arg_k1} = (({arg_k1} : Nat) : Rat) * fact {arg_k} := rfl\n    rw [hf]\n"
                    )
                } else {
                    format!(
                        "    have hfs : {arg_k1} = {arg_k} + 1 := by omega\n    rw [hfs]\n    have hf : fact ({arg_k} + 1) = (({arg_k} + 1 : Nat) : Rat) * fact {arg_k} := rfl\n    rw [hf]\n"
                    )
                };
                let pos_helpers = if is_num_fact {
                    ""
                } else {
                    "theorem natCast_nonneg (t : Nat) : (0 : Rat) ≤ (t : Rat) := by\n  induction t with\n  | zero => decide\n  | succ t ih => grind\ntheorem fact_pos (n : Nat) : (0 : Rat) < fact n := by\n  induction n with\n  | zero => decide\n  | succ n ih =>\n    rw [fact]\n    have h := natCast_nonneg n\n    have hp : (0 : Rat) < ((n + 1 : Nat) : Rat) := by grind\n    exact Rat.mul_pos hp ih\n"
                };
                let den_guards = if is_num_fact {
                    String::new()
                } else {
                    format!(
                        "    have hpos : (0 : Rat) < fact {arg_k} := fact_pos {arg_k}\n    have hnn := natCast_nonneg {arg_k}\n    have hne1 : (({arg_k} + 1 : Nat) : Rat) ≠ 0 := by grind\n    have hne2 : fact {arg_k} ≠ 0 := by grind\n"
                    )
                };
                let claim = if let Some(v) = value {
                    p.theorem(
                        "",
                        &format!("total ({end} + 1 - start) = ({v} : Rat)"),
                        "by\n  rw [uniform]\n  decide +kernel",
                    )
                } else {
                    p.theorem(
                        " (n : Nat)",
                        "total (n + 1 - start) = if n < start then 0 else model (n + 1)",
                        "uniform n",
                    )
                };
                return Ok(format!(
                    "import Std
set_option maxHeartbeats 8000000
def fact : Nat → Rat
| 0 => 1
| n + 1 => ((n + 1 : Nat) : Rat) * fact n
{pos_helpers}def term (k : Nat) : Rat := (({t_poly}){base_mul}) {fact_op} fact {fact_arg}
def start : Nat := {start}
def total : Nat → Rat
| 0 => 0
| t + 1 => total t + term (start + t)
def model (k : Nat) : Rat := (({m_poly}){base_mul}) {fact_op} fact {fact_arg} - ({offset} : Rat)
theorem identity (t : Nat) : total t = model (start + t) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [total, ih]
    unfold model term
    have h1 : start + (t + 1) = (start + t) + 1 := by omega
    rw [h1]
{pow_step}{shift_step}{den_guards}    grind
theorem uniform (n : Nat) : total (n + 1 - start) = if n < start then 0 else model (n + 1) := by
  split
  · rw [show n + 1 - start = 0 by omega, total]
  · rw [identity]
    have h : start + (n + 1 - start) = n + 1 := by omega
    rw [h]
{claim}
#print axioms certified\n"
                ));
            }
        }
        Err("this hypergeometric closed form has no Lean export".into())
    }
}

// ============================================================================
// C-Finite Linear Recurrences (`Recurrence a(0)=..., a(1)=...; a(n)=...`)
// ============================================================================

/// Parse `Recurrence a(0)=1, a(1)=3; a(n)=3*a(n-1)-2*a(n-2)` (optional `; at n=20`).
pub(in crate::goal) fn parse_recurrence(input: &str) -> Option<Recurrence> {
    let body = input.trim().strip_prefix("Recurrence ")?;
    let parts: Vec<&str> = body
        .split(';')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    if !(2..=3).contains(&parts.len()) {
        return None;
    }
    let at = if parts.len() == 3 {
        let rest = parts[2].strip_prefix("at ")?.trim();
        let (_, val_s) = rest.split_once('=')?;
        let n_val: u64 = val_s.trim().parse().ok()?;
        if n_val > 10000 {
            return None;
        }
        Some(n_val)
    } else {
        None
    };
    // Parse initial conditions `a(0)=v0, a(1)=v1, ...`
    let mut seq_name: Option<String> = None;
    let mut init_map: std::collections::BTreeMap<usize, Q> = std::collections::BTreeMap::new();
    for item in parts[0].split(',') {
        let (lhs, rhs) = item.trim().split_once('=')?;
        let lhs = lhs.trim();
        let open = lhs.find('(')?;
        let close = lhs.rfind(')')?;
        if close + 1 != lhs.len() {
            return None;
        }
        let name = lhs[..open].trim();
        if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return None;
        }
        match &seq_name {
            Some(prev) if prev != name => return None,
            None => seq_name = Some(name.to_string()),
            _ => {}
        }
        let idx: usize = lhs[open + 1..close].trim().parse().ok()?;
        let val: Q = rhs.trim().parse().ok()?;
        init_map.insert(idx, val);
    }
    let seq_name = seq_name?;
    let order = init_map.len();
    if !(1..=8).contains(&order) {
        return None;
    }
    let mut init = Vec::with_capacity(order);
    for i in 0..order {
        init.push(init_map.get(&i)?.clone());
    }
    // Parse recurrence equation `a(n) = c_1*a(n-1) + c_2*a(n-2) + ...`
    let (lhs, rhs) = parts[1].split_once('=')?;
    let lhs = lhs.trim();
    let var_name = lhs
        .strip_prefix(&format!("{seq_name}("))?
        .strip_suffix(')')?
        .trim()
        .to_string();
    if var_name.is_empty() || !var_name.chars().all(|c| c.is_ascii_alphabetic()) {
        return None;
    }
    let mut coeffs = vec![Q::zero(); order];
    // Split RHS on top-level `+` and `-`.
    let mut term_start = 0usize;
    let mut depth = 0i32;
    let mut raw_terms = Vec::new();
    let bytes = rhs.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b'+' | b'-' if depth == 0 && i > term_start => {
                let slice = rhs[term_start..i].trim();
                if !slice.is_empty() {
                    raw_terms.push(slice);
                    term_start = i;
                }
            }
            _ => {}
        }
    }
    let tail = rhs[term_start..].trim();
    if !tail.is_empty() {
        raw_terms.push(tail);
    }
    let prefix = format!("{seq_name}({var_name}-");
    for mut t in raw_terms {
        let mut sign = Q::one();
        while let Some(rest) = t.strip_prefix('+').or_else(|| t.strip_prefix('-')) {
            if t.starts_with('-') {
                sign = -sign;
            }
            t = rest.trim();
        }
        let (coeff_q, call) = if let Some((c_s, rest)) = t.split_once('*') {
            let c_trim = c_s.trim().trim_matches(|c| c == '(' || c == ')');
            (c_trim.parse::<Q>().ok()? * sign, rest.trim())
        } else {
            (sign, t)
        };
        let lag_s = call.strip_prefix(&prefix)?.strip_suffix(')')?.trim();
        let lag: usize = lag_s.parse().ok()?;
        if !(1..=order).contains(&lag) {
            return None;
        }
        coeffs[lag - 1] += coeff_q;
    }
    if coeffs[order - 1].is_zero() {
        return None;
    }
    Some(Recurrence {
        seq_name,
        var_name,
        init,
        coeffs,
        at,
    })
}

/// Exact arithmetic in `Q(sqrt(d))` (`d == 1` is plain `Q`, else `d > 1` squarefree).
#[derive(Clone, Debug, Eq, PartialEq)]
struct QuadQ {
    a: Q,
    b: Q,
    d: Int,
}

impl QuadQ {
    fn from_q(a: Q, d: Int) -> Self {
        Self { a, b: Q::zero(), d }
    }
    fn add(&self, o: &Self) -> Self {
        Self {
            a: &self.a + &o.a,
            b: &self.b + &o.b,
            d: self.d.clone(),
        }
    }
    fn mul(&self, o: &Self) -> Self {
        Self {
            a: &self.a * &o.a + &self.b * &o.b * Q::from_integer(self.d.clone()),
            b: &self.a * &o.b + &self.b * &o.a,
            d: self.d.clone(),
        }
    }
    fn pow(&self, mut e: u64) -> Self {
        let mut acc = Self::from_q(Q::one(), self.d.clone());
        let mut base = self.clone();
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(&base);
            }
            base = base.mul(&base);
            e >>= 1;
        }
        acc
    }
}

/// Factor a nonzero integer `n` into `(sq, sf)` with `n = sq^2 * sf`, `sq >= 1`,
/// and `sf` squarefree (preserving the sign of `n` so negative discriminants work in `Q(sqrt(d))`).
fn squarefree_signed(n: &Int) -> Option<(Int, Int)> {
    if n.is_zero() {
        return None;
    }
    let neg = n.is_negative();
    let v = n.abs().to_u64()?;
    let mut x = v;
    let mut sq = 1u64;
    let mut sf = 1u64;
    let mut p = 2u64;
    while p * p <= x {
        let mut e = 0u32;
        while x % p == 0 {
            x /= p;
            e += 1;
        }
        sq *= p.pow(e / 2);
        if e % 2 == 1 {
            sf *= p;
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if x > 1 {
        sf *= x;
    }
    let sf_int = if neg { -Int::from(sf) } else { Int::from(sf) };
    Some((Int::from(sq), sf_int))
}

fn format_recurrence_formula(terms: &[RecurrenceTerm], var: &str) -> String {
    let mut parts = Vec::new();
    for term in terms {
        let root_str = match (&term.root_surd, &term.radicand) {
            (Some(rs), Some(rad)) => format!("({} + ({rs})*sqrt({rad}))", term.root_rat),
            _ => term.root_rat.clone(),
        };
        let mut poly_parts = Vec::new();
        for (j, (cr, cs)) in term.coeffs.iter().enumerate() {
            let c_str = match (cs, &term.radicand) {
                (Some(cs), Some(rad)) => {
                    if cr == "0" {
                        format!("({cs})*sqrt({rad})")
                    } else {
                        format!("({cr} + ({cs})*sqrt({rad}))")
                    }
                }
                _ => {
                    if cr == "0" {
                        continue;
                    }
                    cr.clone()
                }
            };
            let mon = match j {
                0 => c_str,
                1 => format!("{c_str}*{var}"),
                _ => format!("{c_str}*{var}^{j}"),
            };
            poly_parts.push(mon);
        }
        if poly_parts.is_empty() {
            continue;
        }
        let coeff_block = if poly_parts.len() == 1 {
            poly_parts[0].clone()
        } else {
            format!("({})", poly_parts.join(" + "))
        };
        if root_str == "1" {
            parts.push(coeff_block);
        } else {
            parts.push(format!("{coeff_block}*({root_str})^{var}"));
        }
    }
    if parts.is_empty() {
        "0".into()
    } else {
        parts.join(" + ")
    }
}

impl Recurrence {
    fn char_poly_int(&self) -> Vec<Int> {
        let k = self.coeffs.len();
        let den = self
            .coeffs
            .iter()
            .fold(Int::one(), |acc, q| acc.lcm(q.denom()));
        let mut p = vec![Int::zero(); k + 1];
        p[k] = den.clone();
        for (j, c) in self.coeffs.iter().enumerate() {
            p[k - 1 - j] = -(c * &den).to_integer();
        }
        p
    }

    pub(in crate::goal) fn discover(&self, left: &mut usize) -> Result<Answer> {
        if !may(Rule::Telescoping) {
            return Err("telescoping rule disabled".into());
        }
        let k = self.coeffs.len();
        let char_z = self.char_poly_int();
        let (_, facs) = factor_univariate(&char_z, left)?;
        // Unified exact solver over `Q` or `Q(sqrt(d))` (single squarefree radicand `d != 0, 1`,
        // positive or negative) for arbitrary mixtures of rational roots and irreducible
        // quadratic factors with arbitrary multiplicities!
        if !facs.iter().all(|(f, _)| f.len() == 2 || f.len() == 3) {
            return Err("characteristic polynomial has unsupported irrational roots".into());
        }
        let mut rat_roots: Vec<(Q, usize)> = Vec::new();
        let mut quad_roots: Vec<(Q, Q, usize)> = Vec::new();
        let mut common_d: Option<Int> = None;
        for (f, mult) in &facs {
            if f.len() == 2 {
                let r = Q::new(-&f[0], f[1].clone());
                rat_roots.push((r, *mult));
            } else {
                let (c0, c1, c2) = (&f[0], &f[1], &f[2]);
                let disc = c1 * c1 - Int::from(4) * c2 * c0;
                let Some((sq, sf)) = squarefree_signed(&disc) else {
                    return Err("characteristic polynomial has unsupported irrational roots".into());
                };
                if sf.is_one() {
                    return Err("characteristic polynomial has unsupported irrational roots".into());
                }
                if let Some(prev) = &common_d {
                    if *prev != sf {
                        return Err(
                            "characteristic polynomial has multiple distinct quadratic fields"
                                .into(),
                        );
                    }
                } else {
                    common_d = Some(sf);
                }
                let two_c2 = Int::from(2) * c2;
                let r_rat = Q::new(-c1, two_c2.clone());
                let r_surd = Q::new(sq, two_c2);
                quad_roots.push((r_rat, r_surd, *mult));
            }
        }
        rat_roots.sort();
        quad_roots.sort();

        // Build `k` rational basis vectors evaluated at `n = 0..k`:
        // - rational root `r`, power `j`: `n^j * r^n`
        // - conjugate quadratic pair `r_± = u ± v*sqrt(d)` with conjugate coefficients
        //   `c_± = alpha ± beta*sqrt(d)`:
        //   `c_+ * n^j * r_+^n + c_- * n^j * r_-^n = 2*alpha*n^j*A_n + 2*beta*d*n^j*B_n`
        //   where `r_+^n = A_n + B_n*sqrt(d)`.
        let d_val = common_d.clone().unwrap_or_else(Int::one);
        let two = Q::from_integer(Int::from(2));
        let two_d = Q::from_integer(Int::from(2) * &d_val);
        let mut rows = Vec::with_capacity(k);
        for (r, mult) in &rat_roots {
            for j in 0..*mult {
                let mut row = Vec::with_capacity(k);
                for n in 0..k {
                    let nj = Q::from_integer(Int::from(n).pow(j as u32));
                    let rn = if n == 0 { Q::one() } else { r.pow(n as i32) };
                    row.push(nj * rn);
                }
                rows.push(row);
            }
        }
        for (r_rat, r_surd, mult) in &quad_roots {
            let r_plus = QuadQ {
                a: r_rat.clone(),
                b: r_surd.clone(),
                d: d_val.clone(),
            };
            let mut pows = Vec::with_capacity(k);
            let mut cur = QuadQ::from_q(Q::one(), d_val.clone());
            for _ in 0..k {
                pows.push(cur.clone());
                cur = cur.mul(&r_plus);
            }
            for j in 0..*mult {
                let mut row_alpha = Vec::with_capacity(k);
                let mut row_beta = Vec::with_capacity(k);
                for (n, pn) in pows.iter().enumerate() {
                    let nj = Q::from_integer(Int::from(n).pow(j as u32));
                    row_alpha.push(&two * &nj * &pn.a);
                    row_beta.push(&two_d * &nj * &pn.b);
                }
                rows.push(row_alpha);
                rows.push(row_beta);
            }
        }
        let mut fit = linear::factor(&rows, std::slice::from_ref(&self.init))?;
        let sol = fit
            .queries
            .pop()
            .flatten()
            .ok_or("singular recurrence Vandermonde system")?;
        let mut terms = Vec::new();
        let mut pos = 0;
        for (r, mult) in &rat_roots {
            let mut cs = Vec::with_capacity(*mult);
            for _ in 0..*mult {
                cs.push((sol[pos].to_string(), None));
                pos += 1;
            }
            if cs.iter().any(|(s, _)| s != "0") {
                terms.push(RecurrenceTerm {
                    root_rat: r.to_string(),
                    root_surd: None,
                    radicand: None,
                    coeffs: cs,
                });
            }
        }
        for (r_rat, r_surd, mult) in &quad_roots {
            let mut cs_plus = Vec::with_capacity(*mult);
            let mut cs_minus = Vec::with_capacity(*mult);
            let mut any_nz = false;
            for _ in 0..*mult {
                let alpha = &sol[pos];
                let beta = &sol[pos + 1];
                pos += 2;
                if !alpha.is_zero() || !beta.is_zero() {
                    any_nz = true;
                }
                cs_plus.push((alpha.to_string(), Some(beta.to_string())));
                cs_minus.push((alpha.to_string(), Some((-beta).to_string())));
            }
            if any_nz {
                let rad = d_val.to_string();
                terms.push(RecurrenceTerm {
                    root_rat: r_rat.to_string(),
                    root_surd: Some(r_surd.to_string()),
                    radicand: Some(rad.clone()),
                    coeffs: cs_plus,
                });
                terms.push(RecurrenceTerm {
                    root_rat: r_rat.to_string(),
                    root_surd: Some((-r_surd).to_string()),
                    radicand: Some(rad),
                    coeffs: cs_minus,
                });
            }
        }
        let formula = format_recurrence_formula(&terms, &self.var_name);
        let value = if let Some(n_at) = self.at {
            let mut total = QuadQ::from_q(Q::zero(), d_val.clone());
            for t in &terms {
                let rr: Q = t.root_rat.parse().unwrap();
                let rs: Q = t
                    .root_surd
                    .as_deref()
                    .map(|s| s.parse().unwrap())
                    .unwrap_or_else(Q::zero);
                let root = QuadQ {
                    a: rr,
                    b: rs,
                    d: d_val.clone(),
                };
                let rn = root.pow(n_at);
                let mut pv = QuadQ::from_q(Q::zero(), d_val.clone());
                for (j, (cr, cs)) in t.coeffs.iter().enumerate() {
                    let ca: Q = cr.parse().unwrap();
                    let cb: Q = cs
                        .as_deref()
                        .map(|s| s.parse().unwrap())
                        .unwrap_or_else(Q::zero);
                    let nj = Q::from_integer(Int::from(n_at).pow(j as u32));
                    let c_q = QuadQ {
                        a: ca * &nj,
                        b: cb * &nj,
                        d: d_val.clone(),
                    };
                    pv = pv.add(&c_q);
                }
                total = total.add(&pv.mul(&rn));
            }
            if !total.b.is_zero() {
                return Err("surd part failed to cancel".into());
            }
            Some(total.a.to_string())
        } else {
            None
        };
        let ans = Answer::ClosedSequence {
            name: self.seq_name.clone(),
            variable: self.var_name.clone(),
            terms,
            formula,
            value,
        };
        if !self.verify(&ans)? {
            return Err("invalid recurrence closed form".into());
        }
        Ok(ans)
    }

    /// Independent zero-search algebraic verification: checks every root satisfies the
    /// characteristic polynomial (with required multiplicity) and the formula matches `init[0..k]`!
    pub(in crate::goal) fn verify(&self, answer: &Answer) -> Result<bool> {
        let Answer::ClosedSequence {
            name,
            variable,
            terms,
            value,
            ..
        } = answer
        else {
            return Ok(false);
        };
        if name != &self.seq_name || variable != &self.var_name {
            return Ok(false);
        }
        let k = self.coeffs.len();
        let char_z = self.char_poly_int();
        let char_q: Vec<Q> = char_z.iter().map(|z| Q::from_integer(z.clone())).collect();
        // Verify each term's root satisfies the characteristic polynomial with required multiplicity.
        let mut common_d: Option<Int> = None;
        let mut parsed_terms: Vec<(QuadQ, Vec<QuadQ>)> = Vec::new();
        for t in terms {
            let rr: Q = t.root_rat.parse().map_err(|_| "invalid root")?;
            let d = match &t.radicand {
                Some(rs) => {
                    let z: Int = rs.parse().map_err(|_| "invalid radicand")?;
                    if z.is_zero() || z.is_one() {
                        return Ok(false);
                    }
                    if let Some(prev) = &common_d {
                        if *prev != z {
                            return Ok(false);
                        }
                    } else {
                        common_d = Some(z.clone());
                    }
                    z
                }
                None => Int::one(),
            };
            let rs = match &t.root_surd {
                Some(s) => s.parse::<Q>().map_err(|_| "invalid root surd")?,
                None => Q::zero(),
            };
            let root = QuadQ {
                a: rr,
                b: rs,
                d: d.clone(),
            };
            // Check `(x - root)^m` divides `char_q(x)`: derivatives `0..m` vanish at `root`!
            let m = t.coeffs.len();
            if m == 0 || m > k {
                return Ok(false);
            }
            let mut cur_poly = char_q.clone();
            for _ in 0..m {
                // Evaluate `cur_poly` at `root` in `Q(sqrt(d))`.
                let mut val = QuadQ::from_q(Q::zero(), d.clone());
                for c in cur_poly.iter().rev() {
                    val = val.mul(&root).add(&QuadQ::from_q(c.clone(), d.clone()));
                }
                if !val.a.is_zero() || !val.b.is_zero() {
                    return Ok(false);
                }
                // Differentiate `cur_poly`.
                cur_poly = cur_poly
                    .iter()
                    .enumerate()
                    .skip(1)
                    .map(|(idx, c)| c * Q::from_integer(Int::from(idx)))
                    .collect();
            }
            let mut cs = Vec::with_capacity(m);
            for (cr, cs_opt) in &t.coeffs {
                let ca: Q = cr.parse().map_err(|_| "invalid coeff")?;
                let cb = match cs_opt {
                    Some(s) => s.parse::<Q>().map_err(|_| "invalid surd coeff")?,
                    None => Q::zero(),
                };
                cs.push(QuadQ {
                    a: ca,
                    b: cb,
                    d: d.clone(),
                });
            }
            parsed_terms.push((root, cs));
        }
        let d_all = common_d.unwrap_or_else(Int::one);
        let eval_at = |n: u64| -> QuadQ {
            let mut acc = QuadQ::from_q(Q::zero(), d_all.clone());
            for (root, cs) in &parsed_terms {
                let mut r_lifted = root.clone();
                if r_lifted.d.is_one() && !d_all.is_one() {
                    r_lifted.d = d_all.clone();
                }
                let rn = r_lifted.pow(n);
                let mut pv = QuadQ::from_q(Q::zero(), d_all.clone());
                for (j, c) in cs.iter().enumerate() {
                    let mut c_lifted = c.clone();
                    if c_lifted.d.is_one() && !d_all.is_one() {
                        c_lifted.d = d_all.clone();
                    }
                    let nj =
                        QuadQ::from_q(Q::from_integer(Int::from(n).pow(j as u32)), d_all.clone());
                    pv = pv.add(&c_lifted.mul(&nj));
                }
                acc = acc.add(&pv.mul(&rn));
            }
            acc
        };
        // Check initial conditions `n = 0..k`!
        for (i, expected) in self.init.iter().enumerate() {
            let got = eval_at(i as u64);
            if got.a != *expected || !got.b.is_zero() {
                return Ok(false);
            }
        }
        // Check `at` value if requested.
        if let Some(n_at) = self.at {
            let got = eval_at(n_at);
            if !got.b.is_zero() || value.as_deref() != Some(&got.a.to_string()) {
                return Ok(false);
            }
        } else if value.is_some() {
            return Ok(false);
        }
        Ok(true)
    }

    /// Export standalone Lean 4.37.1 strong-induction proof for rational-root and
    /// single-radicand quadratic-extension recurrences (e.g. Fibonacci, mixed rational+quadratic,
    /// and negative-discriminant oscillatory recurrences)!
    pub(in crate::goal) fn lean(&self, p: &Problem, answer: &Answer) -> Result<String> {
        let Answer::ClosedSequence { terms, value, .. } = answer else {
            return Err("recurrence closed form has no Lean export".into());
        };
        let k = self.coeffs.len();
        if k > 4 {
            return Err("Lean table limit".into());
        }
        // Build `def seq : Nat → Rat`.
        let mut seq_cases = String::new();
        for (i, v) in self.init.iter().enumerate() {
            writeln!(seq_cases, "| {i} => ({v} : Rat)").unwrap();
        }
        let step_pat = format!("n + {k}");
        let mut rhs_terms = Vec::new();
        for (j, c) in self.coeffs.iter().enumerate() {
            if !c.is_zero() {
                let offset = k - 1 - j;
                let arg = if offset == 0 {
                    "n".to_string()
                } else {
                    format!("n + {offset}")
                };
                rhs_terms.push(format!("({c} : Rat) * seq ({arg})"));
            }
        }
        writeln!(seq_cases, "| {step_pat} => {}", rhs_terms.join(" + ")).unwrap();

        let radicand = terms.iter().find_map(|t| t.radicand.clone());
        if let Some(rad_str) = radicand {
            let d: Int = rad_str.parse().map_err(|_| "invalid radicand")?;
            let mut quad_terms = Vec::new();
            for t in terms {
                if let Some(r_s) = &t.radicand {
                    if r_s != &rad_str {
                        return Err(
                            "an irrational-root recurrence closed form has no Lean export".into(),
                        );
                    }
                }
                let rr: Q = t.root_rat.parse().map_err(|_| "invalid root")?;
                let rs: Q = t
                    .root_surd
                    .as_deref()
                    .map(|s| s.parse().map_err(|_| "invalid root surd".to_string()))
                    .transpose()?
                    .unwrap_or_else(Q::zero);
                let mut a_parts = Vec::new();
                let mut b_parts = Vec::new();
                for (j, (cr_s, cs_opt)) in t.coeffs.iter().enumerate() {
                    let ca: Q = cr_s.parse().map_err(|_| "invalid coeff")?;
                    let cb: Q = cs_opt
                        .as_deref()
                        .map(|s| s.parse().map_err(|_| "invalid surd coeff".to_string()))
                        .transpose()?
                        .unwrap_or_else(Q::zero);
                    let mono = |c: &Q| -> String {
                        match j {
                            0 => format!("({c} : Rat)"),
                            1 => format!("({c} : Rat) * (n : Rat)"),
                            _ => format!("({c} : Rat) * (n : Rat)^{j}"),
                        }
                    };
                    if !ca.is_zero() {
                        a_parts.push(mono(&ca));
                    }
                    if !cb.is_zero() {
                        b_parts.push(mono(&cb));
                    }
                }
                if a_parts.is_empty() && b_parts.is_empty() {
                    continue;
                }
                let a_str = if a_parts.is_empty() {
                    "(0 : Rat)".into()
                } else {
                    a_parts.join(" + ")
                };
                let b_str = if b_parts.is_empty() {
                    "(0 : Rat)".into()
                } else {
                    b_parts.join(" + ")
                };
                quad_terms.push(format!(
                    "qMul ⟨{a_str}, {b_str}⟩ (qPow ⟨({rr} : Rat), ({rs} : Rat)⟩ n)"
                ));
            }
            let closed_body = quad_terms
                .into_iter()
                .reduce(|acc, item| format!("qAdd ({acc}) ({item})"))
                .unwrap_or_else(|| "⟨0, 0⟩".into());
            let mut base_branches = String::new();
            for i in 0..k {
                writeln!(base_branches, "    | {i} => decide +kernel").unwrap();
            }
            let mut ih_lines = String::new();
            let mut proj_names = Vec::new();
            for j in 0..k {
                let offset = k - 1 - j;
                let arg = if offset == 0 {
                    "m".to_string()
                } else {
                    format!("m + {offset}")
                };
                writeln!(
                    ih_lines,
                    "      have ih{j} : (⟨seq ({arg}), 0⟩ : Quad) = closed ({arg}) := ih ({arg}) (by omega)"
                )
                .unwrap();
                writeln!(ih_lines, "      have h{j}a := congrArg Quad.a ih{j}").unwrap();
                writeln!(ih_lines, "      have h{j}b := congrArg Quad.b ih{j}").unwrap();
                proj_names.push(format!("h{j}a"));
                proj_names.push(format!("h{j}b"));
            }
            let proj_list = proj_names.join(" ");
            let claim = if let (Some(n_at), Some(v)) = (self.at, value) {
                p.theorem(
                    "",
                    &format!("seq {n_at} = ({v} : Rat)"),
                    &format!(
                        "by\n  have h : seq {n_at} = (closed {n_at}).a := congrArg Quad.a (identity {n_at})\n  rw [h]\n  decide +kernel"
                    ),
                )
            } else {
                p.theorem(
                    " (n : Nat)",
                    "seq n = (closed n).a",
                    "congrArg Quad.a (identity n)",
                )
            };
            return Ok(format!(
                "import Std
set_option maxHeartbeats 8000000
@[ext]
structure Quad where
  a : Rat
  b : Rat
deriving DecidableEq
def qAdd (x y : Quad) : Quad := ⟨x.a + y.a, x.b + y.b⟩
def qMul (x y : Quad) : Quad := ⟨x.a * y.a + ({d} : Rat) * x.b * y.b, x.a * y.b + x.b * y.a⟩
def qPow (r : Quad) : Nat → Quad
| 0 => ⟨1, 0⟩
| n + 1 => qMul (qPow r n) r
def seq : Nat → Rat
{seq_cases}
def closed (n : Nat) : Quad := {closed_body}
theorem identity (n : Nat) : (⟨seq n, 0⟩ : Quad) = closed n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
{base_branches}    | m + {k} =>
      unfold seq
{ih_lines}      simp only [closed, qAdd, qMul, qPow] at {proj_list} ⊢
      ext <;> simp only [] <;> grind
{claim}
#print axioms certified\n"
            ));
        }

        let mut closed_parts = Vec::new();
        for t in terms {
            let r: Q = t.root_rat.parse().map_err(|_| "invalid root")?;
            let mut poly_parts = Vec::new();
            for (j, (cs, _)) in t.coeffs.iter().enumerate() {
                let cq: Q = cs.parse().map_err(|_| "invalid coeff")?;
                if cq.is_zero() {
                    continue;
                }
                match j {
                    0 => poly_parts.push(format!("({cq} : Rat)")),
                    1 => poly_parts.push(format!("({cq} : Rat) * (n : Rat)")),
                    _ => poly_parts.push(format!("({cq} : Rat) * (n : Rat)^{j}")),
                }
            }
            if poly_parts.is_empty() {
                continue;
            }
            let p_str = poly_parts.join(" + ");
            closed_parts.push(format!("({p_str}) * ({r} : Rat) ^ n"));
        }
        let closed_body = if closed_parts.is_empty() {
            "(0 : Rat)".into()
        } else {
            closed_parts.join(" + ")
        };

        // Prove `seq n = closed n` by strong induction (using `Nat.strongRecOn` / helper `match` on `n`)!
        let mut base_branches = String::new();
        for i in 0..k {
            writeln!(base_branches, "    | {i} => decide +kernel").unwrap();
        }
        let mut ih_lines = String::new();
        for j in 0..k {
            let offset = k - 1 - j;
            let arg = if offset == 0 {
                "m".to_string()
            } else {
                format!("m + {offset}")
            };
            writeln!(
                ih_lines,
                "      have ih{j} : seq ({arg}) = closed ({arg}) := ih ({arg}) (by omega)"
            )
            .unwrap();
        }
        let ih_list = (0..k)
            .map(|j| format!("ih{j}"))
            .collect::<Vec<_>>()
            .join(", ");
        // Rewrite `r^(m + offset)` using `Lean.Grind.Semiring.pow_succ` step by step!
        let mut pow_lines = String::new();
        for (ti, t) in terms.iter().enumerate() {
            let r: Q = t.root_rat.parse().map_err(|_| "invalid root")?;
            for s in 1..=k {
                let prev = if s == 1 {
                    "m".to_string()
                } else {
                    format!("m + {}", s - 1)
                };
                writeln!(
                    pow_lines,
                    "      have hp{ti}_{s} : ({r} : Rat) ^ (m + {s}) = ({r} : Rat) ^ ({prev}) * ({r} : Rat) := Lean.Grind.Semiring.pow_succ ({r} : Rat) ({prev})"
                )
                .unwrap();
            }
        }
        let claim = if let (Some(n_at), Some(v)) = (self.at, value) {
            p.theorem(
                "",
                &format!("seq {n_at} = ({v} : Rat)"),
                &format!("by\n  rw [identity {n_at}]\n  decide +kernel"),
            )
        } else {
            p.theorem(" (n : Nat)", "seq n = closed n", "identity n")
        };
        Ok(format!(
            "import Std
set_option maxHeartbeats 8000000
def seq : Nat → Rat
{seq_cases}
def closed (n : Nat) : Rat := {closed_body}
theorem identity (n : Nat) : seq n = closed n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
{base_branches}    | m + {k} =>
      unfold seq
{ih_lines}      rw [{ih_list}]
      unfold closed
{pow_lines}      grind
{claim}
#print axioms certified\n"
        ))
    }
}
