//! Exact hypergeometric telescoping (Gosper's algorithm) and C-finite linear
//! recurrence closed forms (`Rule::Telescoping`), with independent algebraic
//! replay and standalone Lean 4.37.1 inductive proof export.
//!
//! 1. **Hypergeometric Sums (`Sum EXPR for i=A..B`)**:
//!    Supports rational (`1/(i*(i+1))`, `1/((2*i-1)*(2*i+1))`), exponential-polynomial
//!    (`i^2 * 2^i`, `(i+1) * 3^i`), and factorial (`i * i!`, `i / (i+1)!`) summands
//!    of the form `(P(i) / Q(i)) * base^i * prod(i + s)! / prod(i + u)!`.
//!    Finds the exact Gosper antidifference `G(i)` with `G(i + 1) - G(i) = t(i)`,
//!    so `sum_{i=A}^B t(i) = G(B + 1) - G(A)`.
//! 2. **C-Finite Linear Recurrences (`Recurrence a(0)=..., a(1)=...; a(n)=...`)**:
//!    Factors the characteristic polynomial via `goal_factor::factor_univariate`,
//!    solves the exact confluent Vandermonde system over `Q` (or `Q(sqrt(d))` for
//!    quadratic irreducible factors such as Fibonacci), verifies initial conditions
//!    and the recurrence identity algebraically, and exports Lean 4.37.1 proofs
//!    for rational-root recurrences.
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

/// Compute `p(x + shift)`.
fn q_shift(p: &[Q], shift: &Q) -> Vec<Q> {
    let mut out = vec![];
    let step = vec![shift.clone(), Q::one()];
    let mut pow = vec![Q::one()];
    for c in p {
        if !c.is_zero() {
            out = q_add(&out, &q_scale(&pow, c));
        }
        pow = q_mul(&pow, &step);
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

fn q_gcd(a: &[Q], b: &[Q]) -> Result<Vec<Q>> {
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
    let mut ops = 1usize << 26;
    let g = super::factor::gcd_univariate_ops(&to_z(&r0), &to_z(&r1), &mut ops)?;
    let mut out: Vec<Q> = g.into_iter().map(Q::from_integer).collect();
    if let Some(lead) = out.last().cloned() {
        out = q_scale(&out, &(Q::one() / lead));
    }
    Ok(out)
}

fn q_cancel(num: &[Q], den: &[Q]) -> Result<(Vec<Q>, Vec<Q>)> {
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
    let g = q_gcd(&n, &d)?;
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

/// Find all nonnegative integer roots `h >= 0` such that `gcd(a(i), b(i + h))` is nonconstant!
/// Uses exact integer factorization of `Res_i(a(i), b(i + h))` in `h` (or bounded exact search + resultant).
fn gosper_shifts(a: &[Q], b: &[Q], left: &mut usize) -> Result<Vec<usize>> {
    if a.len() <= 1 || b.len() <= 1 {
        return Ok(vec![]);
    }
    // Clear denominators to integer polynomials `a_z(i)` and `b_z(i)`.
    let to_z = |p: &[Q]| -> Vec<Int> {
        let den = p.iter().fold(Int::one(), |acc, q| acc.lcm(q.denom()));
        p.iter().map(|q| (q * &den).to_integer()).collect()
    };
    let a_z = to_z(a);
    let b_z = to_z(b);
    let m = a_z.len() - 1;
    let n = b_z.len() - 1;
    let sz = m + n;
    if sz > 20 {
        return Err(LIMIT.into());
    }
    // Build `b_z(i + h)` as a polynomial in `i` with `Q[h]` coefficients:
    // `b_z(i + h) = sum_k coeff_k(h) * i^k`.
    let mut b_shift = vec![vec![Q::zero(); n + 1]; n + 1];
    for (d, c) in b_z.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let cq = Q::from_integer(c.clone());
        for k in 0..=d {
            let bin = Q::from_integer(Int::from(num_integer::binomial(d as u64, k as u64)));
            b_shift[k][d - k] += &cq * bin;
        }
    }
    for row in &mut b_shift {
        q_trim(row);
    }
    // Interpolate `R(h) = Res_i(a_z(i), b_z(i + h))` at `deg_R + 1` points `h = 0..=m*n`,
    // which is blazing fast and 100% exact since `deg_h(R) <= m * n`!
    let deg_r = m * n;
    let det_at = |h_val: i64, left: &mut usize| -> Result<Q> {
        *left = left
            .checked_sub(1 + sz * sz / 4)
            .ok_or("budget exhausted")?;
        let hq = Q::from_integer(Int::from(h_val));
        let b_at: Vec<Q> = b_shift.iter().map(|ch| q_eval(ch, &hq)).collect();
        let mut mat = vec![vec![Q::zero(); sz]; sz];
        for i in 0..n {
            for (j, c) in a_z.iter().enumerate() {
                mat[i][i + m - j] = Q::from_integer(c.clone());
            }
        }
        for i in 0..m {
            for (j, c) in b_at.iter().enumerate() {
                mat[n + i][i + n - j] = c.clone();
            }
        }
        let mut det = Q::one();
        for col in 0..sz {
            let Some(piv) = (col..sz).find(|&r| !mat[r][col].is_zero()) else {
                return Ok(Q::zero());
            };
            if piv != col {
                mat.swap(col, piv);
                det = -det;
            }
            let diag = mat[col][col].clone();
            det *= &diag;
            for r in (col + 1)..sz {
                if !mat[r][col].is_zero() {
                    let fac = &mat[r][col] / &diag;
                    for c in col..sz {
                        let sub = &fac * &mat[col][c];
                        mat[r][c] -= sub;
                    }
                }
            }
        }
        Ok(det)
    };
    let mut pts = Vec::with_capacity(deg_r + 1);
    for h in 0..=(deg_r as i64) {
        pts.push((Q::from_integer(Int::from(h)), det_at(h, left)?));
    }
    // Lagrange interpolation of `R(h)` from `deg_r + 1` points!
    let mut r_poly = vec![];
    for (i, (xi, yi)) in pts.iter().enumerate() {
        if yi.is_zero() {
            continue;
        }
        let mut basis = vec![Q::one()];
        let mut denom = Q::one();
        for (j, (xj, _)) in pts.iter().enumerate() {
            if i == j {
                continue;
            }
            basis = q_mul(&basis, &[-xj.clone(), Q::one()]);
            denom *= xi - xj;
        }
        r_poly = q_add(&r_poly, &q_scale(&basis, &(yi / denom)));
    }
    q_trim(&mut r_poly);
    if r_poly.len() <= 1 {
        return Ok(vec![]);
    }
    let r_z = to_z(&r_poly);
    let (_, facs) = factor_univariate(&r_z, left)?;
    let mut shifts = Vec::new();
    for (fac, _) in facs {
        if fac.len() == 2 && !fac[1].is_zero() && (&fac[0] % &fac[1]).is_zero() {
            let root = -&fac[0] / &fac[1];
            if !root.is_negative() {
                if let Some(h) = root.to_usize() {
                    if h <= 64 {
                        shifts.push(h);
                    }
                }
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
        let (p, q) = q_cancel(&p, &q)?;

        // 2. Gosper normal form `(a, b, c)` with `p/q = (a/b) * (c(i+1)/c(i))`.
        let mut a = p;
        let mut b = q;
        let mut c = vec![Q::one()];
        let shifts = gosper_shifts(&a, &b, left)?;
        for h in shifts {
            let hq = Q::from_integer(Int::from(h));
            loop {
                let g = q_gcd(&a, &q_shift(&b, &hq))?;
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
        let mut basis_polys = Vec::with_capacity(d + 1);
        let mut max_len = c.len();
        for k in 0..=d {
            let mut mon = vec![Q::zero(); k + 1];
            mon[k] = Q::one();
            let lhs = q_sub(&q_mul(&a, &q_shift(&mon, &Q::one())), &q_mul(&b_prev, &mon));
            max_len = max_len.max(lhs.len());
            basis_polys.push(lhs);
        }
        *left = left
            .checked_sub(1 + (d + 1) * max_len)
            .ok_or("budget exhausted")?;
        // Each row of `linear::factor` is a basis vector; query is `c`.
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
        let Some(mut f) = fit.queries.pop().flatten() else {
            return Err("no hypergeometric closed form".into());
        };
        q_trim(&mut f);
        // 5. Reconstruct `G(i) = (b(i-1) * f(i) * num(i)) / (c(i) * den(i)) * base^i * fact_part(i)`.
        let (g_num, g_den) = q_cancel(
            &q_mul(&q_mul(&b_prev, &f), &self.num),
            &q_mul(&c, &self.den),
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
            let m_num = render_rat_poly(&q_shift(&g_num, &Q::one()), "x");
            let m_den = render_rat_poly(&q_shift(&g_den, &Q::one()), "x");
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
theorem identity (t : Nat) : total t = model ((start : Rat) + (t : Rat) - 1) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [total, ih]
    unfold model term start
    have ht := natCast_nonneg t
    grind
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
    if !(1..=6).contains(&order) {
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

fn squarefree_pos(n: &Int) -> Option<(Int, Int)> {
    // Returns `(s, sf)` with `n = s^2 * sf` and `sf` squarefree.
    let v = n.to_u64()?;
    if v == 0 {
        return None;
    }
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
    Some((Int::from(sq), Int::from(sf)))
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
        // Case A: All characteristic roots are rational!
        if facs.iter().all(|(f, _)| f.len() == 2) {
            let mut roots_mult: Vec<(Q, usize)> = Vec::new();
            for (f, mult) in &facs {
                let r = Q::new(-&f[0], f[1].clone());
                roots_mult.push((r, *mult));
            }
            roots_mult.sort();
            // Build `k` basis vectors `[n^j * r^n]` evaluated at `n = 0..k`.
            let mut rows = Vec::with_capacity(k);
            for (r, mult) in &roots_mult {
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
            let mut fit = linear::factor(&rows, std::slice::from_ref(&self.init))?;
            let sol = fit
                .queries
                .pop()
                .flatten()
                .ok_or("singular recurrence Vandermonde system")?;
            let mut terms = Vec::new();
            let mut pos = 0;
            for (r, mult) in &roots_mult {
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
            let formula = format_recurrence_formula(&terms, &self.var_name);
            let value = self.at.map(|n_at| {
                let mut total = Q::zero();
                for t in &terms {
                    let r: Q = t.root_rat.parse().unwrap();
                    let rn = if n_at == 0 {
                        Q::one()
                    } else {
                        r.pow(n_at as i32)
                    };
                    let mut pv = Q::zero();
                    for (j, (cs, _)) in t.coeffs.iter().enumerate() {
                        let cq: Q = cs.parse().unwrap();
                        pv += cq * Q::from_integer(Int::from(n_at).pow(j as u32));
                    }
                    total += pv * rn;
                }
                total.to_string()
            });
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
            return Ok(ans);
        }
        // Case B: Single irreducible quadratic factor (e.g. Fibonacci `r^2 - r - 1 = 0`)!
        if k == 2 && facs.len() == 1 && facs[0].0.len() == 3 && facs[0].1 == 1 {
            let f = &facs[0].0;
            let (c0, c1, c2) = (&f[0], &f[1], &f[2]);
            let disc = c1 * c1 - Int::from(4) * c2 * c0;
            if disc.is_positive() {
                if let Some((sq, sf)) = squarefree_pos(&disc) {
                    // Roots: `r_± = (-c1 ± sq * sqrt(sf)) / (2*c2)`
                    let two_c2 = Int::from(2) * c2;
                    let r_rat = Q::new(-c1, two_c2.clone());
                    let r_surd = Q::new(sq, two_c2);
                    // `a(0) = A + B`, `a(1) = A*(r_rat + r_surd*sqrt(sf)) + B*(r_rat - r_surd*sqrt(sf))`
                    // Write `A = u + v*sqrt(sf)`, `B = u - v*sqrt(sf)` ->
                    // `2*u = a(0)` => `u = a(0)/2`,
                    // `2*(u*r_rat + v*r_surd*sf) = a(1)` => `v = (a(1)/2 - u*r_rat) / (r_surd * sf)`!
                    let two = Q::from_integer(Int::from(2));
                    let u = &self.init[0] / &two;
                    let v = (&self.init[1] / &two - &u * &r_rat)
                        / (&r_surd * Q::from_integer(sf.clone()));
                    let terms = vec![
                        RecurrenceTerm {
                            root_rat: r_rat.to_string(),
                            root_surd: Some(r_surd.to_string()),
                            radicand: Some(sf.to_string()),
                            coeffs: vec![(u.to_string(), Some(v.to_string()))],
                        },
                        RecurrenceTerm {
                            root_rat: r_rat.to_string(),
                            root_surd: Some((-r_surd.clone()).to_string()),
                            radicand: Some(sf.to_string()),
                            coeffs: vec![(u.to_string(), Some((-v.clone()).to_string()))],
                        },
                    ];
                    let formula = format_recurrence_formula(&terms, &self.var_name);
                    let value = if let Some(n_at) = self.at {
                        let r_plus = QuadQ {
                            a: r_rat.clone(),
                            b: r_surd.clone(),
                            d: sf.clone(),
                        };
                        let r_minus = QuadQ {
                            a: r_rat,
                            b: -r_surd,
                            d: sf.clone(),
                        };
                        let c_plus = QuadQ {
                            a: u.clone(),
                            b: v.clone(),
                            d: sf.clone(),
                        };
                        let c_minus = QuadQ { a: u, b: -v, d: sf };
                        let val = c_plus
                            .mul(&r_plus.pow(n_at))
                            .add(&c_minus.mul(&r_minus.pow(n_at)));
                        if !val.b.is_zero() {
                            return Err("surd part failed to cancel".into());
                        }
                        Some(val.a.to_string())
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
                        return Err("invalid quadratic recurrence closed form".into());
                    }
                    return Ok(ans);
                }
            }
        }
        Err("characteristic polynomial has unsupported irrational roots".into())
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
                    if z <= Int::one() {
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

    /// Export standalone Lean 4.37.1 strong-induction proof for rational-root recurrences!
    pub(in crate::goal) fn lean(&self, p: &Problem, answer: &Answer) -> Result<String> {
        let Answer::ClosedSequence { terms, value, .. } = answer else {
            return Err("recurrence closed form has no Lean export".into());
        };
        if terms.iter().any(|t| t.radicand.is_some()) {
            return Err("an irrational-root recurrence closed form has no Lean export".into());
        }
        let k = self.coeffs.len();
        if k > 4 {
            return Err("Lean table limit".into());
        }
        // Build `def seq : Nat → Rat` and `def closed (n : Nat) : Rat`.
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
