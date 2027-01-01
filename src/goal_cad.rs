//! Exact 2D Collins / McCallum–Lazard Cylindrical Algebraic Decomposition (CAD)
//! for real quantifier elimination (`Rule::CellProjection`).
//!
//! Decides and optimizes 1-parameter quantified real polynomial problems
//! containing `forall x [where ...]: ...` and `exists x [where ...]: ...`:
//! - Exact Collins (1967) / Brown–Traub (1971) Subresultant PRS resultant,
//!   discriminant, and bivariate GCD over `Z[a][x]`.
//! - Primitive squarefree pairwise-coprime basis over `Z[a][x]` paired with
//!   McCallum (1988) / Lazard (1994) 2D reduced projection (`content_x`, `lc_x`,
//!   `disc_x`, pairwise `Res_x`), eliminating spurious non-leading coefficient
//!   cuts and handling repeated/shared bivariate factors soundly.
//! - Exact 1D `Cuts` fiber evaluation with cached irreducible minimal polynomial
//!   and fiber resultants at irrational algebraic critical parameter values.
//! - Independently verifiable `CadProof` replayed without search.
use super::{
    input::{
        critical::{Cuts, Rule as SignRule},
        real::{at, derivative, range, shared, sign, trim, without, Real},
    },
    rules::{may, Rule},
    Answer, BoundIdentity, Goal, Problem, Projection,
};
use crate::{
    questions::{primitive, Poly},
    Int, Rational as Q, Result,
};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, HashSet},
};

const MAX_DEG: usize = 12;
const MAX_PROJ: usize = 96;
const LIMIT: &str = "cell projection limit";

/// Bivariate integer polynomial `sum_j coeff[j](a) * x^j` where each `coeff[j]`
/// is an ascending univariate integer polynomial in the free parameter `a`.
pub(in crate::goal) type Poly2D = Vec<Poly>;

/// One quantified real clause `forall x [where assume]: require` or
/// `exists x [where assume]: require`.
#[derive(Clone, Debug)]
pub(in crate::goal) struct QuantifiedClause {
    pub universal: bool,
    pub assume: Vec<(Poly2D, SignRule)>,
    pub require: Vec<(Poly2D, SignRule)>,
}

/// Independently checkable 2D Collins CAD certificate packaged inside `Projection::cad`.
#[derive(Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct CadProof {
    /// Primitive squarefree projection polynomials in the parameter `a` (ascending integer coeffs).
    pub proj_polys: Vec<Vec<String>>,
    /// Exact admissibility verdict for each of the `2*K + 1` CAD cells
    /// `[I_0, {a_1}, I_1, ..., {a_K}, I_K]`.
    pub verdicts: Vec<bool>,
}

fn spend(left: &mut usize, amount: usize) -> Result<()> {
    *left = left.checked_sub(amount).ok_or("budget exhausted")?;
    Ok(())
}

// ============================================================================
// Exact Z[a] polynomial arithmetic and Bareiss fraction-free resultant
// ============================================================================

fn p_trim(p: &mut Poly) {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
}

fn p_sub(a: &[Int], b: &[Int]) -> Poly {
    let mut out = vec![Int::zero(); a.len().max(b.len())];
    for (o, x) in out.iter_mut().zip(a) {
        *o += x;
    }
    for (o, x) in out.iter_mut().zip(b) {
        *o -= x;
    }
    p_trim(&mut out);
    out
}

fn p_neg(a: &[Int]) -> Poly {
    a.iter().map(|c| -c).collect()
}

fn p_mul(a: &[Int], b: &[Int]) -> Poly {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut out = vec![Int::zero(); a.len() + b.len() - 1];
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
    p_trim(&mut out);
    out
}

/// Exact division in `Z[a]` (assumes `b` divides `a` exactly in `Z[a]`).
fn p_div_exact(a: &[Int], b: &[Int]) -> Result<Poly> {
    let mut r = a.to_vec();
    p_trim(&mut r);
    let mut b = b.to_vec();
    p_trim(&mut b);
    if b.is_empty() {
        return Err(LIMIT.into());
    }
    if r.is_empty() {
        return Ok(vec![]);
    }
    if r.len() < b.len() {
        return Err("inexact Bareiss polynomial division".into());
    }
    let db = b.len() - 1;
    let lead_b = b[db].clone();
    let mut q = vec![Int::zero(); r.len() - db];
    for i in (db..r.len()).rev() {
        if r[i].is_zero() {
            continue;
        }
        if !(&r[i] % &lead_b).is_zero() {
            return Err("inexact Bareiss polynomial division".into());
        }
        let coeff = &r[i] / &lead_b;
        let shift = i - db;
        q[shift] = coeff.clone();
        for j in 0..=db {
            r[shift + j] -= &coeff * &b[j];
        }
    }
    p_trim(&mut r);
    if !r.is_empty() {
        return Err("inexact Bareiss polynomial division".into());
    }
    p_trim(&mut q);
    Ok(q)
}

fn p2_trim(p: &mut Poly2D) {
    for c in p.iter_mut() {
        p_trim(c);
    }
    while p.last().is_some_and(Vec::is_empty) {
        p.pop();
    }
}

fn p2_deriv_x(p: &Poly2D) -> Poly2D {
    if p.len() <= 1 {
        return vec![];
    }
    let mut out: Poly2D = p
        .iter()
        .enumerate()
        .skip(1)
        .map(|(j, c)| c.iter().map(|v| v * Int::from(j)).collect())
        .collect();
    p2_trim(&mut out);
    out
}

/// Swap variables `(a, x) -> (x, a)` so `p(a, x)` becomes `sum_k coeff[k](x) * a^k`.
fn p2_transpose(p: &Poly2D) -> Poly2D {
    let max_a = p.iter().map(Vec::len).max().unwrap_or(0);
    let mut out = vec![vec![Int::zero(); p.len()]; max_a];
    for (jx, ca) in p.iter().enumerate() {
        for (ja, v) in ca.iter().enumerate() {
            out[ja][jx] = v.clone();
        }
    }
    p2_trim(&mut out);
    out
}

/// Exact binary power `a^exp` in `Z[a]`.
fn p_pow(a: &[Int], mut exp: usize) -> Poly {
    let mut out = vec![Int::one()];
    let mut base = a.to_vec();
    p_trim(&mut base);
    while exp > 0 {
        if exp & 1 == 1 {
            out = p_mul(&out, &base);
        }
        exp >>= 1;
        if exp > 0 {
            base = p_mul(&base, &base);
        }
    }
    p_trim(&mut out);
    out
}

/// Exact GCD in `Z[a]` with positive leading coefficient.
fn p_gcd(a: &[Int], b: &[Int], left: &mut usize) -> Result<Poly> {
    let mut a = a.to_vec();
    let mut b = b.to_vec();
    p_trim(&mut a);
    p_trim(&mut b);
    if a.is_empty() {
        if b.last().is_some_and(Signed::is_negative) {
            b = p_neg(&b);
        }
        return Ok(b);
    }
    if b.is_empty() {
        if a.last().is_some_and(Signed::is_negative) {
            a = p_neg(&a);
        }
        return Ok(a);
    }
    let ca = a.iter().fold(Int::zero(), |g, c| g.gcd(c));
    let cb = b.iter().fold(Int::zero(), |g, c| g.gcd(c));
    let c_gcd = ca.gcd(&cb);
    let mut g = if a.len() == 1 || b.len() == 1 {
        vec![c_gcd]
    } else {
        let mut s = shared(&a, &b, left)?;
        p_trim(&mut s);
        s = primitive(s);
        if s.last().is_some_and(Signed::is_negative) {
            s = p_neg(&s);
        }
        if !c_gcd.is_one() {
            for v in &mut s {
                *v *= &c_gcd;
            }
        }
        s
    };
    p_trim(&mut g);
    if g.last().is_some_and(Signed::is_negative) {
        g = p_neg(&g);
    }
    Ok(g)
}

/// Extract `(content_x(a), primitive_x(a, x))` over `Z[a][x]`.
/// `content_x` has positive leading coefficient in `a`, so `primitive_x` keeps the exact sign of `f`.
fn p2_primitive_x(f: &Poly2D, left: &mut usize) -> Result<(Poly, Poly2D)> {
    let mut f = f.clone();
    p2_trim(&mut f);
    if f.is_empty() {
        return Ok((vec![], vec![]));
    }
    let mut content: Poly = vec![];
    for c in &f {
        if c.is_empty() {
            continue;
        }
        content = if content.is_empty() {
            let mut u = c.clone();
            if u.last().is_some_and(Signed::is_negative) {
                u = p_neg(&u);
            }
            u
        } else {
            p_gcd(&content, c, left)?
        };
        if content.len() == 1 && content[0].is_one() {
            return Ok((content, f));
        }
    }
    if content.is_empty() {
        return Ok((vec![], vec![]));
    }
    let mut prim = Vec::with_capacity(f.len());
    for c in &f {
        if c.is_empty() {
            prim.push(vec![]);
        } else {
            prim.push(p_div_exact(c, &content)?);
        }
    }
    p2_trim(&mut prim);
    Ok((content, prim))
}

/// Canonical sign for zero-set basis polynomials in `Z[a][x]`: leading `x`-coefficient
/// has positive leading `a`-coefficient.
fn p2_canonical_sign(mut p: Poly2D) -> Poly2D {
    p2_trim(&mut p);
    if p.last()
        .and_then(|c| c.last())
        .is_some_and(Signed::is_negative)
    {
        for c in &mut p {
            *c = p_neg(c);
        }
    }
    p
}

/// Exact division `f / g` in `Z[a][x]` when `g` is primitive and divides `f` over `Q(a)[x]`.
fn p2_div_exact_x(f: &Poly2D, g: &Poly2D, left: &mut usize) -> Result<Poly2D> {
    let mut r = f.clone();
    let mut g = g.clone();
    p2_trim(&mut r);
    p2_trim(&mut g);
    if g.is_empty() {
        return Err(LIMIT.into());
    }
    if r.is_empty() {
        return Ok(vec![]);
    }
    if r.len() < g.len() {
        return Err("inexact bivariate polynomial division".into());
    }
    let dg = g.len() - 1;
    let lead_g = g[dg].clone();
    let mut q = vec![vec![]; r.len() - dg];
    for i in (dg..r.len()).rev() {
        if r[i].is_empty() {
            continue;
        }
        spend(left, 1 + dg)?;
        let coeff = p_div_exact(&r[i], &lead_g)?;
        let sh = i - dg;
        q[sh] = coeff.clone();
        for j in 0..=dg {
            if !g[j].is_empty() {
                let sub = p_mul(&coeff, &g[j]);
                r[sh + j] = p_sub(&r[sh + j], &sub);
            }
        }
    }
    p2_trim(&mut r);
    if !r.is_empty() {
        return Err("inexact bivariate polynomial division".into());
    }
    p2_trim(&mut q);
    Ok(q)
}

/// Exact pseudo-remainder `lc(b)^(deg(a) - deg(b) + 1) * a mod b` in `Z[a][x]`.
fn p2_prem(a: &Poly2D, b: &Poly2D, left: &mut usize) -> Result<Poly2D> {
    let mut r = a.clone();
    p2_trim(&mut r);
    let db = b.len() - 1;
    let lb = &b[db];
    let delta = r.len().saturating_sub(b.len());
    let mut mults = 0usize;
    while r.len() > db {
        spend(left, 1 + db)?;
        let dr = r.len() - 1;
        let lr = r[dr].clone();
        let sh = dr - db;
        for c in &mut r[..dr] {
            if !c.is_empty() {
                *c = p_mul(c, lb);
            }
        }
        r[dr].clear();
        for j in 0..db {
            if !b[j].is_empty() {
                let sub = p_mul(&lr, &b[j]);
                r[sh + j] = p_sub(&r[sh + j], &sub);
            }
        }
        p2_trim(&mut r);
        mults += 1;
        if r.iter().any(|c| c.len() > 96) {
            return Err(LIMIT.into());
        }
    }
    if !r.is_empty() && mults < delta + 1 {
        let extra = p_pow(lb, delta + 1 - mults);
        for c in &mut r {
            if !c.is_empty() {
                *c = p_mul(c, &extra);
            }
        }
        p2_trim(&mut r);
        if r.iter().any(|c| c.len() > 96) {
            return Err(LIMIT.into());
        }
    }
    Ok(r)
}

/// Collins (1967) / Brown–Traub (1971) Subresultant PRS over `Z[a][x]`.
/// Given primitive `f, g` with `deg_x(f) >= 1` and `deg_x(g) >= 1`, returns
/// `(primitive_gcd_x, Res_x(f, g))` with exact resultant sign and zero matrix construction.
fn p2_subresultant_prs(f: &Poly2D, g: &Poly2D, left: &mut usize) -> Result<(Poly2D, Poly)> {
    let df = f.len() - 1;
    let dg = g.len() - 1;
    if df + dg > 24 {
        return Err(LIMIT.into());
    }
    let (mut a, mut b, mut sign) = if f.len() >= g.len() {
        (f.clone(), g.clone(), 1i8)
    } else {
        let s = if df % 2 == 1 && dg % 2 == 1 { -1 } else { 1 };
        (g.clone(), f.clone(), s)
    };
    let mut g_coeff: Poly = vec![Int::one()];
    let mut h_coeff: Poly = vec![Int::one()];
    while b.len() > 1 {
        let da = a.len() - 1;
        let db = b.len() - 1;
        let delta = da - db;
        if da % 2 == 1 && db % 2 == 1 {
            sign = -sign;
        }
        let rem = p2_prem(&a, &b, left)?;
        if rem.is_empty() {
            let (_, prim_b) = p2_primitive_x(&b, left)?;
            return Ok((p2_canonical_sign(prim_b), vec![]));
        }
        let divisor = p_mul(&g_coeff, &p_pow(&h_coeff, delta));
        let mut next_b = Vec::with_capacity(rem.len());
        for c in &rem {
            if c.is_empty() {
                next_b.push(vec![]);
            } else {
                next_b.push(p_div_exact(c, &divisor)?);
            }
        }
        p2_trim(&mut next_b);
        if next_b.iter().any(|c| c.len() > 96) {
            return Err(LIMIT.into());
        }
        g_coeff = b[db].clone();
        if delta > 0 {
            let num = p_pow(&g_coeff, delta);
            let den = p_pow(&h_coeff, delta - 1);
            h_coeff = p_div_exact(&num, &den)?;
        }
        a = b;
        b = next_b;
    }
    let da = a.len() - 1;
    let num = p_pow(&b[0], da);
    let den = p_pow(&h_coeff, da - 1);
    let mut res = p_div_exact(&num, &den)?;
    p_trim(&mut res);
    if res.len() > 96 {
        return Err(LIMIT.into());
    }
    if sign < 0 {
        res = p_neg(&res);
    }
    Ok((vec![vec![Int::one()]], res))
}

/// Exact Sylvester resultant `Res_x(f(a, x), g(a, x))` in `Z[a]` via Subresultant PRS.
fn res_x(f: &Poly2D, g: &Poly2D, left: &mut usize) -> Result<Poly> {
    let mut f = f.clone();
    let mut g = g.clone();
    p2_trim(&mut f);
    p2_trim(&mut g);
    if f.is_empty() || g.is_empty() {
        return Ok(vec![]);
    }
    let (m, n) = (f.len() - 1, g.len() - 1);
    if m == 0 && n == 0 {
        return Ok(vec![Int::one()]);
    }
    if m == 0 {
        return Ok(p_pow(&f[0], n));
    }
    if n == 0 {
        return Ok(p_pow(&g[0], m));
    }
    let (cf, pf) = p2_primitive_x(&f, left)?;
    let (cg, pg) = p2_primitive_x(&g, left)?;
    let (_, mut r) = p2_subresultant_prs(&pf, &pg, left)?;
    if r.is_empty() {
        return Ok(vec![]);
    }
    if !(cf.len() == 1 && cf[0].is_one()) {
        r = p_mul(&r, &p_pow(&cf, n));
    }
    if !(cg.len() == 1 && cg[0].is_one()) {
        r = p_mul(&r, &p_pow(&cg, m));
    }
    p_trim(&mut r);
    if r.len() > 96 {
        return Err(LIMIT.into());
    }
    Ok(r)
}

fn squarefree_primitive(p: Poly, left: &mut usize) -> Result<Option<Poly>> {
    let mut p = trim(p);
    if p.len() <= 1 {
        return Ok(None);
    }
    p = primitive(p);
    if p.last().is_some_and(Signed::is_negative) {
        p = p_neg(&p);
    }
    let dp = derivative(&p);
    let g = shared(&p, &dp, left)?;
    let mut sf = without(p, &g, left)?;
    sf = primitive(trim(sf));
    if sf.last().is_some_and(Signed::is_negative) {
        sf = p_neg(&sf);
    }
    if sf.len() <= 1 {
        return Ok(None);
    }
    Ok(Some(sf))
}

fn push_proj(out: &mut Vec<Poly>, p: Poly, left: &mut usize) -> Result<()> {
    if let Some(sf) = squarefree_primitive(p, left)? {
        if !out.contains(&sf) {
            if out.len() >= MAX_PROJ {
                return Err(LIMIT.into());
            }
            out.push(sf);
        }
    }
    Ok(())
}

/// Convert problem row/guard/objective terms (1 var `a`) into univariate `Poly`.
fn terms_to_uni(terms: &[(Vec<usize>, Int)], var: usize) -> Option<Poly> {
    let mut out = vec![];
    for (m, c) in terms {
        if m.iter().enumerate().any(|(i, &e)| i != var && e != 0) {
            return None;
        }
        let d = m[var];
        if out.len() <= d {
            out.resize(d + 1, Int::zero());
        }
        out[d] += c;
    }
    p_trim(&mut out);
    Some(out)
}

/// Compute the deterministic Collins 2D projection polynomial set in parameter `a`.
fn collins_projection(p: &Problem, left: &mut usize) -> Result<Vec<Poly>> {
    let mut proj: Vec<Poly> = Vec::new();
    // 1. Unquantified parameter equations and guards.
    for (terms, _) in &p.rows {
        if let Some(u) = terms_to_uni(terms, 0) {
            push_proj(&mut proj, u, left)?;
        }
    }
    for g in &p.guards {
        if g.whole().is_some() {
            return Err(LIMIT.into());
        }
        let (terms, _) = g.finite();
        if let Some(u) = terms_to_uni(terms, 0) {
            push_proj(&mut proj, u, left)?;
        }
    }
    // 2. Objective derivative `f'(a)` so the objective is monotone on every open CAD cell!
    if let Some((_, terms, _)) = &p.target {
        if let Some(obj_a) = terms_to_uni(terms, 0) {
            let d_obj = derivative(&obj_a);
            push_proj(&mut proj, d_obj, left)?;
        }
    }
    // 3. Collect all distinct bivariate polynomials across all quantified clauses.
    let mut bivar: Vec<Poly2D> = Vec::new();
    for cl in &p.quantified {
        for (poly, _) in cl.assume.iter().chain(&cl.require) {
            let mut norm = poly.clone();
            p2_trim(&mut norm);
            if norm.is_empty() {
                continue;
            }
            if !bivar.contains(&norm) {
                bivar.push(norm);
            }
        }
    }
    // 4. Finest primitive squarefree pairwise-coprime basis over `Z[a][x]` (Collins 1975)
    //    paired with McCallum (1988) / Lazard (1994) 2D reduced projection:
    //    `content_x`, `lc_x`, `disc_x`, and pairwise `Res_x`.
    //    Because every basis element is primitive and squarefree in `Z[a][x]`, it can never
    //    be identically nullified at any real `a` and its discriminant / pairwise resultants
    //    never vanish identically from repeated or shared factors.
    let mut basis: Vec<Poly2D> = Vec::new();
    for poly in &bivar {
        let (cont, prim) = p2_primitive_x(poly, left)?;
        push_proj(&mut proj, cont, left)?;
        if prim.len() <= 1 {
            continue;
        }
        let prim = p2_canonical_sign(prim);
        let sf = if prim.len() > 2 {
            let dp = p2_deriv_x(&prim);
            let (_, dp_prim) = p2_primitive_x(&dp, left)?;
            let (g, _) = p2_subresultant_prs(&prim, &dp_prim, left)?;
            if g.len() > 1 {
                p2_canonical_sign(p2_div_exact_x(&prim, &g, left)?)
            } else {
                prim
            }
        } else {
            prim
        };
        let mut pending = vec![sf];
        while let Some(mut cand) = pending.pop() {
            if cand.len() <= 1 {
                continue;
            }
            let mut split_idx = None;
            let mut shared_g = vec![];
            for (idx, existing) in basis.iter().enumerate() {
                if existing == &cand {
                    cand.clear();
                    break;
                }
                let (g, _) = p2_subresultant_prs(&cand, existing, left)?;
                if g.len() > 1 {
                    split_idx = Some(idx);
                    shared_g = g;
                    break;
                }
            }
            if cand.len() <= 1 {
                continue;
            }
            if let Some(idx) = split_idx {
                let old = basis.remove(idx);
                let old_rem = p2_canonical_sign(p2_div_exact_x(&old, &shared_g, left)?);
                let cand_rem = p2_canonical_sign(p2_div_exact_x(&cand, &shared_g, left)?);
                if old_rem.len() > 1 {
                    basis.push(old_rem);
                }
                pending.push(shared_g);
                if cand_rem.len() > 1 {
                    pending.push(cand_rem);
                }
            } else {
                basis.push(cand);
            }
        }
    }
    for b in &basis {
        // Leading coefficient in `x` (controls roots escaping to infinity).
        if let Some(lc) = b.last() {
            push_proj(&mut proj, lc.clone(), left)?;
        }
        // Discriminant in `x` (guaranteed nonzero because `b` is squarefree!).
        if b.len() > 2 {
            let dp = p2_deriv_x(b);
            let (_, dp_prim) = p2_primitive_x(&dp, left)?;
            let (_, disc) = p2_subresultant_prs(b, &dp_prim, left)?;
            push_proj(&mut proj, disc, left)?;
        }
    }
    for i in 0..basis.len() {
        for j in (i + 1)..basis.len() {
            let (_, r) = p2_subresultant_prs(&basis[i], &basis[j], left)?;
            push_proj(&mut proj, r, left)?;
        }
    }
    proj.sort();
    Ok(proj)
}

// ============================================================================
// Exact 1D Fiber Evaluation at Rational and Irrational Algebraic Parameters
// ============================================================================

/// Specialize `P(a, x)` at a rational `a = q`, returning primitive `Vec<Int>` in `x`
/// (with positive clearing denominator so signs are preserved!).
fn specialize_at_q(poly: &Poly2D, q: &Q) -> Poly {
    let vals: Vec<Q> = poly.iter().map(|ca| at(ca, q)).collect();
    let den = vals.iter().fold(Int::one(), |acc, v| acc.lcm(v.denom()));
    let mut out: Poly = vals.into_iter().map(|v| (v * &den).to_integer()).collect();
    p_trim(&mut out);
    out
}

/// Evaluate exact sign (`-1`, `0`, `+1`) of univariate integer polynomial `f(a)` at `a_val: &Real`.
fn sign_at_real(f: &[Int], a_val: &Real, left: &mut usize) -> Result<i8> {
    let mut f = f.to_vec();
    p_trim(&mut f);
    if f.is_empty() {
        return Ok(0);
    }
    if let Some(q) = a_val.exact() {
        return Ok(sign(&f, q));
    }
    let mut a = a_val.clone();
    if a.root_of(&f, left)? {
        return Ok(0);
    }
    loop {
        spend(left, 1)?;
        let (lo, hi) = range(&f, &a.lower, &a.upper);
        if lo.is_positive() {
            return Ok(1);
        }
        if hi.is_negative() {
            return Ok(-1);
        }
        a.refine(left)?;
    }
}

/// Evaluate interval bounds `(lo, hi)` of `P(a, x)` over `[a_lo, a_hi] x [x_lo, x_hi]`.
fn bivar_range(poly: &Poly2D, a_lo: &Q, a_hi: &Q, x_lo: &Q, x_hi: &Q) -> (Q, Q) {
    let mut total_lo = Q::zero();
    let mut total_hi = Q::zero();
    // Compute exact interval powers of `x` on `[x_lo, x_hi]`.
    let pow_range = |lo: &Q, hi: &Q, e: usize| -> (Q, Q) {
        if e == 0 {
            return (Q::one(), Q::one());
        }
        let a = lo.pow(e as i32);
        let b = hi.pow(e as i32);
        if e % 2 == 1 {
            (a.clone().min(b.clone()), a.max(b))
        } else if !lo.is_negative() {
            (a, b)
        } else if !hi.is_positive() {
            (b, a)
        } else {
            (Q::zero(), a.max(b))
        }
    };
    for (jx, ca) in poly.iter().enumerate() {
        if ca.is_empty() {
            continue;
        }
        let (c_lo, c_hi) = range(ca, a_lo, a_hi);
        let (x_l, x_h) = pow_range(x_lo, x_hi, jx);
        let prods = [&c_lo * &x_l, &c_lo * &x_h, &c_hi * &x_l, &c_hi * &x_h];
        total_lo += prods.iter().min().unwrap();
        total_hi += prods.iter().max().unwrap();
    }
    (total_lo, total_hi)
}

/// Evaluate exact sign of `P(a_0, x_0)` where `a_0` is an irrational `Real` with cached
/// irreducible minimal polynomial `m_irred` and cached `res_in_x = Res_a(m_irred(a), P(a, x))`,
/// and `x_0` is an isolated `Real` root on the fiber above `a_0`.
fn sign_bivar_at_reals_cached(
    poly: &Poly2D,
    res_in_x: &[Int],
    a_val: &Real,
    m_irred: &[Int],
    x_val: &Real,
    left: &mut usize,
) -> Result<i8> {
    if poly.is_empty() {
        return Ok(0);
    }
    if let Some(aq) = a_val.exact() {
        let px = specialize_at_q(poly, aq);
        return sign_at_real(&px, x_val, left);
    }
    if let Some(xq) = x_val.exact() {
        // Specialize in `x = xq` -> univariate poly in `a`!
        let swapped = p2_transpose(poly);
        let pa = specialize_at_q(&swapped, xq);
        return sign_at_real(&pa, a_val, left);
    }
    let q_x = &x_val.poly;
    let can_vanish = if res_in_x.is_empty() {
        true
    } else {
        x_val.clone().root_of(res_in_x, left)?
    };
    if !can_vanish {
        // Guaranteed nonzero! Refine intervals until sign separates from 0.
        let mut a = a_val.clone();
        let mut x = x_val.clone();
        loop {
            spend(left, 1)?;
            let (lo, hi) = bivar_range(poly, &a.lower, &a.upper, &x.lower, &x.upper);
            if lo.is_positive() {
                return Ok(1);
            }
            if hi.is_negative() {
                return Ok(-1);
            }
            a.refine(left)?;
            x.refine(left)?;
        }
    }
    // `res_in_x` vanishes at `x_0`, meaning SOME conjugate `a_j` of `a_0` satisfies
    // `P(a_j, x_0) == 0`. Decide `P(a_0, x_0) == 0` via `gcd_{Q[a]/(m_irred(a))}(P(a, x), q(x))`.
    let k_deg = m_irred.len() - 1;
    let m_q: Vec<Q> = m_irred.iter().map(|c| Q::from_integer(c.clone())).collect();
    let k_rem = |mut v: Vec<Q>| -> Vec<Q> {
        while v.len() > k_deg {
            let lead = v.pop().unwrap() / &m_q[k_deg];
            let shift = v.len() - k_deg;
            for i in 0..k_deg {
                v[shift + i] -= &lead * &m_q[i];
            }
        }
        while v.last().is_some_and(Zero::is_zero) {
            v.pop();
        }
        v
    };
    let k_add = |u: &[Q], v: &[Q]| -> Vec<Q> {
        let mut out = vec![Q::zero(); u.len().max(v.len())];
        for (o, x) in out.iter_mut().zip(u) {
            *o += x;
        }
        for (o, x) in out.iter_mut().zip(v) {
            *o += x;
        }
        while out.last().is_some_and(Zero::is_zero) {
            out.pop();
        }
        out
    };
    let k_mul = |u: &[Q], v: &[Q]| -> Vec<Q> {
        if u.is_empty() || v.is_empty() {
            return vec![];
        }
        let mut out = vec![Q::zero(); u.len() + v.len() - 1];
        for (i, x) in u.iter().enumerate() {
            for (j, y) in v.iter().enumerate() {
                out[i + j] += x * y;
            }
        }
        k_rem(out)
    };
    let k_inv = |u: &[Q]| -> Result<Vec<Q>> {
        // Extended Euclidean algorithm in Q[a] for u^{-1} mod m_q.
        let (mut r0, mut r1) = (m_q.clone(), u.to_vec());
        let (mut t0, mut t1) = (vec![], vec![Q::one()]);
        while !r1.is_empty() {
            let mut rem = r0.clone();
            let d1 = r1.len() - 1;
            let lead1 = r1[d1].clone();
            let mut quo = vec![];
            while rem.len() > d1 {
                let d0 = rem.len() - 1;
                let c = rem[d0].clone() / &lead1;
                let sh = d0 - d1;
                if quo.len() <= sh {
                    quo.resize(sh + 1, Q::zero());
                }
                quo[sh] += &c;
                for i in 0..=d1 {
                    rem[sh + i] -= &c * &r1[i];
                }
                while rem.last().is_some_and(Zero::is_zero) {
                    rem.pop();
                }
            }
            let prod = {
                let mut out = vec![Q::zero(); quo.len() + t1.len()];
                for (i, x) in quo.iter().enumerate() {
                    for (j, y) in t1.iter().enumerate() {
                        out[i + j] += x * y;
                    }
                }
                while out.last().is_some_and(Zero::is_zero) {
                    out.pop();
                }
                out
            };
            let neg_prod: Vec<Q> = prod.into_iter().map(|v| -v).collect();
            let next_t = k_add(&t0, &neg_prod);
            r0 = r1;
            r1 = rem;
            t0 = t1;
            t1 = next_t;
        }
        if r0.len() != 1 {
            return Err(LIMIT.into());
        }
        let inv_c = Q::one() / &r0[0];
        Ok(k_rem(t0.into_iter().map(|v| v * &inv_c).collect()))
    };

    // Convert `poly` and `q_x` to K[x].
    let mut f_kx: Vec<Vec<Q>> = poly
        .iter()
        .map(|ca| k_rem(ca.iter().map(|c| Q::from_integer(c.clone())).collect()))
        .collect();
    while f_kx.last().is_some_and(Vec::is_empty) {
        f_kx.pop();
    }
    if f_kx.is_empty() {
        return Ok(0);
    }
    let mut g_kx: Vec<Vec<Q>> = q_x
        .iter()
        .map(|c| {
            if c.is_zero() {
                vec![]
            } else {
                vec![Q::from_integer(c.clone())]
            }
        })
        .collect();
    while g_kx.last().is_some_and(Vec::is_empty) {
        g_kx.pop();
    }
    // Compute `h_kx = gcd(f_kx, g_kx)` in `K[x]`.
    let mut a_poly = f_kx;
    let mut b_poly = g_kx;
    while !b_poly.is_empty() {
        spend(left, 1)?;
        let db = b_poly.len() - 1;
        let inv_lb = k_inv(&b_poly[db])?;
        let mut rem = a_poly;
        while rem.len() > db {
            let dr = rem.len() - 1;
            let coeff = k_mul(&rem[dr], &inv_lb);
            let sh = dr - db;
            for i in 0..=db {
                let prod = k_mul(&coeff, &b_poly[i]);
                let neg_p: Vec<Q> = prod.into_iter().map(|v| -v).collect();
                rem[sh + i] = k_add(&rem[sh + i], &neg_p);
            }
            while rem.last().is_some_and(Vec::is_empty) {
                rem.pop();
            }
        }
        a_poly = b_poly;
        b_poly = rem;
    }
    // `a_poly` is `gcd(P(a_0, x), q(x))` in `K[x]`.
    // Convert `a_poly` back to a bivariate integer `Poly2D` and check whether `a_poly(a_0, x_0) == 0`!
    // Even better: if `deg_x(a_poly) == 0`, then `P(a_0, x_0)` CANNOT BE ZERO!
    // If `deg_x(a_poly) >= 1`, divide `q(x)` by `a_poly` -> `cof(a_0, x) = q(x) / a_poly(a_0, x)`.
    // Since `q(x)` is squarefree (`x_0` is a simple root of `q`), `a_poly(a_0, x_0)` and `cof(a_0, x_0)`
    // CANNOT BOTH VANISH at `(a_0, x_0)`! So refining `(a_0, x_0)` is GUARANTEED to separate ONE of them
    // from zero in finite steps, deciding `P(a_0, x_0) == 0` with 100% mathematical certainty!
    let kx_to_2d = |kx: &[Vec<Q>]| -> Poly2D {
        let den = kx
            .iter()
            .flatten()
            .fold(Int::one(), |acc, v| acc.lcm(v.denom()));
        let mut out: Poly2D = kx
            .iter()
            .map(|ca| {
                let mut v: Poly = ca.iter().map(|c| (c * &den).to_integer()).collect();
                p_trim(&mut v);
                v
            })
            .collect();
        p2_trim(&mut out);
        out
    };
    let is_zero_here = if a_poly.len() <= 1 {
        false
    } else {
        // Compute cofactor `cof = q_x / a_poly` in `K[x]`.
        let mut rem: Vec<Vec<Q>> = q_x
            .iter()
            .map(|c| {
                if c.is_zero() {
                    vec![]
                } else {
                    vec![Q::from_integer(c.clone())]
                }
            })
            .collect();
        let da = a_poly.len() - 1;
        let inv_la = k_inv(&a_poly[da])?;
        let mut cof = vec![vec![]; rem.len().saturating_sub(da)];
        while rem.len() > da {
            let dr = rem.len() - 1;
            let coeff = k_mul(&rem[dr], &inv_la);
            let sh = dr - da;
            cof[sh] = coeff.clone();
            for i in 0..=da {
                let prod = k_mul(&coeff, &a_poly[i]);
                let neg_p: Vec<Q> = prod.into_iter().map(|v| -v).collect();
                rem[sh + i] = k_add(&rem[sh + i], &neg_p);
            }
            while rem.last().is_some_and(Vec::is_empty) {
                rem.pop();
            }
        }
        let g2d = kx_to_2d(&a_poly);
        let c2d = kx_to_2d(&cof);
        let mut a = a_val.clone();
        let mut x = x_val.clone();
        loop {
            spend(left, 1)?;
            let (glo, ghi) = bivar_range(&g2d, &a.lower, &a.upper, &x.lower, &x.upper);
            if glo.is_positive() || ghi.is_negative() {
                break false; // gcd != 0 => P(a_0, x_0) != 0!
            }
            let (clo, chi) = bivar_range(&c2d, &a.lower, &a.upper, &x.lower, &x.upper);
            if clo.is_positive() || chi.is_negative() {
                break true; // cof != 0 => gcd == 0 => P(a_0, x_0) == 0!
            }
            a.refine(left)?;
            x.refine(left)?;
        }
    };
    if is_zero_here {
        return Ok(0);
    }
    let mut a = a_val.clone();
    let mut x = x_val.clone();
    loop {
        spend(left, 1)?;
        let (lo, hi) = bivar_range(poly, &a.lower, &a.upper, &x.lower, &x.upper);
        if lo.is_positive() {
            return Ok(1);
        }
        if hi.is_negative() {
            return Ok(-1);
        }
        a.refine(left)?;
        x.refine(left)?;
    }
}

/// Evaluate one `QuantifiedClause` at a fixed parameter value `a_val` (rational or algebraic).
fn eval_clause_at(cl: &QuantifiedClause, a_val: &Real, left: &mut usize) -> Result<bool> {
    let n_assume = cl.assume.len();
    let all_conds: Vec<&(Poly2D, SignRule)> = cl.assume.iter().chain(&cl.require).collect();
    if let Some(aq) = a_val.exact() {
        // Fast path: rational `a_val`! Specialize each poly to `Z[x]` and run `Cuts::new`.
        let specialized: Vec<Poly> = all_conds
            .iter()
            .map(|(poly, _)| specialize_at_q(poly, aq))
            .collect();
        let nonconst: Vec<&[Int]> = specialized
            .iter()
            .filter(|p| p.len() > 1)
            .map(Vec::as_slice)
            .collect();
        let line = Cuts::new(nonconst, left)?;
        let check_x = |x_val: &Real, left: &mut usize| -> Result<bool> {
            let mut assume_ok = true;
            for (poly, rule) in specialized[..n_assume]
                .iter()
                .zip(cl.assume.iter().map(|(_, r)| *r))
            {
                if !rule.admits(sign_at_real(poly, x_val, left)?) {
                    assume_ok = false;
                    break;
                }
            }
            let mut req_ok = true;
            if assume_ok {
                for (poly, rule) in specialized[n_assume..]
                    .iter()
                    .zip(cl.require.iter().map(|(_, r)| *r))
                {
                    if !rule.admits(sign_at_real(poly, x_val, left)?) {
                        req_ok = false;
                        break;
                    }
                }
            }
            Ok(if cl.universal {
                !assume_ok || req_ok
            } else {
                assume_ok && req_ok
            })
        };
        for s in &line.samples {
            let ok = check_x(&Real::from(s.clone()), left)?;
            if cl.universal && !ok {
                return Ok(false);
            }
            if !cl.universal && ok {
                return Ok(true);
            }
        }
        for (cut, _) in &line.cuts {
            let ok = check_x(cut, left)?;
            if cl.universal && !ok {
                return Ok(false);
            }
            if !cl.universal && ok {
                return Ok(true);
            }
        }
        return Ok(cl.universal);
    }

    // Algebraic path: irrational `a_val` (root of `m(a) = 0`)!
    // Compute irreducible minimal polynomial `m_irred` and `Res_a(m_irred(a), P(a, x))` ONCE
    // per clause polynomial instead of repeating inside every cut evaluation.
    let m_irred = if a_val.poly.len() <= 2 {
        a_val.poly.clone()
    } else {
        let (_, factors) = super::factor::factor_univariate(&a_val.poly, left)?;
        let mut found = a_val.poly.clone();
        for (fac, _) in factors {
            if a_val.clone().root_of(&fac, left)? {
                found = fac;
                break;
            }
        }
        found
    };
    let m_as_2d: Poly2D = m_irred.iter().map(|c| vec![c.clone()]).collect();
    let mut res_by_cond: Vec<Poly> = Vec::with_capacity(all_conds.len());
    let mut x_polys: Vec<Poly> = Vec::new();
    for (poly, _) in &all_conds {
        if poly.len() <= 1 {
            res_by_cond.push(vec![]);
            continue;
        }
        let swapped = p2_transpose(poly);
        let rx = res_x(&swapped, &m_as_2d, left)?;
        if let Some(sf) = squarefree_primitive(rx.clone(), left)? {
            if !x_polys.contains(&sf) {
                x_polys.push(sf);
            }
        }
        res_by_cond.push(rx);
    }
    let refs: Vec<&[Int]> = x_polys.iter().map(Vec::as_slice).collect();
    let line = Cuts::new(refs, left)?;
    let check_x = |x_val: &Real, left: &mut usize| -> Result<bool> {
        let mut assume_ok = true;
        for (idx, (poly, rule)) in cl.assume.iter().enumerate() {
            if !rule.admits(sign_bivar_at_reals_cached(
                poly,
                &res_by_cond[idx],
                a_val,
                &m_irred,
                x_val,
                left,
            )?) {
                assume_ok = false;
                break;
            }
        }
        let mut req_ok = true;
        if assume_ok {
            for (offset, (poly, rule)) in cl.require.iter().enumerate() {
                let idx = n_assume + offset;
                if !rule.admits(sign_bivar_at_reals_cached(
                    poly,
                    &res_by_cond[idx],
                    a_val,
                    &m_irred,
                    x_val,
                    left,
                )?) {
                    req_ok = false;
                    break;
                }
            }
        }
        Ok(if cl.universal {
            !assume_ok || req_ok
        } else {
            assume_ok && req_ok
        })
    };
    for s in &line.samples {
        let ok = check_x(&Real::from(s.clone()), left)?;
        if cl.universal && !ok {
            return Ok(false);
        }
        if !cl.universal && ok {
            return Ok(true);
        }
    }
    for (cut, _) in &line.cuts {
        let ok = check_x(cut, left)?;
        if cl.universal && !ok {
            return Ok(false);
        }
        if !cl.universal && ok {
            return Ok(true);
        }
    }
    Ok(cl.universal)
}

/// Evaluate ALL problem constraints (unquantified equations/guards + quantified clauses)
/// at parameter value `a_val`.
fn eval_problem_at(p: &Problem, a_val: &Real, left: &mut usize) -> Result<bool> {
    for (terms, _) in &p.rows {
        let Some(u) = terms_to_uni(terms, 0) else {
            return Err(LIMIT.into());
        };
        if sign_at_real(&u, a_val, left)? != 0 {
            return Ok(false);
        }
    }
    for g in &p.guards {
        if g.whole().is_some() {
            return Err(LIMIT.into());
        }
        let Some((_, strict)) = g.row() else {
            return Err(LIMIT.into());
        };
        let rule = match strict {
            Some(true) => SignRule::Positive,
            Some(false) => SignRule::Nonnegative,
            None => SignRule::Nonzero,
        };
        let (terms, _) = g.finite();
        let Some(u) = terms_to_uni(terms, 0) else {
            return Err(LIMIT.into());
        };
        if !rule.admits(sign_at_real(&u, a_val, left)?) {
            return Ok(false);
        }
    }
    for cl in &p.quantified {
        if !eval_clause_at(cl, a_val, left)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Evaluate objective polynomial `f(a)` at `a_val: &Real`.
fn eval_obj_at(obj_a: &[Int], den: &Int, a_val: &Real, left: &mut usize) -> Result<Real> {
    if let Some(q) = a_val.exact() {
        return Ok(Real::from(at(obj_a, q) / Q::from_integer(den.clone())));
    }
    let quot = super::input::critical::Quotient {
        num: obj_a.to_vec(),
        den: vec![den.clone()],
        ..Default::default()
    };
    quot.value(&mut a_val.clone(), &mut vec![], left)
}

/// From a complete CAD decomposition `(line, verdicts)`, compute the exact answer
/// for `p.task` (`Impossible`, `Determine`, `Minimum`, `Maximum`, `Infimum`, `Supremum`).
fn answer_from_cells(
    p: &Problem,
    line: &Cuts<'_>,
    verdicts: &[bool],
    left: &mut usize,
) -> Result<Option<(Answer, bool)>> {
    // Returns `Ok(Some((answer, needs_cad_proof)))`.
    let k = line.cuts.len();
    debug_assert_eq!(verdicts.len(), 2 * k + 1);
    let any_ok = verdicts.iter().any(|&v| v);
    if p.task == Goal::Impossible {
        if !any_ok {
            return Ok(Some((Answer::Empty, true)));
        }
        // Pick a rational witness from any admissible open cell (or rational point cell).
        for i in 0..=k {
            if verdicts[2 * i] {
                let s = &line.samples[i];
                let values = BTreeMap::from([(p.vars[0].clone(), s.to_string())]);
                return Ok(Some((Answer::Witness { values }, true)));
            }
        }
        for i in 0..k {
            if verdicts[2 * i + 1] {
                if let Some(q) = line.cuts[i].0.exact() {
                    let values = BTreeMap::from([(p.vars[0].clone(), q.to_string())]);
                    return Ok(Some((Answer::Witness { values }, true)));
                }
            }
        }
        return Ok(None);
    }
    if !any_ok {
        return Err("inconsistent conditions".into());
    }
    let (_, terms, den) = p.target.as_ref().ok_or(LIMIT)?;
    let obj_a = terms_to_uni(terms, 0).ok_or(LIMIT)?;
    let deg_obj = obj_a.len().saturating_sub(1);
    let obj_lead = obj_a.last().cloned().unwrap_or_else(Int::zero);

    if p.task == Goal::Determine {
        // Admissible set must yield a single constant value of `obj_a / den`.
        let mut val: Option<(Real, Real)> = None;
        for i in 0..=k {
            if verdicts[2 * i] {
                if deg_obj > 0 {
                    return Ok(None); // nonconstant on an open interval!
                }
                let pt = Real::from(line.samples[i].clone());
                let v = eval_obj_at(&obj_a, den, &pt, left)?;
                val.get_or_insert((v, pt));
            }
        }
        for i in 0..k {
            if verdicts[2 * i + 1] {
                let pt = line.cuts[i].0.clone();
                let mut v = eval_obj_at(&obj_a, den, &pt, left)?;
                match &mut val {
                    Some((cur, _)) => {
                        if v.compare(cur, left)? != Ordering::Equal {
                            return Ok(None);
                        }
                    }
                    None => val = Some((v, pt)),
                }
            }
        }
        let Some((v, pt)) = val else {
            return Ok(None);
        };
        if let (Some(vq), Some(pq)) = (v.exact(), pt.exact()) {
            let example = BTreeMap::from([(p.vars[0].clone(), pq.to_string())]);
            return Ok(Some((
                Answer::Determined {
                    value: vq.to_string(),
                    example,
                },
                true,
            )));
        }
        return Ok(None);
    }

    // Optimization: `Minimum`, `Maximum`, `Infimum`, `Supremum`!
    let is_min = matches!(p.task, Goal::Minimum | Goal::Infimum);
    let is_limit = matches!(p.task, Goal::Infimum | Goal::Supremum);
    let mut found: Vec<(Real, Real)> = Vec::new();
    let mut limits: Vec<Real> = Vec::new();

    // Check unboundedness at -inf (cell 0) and +inf (cell 2*k).
    if deg_obj > 0 {
        let sign_pos_inf = obj_lead.signum() * den.signum();
        let sign_neg_inf = if deg_obj % 2 == 0 {
            sign_pos_inf.clone()
        } else {
            -&sign_pos_inf
        };
        if verdicts[0] {
            let diverges = if is_min {
                sign_neg_inf.is_negative()
            } else {
                sign_neg_inf.is_positive()
            };
            if diverges {
                return Err("the objective is unbounded".into());
            }
        }
        if verdicts[2 * k] {
            let diverges = if is_min {
                sign_pos_inf.is_negative()
            } else {
                sign_pos_inf.is_positive()
            };
            if diverges {
                return Err("the objective is unbounded".into());
            }
        }
    }

    // Because `f'(a)` is in `proj_polys`, `f(a)` is monotone on every open cell `I_i`.
    // Therefore extrema / limits occur ONLY at:
    // - constant objective on any admissible open cell,
    // - admissible point cells `{a_i}` (attained!),
    // - boundary point cells `{a_i}` adjacent to an admissible open cell when `{a_i}` itself is NOT admissible (unattained limit!).
    if deg_obj == 0 {
        for i in 0..=k {
            if verdicts[2 * i] {
                let pt = Real::from(line.samples[i].clone());
                let v = eval_obj_at(&obj_a, den, &pt, left)?;
                found.push((v, pt));
                break;
            }
        }
    }
    for i in 0..k {
        let pt = line.cuts[i].0.clone();
        if verdicts[2 * i + 1] {
            let v = eval_obj_at(&obj_a, den, &pt, left)?;
            found.push((v, pt));
        } else if verdicts[2 * i] || verdicts[2 * (i + 1)] {
            let v = eval_obj_at(&obj_a, den, &pt, left)?;
            limits.push(v);
        }
    }

    let better = |a: &mut Real, b: &mut Real, left: &mut usize| -> Result<Ordering> {
        let ord = a.compare(b, left)?;
        Ok(if is_min { ord } else { ord.reverse() })
    };

    let mut best_found: Option<(Real, Real)> = None;
    for (mut v, pt) in found {
        match &mut best_found {
            None => best_found = Some((v, pt)),
            Some((bv, bpt)) => {
                let ord = better(&mut v, bv, left)?;
                if ord.is_lt() || (ord.is_eq() && pt.exact().is_some() && bpt.exact().is_none()) {
                    best_found = Some((v, pt));
                }
            }
        }
    }
    let mut best_limit: Option<Real> = None;
    for mut v in limits {
        match &mut best_limit {
            None => best_limit = Some(v),
            Some(lv) => {
                if better(&mut v, lv, left)?.is_lt() {
                    best_limit = Some(v);
                }
            }
        }
    }

    if is_limit {
        let (val, attained, at_pt) = match (best_found, best_limit) {
            (Some((mut bv, pt)), Some(mut lv)) => {
                if better(&mut lv, &mut bv, left)?.is_lt() {
                    (lv, false, None)
                } else {
                    (bv, true, Some(pt))
                }
            }
            (Some((bv, pt)), None) => (bv, true, Some(pt)),
            (None, Some(lv)) => (lv, false, None),
            (None, None) => return Err("inconsistent conditions".into()),
        };
        let example = match at_pt {
            Some(pt) => Some(BTreeMap::from([(p.vars[0].clone(), pt.number(left)?)])),
            None => None,
        };
        return Ok(Some((
            Answer::LimitBound {
                value: val.number(left)?,
                attained,
                example,
            },
            true,
        )));
    }

    // Attained `Minimum` / `Maximum`.
    let Some((mut bv, pt)) = best_found else {
        return Err("the bound is approached but not attained".into());
    };
    if let Some(mut lv) = best_limit {
        if better(&mut lv, &mut bv, left)?.is_lt() {
            return Err("the bound is approached but not attained".into());
        }
    }
    if let (Some(vq), Some(pq)) = (bv.exact(), pt.exact()) {
        let example = BTreeMap::from([(p.vars[0].clone(), pq.to_string())]);
        return Ok(Some((
            Answer::Extremum {
                value: vq.to_string(),
                example,
                identity: Some(BoundIdentity::Critical),
            },
            true,
        )));
    }
    let example = BTreeMap::from([(p.vars[0].clone(), pt.number(left)?)]);
    Ok(Some((
        Answer::AlgebraicExtremum {
            value: bv.number(left)?,
            example,
        },
        true,
    )))
}

// ============================================================================
// Certificate Verification, Lean Refusal, and Discovery Entrypoint
// ============================================================================

impl CadProof {
    pub(super) fn verify(&self, p: &Problem, answer: &Answer, left: &mut usize) -> Result<()> {
        if p.quantified.is_empty()
            || p.vars.len() != 1
            || !p.real_coordinates
            || p.space.is_some()
            || p.finite.is_some()
            || p.periodic.is_some()
            || p.quotient.is_some()
        {
            return Err("invalid CAD proof target".into());
        }
        let required = collins_projection(p, left)?;
        if self.proj_polys.len() > MAX_PROJ {
            return Err(LIMIT.into());
        }
        let mut given: Vec<Poly> = Vec::with_capacity(self.proj_polys.len());
        for row in &self.proj_polys {
            if row.len() < 2 || row.len() > 96 {
                return Err("invalid CAD projection polynomial".into());
            }
            let poly: Poly = row
                .iter()
                .map(|s| {
                    s.parse::<Int>()
                        .map_err(|_| "invalid CAD coeff".to_string())
                })
                .collect::<Result<_>>()?;
            given.push(poly);
        }
        // Every polynomial in the required Collins projection must appear in `given`.
        let given_set: HashSet<&[Int]> = given.iter().map(Vec::as_slice).collect();
        for req in &required {
            if !given_set.contains(req.as_slice()) {
                return Err("incomplete CAD projection set".into());
            }
        }
        let refs: Vec<&[Int]> = given.iter().map(Vec::as_slice).collect();
        let line = Cuts::new(refs, left)?;
        let k = line.cuts.len();
        if self.verdicts.len() != 2 * k + 1 {
            return Err("CAD cell verdict count mismatch".into());
        }
        // Independently verify every cell verdict on the exact 1D fiber!
        for i in 0..=k {
            let ok = eval_problem_at(p, &Real::from(line.samples[i].clone()), left)?;
            if ok != self.verdicts[2 * i] {
                return Err("invalid CAD open-cell verdict".into());
            }
        }
        for i in 0..k {
            let ok = eval_problem_at(p, &line.cuts[i].0, left)?;
            if ok != self.verdicts[2 * i + 1] {
                return Err("invalid CAD point-cell verdict".into());
            }
        }
        // Verify witness directly if `Goal::Impossible` returned `Answer::Witness`.
        if let (Goal::Impossible, Answer::Witness { values }) = (p.task, answer) {
            if values.len() != 1 {
                return Err("invalid CAD witness".into());
            }
            let q: Q = values
                .get(&p.vars[0])
                .ok_or("missing CAD witness variable")?
                .parse()
                .map_err(|_| "invalid CAD witness value")?;
            if !eval_problem_at(p, &Real::from(q), left)? {
                return Err("CAD witness violates quantified constraints".into());
            }
            return Ok(());
        }
        let Some((expected, _)) = answer_from_cells(p, &line, &self.verdicts, left)? else {
            return Err("CAD cells do not determine claimed answer".into());
        };
        if &expected != answer {
            return Err("CAD answer mismatch".into());
        }
        Ok(())
    }

    pub(super) fn lean(&self, _p: &Problem, _answer: &Answer, _left: &mut usize) -> Result<String> {
        Err("a cylindrical algebraic decomposition proof has no Lean export".into())
    }
}

/// Attempt exact 2D Collins CAD discovery under `Rule::CellProjection`.
pub(super) fn solve(p: &Problem, left: &mut usize) -> Result<Option<(Answer, Projection)>> {
    if p.quantified.is_empty()
        || p.vars.len() != 1
        || !p.real_coordinates
        || p.space.is_some()
        || p.finite.is_some()
        || p.periodic.is_some()
        || p.quotient.is_some()
        || !matches!(
            p.task,
            Goal::Impossible
                | Goal::Determine
                | Goal::Minimum
                | Goal::Maximum
                | Goal::Infimum
                | Goal::Supremum
        )
    {
        return Ok(None);
    }
    if !may(Rule::CellProjection) {
        return Ok(None);
    }
    let proj = collins_projection(p, left)?;
    let refs: Vec<&[Int]> = proj.iter().map(Vec::as_slice).collect();
    let line = Cuts::new(refs, left)?;
    let k = line.cuts.len();
    let mut verdicts = vec![false; 2 * k + 1];
    for i in 0..=k {
        verdicts[2 * i] = eval_problem_at(p, &Real::from(line.samples[i].clone()), left)?;
    }
    for i in 0..k {
        verdicts[2 * i + 1] = eval_problem_at(p, &line.cuts[i].0, left)?;
    }
    let Some((answer, _)) = answer_from_cells(p, &line, &verdicts, left)? else {
        return Ok(None);
    };
    let proof = CadProof {
        proj_polys: proj
            .iter()
            .map(|poly| poly.iter().map(ToString::to_string).collect())
            .collect(),
        verdicts,
    };
    Ok(Some((
        answer,
        Projection {
            cad: Some(Box::new(proof)),
            ..Projection::default()
        },
    )))
}

/// Helper for `goal_model.rs`: compile a bivariate expression `(param=0, bound=1)` into `Poly2D`.
pub(in crate::goal) fn compile_bivar(terms: &[(Vec<usize>, Int)]) -> Result<Poly2D> {
    let max_x = terms.iter().map(|(m, _)| m[1]).max().unwrap_or(0);
    if max_x > MAX_DEG {
        return Err(LIMIT.into());
    }
    let mut out = vec![vec![]; max_x + 1];
    for (m, c) in terms {
        if m.len() != 2 || m[0] > MAX_DEG || m[1] > MAX_DEG {
            return Err(LIMIT.into());
        }
        let deg_a = m[0];
        let deg_x = m[1];
        if out[deg_x].len() <= deg_a {
            out[deg_x].resize(deg_a + 1, Int::zero());
        }
        out[deg_x][deg_a] += c;
    }
    p2_trim(&mut out);
    Ok(out)
}
