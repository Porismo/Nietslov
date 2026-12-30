//! Exact unbounded Mixed-Integer Linear Programming (MILP) with checkable
//! Farkas / Chvátal-Gomory / Branch-and-Bound proof trees (`Rule::IntegerProgram`)
//! and standalone Lean 4.37.1 proof export.
//!
//! Handles linear systems over `integer`, `natural`, `positive` (and mixed real)
//! unknowns without requiring a finite coordinate box:
//! - `Goal::Impossible`: exact witness OR certified infeasibility proof tree.
//! - `Goal::Minimum` / `Goal::Maximum`: exact optimal point + certified bound tree.
//! - `Goal::Determine`: exact constant value proved by lower + upper bound trees.
use super::{
    input::Expr,
    projection::number,
    rules::{may, Rule},
    Answer, Goal, Problem, Projection,
};
use crate::{Int, Rational as Q, Result};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fmt::Write};

const MAX_NODES: usize = 256;
const MAX_DEPTH: usize = 24;
const MAX_VARS: usize = 32;
const MAX_ROWS: usize = 128;
const MAX_LEAN_NODES: usize = 64;
const LIMIT: &str = "integer program limit";

/// A standalone, independently checkable MILP dual / cutting-plane / branch-and-bound
/// certificate tree. Replay executes zero simplex pivots and zero search.
#[derive(Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum MilpNode {
    /// Farkas / LP-duality leaf.
    Dual {
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        eq_mults: Vec<String>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        ineq_mults: Vec<String>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        cut_mults: Vec<String>,
    },
    /// Chvátal-Gomory integrality cut: derives `alpha^T x >= ceil(beta)` where
    /// `alpha` is integral on integer variables and 0 on continuous variables.
    Cut {
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        eq_mults: Vec<String>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        ineq_mults: Vec<String>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        cut_mults: Vec<String>,
        child: Box<MilpNode>,
    },
    /// Integer variable split on `x[var] <= floor` vs `x[var] >= floor + 1`.
    Branch {
        var: usize,
        floor: String,
        left: Box<MilpNode>,
        right: Box<MilpNode>,
    },
}

/// Top-level MILP proof packaged inside `Projection::milp`.
#[derive(Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct MilpProof {
    pub node: MilpNode,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub upper: Option<MilpNode>,
}

#[derive(Clone, Debug)]
struct LinearSystem {
    n: usize,
    is_int: Vec<bool>,
    /// Equalities: `a^T x = b`.
    eqs: Vec<(Vec<Q>, Q)>,
    /// Inequalities: `a^T x >= b`.
    ineqs: Vec<(Vec<Q>, Q)>,
    /// Optional affine objective `c^T x + c0`.
    obj: Option<(Vec<Q>, Q)>,
}

fn spend(left: &mut usize, amount: usize) -> Result<()> {
    *left = left.checked_sub(amount).ok_or("budget exhausted")?;
    Ok(())
}

fn parse_int(s: &str) -> Result<Int> {
    if s.len() > 256 {
        return Err(LIMIT.into());
    }
    let z: Int = s.parse().map_err(|_| "invalid integer in MILP proof")?;
    if z.bits() > 512 {
        return Err(LIMIT.into());
    }
    Ok(z)
}

fn affine_from_terms(terms: &[(Vec<usize>, Int)], den: &Int, n: usize) -> Option<(Vec<Q>, Q)> {
    let mut a = vec![Q::zero(); n];
    let mut c0 = Q::zero();
    for (m, c) in terms {
        let deg: usize = m.iter().sum();
        let q = Q::new(c.clone(), den.clone());
        match deg {
            0 => c0 += q,
            1 => {
                let idx = m.iter().position(|&k| k == 1)?;
                a[idx] += q;
            }
            _ => return None,
        }
    }
    Some((a, c0))
}

fn extract_system(p: &Problem) -> Option<LinearSystem> {
    let n = p.vars.len();
    if n == 0
        || n > MAX_VARS
        || p.space.is_some()
        || p.finite.is_some()
        || p.periodic.is_some()
        || p.quotient.is_some()
        || p.objective.is_some()
        || !matches!(
            p.task,
            Goal::Impossible | Goal::Minimum | Goal::Maximum | Goal::Determine
        )
    {
        return None;
    }
    let mut is_int = vec![false; n];
    let mut eqs = Vec::new();
    let mut ineqs = Vec::new();
    for g in &p.guards {
        if let Some(var) = g.whole() {
            is_int[var] = true;
        }
    }
    if !is_int.iter().any(|&b| b) {
        return None;
    }
    for (terms, den) in &p.rows {
        let (a, c0) = affine_from_terms(terms, den, n)?;
        // a^T x + c0 = 0  <=>  a^T x = -c0
        if a.iter().any(|v| !v.is_zero()) || !c0.is_zero() {
            eqs.push((a, -c0));
        }
    }
    for g in &p.guards {
        if g.whole().is_some() {
            continue;
        }
        let (_, strict) = g.row()?;
        let is_strict = strict?;
        let (terms, den) = g.finite();
        // Dropping a non-affine inequality guard relaxes the feasible set, which
        // keeps dual bounds and infeasibility proofs 100% sound (and any witness
        // is verified against all original guards via `p.witnessed`).
        let Some((a, c0)) = affine_from_terms(terms, den, n) else {
            if !is_strict {
                continue;
            }
            return None;
        };
        if is_strict {
            // Strict `a^T x + c0 > 0` only tightens cleanly if all nonzero variables are integers!
            if a.iter()
                .enumerate()
                .any(|(i, c)| !c.is_zero() && !is_int[i])
            {
                return None;
            }
            // Clear denominators so a_int^T x > -c0_int => a_int^T x >= floor(-c0_int) + 1.
            let scale = a.iter().fold(Int::one(), |acc, q| acc.lcm(q.denom()));
            let a_int: Vec<Q> = a.iter().map(|q| q * &scale).collect();
            let rhs_q = (-c0) * &scale;
            let rhs_tight = Q::from_integer(rhs_q.floor().to_integer() + Int::one());
            ineqs.push((a_int, rhs_tight));
        } else {
            // a^T x + c0 >= 0  <=>  a^T x >= -c0
            ineqs.push((a, -c0));
        }
    }
    if eqs.len() + ineqs.len() > MAX_ROWS {
        return None;
    }
    let obj = match &p.target {
        Some((_, terms, den)) => Some(affine_from_terms(terms, den, n)?),
        None => None,
    };
    Some(LinearSystem {
        n,
        is_int,
        eqs,
        ineqs,
        obj,
    })
}

fn combine_rows(
    sys: &LinearSystem,
    cuts: &[(Vec<Q>, Q)],
    eq_mults: &[String],
    ineq_mults: &[String],
    cut_mults: &[String],
    left: &mut usize,
) -> Result<(Vec<Q>, Q)> {
    if eq_mults.len() != sys.eqs.len()
        || ineq_mults.len() != sys.ineqs.len()
        || cut_mults.len() != cuts.len()
    {
        return Err("MILP multiplier length mismatch".into());
    }
    spend(
        left,
        1 + (sys.eqs.len() + sys.ineqs.len() + cuts.len()) * sys.n / 8,
    )?;
    let mut lhs = vec![Q::zero(); sys.n];
    let mut rhs = Q::zero();
    for (w_str, (a, b)) in eq_mults.iter().zip(&sys.eqs) {
        let w = number(w_str)?;
        if w.is_zero() {
            continue;
        }
        for (o, ai) in lhs.iter_mut().zip(a) {
            *o += &w * ai;
        }
        rhs += &w * b;
    }
    for (w_str, (a, b)) in ineq_mults.iter().zip(&sys.ineqs) {
        let w = number(w_str)?;
        if w.is_negative() {
            return Err("negative inequality multiplier in MILP proof".into());
        }
        if w.is_zero() {
            continue;
        }
        for (o, ai) in lhs.iter_mut().zip(a) {
            *o += &w * ai;
        }
        rhs += &w * b;
    }
    for (w_str, (a, b)) in cut_mults.iter().zip(cuts) {
        let w = number(w_str)?;
        if w.is_negative() {
            return Err("negative cut multiplier in MILP proof".into());
        }
        if w.is_zero() {
            continue;
        }
        for (o, ai) in lhs.iter_mut().zip(a) {
            *o += &w * ai;
        }
        rhs += &w * b;
    }
    Ok((lhs, rhs))
}

impl MilpNode {
    fn count(&self) -> usize {
        match self {
            MilpNode::Dual { .. } => 1,
            MilpNode::Cut { child, .. } => 1 + child.count(),
            MilpNode::Branch { left, right, .. } => 1 + left.count() + right.count(),
        }
    }

    fn verify(
        &self,
        sys: &LinearSystem,
        goal: Option<(&[Q], &Q)>,
        cuts: &mut Vec<(Vec<Q>, Q)>,
        depth: usize,
        left: &mut usize,
    ) -> Result<()> {
        if depth > MAX_DEPTH + 8 {
            return Err("MILP proof depth limit".into());
        }
        match self {
            MilpNode::Dual {
                eq_mults,
                ineq_mults,
                cut_mults,
            } => {
                let (lhs, rhs) = combine_rows(sys, cuts, eq_mults, ineq_mults, cut_mults, left)?;
                match goal {
                    None => {
                        if lhs.iter().any(|v| !v.is_zero()) || !rhs.is_positive() {
                            return Err("invalid Farkas infeasibility leaf".into());
                        }
                    }
                    Some((c, bound)) => {
                        let infeasible_leaf = lhs.iter().all(Zero::is_zero) && rhs.is_positive();
                        let bound_leaf = lhs == c && &rhs >= bound;
                        if !infeasible_leaf && !bound_leaf {
                            return Err("invalid MILP dual bound leaf".into());
                        }
                    }
                }
                Ok(())
            }
            MilpNode::Cut {
                eq_mults,
                ineq_mults,
                cut_mults,
                child,
            } => {
                let (lhs, rhs) = combine_rows(sys, cuts, eq_mults, ineq_mults, cut_mults, left)?;
                for (i, coeff) in lhs.iter().enumerate() {
                    if sys.is_int[i] {
                        if !coeff.is_integer() {
                            return Err("Chvatal-Gomory cut integer coeff is fractional".into());
                        }
                    } else if !coeff.is_zero() {
                        return Err("Chvatal-Gomory cut involves continuous variable".into());
                    }
                }
                let strengthened = rhs.ceil();
                cuts.push((lhs, strengthened));
                let res = child.verify(sys, goal, cuts, depth + 1, left);
                cuts.pop();
                res
            }
            MilpNode::Branch {
                var,
                floor,
                left: left_child,
                right: right_child,
            } => {
                if *var >= sys.n || !sys.is_int[*var] {
                    return Err("invalid branch variable".into());
                }
                let k = parse_int(floor)?;
                let mut a_lo = vec![Q::zero(); sys.n];
                a_lo[*var] = -Q::one();
                cuts.push((a_lo, Q::from_integer(-&k)));
                let r1 = left_child.verify(sys, goal, cuts, depth + 1, left);
                cuts.pop();
                r1?;
                let mut a_hi = vec![Q::zero(); sys.n];
                a_hi[*var] = Q::one();
                cuts.push((a_hi, Q::from_integer(k + Int::one())));
                let r2 = right_child.verify(sys, goal, cuts, depth + 1, left);
                cuts.pop();
                r2
            }
        }
    }

    fn emit_lean(
        &self,
        sys: &LinearSystem,
        cuts: &mut Vec<(Vec<Q>, Q)>,
        indent: usize,
        id: &mut usize,
        out: &mut String,
    ) -> Result<()> {
        let pad = " ".repeat(indent);
        match self {
            MilpNode::Dual { .. } => {
                writeln!(out, "{pad}omega").unwrap();
                Ok(())
            }
            MilpNode::Cut {
                eq_mults,
                ineq_mults,
                cut_mults,
                child,
            } => {
                let mut dummy = usize::MAX;
                let (lhs, rhs) =
                    combine_rows(sys, cuts, eq_mults, ineq_mults, cut_mults, &mut dummy)?;
                let rhs_ceil = rhs.ceil();
                let my_id = *id;
                *id += 1;
                let lhs_str = render_int_linear(&lhs);
                writeln!(
                    out,
                    "{pad}have hcut{my_id} : {lhs_str} ≥ ({} : Int) := by omega",
                    rhs_ceil.to_integer()
                )
                .unwrap();
                cuts.push((lhs, rhs_ceil));
                let res = child.emit_lean(sys, cuts, indent, id, out);
                cuts.pop();
                res
            }
            MilpNode::Branch {
                var,
                floor,
                left,
                right,
            } => {
                let k = parse_int(floor)?;
                let k1 = &k + Int::one();
                let my_id = *id;
                *id += 1;
                writeln!(
                    out,
                    "{pad}rcases (show v{var} ≤ ({k} : Int) ∨ v{var} ≥ ({k1} : Int) by omega) with hb{my_id} | hb{my_id}"
                )
                .unwrap();
                writeln!(out, "{pad}·").unwrap();
                let mut a_lo = vec![Q::zero(); sys.n];
                a_lo[*var] = -Q::one();
                cuts.push((a_lo, Q::from_integer(-&k)));
                left.emit_lean(sys, cuts, indent + 2, id, out)?;
                cuts.pop();
                writeln!(out, "{pad}·").unwrap();
                let mut a_hi = vec![Q::zero(); sys.n];
                a_hi[*var] = Q::one();
                cuts.push((a_hi, Q::from_integer(k1)));
                right.emit_lean(sys, cuts, indent + 2, id, out)?;
                cuts.pop();
                Ok(())
            }
        }
    }
}

fn render_int_linear(a: &[Q]) -> String {
    let mut parts = Vec::new();
    for (i, c) in a.iter().enumerate() {
        if !c.is_zero() {
            parts.push(format!("({} : Int) * v{i}", c.to_integer()));
        }
    }
    if parts.is_empty() {
        "(0 : Int)".into()
    } else {
        parts.join(" + ")
    }
}

fn render_expr_int(e: &Expr, prefix: &str) -> Result<String> {
    match e {
        Expr::Number(q) if q.is_integer() => Ok(format!("({} : Int)", q.to_integer())),
        Expr::Variable(i) => Ok(format!("{prefix}{i}")),
        Expr::Apply(op @ ('+' | '-' | '*'), a, b) => Ok(format!(
            "({} {op} {})",
            render_expr_int(a, prefix)?,
            render_expr_int(b, prefix)?
        )),
        Expr::Power(a, k) => Ok(format!("({} ^ {k})", render_expr_int(a, prefix)?)),
        _ => Err("MILP proof with rational coefficients has no Lean export".into()),
    }
}

impl MilpProof {
    pub(super) fn verify(&self, p: &Problem, answer: &Answer, left: &mut usize) -> Result<()> {
        let sys = extract_system(p).ok_or("invalid MILP problem")?;
        if self.node.count() + self.upper.as_ref().map_or(0, MilpNode::count) > MAX_NODES * 2 {
            return Err(LIMIT.into());
        }
        let mut cuts = Vec::new();
        match (p.task, answer) {
            (Goal::Impossible, Answer::Empty) => {
                if self.upper.is_some() {
                    return Err("unexpected upper MILP proof".into());
                }
                self.node.verify(&sys, None, &mut cuts, 0, left)
            }
            (
                Goal::Minimum | Goal::Maximum,
                Answer::Extremum {
                    value,
                    example,
                    identity: None,
                },
            ) => {
                if self.upper.is_some() {
                    return Err("unexpected upper MILP proof".into());
                }
                let (c, c0) = sys.obj.as_ref().ok_or("missing MILP objective")?;
                let val_q = number(value)?;
                // Verify example satisfies all equations, guards, and achieves value!
                if !p.witnessed(example, left)? {
                    return Err("invalid MILP witness".into());
                }
                let pt: Vec<Q> = p
                    .vars
                    .iter()
                    .map(|k| number(example.get(k).ok_or("missing MILP coordinate")?))
                    .collect::<Result<_>>()?;
                let got: Q = c.iter().zip(&pt).map(|(ci, xi)| ci * xi).sum::<Q>() + c0;
                if got != val_q {
                    return Err("MILP witness objective mismatch".into());
                }
                if p.task == Goal::Minimum {
                    let bound = &val_q - c0;
                    self.node
                        .verify(&sys, Some((c, &bound)), &mut cuts, 0, left)
                } else {
                    let neg_c: Vec<Q> = c.iter().map(|v| -v).collect();
                    let bound = c0 - &val_q;
                    self.node
                        .verify(&sys, Some((&neg_c, &bound)), &mut cuts, 0, left)
                }
            }
            (Goal::Determine, Answer::Determined { value, example }) => {
                let upper = self.upper.as_ref().ok_or("missing upper MILP proof")?;
                let (c, c0) = sys.obj.as_ref().ok_or("missing MILP objective")?;
                let val_q = number(value)?;
                if !p.witnessed(example, left)? {
                    return Err("invalid MILP witness".into());
                }
                let pt: Vec<Q> = p
                    .vars
                    .iter()
                    .map(|k| number(example.get(k).ok_or("missing MILP coordinate")?))
                    .collect::<Result<_>>()?;
                let got: Q = c.iter().zip(&pt).map(|(ci, xi)| ci * xi).sum::<Q>() + c0;
                if got != val_q {
                    return Err("MILP determined witness mismatch".into());
                }
                let lo = &val_q - c0;
                self.node.verify(&sys, Some((c, &lo)), &mut cuts, 0, left)?;
                let neg_c: Vec<Q> = c.iter().map(|v| -v).collect();
                let hi = c0 - &val_q;
                upper.verify(&sys, Some((&neg_c, &hi)), &mut cuts, 0, left)
            }
            _ => Err("MILP proof answer mismatch".into()),
        }
    }

    pub(super) fn lean(&self, p: &Problem, answer: &Answer, _left: &mut usize) -> Result<String> {
        let sys = extract_system(p).ok_or("MILP proof has no Lean export")?;
        if !sys.is_int.iter().all(|&b| b) {
            return Err("mixed-integer MILP proof has no Lean export".into());
        }
        if self.node.count() + self.upper.as_ref().map_or(0, MilpNode::count) > MAX_LEAN_NODES {
            return Err("Lean table limit".into());
        }
        let n = p.vars.len();
        let vars = (0..n)
            .map(|i| format!("v{i}"))
            .collect::<Vec<_>>()
            .join(" ");
        let wvars = (0..n)
            .map(|i| format!("w{i}"))
            .collect::<Vec<_>>()
            .join(" ");
        let mut conds_v = Vec::new();
        let mut conds_w = Vec::new();
        let mut drop_hyps = Vec::new();
        for e in &p.original {
            conds_v.push(format!("{} = 0", render_expr_int(e, "v")?));
            conds_w.push(format!("{} = 0", render_expr_int(e, "w")?));
        }
        for g in &p.guards {
            if g.whole().is_some() {
                continue;
            }
            let Some((e, Some(strict))) = g.row() else {
                return Err("MILP guard has no Lean export".into());
            };
            let (terms, den) = g.finite();
            if affine_from_terms(terms, den, n).is_none() {
                drop_hyps.push(format!("h{}", conds_v.len()));
            }
            let op = if strict { ">" } else { "≥" };
            conds_v.push(format!("{} {op} 0", render_expr_int(e, "v")?));
            conds_w.push(format!("{} {op} 0", render_expr_int(e, "w")?));
        }
        let clear_line = if drop_hyps.is_empty() {
            String::new()
        } else {
            format!("clear {}\n", drop_hyps.join(" "))
        };
        let hyps_v = if conds_v.is_empty() {
            "True".into()
        } else {
            conds_v.join(" ∧ ")
        };
        let hyps_w = if conds_w.is_empty() {
            "True".into()
        } else {
            conds_w.join(" ∧ ")
        };
        let hnames: Vec<String> = (0..conds_v.len().max(1)).map(|i| format!("h{i}")).collect();
        let split_hyps = if hnames.len() == 1 {
            format!("intro {}", hnames[0])
        } else {
            format!("rintro ⟨{}⟩", hnames.join(", "))
        };
        let mut cuts = Vec::new();
        let mut id = 0usize;
        let (params, claim, proof) = match (p.task, answer) {
            (Goal::Impossible, Answer::Empty) => {
                let mut body = String::new();
                writeln!(body, "  {split_hyps}").unwrap();
                if !clear_line.is_empty() {
                    write!(body, "  {clear_line}").unwrap();
                }
                self.node
                    .emit_lean(&sys, &mut cuts, 2, &mut id, &mut body)?;
                (
                    format!(" ({vars} : Int)"),
                    format!("({hyps_v}) → False"),
                    format!("by\n{body}"),
                )
            }
            (Goal::Minimum | Goal::Maximum, Answer::Extremum { value, example, .. }) => {
                let val_z = parse_int(value)?;
                let obj_e = &p.target.as_ref().ok_or("MILP proof has no Lean export")?.0;
                let obj_v = render_expr_int(obj_e, "v")?;
                let obj_w = render_expr_int(obj_e, "w")?;
                let cmp = if p.task == Goal::Minimum {
                    "≥"
                } else {
                    "≤"
                };
                let wit: Vec<String> = p
                    .vars
                    .iter()
                    .map(|k| Ok(format!("({} : Int)", parse_int(&example[k])?)))
                    .collect::<Result<_>>()?;
                let mut body = String::new();
                writeln!(body, "  constructor").unwrap();
                writeln!(body, "  · intro {vars}").unwrap();
                writeln!(body, "    {split_hyps}").unwrap();
                if !clear_line.is_empty() {
                    write!(body, "    {clear_line}").unwrap();
                }
                self.node
                    .emit_lean(&sys, &mut cuts, 4, &mut id, &mut body)?;
                writeln!(body, "  · refine ⟨{}, ?_⟩", wit.join(", ")).unwrap();
                writeln!(body, "    decide").unwrap();
                (
                    String::new(),
                    format!(
                        "(∀ {vars} : Int, ({hyps_v}) → {obj_v} {cmp} ({val_z} : Int)) ∧ (∃ {wvars} : Int, ({hyps_w}) ∧ {obj_w} = ({val_z} : Int))"
                    ),
                    format!("by\n{body}"),
                )
            }
            (Goal::Determine, Answer::Determined { value, example }) => {
                let val_z = parse_int(value)?;
                let upper = self.upper.as_ref().ok_or("MILP proof has no Lean export")?;
                let obj_e = &p.target.as_ref().ok_or("MILP proof has no Lean export")?.0;
                let obj_v = render_expr_int(obj_e, "v")?;
                let wit: Vec<String> = p
                    .vars
                    .iter()
                    .map(|k| Ok(format!("({} : Int)", parse_int(&example[k])?)))
                    .collect::<Result<_>>()?;
                let mut body = String::new();
                writeln!(body, "  constructor").unwrap();
                writeln!(body, "  · intro {vars}").unwrap();
                writeln!(body, "    {split_hyps}").unwrap();
                if !clear_line.is_empty() {
                    write!(body, "    {clear_line}").unwrap();
                }
                writeln!(body, "    have hlo : {obj_v} ≥ ({val_z} : Int) := by").unwrap();
                self.node
                    .emit_lean(&sys, &mut cuts, 6, &mut id, &mut body)?;
                writeln!(body, "    have hhi : {obj_v} ≤ ({val_z} : Int) := by").unwrap();
                upper.emit_lean(&sys, &mut cuts, 6, &mut id, &mut body)?;
                writeln!(body, "    omega").unwrap();
                writeln!(body, "  · refine ⟨{}, ?_⟩", wit.join(", ")).unwrap();
                writeln!(body, "    decide").unwrap();
                (
                    String::new(),
                    format!(
                        "(∀ {vars} : Int, ({hyps_v}) → {obj_v} = ({val_z} : Int)) ∧ (∃ {wvars} : Int, ({hyps_w}))"
                    ),
                    format!("by\n{body}"),
                )
            }
            _ => return Err("MILP proof has no Lean export".into()),
        };
        let theorem = p.theorem(&params, &claim, &proof);
        Ok(format!(
            "import Std\nset_option maxHeartbeats 8000000\n{theorem}\n#print axioms certified\n"
        ))
    }
}

#[derive(Debug)]
enum LpResult {
    Optimal {
        point: Vec<Q>,
        value: Q,
        eq_mults: Vec<Q>,
        ineq_mults: Vec<Q>,
    },
    Infeasible {
        eq_mults: Vec<Q>,
        ineq_mults: Vec<Q>,
    },
    Unbounded,
}

struct Simplex {
    rows: Vec<Vec<Q>>,
    basic: Vec<usize>,
    free: Vec<usize>,
    m: usize,
    n_orig: usize,
}

impl Simplex {
    fn pivot(&mut self, i: usize, j: usize, left: &mut usize) -> Result<()> {
        let cols = self.free.len();
        spend(left, 1 + (cols + 1 + self.rows.len()) / 8)?;
        let (before, tail) = self.rows.split_at_mut(i);
        let (piv, after) = tail.split_first_mut().unwrap();
        let p = std::mem::replace(&mut piv[j], Q::one());
        let mut active = Vec::new();
        for (k, v) in piv.iter_mut().enumerate() {
            if !v.is_zero() {
                *v /= &p;
                if v.numer().bits() > 1024 || v.denom().bits() > 1024 {
                    return Err(LIMIT.into());
                }
                active.push(k);
            }
        }
        for r in before.iter_mut().chain(after) {
            if r[j].is_zero() {
                continue;
            }
            spend(left, 1 + active.len() / 8)?;
            let a = std::mem::take(&mut r[j]);
            for &k in &active {
                r[k] -= &a * &piv[k];
            }
        }
        std::mem::swap(&mut self.basic[i], &mut self.free[j]);
        Ok(())
    }

    fn improve(&mut self, obj: usize, allow_art: bool, left: &mut usize) -> Result<bool> {
        let cols = self.free.len();
        loop {
            spend(left, 1 + cols / 8)?;
            let enter = (0..cols)
                .filter(|&j| {
                    (allow_art || self.free[j] < self.n_orig) && self.rows[obj][j].is_negative()
                })
                .min_by_key(|&j| self.free[j]);
            let Some(j) = enter else {
                return Ok(true);
            };
            let leave = (0..self.m)
                .filter(|&i| self.rows[i][j].is_positive())
                .map(|i| (&self.rows[i][cols] / &self.rows[i][j], self.basic[i], i))
                .min();
            let Some((_, _, i)) = leave else {
                return Ok(false);
            };
            self.pivot(i, j, left)?;
        }
    }
}

fn solve_lp(
    n: usize,
    eqs: &[(Vec<Q>, Q)],
    ineqs: &[(Vec<Q>, Q)],
    cost: &[Q],
    left: &mut usize,
) -> Result<LpResult> {
    let m_e = eqs.len();
    let m_i = ineqs.len();
    let m = m_e + m_i;
    let n_orig = 2 * n + m_i;
    let mut rows = Vec::with_capacity(m + 2);
    let mut flipped = Vec::with_capacity(m);
    for (a, b) in eqs {
        let mut r = vec![Q::zero(); n_orig + 1];
        for i in 0..n {
            r[i] = a[i].clone();
            r[n + i] = -&a[i];
        }
        r[n_orig] = b.clone();
        let neg = r[n_orig].is_negative();
        if neg {
            for v in &mut r {
                *v = -std::mem::take(v);
            }
        }
        flipped.push(neg);
        rows.push(r);
    }
    for (j, (a, b)) in ineqs.iter().enumerate() {
        let mut r = vec![Q::zero(); n_orig + 1];
        for i in 0..n {
            r[i] = a[i].clone();
            r[n + i] = -&a[i];
        }
        r[2 * n + j] = -Q::one();
        r[n_orig] = b.clone();
        let neg = r[n_orig].is_negative();
        if neg {
            for v in &mut r {
                *v = -std::mem::take(v);
            }
        }
        flipped.push(neg);
        rows.push(r);
    }
    let mut phase1 = vec![Q::zero(); n_orig + 1];
    for r in &rows {
        for (p, v) in phase1.iter_mut().zip(r) {
            *p -= v;
        }
    }
    let mut phase2 = vec![Q::zero(); n_orig + 1];
    for i in 0..n {
        phase2[i] = cost[i].clone();
        phase2[n + i] = -&cost[i];
    }
    rows.push(phase1);
    rows.push(phase2);
    let mut sim = Simplex {
        rows,
        basic: (n_orig..n_orig + m).collect(),
        free: (0..n_orig).collect(),
        m,
        n_orig,
    };
    if !sim.improve(m, false, left)? {
        return Ok(LpResult::Unbounded);
    }
    if !sim.rows[m][n_orig].is_zero() {
        let mut w = vec![Q::one(); m];
        for (j, &id) in sim.free.iter().enumerate() {
            if id >= n_orig {
                w[id - n_orig] = Q::one() - &sim.rows[m][j];
            }
        }
        let mut eq_mults = Vec::with_capacity(m_e);
        let mut ineq_mults = Vec::with_capacity(m_i);
        for k in 0..m {
            let wk = if flipped[k] { -&w[k] } else { w[k].clone() };
            if k < m_e {
                eq_mults.push(wk);
            } else {
                ineq_mults.push(wk);
            }
        }
        return Ok(LpResult::Infeasible {
            eq_mults,
            ineq_mults,
        });
    }
    for i in 0..m {
        if sim.basic[i] >= n_orig {
            if let Some(j) =
                (0..n_orig).find(|&j| sim.free[j] < n_orig && !sim.rows[i][j].is_zero())
            {
                sim.pivot(i, j, left)?;
            }
        }
    }
    if !sim.improve(m + 1, false, left)? {
        return Ok(LpResult::Unbounded);
    }
    let mut y = vec![Q::zero(); n_orig];
    for (i, &id) in sim.basic.iter().enumerate() {
        if id < n_orig {
            y[id] = sim.rows[i][n_orig].clone();
        }
    }
    let point: Vec<Q> = (0..n).map(|i| &y[i] - &y[n + i]).collect();
    let value: Q = cost.iter().zip(&point).map(|(c, x)| c * x).sum();
    let mut w = vec![Q::zero(); m];
    for (j, &id) in sim.free.iter().enumerate() {
        if id >= n_orig {
            w[id - n_orig] = -&sim.rows[m + 1][j];
        }
    }
    let mut eq_mults = Vec::with_capacity(m_e);
    let mut ineq_mults = Vec::with_capacity(m_i);
    for k in 0..m {
        let wk = if flipped[k] { -&w[k] } else { w[k].clone() };
        if k < m_e {
            eq_mults.push(wk);
        } else {
            ineq_mults.push(wk);
        }
    }
    Ok(LpResult::Optimal {
        point,
        value,
        eq_mults,
        ineq_mults,
    })
}

/// Fast row-GCD lattice infeasibility check for equality rows over integer vars.
fn lattice_infeasible(sys: &LinearSystem) -> Option<MilpNode> {
    for (idx, (a, b)) in sys.eqs.iter().enumerate() {
        if a.iter()
            .enumerate()
            .any(|(i, c)| !c.is_zero() && !sys.is_int[i])
        {
            continue;
        }
        let scale = a.iter().fold(Int::one(), |acc, q| acc.lcm(q.denom()));
        let a_int: Vec<Int> = a.iter().map(|q| (q * &scale).to_integer()).collect();
        let g = a_int.iter().fold(Int::zero(), |acc, v| acc.gcd(v));
        if g.is_zero() {
            continue;
        }
        let rhs_div = (b * &scale) / Q::from_integer(g.clone());
        if !rhs_div.is_integer() {
            let mult = Q::new(scale, g);
            let mut cut_eq = vec!["0".to_string(); sys.eqs.len()];
            cut_eq[idx] = mult.to_string();
            let mut leaf_eq = vec!["0".to_string(); sys.eqs.len()];
            leaf_eq[idx] = (-mult).to_string();
            return Some(MilpNode::Cut {
                eq_mults: cut_eq,
                ineq_mults: vec!["0".to_string(); sys.ineqs.len()],
                cut_mults: vec![],
                child: Box::new(MilpNode::Dual {
                    eq_mults: leaf_eq,
                    ineq_mults: vec!["0".to_string(); sys.ineqs.len()],
                    cut_mults: vec!["1".into()],
                }),
            });
        }
    }
    None
}

type RootCut = (Vec<String>, Vec<String>, Vec<String>, Vec<Q>, Q);

/// Collect strengthening row-GCD Chvátal-Gomory cuts on pure-integer inequality rows
/// where `gcd(a) > 0` and `b / gcd(a)` is fractional (e.g. `2x + 2y >= 3` -> `x + y >= 2`).
fn root_ineq_gcd_cuts(sys: &LinearSystem) -> Vec<RootCut> {
    let mut out: Vec<RootCut> = Vec::new();
    for (idx, (a, b)) in sys.ineqs.iter().enumerate() {
        if a.iter()
            .enumerate()
            .any(|(i, c)| !c.is_zero() && !sys.is_int[i])
        {
            continue;
        }
        let scale = a.iter().fold(Int::one(), |acc, q| acc.lcm(q.denom()));
        let a_int: Vec<Int> = a.iter().map(|q| (q * &scale).to_integer()).collect();
        let g = a_int.iter().fold(Int::zero(), |acc, v| acc.gcd(v));
        if g.is_zero() {
            continue;
        }
        let rhs_div = (b * &scale) / Q::from_integer(g.clone());
        if !rhs_div.is_integer() {
            let mult = Q::new(scale, g.clone());
            let lhs: Vec<Q> = a_int.iter().map(|v| Q::from_integer(v / &g)).collect();
            let rhs_ceil = rhs_div.ceil();
            let eq_m = vec!["0".to_string(); sys.eqs.len()];
            let mut ineq_m = vec!["0".to_string(); sys.ineqs.len()];
            ineq_m[idx] = mult.to_string();
            let cut_m = vec!["0".to_string(); out.len()];
            out.push((eq_m, ineq_m, cut_m, lhs, rhs_ceil));
            if out.len() >= 12 {
                break;
            }
        }
    }
    out
}

fn wrap_root_cuts(root_cuts: &[RootCut], mut node: MilpNode) -> MilpNode {
    for (eq_m, ineq_m, cut_m, _, _) in root_cuts.iter().rev() {
        node = MilpNode::Cut {
            eq_mults: eq_m.clone(),
            ineq_mults: ineq_m.clone(),
            cut_mults: cut_m.clone(),
            child: Box::new(node),
        };
    }
    node
}

enum BabOutcome {
    Proved(MilpNode),
    Witness(Vec<Q>),
    Aborted,
}

#[allow(clippy::too_many_arguments)]
fn bab_search(
    sys: &LinearSystem,
    cost: &[Q],
    find_witness_only: bool,
    cuts: &mut Vec<(Vec<Q>, Q)>,
    best: &mut Option<(Q, Vec<Q>)>,
    nodes_left: &mut usize,
    depth: usize,
    left: &mut usize,
) -> Result<BabOutcome> {
    if *nodes_left == 0 || depth > MAX_DEPTH {
        return Ok(BabOutcome::Aborted);
    }
    *nodes_left -= 1;
    let mut all_ineqs = sys.ineqs.clone();
    all_ineqs.extend(cuts.iter().cloned());
    let m_base = sys.ineqs.len();
    let res = match solve_lp(sys.n, &sys.eqs, &all_ineqs, cost, left) {
        Ok(r) => r,
        Err(e) if e == "budget exhausted" => return Err(e),
        Err(_) => return Ok(BabOutcome::Aborted),
    };
    let to_strs = |v: &[Q]| v.iter().map(ToString::to_string).collect::<Vec<_>>();
    match res {
        LpResult::Unbounded => Ok(BabOutcome::Aborted),
        LpResult::Infeasible {
            eq_mults,
            ineq_mults,
        } => Ok(BabOutcome::Proved(MilpNode::Dual {
            eq_mults: to_strs(&eq_mults),
            ineq_mults: to_strs(&ineq_mults[..m_base]),
            cut_mults: to_strs(&ineq_mults[m_base..]),
        })),
        LpResult::Optimal {
            point,
            value,
            eq_mults,
            ineq_mults,
        } => {
            // Check integrality of all integer coordinates.
            let frac_var = (0..sys.n)
                .filter(|&i| sys.is_int[i] && !point[i].is_integer())
                .min_by(|&i, &j| {
                    let dist = |x: &Q| {
                        let f = x - x.floor();
                        let half = Q::new(Int::one(), Int::from(2));
                        (f - half).abs()
                    };
                    dist(&point[i]).cmp(&dist(&point[j])).then(i.cmp(&j))
                });
            if find_witness_only {
                if frac_var.is_none() {
                    return Ok(BabOutcome::Witness(point));
                }
            } else {
                // Check pruning by incumbent.
                if let Some((best_val, _)) = best.as_ref() {
                    if &value >= best_val {
                        return Ok(BabOutcome::Proved(MilpNode::Dual {
                            eq_mults: to_strs(&eq_mults),
                            ineq_mults: to_strs(&ineq_mults[..m_base]),
                            cut_mults: to_strs(&ineq_mults[m_base..]),
                        }));
                    }
                }
                // Objective Chvátal-Gomory cut if cost is pure integer on integer vars!
                let cost_int = cost.iter().enumerate().all(|(i, c)| {
                    if sys.is_int[i] {
                        c.is_integer()
                    } else {
                        c.is_zero()
                    }
                });
                if cost_int && !value.is_integer() {
                    if let Some((best_val, _)) = best.as_ref() {
                        if &value.ceil() >= best_val {
                            let mut leaf_cuts = vec!["0".to_string(); cuts.len() + 1];
                            leaf_cuts[cuts.len()] = "1".into();
                            return Ok(BabOutcome::Proved(MilpNode::Cut {
                                eq_mults: to_strs(&eq_mults),
                                ineq_mults: to_strs(&ineq_mults[..m_base]),
                                cut_mults: to_strs(&ineq_mults[m_base..]),
                                child: Box::new(MilpNode::Dual {
                                    eq_mults: vec!["0".to_string(); sys.eqs.len()],
                                    ineq_mults: vec!["0".to_string(); m_base],
                                    cut_mults: leaf_cuts,
                                }),
                            }));
                        }
                    } else if cuts.len() < 16 {
                        let rhs_ceil = value.ceil();
                        cuts.push((cost.to_vec(), rhs_ceil));
                        let sub = bab_search(
                            sys,
                            cost,
                            find_witness_only,
                            cuts,
                            best,
                            nodes_left,
                            depth + 1,
                            left,
                        )?;
                        cuts.pop();
                        return match sub {
                            BabOutcome::Proved(child) => Ok(BabOutcome::Proved(MilpNode::Cut {
                                eq_mults: to_strs(&eq_mults),
                                ineq_mults: to_strs(&ineq_mults[..m_base]),
                                cut_mults: to_strs(&ineq_mults[m_base..]),
                                child: Box::new(child),
                            })),
                            other => Ok(other),
                        };
                    }
                }
                if frac_var.is_none() {
                    let is_better = best.as_ref().is_none_or(|(b, _)| &value < b);
                    if is_better {
                        *best = Some((value, point));
                    }
                    return Ok(BabOutcome::Proved(MilpNode::Dual {
                        eq_mults: to_strs(&eq_mults),
                        ineq_mults: to_strs(&ineq_mults[..m_base]),
                        cut_mults: to_strs(&ineq_mults[m_base..]),
                    }));
                }
            }
            let v = frac_var.unwrap();
            let fl = point[v].floor().to_integer();
            // Branch 1: x[v] <= fl  (-x[v] >= -fl)
            let mut a_lo = vec![Q::zero(); sys.n];
            a_lo[v] = -Q::one();
            cuts.push((a_lo, Q::from_integer(-&fl)));
            let left_res = bab_search(
                sys,
                cost,
                find_witness_only,
                cuts,
                best,
                nodes_left,
                depth + 1,
                left,
            )?;
            cuts.pop();
            let left_node = match left_res {
                BabOutcome::Proved(n) => n,
                other => return Ok(other),
            };
            // Branch 2: x[v] >= fl + 1
            let mut a_hi = vec![Q::zero(); sys.n];
            a_hi[v] = Q::one();
            cuts.push((a_hi, Q::from_integer(&fl + Int::one())));
            let right_res = bab_search(
                sys,
                cost,
                find_witness_only,
                cuts,
                best,
                nodes_left,
                depth + 1,
                left,
            )?;
            cuts.pop();
            let right_node = match right_res {
                BabOutcome::Proved(n) => n,
                other => return Ok(other),
            };
            Ok(BabOutcome::Proved(MilpNode::Branch {
                var: v,
                floor: fl.to_string(),
                left: Box::new(left_node),
                right: Box::new(right_node),
            }))
        }
    }
}

/// Attempt exact MILP discovery under `Rule::IntegerProgram`.
pub(super) fn solve(p: &Problem, left: &mut usize) -> Result<Option<(Answer, Option<Projection>)>> {
    let Some(sys) = extract_system(p) else {
        return Ok(None);
    };
    if !may(Rule::IntegerProgram) {
        return Ok(None);
    }
    let to_map = |pt: &[Q]| -> BTreeMap<String, String> {
        p.vars
            .iter()
            .cloned()
            .zip(pt.iter().map(ToString::to_string))
            .collect()
    };
    let root_cuts = root_ineq_gcd_cuts(&sys);
    let init_cuts = || -> Vec<(Vec<Q>, Q)> {
        root_cuts
            .iter()
            .map(|(_, _, _, a, b)| (a.clone(), b.clone()))
            .collect()
    };
    match p.task {
        Goal::Impossible => {
            if let Some(node) = lattice_infeasible(&sys) {
                let proof = MilpProof { node, upper: None };
                let ans = Answer::Empty;
                proof.verify(p, &ans, left)?;
                return Ok(Some((
                    ans,
                    Some(Projection {
                        milp: Some(Box::new(proof)),
                        ..Projection::default()
                    }),
                )));
            }
            let cost = vec![Q::zero(); sys.n];
            let mut cuts = init_cuts();
            let mut best = None;
            let mut nodes = MAX_NODES;
            match bab_search(&sys, &cost, true, &mut cuts, &mut best, &mut nodes, 0, left)? {
                BabOutcome::Witness(pt) => {
                    let values = to_map(&pt);
                    if p.witnessed(&values, left)? {
                        return Ok(Some((Answer::Witness { values }, None)));
                    }
                    Ok(None)
                }
                BabOutcome::Proved(node) => {
                    let proof = MilpProof {
                        node: wrap_root_cuts(&root_cuts, node),
                        upper: None,
                    };
                    let ans = Answer::Empty;
                    proof.verify(p, &ans, left)?;
                    Ok(Some((
                        ans,
                        Some(Projection {
                            milp: Some(Box::new(proof)),
                            ..Projection::default()
                        }),
                    )))
                }
                BabOutcome::Aborted => Ok(None),
            }
        }
        Goal::Minimum | Goal::Maximum => {
            let Some((c, c0)) = sys.obj.as_ref() else {
                return Ok(None);
            };
            let cost: Vec<Q> = if p.task == Goal::Minimum {
                c.clone()
            } else {
                c.iter().map(|v| -v).collect()
            };
            let mut cuts = init_cuts();
            let mut best = None;
            let mut nodes = MAX_NODES;
            match bab_search(
                &sys, &cost, false, &mut cuts, &mut best, &mut nodes, 0, left,
            )? {
                BabOutcome::Proved(node) => {
                    let Some((best_cost, pt)) = best else {
                        return Ok(None);
                    };
                    let val = if p.task == Goal::Minimum {
                        best_cost + c0
                    } else {
                        c0 - best_cost
                    };
                    let ans = Answer::Extremum {
                        value: val.to_string(),
                        example: to_map(&pt),
                        identity: None,
                    };
                    let proof = MilpProof {
                        node: wrap_root_cuts(&root_cuts, node),
                        upper: None,
                    };
                    proof.verify(p, &ans, left)?;
                    Ok(Some((
                        ans,
                        Some(Projection {
                            milp: Some(Box::new(proof)),
                            ..Projection::default()
                        }),
                    )))
                }
                _ => Ok(None),
            }
        }
        Goal::Determine => {
            let Some((c, c0)) = sys.obj.as_ref() else {
                return Ok(None);
            };
            let mut cuts = init_cuts();
            let mut best_lo = None;
            let mut nodes = MAX_NODES;
            let BabOutcome::Proved(lo_node) =
                bab_search(&sys, c, false, &mut cuts, &mut best_lo, &mut nodes, 0, left)?
            else {
                return Ok(None);
            };
            let Some((lo_cost, pt)) = best_lo else {
                return Ok(None);
            };
            let lo_val = lo_cost + c0;
            let neg_c: Vec<Q> = c.iter().map(|v| -v).collect();
            let mut cuts_hi = init_cuts();
            let mut best_hi = Some((c0 - &lo_val, pt.clone()));
            let mut nodes = MAX_NODES;
            let BabOutcome::Proved(hi_node) = bab_search(
                &sys,
                &neg_c,
                false,
                &mut cuts_hi,
                &mut best_hi,
                &mut nodes,
                0,
                left,
            )?
            else {
                return Ok(None);
            };
            let Some((hi_cost, _)) = best_hi else {
                return Ok(None);
            };
            let hi_val = c0 - hi_cost;
            if lo_val != hi_val {
                return Ok(None);
            }
            let ans = Answer::Determined {
                value: lo_val.to_string(),
                example: to_map(&pt),
            };
            let proof = MilpProof {
                node: wrap_root_cuts(&root_cuts, lo_node),
                upper: Some(wrap_root_cuts(&root_cuts, hi_node)),
            };
            proof.verify(p, &ans, left)?;
            Ok(Some((
                ans,
                Some(Projection {
                    milp: Some(Box::new(proof)),
                    ..Projection::default()
                }),
            )))
        }
        _ => Ok(None),
    }
}
