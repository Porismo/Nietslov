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
        let total_rows = self.rows.len();
        let (before, tail) = self.rows.split_at_mut(i);
        let (piv, after) = tail.split_first_mut().unwrap();
        let p = std::mem::replace(&mut piv[j], Q::one());
        let mut active = Vec::new();
        let mut max_bits = p.numer().bits().max(p.denom().bits()) as usize;
        for (k, v) in piv.iter_mut().enumerate() {
            if !v.is_zero() {
                *v /= &p;
                let bits = v.numer().bits().max(v.denom().bits());
                if bits > 1024 {
                    return Err(LIMIT.into());
                }
                max_bits = max_bits.max(bits as usize);
                active.push(k);
            }
        }
        let bit_factor = 1 + (max_bits / 64) * (max_bits / 64);
        spend(left, 1 + ((cols + 1 + total_rows) * bit_factor) / 8)?;
        for r in before.iter_mut().chain(after) {
            if r[j].is_zero() {
                continue;
            }
            spend(left, 1 + (active.len() * bit_factor) / 8)?;
            let a = std::mem::take(&mut r[j]);
            for &k in &active {
                r[k] -= &a * &piv[k];
            }
        }
        std::mem::swap(&mut self.basic[i], &mut self.free[j]);
        Ok(())
    }

    /// Dantzig most-negative reduced-cost pricing with automatic Bland
    /// anti-cycling fallback after degenerate stalling.
    fn improve(&mut self, obj: usize, allow_art: bool, left: &mut usize) -> Result<bool> {
        let cols = self.free.len();
        let mut stale = 0usize;
        let bland_after = 2 * self.m.max(4);
        loop {
            spend(left, 1 + cols / 8)?;
            let enter = if stale >= bland_after {
                (0..cols)
                    .filter(|&j| {
                        (allow_art || self.free[j] < self.n_orig) && self.rows[obj][j].is_negative()
                    })
                    .min_by_key(|&j| self.free[j])
            } else {
                (0..cols)
                    .filter(|&j| {
                        (allow_art || self.free[j] < self.n_orig) && self.rows[obj][j].is_negative()
                    })
                    .min_by(|&a, &b| {
                        self.rows[obj][a]
                            .cmp(&self.rows[obj][b])
                            .then(self.free[a].cmp(&self.free[b]))
                    })
            };
            let Some(j) = enter else {
                return Ok(true);
            };
            let leave = (0..self.m)
                .filter(|&i| self.rows[i][j].is_positive())
                .map(|i| (&self.rows[i][cols] / &self.rows[i][j], self.basic[i], i))
                .min();
            let Some((step, _, i)) = leave else {
                return Ok(false);
            };
            if step.is_zero() {
                stale += 1;
            } else {
                stale = 0;
            }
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
    // Detect explicit `a_i * x_i >= 0` (a_i > 0) rows to avoid doubling already
    // nonnegative variables (`natural` / `positive`), halving LP columns.
    let mut nonneg_row: Vec<Option<(usize, Q)>> = vec![None; n];
    let mut row_is_nonneg = vec![false; m_i];
    for (idx, (a, b)) in ineqs.iter().enumerate() {
        if !b.is_zero() {
            continue;
        }
        let mut nz = None;
        let mut count = 0usize;
        for (i, c) in a.iter().enumerate() {
            if !c.is_zero() {
                count += 1;
                if count > 1 {
                    break;
                }
                if c.is_positive() {
                    nz = Some((i, c.clone()));
                }
            }
        }
        if count == 1 {
            if let Some((var, coeff)) = nz {
                if nonneg_row[var].is_none() {
                    nonneg_row[var] = Some((idx, coeff));
                    row_is_nonneg[idx] = true;
                }
            }
        }
    }
    let kept_ineqs: Vec<usize> = (0..m_i).filter(|&idx| !row_is_nonneg[idx]).collect();
    let m_k = kept_ineqs.len();
    let m = m_e + m_k;
    let mut col_pos = vec![0usize; n];
    let mut col_neg: Vec<Option<usize>> = vec![None; n];
    let mut next_col = 0usize;
    for i in 0..n {
        col_pos[i] = next_col;
        next_col += 1;
        if nonneg_row[i].is_none() {
            col_neg[i] = Some(next_col);
            next_col += 1;
        }
    }
    let n_orig = next_col + m_k;
    if m == 0 {
        // Pure nonnegative bounds only: x_i >= 0 for vars with nonneg_row, free otherwise.
        if (0..n).any(|i| {
            if nonneg_row[i].is_some() {
                cost[i].is_negative()
            } else {
                !cost[i].is_zero()
            }
        }) {
            return Ok(LpResult::Unbounded);
        }
        let mut ineq_mults = vec![Q::zero(); m_i];
        for i in 0..n {
            if let Some((orig, coeff)) = &nonneg_row[i] {
                ineq_mults[*orig] = &cost[i] / coeff;
            }
        }
        return Ok(LpResult::Optimal {
            point: vec![Q::zero(); n],
            value: Q::zero(),
            eq_mults: vec![],
            ineq_mults,
        });
    }
    // Build standard-form rows `A y = b` (y >= 0) with signed RHS for `corner_best`.
    let mut std_rows = Vec::with_capacity(m);
    for (a, b) in eqs {
        let mut r = vec![Q::zero(); n_orig + 1];
        for i in 0..n {
            r[col_pos[i]] = a[i].clone();
            if let Some(cn) = col_neg[i] {
                r[cn] = -&a[i];
            }
        }
        r[n_orig] = b.clone();
        std_rows.push(r);
    }
    for (t, &orig) in kept_ineqs.iter().enumerate() {
        let (a, b) = &ineqs[orig];
        let mut r = vec![Q::zero(); n_orig + 1];
        for i in 0..n {
            r[col_pos[i]] = a[i].clone();
            if let Some(cn) = col_neg[i] {
                r[cn] = -&a[i];
            }
        }
        r[next_col + t] = -Q::one();
        r[n_orig] = b.clone();
        std_rows.push(r);
    }
    let mut std_cost = vec![Q::zero(); n_orig + 1];
    for i in 0..n {
        std_cost[col_pos[i]] = cost[i].clone();
        if let Some(cn) = col_neg[i] {
            std_cost[cn] = -&cost[i];
        }
    }
    // Helper: recover full `ineq_mults` (including eliminated `x_i >= 0` bounds).
    let finish_dual =
        |eq_mults: Vec<Q>, kept_mults: &[Q], target_cost: Option<&[Q]>| -> (Vec<Q>, Vec<Q>) {
            let mut ineq_mults = vec![Q::zero(); m_i];
            for (&orig, w) in kept_ineqs.iter().zip(kept_mults) {
                ineq_mults[orig] = w.clone();
            }
            for (i, nn) in nonneg_row.iter().enumerate() {
                let Some((orig, coeff)) = nn else {
                    continue;
                };
                let mut lhs_i = Q::zero();
                for (w, (a, _)) in eq_mults.iter().zip(eqs) {
                    if !w.is_zero() && !a[i].is_zero() {
                        lhs_i += w * &a[i];
                    }
                }
                for (&k_orig, w) in kept_ineqs.iter().zip(kept_mults) {
                    if !w.is_zero() && !ineqs[k_orig].0[i].is_zero() {
                        lhs_i += w * &ineqs[k_orig].0[i];
                    }
                }
                let diff = match target_cost {
                    Some(c) => &c[i] - lhs_i,
                    None => -lhs_i,
                };
                ineq_mults[*orig] = diff / coeff;
            }
            (eq_mults, ineq_mults)
        };
    // Fast path: float-guided Dixon p-adic LP solver (`goal_corner::best`) — zero BigRational pivots
    // for both optimal corners and certified Phase-I Farkas infeasibility!
    match super::input::corner_solve(std_rows.clone(), std_cost.clone(), left)? {
        super::input::CornerOutcome::Optimal([y, w]) => {
            let point: Vec<Q> = (0..n)
                .map(|i| match col_neg[i] {
                    Some(cn) => &y[col_pos[i]] - &y[cn],
                    None => y[col_pos[i]].clone(),
                })
                .collect();
            let value: Q = cost.iter().zip(&point).map(|(c, x)| c * x).sum();
            let (eq_mults, ineq_mults) = finish_dual(w[..m_e].to_vec(), &w[m_e..], Some(cost));
            if ineq_mults.iter().all(|v| !v.is_negative()) {
                return Ok(LpResult::Optimal {
                    point,
                    value,
                    eq_mults,
                    ineq_mults,
                });
            }
        }
        super::input::CornerOutcome::Infeasible(w) => {
            let (eq_mults, ineq_mults) = finish_dual(w[..m_e].to_vec(), &w[m_e..], None);
            if ineq_mults.iter().all(|v| !v.is_negative()) {
                return Ok(LpResult::Infeasible {
                    eq_mults,
                    ineq_mults,
                });
            }
        }
        super::input::CornerOutcome::Unsure => {}
    }
    // Exact two-phase simplex fallback (also provides Farkas proofs for Infeasible and detects Unbounded).
    let mut rows = Vec::with_capacity(m + 2);
    let mut flipped = Vec::with_capacity(m);
    for mut r in std_rows {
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
    rows.push(phase1);
    rows.push(std_cost);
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
        let mut eq_m = Vec::with_capacity(m_e);
        let mut kept_m = Vec::with_capacity(m_k);
        for k in 0..m {
            let wk = if flipped[k] { -&w[k] } else { w[k].clone() };
            if k < m_e {
                eq_m.push(wk);
            } else {
                kept_m.push(wk);
            }
        }
        let (eq_mults, ineq_mults) = finish_dual(eq_m, &kept_m, None);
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
    let point: Vec<Q> = (0..n)
        .map(|i| match col_neg[i] {
            Some(cn) => &y[col_pos[i]] - &y[cn],
            None => y[col_pos[i]].clone(),
        })
        .collect();
    let value: Q = cost.iter().zip(&point).map(|(c, x)| c * x).sum();
    let mut w = vec![Q::zero(); m];
    for (j, &id) in sim.free.iter().enumerate() {
        if id >= n_orig {
            w[id - n_orig] = -&sim.rows[m + 1][j];
        }
    }
    let mut eq_m = Vec::with_capacity(m_e);
    let mut kept_m = Vec::with_capacity(m_k);
    for k in 0..m {
        let wk = if flipped[k] { -&w[k] } else { w[k].clone() };
        if k < m_e {
            eq_m.push(wk);
        } else {
            kept_m.push(wk);
        }
    }
    let (eq_mults, ineq_mults) = finish_dual(eq_m, &kept_m, Some(cost));
    Ok(LpResult::Optimal {
        point,
        value,
        eq_mults,
        ineq_mults,
    })
}

/// Fast row-GCD + Kannan-Bachem / Chou-Collins multi-row Hermite Normal Form (HNF)
/// lattice infeasibility check for pure-integer equality systems `A x = b`.
/// Produces a 2-node Chvátal-Gomory `Cut -> Dual` certificate (exported to Lean 4.37.1).
fn lattice_infeasible(sys: &LinearSystem, left: &mut usize) -> Result<Option<MilpNode>> {
    // 1. Fast O(m*n) single-row GCD check.
    let mut pure_rows: Vec<(usize, Int, Vec<Int>, Q)> = Vec::new();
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
            return Ok(Some(MilpNode::Cut {
                eq_mults: cut_eq,
                ineq_mults: vec!["0".to_string(); sys.ineqs.len()],
                cut_mults: vec![],
                child: Box::new(MilpNode::Dual {
                    eq_mults: leaf_eq,
                    ineq_mults: vec!["0".to_string(); sys.ineqs.len()],
                    cut_mults: vec!["1".into()],
                }),
            }));
        }
        let scaled_b = b * &scale;
        pure_rows.push((idx, scale, a_int, scaled_b));
    }
    // 2. Multi-row column-HNF (Kannan-Bachem 1979 / Chou-Collins 1982) on pure-integer equalities.
    let m = pure_rows.len();
    let n = sys.n;
    if !(2..=24).contains(&m) || n > MAX_VARS {
        return Ok(None);
    }
    let mut h: Vec<Vec<Int>> = pure_rows.iter().map(|(_, _, a, _)| a.clone()).collect();
    let mut pivot_rows: Vec<usize> = Vec::new();
    let mut rank = 0usize;
    for r in 0..m {
        if rank >= n {
            break;
        }
        spend(left, 1 + m * n / 4)?;
        loop {
            let mut best_col = None;
            let mut nz_count = 0usize;
            for (c, entry) in h[r].iter().enumerate().take(n).skip(rank) {
                if !entry.is_zero() {
                    nz_count += 1;
                    let abs_c = entry.abs();
                    if best_col
                        .as_ref()
                        .is_none_or(|(_, prev): &(usize, Int)| abs_c < *prev)
                    {
                        best_col = Some((c, abs_c));
                    }
                }
            }
            let Some((pcol, _)) = best_col else {
                break;
            };
            if pcol != rank {
                for row in &mut h {
                    row.swap(rank, pcol);
                }
            }
            if nz_count == 1 {
                break;
            }
            let piv = h[r][rank].clone();
            for c in (rank + 1)..n {
                if h[r][c].is_zero() {
                    continue;
                }
                let q = h[r][c].div_floor(&piv);
                if q.is_zero() {
                    continue;
                }
                for row in &mut h {
                    let sub = &q * &row[rank];
                    row[c] -= sub;
                    if row[c].bits() > 512 {
                        return Ok(None);
                    }
                }
            }
        }
        if h[r][rank].is_zero() {
            continue;
        }
        if h[r][rank].is_negative() {
            for row in &mut h {
                row[rank] = -&row[rank];
            }
        }
        // Kannan-Bachem off-diagonal modular reduction to prevent intermediate swell.
        let diag = h[r][rank].clone();
        for c in 0..rank {
            let q = h[r][c].div_floor(&diag);
            if !q.is_zero() {
                for row in &mut h {
                    let sub = &q * &row[rank];
                    row[c] -= sub;
                    if row[c].bits() > 512 {
                        return Ok(None);
                    }
                }
            }
        }
        pivot_rows.push(r);
        rank += 1;
    }
    if rank < 2 {
        return Ok(None);
    }
    // Forward-substitute `H_sub * z = b_sub` over Q.
    let mut z = vec![Q::zero(); rank];
    for i in 0..rank {
        let pr = pivot_rows[i];
        let mut rhs = pure_rows[pr].3.clone();
        for j in 0..i {
            rhs -= Q::from_integer(h[pr][j].clone()) * &z[j];
        }
        z[i] = rhs / Q::from_integer(h[pr][i].clone());
    }
    // If any z[k] is fractional, solve `H_sub^T * y = e_k` for the exact Integer Farkas witness!
    let Some(frac_k) = (0..rank).find(|&i| !z[i].is_integer()) else {
        return Ok(None);
    };
    let mut y = vec![Q::zero(); rank];
    for i in (0..=frac_k).rev() {
        let mut rhs = if i == frac_k { Q::one() } else { Q::zero() };
        for j in (i + 1)..=frac_k {
            let pr_j = pivot_rows[j];
            rhs -= Q::from_integer(h[pr_j][i].clone()) * &y[j];
        }
        let pr_i = pivot_rows[i];
        y[i] = rhs / Q::from_integer(h[pr_i][i].clone());
    }
    // Assemble multipliers on original `sys.eqs` and double-check exact integrality & fractional RHS.
    let mut mults = vec![Q::zero(); sys.eqs.len()];
    for i in 0..=frac_k {
        let (orig_idx, ref scale, _, _) = pure_rows[pivot_rows[i]];
        mults[orig_idx] = &y[i] * scale;
    }
    let mut lhs = vec![Q::zero(); n];
    let mut rhs = Q::zero();
    for (w, (a, b)) in mults.iter().zip(&sys.eqs) {
        if w.is_zero() {
            continue;
        }
        for (o, ai) in lhs.iter_mut().zip(a) {
            *o += w * ai;
        }
        rhs += w * b;
    }
    if lhs.iter().enumerate().all(|(i, c)| {
        if sys.is_int[i] {
            c.is_integer()
        } else {
            c.is_zero()
        }
    }) && !rhs.is_integer()
    {
        let cut_eq: Vec<String> = mults.iter().map(ToString::to_string).collect();
        let leaf_eq: Vec<String> = mults.iter().map(|w| (-w).to_string()).collect();
        return Ok(Some(MilpNode::Cut {
            eq_mults: cut_eq,
            ineq_mults: vec!["0".to_string(); sys.ineqs.len()],
            cut_mults: vec![],
            child: Box::new(MilpNode::Dual {
                eq_mults: leaf_eq,
                ineq_mults: vec!["0".to_string(); sys.ineqs.len()],
                cut_mults: vec!["1".into()],
            }),
        }));
    }
    Ok(None)
}

/// Derive a strictly separating Chvátal-Gomory cut (`MilpNode::Cut`) from the
/// active tight constraints at a fractional LP vertex `point` using Dixon `linear::factor`.
#[allow(clippy::type_complexity)]
fn vertex_gomory_cut(
    sys: &LinearSystem,
    cuts: &[(Vec<Q>, Q)],
    point: &[Q],
    frac_var: usize,
    left: &mut usize,
) -> Result<Option<(Vec<Q>, Vec<Q>, Vec<Q>, Vec<Q>, Q)>> {
    if !sys.is_int.iter().all(|&b| b) {
        return Ok(None);
    }
    let n = sys.n;
    let m_e = sys.eqs.len();
    let m_i = sys.ineqs.len();
    let m_c = cuts.len();
    // Collect all tight rows (equalities + tight inequalities/cuts), scaled to integer `a`.
    enum RowKind {
        Eq(usize, Int),
        Ineq(usize, Int),
        Cut(usize, Int),
    }
    let mut tight_kinds = Vec::new();
    let mut tight_a: Vec<Vec<Q>> = Vec::new();
    let mut tight_b: Vec<Q> = Vec::new();
    for (idx, (a, b)) in sys.eqs.iter().enumerate() {
        let sc = a.iter().fold(Int::one(), |acc, q| acc.lcm(q.denom()));
        tight_kinds.push(RowKind::Eq(idx, sc.clone()));
        tight_a.push(a.iter().map(|q| q * &sc).collect());
        tight_b.push(b * &sc);
    }
    for (idx, (a, b)) in sys.ineqs.iter().enumerate() {
        let val: Q = a.iter().zip(point).map(|(ai, xi)| ai * xi).sum();
        if val == *b {
            let sc = a.iter().fold(Int::one(), |acc, q| acc.lcm(q.denom()));
            tight_kinds.push(RowKind::Ineq(idx, sc.clone()));
            tight_a.push(a.iter().map(|q| q * &sc).collect());
            tight_b.push(b * &sc);
        }
    }
    for (idx, (a, b)) in cuts.iter().enumerate() {
        let val: Q = a.iter().zip(point).map(|(ai, xi)| ai * xi).sum();
        if val == *b {
            let sc = a.iter().fold(Int::one(), |acc, q| acc.lcm(q.denom()));
            tight_kinds.push(RowKind::Cut(idx, sc.clone()));
            tight_a.push(a.iter().map(|q| q * &sc).collect());
            tight_b.push(b * &sc);
        }
    }
    if tight_a.len() < n {
        return Ok(None);
    }
    spend(left, 1 + tight_a.len() * n / 4)?;
    let mut e_pos = vec![Q::zero(); n];
    e_pos[frac_var] = Q::one();
    let mut e_neg = vec![Q::zero(); n];
    e_neg[frac_var] = -Q::one();
    let fit = match crate::linear::factor(&tight_a, &[e_pos, e_neg]) {
        Ok(f) => f,
        Err(_) => return Ok(None),
    };
    for q_opt in fit.queries {
        let Some(u_ports) = q_opt else {
            continue;
        };
        let mut eq_m = vec![Q::zero(); m_e];
        let mut ineq_m = vec![Q::zero(); m_i];
        let mut cut_m = vec![Q::zero(); m_c];
        let mut lhs = vec![Q::zero(); n];
        let mut rhs = Q::zero();
        for (&port_idx, u) in fit.ports.iter().zip(&u_ports) {
            if u.is_zero() {
                continue;
            }
            let w_scaled = match &tight_kinds[port_idx] {
                RowKind::Eq(idx, sc) => {
                    let frac = u - u.floor();
                    eq_m[*idx] += &frac * sc;
                    frac
                }
                RowKind::Ineq(idx, sc) => {
                    let frac = u - u.floor();
                    ineq_m[*idx] += &frac * sc;
                    frac
                }
                RowKind::Cut(idx, sc) => {
                    let frac = u - u.floor();
                    cut_m[*idx] += &frac * sc;
                    frac
                }
            };
            if !w_scaled.is_zero() {
                for (o, ai) in lhs.iter_mut().zip(&tight_a[port_idx]) {
                    *o += &w_scaled * ai;
                }
                rhs += &w_scaled * &tight_b[port_idx];
            }
        }
        if lhs.iter().all(Q::is_integer) && !rhs.is_integer() {
            let rhs_ceil = rhs.ceil();
            let at_pt: Q = lhs.iter().zip(point).map(|(a, x)| a * x).sum();
            if rhs_ceil > at_pt
                && lhs.iter().all(|c| c.numer().bits() <= 256)
                && rhs_ceil.numer().bits() <= 256
            {
                return Ok(Some((eq_m, ineq_m, cut_m, lhs, rhs_ceil)));
            }
        }
    }
    Ok(None)
}

/// Try simple rounding of a fractional LP point to tighten the primal incumbent
/// or find an immediate feasibility witness.
fn try_round_point(sys: &LinearSystem, all_ineqs: &[(Vec<Q>, Q)], point: &[Q]) -> Option<Vec<Q>> {
    let half = Q::new(Int::one(), Int::from(2));
    let mut cands = Vec::with_capacity(3);
    // Nearest integer
    cands.push(
        (0..sys.n)
            .map(|i| {
                if sys.is_int[i] {
                    (&point[i] + &half).floor()
                } else {
                    point[i].clone()
                }
            })
            .collect::<Vec<_>>(),
    );
    // All floors
    cands.push(
        (0..sys.n)
            .map(|i| {
                if sys.is_int[i] {
                    point[i].floor()
                } else {
                    point[i].clone()
                }
            })
            .collect::<Vec<_>>(),
    );
    // All ceils
    cands.push(
        (0..sys.n)
            .map(|i| {
                if sys.is_int[i] {
                    point[i].ceil()
                } else {
                    point[i].clone()
                }
            })
            .collect::<Vec<_>>(),
    );
    for cand in cands {
        let eq_ok = sys
            .eqs
            .iter()
            .all(|(a, b)| a.iter().zip(&cand).map(|(ai, xi)| ai * xi).sum::<Q>() == *b);
        if !eq_ok {
            continue;
        }
        let ineq_ok = all_ineqs
            .iter()
            .all(|(a, b)| a.iter().zip(&cand).map(|(ai, xi)| ai * xi).sum::<Q>() >= *b);
        if ineq_ok {
            return Some(cand);
        }
    }
    None
}

/// Connected-component block decomposition for `Goal::Impossible`: if any
/// decoupled variable block is MILP-infeasible, lift its proof tree to `sys`.
fn component_infeasible(sys: &LinearSystem, left: &mut usize) -> Result<Option<MilpNode>> {
    let n = sys.n;
    if n < 2 {
        return Ok(None);
    }
    let mut parent: Vec<usize> = (0..n).collect();
    let find = |p: &mut [usize], mut x: usize| {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    };
    for (a, _) in sys.eqs.iter().chain(&sys.ineqs) {
        let mut first = None;
        for (i, c) in a.iter().enumerate() {
            if !c.is_zero() {
                let r = find(&mut parent, i);
                if let Some(f) = first {
                    parent[r] = f;
                } else {
                    first = Some(r);
                }
            }
        }
    }
    let mut comps: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for i in 0..n {
        let r = find(&mut parent, i);
        comps.entry(r).or_default().push(i);
    }
    if comps.len() < 2 {
        return Ok(None);
    }
    let mut blocks: Vec<Vec<usize>> = comps.into_values().collect();
    blocks.sort_by_key(|b| (b.len(), b[0]));
    fn lift_node(
        node: MilpNode,
        var_map: &[usize],
        eq_map: &[usize],
        ineq_map: &[usize],
        full_eqs: usize,
        full_ineqs: usize,
    ) -> MilpNode {
        let pad = |src: Vec<String>, map: &[usize], total: usize| {
            let mut out = vec!["0".to_string(); total];
            for (v, &orig) in src.into_iter().zip(map) {
                out[orig] = v;
            }
            out
        };
        match node {
            MilpNode::Dual {
                eq_mults,
                ineq_mults,
                cut_mults,
            } => MilpNode::Dual {
                eq_mults: pad(eq_mults, eq_map, full_eqs),
                ineq_mults: pad(ineq_mults, ineq_map, full_ineqs),
                cut_mults,
            },
            MilpNode::Cut {
                eq_mults,
                ineq_mults,
                cut_mults,
                child,
            } => MilpNode::Cut {
                eq_mults: pad(eq_mults, eq_map, full_eqs),
                ineq_mults: pad(ineq_mults, ineq_map, full_ineqs),
                cut_mults,
                child: Box::new(lift_node(
                    *child, var_map, eq_map, ineq_map, full_eqs, full_ineqs,
                )),
            },
            MilpNode::Branch {
                var,
                floor,
                left,
                right,
            } => MilpNode::Branch {
                var: var_map[var],
                floor,
                left: Box::new(lift_node(
                    *left, var_map, eq_map, ineq_map, full_eqs, full_ineqs,
                )),
                right: Box::new(lift_node(
                    *right, var_map, eq_map, ineq_map, full_eqs, full_ineqs,
                )),
            },
        }
    }
    for block in blocks {
        let mut in_block = vec![false; n];
        for &v in &block {
            in_block[v] = true;
        }
        let mut eq_map = Vec::new();
        let mut sub_eqs = Vec::new();
        for (idx, (a, b)) in sys.eqs.iter().enumerate() {
            if a.iter()
                .enumerate()
                .any(|(i, c)| !c.is_zero() && in_block[i])
            {
                eq_map.push(idx);
                sub_eqs.push((block.iter().map(|&v| a[v].clone()).collect(), b.clone()));
            }
        }
        let mut ineq_map = Vec::new();
        let mut sub_ineqs = Vec::new();
        for (idx, (a, b)) in sys.ineqs.iter().enumerate() {
            if a.iter()
                .enumerate()
                .any(|(i, c)| !c.is_zero() && in_block[i])
            {
                ineq_map.push(idx);
                sub_ineqs.push((block.iter().map(|&v| a[v].clone()).collect(), b.clone()));
            }
        }
        let sub_sys = LinearSystem {
            n: block.len(),
            is_int: block.iter().map(|&v| sys.is_int[v]).collect(),
            eqs: sub_eqs,
            ineqs: sub_ineqs,
            obj: None,
        };
        if let Some(sub_node) = lattice_infeasible(&sub_sys, left)? {
            return Ok(Some(lift_node(
                sub_node,
                &block,
                &eq_map,
                &ineq_map,
                sys.eqs.len(),
                sys.ineqs.len(),
            )));
        }
        let sub_root = root_ineq_gcd_cuts(&sub_sys);
        let mut sub_cuts: Vec<(Vec<Q>, Q)> = sub_root
            .iter()
            .map(|(_, _, _, a, b)| (a.clone(), b.clone()))
            .collect();
        let sub_cost = vec![Q::zero(); sub_sys.n];
        let mut best = None;
        let mut nodes = MAX_NODES / 2;
        if let BabOutcome::Proved(sub_node) = bab_search(
            &sub_sys,
            &sub_cost,
            true,
            &mut sub_cuts,
            &mut best,
            &mut nodes,
            0,
            left,
        )? {
            let full_sub = wrap_root_cuts(&sub_root, sub_node);
            return Ok(Some(lift_node(
                full_sub,
                &block,
                &eq_map,
                &ineq_map,
                sys.eqs.len(),
                sys.ineqs.len(),
            )));
        }
    }
    Ok(None)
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
            // Primal rounding heuristic: tighten incumbent or prove feasibility immediately.
            if let Some(rounded) = try_round_point(sys, &all_ineqs, &point) {
                if find_witness_only {
                    return Ok(BabOutcome::Witness(rounded));
                }
                let r_val: Q = cost.iter().zip(&rounded).map(|(c, x)| c * x).sum();
                if best.as_ref().is_none_or(|(b, _)| &r_val < b) {
                    *best = Some((r_val.clone(), rounded));
                }
                if let Some((best_val, _)) = best.as_ref() {
                    if &value >= best_val {
                        return Ok(BabOutcome::Proved(MilpNode::Dual {
                            eq_mults: to_strs(&eq_mults),
                            ineq_mults: to_strs(&ineq_mults[..m_base]),
                            cut_mults: to_strs(&ineq_mults[m_base..]),
                        }));
                    }
                }
            }
            let v = frac_var.unwrap();
            // Vertex Chvátal-Gomory fractional cut at shallow nodes before branching.
            if depth <= 6 && cuts.len() < 18 {
                if let Some((c_eq, c_in, c_cut, lhs, rhs_ceil)) =
                    vertex_gomory_cut(sys, cuts, &point, v, left)?
                {
                    cuts.push((lhs, rhs_ceil));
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
                            eq_mults: to_strs(&c_eq),
                            ineq_mults: to_strs(&c_in),
                            cut_mults: to_strs(&c_cut),
                            child: Box::new(child),
                        })),
                        other => Ok(other),
                    };
                }
            }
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
            if let Some(node) = lattice_infeasible(&sys, left)? {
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
            if let Some(node) = component_infeasible(&sys, left)? {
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
