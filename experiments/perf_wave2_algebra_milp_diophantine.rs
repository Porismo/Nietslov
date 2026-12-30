//! Release-mode verification and timing study for PR-P3 Wave 2 performance
//! elevation across Gröbner/RUR/KKT (`goal_grobner.rs`), exact MILP
//! (`goal_milp.rs`), and Diophantine (`goal_diophantine.rs`).
//!
//! Verifies:
//! 1. Transitive Gebauer-Möller chain criterion, O(d^3) 61-bit Hessenberg CRT
//!    `charpoly`, O(d^2) `mat_mul_trace`, M61 modular separating-form pre-filter,
//!    Krylov minimal-polynomial prediction, fixed guard cache, hoisted `Image` RUR,
//!    and Samuelson-Berkowitz polynomial determinant.
//! 2. Dixon p-adic LP (`goal_corner`) + Dantzig/Bland exact simplex, halved
//!    nonnegative columns, Kannan-Bachem / Chou-Collins multi-row HNF lattice
//!    infeasibility, vertex Chvátal-Gomory cuts, primal rounding, and
//!    connected-component MILP decomposition.
//! 3. Convergent-free half-period Pell CF analysis (`pell_period_and_norms`),
//!    `a=0, c!=0` binary quadratics, pre-reduced `u64` Hensel evaluation with
//!    Jacobian smooth-point early exit, pre-factored reciprocity `alpha`, cached
//!    `both_table`, and exact real-root discriminant domain bounds (`y^2=x^3-2745`).
use super::sample;
use crate::{
    goal::{discover, Answer, DEFAULT_BUDGET},
    Result,
};
use serde_json::{json, Value};

fn check_case(
    name: &str,
    problem: &str,
    budget: usize,
    max_work: usize,
    expect_lean: bool,
    check: impl Fn(&Answer) -> bool,
) -> Result<Value> {
    let d = discover(problem, budget);
    let cert = d
        .certificate
        .as_ref()
        .ok_or_else(|| format!("{name}: unsolved ({:?})", d.reason))?;
    if !check(&cert.answer) {
        return Err(format!("{name}: unexpected answer {:?}", cert.answer));
    }
    if !cert.verify() {
        return Err(format!("{name}: replay failed"));
    }
    if d.work == 0 || d.work > max_work {
        return Err(format!("{name}: work {} exceeded max {max_work}", d.work));
    }
    if expect_lean {
        let src = cert
            .lean_source()
            .map_err(|e| format!("{name}: expected Lean source, got {e}"))?;
        if src.is_empty() {
            return Err(format!("{name}: empty Lean source"));
        }
    }
    let timing = sample(3, || Ok(discover(problem, budget).work))?;
    Ok(json!({
        "name": name,
        "work": d.work,
        "verified": true,
        "lean_source": expect_lean,
        "timing": timing,
    }))
}

pub fn study() -> Result<Value> {
    let grobner = vec![
        check_case(
            "rur-symmetric-3var-6roots",
            "Solve x+y+z=6; x*y+y*z+z*x=11; x*y*z=6 over the reals",
            DEFAULT_BUDGET,
            4000,
            true,
            |a| matches!(a, Answer::RealPoints { points, .. } if points.len() == 6),
        )?,
        check_case(
            "rur-3var-8roots-irrational",
            "Solve x^2+y^2=5; x*y=2; z^2-2=0 over the reals",
            DEFAULT_BUDGET,
            6000,
            false,
            |a| matches!(a, Answer::RealPoints { points, .. } if points.len() == 8),
        )?,
        check_case(
            "rur-4var-16roots-d16",
            "Solve x^2+y^2=5; x*y=2; z^2+w^2=10; z*w=3 over the reals",
            32768,
            24000,
            true,
            |a| matches!(a, Answer::RealPoints { points, .. } if points.len() == 16),
        )?,
        check_case(
            "rur-guarded-circle-hyperbola",
            "Solve x^2+y^2=5; x*y=2; x>0; y>x over the reals",
            DEFAULT_BUDGET,
            2000,
            true,
            |a| matches!(a, Answer::RealPoints { points, .. } if points.len() == 1),
        )?,
        check_case(
            "grobner-image-3var-cyclic",
            "Image x^3+y^3+z^3-3*x*y*z given x^2-y*z=4; y^2-z*x=1; z^2-x*y=-2",
            DEFAULT_BUDGET,
            4000,
            true,
            |a| matches!(a, Answer::Image { values, .. } if values.len() == 2),
        )?,
    ];

    let milp = vec![
        check_case(
            "milp-hnf-mod101-lattice",
            "Model integer x,y,z; 101*x+y+102*z=1; 101*x+102*y+203*z=2; impossible",
            DEFAULT_BUDGET,
            3000,
            true,
            |a| matches!(a, Answer::Empty),
        )?,
        check_case(
            "milp-decoupled-6var-components",
            "Model integer a,b,c,d,e,f; a+b<=5; a>=0; b>=0; c+d<=7; c>=0; d>=0; 2*e+2*f>=3; 2*e+2*f<=3; impossible",
            DEFAULT_BUDGET,
            3000,
            true,
            |a| matches!(a, Answer::Empty),
        )?,
        check_case(
            "milp-vertex-gomory-3var-max",
            "Model integer x,y,z; 2*x+3*y+z<=11; 3*x+2*y+2*z<=13; x>=0; y>=0; z>=0; maximum 4*x+5*y+3*z",
            DEFAULT_BUDGET,
            4000,
            true,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "23"),
        )?,
    ];

    let diophantine = vec![
        check_case(
            "pell-half-period-d505",
            "Model integer x,y; x^2-505*y^2=-1; impossible",
            DEFAULT_BUDGET,
            3000,
            false,
            |a| matches!(a, Answer::Empty),
        )?,
        check_case(
            "binary-quad-a0-c-nonzero",
            "Model integer x,y; x*y+y^2-5=0; x>0; y>0; impossible",
            DEFAULT_BUDGET,
            3000,
            true,
            |a| matches!(a, Answer::Witness { values } if values.get("x").map(String::as_str) == Some("4") && values.get("y").map(String::as_str) == Some("1")),
        )?,
        check_case(
            "hensel-projective-cubic-mod9",
            "Model integer x,y,z; 3*x^3+y^3+y^2*z-z^3=0; x^2+y^2+z^2!=0; impossible",
            DEFAULT_BUDGET,
            3500,
            false,
            |a| matches!(a, Answer::Empty),
        )?,
        check_case(
            "mordell-high-offset-x3-minus-2745",
            "Model integer x,y; y^2=x^3-2745; impossible",
            DEFAULT_BUDGET,
            3000,
            false,
            |a| matches!(a, Answer::Empty),
        )?,
    ];

    Ok(json!({
        "grobner_cases": grobner,
        "milp_cases": milp,
        "diophantine_cases": diophantine,
    }))
}
