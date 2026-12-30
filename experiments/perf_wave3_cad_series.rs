//! Release-mode verification and timing study for PR-P4 Wave 3-A performance
//! elevation across 2D CAD (`goal_cad.rs`) and symbolic series / C-finite
//! recurrences (`goal_series_closed.rs`).
//!
//! Verifies:
//! 1. Collins (1967) / Brown-Traub (1971) Subresultant PRS resultant & GCD over
//!    `Z[a][x]`, finest primitive squarefree pairwise-coprime basis fixing
//!    repeated-factor `disc_x == 0` soundness, McCallum (1988) / Lazard (1994)
//!    2D reduced projection dropping spurious non-leading coefficient cuts,
//!    cached algebraic-fiber `m_irred` and `Res_a`, and elimination of duplicate
//!    in-solver `verify()` recomputation.
//! 2. Abramov (1975) / Man-Wright (1994) factorization-based Gosper dispersion
//!    (including degree-4 rational and irreducible-quadratic shifts), `O(d^2)`
//!    in-place Ruffini-Horner Taylor shift, `O(d^2)` upper-triangular Gosper
//!    back-substitution, and Lean 4.37.1 proofs for factorial sums.
//! 3. Unified C-finite recurrence solver over `Q` and `Q(sqrt(d))` supporting
//!    mixed rational + quadratic factors, repeated quadratic factors, and
//!    negative-discriminant oscillatory recurrences, with standalone Lean 4.37.1
//!    `Quad` proofs.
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
    let cad = vec![
        check_case(
            "cad-repeated-factor-min",
            "Model real a; forall x: (x-2)^2*(x^2+2*x+a)>=0; minimum a",
            DEFAULT_BUDGET,
            4000,
            false,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "1"),
        )?,
        check_case(
            "cad-shared-factor-min",
            "Model real a; forall x: (x^2+1)*(x^2+a*x+1)>=0; minimum a",
            DEFAULT_BUDGET,
            4000,
            false,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "-2"),
        )?,
        check_case(
            "cad-quartic-irrational-reduced",
            "Model real a; forall x: x^4+a*x^2+1/2>=0; minimum a",
            DEFAULT_BUDGET,
            4000,
            false,
            |a| {
                matches!(
                    a,
                    Answer::AlgebraicExtremum { value, .. }
                        if value.closed.as_deref() == Some("-sqrt(2)")
                )
            },
        )?,
        check_case(
            "cad-two-clause-annulus-min",
            "Model real a; forall x: x^2+a*x+4>=0; exists x: x^2+a*x+1=0; minimum a",
            DEFAULT_BUDGET,
            4000,
            false,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "-4"),
        )?,
    ];

    let gosper = vec![
        check_case(
            "gosper-deg4-rational-dispersion",
            "Sum 1/((i+1)*(i+2)*(i+3)*(i+4)) for i=0..50",
            DEFAULT_BUDGET,
            2000,
            true,
            |a| matches!(a, Answer::ClosedSum { value: Some(v), .. } if v == "24803/446472"),
        )?,
        check_case(
            "gosper-quadratic-shift-dispersion",
            "Sum (2*i+1)/((i^2+1)*((i+1)^2+1)) for i=0..20",
            DEFAULT_BUDGET,
            2000,
            true,
            |a| matches!(a, Answer::ClosedSum { value: Some(v), .. } if v == "441/442"),
        )?,
        check_case(
            "gosper-deg4-exp-poly-symbolic",
            "Sum i^4*2^i for i=0..n",
            DEFAULT_BUDGET,
            2000,
            true,
            |a| matches!(a, Answer::ClosedSum { value: None, .. }),
        )?,
        check_case(
            "gosper-factorial-num-lean",
            "Sum i*i! for i=1..10",
            DEFAULT_BUDGET,
            2000,
            true,
            |a| matches!(a, Answer::ClosedSum { value: Some(v), .. } if v == "39916799"),
        )?,
        check_case(
            "gosper-factorial-den-lean",
            "Sum i/(i+1)! for i=1..10",
            DEFAULT_BUDGET,
            2000,
            true,
            |a| matches!(a, Answer::ClosedSum { value: Some(v), .. } if v == "39916799/39916800"),
        )?,
    ];

    let recurrences = vec![
        check_case(
            "recurrence-fibonacci-quad-lean",
            "Recurrence a(0)=0, a(1)=1; a(n)=a(n-1)+a(n-2); at n=20",
            DEFAULT_BUDGET,
            2000,
            true,
            |a| matches!(a, Answer::ClosedSequence { value: Some(v), .. } if v == "6765"),
        )?,
        check_case(
            "recurrence-mixed-rat-quad-order3",
            "Recurrence a(0)=0, a(1)=1, a(2)=2; a(n)=2*a(n-1)-a(n-3); at n=15",
            DEFAULT_BUDGET,
            2000,
            true,
            |a| matches!(a, Answer::ClosedSequence { value: Some(v), .. } if v == "1596"),
        )?,
        check_case(
            "recurrence-oscillatory-neg-disc",
            "Recurrence a(0)=1, a(1)=1; a(n)=2*a(n-1)-2*a(n-2); at n=12",
            DEFAULT_BUDGET,
            2000,
            true,
            |a| matches!(a, Answer::ClosedSequence { value: Some(v), .. } if v == "-64"),
        )?,
        check_case(
            "recurrence-repeated-quad-order4",
            "Recurrence a(0)=0, a(1)=1, a(2)=2, a(3)=5; a(n)=2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4); at n=10",
            DEFAULT_BUDGET,
            2000,
            true,
            |a| matches!(a, Answer::ClosedSequence { value: Some(v), .. } if v == "420"),
        )?,
    ];

    Ok(json!({
        "cad_cases": cad,
        "gosper_cases": gosper,
        "recurrence_cases": recurrences,
    }))
}
