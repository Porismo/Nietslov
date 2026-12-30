//! Reproducible study for Wave 2-B: exact unbounded MILP (`integer-program`),
//! binary-quadratic continued fractions (`binary-quadratic`), and prime-power
//! Hensel & ternary-conic quadratic reciprocity obstructions (`local-obstruction`).
use crate::{
    goal::{discover, Answer, DiophantineProof, MilpNode, DEFAULT_BUDGET},
    Result,
};
use serde_json::{json, Value};

fn run_case(
    name: &str,
    problem: &str,
    expect_lean: bool,
    check: impl FnOnce(&Answer) -> bool,
) -> Result<(Value, bool)> {
    let d = discover(problem, DEFAULT_BUDGET);
    let cert = d
        .certificate
        .ok_or_else(|| format!("{name}: expected certificate, got {:?}", d.reason))?;
    if !check(&cert.answer) {
        return Err(format!("{name}: unexpected answer {:?}", cert.answer));
    }
    if !cert.verify() {
        return Err(format!("{name}: certificate failed replay"));
    }
    let lean_ok = match cert.lean_source() {
        Ok(src) => !src.is_empty(),
        Err(msg) => {
            if expect_lean {
                return Err(format!("{name}: expected Lean export, got {msg}"));
            }
            if !msg.contains("no Lean export") && !msg.contains("Lean table limit") {
                return Err(format!("{name}: unexpected Lean refusal '{msg}'"));
            }
            false
        }
    };
    if expect_lean && !lean_ok {
        return Err(format!("{name}: expected non-empty Lean source"));
    }
    let kind = match &cert.answer {
        Answer::Extremum { .. } => "extremum",
        Answer::Determined { .. } => "determined",
        Answer::Empty => "empty",
        Answer::Witness { .. } => "witness",
        _ => "other",
    };
    Ok((
        json!({
            "name": name,
            "kind": kind,
            "work": d.work,
            "verified": true,
            "lean_source": lean_ok,
        }),
        lean_ok,
    ))
}

pub fn study() -> Result<Value> {
    let mut cases = Vec::new();
    let mut lean_sources = 0usize;

    type Spec<'a> = (&'a str, &'a str, bool, fn(&Answer) -> bool);
    let specs: Vec<Spec<'_>> = vec![
        (
            "milp-cg-min-integrality-gap",
            "Model integer x,y; 2*x+2*y>=3; x>=0; y>=0; minimum x+y",
            true,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "2"),
        ),
        (
            "milp-bab-max-fractional-lp",
            "Model integer x,y; 2*x+3*y<=7; 3*x+2*y<=7; x>=0; y>=0; maximum x+y",
            true,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "2"),
        ),
        (
            "milp-weighted-min-unbounded",
            "Model integer x,y; 2*x+2*y>=5; x>=0; y>=0; minimum 3*x+5*y",
            true,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "9"),
        ),
        (
            "milp-determine-forced-sum",
            "Model integer x,y; 2*x+2*y>=3; 2*x+2*y<=5; find x+y",
            true,
            |a| matches!(a, Answer::Determined { value, .. } if value == "2"),
        ),
        (
            "milp-infeasible-strip",
            "Model integer x,y; 2*x+2*y>=3; 2*x+2*y<=3; impossible",
            true,
            |a| matches!(a, Answer::Empty),
        ),
        (
            "milp-infeasible-bab-triangle",
            "Model integer x,y; 2*x+2*y>=3; 2*x-2*y>=1; 4*x<=3; impossible",
            true,
            |a| matches!(a, Answer::Empty),
        ),
        (
            "milp-mixed-integer-real",
            "Model integer x; real y; 2*x+y>=3; y<=1/2; x>=0; y>=0; minimum x",
            false,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "2"),
        ),
        (
            "pell-negative-period-4-d34",
            "Model integer x,y; x^2-34*y^2=-1; impossible",
            false,
            |a| matches!(a, Answer::Empty),
        ),
        (
            "pell-negative-period-4-d146",
            "Model integer x,y; x^2-146*y^2=-1; impossible",
            false,
            |a| matches!(a, Answer::Empty),
        ),
        (
            "pell-huge-witness-d61",
            "Model integer x,y; x^2-61*y^2=1; x>0; y>0; impossible",
            true,
            |a| {
                matches!(
                    a,
                    Answer::Witness { values }
                        if values.get("x").map(String::as_str) == Some("1766319049")
                            && values.get("y").map(String::as_str) == Some("226153980")
                )
            },
        ),
        (
            "pell-huge-witness-d109",
            "Model integer x,y; x^2-109*y^2=1; x>0; y>0; impossible",
            true,
            |a| {
                matches!(
                    a,
                    Answer::Witness { values }
                        if values.get("x").map(String::as_str) == Some("158070671986249")
                            && values.get("y").map(String::as_str) == Some("15140424455100")
                )
            },
        ),
        (
            "hensel-projective-cubic-mod4",
            "Model integer x,y,z; 2*x^3+y^3+y^2*z-z^3=0; x^2+y^2+z^2!=0; impossible",
            false,
            |a| matches!(a, Answer::Empty),
        ),
        (
            "hensel-projective-cubic-mod9",
            "Model integer x,y,z; 3*x^3+y^3+y^2*z-z^3=0; x^2+y^2+z^2!=0; impossible",
            false,
            |a| matches!(a, Answer::Empty),
        ),
        (
            "jacobi-mordell-x3-minus-3",
            "Model integer x,y; y^2=x^3-3; impossible",
            false,
            |a| matches!(a, Answer::Empty),
        ),
        (
            "jacobi-mordell-x3-plus-7",
            "Model integer x,y; y^2=x^3+7; impossible",
            false,
            |a| matches!(a, Answer::Empty),
        ),
        (
            "jacobi-ternary-conic-t78",
            "Model integer x,y,z; 2+x^2+y^2+x*y*z-z^2=0; impossible",
            false,
            |a| matches!(a, Answer::Empty),
        ),
    ];

    for (name, prob, expect_lean, check) in specs {
        let (row, has_lean) = run_case(name, prob, expect_lean, check)?;
        if has_lean {
            lean_sources += 1;
        }
        cases.push(row);
    }

    // Tamper checks: verify replay rejects corrupted MILP, Pell, Hensel, and Jacobi certificates.
    let mut tamper_rejected = 0usize;
    {
        let mut c = discover(
            "Model integer x,y; 2*x+2*y>=3; x>=0; y>=0; minimum x+y",
            DEFAULT_BUDGET,
        )
        .certificate
        .ok_or("missing MILP certificate for tamper test")?;
        if let Some(proj) = c.projection.as_mut() {
            if let Some(milp) = proj.milp.as_mut() {
                milp.node = MilpNode::Dual {
                    eq_mults: vec![],
                    ineq_mults: vec!["0".into(), "0".into(), "0".into()],
                    cut_mults: vec![],
                };
            }
        }
        if c.verify() {
            return Err("tampered MILP dual accepted".into());
        }
        tamper_rejected += 1;
    }
    {
        let mut c = discover(
            "Model integer x,y; x^2-34*y^2=-1; impossible",
            DEFAULT_BUDGET,
        )
        .certificate
        .ok_or("missing Pell certificate for tamper test")?;
        if let Some(proj) = c.projection.as_mut() {
            if let Some(dio) = proj.diophantine.as_mut() {
                if let DiophantineProof::PellPeriod { period, .. } = dio.as_mut() {
                    *period += 1;
                }
            }
        }
        if c.verify() {
            return Err("tampered Pell period accepted".into());
        }
        tamper_rejected += 1;
    }
    {
        let mut c = discover(
            "Model integer x,y,z; 2*x^3+y^3+y^2*z-z^3=0; x^2+y^2+z^2!=0; impossible",
            DEFAULT_BUDGET,
        )
        .certificate
        .ok_or("missing Hensel certificate for tamper test")?;
        if let Some(proj) = c.projection.as_mut() {
            if let Some(dio) = proj.diophantine.as_mut() {
                if let DiophantineProof::Hensel { power, .. } = dio.as_mut() {
                    *power = 1;
                }
            }
        }
        if c.verify() {
            return Err("tampered Hensel power accepted".into());
        }
        tamper_rejected += 1;
    }
    {
        let mut c = discover("Model integer x,y; y^2=x^3-3; impossible", DEFAULT_BUDGET)
            .certificate
            .ok_or("missing Jacobi certificate for tamper test")?;
        if let Some(proj) = c.projection.as_mut() {
            if let Some(dio) = proj.diophantine.as_mut() {
                if let DiophantineProof::Jacobi { modulus, .. } = dio.as_mut() {
                    *modulus = 2;
                }
            }
        }
        if c.verify() {
            return Err("tampered Jacobi modulus accepted".into());
        }
        tamper_rejected += 1;
    }

    Ok(json!({
        "cases": cases,
        "total": cases.len(),
        "lean_sources": lean_sources,
        "tamper_rejected": tamper_rejected,
    }))
}
