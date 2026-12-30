//! Reproducible study for Wave 3-A: 1D `infimum`/`supremum` (`LimitBound`),
//! exact 2D Collins CAD real quantifier elimination (`cell-projection`),
//! Gosper hypergeometric telescoping (`telescoping`), and C-finite linear
//! recurrences, with certificate replay, tamper rejection, and Lean 4.37.1 export.
use crate::{
    goal::{discover, Answer, DEFAULT_BUDGET},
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
        Answer::LimitBound { .. } => "limit_bound",
        Answer::Extremum { .. } => "extremum",
        Answer::AlgebraicExtremum { .. } => "algebraic_extremum",
        Answer::Determined { .. } => "determined",
        Answer::Empty => "empty",
        Answer::Witness { .. } => "witness",
        Answer::ClosedSum { .. } => "closed_sum",
        Answer::ClosedSequence { .. } => "closed_sequence",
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
            "infimum-reciprocal-positive",
            "Model real x; x>0; infimum 1/x",
            false,
            |a| {
                matches!(
                    a,
                    Answer::LimitBound {
                        value,
                        attained: false,
                        example: None
                    } if value.closed.as_deref() == Some("0")
                )
            },
        ),
        (
            "supremum-rational-asymptote",
            "Model real x; supremum x^2/(1+x^2)",
            false,
            |a| {
                matches!(
                    a,
                    Answer::LimitBound {
                        value,
                        attained: false,
                        example: None
                    } if value.closed.as_deref() == Some("1")
                )
            },
        ),
        (
            "infimum-attained-open-halfline",
            "Model real x; x>0; infimum x+1/x",
            false,
            |a| {
                matches!(
                    a,
                    Answer::LimitBound {
                        value,
                        attained: true,
                        example: Some(_)
                    } if value.closed.as_deref() == Some("2")
                )
            },
        ),
        (
            "cad-forall-quadratic-min",
            "Model real a; forall x: x^2+a*x+1>=0; minimum a",
            false,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "-2"),
        ),
        (
            "cad-forall-strict-infimum",
            "Model real a; forall x: x^2+a*x+1>0; infimum a",
            false,
            |a| {
                matches!(
                    a,
                    Answer::LimitBound {
                        value,
                        attained: false,
                        example: None
                    } if value.closed.as_deref() == Some("-2")
                )
            },
        ),
        (
            "cad-forall-quartic-algebraic",
            "Model real a; forall x: x^4+a*x^2+1/2>=0; minimum a",
            false,
            |a| {
                matches!(
                    a,
                    Answer::AlgebraicExtremum { value, .. }
                        if value.closed.as_deref() == Some("-sqrt(2)")
                )
            },
        ),
        (
            "cad-forall-guarded-halfline",
            "Model real a; forall x where x>=2: x^2+a*x+1>=0; minimum a",
            false,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "-5/2"),
        ),
        (
            "cad-forall-impossible",
            "Model real a; forall x: x^2+a*x+1>=0; a>2; impossible",
            false,
            |a| matches!(a, Answer::Empty),
        ),
        (
            "cad-exists-quadratic-min",
            "Model real a; exists x: x^2+a*x+1=0; a>=0; minimum a",
            false,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "2"),
        ),
        (
            "gosper-rational-numeric",
            "Sum 1/(i*(i+1)) for i=1..100",
            true,
            |a| matches!(a, Answer::ClosedSum { value: Some(v), .. } if v == "100/101"),
        ),
        (
            "gosper-rational-symbolic",
            "Sum 1/((2*i-1)*(2*i+1)) for i=1..n",
            true,
            |a| matches!(a, Answer::ClosedSum { formula, value: None, .. } if formula == "(n)/(2*n + 1)"),
        ),
        (
            "gosper-exp-poly-numeric",
            "Sum i^2*2^i for i=1..10",
            true,
            |a| matches!(a, Answer::ClosedSum { value: Some(v), .. } if v == "169978"),
        ),
        (
            "gosper-exp-poly-symbolic",
            "Sum (i+1)*3^i for i=0..n",
            true,
            |a| matches!(a, Answer::ClosedSum { value: None, .. }),
        ),
        (
            "gosper-factorial-numeric",
            "Sum i*i! for i=1..10",
            false,
            |a| matches!(a, Answer::ClosedSum { value: Some(v), .. } if v == "39916799"),
        ),
        (
            "recurrence-distinct-roots",
            "Recurrence a(0)=1, a(1)=3; a(n)=3*a(n-1)-2*a(n-2); at n=10",
            true,
            |a| matches!(a, Answer::ClosedSequence { value: Some(v), .. } if v == "2047"),
        ),
        (
            "recurrence-repeated-root",
            "Recurrence a(0)=1, a(1)=4; a(n)=4*a(n-1)-4*a(n-2); at n=10",
            true,
            |a| matches!(a, Answer::ClosedSequence { value: Some(v), .. } if v == "11264"),
        ),
        (
            "recurrence-fibonacci-surd",
            "Recurrence a(0)=0, a(1)=1; a(n)=a(n-1)+a(n-2); at n=20",
            false,
            |a| matches!(a, Answer::ClosedSequence { value: Some(v), .. } if v == "6765"),
        ),
    ];

    for (name, prob, expect_lean, check) in specs {
        let (row, has_lean) = run_case(name, prob, expect_lean, check)?;
        if has_lean {
            lean_sources += 1;
        }
        cases.push(row);
    }

    // Tamper checks: verify replay rejects corrupted CAD, Gosper, and recurrence certificates.
    let mut tamper_rejected = 0usize;
    {
        let mut c = discover(
            "Model real a; forall x: x^2+a*x+1>=0; minimum a",
            DEFAULT_BUDGET,
        )
        .certificate
        .ok_or("missing CAD certificate for tamper test")?;
        if let Some(proj) = c.projection.as_mut() {
            if let Some(cad) = proj.cad.as_mut() {
                cad.verdicts[0] = !cad.verdicts[0];
            }
        }
        if c.verify() {
            return Err("tampered CAD cell verdict accepted".into());
        }
        tamper_rejected += 1;
    }
    {
        let mut c = discover("Sum 1/(i*(i+1)) for i=1..100", DEFAULT_BUDGET)
            .certificate
            .ok_or("missing Gosper certificate for tamper test")?;
        if let Answer::ClosedSum { closed_form, .. } = &mut c.answer {
            closed_form.offset = "0".into();
        }
        if c.verify() {
            return Err("tampered Gosper antidifference accepted".into());
        }
        tamper_rejected += 1;
    }
    {
        let mut c = discover(
            "Recurrence a(0)=1, a(1)=3; a(n)=3*a(n-1)-2*a(n-2); at n=10",
            DEFAULT_BUDGET,
        )
        .certificate
        .ok_or("missing recurrence certificate for tamper test")?;
        if let Answer::ClosedSequence { value, .. } = &mut c.answer {
            *value = Some("2048".into());
        }
        if c.verify() {
            return Err("tampered recurrence evaluation accepted".into());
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
