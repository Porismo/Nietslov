//! Real Positivstellensatz refutations, real-nonzero divisors, and exact
//! algebraic lifting (`sqrt`, `abs`, `min`, `max`, `sin`, `cos`, `tan`, `exp`).
//! Every accepted certificate is checked natively, and Lean-exportable proofs
//! are checked for source generation and refusal consistency. Tampered
//! certificates and undefined radicands must be rejected.
use crate::{execute, Result};
use serde_json::{json, Value};

struct Case {
    name: &'static str,
    request: Value,
    expected_kind: &'static str,
    expected_value: Option<&'static str>,
    expect_lean_source: bool,
}

fn plain(v: &str) -> String {
    let text = v.trim_start_matches("0 + ");
    match text.strip_prefix("1*sqrt(") {
        Some(rest) => format!("sqrt({rest}"),
        None => text.to_string(),
    }
}

pub fn study() -> Result<Value> {
    let cases = [
        Case {
            name: "issue173-real-nonzero-divisor",
            request: json!({"operation": "construct", "problem": "Model real a,b; a*b!=0; maximum a*b/(a^2+b^2)"}),
            expected_kind: "bound",
            expected_value: Some("1/2"),
            expect_lean_source: false,
        },
        Case {
            name: "divisor-refutation-lean",
            request: json!({"operation": "construct", "problem": "Model real a,b; a*b!=0; a<=2; maximum a*b/(a^2+b^2)"}),
            expected_kind: "bound",
            expected_value: Some("1/2"),
            expect_lean_source: true,
        },
        Case {
            name: "circle-line-refutation",
            request: json!({"operation": "construct", "problem": "Model real x,y; x^2+y^2=1; x+y=2; impossible"}),
            expected_kind: "empty",
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "circle-line-manifest",
            request: json!({
                "operation": "manifest",
                "manifest": {
                    "version": 1,
                    "unknowns": {"x": "real", "y": "real"},
                    "constraints": ["x^2 + y^2 = 1", "x + y = 2"],
                    "goal": {"impossible": true}
                }
            }),
            expected_kind: "empty",
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "rabinowitsch-apart",
            request: json!({"operation": "construct", "problem": "Model real x,y; x^2+y^2=0; x*y!=0; impossible"}),
            expected_kind: "empty",
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "rabinowitsch-strict",
            request: json!({"operation": "construct", "problem": "Model real x; x>0; x<=0; impossible"}),
            expected_kind: "empty",
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "real-sos-inequality",
            request: json!({"operation": "construct", "problem": "Model real x,y; x^2-2*x*y+2*y^2+1<=0; impossible"}),
            expected_kind: "empty",
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "real-feasible-witness",
            request: json!({"operation": "construct", "problem": "Model real x,y; x^2+y^2<=5; x+y=3; impossible"}),
            expected_kind: "witness",
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "integer-real-sos-relaxation",
            request: json!({"operation": "construct", "problem": "Model integer x,y; x^2-2*x*y+2*y^2+1=0; impossible"}),
            expected_kind: "empty",
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "heron-sqrt-reflection",
            request: json!({"operation": "construct", "problem": "Model real x; minimum sqrt(x^2+1)+sqrt((x-3)^2+4)"}),
            expected_kind: "bound",
            expected_value: Some("3*sqrt(2)"),
            expect_lean_source: false,
        },
        Case {
            name: "semicircle-sqrt-max",
            request: json!({"operation": "construct", "problem": "Model real x; x^2<=1; maximum x+sqrt(1-x^2)"}),
            expected_kind: "bound",
            expected_value: Some("sqrt(2)"),
            expect_lean_source: false,
        },
        Case {
            name: "l1-ball-abs-max",
            request: json!({"operation": "construct", "problem": "Model real x,y; abs(x)+abs(y)<=1; maximum x+2*y"}),
            expected_kind: "bound",
            expected_value: Some("2"),
            expect_lean_source: false,
        },
        Case {
            name: "nonconvex-abs-max",
            request: json!({"operation": "construct", "problem": "Model real x; x>=-2; x<=2; maximum abs(x-1)-2*abs(x)"}),
            expected_kind: "bound",
            expected_value: Some("1"),
            expect_lean_source: false,
        },
        Case {
            name: "harmonic-trig-max",
            request: json!({"operation": "construct", "problem": "Model real t; maximum 3*sin(t)+4*cos(t)"}),
            expected_kind: "bound",
            expected_value: Some("5"),
            expect_lean_source: false,
        },
        Case {
            name: "tangent-arc-max",
            request: json!({"operation": "construct", "problem": "Model real t; cos(t)>=1/2; maximum tan(t)"}),
            expected_kind: "bound",
            expected_value: Some("sqrt(3)"),
            expect_lean_source: false,
        },
        Case {
            name: "exponential-amgm-min",
            request: json!({"operation": "construct", "problem": "Model real t; minimum exp(t)+4*exp(-t)"}),
            expected_kind: "bound",
            expected_value: Some("4"),
            expect_lean_source: false,
        },
        Case {
            name: "exponential-refutation",
            request: json!({"operation": "construct", "problem": "Model real t; exp(t)+exp(-t)<=1; impossible"}),
            expected_kind: "empty",
            expected_value: None,
            expect_lean_source: false,
        },
    ];

    let mut rows = Vec::with_capacity(cases.len());
    let mut lean_exported = 0usize;
    for case in &cases {
        let found = execute(&case.request)?;
        let cert = &found["certificate"];
        if cert.is_null() {
            return Err(format!("{}: unsolved ({})", case.name, found["reason"]));
        }
        let ans = &found["answer"];
        if ans["kind"].as_str() != Some(case.expected_kind) {
            return Err(format!(
                "{}: expected kind {}, got {}",
                case.name, case.expected_kind, ans
            ));
        }
        if let Some(expected) = case.expected_value {
            let got = ans["value"].as_str().unwrap_or("");
            if plain(got) != plain(expected) {
                return Err(format!(
                    "{}: expected value {expected}, got {got}",
                    case.name
                ));
            }
        }
        let replay = execute(&json!({"operation": "verify", "certificate": cert}))?;
        if replay["valid"] != true {
            return Err(format!("{}: native replay failed", case.name));
        }
        let lean = execute(&json!({"operation": "lean_source", "certificate": cert}));
        match (case.expect_lean_source, lean) {
            (true, Ok(_)) => lean_exported += 1,
            (true, Err(e)) => {
                return Err(format!(
                    "{}: expected Lean export, got error {e}",
                    case.name
                ))
            }
            (false, Err(e)) if e.contains("no Lean export") => {}
            (false, Ok(_)) => lean_exported += 1,
            (false, Err(e)) => {
                return Err(format!(
                    "{}: unexpected Lean refusal message {e}",
                    case.name
                ))
            }
        }
        rows.push(json!({
            "name": case.name,
            "kind": ans["kind"],
            "value": ans.get("value"),
            "work": found["work"],
            "verified": true,
            "lean_source": case.expect_lean_source,
        }));
    }

    // Domain-safety refusals: undefined radicands and mixed bare/transcendental uses.
    for rejected in [
        "Model real x; minimum sqrt(x)",
        "Model real x; x^2=576; find sqrt(x+1)",
        "Model real t; minimum t+sin(t)",
        "Model real t; minimum t+exp(t)",
        "Model real t; maximum tan(t)",
    ] {
        let res = execute(&json!({"operation": "construct", "problem": rejected}))?;
        if !res["certificate"].is_null() {
            return Err(format!("unsafe problem accepted: {rejected}"));
        }
    }

    // Adversarial tampering checks.
    let mut trig = execute(&json!({
        "operation": "construct",
        "problem": "Model real t; maximum 3*sin(t)+4*cos(t)"
    }))?["certificate"]
        .clone();
    trig["answer"]["example"]["t"] = json!("0");
    if execute(&json!({"operation": "verify", "certificate": trig}))?["valid"] != false {
        return Err("accepted tampered atan2 witness".into());
    }

    let mut exp_cert = execute(&json!({
        "operation": "construct",
        "problem": "Model real t; minimum exp(t)+4*exp(-t)"
    }))?["certificate"]
        .clone();
    exp_cert["answer"]["example"]["t"] = json!("ln(3)");
    if execute(&json!({"operation": "verify", "certificate": exp_cert}))?["valid"] != false {
        return Err("accepted tampered ln witness".into());
    }

    let mut refute_cert = execute(&json!({
        "operation": "construct",
        "problem": "Model real x,y; x^2+y^2=1; x+y=2; impossible"
    }))?["certificate"]
        .clone();
    refute_cert["problem"] = json!("Model real x,y; x^2+y^2=1; x+y=1; impossible");
    if execute(&json!({"operation": "verify", "certificate": refute_cert}))?["valid"] != false {
        return Err("accepted refutation on feasible problem".into());
    }

    Ok(json!({
        "cases": rows,
        "count": rows.len(),
        "lean_exported": lean_exported,
        "unsafe_rejected": 5,
        "tampering_rejected": 3,
    }))
}
