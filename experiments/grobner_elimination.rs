//! Multivariate grevlex Gröbner basis, Hilbert Nullstellensatz refutations,
//! Rouillier Rational Univariate Representation (`Answer::RealPoints`),
//! multivariate elimination (`Determine` / `Image`), and compact equality-
//! constrained KKT critical-point optimization (`KktProof`), all under
//! `Rule::Grobner`.
//!
//! Every accepted certificate is checked natively, Lean exportability or
//! consistent `no Lean export` refusal is verified, and tampered certificates
//! must fail replay.
use crate::{execute, Result};
use serde_json::{json, Value};

struct Case {
    name: &'static str,
    request: Value,
    expected_kind: &'static str,
    expected_len: Option<usize>,
    expected_value: Option<&'static str>,
    expect_lean_source: bool,
}

pub fn study() -> Result<Value> {
    let cases = [
        Case {
            name: "rur-circle-hyperbola-rational",
            request: json!({"operation": "construct", "problem": "Solve x^2+y^2=5; x*y=2 over the reals"}),
            expected_kind: "real_points",
            expected_len: Some(4),
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "rur-circle-hyperbola-guarded",
            request: json!({"operation": "construct", "problem": "Solve x^2+y^2=5; x*y=2; x>0; y>x over the reals"}),
            expected_kind: "real_points",
            expected_len: Some(1),
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "rur-circle-hyperbola-irrational",
            request: json!({"operation": "construct", "problem": "Solve x^2+y^2=3; x*y=1 over the reals"}),
            expected_kind: "real_points",
            expected_len: Some(4),
            expected_value: None,
            expect_lean_source: false,
        },
        Case {
            name: "rur-empty-real-variety",
            request: json!({"operation": "construct", "problem": "Solve x^2+y^2+1=0; x-y=0 over the reals"}),
            expected_kind: "real_points",
            expected_len: Some(0),
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "rur-cubic-parabola-complex-factor",
            request: json!({"operation": "construct", "problem": "Solve x^3-y=0; y^2-x=0 over the reals"}),
            expected_kind: "real_points",
            expected_len: Some(2),
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "rur-symmetric-3var-6roots",
            request: json!({"operation": "construct", "problem": "Solve x+y+z=6; x*y+y*z+z*x=11; x*y*z=6 over the reals"}),
            expected_kind: "real_points",
            expected_len: Some(6),
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "rur-mixed-rational-quartic",
            request: json!({"operation": "construct", "problem": "Solve x^2+y^2=10; x^3+y^3=28 over the reals"}),
            expected_kind: "real_points",
            expected_len: Some(4),
            expected_value: None,
            expect_lean_source: false,
        },
        Case {
            name: "rur-manifest-real-solve",
            request: json!({
                "operation": "manifest",
                "manifest": {
                    "version": 1,
                    "unknowns": {"x": "real", "y": "real"},
                    "constraints": ["x^2+y^2=5", "x*y=2"],
                    "goal": {"solve": "all"}
                }
            }),
            expected_kind: "real_points",
            expected_len: Some(4),
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "rur-manifest-positive-solve",
            request: json!({
                "operation": "manifest",
                "manifest": {
                    "version": 1,
                    "unknowns": {"x": "positive", "y": "positive"},
                    "constraints": ["x^2+y^2=5", "x*y=2"],
                    "goal": {"solve": "all"}
                }
            }),
            expected_kind: "real_points",
            expected_len: Some(2),
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "nullstellensatz-solve-deg4",
            request: json!({"operation": "construct", "problem": "Solve x^4+y^2=1; x^2+y^4=1; x*y=2 over the reals"}),
            expected_kind: "real_points",
            expected_len: Some(0),
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "nullstellensatz-solve-3var-cyclic",
            request: json!({"operation": "construct", "problem": "Solve x^2-y=1; y^2-z=1; z^2-x=1; x*y*z=0 over the reals"}),
            expected_kind: "real_points",
            expected_len: Some(0),
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "nullstellensatz-model-pure-equations",
            request: json!({
                "operation": "construct",
                "problem": "Model real x,y,z; x^3+y=1; y^3+z=1; z^3+x=1; x*y*z=2; impossible",
                "budget": {"work": 16384, "without": ["refutation"]}
            }),
            expected_kind: "empty",
            expected_len: None,
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "grobner-determine-3var-power-sum",
            request: json!({"operation": "construct", "problem": "Determine x^5+y^5+z^5 given x+y+z=6; x^2+y^2+z^2=14; x^3+y^3+z^3=36"}),
            expected_kind: "determined",
            expected_len: None,
            expected_value: Some("276"),
            expect_lean_source: true,
        },
        Case {
            name: "grobner-image-3var-cyclic",
            request: json!({"operation": "construct", "problem": "Image x^3+y^3+z^3-3*x*y*z given x^2-y*z=4; y^2-z*x=1; z^2-x*y=-2"}),
            expected_kind: "image",
            expected_len: Some(2),
            expected_value: None,
            expect_lean_source: true,
        },
        Case {
            name: "kkt-sphere-cubic-without-squares",
            request: json!({
                "operation": "construct",
                "problem": "Model real x,y; x^2+y^2=1; maximum x^3+y",
                "budget": {"work": 16384, "without": ["squares"]}
            }),
            expected_kind: "algebraic_extremum",
            expected_len: None,
            expected_value: Some("sqrt((63+5*sqrt(5))/54)"),
            expect_lean_source: false,
        },
    ];

    let mut rows = Vec::new();
    let mut lean_sources = 0usize;
    for case in &cases {
        let res = execute(&case.request)?;
        if res["status"] != "found" {
            return Err(format!("{}: expected found, got {res}", case.name));
        }
        let ans = &res["answer"];
        if ans["kind"] != case.expected_kind {
            return Err(format!(
                "{}: expected kind {}, got {}",
                case.name, case.expected_kind, ans["kind"]
            ));
        }
        if let Some(len) = case.expected_len {
            let arr = ans
                .get("points")
                .or_else(|| ans.get("values"))
                .and_then(Value::as_array)
                .ok_or_else(|| format!("{}: missing list in answer", case.name))?;
            if arr.len() != len {
                return Err(format!(
                    "{}: expected {len} items, got {}",
                    case.name,
                    arr.len()
                ));
            }
        }
        if let Some(expected) = case.expected_value {
            let got = ans["value"]
                .as_str()
                .or_else(|| ans["value"]["closed"].as_str())
                .unwrap_or("");
            if got != expected {
                return Err(format!(
                    "{}: expected value {expected}, got {got}",
                    case.name
                ));
            }
        }
        let cert = &res["certificate"];
        let mut verify_req = json!({"operation": "verify", "certificate": cert});
        if let Some(m) = case.request.get("manifest") {
            verify_req["manifest"] = m.clone();
        }
        let ver = execute(&verify_req)?;
        if ver["valid"] != true {
            return Err(format!("{}: native replay failed", case.name));
        }
        let mut lean_req = json!({"operation": "lean_source", "certificate": cert});
        if let Some(m) = case.request.get("manifest") {
            lean_req["manifest"] = m.clone();
        }
        let lean = execute(&lean_req);
        if case.expect_lean_source {
            lean.map_err(|e| format!("{}: expected Lean source, got {e}", case.name))?;
            lean_sources += 1;
        } else {
            let err = lean
                .err()
                .ok_or_else(|| format!("{}: expected Lean refusal", case.name))?;
            if !err.contains("no Lean export") {
                return Err(format!("{}: unexpected refusal {err}", case.name));
            }
        }
        rows.push(json!({
            "name": case.name,
            "kind": ans["kind"],
            "work": res["work"],
            "verified": true,
            "lean_source": case.expect_lean_source,
        }));
    }

    // Tamper checks: altered RUR points, altered Nullstellensatz target, and altered KKT value must all fail.
    let mut tamper_rejected = 0usize;

    let mut rur_cert = execute(&json!({
        "operation": "construct",
        "problem": "Solve x^2+y^2=5; x*y=2 over the reals"
    }))?["certificate"]
        .clone();
    rur_cert["answer"]["points"].as_array_mut().unwrap().pop();
    if execute(&json!({"operation": "verify", "certificate": rur_cert}))?["valid"] != false {
        return Err("tampered RUR missing-point certificate was accepted".into());
    }
    tamper_rejected += 1;

    let mut null_cert = execute(&json!({
        "operation": "construct",
        "problem": "Solve x^4+y^2=1; x^2+y^4=1; x*y=2 over the reals"
    }))?["certificate"]
        .clone();
    null_cert["problem"] = json!("Solve x^2+y^2=5; x*y=2 over the reals");
    if execute(&json!({"operation": "verify", "certificate": null_cert}))?["valid"] != false {
        return Err("tampered Nullstellensatz certificate was accepted".into());
    }
    tamper_rejected += 1;

    let mut kkt_cert = execute(&json!({
        "operation": "construct",
        "problem": "Model real x,y; x^2+y^2=1; maximum x^3+y",
        "budget": {"work": 16384, "without": ["squares"]}
    }))?["certificate"]
        .clone();
    kkt_cert["problem"] = json!("Model real x,y; x^2+y^2=1; minimum x^3+y");
    if execute(&json!({"operation": "verify", "certificate": kkt_cert}))?["valid"] != false {
        return Err("tampered KKT certificate was accepted".into());
    }
    tamper_rejected += 1;

    Ok(json!({
        "cases": rows,
        "total": cases.len(),
        "lean_sources": lean_sources,
        "tamper_rejected": tamper_rejected,
    }))
}
