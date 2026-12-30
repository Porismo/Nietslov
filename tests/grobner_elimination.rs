use nietslov::{
    execute,
    goal::{discover, Answer, DEFAULT_BUDGET},
    lean,
};
use serde_json::json;

#[test]
fn grobner_rur_nullstellensatz_and_kkt_verify_and_reject_tampering() {
    // 1. Rational RUR + work monotonicity + tampering
    let q = "Solve x^2+y^2=5; x*y=2 over the reals";
    let d = discover(q, DEFAULT_BUDGET);
    let c = d
        .certificate
        .unwrap_or_else(|| panic!("{q}: {:?}", d.reason));
    assert!(c.verify(), "{q}");
    assert!(c.projection.as_ref().is_some_and(|p| p.rur.is_some()));
    assert!(discover(q, d.work - 1).certificate.is_none(), "{q}");
    let Answer::RealPoints { variables, points } = &c.answer else {
        panic!("expected RealPoints, got {:?}", c.answer);
    };
    assert_eq!(variables, &["x", "y"]);
    assert_eq!(points.len(), 4);

    let mut bad = c.clone();
    if let Answer::RealPoints { points, .. } = &mut bad.answer {
        points.pop();
    }
    assert!(!bad.verify());
    assert!(bad.lean_source().is_err());

    // 2. Guarded rational RUR
    let gq = "Solve x^2+y^2=5; x*y=2; x>0; y>x over the reals";
    let gd = discover(gq, DEFAULT_BUDGET);
    let gc = gd.certificate.unwrap();
    assert!(gc.verify());
    let Answer::RealPoints { points, .. } = &gc.answer else {
        panic!("expected RealPoints");
    };
    assert_eq!(points.len(), 1);
    assert_eq!(points[0][0].lower, "1");
    assert_eq!(points[0][1].lower, "2");

    // 3. Irrational RUR (clean refusal for Lean export)
    let iq = "Solve x^2+y^2=3; x*y=1 over the reals";
    let ic = discover(iq, DEFAULT_BUDGET).certificate.unwrap();
    assert!(ic.verify());
    let err = ic.lean_source().unwrap_err();
    assert!(err.contains("no Lean export"), "{err}");

    // 4. Nullstellensatz Solve + Model pure-equation proof
    let nq = "Solve x^4+y^2=1; x^2+y^4=1; x*y=2 over the reals";
    let nc = discover(nq, DEFAULT_BUDGET).certificate.unwrap();
    assert!(nc.verify());
    let Answer::RealPoints { points, .. } = &nc.answer else {
        panic!("expected empty RealPoints");
    };
    assert!(points.is_empty());

    let m = execute(&json!({
        "operation": "construct",
        "problem": "Model real x,y,z; x^3+y=1; y^3+z=1; z^3+x=1; x*y*z=2; impossible",
        "budget": {"work": 16384, "without": ["refutation"]}
    }))
    .unwrap();
    assert_eq!(m["answer"]["kind"], "empty");
    assert_eq!(
        execute(&json!({"operation": "verify", "certificate": m["certificate"]})).unwrap()["valid"],
        true
    );

    // 5. KKT critical points without squares
    let k = execute(&json!({
        "operation": "construct",
        "problem": "Model real x,y; x^2+y^2=1; maximum x^3+y",
        "budget": {"work": 16384, "without": ["squares"]}
    }))
    .unwrap();
    assert_eq!(k["answer"]["kind"], "algebraic_extremum");
    assert_eq!(k["answer"]["value"]["closed"], "sqrt((63+5*sqrt(5))/54)");
    assert_eq!(
        execute(&json!({"operation": "verify", "certificate": k["certificate"]})).unwrap()["valid"],
        true
    );
    let mut kbad = k["certificate"].clone();
    kbad["problem"] = json!("Model real x,y; x^2+y^2=1; minimum x^3+y");
    assert_eq!(
        execute(&json!({"operation": "verify", "certificate": kbad})).unwrap()["valid"],
        false
    );
}

#[test]
fn grobner_manifest_multivariate_real_solve() {
    let res = execute(&json!({
        "operation": "manifest",
        "manifest": {
            "version": 1,
            "unknowns": {"x": "positive", "y": "positive"},
            "constraints": ["x^2+y^2=5", "x*y=2"],
            "goal": {"solve": "all"}
        }
    }))
    .unwrap();
    assert_eq!(res["status"], "found");
    assert_eq!(res["answer"]["kind"], "real_points");
    assert_eq!(res["answer"]["points"], json!([["1", "2"], ["2", "1"]]));
    let ver = execute(&json!({
        "operation": "verify",
        "certificate": res["certificate"],
        "manifest": {
            "version": 1,
            "unknowns": {"x": "positive", "y": "positive"},
            "constraints": ["x^2+y^2=5", "x*y=2"],
            "goal": {"solve": "all"}
        }
    }))
    .unwrap();
    assert_eq!(ver["valid"], true);
}

#[test]
#[ignore = "requires Lean 4.37.1"]
fn lean_accepts_grobner_rur_and_nullstellensatz_proofs() {
    let problems = [
        "Solve x^2+y^2=5; x*y=2 over the reals",
        "Solve x^2+y^2=5; x*y=2; x>0; y>x over the reals",
        "Solve x^2+y^2+1=0; x-y=0 over the reals",
        "Solve x^3-y=0; y^2-x=0 over the reals",
        "Solve x+y+z=6; x*y+y*z+z*x=11; x*y*z=6 over the reals",
        "Solve x^4+y^2=1; x^2+y^4=1; x*y=2 over the reals",
        "Solve x^2-y=1; y^2-z=1; z^2-x=1; x*y*z=0 over the reals",
        "Determine x^5+y^5+z^5 given x+y+z=6; x^2+y^2+z^2=14; x^3+y^3+z^3=36",
    ];
    for problem in problems {
        let c = discover(problem, DEFAULT_BUDGET)
            .certificate
            .unwrap_or_else(|| panic!("{problem}"));
        assert!(
            lean::verify_goal(&c).unwrap_or_else(|e| panic!("{problem}: {e}")),
            "{problem}"
        );
    }

    // Pure Nullstellensatz Model refutation verified by Squares.lean in Lean 4.37.1
    let m = execute(&json!({
        "operation": "construct",
        "problem": "Model real x,y,z; x^3+y=1; y^3+z=1; z^3+x=1; x*y*z=2; impossible",
        "budget": {"work": 16384, "without": ["refutation"]}
    }))
    .unwrap();
    let lv = execute(&json!({
        "operation": "verify",
        "certificate": m["certificate"],
        "verifier": "lean"
    }))
    .unwrap();
    assert_eq!(lv["valid"], true);
}
