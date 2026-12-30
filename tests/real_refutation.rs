use nietslov::{
    execute,
    goal::{discover, Answer, DEFAULT_BUDGET},
};
use serde_json::json;

#[test]
fn real_refutation_and_divisors_verify_and_reject_tampering() {
    let cases = [
        (
            "Model real a,b; a*b!=0; maximum a*b/(a^2+b^2)",
            "bound",
            Some("1/2"),
        ),
        (
            "Model real a,b; a*b!=0; a<=2; maximum a*b/(a^2+b^2)",
            "bound",
            Some("1/2"),
        ),
        (
            "Model real x,y; x^2+y^2=1; x+y=2; impossible",
            "empty",
            None,
        ),
        (
            "Model real x,y; x^2+y^2=0; x*y!=0; impossible",
            "empty",
            None,
        ),
        ("Model real x; x>0; x<=0; impossible", "empty", None),
        (
            "Model real x,y; x^2-2*x*y+2*y^2+1<=0; impossible",
            "empty",
            None,
        ),
        (
            "Model integer x,y; x^2-2*x*y+2*y^2+1=0; impossible",
            "empty",
            None,
        ),
        (
            "Model real x,y; x^2+y^2<=5; x+y=3; impossible",
            "witness",
            None,
        ),
    ];
    for (problem, kind, value) in cases {
        let d = discover(problem, DEFAULT_BUDGET);
        let c = d
            .certificate
            .unwrap_or_else(|| panic!("{problem}: {:?}", d.reason));
        let ans = json!(c.answer);
        assert_eq!(ans["kind"], kind, "{problem}");
        if let Some(v) = value {
            assert_eq!(ans["value"], v, "{problem}");
        }
        assert!(c.verify(), "{problem}");
    }

    // Tampered refutation targeting a feasible problem must fail verification.
    let mut c = discover(
        "Model real x,y; x^2+y^2=1; x+y=2; impossible",
        DEFAULT_BUDGET,
    )
    .certificate
    .unwrap();
    c.problem = "Model real x,y; x^2+y^2=1; x+y=1; impossible".into();
    assert!(!c.verify() && c.lean_source().is_err());

    // Tampered divisor proof on an actually zero-able divisor must fail verification.
    let mut div = discover(
        "Model real a,b; a*b!=0; maximum a*b/(a^2+b^2)",
        DEFAULT_BUDGET,
    )
    .certificate
    .unwrap();
    div.problem = "Model real a,b; maximum a*b/(a^2+b^2)".into();
    assert!(!div.verify());
}

#[test]
fn real_impossible_manifest_compiles_and_verifies() {
    let res = execute(&json!({
        "operation": "manifest",
        "manifest": {
            "version": 1,
            "unknowns": {"x": "real", "y": "real"},
            "constraints": ["x^2 + y^2 = 1", "x + y = 2"],
            "goal": {"impossible": true}
        }
    }))
    .unwrap();
    assert_eq!(res["answer"]["kind"], "empty");
    let ver = execute(&json!({
        "operation": "verify",
        "certificate": res["certificate"]
    }))
    .unwrap();
    assert_eq!(ver["valid"], true);

    let feasible = execute(&json!({
        "operation": "manifest",
        "manifest": {
            "version": 1,
            "unknowns": {"x": "real", "y": "real"},
            "constraints": ["x^2 + y^2 <= 5", "x + y = 3"],
            "goal": {"impossible": true}
        }
    }))
    .unwrap();
    assert_eq!(feasible["answer"]["kind"], "witness");
    let ver = execute(&json!({
        "operation": "verify",
        "certificate": feasible["certificate"]
    }))
    .unwrap();
    assert_eq!(ver["valid"], true);
}

#[test]
fn algebraic_lifting_covers_sqrt_abs_min_max_trig_exp_and_rejects_unsafe() {
    let solved = [
        (
            "Model real x; minimum sqrt(x^2+1)+sqrt((x-3)^2+4)",
            "0 + 3*sqrt(2)",
        ),
        (
            "Model real x; x^2<=1; maximum x+sqrt(1-x^2)",
            "0 + 1*sqrt(2)",
        ),
        ("Model nonnegative x,y; x+y=2; maximum sqrt(x)+sqrt(y)", "2"),
        ("Model real x; minimum abs(x-1)+abs(x-3)", "2"),
        ("Model real x,y; abs(x)+abs(y)<=1; maximum x+2*y", "2"),
        ("Model real x; x>=-2; x<=2; maximum abs(x-1)-2*abs(x)", "1"),
        (
            "Model real x,y; x>=0; y>=0; x+y=4; maximum min(x,2*y)+min(y,3)",
            "4",
        ),
        ("Model real t; maximum 3*sin(t)+4*cos(t)", "5"),
        ("Model real t; maximum cos(2*t)+cos(t)", "2"),
        ("Model real a,b; maximum sin(a)*cos(b)+cos(a)*sin(b)", "1"),
        ("Model real t; cos(t)>=1/2; maximum tan(t)", "0 + 1*sqrt(3)"),
        ("Model real t; minimum exp(t)+4*exp(-t)", "4"),
        ("Model real t; minimum exp(2*t)-2*exp(t)+5", "4"),
        ("Model nonnegative t; minimum exp(t)+4*exp(-t)", "4"),
    ];
    for (problem, expected) in solved {
        let d = discover(problem, DEFAULT_BUDGET);
        let c = d
            .certificate
            .unwrap_or_else(|| panic!("{problem}: {:?}", d.reason));
        assert_eq!(json!(c.answer)["value"], expected, "{problem}");
        assert!(c.verify(), "{problem}");
        let err = c.lean_source().unwrap_err();
        assert!(err.contains("no Lean export"), "{problem}: {err}");
    }

    for imp in [
        "Model real t; 3*sin(t)+4*cos(t)>=6; impossible",
        "Model real t; exp(t)+exp(-t)<=1; impossible",
    ] {
        let c = discover(imp, DEFAULT_BUDGET).certificate.unwrap();
        assert_eq!(c.answer, Answer::Empty, "{imp}");
        assert!(c.verify(), "{imp}");
    }

    // Domain-safety refusals.
    for rejected in [
        "Model real x; minimum sqrt(x)",
        "Model real x; x^2=576; find sqrt(x+1)",
        "Model real t; minimum t+sin(t)",
        "Model real t; minimum t+exp(t)",
        "Model real t; maximum tan(t)",
    ] {
        assert!(
            discover(rejected, DEFAULT_BUDGET).certificate.is_none(),
            "should reject: {rejected}"
        );
    }

    // Tampered lifted witnesses must be rejected.
    let mut trig = discover("Model real t; maximum 3*sin(t)+4*cos(t)", DEFAULT_BUDGET)
        .certificate
        .unwrap();
    if let Answer::Bound {
        ref mut example, ..
    } = trig.answer
    {
        example.insert("t".into(), "atan2(4/5, 3/5)".into());
    }
    assert!(!trig.verify());

    let mut exp_c = discover("Model real t; minimum exp(t)+4*exp(-t)", DEFAULT_BUDGET)
        .certificate
        .unwrap();
    if let Answer::Bound {
        ref mut example, ..
    } = exp_c.answer
    {
        example.insert("t".into(), "0".into());
    }
    assert!(!exp_c.verify());
}

#[test]
#[ignore = "requires Lean 4.37.1"]
fn real_refutation_and_refuted_divisors_verify_in_lean() {
    for problem in [
        "Model real x,y; x^2+y^2=1; x+y=2; impossible",
        "Model real x,y; x^2+y^2=0; x*y!=0; impossible",
        "Model real x; x>0; x<=0; impossible",
        "Model real x,y; x^2-2*x*y+2*y^2+1<=0; impossible",
        "Model real x,y; x^2+y^2<=5; x+y=3; impossible",
        "Model integer x,y; x^2-2*x*y+2*y^2+1=0; impossible",
        "Model real a,b; a*b!=0; a<=2; maximum a*b/(a^2+b^2)",
    ] {
        let c = discover(problem, DEFAULT_BUDGET)
            .certificate
            .unwrap_or_else(|| panic!("no certificate for {problem}"));
        assert!(c.verify(), "{problem}");
        assert!(
            nietslov::lean::verify_goal(&c).unwrap_or_else(|e| panic!("{problem}: {e}")),
            "Lean rejected {problem}"
        );
    }
}
