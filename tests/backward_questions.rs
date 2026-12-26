use nietslov::{
    execute,
    goal::{discover, discover_direct, Answer, Certificate, Resources, DEFAULT_BUDGET},
    lean,
};
use serde_json::json;

#[path = "common/worked.rs"]
mod worked;

const LINES: &str = "Model real x,y,z; x+y=10; x>=5; y>=5; x*z=20; find z";
const THROUGH: &str = "Model real x,y,z,v; x*y>=7; x*y<=7; z=x^2*y^2; v=3*z+2; maximum v";
const MIN: &str = "Model real x,y,z; x*y>=3; x*y<=3; z>=-1; z<=2; minimum x^2*y^2+z";
const MAX: &str = "Model real x,y,z; x*y>=3; x*y<=3; z>=-1; z<=2; maximum 2*x^2*y^2-3*z+1";

fn proved(p: &str, expected: &str) -> Certificate {
    assert!(discover_direct(p, DEFAULT_BUDGET).certificate.is_none());
    let d = discover(p, DEFAULT_BUDGET);
    assert!(d.work <= DEFAULT_BUDGET);
    let c = d.certificate.unwrap();
    assert_eq!(c.problem, p);
    assert_eq!(json!(c.answer)["value"], expected);
    assert!(c
        .verify_with_resources(Resources::with_work(d.work))
        .unwrap());
    assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
    c
}

#[test]
fn follow_dependencies_and_prove_the_original_goal() {
    proved(THROUGH, "149");
    for (name, cert) in [
        ("value-pinned-by-its-limits", proved(LINES, "4")),
        ("product-between-equal-limits", proved(MIN, "8")),
    ] {
        assert_eq!(
            execute(&worked::request(name)).unwrap()["certificate"],
            json!(cert)
        );
    }
    proved(MAX, "22");
    proved(
        "Model real x,y,z; 2*x*y>=6; 2*x*y<=6; z/2>=-1; z<=2; minimum x^2*y^2+z/2",
        "8",
    );
}

#[test]
fn reject_tampered_proofs_and_unattained_endpoints() {
    let reject = |mut c: Certificate, edit: fn(&mut Certificate)| {
        edit(&mut c);
        assert!(!c.verify());
        assert!(c.lean_source().is_err());
    };
    let c = proved(MIN, "8");
    reject(c.clone(), |c| {
        c.problem = c.problem.replace("minimum", "maximum")
    });
    reject(c.clone(), |c| {
        if let Answer::Bound { value, .. } = &mut c.answer {
            *value = "9".into();
        }
    });
    reject(c, |c| {
        if let Answer::Bound { example, .. } = &mut c.answer {
            example.insert("z".into(), "0".into());
        }
    });
    for p in [
        MIN.replace("z>=", "z>"),
        MIN.replace("<=3", "<=2"),
        LINES.replace("x>=5", "x>=4"),
        LINES.replace("x>=5", "x>5"),
    ] {
        assert!(discover(&p, DEFAULT_BUDGET).certificate.is_none());
    }
    assert!(discover(MIN, 128).certificate.is_none());
}

#[test]
#[ignore = "requires Lean 4.37.1"]
fn external_replay_uses_only_original_assumptions() {
    for p in [LINES, THROUGH, MIN, MAX] {
        let c = discover(p, DEFAULT_BUDGET).certificate.unwrap();
        assert!(lean::verify_goal(&c).unwrap());
    }
}
