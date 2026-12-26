use nietslov::{
    execute,
    goal::{discover, discover_with_resources, Answer, Resources, DEFAULT_BUDGET},
};
use serde_json::json;

#[path = "common/worked.rs"]
mod worked;

fn solved(problem: &str, expected: &str) {
    let d = discover(problem, DEFAULT_BUDGET);
    let mut c = d
        .certificate
        .unwrap_or_else(|| panic!("{problem}: {:?}", d.reason));
    assert!(c.verify());
    let (Answer::Extremum { value, example, .. } | Answer::Bound { value, example, .. }) =
        &mut c.answer
    else {
        panic!("{problem}")
    };
    assert_eq!(value, expected);
    *example.values_mut().next().unwrap() = "9999".into();
    assert!(!c.verify());
}

#[test]
fn same_image_different_roles_and_constraints() {
    solved(
        "Model natural u,v,p,q; u>0; v>0; p>0; q>0; u<p; q^3+2*p^2=2*u^2+v^3; minimum 2*u^2+v^3",
        "99",
    );
    // Neither order nor distinctness can be assumed without a predicate.
    solved(
        "Model natural a,b,c,d; a>0; b>0; c>0; d>0; a<c; a^2+b^2=c^2+d^2; minimum a^2+b^2",
        "5",
    );
    solved(
        "Model natural a,b,c,d; a>0; a<=b; c>0; c<=d; a^2+b^2=c^2+d^2; minimum a^2+b^2",
        "2",
    );
    let q = "Model natural a,b,c,d; a>0; a<=b; a<c; c<=d; a^2+b^2=c^2+d^2; b>7; minimum a^2+b^2";
    solved(q, "65");
    // Below 7 no sum of two squares has a second form with these orders.
    let c = discover(&q.replace("b>7", "b<7"), DEFAULT_BUDGET)
        .certificate
        .unwrap();
    assert_eq!(c.answer, Answer::Empty);
    assert!(c.verify());
    // 50 = 1 + 49 = 25 + 25 is a point once b may be 7.
    let mut bad = c.clone();
    bad.problem = bad.problem.replace("b<7", "b<8");
    assert!(!bad.verify());
    let mut forms = std::collections::HashMap::<u32, Vec<(u32, u32)>>::new();
    for b in 1..7 {
        for a in 1..=b {
            forms.entry(a * a + b * b).or_default().push((a, b));
        }
    }
    assert!(forms.values().all(|f| f.len() == 1));
    solved("Model natural a,b,c,d,e,f; a>0; a<=b; a<c; c<=d; c<e; e<=f; a^2+b^2=c^2+d^2; e^2+f^2=c^2+d^2; minimum a^2+b^2","325");
}

#[test]
fn storage_is_reused_and_interrupted_search_never_claims_minimality() {
    let q = &*worked::question("square-plus-cube-in-two-ways");
    let mut limits = Resources::default();
    let d = discover_with_resources(q, limits);
    assert_eq!(d.factorization.unwrap().variables, 4);
    // The search keeps tables only where they fit and finds the same without.
    limits.table_bytes = 0;
    let bare = discover_with_resources(q, limits);
    limits.work = bare.work;
    let c = discover_with_resources(q, limits).certificate.unwrap();
    for c in [&c, bare.certificate.as_ref().unwrap()] {
        assert_eq!(json!(c), json!(d.certificate.as_ref().unwrap()));
    }
    assert!(c.verify_with_resources(limits).unwrap());
    limits.work -= 1;
    let short = discover_with_resources(q, limits);
    assert!(short.certificate.is_none());
    assert_eq!(short.reason.as_deref(), Some("budget exhausted"));
    assert_eq!(
        c.verify_with_resources(Resources::with_work(1))
            .unwrap_err(),
        "budget exhausted"
    );
}

#[test]
fn affine_shifts_signs_and_singular_blocks() {
    solved("Model real x,y,z,t; (x-y)^2+(x-z)^2+(x-t)^2+(y-z)^2+(y-t)^2+(z-t)^2=11; minimum (x-y)^4+(x-z)^4+(x-t)^4+(y-z)^4+(y-t)^4+(z-t)^4","121/4");
    solved(
        "Model real a,b,c,d,e; a^2+b^2+c^2+d^2+e^2=7; maximum a^4+b^4+c^4+d^4+e^4",
        "49",
    );
    solved(
        "Model real a,b,c,d; a*c+b*d=3; maximum -(a^2+b^2)*(c^2+d^2)",
        "-9",
    );
}

#[test]
fn reject_unsupported_directions_and_unattained_limits() {
    for problem in [
        "Model real a,b,c,d; a*c+b*d=3; minimum (a*c)^2+(b*d)^2+a^2*d^2",
        "Model real a,b,c,d; a*c+b*d=3; minimum 2*(a*c)^2+2*(b*d)^2+a^2*d^2-3*b^2*c^2",
        "Model real a,b,c,d,e; a^2+b^2+c^2+d^2+e^2=7; a>=3; minimum a^4+b^4+c^4+d^4+e^4",
    ] {
        assert!(
            discover(problem, DEFAULT_BUDGET).certificate.is_none(),
            "{problem}"
        );
    }
    // Not a sum of pair terms. With c=d=e the rest is a form in two unknowns
    // whose least value is irrational.
    let form =
        "Model real a,b,c,d,e; a^2+b^2+c^2+d^2+e^2=7; minimum a^4+b^4+c^4+d^4+e^4-10*(a*b^3-a^3*b)";
    let c = discover(form, DEFAULT_BUDGET).certificate.unwrap();
    assert!(c.verify());
    assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == "147/4 + -49/4*sqrt(101)"));
}

#[test]
fn native_verification_binds_value_proof_and_witness() {
    for (name, kind) in [
        ("products-with-a-given-sum", "bound"),
        ("least-fourth-powers", "bound"),
        ("square-plus-cube-in-two-ways", "extremum"),
    ] {
        let d = execute(&worked::request(name)).unwrap();
        assert_eq!(d["answer"]["kind"], kind);
        let mut req = json!({"operation":"verify","certificate":d["certificate"]});
        assert_eq!(execute(&req).unwrap()["valid"], true);
        let proof = if kind == "bound" {
            ("proof", json!({"squares":{"squares":[]}}))
        } else {
            assert_eq!(d["answer"]["identity"], "sublevel");
            req["verifier"] = json!("lean");
            assert!(execute(&req).unwrap_err().contains("no Lean export"));
            req["verifier"] = json!("native");
            ("identity", json!("critical"))
        };
        for (field, v) in [("value", json!("0")), ("example", json!({})), proof] {
            req["certificate"] = d["certificate"].clone();
            req["certificate"]["answer"][field] = v;
            assert_eq!(execute(&req).unwrap()["valid"], false, "{name} {field}");
        }
    }
}
