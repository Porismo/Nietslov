//! Averages over random numbers and matrices, densities and walks. Each is an
//! exact average, a constant term, a quotient of integrals or a probability.
use nietslov::{
    goal::{Answer, Resources},
    manifest::Manifest,
};
use serde_json::{json, Value};

fn input(mut body: Value) -> Manifest {
    body["version"] = json!(1);
    Manifest::from_value(&body).unwrap()
}
fn exact(body: Value, answer: &str) {
    let m = input(body);
    let r = m.discover(10_000_000).unwrap();
    let mut c = r
        .certificate()
        .unwrap_or_else(|| panic!("{m:?} {:?}", r.result.reason));
    let value = match &c.proof.answer {
        Answer::Value { value } => value,
        Answer::Count { count } => count,
        _ => panic!(),
    };
    assert_eq!(value, answer);
    let budget = Resources::with_work(r.result.work);
    assert!(c.verify_against(&m, Some(budget)).unwrap());
    let short = Resources::with_work(budget.work - 1);
    assert!(m
        .discover_with_resources(short)
        .unwrap()
        .certificate()
        .is_none());
    assert!(c.verify_against(&m, Some(Resources::with_work(0))).is_err());
    let mut legacy = c.clone();
    legacy.proof.finite = None;
    assert!(legacy.verify_against(&m, Some(short)).is_err());
    c.proof.answer = Answer::Value {
        value: "-999".into(),
    };
    assert!(!c.verify_against(&m, Some(budget)).unwrap());
}
fn constant(expr: String, answer: &str) {
    exact(json!({"goal":{"evaluate":expr}}), answer);
}

#[test]
fn scalar_moments_and_exact_replay() {
    let normal = json!({"h":{"normal":{"mean":0,"variance":1}}});
    // E[h^34] = 33!!
    let v = (1..34)
        .step_by(2)
        .map(|k| k as u128)
        .product::<u128>()
        .to_string();
    for f in ["h^34", "h^17*h^17"] {
        exact(json!({"unknowns":normal,"goal":{"expectation":f}}), &v);
    }
    exact(
        json!({"unknowns":normal,"goal":{"evaluate":"expectation(h^6)-expectation(h^2)*expectation(h^4)"}}),
        "12",
    );
    exact(
        json!({"unknowns":normal,"goal":{"expectation":"(h/2)^4"}}),
        "3/16",
    );
}

// The eigenvalues of a random unitary matrix have the squared differences as
// density. Every factor below is multiplied by all its variables, so an
// average is one coefficient.
#[test]
fn averages_over_unitary_matrices_are_constant_terms() {
    let pairs = "(x-y)*(y-x)*(x-z)*(z-x)*(y-z)*(z-y)";
    let factor = "(2*x-1)*(2-x)*(2*y-1)*(2-y)*(2*z-1)*(2-z)";
    constant(
        format!("coefficient(coefficient(coefficient({factor}*{pairs},x,3),y,3),z,3)/6"),
        "85",
    );
    // The two eigenvalues of a unitary symplectic matrix are x and 1/x.
    constant("coefficient((x^2+1)^4*(1-x^2),x,4)".into(), "2");
    constant("coefficient((1-x)^4*(1-x^2),x,2)".into(), "5");
}

#[test]
fn positive_weights_and_unions() {
    for (density, v) in [("1", "1/4"), ("(x-y)^2", "1/16"), ("(x-y)^4", "1/64")] {
        let part = |top: &str| format!("integral(integral({density},x,0,{top}),y,0,{top})");
        constant(format!("{}/{}", part("1/2"), part("1")), v);
    }
    // A density that is zero somewhere has no quotient to report.
    let none = "integral(x,x,0,1/2)/(integral(x,x,0,1)-1/2)";
    let found = input(json!({"goal":{"evaluate":none}}))
        .discover(10_000_000)
        .unwrap();
    assert!(found.certificate().is_none());
}

fn walks(event: &str) -> Value {
    json!({"given":{"start":{"entries":[[1,3]]}},
        "unknowns":{"s":{"type":"function","from":["1..2","1..2"],"to":[-1,1]}},
        "definitions":{"X":{"indices":{"i":"1..2","t":"1..2"},"value":"start(1,i)+sum(u in 1..t: s(i,u))"}},
        "constraints":[{"forall":{"i":"1..2"},"require":"X(i,2)=start(1,i)"}],
        "goal":{"probability":event}})
}
#[test]
fn wall_and_collision_events() {
    let wall = "min(i in 1..2,t in 1..2: X(i,t))>0";
    let apart = "min(t in 1..2: X(2,t)-X(1,t))>0";
    let both = format!("{wall}&{apart}");
    for (event, v) in [
        ("0=0", "1"),
        (wall, "1/2"),
        (apart, "3/4"),
        (both.as_str(), "1/4"),
    ] {
        exact(walks(event), v);
    }
    // A return that parity forbids leaves nothing to average over.
    let mut none = walks(wall);
    none["constraints"][0]["require"] = json!("X(i,2)=start(1,i)+1");
    assert!(input(none)
        .discover(10_000_000)
        .unwrap()
        .certificate()
        .is_none());
}

#[test]
fn unsupported_conditions_stop() {
    let gone = json!({"version":1,"goal":{"integral":{"domain":{"haar":{"unitary":2}},"expectation":[{"trace":"U"}]}}});
    assert!(Manifest::from_value(&gone).is_err());
    let normal = |variance: Value| json!({"h":{"normal":{"mean":0,"variance":variance}}});
    let ask = |unknowns: Value, goal: Value| {
        Manifest::from_value(&json!({"version":1,"unknowns":unknowns,"goal":goal}))
            .and_then(|m| m.compile())
    };
    assert!(ask(normal(json!(1)), json!({"expectation":"h^2"})).is_ok());
    assert!(ask(normal(json!(-1)), json!({"expectation":"h^2"})).is_err());
    assert!(ask(normal(json!("s")), json!({"expectation":"h^2"})).is_err());
    assert!(ask(json!({"h":{"cauchy":1}}), json!({"expectation":"h^2"})).is_err());
    // Only polynomials have an average here.
    for f in ["1/h", "sqrt(h)", "abs(h)", "h^k"] {
        assert!(ask(normal(json!(1)), json!({ "expectation": f })).is_err());
    }
    // A high power needs room for its moments.
    let many = input(json!({"unknowns":normal(json!(1)),"goal":{"expectation":"h^200"}}));
    let short = Resources {
        table_bytes: 1,
        ..Resources::default()
    };
    let r = many.discover_with_resources(short).unwrap();
    assert!(r.certificate().is_none());
    assert_eq!(r.result.reason.as_deref(), Some("table budget exhausted"));
}
