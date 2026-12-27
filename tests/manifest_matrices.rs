use nietslov::{execute, goal::DEFAULT_BUDGET, manifest::Manifest};
use serde_json::{json, Value};

fn matrix(n: usize, m: usize) -> Value {
    json!({"type":"matrix","rows":n,"columns":m,"domain":"real"})
}

fn declaration(goal: &str) -> Value {
    json!({"version":1,"unknowns":{"A":matrix(3,3)},"constraints":["trace(A)=2","trace(A^2)=6","det(A)=-2"],"goal":{"find":goal}})
}

#[test]
fn matrix_observations_replay_the_same_model() {
    let m = declaration("trace(A^4)");
    let r = execute(&json!({"operation":"manifest","manifest":m})).unwrap();
    assert_eq!(r["answer"]["value"], "18");
    let mut c = r["certificate"].clone();
    assert_eq!(
        execute(&json!({"operation":"verify","manifest":m,"certificate":c})).unwrap()["valid"],
        true
    );
    let mut changed = m.clone();
    changed["unknowns"]["A"]["symmetric"] = json!(true);
    assert_eq!(
        execute(&json!({"operation":"verify","manifest":changed,"certificate":c})).unwrap()
            ["valid"],
        false
    );
    c["proof"]["problem"] = json!("Evaluate 18");
    assert_eq!(
        execute(&json!({"operation":"verify","manifest":m,"certificate":c})).unwrap()["valid"],
        false
    );
}

#[test]
fn matrix_products_are_ordered_and_dimension_checked() {
    let mut m = json!({"version":1,"unknowns":{"L":matrix(2,3),"R":matrix(3,2)},"goal":{"find":"trace(L*R)"}});
    let compile = |m: &Value| Manifest::from_value(m).unwrap().compile();
    let left = compile(&m).unwrap();
    m["goal"]["find"] = json!("trace(R*L)");
    let right = compile(&m).unwrap();
    assert_ne!(left, right);
    for e in [
        "det(L)",
        "trace(R+L)",
        "trace(R^2)",
        "trace(L*L)",
        "trace(R+I)",
        "det(R*L)^",
        "trace(L+missing)",
        "frobenius2(L*R+R*L)",
    ] {
        m["goal"]["find"] = json!(e);
        assert!(compile(&m).is_err(), "{e}")
    }
    for e in [
        "trace(A^2^3)",
        "trace(A^33)",
        "trace(A^0)",
        "trace(A+Igarbage)",
    ] {
        assert!(compile(&declaration(e)).is_err(), "{e}")
    }
    for a in [
        json!({"type":"matrix","rows":2,"columns":1,"domain":"real","symmetric":true}),
        matrix(0, 3),
        matrix(4096, 2),
    ] {
        let mut d = declaration("trace(A)");
        d["unknowns"]["A"] = a;
        assert!(compile(&d).is_err())
    }
    for entries in [json!([[1], [2, 3]]), json!([["unbound", 0], [0, 2]])] {
        let mut d = declaration("trace(A)");
        d["given"] = json!({"M":{"entries":entries}});
        assert!(compile(&d).is_err())
    }
}

/// Three symmetric matrices whose squares add up to `r`, and the sum of the
/// squares of their commutators. The published inequality is a given row.
fn commutators(n: usize, r: usize, given: bool) -> Manifest {
    let mut a = matrix(n, n);
    a["symmetric"] = json!(true);
    let size = "(frobenius2(A)+frobenius2(B)+frobenius2(C))";
    let all = "frobenius2(A*B-B*A)+frobenius2(B*C-C*B)+frobenius2(A*C-C*A)";
    let mut rows = vec![format!("{size}={r}")];
    if given {
        rows.push(format!("2*({all})<={size}^2"));
    }
    let m = json!({"version":1,"unknowns":{"A":a,"B":a,"C":a},"constraints":rows,"goal":{"maximum":all}});
    Manifest::from_value(&m).unwrap()
}

#[test]
fn given_inequality_between_matrix_expressions_is_used() {
    for n in [2, 3, 4] {
        for r in [2, 8, 18] {
            let m = commutators(n, r, true);
            let c = m.discover(DEFAULT_BUDGET).unwrap().certificate().unwrap();
            assert!(c.verify_against(&m, None).unwrap());
            assert_eq!(json!(c.proof.answer)["value"], (r * r / 2).to_string());
            assert!(!c
                .verify_against(&commutators(n, r + 2, true), None)
                .unwrap_or(false));
            assert!(!c
                .verify_against(&commutators(n, r, false), None)
                .unwrap_or(false));
            assert!(m.discover(0).unwrap().certificate().is_none());
        }
    }
}

#[test]
fn small_matrices_need_no_given_inequality() {
    for (n, r) in [(2, 8), (3, 2)] {
        let m = commutators(n, r, false);
        let c = m.discover(1 << 16).unwrap().certificate().unwrap();
        assert!(c.verify_against(&m, None).unwrap());
        assert_eq!(json!(c.proof.answer)["value"], (r * r / 2).to_string());
    }
}

/// Two general matrices with fixed squares. Up to 72 unknowns.
#[test]
fn given_inequality_serves_any_number_of_unknowns() {
    for n in [3, 6] {
        let m = json!({"version":1,"unknowns":{"A":matrix(n,n),"B":matrix(n,n)},"constraints":["frobenius2(A)=4","frobenius2(B)=9","frobenius2(A*B-B*A)<=2*frobenius2(A)*frobenius2(B)"],"goal":{"maximum":"frobenius2(A*B-B*A)"}});
        let r = execute(&json!({"operation":"manifest","manifest":m})).unwrap();
        assert_eq!(r["answer"]["value"], "72");
        let mut c = r["certificate"].clone();
        let verify = |c: &Value| {
            execute(&json!({"operation":"verify","manifest":m,"certificate":c})).unwrap()["valid"]
                .clone()
        };
        assert_eq!(verify(&c), true);
        c["proof"]["answer"]["value"] = json!("71");
        assert_eq!(verify(&c), false);
    }
}
