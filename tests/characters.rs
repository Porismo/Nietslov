//! Invariants, flags, tensor products and words of exchanges. Each is a
//! constant term, or a table whose rules stand in the declaration.
use nietslov::{
    goal::{Answer, Resources},
    manifest::Manifest,
};
use serde_json::{json, Value};

fn decl(goal: Value, tables: Value) -> Manifest {
    Manifest::from_value(&json!({"version":1,"tables":tables,"goal":goal})).unwrap()
}
fn test(input: &Manifest, target: &str) {
    let r = input.discover(4_000_000).unwrap();
    let mut c = r
        .certificate()
        .unwrap_or_else(|| panic!("{input:?} {:?}", r.result.reason));
    let answer = match &c.proof.answer {
        Answer::Value { value } => value,
        Answer::Count { count } => count,
        _ => panic!(),
    };
    assert_eq!(answer, target);
    assert!(c
        .verify_against(input, Some(Resources::with_work(r.result.work)))
        .unwrap());
    let short = Resources::with_work(r.result.work - 1);
    assert!(c
        .verify_against(input, Some(Resources::with_work(0)))
        .is_err());
    let mut legacy = c.clone();
    legacy.proof.finite = None;
    assert!(legacy.verify_against(input, Some(short)).is_err());
    assert!(input
        .discover_with_resources(short)
        .unwrap()
        .certificate()
        .is_none());
    c.proof.answer = Answer::Count { count: "-1".into() };
    assert!(!c.verify_against(input, None).unwrap());
}
fn constant(expr: &str, target: &str) {
    test(&decl(json!({ "evaluate": expr }), json!({})), target);
}

// Weights of a representation times the Weyl denominator. The coefficient of
// the empty product counts the invariants.
#[test]
fn invariants_are_constant_terms() {
    // Two descriptions of the eighth tensor power of the plane.
    constant("coefficient((x^2+1)^8*(1-x^2),x,8)", "14");
    constant("coefficient((x+1)^8*(1-x),x,4)", "14");
    // The seven weights of the smallest representation of G2, each times u*v.
    let weights = "(1+u+v+u*v+u^2*v+u*v^2+u^2*v^2)";
    let roots = "(1-u)*(1-v)*(1-u*v)*(u-v)*(1-u^2*v)*(1-u*v^2)";
    constant(
        &format!("coefficient(coefficient({weights}^3*{roots},u,4),v,3)"),
        "1",
    );
    // Brackets of two letters.
    constant("coefficient(((x^2+1)^2-(x^4+1))/2*(1-x^2),x,2)", "1");
}

// Partitions in a box count the monomials of degree k in the coefficients
// of a form of degree m by their weight.
#[test]
fn forms_of_forms() {
    let tables = json!({"B":{"indices":["a","b","n"],"rules":[
        {"where":"n<0","value":0},{"where":"a=0|b=0","value":"sum(z in n..0: 1)"},
        {"value":"B(a-1,b,n-b)+B(a,b-1,n)"}]}});
    let goal = json!({"evaluate":"B(6,4,12)-B(6,4,11)"});
    test(&decl(goal, tables), "2");
}

#[test]
fn flags_tensor_and_subsequences() {
    // Chains of diagrams that grow by one box, and the same number as a
    // coefficient of an antisymmetric polynomial.
    let grow = json!({"F":{"indices":["a","b","c"],"rules":[{"where":"a=0&b=0&c=0","value":1},
        {"value":"sum(z in 1..1 where a>b: F(a-1,b,c))+sum(z in 1..1 where b>c: F(a,b-1,c))+sum(z in 1..1 where c>0: F(a,b,c-1))"}]}});
    test(&decl(json!({"evaluate":"F(2,2,0)"}), grow.clone()), "2");
    test(&decl(json!({"evaluate":"F(3,3,3)"}), grow), "42");
    constant("coefficient(coefficient((x+y)^4*(x-y),x,3),y,2)", "2");
    let order = "(x-y)*(x-z)*(y-z)";
    constant(
        &format!("coefficient(coefficient(coefficient((x+y+z)^9*{order},x,5),y,4),z,3)"),
        "42",
    );
    // Three conditions of one mixed shape.
    constant(
        &format!(
            "coefficient(coefficient(coefficient(((x+y)*(y+z)*(x+z))^3*{order},x,5),y,4),z,3)"
        ),
        "2",
    );
    // Characters of four letters by class: sizes 1, 6, 3, 8, 6.
    let input = Manifest::from_value(&json!({"version":1,"given":{
        "size":{"entries":[[1,6,3,8,6]]},"square":{"entries":[[2,0,2,-1,0]]},"hook":{"entries":[[3,1,-1,0,-1]]}},
        "goal":{"evaluate":"sum(t in 1..5: size(1,t)*square(1,t)*hook(1,t)^2)/24"}}))
    .unwrap();
    test(&input, "1");
    // No rise of three and no fall of three among three places.
    let input = Manifest::from_value(&json!({"version":1,
        "unknowns":{"p":{"type":"function","from":"1..3","to":"1..3"}},
        "constraints":["all_different(p)"],
        "goal":{"probability":"max(p(1)-p(2),p(2)-p(3))>0 & max(p(2)-p(1),p(3)-p(2))>0"}}))
    .unwrap();
    test(&input, "2/3");
}

// D(t,a,b,c) counts words of t exchanges that take 1,2,3 to a,b,c. Exchange
// s keeps s and swaps the other two. One exchange alone does not connect.
#[test]
fn transitive_counts_do_not_divide_by_conjugation() {
    let step = |x: &str| format!("{x}+sum(z in 1..1 where {x}!=s: 6-s-2*{x})");
    let all = ["a", "b", "c"].map(step).join(",");
    let tables = json!({"D":{"indices":["t","a","b","c"],"rules":[
        {"where":"t=0&a=1&b=2&c=3","value":1},{"where":"t=0","value":0},
        {"value":format!("sum(s in 1..3: D(t-1,{all}))")}]}});
    for (expr, expected) in [
        ("D(2,2,3,1)", "3"),
        ("D(2,3,1,2)", "3"),
        ("D(2,1,2,3)-3*D(0,1,2,3)", "0"),
        ("D(2,1,2,3)", "3"),
        ("D(4,1,2,3)-3*D(0,1,2,3)", "24"),
    ] {
        test(&decl(json!({ "evaluate": expr }), tables.clone()), expected);
    }
}

#[test]
fn rejection_is_distinct_from_zero() {
    // The closed names for these domains are gone. Nothing guesses at them.
    for gone in [
        json!({"measure":{"domain":{"grassmannian":[2,5]},"constraints":[{"general_flag":[1]}]}}),
        json!({"measure":{"dimension":{"invariants":{"standard":{"sl":2}}}}}),
        json!({"measure":{"multiplicity":{"of":{"specht":[3]},"in_tensor":[{"specht":[3]}]}}}),
    ] {
        assert!(Manifest::from_value(&json!({"version":1,"goal":gone})).is_err());
    }
    // A polynomial without the power has coefficient zero, which is an answer.
    constant("coefficient((x^2+1)^3*(1-x^2),x,3)", "0");
    // An entry that no rule covers is not zero.
    let partial = json!({"F":{"indices":["a"],"rules":[{"where":"a>0","value":1}]}});
    assert!(decl(json!({"evaluate":"F(0)"}), partial).compile().is_err());
    let input = Manifest::from_value(&json!({"version":1,
        "tables":{"F":{"indices":["a"],"rules":[{"where":"a=0","value":1},{"value":"a*F(a-1)"}]}},
        "goal":{"evaluate":"F(20)"}}))
    .unwrap();
    let resources = Resources {
        table_bytes: 0,
        ..Resources::default()
    };
    let stopped = input.discover_with_resources(resources).unwrap();
    assert!(stopped.certificate().is_none());
    assert_eq!(
        stopped.result.reason.as_deref(),
        Some("table budget exhausted")
    );
}
