//! An objective may wrap one inner expression, such as a determinant or a
//! power. The best values of that expression are questions of their own.
mod common;

use common::{sound, verifies};
use nietslov::goal::{discover, BoundProof, DEFAULT_BUDGET};
use serde_json::json;

#[test]
fn a_wrapped_expression_keeps_its_own_question() {
    let ball = "Model real x,y; x^2+y^2=1;";
    for (goal, expected) in [
        ("maximum (3*x+4*y)^3", "125"),
        ("minimum (3*x+4*y)^3", "-125"),
        // An even power looks at both ends.
        ("maximum (3*x+4*y+1)^4", "1296"),
        ("minimum (3*x+4*y+6)^4", "1"),
        ("minimum 7-2*(3*x+4*y-1)^2/9", "-1"),
    ] {
        let (value, _) = sound(&format!("{ball} {goal}"));
        assert_eq!(value, expected, "{goal}");
    }
}

#[test]
fn a_determinant_asks_for_a_weighted_sum() {
    let ball = |n: usize| {
        let row = |i: usize| format!("a{i}^2+b{i}^2+c{i}^2=1");
        let names = |i: usize| format!("a{i},b{i},c{i}");
        let list = |f: &dyn Fn(usize) -> String, by: &str| (0..n).map(f).collect::<Vec<_>>().join(by);
        format!("Model real {}; {};", list(&names, ","), list(&row, "; "))
    };
    // Three unit vectors span at most a unit cube, four a regular simplex.
    let cube = "maximum det([[a0,b0,c0],[a1,b1,c1],[a2,b2,c2]])";
    let edge = |i: usize| format!("[a{i}-a3,b{i}-b3,c{i}-c3]");
    let simplex = format!("maximum det([{},{},{}])^2/36", edge(0), edge(1), edge(2));
    for (problem, expected) in [
        (format!("{} {cube}", ball(3)), "1"),
        (format!("{} {simplex}", ball(4)), "64/243"),
        (format!("{} {cube}^3+2", ball(3)), "3"),
    ] {
        let (value, proof) = sound(&problem);
        assert_eq!(value, expected, "{problem}");
        assert!(matches!(proof, BoundProof::Inner { .. }), "{proof:?}");
    }
}

#[test]
fn weights_of_a_determinant_have_to_be_positive() {
    let problem = "Model real a,b,c,d; a^2+b^2=1; c^2+d^2=1; maximum det([[a,b],[c,d]])^2";
    let c = discover(problem, DEFAULT_BUDGET).certificate.unwrap();
    let c = serde_json::to_value(&c).unwrap();
    assert_eq!(c["answer"]["value"], "1");
    let weights = &c["answer"]["proof"]["inner"]["weights"];
    assert_eq!(weights, &json!([["1", "0"], ["0", "1"]]));
    for bad in [
        json!([["-1", "0"], ["0", "-1"]]),
        json!([["1", "1"], ["1", "1"]]),
        json!([["1", "1"], ["0", "1"]]),
        json!([["1", "0"]]),
        json!([["1"]]),
        json!([]),
    ] {
        let mut c = c.clone();
        c["answer"]["proof"]["inner"]["weights"] = bad;
        assert!(!verifies(&c), "{}", c["answer"]["proof"]);
    }
}
