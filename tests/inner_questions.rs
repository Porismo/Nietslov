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

/// Unknowns a0, b0, c0, a1, ... with a row for each point of a unit sphere.
fn sphere(points: usize) -> String {
    let row = |i: usize| format!("a{i}^2+b{i}^2+c{i}^2=1");
    let names = |i: usize| format!("a{i},b{i},c{i}");
    let list =
        |f: &dyn Fn(usize) -> String, by: &str| (0..points).map(f).collect::<Vec<_>>().join(by);
    format!("Model real {}; {};", list(&names, ","), list(&row, "; "))
}

/// The square of the volume between four points.
fn simplex() -> String {
    let edge = |i: usize| format!("[a{i}-a3,b{i}-b3,c{i}-c3]");
    let edges = [0, 1, 2].map(edge).join(",");
    format!("{} maximum det([{edges}])^2/36", sphere(4))
}

#[test]
fn three_edges_span_at_most_a_cube() {
    let cube = "maximum det([[a0,b0,c0],[a1,b1,c1],[a2,b2,c2]])";
    for (goal, expected) in [(cube.into(), "1"), (format!("{cube}^3+2"), "3")] {
        let (value, _) = sound(&format!("{} {goal}", sphere(3)));
        assert_eq!(value, expected, "{goal}");
    }
}

#[test]
fn a_determinant_asks_for_a_weighted_sum() {
    // Four points on a sphere span at most a regular simplex.
    let (value, proof) = sound(&simplex());
    assert_eq!(value, "64/243");
    assert!(matches!(proof, BoundProof::Inner { .. }), "{proof:?}");
}

#[test]
fn weights_of_a_determinant_have_to_be_positive() {
    let c = discover(&simplex(), DEFAULT_BUDGET).certificate.unwrap();
    let c = serde_json::to_value(&c).unwrap();
    assert!(verifies(&c));
    let weights = &c["answer"]["proof"]["inner"]["weights"];
    let own = json!([["3", "-1", "-1"], ["-1", "3", "-1"], ["-1", "-1", "3"]]);
    assert_eq!(weights, &own);
    for bad in [
        json!([["-3", "1", "1"], ["1", "-3", "1"], ["1", "1", "-3"]]),
        json!([["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]]),
        json!([["1", "1", "1"], ["1", "1", "1"], ["1", "1", "1"]]),
        json!([["3", "-1", "-1"], ["-1", "3", "-1"], ["-1", "0", "3"]]),
        json!([["3", "-1", "-1"], ["-1", "3", "-1"]]),
        json!([["3"]]),
        json!([]),
    ] {
        let mut c = c.clone();
        c["answer"]["proof"]["inner"]["weights"] = bad;
        assert!(!verifies(&c), "{}", c["answer"]["proof"]);
    }
}
