//! An objective may wrap one inner expression, such as a determinant or a
//! power. The best values of that expression are questions of their own.
mod common;

use common::{sound, verifies};
use nietslov::{
    goal::{discover, BoundProof, Certificate, DEFAULT_BUDGET},
    lean,
};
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
        let c: Certificate = serde_json::from_value(c).unwrap();
        assert!(c.lean_source().is_err());
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn the_way_from_an_inner_bound_has_a_lean_proof() {
    // The products of two pairs of points on spheres, one of them turned.
    let four = "Model real a,b,c,d,e,f,g,h,k,l,m,n,p,q,r,s; a^2+b^2+c^2+d^2=1; \
        e^2+f^2+g^2+h^2=1; k^2+l^2+m^2+n^2=1; p^2+q^2+r^2+s^2=1;";
    let dot = |x: [&str; 4], y: [&str; 4]| [0, 1, 2, 3].map(|i| format!("{}*{}", x[i], y[i]));
    let dot = |x, y| dot(x, y).join("+");
    let [a, e] = [["a", "b", "c", "d"], ["e", "f", "g", "h"]];
    let [k, p] = [["k", "l", "m", "n"], ["p", "q", "r", "s"]];
    let crossed = format!(
        "({}+{}+{}-({}))",
        dot(a, k),
        dot(e, k),
        dot(a, p),
        dot(e, p)
    );
    let rows = "det([[a,b,c,d],[e,f,g,h],[k,l,m,n],[p,q,r,s]])";
    let lengths = four.replacen("=1", "=2", 1).replacen("=1", "=3", 1);
    let products = "det([[a*a+b*b+c*c,a*d+b*e+c*f],[a*d+b*e+c*f,d*d+e*e+f*f]])";
    for (q, value, part) in [
        // Two powers, one after the other, between irrational ends.
        (
            format!("{four} maximum ({crossed}^2-3)^2"),
            "25",
            "even_high 1 a b",
        ),
        // Nothing is said about the least value. The signs give one.
        (
            "Model positive a,b,c,d; a^2+b^2<=1; c^2+d^2=1; maximum (a*c+b*d)^8".into(),
            "1",
            "have low : (0 : K) ≤",
        ),
        (
            "Model positive a,b,c; minimum (a/(b+c)+b/(c+a)+c/(a+b))^4".into(),
            "81/16",
            "even_low 2 a",
        ),
        // The only negative number is an end.
        (
            "Model real a,b,c,d,e,f; a^2+b^2+c^2<=2; d^2+e^2+f^2<=2; \
             maximum (4-(a*d+b*e+c*f)^5)/3"
                .into(),
            "12",
            "(by exact gap l)",
        ),
        // The square of a determinant bounds it on both sides, and is all that
        // an even power needs.
        (
            format!("{lengths} maximum {rows}^3"),
            "0 + 6*sqrt(6)",
            "within (x",
        ),
        (simplex(), "64/243", "square_high 1"),
        // A table of products is never below zero.
        (
            format!("Model real a,b,c,d,e,f; a^2+b^2+c^2<=2; d^2+e^2+f^2<=1; maximum {products}^3"),
            "8",
            "table.products",
        ),
    ] {
        let c = discover(&q, DEFAULT_BUDGET).certificate.unwrap();
        let answer = serde_json::to_value(&c.answer).unwrap();
        assert_eq!(answer["value"], value, "{q}");
        assert!(answer["proof"]["inner"].is_object(), "{q}");
        assert!(c.lean_source().unwrap().contains(part), "{q}");
        assert!(lean::verify_goal(&c).unwrap(), "{q}");
    }
}
