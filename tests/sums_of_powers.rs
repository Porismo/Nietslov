//! Sums of powers of positive unknowns, and what a balance of slopes proves.
use nietslov::{
    goal::{discover, Certificate, DEFAULT_BUDGET},
    lean,
};
use serde_json::{json, Value};

/// The certificate that the rule finds, and its JSON.
fn solved(q: &str, value: &str) -> (Certificate, Value) {
    let c = discover(q, DEFAULT_BUDGET).certificate;
    let c = c.unwrap_or_else(|| panic!("{q}"));
    let own = serde_json::to_value(&c).unwrap();
    assert_eq!(own["answer"]["value"], value, "{q}");
    assert!(own.pointer("/answer/proof/powers").is_some(), "{q}");
    (c, own)
}

#[test]
fn slopes_that_balance_give_the_best_value() {
    for (q, value) in [
        ("positive a,b,c,d,e; a*b*c*d*e>=32; minimum a+b+c+d+e", "10"),
        ("positive x,y,z,w; x*y>=4; z*w>=9; minimum x+y+z+w", "10"),
        // One row with several terms, and one that is a sum itself.
        (
            "positive x,y,z; x*y*z>=x+y+z; minimum x+y+z",
            "0 + 3*sqrt(3)",
        ),
        ("positive x,y; x^2+2*y^2<=3; maximum x*y^2", "1"),
        // The rows show that y and z are positive.
        ("real x,y,z; x>0; x*y>=4; y*z>=1; minimum x+2*y+4*z", "8"),
        // Gaps take the place of the unknowns.
        (
            "real a,b,c; a>b; b>c; c>0; minimum a+1/((a-b)*(b-c)*c)",
            "4",
        ),
        ("real x,y; x>1; y>1; minimum x^2/(y-1)+y^2/(x-1)", "8"),
        // A number beside the terms, and a value below zero.
        ("positive x,y; x*y>=2; maximum 7-x-3*y", "7 + -2*sqrt(6)"),
        ("positive x,y,z; x+y+z=1; maximum x*y*z^2/7-1/2", "-223/448"),
        ("natural x,y; x>=1; y>=1; x*y>=36; minimum x+y", "12"),
    ] {
        let q = format!("Model {q}");
        let (c, _) = solved(&q, value);
        assert!(c.verify(), "{q}");
    }
    // Nothing reaches these bounds, or there is none.
    for q in [
        "x,y; x*y>=1; minimum x",
        "x,y; x>y; minimum x+1/(x*y)",
        "x,y,z; x>y; y>z; x*(y-z)*z>=7; minimum x",
        "x,y; x*y<=1; maximum x+y",
    ] {
        let q = format!("Model positive {q}");
        assert!(discover(&q, DEFAULT_BUDGET).certificate.is_none(), "{q}");
    }
}

#[test]
fn an_altered_balance_is_refused() {
    let gaps = "Model real a,b,c; a>b; b>c; c>0; minimum a+1/((a-b)*(b-c)*c)";
    let pairs = "Model positive x,y,z,w; x*y>=4; z*w>=9; minimum x+y+z+w";
    for (q, value, at, others) in [
        (
            pairs,
            "10",
            "weights",
            vec![
                json!([]),
                json!([[4, "1"]]),
                json!([[4, "1"], [5, "1"]]),
                json!([[4, "1"], [5, "2/3"], [5, "0"]]),
                json!([[5, "2/3"], [4, "1"]]),
                json!([[4, "-1"], [5, "2/3"]]),
                json!([[0, "1"], [5, "2/3"]]),
                json!([[4, "1"], [99, "2/3"]]),
            ],
        ),
        (
            gaps,
            "4",
            "turned",
            vec![
                json!([]),
                json!([0]),
                json!([0, 1]),
                json!([0, 0, 1]),
                json!([0, 1, 99]),
            ],
        ),
        (gaps, "4", "hidden", vec![json!([]), json!(["1"])]),
    ] {
        let (c, own) = solved(q, value);
        assert!(c.verify(), "{q}");
        for other in others {
            let mut bad = own.clone();
            bad["answer"]["proof"]["powers"][at] = other.clone();
            let bad: Certificate = serde_json::from_value(bad).unwrap();
            assert!(!bad.verify(), "{q} {at} {other}");
            assert!(bad.lean_source().is_err(), "{q} {at} {other}");
        }
    }
    // The point and the rows belong to the proof.
    let (c, own) = solved(pairs, "10");
    let mut bad = own.clone();
    bad["answer"]["example"]["x"] = json!("4");
    bad["answer"]["example"]["y"] = json!("1");
    let bad: Certificate = serde_json::from_value(bad).unwrap();
    assert!(!bad.verify());
    let mut bad = c;
    bad.problem = pairs.replace("z*w>=9", "z*w<=9");
    assert!(!bad.verify());
}

#[test]
fn shares_that_are_no_fractions_have_no_lean_proof() {
    let q = "Model positive x,y; x+x^2<=1; y<=2; maximum x*y";
    let (c, _) = solved(q, "-1 + 1*sqrt(5)");
    assert!(c.verify());
    let refusal = "a bound between irrational terms has no Lean export";
    assert_eq!(c.lean_source().unwrap_err(), refusal);
}

#[test]
#[ignore = "requires pinned Lean"]
fn a_balance_has_a_lean_proof() {
    for (q, value, part) in [
        (
            "positive a,b,c,d,e; a*b*c*d*e>=32; minimum a+b+c+d+e",
            "10",
            "fewest ",
        ),
        (
            "positive x,y,z; x+2*y+3*z<=18; maximum x*y*z",
            "36",
            "greatest ",
        ),
        // An equation in both directions.
        (
            "positive x,y; x^3+y^3=x*y; maximum x*y",
            "1/4",
            "(flip (level ",
        ),
        (
            "positive x,y,z; x*y*z=8; minimum x+y+z",
            "6",
            "(keep (level ",
        ),
        // Signs that the rows show.
        (
            "real x,y,z; x>0; x*y>=4; y*z>=1; minimum x+2*y+4*z",
            "8",
            "leaves ",
        ),
        ("real x,y; x>0; x*y^3>=16; minimum x+3*y", "8", "gains "),
        // The gaps between falling numbers, and a quotient of a quotient.
        (
            "real a,b,c; a>b; b>c; c>0; minimum a+1/((a-b)*(b-c)*c)",
            "4",
            "def turn ",
        ),
        (
            "positive x,y,z; minimum (x/y)/(z/x)+z*y/x^2",
            "2",
            "inverses ",
        ),
        // Irrational best values.
        (
            "positive x,y; x*y>=2; maximum 7-x-3*y",
            "7 + -2*sqrt(6)",
            "∃ z0 : K, ",
        ),
        (
            "positive a,b; a*b>=2; minimum a^2+3*b",
            "0 + 1*root([-243, 0, 0, 1], 1597/256, 799/128)",
            "(z0 ^ (3 : Nat)) = (243 : K)",
        ),
    ] {
        let q = format!("Model {q}");
        let (c, _) = solved(&q, value);
        assert!(c.lean_source().unwrap().contains(part), "{q}");
        assert!(lean::verify_goal(&c).unwrap(), "{q}");
    }
}
