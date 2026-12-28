//! If unknowns can change places and the degrees are low, some best point has
//! few different values. Every answer has to replay, and no altered copy may.
mod common;

use common::sound_without;
use nietslov::{
    goal::{
        discover_with_resources, Answer, BoundProof, Certificate, Resources, Rule, Rules,
        DEFAULT_BUDGET,
    },
    lean,
};

/// A sum of squares or a split sum proves most of these as well.
const ALONE: Rules = Rules::NONE.with(Rule::Squares).with(Rule::Split);

fn names(n: usize) -> Vec<String> {
    (1..=n).map(|i| format!("x{i}")).collect()
}

fn powers(n: usize, k: u32) -> String {
    let list: Vec<String> = names(n).iter().map(|x| format!("{x}^{k}")).collect();
    list.join("+")
}

fn discover(problem: &str) -> Option<Certificate> {
    let limits = Resources {
        without: ALONE,
        ..Resources::with_work(DEFAULT_BUDGET)
    };
    discover_with_resources(problem, limits).certificate
}

fn open_cases(problem: &str) -> (String, usize) {
    match sound_without(ALONE, problem) {
        (value, BoundProof::Levels { cases }) => (value, cases.len()),
        (_, proof) => panic!("{problem}: {proof:?}"),
    }
}

#[test]
fn a_few_points_can_be_all() {
    let sum = "Model nonnegative x,y,z,w; x+y+z+w=6;";
    for (problem, expected) in [
        // All equal, and three at the upper end of their range.
        (format!("{sum} maximum x*y*z*w"), "81/16"),
        (
            format!("{sum} x<=2; y<=2; z<=2; w<=2; minimum x*y*z*w"),
            "0",
        ),
        // Weights and starts of the ranges may differ.
        (
            "Model real x,y,z; x>=1; y>=0; z>=-1; 2*x+y+z=7; maximum (2*x-1)*(y+1)*(z+2)".into(),
            "27",
        ),
        // An unknown may have to turn round before it is like the others.
        (
            "Model real x,y; x>=0; x<=1; y>=0; y<=1; maximum x-2*x*(1-y)+(1-y)".into(),
            "1",
        ),
    ] {
        assert_eq!(open_cases(&problem), (expected.into(), 0), "{problem}");
    }
    // No point has this sum.
    let empty = format!("{sum} x<=1; y<=1; z<=1; w<=1; maximum x*y*z*w");
    let found = discover(&empty).map(|c| c.answer);
    assert!(!matches!(found, Some(Answer::Bound { .. })), "{found:?}");
}

#[test]
fn two_values_are_enough_for_fourth_powers() {
    for (n, expected) in [(4, "1/4"), (5, "7/30"), (7, "13/84"), (12, "1/12")] {
        let model = format!("Model real {}", names(n).join(","));
        let problem = format!(
            "{model}; {}=0; {}=1; minimum {}",
            powers(n, 1),
            powers(n, 2),
            powers(n, 4)
        );
        let (value, open) = open_cases(&problem);
        assert_eq!((&*value, open), (expected, n / 2), "{problem}");
    }
}

#[test]
fn an_uneven_split_can_be_best() {
    let n = 5;
    let model = format!("Model real {}", names(n).join(","));
    let problem = format!(
        "{model}; {}=0; {}=30; maximum {}",
        powers(n, 1),
        powers(n, 2),
        powers(n, 3)
    );
    // One value of 4 * r and four of -r with 20 * r^2 = 30.
    assert_eq!(open_cases(&problem).0, "0 + 45*sqrt(6)");
}

#[test]
fn a_question_that_only_looks_symmetric_keeps_all_values() {
    for problem in [
        // The last weight differs.
        "Model real x,y,z; x+y+z=0; x^2+y^2+z^2=1; minimum x^4+y^4+2*z^4",
        // One row is not the same after a change of places.
        "Model real x,y,z; x+y+z=0; x^2+y^2+z^2=1; x*y>=0; minimum x^4+y^4+z^4+x*y*z",
        // Too few unknowns for the degree.
        "Model real x,y,z; x+y+z=0; x^2+y^2+z^2=1; minimum x^8+y^8+z^8",
    ] {
        let Some(c) = discover(problem) else {
            continue;
        };
        let Answer::Bound { proof, .. } = &c.answer else {
            panic!("{problem}: {:?}", c.answer)
        };
        assert!(!matches!(proof, BoundProof::Levels { .. }), "{problem}");
        assert!(c.verify());
    }
}

#[test]
#[ignore = "requires Lean"]
fn a_fixed_sum_has_a_lean_proof() {
    for (problem, expected) in [
        (
            "Model nonnegative a,b,c,d,e,f,g; a+b+c+d+e+f+g=3; maximum 5+2*a*b*c*d*e*f*g",
            "4122089/823543",
        ),
        // All but one at the lower end. The weights and the ends differ.
        (
            "Model real a,b,c,d; a>=1; b>=1/2; c>=1/3; d>=2; a+2*b+3*c+d/2=6; minimum a*b*c*d",
            "1",
        ),
        // Each unknown has a partner, and the best points have other values.
        (
            "Model nonnegative a,b,c,x,y,z; a+x=1; b+y=1; z+c=1; a+b+c=1; minimum a*y*z+x*b*z+x*y*c",
            "4/9",
        ),
    ] {
        let mut c = discover(problem).unwrap();
        let Answer::Bound { value, proof, .. } = &mut c.answer else {
            panic!("{problem}")
        };
        assert!(matches!(proof, BoundProof::Levels { .. }), "{problem}");
        assert_eq!(value, expected, "{problem}");
        assert!(lean::verify_goal(&c).unwrap(), "{problem}");
        if let Answer::Bound { value, .. } = &mut c.answer {
            *value = "2".into();
        }
        assert!(c.lean_source().is_err(), "{problem}");
    }
    // Two rows leave two values, and which of them are best is another matter.
    let several = "Model real a,b,c; a+b+c=0; a^2+b^2+c^2=6; maximum a*b*c";
    assert_eq!(
        discover(several).unwrap().lean_source().unwrap_err(),
        "a bound for alike unknowns with open cases has no Lean export"
    );
}
