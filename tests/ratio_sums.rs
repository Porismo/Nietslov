use nietslov::{
    execute,
    goal::{discover, Answer, Certificate, DEFAULT_BUDGET},
    lean, Rational,
};
use serde_json::json;

#[path = "common/worked.rs"]
mod worked;

const WORK: usize = 500_000;

fn prove(p: &str, expected: &str) -> Certificate {
    let c = discover(p, WORK).certificate.unwrap();
    assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == expected));
    assert!(c.verify());
    assert!(discover(p, 0).certificate.is_none());
    let short = discover(p, 1);
    assert!(short.work <= 1 && short.certificate.is_none_or(|s| s.verify()));
    c
}

#[test]
fn scaled_ratios_and_independent_components() {
    let q = &worked::request("ratios-named-by-equations");
    let p = q["problem"].as_str().unwrap();
    let c = prove(p, "9/2");
    assert_eq!(json!(c), execute(q).unwrap()["certificate"]);
    let both = p
        .replace("positive ", "positive u,v,f,g,")
        .replace("minimum ", "f*v=u; 2*g*u=v; minimum 4+f+g+g+");
    prove(&both, "21/2");
    for changed in [
        p.replace("positive", "nonnegative"),
        p.replace("3*s", "s"),
        p.replace("2*r", "2*s"),
        p.replace("c+b", "b+b"),
        p.replace("3*c", "3*b"),
        p.replace("3*c=", "3*c>"),
        p.replace("c+b", "b+r"),
        p.replace("minimum", "maximum"),
    ] {
        let mut bad = c.clone();
        bad.problem = changed.clone();
        assert!(!bad.verify(), "{changed}");
    }
}

/// The sum of b[i] / (b[i+1] + b[i+step]) around a cycle.
fn cycle(n: usize, step: usize) -> String {
    let names = (0..n)
        .map(|i| format!("b{i},q{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let rows = (0..n)
        .rev()
        .map(|i| format!("q{i}*(b{}+b{})=b{i}", (i + step) % n, (i + 1) % n))
        .collect::<Vec<_>>()
        .join("; ");
    let target = (0..n)
        .map(|i| format!("q{i}"))
        .collect::<Vec<_>>()
        .join("+");
    format!("Model positive {names}; {rows}; minimum {target}")
}

fn fraction(n: usize) -> String {
    Rational::new(n.into(), 2.into()).to_string()
}

/// The same question with a published lower bound as a given condition.
fn given(n: usize) -> String {
    let p = cycle(n, 2);
    let (rows, target) = p.split_once("; minimum ").unwrap();
    format!("{rows}; 2*({target})>={n}; minimum {target}")
}

#[test]
fn short_cycles_are_proved_and_longer_ones_use_a_given_theorem() {
    for (n, value) in [(3, "3/2"), (4, "2"), (5, "5/2"), (6, "3")] {
        prove(&cycle(n, 2), value);
    }
    // Shapiro's inequality holds for even n up to 12 and odd n up to 23.
    let mut c = prove(&given(9), "9/2");
    for n in [12, 23] {
        prove(&given(n), &fraction(n));
    }
    let mut bad = c.clone();
    if let Answer::Bound { example, .. } = &mut bad.answer {
        example.insert("q1".to_string(), "1".into());
    }
    assert!(!bad.verify());
    // The condition is part of the question. Without it nothing is proved.
    bad = c.clone();
    bad.problem = cycle(9, 2);
    assert!(!bad.verify());
    assert!(discover(&bad.problem, DEFAULT_BUDGET).certificate.is_none());
    // This graph is still regular and has the same equal point.
    c.problem = cycle(9, 3);
    assert!(!c.verify());
    // Exact positive counterexamples found by independent coordinate descent.
    for xs in [
        &[
            858, 55, 861, 109, 809, 117, 758, 82, 736, 34, 755, 1, 805, 1,
        ][..],
        &[
            483, 278, 472, 165, 483, 69, 535, 1, 634, 1, 744, 1, 874, 1, 1018, 136, 1059, 340, 938,
            466, 752, 511, 569, 507, 413,
        ],
    ] {
        let n = xs.len();
        let sum: Rational = (0..n)
            .map(|i| Rational::new(xs[i].into(), (xs[(i + 1) % n] + xs[(i + 2) % n]).into()))
            .sum();
        assert!(sum < Rational::new(n.into(), 2.into()));
        assert!(discover(&cycle(n, 2), DEFAULT_BUDGET).certificate.is_none());
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_uses_a_given_inequality() {
    for n in [5, 9, 12] {
        assert!(lean::verify_goal(&prove(&given(n), &fraction(n))).unwrap());
    }
}
