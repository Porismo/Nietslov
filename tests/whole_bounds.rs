//! A bound for all real numbers answers a question about whole numbers or
//! fractions if a point of that kind reaches it.
use nietslov::{
    goal::{
        self, discover, discover_with_resources, Answer, BoundProof, Resources, Rule, Rules,
        DEFAULT_BUDGET,
    },
    lean,
};

/// The rows of the question are listed one by one, or have no limits at all.
const QUESTIONS: &[(&str, &str)] = &[
    ("Model integer x,y,z; x+y+z=9; maximum x*y+y*z+z*x", "27"),
    ("Model integer x,y; minimum x^2+x*y+y^2-3*y", "-3"),
    ("Model integer x,y; minimum x^4+y^4-4*x*y", "-2"),
    (
        "Model integer a,b,c,d; b-a>=3; c-a>=2; d-b>=4; d-c>=6; minimum d-a",
        "8",
    ),
    (
        "Model integer x,y,z,w; x+y>=3; y+z>=4; z+w>=5; w+x>=6; minimum x+y+z+w",
        "10",
    ),
    (
        "Model rational x,y,z; x+y+z=1; minimum x^2+2*y^2+3*z^2",
        "6/11",
    ),
    // The point has to be whole, and so do the inverses that belong to it.
    ("Model integer x,y; x>=1; y>=1; minimum x/y+y/x", "2"),
    ("Model natural x,y; x>0; y>0; minimum x/y+y/x", "2"),
];

fn best(question: &str) -> Option<(String, goal::Certificate)> {
    let c = discover(question, DEFAULT_BUDGET).certificate?;
    match &c.answer {
        Answer::Bound { value, .. } => Some((value.clone(), c)),
        answer => panic!("{question}: {answer:?}"),
    }
}

#[test]
fn whole_numbers_reach_a_bound_for_all_real_numbers() {
    for (question, value) in QUESTIONS {
        let found = discover(question, DEFAULT_BUDGET);
        let (own, c) = best(question).unwrap_or_else(|| panic!("{question}"));
        assert_eq!(own, *value, "{question}");
        assert!(c.verify(), "{question}");
        assert!(
            discover(question, found.work).certificate.is_some(),
            "{question}"
        );
        // No list ends here, so nothing else finds these values.
        let without = Resources {
            without: Rules::NONE.with(Rule::Relaxation),
            ..Resources::with_work(DEFAULT_BUDGET)
        };
        let found = discover_with_resources(question, without);
        assert!(found.certificate.is_none(), "{question}");
    }
}

#[test]
fn the_example_has_to_be_whole() {
    let question = "Model integer x,y,z; x-y>=2; y-z>=3; minimum x-z";
    let (value, c) = best(question).unwrap();
    assert_eq!(value, "5");
    let with = |x: &str, y: &str, z: &str| {
        let mut c = c.clone();
        let Answer::Bound { example, .. } = &mut c.answer else {
            unreachable!()
        };
        for (n, v) in [("x", x), ("y", y), ("z", z)] {
            example.insert(n.into(), v.into());
        }
        c.verify()
    };
    assert!(with("6", "4", "1"));
    assert!(with("0", "-2", "-5"));
    // These reach the bound as well, but not with whole numbers.
    assert!(!with("11/2", "7/2", "1/2"));
    assert!(!with("5+1*sqrt(2)", "3+1*sqrt(2)", "1*sqrt(2)"));
    // The same proof serves the question about fractions.
    let (_, c) = best(&question.replace("integer", "rational")).unwrap();
    let Answer::Bound { proof, .. } = &c.answer else {
        unreachable!()
    };
    assert!(matches!(proof, BoundProof::Squares(_)));
}

#[test]
fn a_bound_that_only_other_numbers_reach_is_no_answer() {
    for (question, bound) in [
        (
            "Model integer x,y,z; x+y+z=10; maximum x*y+y*z+z*x",
            "100/3",
        ),
        ("Model integer x,y; minimum (2*x-2*y-1)^2", "0"),
        ("Model rational x,y; x^2=2; minimum x^2+y^2", "2"),
    ] {
        let found = discover(question, DEFAULT_BUDGET);
        let value = found.certificate.map(|c| match c.answer {
            Answer::Bound { value, .. } | Answer::Extremum { value, .. } => value,
            answer => format!("{answer:?}"),
        });
        assert_ne!(value.as_deref(), Some(bound), "{question}");
        if value.is_none() {
            if let Some(partial) = found.partial {
                assert_eq!(partial.value, bound, "{question}");
                assert!(partial.verify(DEFAULT_BUDGET).unwrap(), "{question}");
            }
        }
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_checks_the_whole_example_and_the_bound() {
    for (question, part) in [
        (
            "Model natural a,b,c; a+b+c=12; maximum a*b*c",
            "(v0.den = 1 ∧ v1.den = 1 ∧ v2.den = 1) ∧ (0 : K) ≤ v0",
        ),
        (
            "Model integer x,y; minimum x^2+x*y+y^2-3*y",
            "(v0.den = 1 ∧ v1.den = 1) → (True)",
        ),
        (
            "Model integer a,b,c,d; b-a>=3; c-a>=2; d-b>=4; d-c>=6; minimum d-a",
            "v3.den = 1) →",
        ),
        (
            "Model rational x,y,z; x+y+z=1; minimum x^2+2*y^2+3*z^2",
            "abbrev K := Rat",
        ),
    ] {
        let (_, c) = best(question).unwrap();
        let source = c.lean_source().unwrap();
        assert!(source.contains(part), "{question}\n{source}");
        assert!(lean::verify_goal(&c).unwrap(), "{question}");
    }
    let mixed = "Model integer x; real y; minimum (x-y)^2+x^2-2*x";
    let (_, c) = best(mixed).unwrap();
    assert!(c.verify());
    assert_eq!(
        c.lean_source().unwrap_err(),
        "a bound for unknowns of two kinds has no Lean export"
    );
}
