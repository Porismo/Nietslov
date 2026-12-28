use nietslov::{
    execute,
    goal::{discover, Answer, Certificate, DEFAULT_BUDGET},
    lean, Int, Rational,
};
use serde_json::json;

fn solved(q: &str) -> Certificate {
    let d = discover(q, DEFAULT_BUDGET);
    let c = d
        .certificate
        .unwrap_or_else(|| panic!("{q} {:?}", d.reason));
    assert!(c.verify());
    assert_eq!(c.problem, q);
    // Factors come from a factorization, not from a search for roots.
    let roots = d.root_search.map(|t| t.remaining_degree);
    assert_eq!(roots, (!q.starts_with("Factor ")).then_some(0));
    assert!(discover(q, d.work - 1).certificate.is_none());
    assert_eq!(discover(q, d.work).certificate.unwrap().answer, c.answer);
    c
}

#[test]
fn signed_rational_roots_on_expanded_inputs() {
    for a in -3..=3 {
        for b in -3..=3 {
            for sign in [-1, 1] {
                let q = format!(
                    "Solve {}*t^2+({})*t+({})=0",
                    6 * sign,
                    -sign * (3 * a + 2 * b),
                    sign * a * b
                );
                let mut roots = [
                    Rational::new(Int::from(a), 2.into()),
                    Rational::new(Int::from(b), 3.into()),
                ];
                roots.sort();
                let [r, s] = roots;
                let expected = if r == s {
                    vec![(r.to_string(), 2)]
                } else {
                    vec![(r.to_string(), 1), (s.to_string(), 1)]
                };
                assert_eq!(
                    solved(&q).answer,
                    Answer::Roots {
                        variable: "t".into(),
                        roots: expected
                    }
                );
            }
        }
    }
}

#[test]
fn exact_product_including_scale_and_repeated_roots() {
    let q = "Factor -(4x+1)^3*(2x-7)/19";
    let c = solved(q);
    let line = |a: &str, b: &str| json!([[[0], a], [[1], b]]);
    assert_eq!(
        json!(c.answer),
        json!({"kind":"factors","variables":["x"],"scalar":"-1/19","factors":[
            {"terms":line("-7", "2"),"multiplicity":1},
            {"terms":line("1", "4"),"multiplicity":3}]})
    );
    // A wrong number, a factor that splits, the wrong order or another name.
    let product = json!([[[0], "-7"], [[1], "-26"], [[2], "8"]]);
    for change in [
        json!({"scalar": "1/19"}),
        json!({"variables": ["y"]}),
        json!({"factors": [{"terms": line("-7", "2"), "multiplicity": 2},
            {"terms": line("1", "4"), "multiplicity": 2}]}),
        json!({"factors": [{"terms": line("-7", "3"), "multiplicity": 1},
            {"terms": line("1", "4"), "multiplicity": 3}]}),
        json!({"factors": [{"terms": line("1", "4"), "multiplicity": 3},
            {"terms": line("-7", "2"), "multiplicity": 1}]}),
        json!({"factors": [{"terms": line("1", "4"), "multiplicity": 2},
            {"terms": product, "multiplicity": 1}]}),
    ] {
        let mut v = json!(c);
        for (key, value) in change.as_object().unwrap() {
            v["answer"][key] = value.clone();
        }
        let fake: Certificate = serde_json::from_value(v).unwrap();
        assert!(!fake.verify(), "{change}");
        assert!(fake.lean_source().is_err());
    }
}

#[test]
fn factors_without_roots_and_in_several_unknowns() {
    let terms = |q: &str| {
        let answer = json!(solved(q).answer);
        let factors = answer["factors"].as_array().unwrap().iter();
        factors
            .map(|f| (f["terms"].clone(), f["multiplicity"].clone()))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        terms("Factor v^2-2"),
        [(json!([[[0], "-2"], [[2], "1"]]), json!(1))]
    );
    assert_eq!(
        terms("Factor x+y"),
        [(json!([[[0, 1], "1"], [[1, 0], "1"]]), json!(1))]
    );
    // z^13 - 1 = (z - 1)(z^12 + ... + 1).
    let cyclotomic: Vec<_> = (0..=12).map(|k| json!([[k], "1"])).collect();
    assert_eq!(
        terms("Factor z^13-1"),
        [
            (json!([[[0], "-1"], [[1], "1"]]), json!(1)),
            (json!(cyclotomic), json!(1))
        ]
    );
    // x^2 y (x - y)^2 (6x + 5y): monomials, a repeated factor and a linear form.
    assert_eq!(
        terms("Factor 6x^5*y-7x^4*y^2-4x^3*y^3+5x^2*y^4"),
        [
            (json!([[[0, 1], "1"]]), json!(1)),
            (json!([[[1, 0], "1"]]), json!(2)),
            (json!([[[0, 1], "-1"], [[1, 0], "1"]]), json!(2)),
            (json!([[[0, 1], "5"], [[1, 0], "6"]]), json!(1)),
        ]
    );
}

#[test]
fn reject_subset_duplicate_wrong_task_and_unsafe_input() {
    let c = solved("Solve 3u^2=3");
    assert_eq!(json!(c.answer)["roots"], json!([["-1", 1], ["1", 1]]));
    for roots in [
        json!([["1", 1]]),
        json!([["-1", 1], ["1", 2]]),
        json!([["-1", 1], ["-1", 1], ["1", 1]]),
        json!([["1/0", 1]]),
        json!([["v0", 1]]),
    ] {
        let mut fake = c.clone();
        fake.answer = Answer::Roots {
            variable: "u".into(),
            roots: serde_json::from_value(roots).unwrap(),
        };
        assert!(!fake.verify());
        assert!(fake.lean_source().is_err());
    }
    let mut fake = c;
    fake.problem = "Factor 3u^2-3".into();
    assert!(!fake.verify());
    fake.problem = "Solve 3u^2=3 over 0..10".into();
    assert!(!fake.verify());
}

#[test]
fn keep_the_original_domain_and_require_completeness() {
    let d = discover("Solve (x-13)*(x^2+2)=0", DEFAULT_BUDGET);
    assert!(d.certificate.is_none());
    let t = d.root_search.unwrap();
    assert_eq!((t.candidates, t.remaining_degree), (1, 2));
    for q in [
        "Factor 0",
        "Factor x-x",
        "Factor x^2/3-3 over the integers",
        "Solve u^2=4 over 0..7 over the reals",
        "Solve x^2=4 over the reals over the complex numbers",
    ] {
        assert!(discover(q, DEFAULT_BUDGET).certificate.is_none(), "{q}");
    }
    let large = discover("Solve x^2=100000000000000000000000000", DEFAULT_BUDGET);
    let large = json!(large.certificate.unwrap().answer);
    let root = |k: usize| large["roots"][k]["value"].clone();
    assert_eq!([root(0), root(1)], ["-10000000000000", "10000000000000"]);
    let response =
        execute(&json!({"operation":"construct","problem":"Solve x^2=4 over 0..7"})).unwrap();
    assert_eq!(response["answer"]["points"], json!([[2]]));
    assert!(response.get("root_search").is_none());
    assert!(discover("Solve x^2=4", 0).certificate.is_none());
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_checks_product_and_solution_equivalence() {
    for q in [
        "Solve 6j^2+j=2 over the reals",
        "Solve y^4=4*y^2",
        "Factor -(4x+1)^3*(2x-7)/19",
    ] {
        assert!(lean::verify_goal(&solved(q)).unwrap());
    }
}
