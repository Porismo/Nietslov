use nietslov::{
    api, execute,
    goal::{discover_with_resources as solve, Answer, Certificate, Resources, DEFAULT_BUDGET},
};
use serde_json::json;

fn prove(p: &str, v: &str) -> Certificate {
    let limits = Resources::with_work(DEFAULT_BUDGET);
    let d = solve(p, limits);
    let c = d.certificate.unwrap();
    let (Answer::Extremum { value, .. } | Answer::Value { value }) = &c.answer else {
        panic!("missing extremum");
    };
    assert_eq!(value, v);
    assert!(c
        .verify_with_resources(Resources::with_work(d.work))
        .unwrap());
    c
}

#[test]
fn determinant_checks_domain_orientation_and_attainment() {
    let q = &api::specification("construct").unwrap()["determinant_extremum_example"];
    let p = q["problem"].as_str().unwrap();
    let c = prove(p, "3");
    assert_eq!(json!(c), execute(q).unwrap()["certificate"]);
    prove(&p.replace("maximum", "minimum"), "-3");
    prove(&p.replace("0..1", "[-1,1]"), "16");
    prove(&p.replace("[t0,t1,t2,t3]", "[t2,t0,t1,t3]"), "3");
    let first = p.replace("maximum", "maximizer");
    let c = prove(&first, "3");
    for problem in [
        first.replace("maximizer", "minimizer"),
        first.replace("0..1", "0..2"),
    ] {
        let mut bad = c.clone();
        bad.problem = problem;
        assert!(!bad.verify());
    }
    // Visit every matrix. The entry `t(i)` stands at place `at(i)`.
    let best = |at: &dyn Fn(usize) -> usize, keep: &dyn Fn(u32) -> bool| {
        let minor = |m: &[i64], cols: [usize; 3]| {
            let [a, b, c] = cols;
            let e = |i: usize, j: usize| m[4 * i + j];
            e(1, a) * (e(2, b) * e(3, c) - e(2, c) * e(3, b))
                - e(1, b) * (e(2, a) * e(3, c) - e(2, c) * e(3, a))
                + e(1, c) * (e(2, a) * e(3, b) - e(2, b) * e(3, a))
        };
        let value = |x: u32| {
            let m: Vec<i64> = (0..16).map(|i| (x >> at(i) & 1).into()).collect();
            m[0] * minor(&m, [1, 2, 3]) - m[1] * minor(&m, [0, 2, 3]) + m[2] * minor(&m, [0, 1, 3])
                - m[3] * minor(&m, [0, 1, 2])
        };
        (0..1u32 << 16)
            .filter(|&x| keep(x))
            .map(value)
            .max()
            .unwrap()
    };
    let all = |_: u32| true;
    assert_eq!(best(&|i| i, &all), 3);
    prove(
        &first.replace("[t0,t1", "[t1,t1"),
        &best(&|i| i.max(1), &all).to_string(),
    );
    for k in [0, 5] {
        let q = first.replace("maximizer", &format!("where t{k}=0; maximizer"));
        prove(&q, &best(&|i| i, &|x| x >> k & 1 == 0).to_string());
    }
    let mut bad = c.clone();
    if let Answer::Extremum { example, value, .. } = &mut bad.answer {
        // Identity is a feasible, full-rank matrix but is not maximal.
        for i in 0..16 {
            example.insert(format!("t{i}"), usize::from(i % 5 == 0).to_string());
        }
        *value = "1".into();
    }
    assert!(!bad.verify());
    let mut old = c;
    old.answer = Answer::Value { value: "3".into() };
    assert!(!old.verify());
}

#[test]
fn short_search_preserves_only_the_available_evidence() {
    let q = &api::specification("construct").unwrap()["determinant_extremum_example"];
    let p = q["problem"].as_str().unwrap();
    let limits = Resources::with_work(DEFAULT_BUDGET);
    let full = solve(p, limits);
    let c = full.certificate.unwrap();
    // Memory only saves work. Without it the answer is the same or missing.
    let bare = solve(
        p,
        Resources {
            table_bytes: 0,
            ..limits
        },
    );
    assert_eq!(bare.resources.unwrap().peak_table_bytes, 0);
    assert!(bare.certificate.is_none_or(|d| d.answer == c.answer));
    assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
    let tight = Resources {
        table_bytes: full.resources.unwrap().peak_table_bytes,
        work: full.work,
        ..limits
    };
    assert_eq!(solve(p, tight).certificate.unwrap().answer, c.answer);
    let short = solve(
        p,
        Resources {
            work: tight.work - 1,
            ..tight
        },
    );
    assert!(short.certificate.is_none());
    let bound = short.partial.unwrap();
    assert!(bound.verify(tight.work - 1).unwrap());
    assert!(bound.value.parse::<i64>().unwrap() >= 3);
}
