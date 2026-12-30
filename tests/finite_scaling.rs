use nietslov::goal::{discover, Answer, DEFAULT_BUDGET};
use nietslov::lean;

#[test]
fn bigcost_resumable_cases_and_directed_bridges_verify_and_reject_tampering() {
    let vars24 = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let sum24 = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join("+");
    let rest24 = (1..24)
        .map(|i| format!("{}*x{i}", i + 1))
        .collect::<Vec<_>>()
        .join("+");

    type Case = (String, fn(&Answer) -> bool);
    let cases: Vec<Case> = vec![
        (
            format!("Space {vars24} in 0..1; where {sum24}=12; minimum 1000000000000000000*x0+{rest24}"),
            |a| matches!(a, Answer::Value { value } if value == "90"),
        ),
        (
            format!("Space {vars24} in 0..1; where {sum24}=12; maximum 1000000000000000000*x0+{rest24}"),
            |a| matches!(a, Answer::Value { value } if value == "1000000000000000209"),
        ),
        (
            format!("Space {vars24} in 0..1; where {sum24}=12; minimizer 1000000000000000000*x0+{rest24}"),
            |a| matches!(a, Answer::Extremum { value, .. } if value == "90"),
        ),
        (
            format!("Space {vars24} in 0..1; where {sum24}=12; maximizer 1000000000000000000*x0+{rest24}"),
            |a| matches!(a, Answer::Extremum { value, .. } if value == "1000000000000000209"),
        ),
        (
            format!("Space {vars24} in 0..1; where {sum24}=12; maximum 1000000000000000000*x0*x1+x2"),
            |a| matches!(a, Answer::Value { value } if value == "1000000000000000001"),
        ),
        (
            format!("Space {vars24} in 0..1; where {sum24}=12; find 1000000000000000000*({sum24})"),
            |a| matches!(a, Answer::Value { value } if value == "12000000000000000000"),
        ),
        (
            "Space a,b,c,d,e,f,g,h in 0..1; where joined([1,5], 1->2 if a=1, 2->3 if b=1, 3->4 if c=1, 4->5 if d=1, 5->1 if e=1, 2->4 if f=1, 4->2 if g=1, 3->5 if h=1); count".into(),
            |a| matches!(a, Answer::Count { count } if count == "30"),
        ),
    ];

    for (problem, check) in cases {
        let d = discover(&problem, DEFAULT_BUDGET);
        let cert = d
            .certificate
            .unwrap_or_else(|| panic!("expected certificate for {problem}, got {:?}", d.reason));
        assert!(
            check(&cert.answer),
            "wrong answer for {problem}: {:?}",
            cert.answer
        );
        assert!(cert.verify(), "replay failed for {problem}");
    }

    // Tamper check on BigCost
    let prob = format!(
        "Space {vars24} in 0..1; where {sum24}=12; minimum 1000000000000000000*x0+{rest24}"
    );
    let mut cert = discover(&prob, DEFAULT_BUDGET).certificate.unwrap();
    cert.answer = Answer::Value { value: "89".into() };
    assert!(!cert.verify());
}

#[test]
#[ignore]
fn lean_accepts_bigcost_and_directed_bridge_proofs() {
    let vars24 = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let sum24 = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join("+");
    let rest24 = (1..24)
        .map(|i| format!("{}*x{i}", i + 1))
        .collect::<Vec<_>>()
        .join("+");
    let problems = [
        format!("Space {vars24} in 0..1; where {sum24}=12; minimum 1000000000000000000*x0+{rest24}"),
        format!("Space {vars24} in 0..1; where {sum24}=12; maximum 1000000000000000000*x0+{rest24}"),
        format!("Space {vars24} in 0..1; where {sum24}=12; minimizer 1000000000000000000*x0+{rest24}"),
        format!("Space {vars24} in 0..1; where {sum24}=12; find 1000000000000000000*({sum24})"),
        "Space a,b,c,d,e,f,g,h in 0..1; where joined([1,5], 1->2 if a=1, 2->3 if b=1, 3->4 if c=1, 4->5 if d=1, 5->1 if e=1, 2->4 if f=1, 4->2 if g=1, 3->5 if h=1); count".into(),
    ];
    for problem in problems {
        let cert = discover(&problem, DEFAULT_BUDGET)
            .certificate
            .unwrap_or_else(|| panic!("no certificate for {problem}"));
        let source = cert
            .lean_source()
            .unwrap_or_else(|e| panic!("expected Lean source for {problem}: {e}"));
        assert!(!source.is_empty());
        lean::verify_goal(&cert)
            .unwrap_or_else(|e| panic!("Lean 4.37.1 rejected {problem}: {e}\n{source}"));
    }
}
