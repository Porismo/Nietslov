use nietslov::goal::{discover, Answer, DEFAULT_BUDGET};
use nietslov::lean;

#[test]
fn wave3_finite_structural_series_parallel_mcs_articulation_productvec_and_bridges_verify() {
    let vars24: String = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let chain24: String = (0..23)
        .map(|i| format!("x{i}!=x{}", i + 1))
        .collect::<Vec<_>>()
        .join(" & ");
    let sum24: String = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join("+");
    let rest24: String = (1..24)
        .map(|i| format!("{}*x{i}", i + 1))
        .collect::<Vec<_>>()
        .join("+");
    let chordal12_vars: String = (0..12)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let chordal12_cons: String = (0..10)
        .map(|i| format!("all_different(x{i},x{},x{})", i + 1, i + 2))
        .collect::<Vec<_>>()
        .join(" & ");
    let w8_decls: String = (0..8)
        .map(|i| format!("x{i} in [0:1,1:1000000000000000000]"))
        .collect::<Vec<_>>()
        .join("; ");
    let w8_sum: String = (0..8)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join("+");
    let w8_obj: String = (0..8)
        .map(|i| format!("{}*x{i}", i + 1))
        .collect::<Vec<_>>()
        .join("+");

    type Case = (String, fn(&Answer) -> bool);
    let cases: Vec<Case> = vec![
        (
            format!("Space {vars24} in 0..2; where {chain24} & x0+x23>=2; minimum 5*x0+3*x23"),
            |a| matches!(a, Answer::Value { value } if value == "6"),
        ),
        (
            format!("Space {vars24} in 0..1; where {chain24}; count"),
            |a| matches!(a, Answer::Count { count } if count == "2"),
        ),
        (
            "Space c,a1,a2,a3,a4,b1,b2,b3,b4 in 0..2; where c!=a1 & a1!=a2 & a2!=a3 & a3!=a4 & a4!=c & a1!=a3 & a2!=a4 & c!=b1 & b1!=b2 & b2!=b3 & b3!=b4 & b4!=c & b1!=b3 & b2!=b4; count".into(),
            |a| matches!(a, Answer::Count { count } if count == "48"),
        ),
        (
            format!("Space {chordal12_vars} in 0..3; where {chordal12_cons}; count"),
            |a| matches!(a, Answer::Count { count } if count == "12288"),
        ),
        (
            format!("Space {vars24} in 0..1; where {sum24}=12; minimizer 100000000000000000000*x0+{rest24}"),
            |a| matches!(a, Answer::Extremum { value, .. } if value == "90"),
        ),
        (
            format!("Space {w8_decls}; where {w8_sum}=4; expectation {w8_obj}"),
            |a| matches!(a, Answer::Value { value } if value == "18"),
        ),
        (
            "Space e0,e1,e2,e3,e4,e5,e6,e7,e8,e9 in 0..1; where joined([1,5,9], 1->2 if e0=1, 2->3 if e1=1, 3->4 if e2=1, 4->5 if e3=1, 5->6 if e4=1, 6->7 if e5=1, 7->8 if e6=1, 8->9 if e7=1, 9->1 if e8=1, 2->4 if e9=1); count".into(),
            |a| matches!(a, Answer::Count { count } if count == "5"),
        ),
    ];

    for (prob, check) in cases {
        let d = discover(&prob, DEFAULT_BUDGET);
        let cert = d
            .certificate
            .unwrap_or_else(|| panic!("unsolved {prob}: {:?}", d.reason));
        assert!(
            check(&cert.answer),
            "wrong answer for {prob}: {:?}",
            cert.answer
        );
        assert!(cert.verify(), "replay failed for {prob}");
    }
}

#[test]
#[ignore]
fn lean_accepts_wave3_finite_structural_proofs() {
    let vars24: String = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let sum24: String = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join("+");
    let rest24: String = (1..24)
        .map(|i| format!("{}*x{i}", i + 1))
        .collect::<Vec<_>>()
        .join("+");

    let problems = [
        format!("Space {vars24} in 0..1; where {sum24}=12; minimizer 100000000000000000000*x0+{rest24}"),
        "Space c,a1,a2,a3,a4,b1,b2,b3,b4 in 0..2; where c!=a1 & a1!=a2 & a2!=a3 & a3!=a4 & a4!=c & a1!=a3 & a2!=a4 & c!=b1 & b1!=b2 & b2!=b3 & b3!=b4 & b4!=c & b1!=b3 & b2!=b4; count".into(),
        "Space e0,e1,e2,e3,e4,e5,e6,e7,e8,e9 in 0..1; where joined([1,5,9], 1->2 if e0=1, 2->3 if e1=1, 3->4 if e2=1, 4->5 if e3=1, 5->6 if e4=1, 6->7 if e5=1, 7->8 if e6=1, 8->9 if e7=1, 9->1 if e8=1, 2->4 if e9=1); count".into(),
    ];
    for prob in problems {
        let cert = discover(&prob, DEFAULT_BUDGET)
            .certificate
            .unwrap_or_else(|| panic!("no certificate for {prob}"));
        let src = cert
            .lean_source()
            .unwrap_or_else(|e| panic!("expected Lean source for {prob}: {e}"));
        assert!(!src.is_empty());
        lean::verify_goal(&cert)
            .unwrap_or_else(|e| panic!("Lean 4.37.1 rejected {prob}: {e}\n{src}"));
    }
}
