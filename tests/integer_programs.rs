use nietslov::goal::{discover, Answer, DiophantineProof, MilpNode, DEFAULT_BUDGET};
use nietslov::lean;

#[test]
fn milp_and_diophantine_certificates_verify_and_reject_tampering() {
    type Case<'a> = (&'a str, fn(&Answer) -> bool);
    let cases: &[Case<'_>] = &[
        (
            "Model integer x,y; 2*x+2*y>=3; x>=0; y>=0; minimum x+y",
            |a| matches!(a, Answer::Extremum { value, .. } if value == "2"),
        ),
        (
            "Model integer x,y; 2*x+3*y<=7; 3*x+2*y<=7; x>=0; y>=0; maximum x+y",
            |a| matches!(a, Answer::Extremum { value, .. } if value == "2"),
        ),
        (
            "Model integer x,y; 2*x+2*y>=3; 2*x+2*y<=5; find x+y",
            |a| matches!(a, Answer::Determined { value, .. } if value == "2"),
        ),
        (
            "Model integer x,y; 2*x+2*y>=3; 2*x+2*y<=3; impossible",
            |a| matches!(a, Answer::Empty),
        ),
        (
            "Model integer x; real y; 2*x+y>=3; y<=1/2; x>=0; y>=0; minimum x",
            |a| matches!(a, Answer::Extremum { value, .. } if value == "2"),
        ),
        ("Model integer x,y; x^2-34*y^2=-1; impossible", |a| {
            matches!(a, Answer::Empty)
        }),
        (
            "Model integer x,y; x^2-61*y^2=1; x>0; y>0; impossible",
            |a| {
                matches!(
                    a,
                    Answer::Witness { values }
                        if values.get("x").map(String::as_str) == Some("1766319049")
                            && values.get("y").map(String::as_str) == Some("226153980")
                )
            },
        ),
        (
            "Model integer x,y,z; 2*x^3+y^3+y^2*z-z^3=0; x^2+y^2+z^2!=0; impossible",
            |a| matches!(a, Answer::Empty),
        ),
        ("Model integer x,y; y^2=x^3-3; impossible", |a| {
            matches!(a, Answer::Empty)
        }),
        (
            "Model integer x,y,z; 2+x^2+y^2+x*y*z-z^2=0; impossible",
            |a| matches!(a, Answer::Empty),
        ),
    ];

    for (problem, check) in cases {
        let d = discover(problem, DEFAULT_BUDGET);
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

    // Tamper checks
    let mut milp_cert = discover(
        "Model integer x,y; 2*x+2*y>=3; x>=0; y>=0; minimum x+y",
        DEFAULT_BUDGET,
    )
    .certificate
    .unwrap();
    milp_cert
        .projection
        .as_mut()
        .unwrap()
        .milp
        .as_mut()
        .unwrap()
        .node = MilpNode::Dual {
        eq_mults: vec![],
        ineq_mults: vec!["-1".into(), "0".into(), "0".into()],
        cut_mults: vec![],
    };
    assert!(!milp_cert.verify());

    let mut jac_cert = discover("Model integer x,y; y^2=x^3-3; impossible", DEFAULT_BUDGET)
        .certificate
        .unwrap();
    if let DiophantineProof::Jacobi { scale, .. } = jac_cert
        .projection
        .as_mut()
        .unwrap()
        .diophantine
        .as_mut()
        .unwrap()
        .as_mut()
    {
        scale[0] = "99".into();
    }
    assert!(!jac_cert.verify());
}

#[test]
#[ignore]
fn lean_accepts_milp_and_pell_witness_proofs() {
    let problems = [
        "Model integer x,y; 2*x+2*y>=3; x>=0; y>=0; minimum x+y",
        "Model integer x,y; 2*x+2*y>=200001; (y-1)^2>=0; x>=0; y>=0; minimum x+y",
        "Model integer x,y; 2*x+3*y<=7; 3*x+2*y<=7; x>=0; y>=0; maximum x+y",
        "Model integer x,y; 2*x+2*y>=5; x>=0; y>=0; minimum 3*x+5*y",
        "Model integer x,y; 2*x+2*y>=3; 2*x+2*y<=5; find x+y",
        "Model integer x,y; 2*x+2*y>=3; 2*x+2*y<=3; impossible",
        "Model integer x,y; 2*x+2*y>=3; 2*x-2*y>=1; 4*x<=3; impossible",
        "Model integer x,y; x^2-61*y^2=1; x>0; y>0; impossible",
    ];
    for problem in problems {
        let cert = discover(problem, DEFAULT_BUDGET)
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
