use nietslov::goal::{discover, Answer, DEFAULT_BUDGET};
use nietslov::lean;

#[test]
fn real_qe_infimum_and_telescoping_verify_and_reject_tampering() {
    type Case<'a> = (&'a str, fn(&Answer) -> bool);
    let cases: &[Case<'_>] = &[
        ("Model real x; x>0; infimum 1/x", |a| {
            matches!(
                a,
                Answer::LimitBound {
                    value,
                    attained: false,
                    example: None
                } if value.closed.as_deref() == Some("0")
            )
        }),
        ("Model real x; supremum x^2/(1+x^2)", |a| {
            matches!(
                a,
                Answer::LimitBound {
                    value,
                    attained: false,
                    example: None
                } if value.closed.as_deref() == Some("1")
            )
        }),
        (
            "Model real a; forall x: x^2+a*x+1>=0; minimum a",
            |a| matches!(a, Answer::Extremum { value, .. } if value == "-2"),
        ),
        ("Model real a; forall x: x^4+a*x^2+1/2>=0; minimum a", |a| {
            matches!(
                a,
                Answer::AlgebraicExtremum { value, .. }
                    if value.closed.as_deref() == Some("-sqrt(2)")
            )
        }),
        ("Model real a; forall x: x^2+a*x+1>0; infimum a", |a| {
            matches!(
                a,
                Answer::LimitBound {
                    value,
                    attained: false,
                    example: None
                } if value.closed.as_deref() == Some("-2")
            )
        }),
        (
            "Model real a; forall x: x^2+a*x+1>=0; a>2; impossible",
            |a| matches!(a, Answer::Empty),
        ),
        (
            "Model real a; exists x: x^2+a*x+1=0; a>=0; minimum a",
            |a| matches!(a, Answer::Extremum { value, .. } if value == "2"),
        ),
        (
            "Sum 1/(i*(i+1)) for i=1..100",
            |a| matches!(a, Answer::ClosedSum { value: Some(v), .. } if v == "100/101"),
        ),
        (
            "Sum 1/((2*i-1)*(2*i+1)) for i=1..n",
            |a| matches!(a, Answer::ClosedSum { formula, value: None, .. } if formula == "(n)/(2*n + 1)"),
        ),
        (
            "Sum i^2*2^i for i=1..10",
            |a| matches!(a, Answer::ClosedSum { value: Some(v), .. } if v == "169978"),
        ),
        (
            "Sum i*i! for i=1..10",
            |a| matches!(a, Answer::ClosedSum { value: Some(v), .. } if v == "39916799"),
        ),
        (
            "Recurrence a(0)=1, a(1)=3; a(n)=3*a(n-1)-2*a(n-2); at n=10",
            |a| matches!(a, Answer::ClosedSequence { value: Some(v), .. } if v == "2047"),
        ),
        (
            "Recurrence a(0)=1, a(1)=4; a(n)=4*a(n-1)-4*a(n-2); at n=10",
            |a| matches!(a, Answer::ClosedSequence { value: Some(v), .. } if v == "11264"),
        ),
        (
            "Recurrence a(0)=0, a(1)=1; a(n)=a(n-1)+a(n-2); at n=20",
            |a| matches!(a, Answer::ClosedSequence { value: Some(v), .. } if v == "6765"),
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
    let mut cad_cert = discover(
        "Model real a; forall x: x^2+a*x+1>=0; minimum a",
        DEFAULT_BUDGET,
    )
    .certificate
    .unwrap();
    cad_cert
        .projection
        .as_mut()
        .unwrap()
        .cad
        .as_mut()
        .unwrap()
        .verdicts[0] = true;
    assert!(!cad_cert.verify());

    let mut sum_cert = discover("Sum 1/(i*(i+1)) for i=1..100", DEFAULT_BUDGET)
        .certificate
        .unwrap();
    if let Answer::ClosedSum { closed_form, .. } = &mut sum_cert.answer {
        closed_form.num[0] = "-2".into();
    }
    assert!(!sum_cert.verify());

    let mut rec_cert = discover(
        "Recurrence a(0)=1, a(1)=3; a(n)=3*a(n-1)-2*a(n-2); at n=10",
        DEFAULT_BUDGET,
    )
    .certificate
    .unwrap();
    if let Answer::ClosedSequence { terms, .. } = &mut rec_cert.answer {
        terms[0].coeffs[0].0 = "0".into();
    }
    assert!(!rec_cert.verify());
}

#[test]
#[ignore]
fn lean_accepts_telescoping_and_recurrence_proofs() {
    let problems = [
        "Sum 1/(i*(i+1)) for i=1..100",
        "Sum 1/((2*i-1)*(2*i+1)) for i=1..n",
        "Sum i^2*2^i for i=1..10",
        "Sum (i+1)*3^i for i=0..n",
        "Recurrence a(0)=1, a(1)=3; a(n)=3*a(n-1)-2*a(n-2); at n=10",
        "Recurrence a(0)=1, a(1)=3; a(n)=3*a(n-1)-2*a(n-2)",
        "Recurrence a(0)=1, a(1)=4; a(n)=4*a(n-1)-4*a(n-2); at n=10",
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
