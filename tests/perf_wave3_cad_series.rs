use nietslov::goal::{discover, Answer, DEFAULT_BUDGET};
use nietslov::lean;

#[test]
fn wave3_cad_subresultant_and_mccallum_lazard_projection_verify() {
    // 1. Repeated-factor soundness regression: `(x-2)^2*(x^2+2*x+a) >= 0` has `disc_x == 0`
    //    before primitive squarefree basis extraction, yet requires `a >= 1`.
    let rep = discover(
        "Model real a; forall x: (x-2)^2*(x^2+2*x+a)>=0; minimum a",
        DEFAULT_BUDGET,
    );
    let rep_cert = rep.certificate.unwrap_or_else(|| {
        panic!(
            "expected certificate for repeated-factor CAD: {:?}",
            rep.reason
        )
    });
    assert!(matches!(&rep_cert.answer, Answer::Extremum { value, .. } if value == "1"));
    assert!(rep_cert.verify());

    // 2. McCallum/Lazard reduced projection drops spurious non-leading coefficient cuts:
    //    `x^4 + a*x^2 + 1/2 >= 0` projects ONLY `disc_x = a^2 - 2` (1 poly, 5 cells) instead
    //    of also cutting at `a = 0` from `coeff[2] = 2*a`.
    let quartic = discover(
        "Model real a; forall x: x^4+a*x^2+1/2>=0; minimum a",
        DEFAULT_BUDGET,
    );
    let q_cert = quartic
        .certificate
        .unwrap_or_else(|| panic!("expected certificate for quartic CAD: {:?}", quartic.reason));
    assert!(matches!(
        &q_cert.answer,
        Answer::AlgebraicExtremum { value, .. } if value.closed.as_deref() == Some("-sqrt(2)")
    ));
    let cad = q_cert
        .projection
        .as_ref()
        .and_then(|p| p.cad.as_deref())
        .expect("expected CAD proof");
    assert_eq!(cad.proj_polys.len(), 1);
    assert_eq!(cad.verdicts.len(), 5);
    assert!(q_cert.verify());

    // 3. Shared bivariate factor & multi-clause quantified problem.
    for (prob, expected) in [
        (
            "Model real a; forall x: (x^2+1)*(x^2+a*x+1)>=0; minimum a",
            "-2",
        ),
        (
            "Model real a; forall x: x^2+a*x+4>=0; exists x: x^2+a*x+1=0; minimum a",
            "-4",
        ),
    ] {
        let d = discover(prob, DEFAULT_BUDGET);
        let c = d
            .certificate
            .unwrap_or_else(|| panic!("unsolved {prob}: {:?}", d.reason));
        assert!(matches!(&c.answer, Answer::Extremum { value, .. } if value == expected));
        assert!(c.verify());
    }
}

#[test]
fn wave3_gosper_factorization_dispersion_and_generalized_recurrences_verify() {
    let sum_cases = [
        (
            "Sum 1/((i+1)*(i+2)*(i+3)*(i+4)) for i=0..50",
            "24803/446472",
        ),
        ("Sum (2*i+1)/((i^2+1)*((i+1)^2+1)) for i=0..20", "441/442"),
        ("Sum i*i! for i=1..10", "39916799"),
        ("Sum i/(i+1)! for i=1..10", "39916799/39916800"),
    ];
    for (prob, expected) in sum_cases {
        let d = discover(prob, DEFAULT_BUDGET);
        let c = d
            .certificate
            .unwrap_or_else(|| panic!("unsolved {prob}: {:?}", d.reason));
        assert!(
            matches!(&c.answer, Answer::ClosedSum { value: Some(v), .. } if v == expected),
            "wrong answer for {prob}: {:?}",
            c.answer
        );
        assert!(c.verify());
    }

    let rec_cases = [
        (
            "Recurrence a(0)=0, a(1)=1, a(2)=2; a(n)=2*a(n-1)-a(n-3); at n=15",
            "1596",
        ),
        (
            "Recurrence a(0)=1, a(1)=1; a(n)=2*a(n-1)-2*a(n-2); at n=12",
            "-64",
        ),
        (
            "Recurrence a(0)=0, a(1)=1, a(2)=2, a(3)=5; a(n)=2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4); at n=10",
            "420",
        ),
    ];
    for (prob, expected) in rec_cases {
        let d = discover(prob, DEFAULT_BUDGET);
        let c = d
            .certificate
            .unwrap_or_else(|| panic!("unsolved {prob}: {:?}", d.reason));
        assert!(
            matches!(&c.answer, Answer::ClosedSequence { value: Some(v), .. } if v == expected),
            "wrong answer for {prob}: {:?}",
            c.answer
        );
        assert!(c.verify());
    }
}

#[test]
#[ignore]
fn lean_accepts_wave3_factorial_and_quadratic_recurrence_proofs() {
    let problems = [
        "Sum i*i! for i=1..10",
        "Sum i*i! for i=1..n",
        "Sum i/(i+1)! for i=1..10",
        "Sum (2*i+1)/((i^2+1)*((i+1)^2+1)) for i=0..20",
        "Recurrence a(0)=0, a(1)=1; a(n)=a(n-1)+a(n-2); at n=20",
        "Recurrence a(0)=0, a(1)=1; a(n)=a(n-1)+a(n-2)",
        "Recurrence a(0)=0, a(1)=1, a(2)=2; a(n)=2*a(n-1)-a(n-3); at n=15",
        "Recurrence a(0)=1, a(1)=1; a(n)=2*a(n-1)-2*a(n-2); at n=12",
        "Recurrence a(0)=0, a(1)=1, a(2)=2, a(3)=5; a(n)=2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4); at n=10",
    ];
    for prob in problems {
        let cert = discover(prob, DEFAULT_BUDGET)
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
