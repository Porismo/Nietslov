use nietslov::{
    goal::{discover, Answer, DEFAULT_BUDGET},
    lean, linear, Int, Rational as Q,
};
use num_traits::{One, Zero};

#[test]
fn dixon_linear_factor_handles_large_denominators_and_unlucky_primes() {
    // 1. Multi-step Dixon p-adic lifting: Hilbert 10x10 inverse has entries > 10^12.
    let n = 10usize;
    let hilbert: Vec<Vec<Q>> = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| Q::new(Int::one(), Int::from((i + j + 1) as i64)))
                .collect()
        })
        .collect();
    let queries: Vec<Vec<Q>> = (0..n)
        .map(|i| {
            let mut r = vec![Q::zero(); n];
            r[i] = Q::one();
            r
        })
        .collect();
    let f = linear::factor(&hilbert, &queries).unwrap();
    assert_eq!(f.ports, (0..n).collect::<Vec<_>>());
    for (qi, w) in f.queries.iter().enumerate() {
        let w = w.as_ref().unwrap();
        for c in 0..n {
            let s: Q = w.iter().zip(&hilbert).map(|(v, row)| v * &row[c]).sum();
            assert_eq!(s, if c == qi { Q::one() } else { Q::zero() });
        }
    }

    // 2. Unlucky prime M61 = 2^61 - 1 dividing an earliest pivot must still select earliest ports!
    let m61 = Int::from((1u64 << 61) - 1);
    let q_m61 = Q::from_integer(m61);
    let rows = vec![
        vec![q_m61.clone(), Q::zero(), Q::zero(), Q::zero()],
        vec![Q::one(), Q::zero(), Q::zero(), Q::zero()],
        vec![Q::zero(), Q::one(), Q::zero(), Q::zero()],
        vec![Q::zero(), Q::zero(), Q::one(), Q::zero()],
        vec![Q::zero(), Q::zero(), Q::zero(), Q::one()],
    ];
    let out = linear::factor(&rows, &[]).unwrap();
    assert_eq!(out.ports, vec![0, 2, 3, 4]);
    assert_eq!(out.weights[1][0], q_m61.recip());
}

#[test]
fn core_algebra_elevation_preserves_exact_answers_and_reduces_work() {
    // Binary matrix powering (previously failed at k=6).
    let d = discover(
        "Evaluate trace([[1,1,0],[0,1,1],[1,0,1]]^16)",
        DEFAULT_BUDGET,
    );
    let c = d.certificate.unwrap();
    assert!(c.verify());
    assert_eq!(
        c.answer,
        Answer::Value {
            value: "65535".into()
        }
    );

    // Collins-Akritas Descartes + irreducible Real gives minimal polynomials for every root.
    let d = discover(
        "Solve (x^2-2)*(x^2-3)*(x^2-5)*(x^2-7)*(x-11)=0 over the reals",
        DEFAULT_BUDGET,
    );
    assert!(d.work < 600, "expected low work, got {}", d.work);
    let c = d.certificate.unwrap();
    assert!(c.verify());
    if let Answer::RealRoots { roots, .. } = &c.answer {
        assert_eq!(roots.len(), 9);
    } else {
        panic!("expected RealRoots");
    }

    // Swinnerton-Dyer-like multi-factor polynomial via quadratic Hensel + tight Mignotte bound.
    let d = discover(
        "Factor (x^4-10*x^2+1)*(x^4-14*x^2+9)*(x^4-22*x^2+25)",
        DEFAULT_BUDGET,
    );
    assert!(d.work < 250, "expected low work, got {}", d.work);
    let c = d.certificate.unwrap();
    assert!(c.verify());
    if let Answer::Factors { factors, .. } = &c.answer {
        assert_eq!(factors.len(), 3);
    } else {
        panic!("expected Factors");
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_accepts_core_algebra_elevated_proofs() {
    for q in [
        "Factor (x^2-1)*(x^2-4)*(x-5)",
        "Solve 6j^2+j=2 over the reals",
        "Evaluate trace([[1,1,0],[0,1,1],[1,0,1]]^8)",
        "Model positive x; minimum 2*x+3/x",
        "Model real x; minimum (x^6-6*x^4+11*x^2-6)/(x^2+1)",
    ] {
        let d = discover(q, DEFAULT_BUDGET);
        let c = d
            .certificate
            .unwrap_or_else(|| panic!("{q} {:?}", d.reason));
        assert!(c.verify(), "{q}");
        assert!(lean::verify_goal(&c).unwrap(), "{q}");
    }
}
