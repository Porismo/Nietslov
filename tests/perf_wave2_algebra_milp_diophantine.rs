use nietslov::goal::{discover, Answer, DiophantineProof, MilpNode, DEFAULT_BUDGET};

#[test]
fn wave2_grobner_rur_and_image_elevations_verify_and_scale() {
    // 3-variable 8-root irrational system + 4-variable 16-root system (quotient dim 16):
    // exercises 61-bit Hessenberg CRT charpoly, O(d^2) trace, M61 separating-form
    // pre-filter, and zero-Buchberger RUR replay.
    let d8 = discover(
        "Solve x^2+y^2=5; x*y=2; z^2-2=0 over the reals",
        DEFAULT_BUDGET,
    );
    let c8 = d8.certificate.expect("3-var 8-root RUR should solve");
    assert!(matches!(&c8.answer, Answer::RealPoints { points, .. } if points.len() == 8));
    assert!(c8.verify(), "3-var 8-root RUR certificate must replay");

    let d16 = discover(
        "Solve x^2+y^2=5; x*y=2; z^2+w^2=10; z*w=3 over the reals",
        32768,
    );
    let c16 = d16.certificate.expect("4-var 16-root RUR should solve");
    assert!(matches!(&c16.answer, Answer::RealPoints { points, .. } if points.len() == 16));
    assert!(c16.verify(), "4-var 16-root RUR certificate must replay");

    // Guarded RUR (exercises per-guard root cache).
    let dg = discover(
        "Solve x^2+y^2=5; x*y=2; x>0; y>x over the reals",
        DEFAULT_BUDGET,
    );
    let cg = dg.certificate.expect("guarded RUR should solve");
    assert!(matches!(&cg.answer, Answer::RealPoints { points, .. } if points.len() == 1));
    assert!(cg.verify());

    // Multivariate Image (exercises modular Krylov degree prediction & hoisted RUR).
    let di = discover(
        "Image x^3+y^3+z^3-3*x*y*z given x^2-y*z=4; y^2-z*x=1; z^2-x*y=-2",
        DEFAULT_BUDGET,
    );
    let ci = di.certificate.expect("3-var cyclic Image should solve");
    assert!(matches!(&ci.answer, Answer::Image { values, .. } if values.len() == 2));
    assert!(ci.verify());
}

#[test]
fn wave2_milp_hnf_gomory_and_component_decomposition_verify() {
    // Multi-row HNF lattice infeasibility (modulus 101 > small residue primes;
    // each row individually has gcd = 1, and row2 - row1 gives 101*(y+z) = 1):
    // Kannan-Bachem / Chou-Collins column-HNF produces a 2-node Cut -> Dual proof!
    let d_hnf = discover(
        "Model integer x,y,z; 101*x+y+102*z=1; 101*x+102*y+203*z=2; impossible",
        DEFAULT_BUDGET,
    );
    let c_hnf = d_hnf.certificate.expect("mod-101 HNF should prove empty");
    assert_eq!(c_hnf.answer, Answer::Empty);
    assert!(c_hnf.verify());
    let milp = c_hnf
        .projection
        .as_ref()
        .and_then(|p| p.milp.as_deref())
        .expect("expected MILP HNF proof");
    assert!(matches!(
        &milp.node,
        MilpNode::Cut { child, .. } if matches!(child.as_ref(), MilpNode::Dual { .. })
    ));

    // Decoupled 6-variable MILP: component splitting isolates the 2-variable infeasible block.
    let d_comp = discover(
        "Model integer a,b,c,d,e,f; a+b<=5; a>=0; b>=0; c+d<=7; c>=0; d>=0; 2*e+2*f>=3; 2*e+2*f<=3; impossible",
        DEFAULT_BUDGET,
    );
    let c_comp = d_comp.certificate.expect("decoupled MILP should solve");
    assert_eq!(c_comp.answer, Answer::Empty);
    assert!(c_comp.verify());

    // 3-variable optimization exercising Dixon LP + vertex Chvátal-Gomory cuts.
    let d_opt = discover(
        "Model integer x,y,z; 2*x+3*y+z<=11; 3*x+2*y+2*z<=13; x>=0; y>=0; z>=0; maximum 4*x+5*y+3*z",
        DEFAULT_BUDGET,
    );
    let c_opt = d_opt.certificate.expect("3-var MILP max should solve");
    assert!(matches!(&c_opt.answer, Answer::Extremum { value, .. } if value == "23"));
    assert!(c_opt.verify());
}

#[test]
fn wave2_diophantine_half_period_pell_and_high_offset_mordell_verify() {
    // D = 505 = 5*101 has no local obstruction and even CF period: half-period
    // convergent-free analysis proves empty and replays without convergents.
    let d_pell = discover(
        "Model integer x,y; x^2-505*y^2=-1; impossible",
        DEFAULT_BUDGET,
    );
    let c_pell = d_pell
        .certificate
        .expect("D=505 negative Pell should prove empty");
    assert_eq!(c_pell.answer, Answer::Empty);
    assert!(c_pell.verify());
    assert!(matches!(
        c_pell
            .projection
            .as_ref()
            .and_then(|p| p.diophantine.as_deref()),
        Some(DiophantineProof::PellPeriod { .. })
    ));

    // Binary quadratic with a = 0, c != 0.
    let d_a0 = discover(
        "Model integer x,y; x*y+y^2-5=0; x>0; y>0; impossible",
        DEFAULT_BUDGET,
    );
    let c_a0 = d_a0
        .certificate
        .expect("a=0 binary quadratic should find witness");
    assert!(
        matches!(&c_a0.answer, Answer::Witness { values } if values.get("x").map(String::as_str) == Some("4") && values.get("y").map(String::as_str) == Some("1"))
    );
    assert!(c_a0.verify());

    // High-offset Mordell curve y^2 = x^3 - 2745 requires domain bound x > 14 (outside old [-3, 3]).
    let d_mordell = discover(
        "Model integer x,y; y^2=x^3-2745; impossible",
        DEFAULT_BUDGET,
    );
    let c_mordell = d_mordell
        .certificate
        .expect("high-offset Mordell y^2 = x^3 - 2745 should prove empty");
    assert_eq!(c_mordell.answer, Answer::Empty);
    assert!(c_mordell.verify());
    assert!(matches!(
        c_mordell
            .projection
            .as_ref()
            .and_then(|p| p.diophantine.as_deref()),
        Some(DiophantineProof::Jacobi {
            domain_bound: Some((14, true)),
            ..
        })
    ));
}

#[test]
#[ignore = "requires Lean 4.37.1"]
fn lean_accepts_wave2_elevated_proofs() {
    for problem in [
        "Model integer x,y,z; 101*x+y+102*z=1; 101*x+102*y+203*z=2; impossible",
        "Model integer a,b,c,d,e,f; a+b<=5; a>=0; b>=0; c+d<=7; c>=0; d>=0; 2*e+2*f>=3; 2*e+2*f<=3; impossible",
        "Model integer x,y,z; 2*x+3*y+z<=11; 3*x+2*y+2*z<=13; x>=0; y>=0; z>=0; maximum 4*x+5*y+3*z",
        "Solve x+y+z=6; x*y+y*z+z*x=11; x*y*z=6 over the reals",
    ] {
        let c = discover(problem, DEFAULT_BUDGET)
            .certificate
            .unwrap_or_else(|| panic!("unsolved: {problem}"));
        assert!(c.verify(), "native verify failed: {problem}");
        let _src = c
            .lean_source()
            .unwrap_or_else(|e| panic!("lean_source failed for {problem}: {e}"));
        assert!(
            nietslov::lean::verify_goal(&c)
                .unwrap_or_else(|e| panic!("Lean 4.37.1 error for {problem}: {e}")),
            "Lean 4.37.1 rejected {problem}"
        );
    }
}
