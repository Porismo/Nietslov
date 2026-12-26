use nietslov::goal::{discover, Answer, BoundIdentity as Id, DEFAULT_BUDGET};

#[test]
fn check_both_intermediate_roots_even_if_only_one_lifts() {
    // The sum of the first 2x squares is a square only for 2x in 0, 1, 24.
    let p = "Model natural x,y; 4*(2*x)*(2*x+1)*(4*x+1)=6*y^2; assume Watson 1918: 2*x<=24; maximum x+y";
    let mut c = discover(p, DEFAULT_BUDGET).certificate.unwrap();
    assert!(c.verify());
    for q in [
        p.replace("4*x+1", "4*x+2"),
        p.replace("6*y", "5*y"),
        p.replace("y^2", "y^3"),
        p.replace("; maximum", "; x<5; maximum"),
        p.replace("natural", "real"),
    ] {
        let mut bad = c.clone();
        bad.problem = q;
        assert!(!bad.verify())
    }
    let Answer::Extremum {
        value,
        identity: Some(Id::Sublevel),
        ..
    } = &c.answer
    else {
        panic!()
    };
    assert_eq!(value, "152");
    assert_eq!(c.assumptions[0].name, "Watson 1918");
    c.assumptions[0].statement = "2*x<=26".into();
    assert!(!c.verify());
}

#[test]
fn a_zero_support_requires_both_exclusion_and_attainment() {
    // x^4 + y^4 = z^2 has no solution with x y != 0.
    let p = "Model natural a,b,c; a>0; a^4+b^4=c^2; assume Fermat descent, Conrad Theorem 3.1: a*b=0; maximum b";
    let c = discover(p, DEFAULT_BUDGET).certificate.unwrap();
    assert!(
        matches!(&c.answer,Answer::Extremum{value,identity:Some(Id::Sublevel),..} if value=="0")
    );
    assert!(c.verify());
    // With a>0 the statement alone forces b=0 wherever (1,0,1) is a point.
    for changed in [p.replace("b^4", "8*b^4"), p.replace("a^4", "a^2")] {
        let mut same = c.clone();
        same.problem = changed;
        assert!(same.verify());
        same.problem = same
            .problem
            .replace("assume Fermat descent, Conrad Theorem 3.1: a*b=0; ", "");
        same.assumptions.clear();
        assert!(!same.verify());
    }
    for changed in [
        p.replace("a>0; ", ""),
        p.replace("natural", "real"),
        p.replace("; maximum", "; b>0; maximum"),
        p.replace("c^2", "2*c^2"),
    ] {
        let mut bad = c.clone();
        bad.problem = changed;
        assert!(!bad.verify());
    }
    let direct = discover("Model natural x,y; x*y=0; maximum 5*x*y", DEFAULT_BUDGET)
        .certificate
        .unwrap();
    assert!(direct.verify());
}
