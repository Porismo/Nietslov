use nietslov::{
    api,
    goal::{discover, Answer, BoundProof},
};

#[test]
#[ignore = "waits for the rule about two points more than a simplex"]
fn replay_binds_every_edge_exponent_and_budget() {
    let q = &api::specification("construct").unwrap()["energy_example"];
    let p = q["problem"].as_str().unwrap();
    let c = discover(p, 500000).certificate.unwrap();
    // 3 + 1/8^(1/2) + 3/6^(1/2)
    assert!(matches!(&c.answer, Answer::Bound { value, .. }
        if value == "3 + 1/4*sqrt(2) + 1/2*sqrt(6)"));
    assert!(c.verify());
    assert!(c.lean_source().is_err());
    assert!(discover(p, 1).certificate.is_none());
    for edit in 0..3 {
        let mut bad = c.clone();
        let Answer::Bound {
            value,
            points,
            proof,
            ..
        } = &mut bad.answer
        else {
            unreachable!()
        };
        match edit {
            0 => *value = "0".into(),
            1 => points.clear(),
            _ => *proof = BoundProof::Squares(Box::default()),
        }
        assert!(!bad.verify());
    }
    let parts = p.split("; ").collect::<Vec<_>>();
    for bad in [
        p.replace("u0^2", "u0^3"),
        p.replace("u0^2", "u1^2"),
        p.replace("nonnegative ", "real "),
        p.replace("; minimum ", "; u0>10; minimum "),
        p.replace("u0+", "u0^2+"),
        p.replace(&format!("; {}", parts[2]), ""),
        p.replace("=2;", "=3;").replacen("=3;", "=2;", 1),
    ] {
        assert_ne!(p, bad);
        let mut altered = c.clone();
        altered.problem = bad.clone();
        assert!(!altered.verify(), "{bad}");
    }
}
