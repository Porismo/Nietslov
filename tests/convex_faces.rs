use nietslov::goal::{
    discover, Answer, BoundProof, Certificate, Resources, Squares, DEFAULT_BUDGET,
};

const Q: &str = "Model real u,v; u+2*v>=8; u<=1; minimum u^2+v^2";

fn squares(c: &mut Certificate) -> &mut Squares {
    match &mut c.answer {
        Answer::Bound {
            proof: BoundProof::Squares(p),
            ..
        } => p,
        a => panic!("{a:?}"),
    }
}

#[test]
fn replay_uses_the_submitted_face_and_checks_the_signed_multipliers() {
    let d = discover(Q, DEFAULT_BUDGET);
    let mut c = d.certificate.unwrap();
    assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == "53/4"));
    // Both walls meet at the best point, with multipliers 7/2 and 3/2.
    let walls: Vec<_> = squares(&mut c)
        .squares
        .iter()
        .filter(|b| !b.rows.is_empty())
        .map(|b| (b.rows.clone(), b.gram[0][0].clone()))
        .collect();
    assert_eq!(walls, [(vec![0], "7/2".into()), (vec![1], "3/2".into())]);
    // The order of the squares does not matter.
    squares(&mut c).squares.reverse();
    assert!(c
        .verify_with_resources(Resources::with_work(d.work))
        .is_ok());
    assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
    assert!(discover(Q, 1).certificate.is_none());
    for i in 0..6 {
        let mut bad = c.clone();
        if i == 5 {
            let Answer::Bound { example, .. } = &mut bad.answer else {
                unreachable!()
            };
            example.insert("v".into(), "4".into());
        } else {
            let p = squares(&mut bad);
            let wall = p.squares.iter().position(|b| b.rows == [1]).unwrap();
            match i {
                0 => p.squares[wall].rows[0] = usize::MAX,
                1 => p.squares[wall].gram[0][0] = "0".into(),
                2 => p.squares.clear(),
                3 => p.squares[wall].rows[0] = 0,
                _ => p.squares[wall].gram[0][0] = "-3/2".into(),
            }
        }
        assert!(!bad.verify(), "{i}");
    }
}

#[test]
fn stationarity_on_the_wrong_side_is_insufficient() {
    let c = discover(Q, DEFAULT_BUDGET).certificate.unwrap();
    // Same wall and point, but reversing this inequality admits the
    // shorter vector (8/5,16/5). The wall multiplier would be negative.
    let mut reversed = c.clone();
    reversed.problem = Q.replace("u<=1", "u>=1");
    assert!(!reversed.verify());
    let p = squares(&mut reversed);
    let wall = p.squares.iter().position(|b| b.rows == [1]).unwrap();
    p.squares[wall].gram[0][0] = "-3/2".into();
    assert!(!reversed.verify());
    for p in [
        Q.replace("u<=1", "u<1"),
        Q.replace("u<=1", "u^2<=1"),
        Q.replace("u^2+v^2", "u^2+v^2+4*u*v"),
    ] {
        let mut changed = c.clone();
        changed.problem = p;
        assert!(!changed.verify());
    }
}

#[test]
fn a_single_square_preserves_the_existing_projection_budget() {
    // One curvature direction cannot define a definite form in three variables.
    let p = "Model nonnegative u,v,w; u+v+w=5; minimum 3*(u+v+w)^2";
    let c = discover(p, 1_579).certificate.unwrap();
    assert!(matches!(&c.answer,Answer::Extremum {value,identity:None,..} if value=="75"));
    assert!(c.verify());
}
