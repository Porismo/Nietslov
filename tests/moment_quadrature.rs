use nietslov::goal::{discover, Answer, BoundProof, Resources, DEFAULT_BUDGET};
const Q:&str="Model real x,y; nonnegative u,v; x>=-2; x<=3; y>=-2; y<=3; u+v=1; u*x+v*y=1; maximum u*x^2+v*y^2";
const FOUR:&str="Model real x,y; nonnegative u,v; x>=-3; x<=3; y>=-3; y<=3; u+v=1; u*x+v*y=0; u*x^2+v*y^2=2; u*x^3+v*y^3=0; minimum u*x^4+v*y^4";

#[test]
fn endpoint_and_irrational_witnesses() {
    // The best nodes are the ends -2 and 3, and the two roots of x^2 = 2.
    for (q, v, nodes) in [
        (Q, "7", ["-2", "3"]),
        (FOUR, "4", ["0 + -1*sqrt(2)", "0 + 1*sqrt(2)"]),
    ] {
        let r = discover(q, DEFAULT_BUDGET);
        let c = r.certificate.unwrap();
        let Answer::Bound { value, example, .. } = &c.answer else {
            panic!()
        };
        let mut found = [&example["x"], &example["y"]];
        found.sort();
        assert_eq!((value.as_str(), found.map(String::as_str)), (v, nodes));
        assert!(c
            .verify_with_resources(Resources::with_work(r.work))
            .unwrap());
        assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
        assert!(discover(q, 1).certificate.is_none());
        for i in 0..4 {
            let mut changed = c.clone();
            if let Answer::Bound {
                value,
                example,
                proof: BoundProof::Squares(proof),
                ..
            } = &mut changed.answer
            {
                match i {
                    0 => *value = "0".into(),
                    1 => drop(example.insert("x".into(), "0".into())),
                    2 => {
                        proof.steps.clear();
                        proof.squares.clear();
                    }
                    _ => {
                        let x = example["x"].clone();
                        let y = example.insert("y".into(), x).unwrap();
                        example.insert("x".into(), y);
                    }
                }
            }
            // Only the weights tell the two nodes apart.
            let same = i == 3
                && matches!(&c.answer, Answer::Bound { example, .. } if example["u"] == example["v"]);
            assert_eq!(changed.verify(), same, "{i}");
        }
    }
}

fn value(p: &str) -> String {
    match discover(p, DEFAULT_BUDGET).certificate.unwrap().answer {
        Answer::Bound { value, .. } => value,
        _ => panic!("{p}"),
    }
}

#[test]
fn all_moments_and_both_nodes_are_required() {
    let c = discover(FOUR, DEFAULT_BUDGET).certificate.unwrap();
    for p in [
        FOUR.replace("=2;", "=-1;"),
        FOUR.replace("=2;", "=0;"),
        FOUR.replace("=2;", "=12;"),
        FOUR.replace("=1;", "=2;"),
        FOUR.replace("minimum", "maximum"),
    ] {
        assert_ne!(p, FOUR);
        let mut changed = c.clone();
        changed.problem = p.clone();
        assert!(!changed.verify(), "{p}");
    }
    // Opposite nodes of equal weight meet these conditions too.
    for (a, b) in [
        ("y<=3", "y<3"),
        ("x>=-3", "x>=-1"),
        ("u*x^3", "v*x^3"),
        ("v*y^4", "v*x^4"),
    ] {
        assert_eq!(value(&FOUR.replace(a, b)), "4", "{b}");
    }
}
