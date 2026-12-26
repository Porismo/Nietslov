use nietslov::goal::{discover, Answer, BoundProof, Resources, DEFAULT_BUDGET};
const Q:&str="Model real a,b,c,d,e,f,g,h; a^2+e^2=1; a*b+b*a+e*f+f*e=0; a*c+c*a+b*b+e*g+g*e+f*f=14; a*d+d*a+b*c+c*b+e*h+h*e+f*g+g*f=0; b*d+d*b+c*c+f*h+h*f+g*g=49; c*d+d*c+g*h+h*g=0; d*d+h*h=36; maximum b^2+f^2";

#[test]
fn attainment_and_a_positive_semidefinite_slack_are_both_required() {
    let result = discover(Q, DEFAULT_BUDGET);
    let c = result.certificate.unwrap();
    assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == "36"));
    assert!(c
        .verify_with_resources(Resources::with_work(result.work))
        .unwrap());
    assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
    assert!(discover(Q, 1).certificate.is_none());
    for i in 0..7 {
        let mut changed = c.clone();
        let Answer::Bound {
            example,
            value,
            proof: BoundProof::Squares(proof),
            ..
        } = &mut changed.answer
        else {
            panic!()
        };
        match i {
            0 => proof.squares.clear(),
            1 => proof.squares.push(proof.squares[0].clone()),
            2 => proof.equations[0].0 = 10000,
            3 => *value = "0".into(),
            4 => {
                example.insert("a".into(), "9".into());
            }
            5 => {
                // The question does not change with all signs, and neither
                // does its best value.
                for v in example.values_mut() {
                    *v = (-v.parse::<nietslov::Rational>().unwrap()).to_string();
                }
            }
            _ => {
                // The same total with a form that is indefinite.
                let gram = &mut proof.squares[0].gram;
                let last = gram.len() - 1;
                gram[last][last] = "-1".into();
            }
        }
        assert_eq!(changed.verify(), i == 5, "{i}");
    }
}

fn value(p: &str) -> String {
    match discover(p, DEFAULT_BUDGET).certificate.unwrap().answer {
        Answer::Bound { value, .. } => value,
        _ => panic!("{p}"),
    }
}

#[test]
fn missing_or_repeated_terms_need_their_own_proof() {
    let c = discover(Q, DEFAULT_BUDGET).certificate.unwrap();
    for p in [
        Q.replace("g*e", "e*c"),
        Q.replace("b^2+f^2", "b^2+g^2"),
        Q.replace("maximum", "c>100; maximum"),
        Q.replace("c*d+d*c+g*h+h*g=0; ", ""),
        Q.replace("=14;", "=15;"),
    ] {
        assert_ne!(p, Q);
        let mut changed = c.clone();
        changed.problem = p.clone();
        assert!(!changed.verify(), "{p}");
    }
    // Every product in this row is 0 at a best point.
    for p in [Q.replace("b*c+c*b", "b*c+b*c+b*c"), Q.replace("d*a", "b*c")] {
        assert_eq!(value(&p), "36", "{p}");
    }
}
