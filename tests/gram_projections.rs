use nietslov::goal::{discover, Answer, Resources, DEFAULT_BUDGET};

const FRAME:&str="Model real a,b,c,d; a^2+b^2=1; c^2+d^2=1; minimum (a*a+b*b)^2+(a*c+b*d)^2+(d*b+c*a)^2+(c*c+d*d)^2";
const EDGE: &str =
    "Model real a,b,c,d,e,f; a^2+b^2=1; c^2+d^2=1; e^2+f^2=1; maximum (a*e+b*f-c*e-d*f)^2";
const PAIRS:&str="Model real a,b,c,d; (a-b)^2<=2; (c-a)^2<=2; (a-d)^2<=2; (b-c)^2<=2; (b-d)^2<=2; (c-d)^2<=2; maximum (a-b)^2+(a-c)^2+(d-a)^2+(b-c)^2+(b-d)^2+(c-d)^2";

#[test]
fn bind_objective_rank_and_work() {
    for (p, value) in [(FRAME, "2"), (EDGE, "4"), (PAIRS, "8")] {
        let d = discover(p, DEFAULT_BUDGET);
        let mut c = d.certificate.unwrap();
        assert_eq!(c.problem, p);
        assert!(c
            .verify_with_resources(Resources::with_work(d.work))
            .unwrap());
        assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
        assert!(discover(p, 1).certificate.is_none());
        let Answer::Bound {
            example, value: v, ..
        } = &mut c.answer
        else {
            panic!()
        };
        assert_eq!(v, value);
        example.insert("a".into(), "sqrt(2)".into());
        example.insert("b".into(), "sqrt(3)".into());
        assert!(!c.verify());
    }
}

fn value(p: &str) -> String {
    match discover(p, DEFAULT_BUDGET).certificate.unwrap().answer {
        Answer::Bound { value, .. } => value,
        _ => panic!("{p}"),
    }
}

#[test]
fn inconsistent_or_incomplete_systems_need_their_own_proof() {
    let [frame, edge, pairs] =
        [FRAME, EDGE, PAIRS].map(|p| discover(p, DEFAULT_BUDGET).certificate.unwrap());
    for (c, p) in [
        (&frame, FRAME.replace("d*b+c*a", "d*a+c*b")),
        (&frame, FRAME.replace("d*b+c*a", "d*d+c*c")),
        (&frame, FRAME.replace("c^2+d^2=1", "c^2+d^2=2")),
        (&edge, EDGE.replace("-d*f", "+d*f")),
        (&edge, EDGE.replace("d*f", "d*e")),
        (&edge, EDGE.replace("maximum", "a>2; maximum")),
        (&pairs, PAIRS.replace("(c-d)^2<=2", "(a-d)^2<=2")),
        (&pairs, PAIRS.replace("(d-a)^2", "(b-a)^2")),
    ] {
        assert_ne!(c.problem, p);
        let mut changed = c.clone();
        changed.problem = p.clone();
        assert!(!changed.verify(), "{p}");
    }
    // Two of the four points can share each end.
    assert_eq!(value(&PAIRS.replace("<=2; maximum", "<2; maximum")), "8");
}
