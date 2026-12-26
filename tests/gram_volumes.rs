use nietslov::goal::{discover, Answer, Resources, DEFAULT_BUDGET};

const TRIANGLE:&str="Model real a,b,c,d,e,f; a^2+b^2=1; c^2+d^2=1; e^2+f^2=1; maximum det([[a-e,b-f],[c-e,d-f]])^2/4";
const GRAM:&str="Model real a,b,c,d; a^2+b^2=1; c^2+d^2=1; (a+c)^2+(b+d)^2=1; maximum det([[a^2+b^2,a*c+b*d],[a*c+b*d,c^2+d^2]])";

#[test]
fn replay_requires_both_the_bound_and_attainment() {
    let wide="Model real f,b,d,a,e,c; a^2+b^2+c^2=1; d^2+e^2+f^2=1; (d+a)^2+(f+c)^2+(b+e)^2=4; maximum det([[a^2+b^2+c^2,d*a+b*e+f*c],[c*f+a*d+b*e,f^2+d^2+e^2]])";
    let centered = GRAM.replace(")^2=1", ")^2=0");
    for (problem, expected) in [
        (&*centered, "0"),
        (TRIANGLE, "27/16"),
        (GRAM, "3/4"),
        (wide, "0"),
    ] {
        let d = discover(problem, DEFAULT_BUDGET);
        let c = d.certificate.unwrap();
        assert_eq!(c.problem, problem);
        assert!(c
            .verify_with_resources(Resources::with_work(d.work))
            .unwrap());
        assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
        assert!(discover(problem, 1).certificate.is_none());
        for alter_value in [false, true] {
            let mut changed = c.clone();
            let Answer::Bound { value, example, .. } = &mut changed.answer else {
                panic!()
            };
            assert_eq!(value, expected);
            if alter_value {
                *value = "100".into()
            } else {
                example.insert("a".into(), "3".into());
            }
            assert!(!changed.verify());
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
fn inconsistent_axes_scales_and_guards_need_their_own_proof() {
    let [gram, triangle] =
        [GRAM, TRIANGLE].map(|p| discover(p, DEFAULT_BUDGET).certificate.unwrap());
    for (c, problem) in [
        (&gram, GRAM.replacen("a*c+b*d", "a*d+b*c", 1)),
        (&gram, GRAM.replacen("a*c+b*d", "a*c+b*c", 1)),
        (&gram, GRAM.replace("(a+c)^2+(b+d)^2", "(a+d)^2+(b+c)^2")),
        (&gram, GRAM.replace("c^2+d^2=1", "c^2+d^2=2")),
        (&gram, GRAM.replace(")^2=1", ")^2=5")),
        (&gram, GRAM.replace("maximum", "a>2; maximum")),
        (&triangle, TRIANGLE.replace("c-e,d-f", "c-e,c-f")),
        (&triangle, TRIANGLE.replace("c-e,d-f", "c-e,d-e")),
        (&triangle, TRIANGLE.replace("/4", "/0")),
        (&triangle, TRIANGLE.replace("/4", "/a")),
        (&triangle, TRIANGLE.replace("/4", "/4+1")),
        (&triangle, TRIANGLE.replace("real", "positive")),
    ] {
        assert_ne!(c.problem, problem);
        let mut changed = c.clone();
        changed.problem = problem.clone();
        assert!(!changed.verify(), "{problem}");
    }
    // Two other sides of the same triangle.
    assert_eq!(
        value(&TRIANGLE.replace("c-e,d-f", "c-a,d-b")),
        value(TRIANGLE)
    );
}
