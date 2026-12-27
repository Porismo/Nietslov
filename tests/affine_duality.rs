use nietslov::goal::{
    discover, discover_with_resources, Answer, Certificate, Resources, Rule, Rules, DEFAULT_BUDGET,
};
use serde_json::json;

#[path = "common/worked.rs"]
mod worked;

fn grid() -> String {
    worked::question("least-mean-square-of-a-number")
}

#[test]
fn attainment_and_dual_both_bind_the_original_problem() {
    let q = grid();
    let r = discover(&q, DEFAULT_BUDGET);
    let c = r.certificate.unwrap();
    assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == "41/2"));
    assert!(c
        .verify_with_resources(Resources::with_work(r.work))
        .unwrap());
    assert!(c.lean_source().is_ok());
    let squares = "/answer/proof/squares/squares";
    let first = json!(c).pointer(squares).unwrap()[0].clone();
    for (field, v) in [
        ("/answer/value".to_string(), json!("21")),
        ("/answer/example/e".to_string(), json!("0")),
        (format!("{squares}/0/gram"), json!([["0"]])),
        (format!("{squares}/0/rows"), json!([usize::MAX])),
        (format!("{squares}/1"), first),
        (format!("{squares}/1/gram"), json!([["5"]])),
        ("/problem".to_string(), json!(q.replace("121*l", "0*l"))),
        (
            "/problem".to_string(),
            json!(q.replace("minimum", "maximum")),
        ),
        ("/depth".to_string(), json!(1)),
    ] {
        let mut bad = json!(c);
        *bad.pointer_mut(&field).unwrap() = v;
        let bad: Certificate = serde_json::from_value(bad).unwrap();
        assert!(!bad.verify(), "{field}");
    }
}

#[test]
fn exhaustion_never_certifies_an_exclusion() {
    let q = grid();
    // A short run may find the value, but never another one.
    for work in [0, 1, 20, 200] {
        let short = discover(&q, work);
        assert!(short.work <= work);
        assert!(work > 0 || short.certificate.is_none() && short.partial.is_none());
        if let Some(c) = short.certificate {
            assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == "41/2"));
            assert!(c.verify());
        }
        if let Some(b) = short.partial {
            assert!(b.verify(DEFAULT_BUDGET).unwrap());
        }
    }
    let c = discover(&q, DEFAULT_BUDGET).certificate.unwrap();
    assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
}

#[test]
fn free_variables_slacks_duplicate_rows_and_signed_costs() {
    for s in ["x>=-4; 2*x<=u; u=1; u=1", "1=u; u>=x*2; -4<=x; u=1"] {
        let p=format!("Model real x; nonnegative a,b,c,d,e,f,g,h,z,j,k,l; let u=a+b+c+d+e+f+g+h+z+j+k+l; {s}; ");
        for (task, expected) in [
            ("minimum 3*x+2", "-10"),
            ("maximum 3*x+2", "7/2"),
            ("minimum 2-x", "3/2"),
            ("find 7*u+1", "8"),
        ] {
            for without in [Rules::NONE.with(Rule::Rows), Rules::NONE] {
                let limits = Resources::default();
                let r =
                    discover_with_resources(&format!("{p}{task}"), Resources { without, ..limits });
                let mut c = r
                    .certificate
                    .unwrap_or_else(|| panic!("{task} {:?}", r.reason));
                assert!(c.verify());
                let (Answer::Extremum { value, .. }
                | Answer::Bound { value, .. }
                | Answer::Determined { value, .. }) = &mut c.answer
                else {
                    panic!()
                };
                assert_eq!(value, expected);
                *value = "0".into();
                assert!(!c.verify());
            }
        }
    }
}

#[test]
fn relaxation_and_a_single_witness_are_insufficient() {
    let p = "Model nonnegative a,b,c,d,e,f,g,h,z,j,k,l; a+b+c+d+e+f+g+h+z+j+k=1; ";
    for task in [
        "find a",
        "find l",
        "maximum l",
        "l>0; minimum l",
        "a<1; maximum a",
        "a=1; a=0; minimum b",
        "a!=0; minimum a",
    ] {
        let r = discover(&format!("{p}{task}"), DEFAULT_BUDGET);
        assert!(r.certificate.is_none(), "{task} {:?}", r.certificate);
    }
    // A product is not affine, so this needs a proof of another kind.
    let c = discover(&format!("{p}a*b=0; maximum a"), DEFAULT_BUDGET);
    let mut c = c.certificate.unwrap();
    assert!(c.verify());
    assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == "1"));
    c.problem = c.problem.replace("k=1", "k=2");
    assert!(!c.verify());
}

#[test]
fn equality_forced_only_by_opposing_inequalities() {
    let q="Model real a,b,c,d,e,f,g,h,z,j,k,l; let y=a-b+c-d+e-f+g-h+z-j+k-l; 3*y<=4; 4<=3*y; find 1-2*y";
    let r = discover(q, DEFAULT_BUDGET);
    let c = r.certificate.unwrap();
    assert!(matches!(&c.answer,Answer::Determined{value,..} if value=="-5/3"));
    assert!(c.verify());
    assert!(discover(&q.replace("4<=", "3<="), DEFAULT_BUDGET)
        .certificate
        .is_none());
}
