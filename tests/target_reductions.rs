use nietslov::{
    api, execute,
    goal::{discover, discover_direct, Answer, Certificate, Resources, DEFAULT_BUDGET},
    grid, lean, Int, Nat, Session,
};
use serde_json::json;

#[path = "common/worked.rs"]
mod worked;

const SCALED: &str = "Model real x,y; x^2+4*y^2=25; x*y=6; x>0; find x^3+8*y^3";
const CHAIN: &str = "Model real x,y; x*y>=2; x*y<=2; x+y>=3; x+y<=3; find x^3+y^3";
const SIGN: &str = "Model real x,y; x^2+y^2=25; x*y=-12; x>0; find x^3-y^3";
const LINES: &str = "Model real x,y,z; 2*x+y=6; x>=1; y>=4; x*z+y=7; find z";

fn proved(problem: &str, expected: &str) -> Certificate {
    assert!(discover_direct(problem, DEFAULT_BUDGET)
        .certificate
        .is_none());
    let d = discover(problem, DEFAULT_BUDGET);
    let c = d.certificate.unwrap();
    assert_eq!(c.problem, problem);
    assert!(matches!(&c.answer,Answer::Determined{value,..} if value==expected));
    assert!(c.verify());
    assert!(c
        .verify_with_resources(Resources::with_work(d.work))
        .unwrap());
    assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
    c
}

#[test]
fn inferred_coordinates_and_original_witnesses() {
    let c = proved(SCALED, "91");
    let result = execute(&worked::request("cubes-from-a-product")).unwrap();
    assert_eq!(json!(c), result["certificate"]);
    proved(CHAIN, "9");
    proved(LINES, "3");
    proved(SIGN, "91");
    proved(
        "Model real r,s; s^2+r^2=25; 12=r*s; 0>=r; find s^3+r^3",
        "-91",
    );
    // Equation order can exhaust the original search before this fallback.
    let reversed = "Model real r,s; 12=r*s; s^2+r^2=25; 0>=r; find s^3+r^3";
    let d = discover(reversed, DEFAULT_BUDGET);
    assert!(d.work <= DEFAULT_BUDGET);
    if d.certificate.is_none() {
        assert_eq!(d.reason.as_deref(), Some("budget exhausted"));
    }
    let c = discover(reversed, 2 * DEFAULT_BUDGET).certificate.unwrap();
    assert!(c.verify());
    assert!(matches!(&c.answer,Answer::Determined{value,..} if value=="-91"));
    proved("Model real x,y; x^2+y^2=25; x*y=12; x>0; find x+y", "7");
}

#[test]
fn replay_rejects_weaker_assumptions_and_changed_conclusions() {
    let c = proved(SCALED, "91");
    let reject = |mut c: Certificate, edit: fn(&mut Certificate)| {
        edit(&mut c);
        assert!(!c.verify());
        assert!(c.lean_source().is_err());
    };
    reject(c.clone(), |c| c.problem = c.problem.replace("x>0", "x!=0"));
    reject(c.clone(), |c| c.projection = None);
    reject(c.clone(), |c| {
        if let Answer::Determined { example, .. } = &mut c.answer {
            example.insert("x".into(), "0".into());
        }
    });
    reject(c, |c| {
        if let Answer::Determined { value, .. } = &mut c.answer {
            *value = "0".into();
        }
    });
}

#[test]
fn two_points_show_that_a_value_is_open_and_none_proves_that_it_is_fixed() {
    let spec = api::specification("construct").unwrap();
    let result = execute(&spec["counterexample_example"]).unwrap();
    assert_eq!(result["status"], "unknown");
    let pair = &result["counterexample"];
    assert_ne!(pair["values"][0], pair["values"][1]);
    for (i, p) in pair["points"].as_array().unwrap().iter().enumerate() {
        let [x, y] = ["x", "y"].map(|v| p[v].as_str().unwrap().parse::<i32>().unwrap());
        assert!(x * x + y * y == 25 && x * y == 12 && x + y >= -7);
        assert_eq!(pair["values"][i], (x.pow(3) + y.pow(3)).to_string());
    }
    for p in [
        "Model real x,y; x^2+y^2=25; x*y=0; x>=0; find x^3+y^3",
        "Model real x,y; x^2+y^2=25; x*y=12; x>-5; find x^3+y^3",
        "Model real x,y; x^2+y^2=25; x*y=12; x>5; find x^3+y^3",
        "Model real x,y; x^2+y^2=25; x*y=12; x!=0; find x^3+y^3",
        "Model real x,y; x^2+y^2=25; x*y=12; x+y>=0; find x-y",
        "Model real x,y; x>100; y>100; find x*y",
    ] {
        assert!(discover(p, DEFAULT_BUDGET).certificate.is_none(), "{p}");
    }
    for b in [0, 1, 100, 6200, 6350, 7000, 16000] {
        let d = discover(SCALED, b);
        assert!(d.work <= b);
        if let Some(c) = d.certificate {
            assert!(c.verify())
        }
    }
}

#[test]
#[ignore = "requires Lean 4.37.1"]
fn lean_proves_the_original_request_with_every_local_step() {
    for p in [
        SCALED,
        CHAIN,
        SIGN,
        LINES,
        "Model real x,y; x^2+y^2=25; x*y=12; x>0; find x+y",
    ] {
        let c = discover(p, DEFAULT_BUDGET).certificate.unwrap();
        assert!(lean::verify_goal(&c).unwrap());
    }
}

#[test]
fn conditioned_extrema_match_enumeration_with_reordered_and_skipped_bits() {
    let order = vec![
        (0, 1u32.into()),
        (1, 2u32.into()),
        (0, 4u32.into()),
        (0, 2u32.into()),
        (1, 1u32.into()),
    ];
    for expr in [
        json!(["-", "x0", "x1"]),
        json!(0),
        json!(-1),
        json!(["-", 3, ["*", "x0", "x1"]]),
    ] {
        let g = grid::index(
            &[5u32.into(), 3u32.into()],
            &expr,
            Some(order.clone()),
            None,
            false,
        )
        .unwrap()
        .graph
        .unwrap();
        let points = (0..32u32)
            .map(Nat::from)
            .take_while(|i| i < g.count())
            .map(|i| g.point(&i).unwrap())
            .collect::<Vec<_>>();
        for a in -1..=8i32 {
            for b in -1..=4i32 {
                let fixed = [a, b].map(|i| (i >= 0).then(|| Nat::from(i as u32)));
                let members = points
                    .iter()
                    .filter(|x| {
                        fixed
                            .iter()
                            .zip(*x)
                            .all(|(f, v)| f.as_ref().is_none_or(|k| k == v))
                    })
                    .collect::<Vec<_>>();
                for weights in [[1, -2], [-3, 1], [0, 0], [0, 1], [1, 1]] {
                    let weights = weights.map(Int::from);
                    let value = |x: &Vec<Nat>| {
                        &weights[0] * Int::from(x[0].clone())
                            + &weights[1] * Int::from(x[1].clone())
                    };
                    let f = g.project(&fixed, &weights).unwrap();
                    assert_eq!(f.count, Nat::from(members.len()));
                    let values = members.iter().map(|x| value(x)).collect::<Vec<_>>();
                    for (end, expected) in [
                        (f.minimum, values.iter().min()),
                        (f.maximum, values.iter().max()),
                    ] {
                        assert_eq!(end.as_ref().map(|e| &e.value), expected);
                        if let Some(e) = end {
                            assert!(members.contains(&&e.point));
                            assert_eq!(e.value, value(&e.point));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn an_imported_sparse_order_handles_wide_values_and_missing_bits() {
    let high = Nat::from(1u8) << 160usize;
    let g = grid::Graph::restore(
        2,
        vec![(0, high.clone())],
        vec![(1, 0, 0, 0u32.into()), (1, 1, 1, 1u32.into())],
        1,
        2u32.into(),
    )
    .unwrap();
    let weights = [Int::from(-3), Int::from(2)];
    let f = g.project(&[None, None], &weights).unwrap();
    assert_eq!(f.minimum.unwrap().value, Int::from(high) * -3);
    assert_eq!(f.maximum.unwrap().value, Int::from(0));
    assert_eq!(
        g.project(&[Some(1u32.into()), None], &weights)
            .unwrap()
            .count,
        Nat::from(0u8)
    );
    assert!(g.project(&[], &weights).is_err());
    assert!(g.project(&[None, None], &[]).is_err());
}

#[test]
fn project_uses_the_prepared_session_and_mixes_with_rank_queries() {
    let mut s = Session::default();
    s.execute(&json!({"operation":"index","bounds":[3,5],"expr":["-","x1",["*",2,"x0"]]}))
        .unwrap();
    let q = json!({"operation":"access","graph":"current","queries":[{"point":[3,0]},{"project":{"fixed":[2,null],"weights":[2,-1]}},{"project":{"fixed":[3,null],"weights":[0,1]}}]});
    let answer = s.execute(&q).unwrap();
    assert_eq!(
        answer,
        json!([null,{"count":2,"minimum":{"value":-1,"point":[2,5]},"maximum":{"value":0,"point":[2,4]}},{"count":0,"minimum":null,"maximum":null}])
    );
    for bad in [
        json!({"fixed":[null],"weights":[1,1]}),
        json!({"fixed":[0,1],"weights":[1,1],"extra":1}),
        json!({"fixed":[-1,1],"weights":[1,1]}),
    ] {
        assert!(s
            .execute(&json!({"operation":"access","graph":"current","project":bad}))
            .is_err());
    }
    assert_eq!(s.execute(&q).unwrap(), answer);
}
