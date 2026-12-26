use nietslov::{
    execute,
    goal::{discover_with_resources as solve, Answer, Resources},
};
use serde_json::json;

#[path = "common/worked.rs"]
mod worked;

#[test]
fn permutations_and_reversed_equalities_preserve_the_minimum() {
    let limits = Resources {
        table_bytes: 65536,
        ..Resources::with_work(350000)
    };
    for axes in ["x,y,z,t", "t,z,y,x", "z,t,x,y", "y,t,z,x"] {
        for eq in [
            "16*x^4+26*y^4+31*z^4=t^4",
            "t^4=31*z^4+16*x^4+26*y^4",
            "26*y^4+(31*z^4+16*x^4)=t^4",
        ] {
            let q = format!("Model natural {axes}; x>0; y>0; z>0; {eq}; minimum t");
            let r = solve(&q, limits);
            let c = r.certificate.unwrap();
            assert!(matches!(&c.answer, Answer::Extremum{value,..} if value=="58"));
            assert!(c.verify_with_resources(limits).unwrap());
        }
    }
}

#[test]
fn interruption_and_valid_but_nonminimal_scaling_cannot_certify() {
    let mut request = worked::request("fourth-power-from-three-weighted-ones");
    request["budget"] = json!({"work": 350000, "table_bytes": 65536});
    let r = execute(&request).unwrap();
    let mut proof =
        json!({"operation":"verify","certificate":r["certificate"],"budget":request["budget"]});
    assert_eq!(execute(&proof).unwrap()["valid"], true);
    let mut short = proof.clone();
    short["budget"]["work"] = json!(1);
    assert_eq!(execute(&short).unwrap_err(), "budget exhausted");
    // The growing search keeps no table here, so only work limits it.
    short = proof.clone();
    short["budget"]["table_bytes"] = json!(0);
    assert_eq!(execute(&short).unwrap()["valid"], true);
    let a = &mut proof["certificate"]["answer"];
    a["value"] = json!("116");
    for v in a["example"].as_object_mut().unwrap().values_mut() {
        *v = json!((v.as_str().unwrap().parse::<i128>().unwrap() * 2).to_string());
    }
    assert_eq!(execute(&proof).unwrap()["valid"], false);
}

#[test]
fn scaling_and_permutation_require_matching_domains() {
    // The minimum can be divisible by the prime when dividing it would
    // break a lower bound. Zero can also be the minimum on natural axes.
    let limits = Resources::with_work(500000);
    for (guards, target) in [("", "0"), ("x>=25; y>=15; z>=25; t>=55; ", "55")] {
        let q = format!("Model natural x,y,z,t; {guards}16*x^4+11*y^4+6*z^4=t^4; minimum t");
        let c = solve(&q, limits).certificate.unwrap();
        // No sum of these fourth powers is below zero, over the reals either.
        let same = match &c.answer {
            Answer::Bound { value, .. } => target == "0" && value == target,
            Answer::Extremum { value, .. } => target != "0" && value == target,
            _ => false,
        };
        assert!(same, "{q}");
        assert!(c.verify_with_resources(limits).unwrap());
    }
}
