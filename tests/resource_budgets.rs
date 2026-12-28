use nietslov::{
    api, execute,
    goal::{discover, discover_with_resources, Answer, Resources},
};
use serde_json::json;

#[path = "common/worked.rs"]
mod worked;

#[test]
fn caller_controls_replay_and_unknown_is_distinct_from_invalid() {
    let spec = api::specification("construct").unwrap();
    let mut request = spec["resource_example"].clone();
    let d = execute(&request).unwrap();
    // Far below the 12^4 choices.
    let work = d["work"].as_u64().unwrap();
    assert!((1..1000).contains(&work));
    assert_eq!(d["answer"]["value"], "20735");
    let mut check = json!({"operation":"verify","certificate":d["certificate"],"budget":d["work"]});
    assert_eq!(execute(&check).unwrap()["valid"], true);
    check["budget"] = json!({"work":work - 1});
    assert_eq!(execute(&check).unwrap_err(), "budget exhausted");
    check["budget"] = request["budget"].clone();
    check["certificate"]["answer"]["value"] = json!("0");
    assert_eq!(execute(&check).unwrap()["valid"], false);
    request["strategy"] = json!("direct");
    assert_eq!(execute(&request).unwrap()["certificate"], d["certificate"]);
    request["budget"] = d["work"].clone();
    let legacy = execute(&request).unwrap();
    assert_eq!(legacy["certificate"], d["certificate"]);
    assert!(legacy.get("resources").is_none());
    for bad in [
        json!({"workers":0}),
        json!({"work":-1}),
        json!({"table_bytes":1.5}),
        json!({"workk":1}),
    ] {
        request["budget"] = bad;
        assert!(execute(&request).is_err());
    }
    let mut other = api::specification("verify").unwrap()["example"].clone();
    other["budget"] = json!(100);
    assert!(execute(&other).is_err());
}

#[test]
fn retained_storage_is_shared_within_each_box_and_reusable_across_boxes() {
    // A descent has to keep the solutions it has seen. The growing search
    // and the search over finite lists only remember what they could find
    // again.
    for (name, needed) in [
        ("markov-triples", true),
        ("four-right-triangles-in-a-ring", false),
        ("square-from-three-weighted-squares", false),
        ("largest-base-twelve-number", false),
        ("five-of-twelve", false),
        ("magic-squares-from-a-draw", false),
    ] {
        let q = &*worked::question(name);
        let mut limits = Resources::with_work(25000);
        let full = discover_with_resources(q, limits);
        let bytes = full.resources.unwrap().peak_table_bytes;
        let c = full.certificate.unwrap();
        limits.table_bytes = bytes;
        assert!(c.verify_with_resources(limits).unwrap());
        assert_eq!(
            discover_with_resources(q, limits)
                .certificate
                .unwrap()
                .answer,
            c.answer
        );
        if !needed {
            limits.table_bytes = 0;
            let bare = discover_with_resources(q, limits);
            assert_eq!(bare.resources.unwrap().peak_table_bytes, 0);
            assert_eq!(bare.certificate.unwrap().answer, c.answer, "{name}");
            assert!(c.verify_with_resources(limits).unwrap());
            continue;
        }
        assert!(bytes > 0);
        limits.table_bytes -= 1;
        let short = discover_with_resources(q, limits);
        assert!(short.certificate.is_none(), "{name}");
        assert_eq!(
            short.reason.as_deref(),
            Some("table budget exhausted"),
            "{name}"
        );
        let usage = short.resources.unwrap();
        assert!(usage.peak_table_bytes <= limits.table_bytes);
        assert_eq!(usage.required_table_bytes, Some(bytes));
        assert_eq!(
            c.verify_with_resources(limits).unwrap_err(),
            "table budget exhausted",
            "{name}"
        );
    }
}

#[test]
fn the_example_keeps_unequal_lower_bounds_at_every_table_size() {
    let cube = |x: u64| x.pow(3);
    for (least, expected) in [(2, 6), (6, 9)] {
        let q = format!(
            "Model natural a,b,c,d; a>{}; b>0; c>0; a^3+b^3+c^3=d^3; minimum d",
            least - 1
        );
        // Independent enumeration of the least sum of three positive cubes
        // that is a cube, with the first coordinate at least `least`.
        let control = (1..30u64).find(|&d| {
            (least..d)
                .any(|a| (1..d).any(|b| (1..d).any(|c| cube(a) + cube(b) + cube(c) == cube(d))))
        });
        assert_eq!(control, Some(expected));
        let mut found = vec![];
        for table_bytes in [32 * 1024 * 1024, 0] {
            let limits = Resources {
                table_bytes,
                ..Resources::with_work(16384)
            };
            let proof = discover_with_resources(&q, limits).certificate.unwrap();
            assert!(proof.verify_with_resources(limits).unwrap());
            let Answer::Extremum { example, value, .. } = &proof.answer else {
                panic!()
            };
            assert_eq!(value, &expected.to_string());
            let [a, b, c, d] = ["a", "b", "c", "d"].map(|k| example[k].parse::<u64>().unwrap());
            assert!(a >= least && b > 0 && c > 0);
            assert_eq!((cube(a) + cube(b) + cube(c), d), (cube(d), expected));
            found.push(proof.answer.clone());
        }
        // The same first example whether or not parts are remembered.
        assert_eq!(found[0], found[1]);
    }
}

#[test]
fn unknowns_that_nothing_reads_cost_one_visit_each() {
    let names = (0..100)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let q = format!("Space {names} in 0..1; maximum (100+x0)^32");
    let d = discover_with_resources(&q, Resources::default());
    assert!(d.work < 200);
    let value = nietslov::Nat::from(101u8).pow(32).to_string();
    assert_eq!(d.certificate.unwrap().answer, Answer::Value { value });
}

#[test]
fn lean_export_accepts_native_limits() {
    let q = &*worked::question("magic-squares-from-a-draw");
    let c = discover(q, 16384).certificate.unwrap();
    let mut lean = json!({"operation":"lean_source","certificate":c,"budget":{"work":0}});
    assert_eq!(execute(&lean).unwrap_err(), "budget exhausted");
    lean["budget"] = json!({"workers":2});
    assert!(execute(&lean)
        .unwrap()
        .as_str()
        .unwrap()
        .contains("certified"));
}

#[test]
fn workers_share_one_counter_even_at_the_last_unit() {
    let q = &*worked::question("magic-squares-from-a-draw");
    let d = discover(q, 16384);
    for workers in [1, 2, 32] {
        let mut limits = Resources {
            workers: std::num::NonZeroUsize::new(workers),
            ..Resources::with_work(d.work)
        };
        let exact = discover_with_resources(q, limits);
        assert_eq!(exact.work, d.work);
        assert!(exact.resources.unwrap().workers_used <= workers);
        assert_eq!(
            exact.certificate.unwrap().answer,
            d.certificate.as_ref().unwrap().answer
        );
        limits.work -= 1;
        let short = discover_with_resources(q, limits);
        assert!(short.certificate.is_none());
        assert_eq!(short.work, limits.work);
    }
}

#[test]
fn the_reported_work_finds_the_answer_again() {
    // Other methods come before each of these proofs and take their share.
    for (q, proof) in [
        (
            "Model positive a,b,c,d,e; a*b*c*d*e=1; minimum a+b+c+d+e",
            json!("powers"),
        ),
        (
            "Model positive p,q,r,s,a,b,c,d; p*(b+c+d)=a; q*(a+c+d)=b; r*(a+b+d)=c; s*(a+b+c)=d; minimum p+q+r+s",
            json!("split"),
        ),
        (
            "Model real a,b,c,d,e,f; a^2+b^2+c^2+d^2+e^2+f^2=6; maximum (a*b*c*d*e*f)^2",
            json!("inner"),
        ),
        (
            "Model nonnegative a,b,c,d,e,f,g,h; a+b+c+d+e+f+g+h=8; maximum a*b*c*d*e*f*g*h",
            json!("levels"),
        ),
    ] {
        let d = discover(q, 16_384);
        let c = d.certificate.unwrap_or_else(|| panic!("{q}"));
        let own = &serde_json::to_value(&c.answer).unwrap()["proof"];
        assert!(*own == proof || own.get(proof.as_str().unwrap()).is_some(), "{q}: {own}");
        let again = discover(q, d.work).certificate;
        assert_eq!(again.unwrap_or_else(|| panic!("{q}")).answer, c.answer);
    }
}
