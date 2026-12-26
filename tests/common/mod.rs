//! What every best value has to stand: its replay, and a refusal of each copy
//! of the certificate with one number changed.
use nietslov::{
    execute,
    goal::{
        discover_with_resources, Answer, BoundProof, Certificate, Resources, Rules, DEFAULT_BUDGET,
    },
};
use serde_json::{json, Value};

/// Every copy of a value with one text changed.
pub fn altered(v: &Value, change: &dyn Fn(&str) -> Option<String>) -> Vec<Value> {
    let inside = |(at, x): (Value, &Value)| {
        let own = altered(x, change).into_iter();
        own.map(|x| {
            let mut out = v.clone();
            match &at {
                Value::String(k) => out[k.as_str()] = x,
                k => out[k.as_u64().unwrap() as usize] = x,
            }
            out
        })
        .collect::<Vec<_>>()
    };
    match v {
        Value::String(s) => change(s).map(Value::String).into_iter().collect(),
        Value::Array(list) => (0u64..)
            .map(Value::from)
            .zip(list)
            .flat_map(inside)
            .collect(),
        Value::Object(map) => (map.iter())
            .map(|(k, x)| (Value::from(k.as_str()), x))
            .flat_map(inside)
            .collect(),
        _ => vec![],
    }
}

pub fn verifies(c: &Value) -> bool {
    serde_json::from_value::<Certificate>(c.clone()).is_ok_and(|c| c.verify())
}

/// The best value, after its replay and that of every altered copy.
#[allow(dead_code)]
pub fn sound(problem: &str) -> (String, BoundProof) {
    sound_without(Rules::NONE, problem)
}

/// The same from a search that may not use some rules.
pub fn sound_without(without: Rules, problem: &str) -> (String, BoundProof) {
    let search = |work| {
        let limits = Resources {
            without,
            ..Resources::with_work(work)
        };
        discover_with_resources(problem, limits)
    };
    let d = search(DEFAULT_BUDGET);
    let c = d.certificate.unwrap_or_else(|| panic!("{problem}"));
    assert_eq!(c.problem, problem);
    let left = Resources::with_work(d.work);
    assert!(c.verify_with_resources(left).unwrap(), "{problem}");
    assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
    assert!(search(1).certificate.is_none());
    let request = json!({"operation":"verify","certificate":c,"budget":0});
    assert!(execute(&request).is_err());
    let own = serde_json::to_value(&c).unwrap();
    let change = |s: &str| match s.parse::<i64>() {
        Ok(n) => Some((n + 1).to_string()),
        Err(_) => s.contains('/').then(|| format!("-{s}").replace("--", "")),
    };
    for bad in altered(&own["answer"], &change) {
        let mut own = own.clone();
        own["answer"] = bad;
        assert!(!verifies(&own), "{problem}: {}", own["answer"]);
    }
    let Answer::Bound { value, proof, .. } = c.answer else {
        panic!("{problem}: {:?}", c.answer)
    };
    (value, proof)
}
