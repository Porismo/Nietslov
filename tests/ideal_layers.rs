//! Stacks of a given size: heights that do not rise along any axis.
use nietslov::goal::{Answer, Resources};
use serde_json::{json, Value};
mod replay;
use replay::{check, declaration};

/// `n` points in `d` dimensions, each with everything below it.
fn ideals(d: usize, n: usize) -> Value {
    if d == 1 {
        return json!({"unknowns":{"h":format!("0..{n}")},"constraints":[format!("h={n}")],"goal":{"count":"h"}});
    }
    let axes = &["a", "b", "c"][..d - 1];
    let domains: serde_json::Map<String, Value> =
        axes.iter().map(|x| (x.to_string(), json!("I"))).collect();
    let mut rules: Vec<Value> = (axes.iter())
        .map(|x| {
            let next: Vec<String> = (axes.iter())
                .map(|y| {
                    if x == y {
                        format!("{y}+1")
                    } else {
                        y.to_string()
                    }
                })
                .collect();
            json!({"forall":domains,"where":format!("{x}<{n}"),
                "require":format!("h({})>=h({})",axes.join(","),next.join(","))})
        })
        .collect();
    let over: Vec<String> = axes.iter().map(|x| format!("{x} in I")).collect();
    rules.push(json!(format!(
        "sum({}: h({}))={n}",
        over.join(", "),
        axes.join(",")
    )));
    json!({"given":{"I":format!("1..{n}")},
        "unknowns":{"h":{"type":"function","from":vec!["I";d-1],"to":format!("0..{n}")}},
        "constraints":rules,"goal":{"count":"h"}})
}
#[test]
fn empty_through_transposed_floors() {
    for d in 1..=4 {
        check(ideals(d, 2), &d.to_string());
    }
    check(ideals(2, 15), "176");
    check(ideals(3, 7), "86");
    check(ideals(4, 5), "59");
}
#[test]
fn larger_stacks_need_a_larger_budget() {
    let d = declaration(ideals(3, 10));
    let r = d
        .discover_with_resources(Resources::with_work(100))
        .unwrap();
    assert!(r.certificate().is_none());
    let r = d
        .discover_with_resources(Resources::with_work(20_000_000))
        .unwrap();
    let c = r.certificate().unwrap();
    assert_eq!(
        c.proof.answer,
        Answer::Count {
            count: "500".into()
        }
    );
}
