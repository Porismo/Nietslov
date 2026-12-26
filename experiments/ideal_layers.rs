//! Grow downsets one point at a time without slicing, then compare
//! every size in four dimensions against the public count and replay.
use crate::{
    goal::{Answer, Resources},
    manifest::Manifest,
    Result,
};
use serde_json::{json, Value};
use std::collections::BTreeSet;

type Site = [u8; 4];
type Family = BTreeSet<BTreeSet<Site>>;
fn grow(d: usize, old: Family) -> Family {
    let mut next = Family::new();
    for a in old {
        for &u in a.iter().chain(std::iter::once(&[0; 4])) {
            for j in 0..d {
                let mut v = u;
                if !a.is_empty() {
                    v[j] += 1;
                }
                if !a.contains(&v)
                    && (0..d).all(|i| {
                        let mut w = v;
                        if w[i] == 0 {
                            return true;
                        }
                        w[i] -= 1;
                        a.contains(&w)
                    })
                {
                    let mut b = a.clone();
                    b.insert(v);
                    next.insert(b);
                }
            }
        }
    }
    next
}
/// A downset as heights over the other axes, which never rise.
fn heights(d: usize, size: usize) -> Value {
    let top = size.max(1);
    let axes = &["a", "b", "c"][..d - 1];
    let mut rules = vec![];
    for x in axes.iter().filter(|_| top > 1) {
        let next: Vec<_> = (axes.iter())
            .map(|y| {
                if x == y {
                    format!("{y}+1")
                } else {
                    y.to_string()
                }
            })
            .collect();
        let domains: serde_json::Map<String, Value> =
            axes.iter().map(|y| (y.to_string(), json!("I"))).collect();
        rules.push(json!({"forall":domains,"where":format!("{x}<{top}"),
            "require":format!("h({})>=h({})",axes.join(","),next.join(","))}));
    }
    let (from, sum) = if d == 1 {
        (json!("1..1"), "h(1)".into())
    } else {
        let over: Vec<_> = axes.iter().map(|x| format!("{x} in I")).collect();
        let sum = format!("sum({}: h({}))", over.join(", "), axes.join(","));
        (json!(vec!["I"; d - 1]), sum)
    };
    rules.push(json!(format!("{sum}={size}")));
    json!({"version":1,"given":{"I":format!("1..{top}")},
        "unknowns":{"h":{"type":"function","from":from,"to":format!("0..{size}")}},
        "constraints":rules,"goal":{"count":"h"}})
}

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    for d in 1..=4 {
        let mut sets = Family::from([BTreeSet::new()]);
        for size in 0..=7 {
            if size > 0 {
                sets = grow(d, sets);
            }
            let count = sets.len();
            let input = Manifest::from_value(&heights(d, size))?;
            let limits = Resources::with_work(1_000_000);
            let r = input.discover_with_resources(limits)?;
            let mut proof = r.certificate().ok_or("missing ideal count")?;
            if !matches!(&proof.proof.answer,Answer::Count{count:v} if v==&count.to_string())
                || !proof.verify_against(&input, Some(limits))?
            {
                return Err("growth and slices disagree".into());
            }
            cases.push(json!({"direct":count,"proof":proof,"work":r.result.work}));
            proof.proof.answer = Answer::Count {
                count: (count + 1).to_string(),
            };
            if proof.verify_against(&input, Some(limits))? {
                return Err("altered count accepted".into());
            }
        }
    }
    Ok(json!({"cases":cases}))
}
