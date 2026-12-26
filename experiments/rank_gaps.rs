//! Generate all permutations, then compare the rank of each entry
//! in each extracted subsequence with the declared ordering.
use crate::{
    goal::{Answer, Resources},
    manifest::Manifest,
    Result,
};
use serde_json::{json, Value};
fn direct(a: &mut [i32], i: usize, p: &[i32]) -> usize {
    if i < a.len() {
        let mut total = 0;
        for j in i..a.len() {
            a.swap(i, j);
            total += direct(a, i + 1, p);
            a.swap(i, j);
        }
        return total;
    }
    for mask in 1usize..1 << a.len() {
        if mask.count_ones() as usize != p.len() {
            continue;
        }
        let word = a
            .iter()
            .enumerate()
            .filter_map(|(i, &x)| (mask & (1 << i) != 0).then_some(x))
            .collect::<Vec<_>>();
        let rank = |v: &[i32], x: i32| v.iter().filter(|&&y| y < x).count();
        if word
            .iter()
            .zip(p)
            .all(|(&x, &y)| rank(&word, x) == rank(p, y))
        {
            return 0;
        }
    }
    1
}
/// At any positions a < b < ... the values break the order of the pattern.
fn avoiding(n: i32, p: &[i32]) -> Value {
    let names = &["a", "b", "c", "d", "e", "f"][..p.len()];
    let mut by_rank: Vec<usize> = (0..p.len()).collect();
    by_rank.sort_by_key(|&i| p[i]);
    let broken: Vec<_> = (by_rank.windows(2))
        .map(|w| format!("p({})>p({})", names[w[0]], names[w[1]]))
        .collect();
    let rising: Vec<_> = names.windows(2).map(|w| w.join("<")).collect();
    let domains: serde_json::Map<String, Value> =
        names.iter().map(|x| (x.to_string(), json!("I"))).collect();
    let mut rules = vec![];
    if p.len() <= n as usize {
        rules.push(
            json!({"forall":domains,"where":rising.join(" & "),"require":broken.join(" | ")}),
        );
    }
    json!({"version":1,"given":{"I":format!("1..{n}")},
        "unknowns":{"p":{"type":"function","from":"I","to":"I","sampling":"draw"}},
        "constraints":rules,"goal":{"count":"p"}})
}

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    for p in [
        &[3, 2, 1][..],
        &[0, 1, 4, 3, 7],
        &[10, 7, 2, 6, -3, -5],
        &[1, 3, 0, 2],
    ] {
        for n in 5..=7 {
            let count = direct(&mut (0..n).collect::<Vec<_>>(), 0, p);
            let input = Manifest::from_value(&avoiding(n, p))?;
            let limits = Resources::with_work(10_000_000);
            let r = input.discover_with_resources(limits)?;
            let mut proof = r.certificate().ok_or("missing order count")?;
            if !matches!(&proof.proof.answer,Answer::Count{count:v} if v==&count.to_string())
                || !proof.verify_against(&input, Some(limits))?
            {
                return Err("disagreement with exhaustive order count".into());
            }
            cases.push(json!({"direct":count,"proof":proof,"work":r.result.work}));
            proof.proof.answer = Answer::Count {
                count: (count + 1).to_string(),
            };
            if proof.verify_against(&input, Some(limits))? {
                return Err("altered order count accepted".into());
            }
        }
    }
    Ok(json!({"cases":cases}))
}
