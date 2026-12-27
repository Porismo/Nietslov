//! Orders without a pattern: no positions a < b < ... whose values are
//! ordered like the pattern.
use nietslov::goal::Resources;
use serde_json::{json, Value};
mod replay;
use replay::{check, declaration};

fn avoid(n: usize, patterns: &[&[i64]]) -> Value {
    let rules: Vec<Value> = (patterns.iter())
        .filter(|p| p.len() <= n)
        .map(|p| {
            let names = &["a", "b", "c", "d", "e", "f"][..p.len()];
            // Somewhere the values step down where the pattern steps up.
            let mut by_rank: Vec<usize> = (0..p.len()).collect();
            by_rank.sort_by_key(|&i| p[i]);
            let broken: Vec<String> = (by_rank.windows(2))
                .map(|w| format!("p({})>p({})", names[w[0]], names[w[1]]))
                .collect();
            let rising: Vec<String> = (names.windows(2))
                .map(|w| format!("{}<{}", w[0], w[1]))
                .collect();
            let domains: serde_json::Map<String, Value> =
                names.iter().map(|x| (x.to_string(), json!("I"))).collect();
            json!({"forall":domains,"where":rising.join(" & "),"require":broken.join(" | ")})
        })
        .collect();
    json!({"given":{"I":format!("1..{n}")},
        "unknowns":{"p":{"type":"function","from":"I","to":"I","sampling":"draw"}},
        "constraints":rules,"goal":{"count":"p"}})
}
#[test]
fn only_the_order_of_a_pattern_counts() {
    check(avoid(7, &[&[8, -3, 0, 9]]), "2740");
    for p in [[0, 2, 6, 5, 9], [9, 5, 6, 2, 0], [0, -2, -6, -5, -9]] {
        check(avoid(7, &[&p]), "4582");
    }
    check(avoid(7, &[&[0, 2, 3, 7, 5, 11]]), "5003");
    check(avoid(4, &[&[1, 2, 3, 6, 5, 7]]), "24");
}
#[test]
fn bounds_and_joint_exclusions() {
    check(avoid(6, &[&[44, 45, 46]]), "132");
    check(avoid(3, &[&[1, 2, 3]]), "5");
    check(avoid(6, &[&[1, 3, 2], &[2, 1, 3]]), "32");
    check(avoid(5, &[&[3, 2, 1], &[1, 2, 3]]), "0");
}
#[test]
fn a_short_budget_stops() {
    let d = declaration(avoid(8, &[&[1, 2, 4, 3, 7]]));
    let r = d.discover_with_resources(Resources::with_work(50)).unwrap();
    assert!(r.certificate().is_none());
}
