//! Orders with rules on every ordered triple, chains that cross nowhere and
//! bars in boxes.
use nietslov::goal::Resources;
use serde_json::{json, Value};
mod replay;
use replay::{check, declaration};

/// Orders of `n` things with a rule for all positions a < b < c.
fn order(n: usize, rules: &[&str]) -> Value {
    let rules: Vec<Value> = (rules.iter())
        .map(|r| json!({"forall":{"a":"I","b":"I","c":"I"},"where":"a<b & b<c","require":r}))
        .collect();
    json!({"given":{"I":format!("1..{n}")},
        "unknowns":{"p":{"type":"function","from":"I","to":"I","sampling":"draw"}},
        "constraints":rules,"goal":{"count":"p"}})
}
#[test]
fn proportional_rules_and_overlapping_translates() {
    check(order(3, &["p(c)!=3"]), "4");
    // All but the first two positions are forbidden for value two.
    check(order(6, &["2*p(c)-3!=1"]), "240");
    for rule in [
        "p(a)+p(b)!=p(c)",
        "2*p(c)-p(a)!=p(a)+2*p(b)",
        "p(c)/2!=(p(b)+p(a))/2",
    ] {
        check(order(3, &[rule]), "4");
    }
    check(order(4, &["0!=0"]), "0");
    check(order(4, &["p(b)!=2", "p(b)!=3"]), "4");
    // The longer the order, the fewer pass both rules.
    for (n, v) in [(3, "5"), (4, "6"), (5, "4"), (6, "2"), (7, "0")] {
        check(order(n, &["p(a)+p(b)!=p(c)+1", "p(b)-p(c)!=2"]), v);
    }
    // Two things have no three positions, and a rule about none is a slip.
    assert_eq!(
        declaration(order(2, &["0!=0"])).compile().unwrap_err(),
        "empty quantified restriction"
    );
}
#[test]
fn malformed_or_unproved_rules_fail_closed() {
    for s in ["p(a)!=p(a)+x", "p(a)!=p(d)", "Y!=0", "p(a)!=p(b)!="] {
        assert!(declaration(order(5, &[s])).compile().is_err(), "{s}");
    }
    let d = declaration(order(7, &["p(b)!=p(c)+p(a)"]));
    let r = d.discover_with_resources(Resources::with_work(20)).unwrap();
    assert!(r.certificate().is_none());
    assert_eq!(r.result.reason.as_deref(), Some("budget exhausted"));
}
#[test]
fn boundary_joins_reject_premature_cycles() {
    // Two sets of arcs over the same points, no arc crosses one of its own
    // set, and together they join all points.
    let set = json!({"type":"function","from":"subsets(P,2)","to":"0..1"});
    for (n, v) in [(2, "1"), (4, "2"), (6, "8"), (8, "42")] {
        let mut rules = vec![];
        for f in ["x", "y"] {
            rules.push(
                json!({"forall":{"v":"P"},"require":format!("sum(w in P where w!=v: {f}(v,w))=1")}),
            );
            if n > 2 {
                rules.push(
                    json!({"forall":{"a":"P","b":"P","c":"P","d":"P"},"where":"a<b & b<c & c<d",
                    "require":format!("{f}(a,c)+{f}(b,d)<=1")}),
                );
            }
        }
        rules.push(json!("joined(P, (i in P, j in P where i<j: i-j if x(i,j)=1), (i in P, j in P where i<j: i-j if y(i,j)=1))"));
        check(
            json!({"given":{"P":format!("1..{n}")},"unknowns":{"x":set,"y":set},
                "constraints":rules,"goal":{"count":"all"}}),
            v,
        );
    }
}

/// Bars of one length along the axes of a box. Each cell is in one of them.
fn bars(sizes: [usize; 3], rod: usize) -> Value {
    let mut cover = std::collections::BTreeMap::new();
    let mut count = 0;
    for axis in 0..3 {
        let room = |i: usize| (sizes[i] + 1).saturating_sub(if i == axis { rod } else { 1 });
        for start in 0..room(0) * room(1) * room(2) {
            let mut at = [
                start % room(0),
                start / room(0) % room(1),
                start / room(0) / room(1),
            ];
            count += 1;
            for _ in 0..rod {
                cover
                    .entry(at)
                    .or_insert_with(Vec::new)
                    .push(format!("x({count})"));
                at[axis] += 1;
            }
        }
    }
    assert_eq!(cover.len(), sizes.iter().product::<usize>());
    let rules: Vec<String> = cover.values().map(|s| s.join("+") + "=1").collect();
    json!({"unknowns":{"x":{"type":"function","from":format!("1..{count}"),"to":"0..1"}},
        "constraints":rules,"goal":{"count":"x"}})
}
#[test]
fn bars_in_every_orientation() {
    for (sizes, rod, v) in [
        ([1, 2, 4], 2, "5"),
        ([2, 2, 2], 2, "9"),
        ([3, 3, 3], 3, "21"),
        ([2, 3, 2], 2, "32"),
    ] {
        check(bars(sizes, rod), v);
    }
}
