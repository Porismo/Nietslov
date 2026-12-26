//! Counting choices that become equal under declared changes.
use nietslov::{
    goal::{Answer, Resources},
    manifest::Manifest,
};
use serde_json::{json, Value};
mod replay;
use replay::{check, declaration};

/// Sets of pairs or triples out of `n` points.
fn family(n: usize, size: usize, rules: Value, alike: Value) -> Value {
    json!({"given":{"P":format!("1..{n}")},
        "unknowns":{"x":{"type":"function","from":format!("subsets(P,{size})"),"to":"0..1"}},
        "constraints":rules,"alike":alike,"goal":{"count":"x"}})
}
/// Pairs with a direction.
fn arcs(rules: Value, alike: Value) -> Value {
    let mut all = vec![json!({"forall":{"i":"P"},"require":"a(i,i)=0"})];
    all.extend(rules.as_array().unwrap().iter().cloned());
    json!({"given":{"P":"1..3"},
        "unknowns":{"a":{"type":"function","from":["P","P"],"to":"0..1"}},
        "constraints":all,"alike":alike,"goal":{"count":"a"}})
}
const JOINED: &str = "joined(P, (i in P, j in P where i<j: i-j if x(i,j)=1))";

#[test]
fn disconnected_components_and_complements() {
    let named = json!([]);
    let points = json!([{"permute":{"p":"P"},"map":{"x(a,b)":"x(p(a),p(b))"}}]);
    let two = json!({"forall":{"v":"P"},"require":"sum(w in P where w!=v: x(v,w))=2"});
    // A union of cycles on seven vertices has sizes 7 or 3+4.
    check(family(7, 2, json!([two]), points), "2");
    check(family(7, 2, json!([two, JOINED]), named.clone()), "360");
    // Each of the four singleton complements is a triple. To cover
    // all four points at least two of these triples must be selected.
    let cover = json!([{"forall":{"v":"P"},"require":"sum(b in P, c in P where b!=v & c!=v & b<c: x(v,b,c))>=1"}]);
    let points = json!([{"permute":{"p":"P"},"map":{"x(a,b,c)":"x(p(a),p(b),p(c))"}}]);
    check(family(4, 3, cover.clone(), named.clone()), "11");
    check(family(4, 3, cover, points), "3");
    let strong = json!(["joined(P, (i in P, j in P where i!=j: i->j if a(i,j)=1))"]);
    let points = json!([{"permute":{"p":"P"},"map":{"a(i,j)":"a(p(i),p(j))"}}]);
    check(arcs(strong.clone(), named), "18");
    check(arcs(strong, points), "5");
}

#[test]
fn valencies_and_product_actions() {
    let one_way = json!({"forall":{"i":"P","j":"P"},"where":"i<j","require":"a(i,j)+a(j,i)=1"});
    // The two directed triangles are reversals of one another.
    let ring = json!([one_way, {"forall":{"i":"P"},"require":"sum(j in P: a(i,j))=1"}]);
    check(arcs(ring, json!([])), "2");
    let points = json!([{"permute":{"p":"P"},"map":{"a(i,j)":"a(p(i),p(j))"}}]);
    check(arcs(json!([one_way]), points), "2");
    let degrees = [
        json!({"forall":{"i":"P"},"require":"sum(j in P: x(i,j))=2"}),
        json!({"forall":{"j":"P"},"require":"sum(i in P: x(i,j))=2"}),
    ];
    let lines = [
        json!({"permute":{"p":"P"},"map":{"x(i,j)":"x(p(i),j)"}}),
        json!({"permute":{"p":"P"},"map":{"x(i,j)":"x(i,p(j))"}}),
    ];
    let turned = json!({"map":{"x(i,j)":"x(j,i)"}});
    let matrix = |rules: &[Value], alike: &[Value]| {
        json!({"given":{"P":"1..4"},
            "unknowns":{"x":{"type":"function","from":["P","P"],"to":"0..1"}},
            "constraints":rules,"alike":alike,"goal":{"count":"x"}})
    };
    // Every component of a 2-regular bipartite graph is an even cycle.
    let one = json!("joined(1..8, (i in P, j in P: i-(j+4) if x(i,j)=1))");
    let joined = [degrees[0].clone(), degrees[1].clone(), one];
    let all = [lines[0].clone(), lines[1].clone(), turned];
    for alike in [&lines[..], &all] {
        check(matrix(&degrees, alike), "2");
        check(matrix(&joined, alike), "1");
    }
    // Set partitions of four things into at most three parts.
    check(
        json!({"unknowns":{"f":{"type":"function","from":["1..2","1..2"],"to":"1..3"}},
            "alike":[{"permute":{"p":"1..3"},"map":{"f(i,j)":"p(f(i,j))"}}],"goal":{"count":"f"}}),
        "14",
    );
}

#[test]
fn every_condition_and_the_input_are_bound() {
    let spanning = json!({"forall":{"v":"P"},"require":"sum(w in P where w!=v: x(v,w))>=1"});
    let even = json!({"forall":{"v":"P"},"require":"mod(sum(w in P where w!=v: x(v,w)),2)=0"});
    let body = family(4, 2, json!([spanning, even]), json!([]));
    let d = declaration(body.clone());
    let same = declaration(family(4, 2, json!([even, spanning, spanning]), json!([])));
    let count = |d: &Manifest| {
        let c = d.discover(100_000).unwrap().certificate().unwrap();
        assert_eq!(c.proof.answer, Answer::Count { count: "3".into() });
        c
    };
    count(&same);
    let mut c = count(&d);
    assert!(!c.verify_against(&same, None).unwrap_or(false));
    c.proof.depth = 1;
    assert!(!c.verify_against(&d, None).unwrap());
    let mut extra = body;
    extra["constraints"]
        .as_array_mut()
        .unwrap()
        .push(json!("1=0"));
    let extra = declaration(extra);
    assert!(!count(&d).verify_against(&extra, None).unwrap_or(false));
    let none = extra.discover(100_000).unwrap().certificate().unwrap();
    assert_eq!(none.proof.answer, Answer::Count { count: "0".into() });
}

#[test]
fn a_change_has_to_be_one_and_keep_the_conditions() {
    let two = json!({"forall":{"v":"P"},"require":"sum(w in P where w!=v: x(v,w))=2"});
    for (map, reason) in [
        (
            json!({"map":{"x(a,b)":"x(a,b)+x(b,a)"}}),
            "a change maps from one coordinate at a time",
        ),
        (
            json!({"map":{"y(a,b)":"x(a,b)"}}),
            "expected an unknown with its indices in place of y(a,b)",
        ),
        (
            json!({"map":{"x(a,b)":"x(1,2)"}}),
            "a change can move a coordinate only once",
        ),
        (
            json!({"map":{"x(a,b)":"x(a,b)+1"}}),
            "a change has to be reversible",
        ),
        (
            json!({"permute":{"p":"P"},"map":{}}),
            "a change needs a map",
        ),
    ] {
        let d = declaration(family(4, 2, json!([two]), json!([map])));
        assert_eq!(d.compile().unwrap_err(), reason);
    }
    let points = json!([{"permute":{"p":"P"},"map":{"x(a,b)":"x(p(a),p(b))"}}]);
    let mut best = family(4, 2, json!([two]), points.clone());
    best["goal"] = json!({"maximum":"x(1,2)"});
    assert_eq!(
        declaration(best).compile().unwrap_err(),
        "alike needs finite domains and the goal count"
    );
    // One pair is named, so renaming the points changes the question.
    let d = declaration(family(4, 2, json!([two, "x(1,2)=1"]), points));
    let r = d.discover(100_000).unwrap();
    assert!(r.certificate().is_none());
    assert_eq!(
        r.result.reason.as_deref(),
        Some("a declared change breaks a condition")
    );
}

#[test]
fn no_memory_does_not_prove_zero() {
    let two = json!({"forall":{"v":"P"},"require":"sum(w in P where w!=v: x(v,w))=2"});
    let d = declaration(family(9, 2, json!([two]), json!([])));
    let c = d.discover(1_000_000).unwrap().certificate().unwrap();
    assert_eq!(
        c.proof.answer,
        Answer::Count {
            count: "30016".into()
        }
    );
    // The search has nothing to look up, so the same work ends too early.
    let limits = Resources {
        table_bytes: 0,
        ..Resources::with_work(d.discover(1_000_000).unwrap().result.work)
    };
    let result = d.discover_with_resources(limits).unwrap().result;
    assert!(result.certificate.is_none());
    assert_eq!(result.reason.as_deref(), Some("budget exhausted"));
    assert_eq!(result.resources.unwrap().peak_table_bytes, 0);
    assert!(c.verify_against(&d, Some(limits)).is_err());
}
