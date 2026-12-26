//! Split the edges of a graph into parts of one shape.
use nietslov::{goal::Resources, manifest::Manifest};
use serde_json::{json, Value};
mod replay;
use replay::{check, declaration};

type Edges = Vec<[usize; 2]>;
fn complete(n: usize) -> Edges {
    (1..=n).flat_map(|b| (1..b).map(move |a| [a, b])).collect()
}

/// Parts that meet every point once. Every edge is in one part. The edges at
/// the first point are in different parts, which gives the parts their names.
fn rounds(points: usize, edges: &Edges) -> Value {
    let at = |p: usize| (edges.iter().zip(1..)).filter(move |(e, _)| e.contains(&p));
    let parts = at(1).count();
    let mut rules = vec![json!({"forall":{"e":format!("1..{}",edges.len())},
        "require":format!("sum(j in 1..{parts}: m(e,j))=1")})];
    for p in 1..=points {
        let sum: Vec<String> = at(p).map(|(_, e)| format!("m({e},j)")).collect();
        rules.push(json!({"forall":{"j":format!("1..{parts}")},
            "require":format!("{}=1",sum.join("+"))}));
    }
    for (j, (_, e)) in (1..).zip(at(1)) {
        rules.push(json!(format!("m({e},{j})=1")));
    }
    json!({"unknowns":{"m":{"type":"function",
            "from":[format!("1..{}",edges.len()),format!("1..{parts}")],"to":"0..1"}},
        "constraints":rules,"goal":{"count":"m"}})
}

/// Triangles of the graph, each edge in one of them.
fn triangles(points: usize, edges: &Edges) -> Value {
    let has = |a: usize, b: usize| edges.contains(&[a, b]) || edges.contains(&[b, a]);
    let mut all = vec![];
    for c in 1..=points {
        for b in 1..c {
            all.extend(
                (1..b)
                    .filter(|&a| has(a, b) && has(a, c) && has(b, c))
                    .map(|a| [a, b, c]),
            );
        }
    }
    let rules: Vec<String> = (edges.iter())
        .map(|e| {
            let mut sum = String::from("0");
            for (t, k) in all.iter().zip(1..) {
                if e.iter().all(|p| t.contains(p)) {
                    sum += &format!("+x({k})");
                }
            }
            sum + "=1"
        })
        .collect();
    json!({"unknowns":{"x":{"type":"function","from":format!("1..{}",all.len().max(1)),"to":"0..1"}},
        "constraints":rules,"goal":{"count":"x"}})
}

#[test]
fn edge_decompositions_keep_labels_and_isolates() {
    let square = vec![[3, 1], [4, 2], [3, 4], [2, 1]];
    check(rounds(4, &square), "1");
    check(triangles(4, &square), "0");
    for (n, result) in [(6, "6"), (8, "6240")] {
        check(rounds(n, &complete(n)), result);
    }
    // A part would need half of an odd number of points.
    let d = declaration(rounds(7, &complete(7)));
    assert_eq!(count(&d), "0");
    // The fourth point has no edge, so no part can meet it.
    let bow = vec![[3, 1], [1, 2], [2, 3]];
    assert!(Manifest::from_value(&rounds(4, &bow)).is_err());
    assert_eq!(count(&declaration(rounds(3, &bow))), "0");
    check(triangles(4, &bow), "1");
}

fn count(d: &Manifest) -> String {
    let c = d.discover(1_000_000).unwrap().certificate().unwrap();
    assert!(c.verify_against(d, None).unwrap());
    match c.proof.answer {
        nietslov::goal::Answer::Count { count } => count,
        other => panic!("{other:?}"),
    }
}

fn family(n: usize) -> Value {
    json!({"given":{"P":format!("1..{n}")},
        "unknowns":{"x":{"type":"function","from":"subsets(P,3)","to":"0..1"}},
        "constraints":[{"forall":{"a":"P","b":"P"},"where":"a<b",
            "require":"sum(c in P where c!=a&c!=b: x(a,b,c))=1"}],
        "goal":{"count":"x"}})
}
#[test]
fn every_pair_once_is_equivalent_to_a_triangle_partition() {
    for (n, v) in [(7, "30"), (9, "840")] {
        check(family(n), v);
        check(triangles(n, &complete(n)), v);
    }
    // Seven pairs at each point do not fall into triangles.
    assert_eq!(count(&declaration(family(8))), "0");
    assert_eq!(count(&declaration(triangles(8, &complete(8)))), "0");
    assert_eq!(count(&declaration(family(13))), "1197504000");
}

#[test]
fn limits_and_wrong_points_stop() {
    let mut other = family(7);
    other["constraints"][0]["require"] = json!("sum(c in P where c!=a: x(a,b,c))=1");
    assert_eq!(
        declaration(other).compile().unwrap_err(),
        "constraints[0]: undeclared coordinate x[1, 2, 2]"
    );
    let d = declaration(family(9));
    let r = d.discover_with_resources(Resources::with_work(10)).unwrap();
    assert!(r.certificate().is_none());
    assert_eq!(r.result.reason.as_deref(), Some("budget exhausted"));
}
