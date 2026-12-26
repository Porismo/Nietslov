//! Edges chosen on small graphs. The same graph is written in several ways
//! and its edges are kept, oriented or colored.
use serde_json::{json, Value};
mod replay;
use replay::{check as run, declaration};

/// One unknown for each edge says whether it is chosen.
fn chosen(points: usize, edges: &[[usize; 2]], rules: &[&str]) -> Value {
    let pairs: Vec<String> = (edges.iter().zip(1..))
        .map(|([a, b], k)| format!("{a}-{b} if x({k})=1"))
        .collect();
    let pairs = pairs.join(", ");
    let mut conditions = vec![];
    for rule in rules {
        match *rule {
            "joined" => conditions.push(format!("joined(1..{points}, {pairs})")),
            "loop free" => conditions.push(format!("loop_free({pairs})")),
            "degree 2" => conditions.extend((1..=points).map(|p| {
                let at: Vec<String> = (edges.iter().zip(1..))
                    .filter(|(e, _)| e.contains(&p))
                    .map(|(_, k)| format!("x({k})"))
                    .collect();
                format!("{}=2", at.join("+"))
            })),
            _ => panic!(),
        }
    }
    json!({"unknowns":{"x":{"type":"function","from":format!("1..{}",edges.len()),"to":"0..1"}},
        "constraints":conditions,"goal":{"count":"x"}})
}
fn oriented(edges: &[[usize; 2]]) -> Value {
    let arrows: Vec<String> = (edges.iter().zip(1..))
        .map(|([a, b], k)| format!("{a}->{b} if x({k})=1, {b}->{a} if x({k})=0"))
        .collect();
    json!({"unknowns":{"x":{"type":"function","from":format!("1..{}",edges.len()),"to":"0..1"}},
        "constraints":[format!("loop_free({})",arrows.join(", "))],"goal":{"count":"x"}})
}
fn colored(points: usize, edges: &[[usize; 2]], colors: usize) -> Value {
    let differ: Vec<String> = (edges.iter())
        .map(|[a, b]| format!("c({a})!=c({b})"))
        .collect();
    json!({"unknowns":{"c":{"type":"function","from":format!("1..{points}"),"to":format!("1..{colors}")}},
        "constraints":differ,"goal":{"count":"c"}})
}

#[test]
fn one_circuit_three_presentations() {
    // A circuit has one connected two-factor. Only the full edge set
    // fails the forest test, and two orientations are cyclic.
    for edges in [
        [[1, 2], [3, 4], [1, 3], [2, 4]],
        [[3, 1], [4, 2], [4, 1], [3, 2]],
        [[1, 2], [2, 3], [3, 4], [4, 1]],
    ] {
        run(chosen(4, &edges, &["joined", "degree 2"]), "1");
        run(chosen(4, &edges, &["loop free"]), "15");
        run(oriented(&edges), "14");
        run(colored(4, &edges, 3), "18");
    }
    run(oriented(&[[1, 2], [2, 3], [3, 1]]), "6");
}

#[test]
fn indices_write_the_same_pairs() {
    let x = json!({"x":{"type":"function","from":["1..4","1..4"],"to":"0..1"}});
    let listed: Vec<String> = (1..=4)
        .flat_map(|i| (i + 1..=4).map(move |j| format!("{i}-{j} if x({i},{j})=1")))
        .collect();
    let symmetric = json!({"forall":{"i":"1..4","j":"1..4"},"where":"i>=j","require":"x(i,j)=0"});
    let mut compiled = vec![];
    for pairs in [
        listed.join(", "),
        "(i in 1..4, j in 1..4 where i<j: i-j if x(i,j)=1)".into(),
        "(i in 1..3, j in i+1..4: i-j if x(i,j)=1)".into(),
    ] {
        let d = json!({"unknowns":x,"constraints":[symmetric, format!("joined(1..4, {pairs})")],
            "goal":{"count":"x"}});
        // Connected graphs on four named points.
        run(d.clone(), "38");
        compiled.push(declaration(d).compile().unwrap());
    }
    assert!(compiled.windows(2).all(|w| w[0] == w[1]));
}

#[test]
fn paths_boundaries_and_transposes() {
    for (ends, edges) in [
        (
            [1, 6],
            [[1, 2], [2, 3], [4, 5], [5, 6], [1, 4], [2, 5], [3, 6]],
        ),
        (
            [6, 1],
            [[1, 2], [3, 4], [5, 6], [1, 3], [3, 5], [2, 4], [4, 6]],
        ),
    ] {
        // A simple path meets its ends once and other points twice or never.
        let mut path = chosen(6, &edges, &["loop free"]);
        let mut tiles = json!({"unknowns":path["unknowns"],"constraints":[],"goal":{"count":"x"}});
        for p in 1..=6 {
            let at: Vec<String> = (edges.iter().zip(1..))
                .filter(|(e, _)| e.contains(&p))
                .map(|(_, k)| format!("x({k})"))
                .collect();
            let sum = at.join("+");
            let rule = if ends.contains(&p) {
                format!("{sum}=1")
            } else {
                format!("{sum}=0 | {sum}=2")
            };
            path["constraints"]
                .as_array_mut()
                .unwrap()
                .push(json!(rule));
            // Dominoes that overlap nowhere. Single cells fill the rest.
            tiles["constraints"]
                .as_array_mut()
                .unwrap()
                .push(json!(format!("{sum}<=1")));
        }
        run(path, "4");
        run(tiles, "22");
    }
    // Three points in a row whose outer ones have an edge that leaves.
    run(
        json!({"unknowns":{"x":{"type":"function","from":"1..2","to":"0..1"}},
            "constraints":["x(1)+1=2","x(1)+x(2)=2","x(2)+1=2","loop_free(1-2 if x(1)=1, 2-3 if x(2)=1)"],
            "goal":{"count":"x"}}),
        "1",
    );
    let sides = |cells: &str, pairs: &str| {
        json!({"unknowns":{"s":{"type":"function","from":cells,"to":"0..1"}},
            "goal":{"probability":format!("joined([0,9], {pairs})")}})
    };
    let square =
        "1-2 if s(1)=1&s(2)=1, 3-4 if s(3)=1&s(4)=1, 1-3 if s(1)=1&s(3)=1, 2-4 if s(2)=1&s(4)=1";
    for [a, b, c, d] in [[1, 3, 2, 4], [3, 4, 1, 2]] {
        let ends =
            format!("0-{a} if s({a})=1, 0-{b} if s({b})=1, {c}-9 if s({c})=1, {d}-9 if s({d})=1");
        run(sides("1..4", &format!("{square}, {ends}")), "7/16");
    }
    run(
        sides(
            "1..5",
            "(i in 1..5: 0-i if s(i)=1), (i in 1..5: i-9 if s(i)=1)",
        ),
        "31/32",
    );
    run(
        sides(
            "1..5",
            "0-1 if s(1)=1, 5-9 if s(5)=1, (i in 1..4: i-(i+1) if s(i)=1&s(i+1)=1)",
        ),
        "1/32",
    );
}

#[test]
fn reject_unsupported_conditions() {
    let x = json!({"x":{"type":"function","from":"1..3","to":"0..1"}});
    for (rule, reason) in [
        ("joined(1..3, 1+2 if x(1)=1)", "expected a pair i-j or i->j"),
        (
            "joined(1..3, 1-x(1))",
            "expected a natural number for the point x(1)",
        ),
        (
            "joined(1..3, 1-(0-2) if x(1)=1)",
            "expected a natural number for the point (0-2)",
        ),
        ("loop_free(1-2 if y(1)=1)", "undeclared coordinate y[1]"),
        (
            "loop_free((i in 1..3: i-4 if x(j)=1))",
            "undeclared coordinate j",
        ),
    ] {
        let d = declaration(json!({"unknowns":x,"constraints":[rule],"goal":{"count":"x"}}));
        assert_eq!(
            d.compile().unwrap_err(),
            format!("constraints[0]: {reason}")
        );
    }
    let d = declaration(
        json!({"unknowns":{"t":"real"},"constraints":["loop_free(1-2 if t>0)"],"goal":{"minimum":"t^2"}}),
    );
    assert_eq!(
        d.compile().unwrap_err(),
        "constraints[0]: loop_free needs unknowns with finite domains"
    );
}
