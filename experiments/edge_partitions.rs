//! An independent control for decompositions on sparse graphs.
//! List legal parts by testing every subset and take exact covers.
use crate::{
    goal::{Answer, Resources},
    manifest::Manifest,
    Result,
};
use serde_json::{json, Value};

fn covers(left: usize, parts: &[usize]) -> usize {
    if left == 0 {
        return 1;
    }
    let pivot = left & left.wrapping_neg();
    parts
        .iter()
        .filter(|&&p| p & pivot != 0 && p & left == p)
        .map(|p| covers(left ^ p, parts))
        .sum()
}
/// One unknown for each triangle, each edge in one that is chosen.
fn into_triangles(n: usize, edges: &[[usize; 2]]) -> Value {
    let has = |a: usize, b: usize| edges.contains(&[a, b]);
    let all: Vec<[usize; 3]> = (1..=n)
        .flat_map(|c| (1..c).flat_map(move |b| (1..b).map(move |a| [a, b, c])))
        .filter(|&[a, b, c]| has(b, a) && has(c, a) && has(c, b))
        .collect();
    let rules: Vec<String> = (edges.iter())
        .map(|e| {
            let with = all
                .iter()
                .zip(1..)
                .filter(|(t, _)| e.iter().all(|p| t.contains(p)));
            let sum: Vec<_> = with.map(|(_, k)| format!("+x({k})")).collect();
            format!("0{}=1", sum.concat())
        })
        .collect();
    json!({"version":1,
        "unknowns":{"x":{"type":"function","from":format!("1..{}",all.len().max(1)),"to":"0..1"}},
        "constraints":rules,"goal":{"count":"x"}})
}

/// Every edge is in one round and every round meets each point once. The
/// edges at the first point are in different rounds and name them.
fn into_rounds(n: usize, edges: &[[usize; 2]]) -> Value {
    let at = |p: usize| (edges.iter().zip(1..)).filter(move |(e, _)| e.contains(&p));
    let rounds = at(1).count();
    let mut rules = vec![json!({"forall":{"e":format!("1..{}",edges.len())},
        "require":format!("sum(r in 1..{rounds}: m(e,r))=1")})];
    for p in 1..=n {
        let sum: Vec<_> = at(p).map(|(_, e)| format!("+m({e},r)")).collect();
        rules.push(json!({"forall":{"r":format!("1..{rounds}")},
            "require":format!("0{}=1",sum.concat())}));
    }
    rules.extend(
        (1..)
            .zip(at(1))
            .map(|(r, (_, e))| json!(format!("m({e},{r})=1"))),
    );
    json!({"version":1,"unknowns":{"m":{"type":"function",
            "from":[format!("1..{}",edges.len()),format!("1..{rounds}")],"to":"0..1"}},
        "constraints":rules,"goal":{"count":"m"}})
}

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    for (n, gaps) in [
        (4, vec![1]),
        (4, vec![1, 2]),
        (5, vec![1, 2]),
        (6, vec![1, 2]),
        (6, vec![1, 3]),
        (6, vec![2]),
    ] {
        let edges = (1..=n)
            .flat_map(|x| (1..x).map(move |y| [x, y]))
            .filter(|&[x, y]| gaps.contains(&(x - y).min(n + y - x)))
            .collect::<Vec<_>>();
        let all = (1usize << edges.len()) - 1;
        for triangles in [true, false] {
            let parts = (1..=all)
                .filter(|mask| {
                    let mut deg = vec![0; n + 1];
                    for (j, &[x, y]) in edges.iter().enumerate() {
                        if mask & (1 << j) != 0 {
                            deg[x] += 1;
                            deg[y] += 1;
                        }
                    }
                    if triangles {
                        deg.iter().filter(|&&d| d == 2).count() == 3 && mask.count_ones() == 3
                    } else {
                        deg[1..].iter().all(|&d| d == 1)
                    }
                })
                .collect::<Vec<_>>();
            let count = covers(all, &parts);
            let input = Manifest::from_value(&if triangles {
                into_triangles(n, &edges)
            } else {
                into_rounds(n, &edges)
            })?;
            let limits = Resources::with_work(1_000_000);
            let r = input.discover_with_resources(limits)?;
            let mut proof = r.certificate().ok_or("missing decomposition")?;
            if !matches!(&proof.proof.answer,Answer::Count{count:v} if v==&count.to_string())
                || !proof.verify_against(&input, Some(limits))?
            {
                return Err("disagreement with exhaustive cover".into());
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
