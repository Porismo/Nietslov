//! Closed walks through every point, counted as edges that join all points
//! and meet two at each. The order of the edges is far from a good sweep.
use nietslov::{
    goal::{Answer, Resources},
    manifest::Manifest,
};
use serde_json::json;
use std::num::NonZeroUsize;

fn graph(edges: Vec<[usize; 2]>) -> Manifest {
    let n = *edges.iter().flatten().max().unwrap();
    let mut sums = vec![vec![]; n + 1];
    let mut pairs = vec![];
    for (k, [a, b]) in edges.iter().enumerate() {
        pairs.push(format!("{a}-{b} if x({k})=1"));
        sums[*a].push(format!("x({k})"));
        sums[*b].push(format!("x({k})"));
    }
    let mut rules = vec![format!("joined(1..{n}, {})", pairs.join(", "))];
    rules.extend(sums[1..].iter().map(|s| format!("{}=2", s.join("+"))));
    let last = edges.len() - 1;
    Manifest::from_value(&json!({"version":1,
        "unknowns":{"x":{"type":"function","from":format!("0..{last}"),"to":"0..1"}},
        "constraints":rules,"goal":{"count":"x"}}))
    .unwrap()
}

fn ladder() -> Vec<[usize; 2]> {
    let mut edges = vec![];
    for i in 0..14 {
        for j in 1..=if i < 3 { 2 } else { 1 } {
            let a = i + 1;
            let b = (i + j) % 14 + 1;
            edges.extend([[a, b], [29 - a, 29 - b]]);
        }
    }
    for i in 4..=14 {
        edges.push([i, i + 11]);
    }
    for r in 0..4 {
        for i in [4 + r, 13 - r] {
            edges.push([i, i + 12]);
        }
    }
    edges
}

fn twin_rings() -> Vec<[usize; 2]> {
    let mut edges = vec![];
    for i in 1..=6 {
        let j = i % 6 + 1;
        edges.extend([[i, j], [37 - i, 37 - j]]);
        for v in [i + 6, i + 12] {
            edges.extend([[i, v], [37 - i, 37 - v], [v, v + 12]]);
            if i <= 5 {
                edges.extend([[v, v + 13], [v + 1, v + 12]]);
            }
        }
    }
    edges
}

#[test]
fn sparse_crossings_retain_the_sweep() {
    let mut edges = ladder();
    assert_eq!(
        graph(edges.clone())
            .discover_with_resources(Resources::with_work(130795))
            .unwrap()
            .certificate()
            .unwrap()
            .proof
            .answer,
        Answer::Count {
            count: "773".into()
        }
    );
    edges.truncate(45);
    let r = Resources::with_work(4275);
    let d = graph(edges).discover_with_resources(r).unwrap();
    assert_eq!(
        d.certificate().unwrap().proof.answer,
        Answer::Count { count: "87".into() }
    );
}
#[test]
fn exact_budget_and_binding_survive_parallel_join() {
    let edges = twin_rings();
    let m = graph(edges.clone());
    let mut prior = None;
    for workers in [1, 3] {
        let mut r = Resources::with_work(10_000_000);
        r.workers = NonZeroUsize::new(workers);
        let d = m.discover_with_resources(r).unwrap();
        let mut proof = d.certificate().unwrap();
        assert_eq!(
            proof.proof.answer,
            Answer::Count {
                count: "104754".into()
            }
        );
        let work = d.result.work;
        assert_eq!(*prior.get_or_insert(work), work);
        r.work = work;
        assert!(proof.verify_against(&m, Some(r)).unwrap());
        r.work -= 1;
        let mut legacy = proof.clone();
        legacy.proof.finite = None;
        assert!(legacy.verify_against(&m, Some(r)).is_err());
        assert!(proof
            .verify_against(&m, Some(Resources::with_work(0)))
            .is_err());
        assert!(m
            .discover_with_resources(r)
            .unwrap()
            .certificate()
            .is_none());
        r.work += 1;
        let mut changed = edges.clone();
        changed.pop();
        assert!(!proof
            .verify_against(&graph(changed), Some(r))
            .unwrap_or(false));
        proof.proof.answer = Answer::Count { count: "0".into() };
        assert!(!proof.verify_against(&m, Some(r)).unwrap());
    }
}
#[test]
fn a_full_table_is_not_a_proof_of_disconnection() {
    // Without memory the search takes longer and either ends or says why.
    for bytes in [1, 1 << 12] {
        let mut r = Resources::with_work(100_000);
        r.table_bytes = bytes;
        let d = graph(twin_rings()).discover_with_resources(r).unwrap();
        let used = d.result.resources.as_ref().unwrap().peak_table_bytes;
        assert!(used <= bytes);
        match d.certificate() {
            Some(c) => assert_eq!(
                c.proof.answer,
                Answer::Count {
                    count: "104754".into()
                }
            ),
            None => assert_eq!(d.result.reason.as_deref(), Some("budget exhausted")),
        }
    }
}
#[test]
fn cycles_on_both_sides_cannot_close_early() {
    let mut edges = ladder();
    edges.truncate(34);
    edges.push([4, 15]);
    let m = graph(edges);
    let mut r = Resources::with_work(10_000_000);
    let d = m.discover_with_resources(r).unwrap();
    let proof = d.certificate().unwrap();
    assert_eq!(proof.proof.answer, Answer::Count { count: "0".into() });
    r.work = d.result.work;
    assert!(proof.verify_against(&m, Some(r)).unwrap());
}
