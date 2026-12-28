//! Lean proofs for counts in which unknowns must differ. The theorem speaks
//! about the listed choices; the proof counts them by classes of values.
use nietslov::execute;
use serde_json::{json, Value};

#[path = "common/proofs.rs"]
mod proofs;
use proofs::{accepts, answer, certified, manifest, rejects, solved, source, space};

fn questions() -> Vec<(Value, &'static str)> {
    let differ = |unknowns: Value, constraints: Value| {
        solved(&manifest(
            json!({"version":1,"given":{"R":"1..3","C":"1..7"},
            "unknowns":unknowns,"constraints":constraints,"goal":{"count":"x"}}),
        ))
    };
    let cards = (1..=12).map(|j| format!("c{j}")).collect::<Vec<_>>();
    let moved = (1..=12).map(|j| format!("c{j}!={j}")).collect::<Vec<_>>();
    vec![
        // Rectangles without a repeated value in a row or column.
        (
            differ(
                json!({"x":{"type":"function","from":["R","C"],"to":"1..7"}}),
                json!([
                    {"forall":{"r":"R"},"require":"all_different(j in C: x(r,j))"},
                    {"forall":{"c":"C"},"require":"all_different(i in R: x(i,c))"},
                ]),
            ),
            "5411750400",
        ),
        // Nine colours for the ten points of the Petersen graph.
        (
            differ(
                json!({"x":{"type":"function","from":"0..9","to":"1..9"}}),
                json!([
                    {"forall":{"i":"0..4"},"require":"x(i)!=x(mod(i+1,5))"},
                    {"forall":{"i":"0..4"},"require":"x(i)!=x(i+5)"},
                    {"forall":{"i":"0..4"},"require":"x(i+5)!=x(5+mod(i+2,5))"},
                ]),
            ),
            "594347040",
        ),
        // No card stays where it was.
        (
            solved(&space(&format!(
                "Space draw {} from 1..12; where {}; count",
                cards.join(","),
                moved.join(" & ")
            ))),
            "176214841",
        ),
    ]
}

#[test]
fn the_proof_states_the_choices() {
    for (c, count) in questions() {
        let source = source(&c).unwrap();
        assert!(source.contains("noncomputable def output : List Int :=\n"));
        let claim = format!("theorem certified : output.length = {count} :=\n");
        assert!(source.contains(&claim));
        assert!(source.contains("namespace Nietslov.Colours"));
        let mut wrong = c;
        *answer(&mut wrong) = json!({"kind":"count","count":format!("{count}0")});
        let request = json!({"operation":"lean_source","certificate":wrong});
        assert_eq!(execute(&request).unwrap_err(), "answer does not follow");
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_counts_by_classes_of_values() {
    questions().iter().for_each(|(c, _)| certified(c));
    // Both lists of a probability, one with a condition on single unknowns.
    let ring = (0..12).map(|j| format!("a{j}!=a{}", (j + 1) % 12));
    certified(&solved(&space(&format!(
        "Space {} in 1..40; where a0<=20 & a5!=7; probability ({})",
        (0..12)
            .map(|j| format!("a{j}"))
            .collect::<Vec<_>>()
            .join(","),
        ring.collect::<Vec<_>>().join(" & ")
    ))));
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_rejects_another_count() {
    let (c, count) = questions().pop().unwrap();
    let source = source(&c).unwrap();
    assert!(accepts(&source));
    let claim = "theorem certified : output.length = ";
    rejects(
        &source,
        &format!("{claim}{count}"),
        &format!("{claim}{count}0"),
    );
}
