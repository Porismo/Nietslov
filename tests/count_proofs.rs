//! Lean proofs for counts in which unknowns must differ. The theorem speaks
//! about the listed choices. The proof counts them by classes of values, or
//! deals the values out one after the other.
use nietslov::execute;
use serde_json::{json, Value};

#[path = "common/proofs.rs"]
mod proofs;
use proofs::{accepts, answer, certified, manifest, rejects, solved, source, space};

const CLASSES: &str = "Nietslov.Colours.colours";
const VALUES: &str = "Nietslov.Values.dealt";
const NEVER: &str = "Nietslov.Values.undealt";

fn differ(unknowns: Value, constraints: Value) -> Value {
    solved(&manifest(
        json!({"version":1,"given":{"R":"1..3","C":"1..7"},
        "unknowns":unknowns,"constraints":constraints,"goal":{"count":"x"}}),
    ))
}

/// A draw of so many unknowns, all that is asked about it written with `sum`.
fn draw(n: usize, from: &str, ask: impl Fn(fn(usize, usize) -> String) -> String) -> Value {
    let names = (0..n).map(|j| format!("x{j}")).collect::<Vec<_>>();
    let sum = |from: usize, to: usize| {
        let names = (from..to).map(|j| format!("x{j}")).collect::<Vec<_>>();
        names.join("+")
    };
    let ask = ask(sum);
    solved(&space(&format!(
        "Space draw {} from {from}; {ask}",
        names.join(",")
    )))
}

fn questions() -> Vec<(Value, &'static str, &'static str)> {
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
            CLASSES,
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
            CLASSES,
        ),
        // No card stays where it was.
        (
            draw(12, "1..12", |_| {
                let moved = (0..12).map(|j| format!("x{j}!={}", j + 1));
                let moved = moved.collect::<Vec<_>>().join(" & ");
                format!("where {moved}; count")
            }),
            "176214841",
            CLASSES,
        ),
        // Four hands with the same sum, each as many times as it is held in
        // another order.
        (
            draw(16, "1..16", |sum| {
                let [a, b, c, d] = [0, 4, 8, 12].map(|j| sum(j, j + 4));
                format!("where {a}={b} & {b}={c} & {c}={d}; count")
            }),
            "3121348608",
            VALUES,
        ),
        // Two hands with different sums, and four values stay out.
        (
            draw(10, "1..14", |sum| {
                format!("where {}=40 & {}=35; count", sum(0, 5), sum(5, 10))
            }),
            "10699200",
            VALUES,
        ),
        // The sum of all values is odd.
        (
            draw(14, "1..14", |sum| {
                format!("where {}={}; count", sum(0, 7), sum(7, 14))
            }),
            "0",
            NEVER,
        ),
    ]
}

/// Both lists of a probability, each counted in its own way.
fn chances() -> [(Value, &'static str); 2] {
    let ring = (0..12).map(|j| format!("a{j}!=a{}", (j + 1) % 12));
    let ring = ring.collect::<Vec<_>>().join(" & ");
    let names = (0..12).map(|j| format!("a{j}")).collect::<Vec<_>>();
    let ring = solved(&space(&format!(
        "Space {} in 1..40; where a0<=20 & a5!=7; probability ({ring})",
        names.join(",")
    )));
    let halves = draw(16, "1..16", |sum| {
        format!("probability ({}={})", sum(0, 8), sum(8, 16))
    });
    [(ring, CLASSES), (halves, VALUES)]
}

#[test]
fn the_proof_states_the_choices() {
    for (c, count, way) in questions() {
        let source = source(&c).unwrap();
        assert!(source.contains("noncomputable def output : List Int :=\n"));
        let claim = format!("theorem certified : output.length = {count} :=\n");
        assert!(source.contains(&claim));
        assert!(source.contains(&format!("\n  {way} ")));
        let mut wrong = c;
        *answer(&mut wrong) = json!({"kind":"count","count":format!("{count}1")});
        let request = json!({"operation":"lean_source","certificate":wrong});
        assert_eq!(execute(&request).unwrap_err(), "answer does not follow");
    }
    for (c, way) in chances() {
        assert!(source(&c).unwrap().contains(&format!("\n  {way} ")));
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_accepts_every_count() {
    questions().iter().for_each(|(c, ..)| certified(c));
    chances().iter().for_each(|(c, _)| certified(c));
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_rejects_another_count() {
    for (c, count, _) in questions().into_iter().skip(2).step_by(2) {
        let source = source(&c).unwrap();
        assert!(accepts(&source));
        let claim = "theorem certified : output.length = ";
        rejects(
            &source,
            &format!("{claim}{count}"),
            &format!("{claim}{count}0"),
        );
    }
}
