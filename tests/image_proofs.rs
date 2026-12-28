//! Lean proofs for images that leave out finitely many values and for images
//! under conditions on the unknowns.
use serde_json::json;

#[path = "common/proofs.rs"]
mod proofs;
use proofs::{accepts, answer, certified, rejects, solved, source, space};

/// Each with a part of its theorem, and a change that gives another image.
fn questions() -> [(&'static str, &'static str, [&'static str; 2]); 6] {
    [
        // The square of a divisor cancels, and two divisors must not vanish.
        (
            "Image x given (x-4)^2*y=x-4; (x+1)*z=1",
            "↔ t ≠ (-1 : K) := by",
            ["x+1", "x+2"],
        ),
        (
            "Image s given (s+2)^2*a=1; (3*s-7)*b=2",
            "↔ t ≠ (-2 : K) ∧ t ≠ (7/3 : K) := by",
            ["(s+2)^2*a=1", "(s+2)^2*a=0"],
        ),
        ("Image u given u^3*w=5*u^3", "↔ True := by", ["5*u^3", "5"]),
        // Some of the solutions do not meet the condition.
        (
            "Image t^2+2 given (3*t-2)^2*(3*t+2)*(t-5)=0; t>0",
            " = (22/9 : K) ∨ ((v0 ^ 2) + (2 : K)) = (27 : K) := by",
            ["t>0", "t>1"],
        ),
        (
            "Image x given (x^2+x+1)*(x-1)*(x+3)=0; x!=1; x<=4",
            "v0 = (-3 : K) := by",
            ["x!=1", "x!=2"],
        ),
        (
            "Image t given (3*t-2)^2*(3*t+2)*(t-5)=0; t*t<4/9",
            "→ False := by",
            ["t*t<4/9", "t*t<=4/9"],
        ),
    ]
}

#[test]
fn the_proof_states_the_question_and_the_image() {
    for (question, claim, _) in questions() {
        let source = source(&solved(&space(question))).unwrap();
        let theorem = source.split("theorem certified ").nth(1).unwrap();
        assert!(theorem.contains(claim), "{question}: {theorem}");
    }
}

#[test]
fn an_altered_certificate_has_no_proof() {
    for (question, _, [part, change]) in questions() {
        let c = solved(&space(question));
        for list in ["values", "excluded"] {
            let mut other = c.clone();
            if let Some(values) = answer(&mut other)[list].as_array_mut() {
                values.push(json!("1/7"));
                assert!(source(&other).is_err(), "{question}: {list}");
            }
        }
        let mut other = c;
        other["problem"] = json!(question.replace(part, change));
        assert!(source(&other).is_err(), "{question}: {change}");
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_accepts_every_image_and_rejects_altered_ones() {
    for (question, ..) in questions() {
        certified(&solved(&space(question)));
    }
    for (question, part, change) in [
        (questions()[0].0, "↔ t ≠ (-1 : K)", "↔ t ≠ (-2 : K)"),
        (questions()[3].0, "= (27 : K) := by", "= (28 : K) := by"),
    ] {
        let source = source(&solved(&space(question))).unwrap();
        assert!(accepts(&source), "{question}");
        rejects(&source, part, change);
    }
}
