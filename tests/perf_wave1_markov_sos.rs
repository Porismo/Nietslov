use nietslov::{
    execute,
    goal::{discover, Answer, DEFAULT_BUDGET},
    lean, Int,
};
use serde_json::{json, Value};

fn birth_death(n: usize, goal: Value) -> Value {
    let states: Vec<String> = (0..n).map(|i| format!("S{i}")).collect();
    let mut transitions = vec![vec![json!(0); n]; n];
    transitions[0][0] = json!("2/3");
    transitions[0][1] = json!("1/3");
    transitions[n - 1][n - 2] = json!("2/3");
    transitions[n - 1][n - 1] = json!("1/3");
    for (i, row) in transitions.iter_mut().enumerate().take(n - 1).skip(1) {
        row[i - 1] = json!("2/3");
        row[i + 1] = json!("1/3");
    }
    json!({
        "version": 1,
        "unknowns": {
            "chain": {
                "type": "markov",
                "states": states,
                "start": "S0",
                "transitions": transitions,
            }
        },
        "goal": goal
    })
}

#[test]
fn large_markov_chains_scale_past_width_63_and_preserve_honest_lean_boundary() {
    // 1. 80-state birth-death stationary chain (previously failed above WIDTH=63 & denom>10^9).
    let n = 80u32;
    let m = birth_death(n as usize, json!({"find": "stationary(S0)"}));
    let out = execute(&json!({"operation": "manifest", "manifest": m})).unwrap();
    assert_eq!(out["status"], "found");
    let expected = format!(
        "{}/{}",
        Int::from(1u8) << (n - 1),
        (Int::from(1u8) << n) - Int::from(1u8)
    );
    assert_eq!(out["answer"]["value"], expected);
    assert_eq!(
        execute(&json!({
            "operation": "verify",
            "certificate": out["certificate"],
            "manifest": m
        }))
        .unwrap()["valid"],
        true
    );
    // Honest trust boundary: direct-evaluated large Markov chains report "no Lean export".
    let err = execute(&json!({
        "operation": "lean_source",
        "certificate": out["certificate"],
        "manifest": m
    }))
    .unwrap_err();
    assert!(err.contains("no Lean export"), "unexpected error: {err}");

    // 2. Large-step transient Markov probability at(200, S0) on 2-state chain.
    let two_state = json!({
        "version": 1,
        "unknowns": {
            "c": {
                "type": "markov",
                "states": ["A", "B"],
                "start": "A",
                "transitions": [["1/2", "1/2"], ["1/2", "1/2"]]
            }
        },
        "goal": {"probability": "at(200, A)"}
    });
    let out = execute(&json!({"operation": "manifest", "manifest": two_state})).unwrap();
    assert_eq!(out["answer"]["value"], "1/2");
    assert_eq!(
        execute(&json!({
            "operation": "verify",
            "certificate": out["certificate"],
            "manifest": two_state
        }))
        .unwrap()["valid"],
        true
    );
}

#[test]
fn big_weighted_spaces_and_nullstellensatz_refutation_avoid_exponential_fallbacks() {
    // 16 binary variables with 10^20 weights: previously hit 2^16 Graph::listed.
    let vars: Vec<String> = (0..16)
        .map(|i| format!("x{i} in [0:1,1:100000000000000000000]"))
        .collect();
    let sum_expr: String = (0..16)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join("+");
    let q = format!("Space {}; expectation {sum_expr}", vars.join("; "));
    let d = discover(&q, DEFAULT_BUDGET);
    let c = d.certificate.unwrap();
    assert!(c.verify());
    assert!(d.work < 200, "expected fast DP work, got {}", d.work);
    assert_eq!(
        c.answer,
        Answer::Value {
            value: "1600000000000000000000/100000000000000000001".into()
        }
    );

    // Nonlinear Nullstellensatz refutes inconsistent equalities even with inequalities present.
    let q2 = "Model real x,y; x*y=1; x^2*y=2; x*y^2=3; x>=0; y>=0; impossible";
    let d2 = discover(q2, DEFAULT_BUDGET);
    let c2 = d2.certificate.unwrap();
    assert_eq!(c2.answer, Answer::Empty);
    assert!(c2.verify());
    assert!(
        d2.work < 200,
        "expected fast Nullstellensatz, got {}",
        d2.work
    );
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_accepts_wave1_elevated_proofs() {
    // 1. 10-state birth-death chain fits Model (<= 16 states) and verifies in Lean via Dixon express!
    let m10 = birth_death(10, json!({"find": "stationary(S0)"}));
    let out = execute(&json!({"operation": "manifest", "manifest": m10})).unwrap();
    assert_eq!(out["answer"]["value"], "512/1023");
    let ver = execute(&json!({
        "operation": "verify",
        "verifier": "lean",
        "certificate": out["certificate"],
        "manifest": m10
    }))
    .unwrap();
    assert_eq!(ver["valid"], true);

    // 2. Positivstellensatz refutation with inequalities verifies in Lean 4.37.1.
    let d = discover(
        "Model real x,y; x^2+y^2=1; x^2+x*y+y^2=3; x>=0; y>=0; impossible",
        DEFAULT_BUDGET,
    );
    let c = d.certificate.unwrap();
    assert!(c.verify());
    assert!(lean::verify_goal(&c).unwrap());
}
