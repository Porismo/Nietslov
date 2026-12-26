//! The largest choice without a forbidden pair or triple.
use serde_json::{json, Value};
mod replay;
use replay::check;

/// Points on a ring of `n`, no two of them one of these steps apart.
fn ring(n: usize, steps: &[usize]) -> Value {
    let rules: Vec<Value> = (steps.iter())
        .map(|d| json!({"forall":{"i":"R"},"require":format!("x(i)+x(mod(i+{d},{n}))<=1")}))
        .collect();
    json!({"given":{"R":format!("0..{}",n-1)},
        "unknowns":{"x":{"type":"function","from":"R","to":"0..1"}},
        "constraints":rules,"goal":{"maximum":"sum(i in R: x(i))"}})
}
#[test]
fn rings_with_forbidden_steps() {
    // Steps 1, 4, 8 and 11 are the only ones allowed between two points.
    check(ring(12, &[2, 3, 5, 6]), "3");
    // Only squares apart: on five points one is, up to sign.
    check(ring(5, &[2]), "2");
    check(ring(9, &[1]), "4");
    check(ring(70, &[]), "70");
    check(ring(7, &[1, 2, 3]), "1");
}
#[test]
fn interval_optima_hold_at_their_exact_budget() {
    let n = 18;
    let s = (1..=n - 2)
        .map(|i| format!("x({})+x({})+x({})<=2", i + 1, i + 2, i))
        .collect::<Vec<_>>();
    let mut input = json!({"given":{"I":format!("1..{n}")},"unknowns":{"x":{"type":"function","from":"I","to":"0..1"}},"constraints":s,"goal":{"maximum":"sum(i in I: x(i))"}});
    check(input.clone(), "12");
    input["constraints"].as_array_mut().unwrap().remove(0);
    check(input, "13");
}
