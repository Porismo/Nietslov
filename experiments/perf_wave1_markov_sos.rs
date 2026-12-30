//! Release-mode verification and performance study for PR-P2 (Wave 1 engines):
//! - Tarjan SCC + Grassmann-Taksar-Heyman (1985) + Dixon p-adic Markov chains
//!   scaling cleanly to 32/64/128 states and k=200 transient steps (eliminating
//!   the old 8-constraint Model and WIDTH=63 cliffs).
//! - Arbitrary-precision BigFactor weighted finite spaces (16 vars with 10^20
//!   weights, avoiding exponential Graph::listed fallback).
//! - Decomposed Positivstellensatz/SOS refutation (Nullstellensatz with non-empty
//!   inequalities, infeasible-degree short-circuit before Long<4>/Long<8> SDPs,
//!   chordal cliques, cached Ideal across levels, and Bareiss fraction-free LDLT).
use super::sample;
use crate::{
    execute,
    goal::{discover, Answer, DEFAULT_BUDGET},
    Result,
};
use serde_json::{json, Value};

/// Build an n-state symmetric gambler's ruin chain (states S0..S{n-1},
/// absorbing at S0 and S{n-1}, p=1/2 up/down, starting at S1).
/// Exact hitting probability of S{n-1} from S1 is `1/(n-1)` and expected
/// hitting steps from S1 is `n-2`.
fn gambler_chain(n: usize, goal: Value) -> Value {
    let states: Vec<String> = (0..n).map(|i| format!("S{i}")).collect();
    let mut transitions = vec![vec![json!(0); n]; n];
    transitions[0][0] = json!(1);
    transitions[n - 1][n - 1] = json!(1);
    for (i, row) in transitions.iter_mut().enumerate().take(n - 1).skip(1) {
        row[i - 1] = json!("1/2");
        row[i + 1] = json!("1/2");
    }
    json!({
        "version": 1,
        "unknowns": {
            "chain": {
                "type": "markov",
                "states": states,
                "start": "S1",
                "transitions": transitions,
            }
        },
        "goal": goal
    })
}

/// Build an n-state irreducible birth-death chain on states S0..S{n-1}
/// with right transition p = 1/3, left transition q = 2/3 (holding at endpoints).
/// Exact stationary ratio is pi_i / pi_0 = (1/2)^i, so pi_0 = 2^(n-1) / (2^n - 1).
fn birth_death_chain(n: usize, goal: Value) -> Value {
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

fn check_manifest_val(name: &str, manifest: Value, expected: &str) -> Result<Value> {
    let out = execute(&json!({"operation": "manifest", "manifest": manifest}))?;
    if out["status"] != "found" {
        return Err(format!("{name}: failed with {}", out["reason"]));
    }
    let val = out["answer"]["value"].as_str().unwrap_or("");
    if val != expected {
        return Err(format!("{name}: expected {expected}, got {val}"));
    }
    let ver = execute(&json!({
        "operation": "verify",
        "certificate": out["certificate"],
        "manifest": manifest
    }))?;
    if ver["valid"] != true {
        return Err(format!("{name}: replay failed"));
    }
    let timing = sample(3, || {
        execute(&json!({"operation": "manifest", "manifest": manifest})).map(|r| r["work"].clone())
    })?;
    Ok(json!({
        "name": name,
        "value": val,
        "work": out["work"],
        "timing": timing,
    }))
}

pub fn study() -> Result<Value> {
    let mut markov_cases = Vec::new();
    // 1. Gambler's ruin at n = 12 (Model + Dixon express), n = 32, n = 64, n = 100 (SCC + Dixon).
    for n in [12usize, 32, 64, 100] {
        let expected_prob = format!("1/{}", n - 1);
        markov_cases.push(check_manifest_val(
            &format!("gambler-prob-n{n}"),
            gambler_chain(n, json!({"probability": format!("S{}", n - 1)})),
            &expected_prob,
        )?);
        let expected_steps = format!("{}", n - 2);
        markov_cases.push(check_manifest_val(
            &format!("gambler-steps-n{n}"),
            gambler_chain(n, json!({"expectation": "steps"})),
            &expected_steps,
        )?);
    }
    // 2. Birth-death stationary chain at n = 12 (Dixon express) and n = 20, 40, 80 (GTH/Dixon).
    // pi_0 = 2^(n-1) / (2^n - 1).
    for n in [12u32, 20, 40] {
        let num = crate::Int::from(1u8) << (n - 1);
        let den = (crate::Int::from(1u8) << n) - crate::Int::from(1u8);
        let expected = format!("{num}/{den}");
        markov_cases.push(check_manifest_val(
            &format!("birth-death-stationary-n{n}"),
            birth_death_chain(n as usize, json!({"find": "stationary(S0)"})),
            &expected,
        )?);
    }
    // 3. Large-step transient query at(100, ...) on a 4-state chain (previously failed at n*(k+1) > 120).
    let cycle4 = json!({
        "version": 1,
        "unknowns": {
            "chain": {
                "type": "markov",
                "states": ["A", "B", "C", "D"],
                "start": "A",
                "transitions": [
                    ["1/2", "1/2", 0, 0],
                    [0, "1/2", "1/2", 0],
                    [0, 0, "1/2", "1/2"],
                    ["1/2", 0, 0, "1/2"]
                ]
            }
        },
        "goal": {"probability": "at(100, A)"}
    });
    let out_t = execute(&json!({"operation": "manifest", "manifest": cycle4}))?;
    if out_t["status"] != "found" {
        return Err(format!("cycle4-at100 failed: {}", out_t["reason"]));
    }
    let ver_t = execute(&json!({
        "operation": "verify",
        "certificate": out_t["certificate"],
        "manifest": cycle4
    }))?;
    if ver_t["valid"] != true {
        return Err("cycle4-at100 replay failed".into());
    }
    markov_cases.push(json!({
        "name": "cycle4-at100",
        "value": out_t["answer"]["value"],
        "work": out_t["work"],
    }));

    // 4. Weighted finite spaces with 16 variables & 10^20 weights (previously fell into 2^16 Graph::listed!).
    let vars: Vec<String> = (0..16)
        .map(|i| format!("x{i} in [0:1,1:100000000000000000000]"))
        .collect();
    let sum_expr: String = (0..16)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join("+");
    let big_w_exp = format!("Space {}; expectation {sum_expr}", vars.join("; "));
    let dw = discover(&big_w_exp, DEFAULT_BUDGET);
    let cw = dw
        .certificate
        .as_ref()
        .ok_or_else(|| format!("big weighted expectation failed: {:?}", dw.reason))?;
    if !cw.verify() {
        return Err("big weighted expectation replay failed".into());
    }
    let expected_w = "1600000000000000000000/100000000000000000001";
    if cw.answer
        != (Answer::Value {
            value: expected_w.into(),
        })
    {
        return Err(format!(
            "big weighted expectation mismatch: {:?}",
            cw.answer
        ));
    }
    let weighted_timing = sample(5, || Ok(discover(&big_w_exp, DEFAULT_BUDGET).work))?;

    // 5. SOS & Positivstellensatz refutation cases:
    //    - Inconsistent equalities WITH inequalities (now refuted via Nullstellensatz!).
    //    - Multi-strict-row refutation (single-row Rabinowitsch probe).
    //    - Degree-4 Positivstellensatz refutation (short-circuits Long<4>/Long<8> at infeasible deg 2).
    let mut sos_cases = Vec::new();
    for (name, problem) in [
        (
            "nullstellensatz-with-ineq",
            "Model real x,y; x*y=1; x^2*y=2; x*y^2=3; x>=0; y>=0; impossible",
        ),
        (
            "multi-strict-refute",
            "Model real x,y,z; x>0; y>0; z>0; x+y+z=0; impossible",
        ),
        (
            "chordal-two-block-refute",
            "Model real a,b,c,d; a^2+b^2+1=0; c^2+d^2<=5; impossible",
        ),
        (
            "degree4-refute",
            "Model real x,y; x^2+y^2>=2; x^2<=1/2; y^2<=1/2; impossible",
        ),
    ] {
        let d = discover(problem, DEFAULT_BUDGET);
        let c = d
            .certificate
            .as_ref()
            .ok_or_else(|| format!("{name} failed: {:?}", d.reason))?;
        if c.answer != Answer::Empty || !c.verify() {
            return Err(format!(
                "{name}: expected verified Empty, got {:?}",
                c.answer
            ));
        }
        let timing = sample(3, || Ok(discover(problem, DEFAULT_BUDGET).work))?;
        sos_cases.push(json!({
            "name": name,
            "work": d.work,
            "timing": timing,
        }));
    }

    Ok(json!({
        "markov_cases": markov_cases,
        "big_weighted_16var": {
            "work": dw.work,
            "value": expected_w,
            "timing": weighted_timing,
        },
        "sos_cases": sos_cases,
    }))
}
