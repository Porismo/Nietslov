//! Weighted finite spaces (`Domain::Weighted` / `[v:w,...]`), weighted discrete
//! random laws (`Law::Discrete`), and exact discrete-time Markov chains
//! (`Object::Markov`). Every result is checked against an independent exact
//! arithmetic oracle, verified natively, and checked for Lean export or
//! consistent refusal. Invalid chains/weights and tampered certificates must
//! be rejected.
use crate::{execute, Rational as Q, Result};
use num_traits::{One, Zero};
use serde_json::{json, Value};

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

/// Independent matrix-power oracle for k-step state distribution starting at `start`.
fn step_dist(p: &[Vec<Q>], start: usize, steps: usize) -> Vec<Q> {
    let n = p.len();
    let mut v = vec![Q::zero(); n];
    v[start] = Q::one();
    for _ in 0..steps {
        let mut next = vec![Q::zero(); n];
        for (i, vi) in v.iter().enumerate() {
            if vi.is_zero() {
                continue;
            }
            for (j, pij) in p[i].iter().enumerate() {
                next[j] += vi * pij;
            }
        }
        v = next;
    }
    v
}

/// Independent exact enumeration oracle for weighted finite choices.
fn enum_weighted(
    domains: &[&[(i64, Q)]],
    cond: impl Fn(&[i64]) -> bool,
    value: impl Fn(&[i64]) -> Q,
) -> Q {
    fn rec(
        idx: usize,
        domains: &[&[(i64, Q)]],
        chosen: &mut Vec<i64>,
        w: Q,
        cond: &impl Fn(&[i64]) -> bool,
        value: &impl Fn(&[i64]) -> Q,
        totals: &mut (Q, Q),
    ) {
        if idx == domains.len() {
            if cond(chosen) {
                totals.0 += &w * value(chosen);
                totals.1 += w;
            }
            return;
        }
        for (v, wv) in domains[idx] {
            chosen.push(*v);
            rec(idx + 1, domains, chosen, &w * wv, cond, value, totals);
            chosen.pop();
        }
    }
    let mut totals = (Q::zero(), Q::zero());
    rec(
        0,
        domains,
        &mut Vec::new(),
        Q::one(),
        &cond,
        &value,
        &mut totals,
    );
    totals.0 / totals.1
}

pub fn study() -> Result<Value> {
    let mut report = Vec::new();

    // 1. Absorbing Gambler's ruin chain (4 states).
    let gambler_p = vec![
        vec![q(1, 1), q(0, 1), q(0, 1), q(0, 1)],
        vec![q(2, 3), q(0, 1), q(1, 3), q(0, 1)],
        vec![q(0, 1), q(2, 3), q(0, 1), q(1, 3)],
        vec![q(0, 1), q(0, 1), q(0, 1), q(1, 1)],
    ];
    let gambler_rewards = [q(0, 1), q(2, 1), q(5, 1), q(0, 1)];
    let gambler_t2 = step_dist(&gambler_p, 1, 2);
    let gambler_t2_reward: Q = gambler_t2
        .iter()
        .zip(&gambler_rewards)
        .map(|(a, b)| a * b)
        .sum();
    let gambler_manifest = |goal: Value| {
        json!({
            "version": 1,
            "unknowns": {
                "chain": {
                    "type": "markov",
                    "states": ["S0", "S1", "S2", "S3"],
                    "start": "S1",
                    "transitions": [
                        [1, 0, 0, 0],
                        ["2/3", 0, "1/3", 0],
                        [0, "2/3", 0, "1/3"],
                        [0, 0, 0, 1]
                    ],
                    "rewards": [0, 2, 5, 0]
                }
            },
            "goal": goal
        })
    };

    // 2. Ergodic 2-state weather chain via `given` transition matrix.
    let weather_p = vec![vec![q(3, 4), q(1, 4)], vec![q(1, 2), q(1, 2)]];
    let weather_t3 = step_dist(&weather_p, 1, 3);
    let weather_manifest = |goal: Value| {
        json!({
            "version": 1,
            "given": {
                "P": {
                    "entries": [
                        ["3/4", "1/4"],
                        ["1/2", "1/2"]
                    ]
                }
            },
            "unknowns": {
                "w": {
                    "type": "markov",
                    "states": ["Sunny", "Rainy"],
                    "start": "Rainy",
                    "matrix": "P",
                    "rewards": [10, 1]
                }
            },
            "goal": goal
        })
    };

    // 3. 3-state chain with unreachable target and "before" event.
    let before_manifest = json!({
        "version": 1,
        "unknowns": {
            "m": {
                "type": "markov",
                "states": ["Start", "Mid", "Win", "Lose", "Island"],
                "start": "Start",
                "transitions": [
                    [0, "1/2", "1/4", "1/4", 0],
                    ["1/3", 0, "1/3", "1/3", 0],
                    [0, 0, 1, 0, 0],
                    [0, 0, 0, 1, 0],
                    [0, 0, 0, 0, 1]
                ]
            }
        },
        "goal": {"probability": "Win before Lose"}
    });
    // Start -> p0 = 1/2*p1 + 1/4; p1 = 1/3*p0 + 1/3 => p0 = 1/6*p0 + 1/6 + 1/4 = 1/6*p0 + 5/12 => 5/6*p0 = 5/12 => p0 = 1/2.
    let unreachable_manifest = json!({
        "version": 1,
        "unknowns": {
            "m": {
                "type": "markov",
                "states": ["Start", "Mid", "Win", "Lose", "Island"],
                "start": "Start",
                "transitions": [
                    [0, "1/2", "1/4", "1/4", 0],
                    ["1/3", 0, "1/3", "1/3", 0],
                    [0, 0, 1, 0, 0],
                    [0, 0, 0, 1, 0],
                    [0, 0, 0, 0, 1]
                ]
            }
        },
        "goal": {"probability": "Island"}
    });

    // 4. Weighted discrete random laws (with independent moment calculation).
    let x_law = [(q(0, 1), q(1, 2)), (q(1, 1), q(1, 3)), (q(3, 1), q(1, 6))];
    let y_law = [(q(-1, 1), q(1, 1)), (q(2, 1), q(3, 1))];
    let disc_e2 = {
        let mut num = Q::zero();
        let mut den = Q::zero();
        for (xv, xw) in &x_law {
            for (yv, yw) in &y_law {
                let s = xv + yv;
                let w = xw * yw;
                num += &w * &s * &s;
                den += w;
            }
        }
        num / den
    };
    let disc_var = {
        let mut m1 = Q::zero();
        let mut den = Q::zero();
        for (xv, xw) in &x_law {
            for (yv, yw) in &y_law {
                let w = xw * yw;
                m1 += &w * (xv + yv);
                den += w;
            }
        }
        let mean = m1 / den;
        &disc_e2 - &mean * &mean
    };
    let disc_exp_manifest = json!({
        "version": 1,
        "unknowns": {
            "x": {"discrete": [[0, "1/2"], [1, "1/3"], [3, "1/6"]]},
            "y": {"discrete": [[-1, 1], [2, 3]]}
        },
        "goal": {"expectation": "(x + y)^2"}
    });
    let disc_var_manifest = json!({
        "version": 1,
        "unknowns": {
            "x": {"discrete": [[0, "1/2"], [1, "1/3"], [3, "1/6"]]},
            "y": {"discrete": [[-1, 1], [2, 3]]}
        },
        "goal": {"evaluate": "expectation((x + y)^2) - expectation(x + y)^2"}
    });

    // 5. Weighted finite spaces (Manifest + direct Space, including >2^52 huge weights).
    let die = [(1, q(1, 1)), (2, q(2, 1)), (3, q(3, 1))];
    let coin = [(0, q(1, 4)), (1, q(3, 4))];
    let bayes_expected = enum_weighted(
        &[&die, &coin],
        |xs| xs[0] + xs[1] >= 3,
        |xs| if xs[0] == 3 { Q::one() } else { Q::zero() },
    );
    let x_dom = [(1, q(1, 1)), (2, q(2, 1)), (4, q(1, 1))];
    let y_dom = [(1, q(1, 1)), (3, q(3, 1))];
    let max_expected = enum_weighted(
        &[&x_dom, &y_dom],
        |_| true,
        |xs| Q::from_integer(xs[0].max(xs[1]).into()),
    );
    let big_w = Q::from_integer(crate::Int::from(10_000_000_000_000_000_000i128));
    let huge_a = [(1, Q::one()), (4, big_w.clone())];
    let huge_b = [(2, Q::one()), (5, Q::from_integer(2.into()))];
    let huge_expected = enum_weighted(
        &[&huge_a, &huge_b],
        |xs| xs[0] + xs[1] >= 3,
        |xs| Q::from_integer((xs[0] + xs[1]).into()),
    );

    let cases: Vec<(&str, Value, Option<Value>, String, bool)> = vec![
        (
            "gambler-prob-S3",
            json!({"operation": "manifest", "manifest": gambler_manifest(json!({"probability": "S3"}))}),
            Some(gambler_manifest(json!({"probability": "S3"}))),
            "1/7".into(),
            true,
        ),
        (
            "gambler-exp-steps",
            json!({"operation": "manifest", "manifest": gambler_manifest(json!({"expectation": "steps"}))}),
            Some(gambler_manifest(json!({"expectation": "steps"}))),
            "12/7".into(),
            true,
        ),
        (
            "gambler-exp-reward",
            json!({"operation": "manifest", "manifest": gambler_manifest(json!({"expectation": "reward"}))}),
            Some(gambler_manifest(json!({"expectation": "reward"}))),
            "33/7".into(),
            true,
        ),
        (
            "gambler-transient-prob",
            json!({"operation": "manifest", "manifest": gambler_manifest(json!({"probability": "at(2, S3)"}))}),
            Some(gambler_manifest(json!({"probability": "at(2, S3)"}))),
            gambler_t2[3].to_string(),
            true,
        ),
        (
            "gambler-transient-reward",
            json!({"operation": "manifest", "manifest": gambler_manifest(json!({"expectation": "at(2, reward)"}))}),
            Some(gambler_manifest(json!({"expectation": "at(2, reward)"}))),
            gambler_t2_reward.to_string(),
            true,
        ),
        (
            "weather-stationary-prob",
            json!({"operation": "manifest", "manifest": weather_manifest(json!({"find": "Sunny"}))}),
            Some(weather_manifest(json!({"find": "Sunny"}))),
            "2/3".into(),
            true,
        ),
        (
            "weather-stationary-reward",
            json!({"operation": "manifest", "manifest": weather_manifest(json!({"find": "reward"}))}),
            Some(weather_manifest(json!({"find": "reward"}))),
            "7".into(),
            true,
        ),
        (
            "weather-transient-prob",
            json!({"operation": "manifest", "manifest": weather_manifest(json!({"probability": "at(3, Sunny)"}))}),
            Some(weather_manifest(json!({"probability": "at(3, Sunny)"}))),
            weather_t3[0].to_string(),
            true,
        ),
        (
            "weather-hitting-time",
            json!({"operation": "manifest", "manifest": weather_manifest(json!({"expectation": "steps(Sunny)"}))}),
            Some(weather_manifest(json!({"expectation": "steps(Sunny)"}))),
            "2".into(),
            true,
        ),
        (
            "markov-before-event",
            json!({"operation": "manifest", "manifest": before_manifest}),
            Some(before_manifest),
            "1/2".into(),
            true,
        ),
        (
            "markov-unreachable-target",
            json!({"operation": "manifest", "manifest": unreachable_manifest}),
            Some(unreachable_manifest),
            "0".into(),
            true,
        ),
        (
            "discrete-law-second-moment",
            json!({"operation": "manifest", "manifest": disc_exp_manifest}),
            Some(disc_exp_manifest),
            disc_e2.to_string(),
            true,
        ),
        (
            "discrete-law-variance",
            json!({"operation": "manifest", "manifest": disc_var_manifest}),
            Some(disc_var_manifest),
            disc_var.to_string(),
            true,
        ),
        (
            "weighted-bayes-manifest",
            json!({
                "operation": "manifest",
                "manifest": {
                    "version": 1,
                    "unknowns": {
                        "die": {"values": [1, 2, 3], "weights": [1, 2, 3]},
                        "coin": {"values": [0, 1], "weights": ["1/4", "3/4"]}
                    },
                    "constraints": ["die + coin >= 3"],
                    "goal": {"probability": "die = 3"}
                }
            }),
            Some(json!({
                "version": 1,
                "unknowns": {
                    "die": {"values": [1, 2, 3], "weights": [1, 2, 3]},
                    "coin": {"values": [0, 1], "weights": ["1/4", "3/4"]}
                },
                "constraints": ["die + coin >= 3"],
                "goal": {"probability": "die = 3"}
            })),
            bayes_expected.to_string(),
            false,
        ),
        (
            "weighted-max-expectation",
            json!({
                "operation": "manifest",
                "manifest": {
                    "version": 1,
                    "unknowns": {
                        "x": {"values": [1, 2, 4], "weights": [1, 2, 1]},
                        "y": {"values": [1, 3], "weights": [1, 3]}
                    },
                    "goal": {"expectation": "max(x, y)"}
                }
            }),
            Some(json!({
                "version": 1,
                "unknowns": {
                    "x": {"values": [1, 2, 4], "weights": [1, 2, 1]},
                    "y": {"values": [1, 3], "weights": [1, 3]}
                },
                "goal": {"expectation": "max(x, y)"}
            })),
            max_expected.to_string(),
            false,
        ),
        (
            "weighted-huge-weight-fallback",
            json!({
                "operation": "construct",
                "problem": "Space a in [1:1,4:10000000000000000000]; b in [2:1,5:2]; where a+b>=3; expectation a+b"
            }),
            None,
            huge_expected.to_string(),
            false,
        ),
    ];

    for (name, request, manifest, expected, expect_lean) in cases {
        let out = execute(&request)?;
        if out["status"] != "found" {
            return Err(format!("{name}: expected found, got {out}"));
        }
        let got = out["answer"]["value"]
            .as_str()
            .ok_or_else(|| format!("{name}: missing answer value"))?;
        if got != expected {
            return Err(format!("{name}: expected {expected}, got {got}"));
        }
        let cert = out["certificate"].clone();
        let mut verify_req = json!({"operation": "verify", "certificate": cert});
        let mut lean_req = json!({"operation": "lean_source", "certificate": cert});
        if let Some(m) = manifest {
            verify_req["manifest"] = m.clone();
            lean_req["manifest"] = m;
        }
        let ver = execute(&verify_req)?;
        if ver["valid"] != true {
            return Err(format!("{name}: native verification failed: {ver}"));
        }
        let lean_res = execute(&lean_req);
        let has_lean = lean_res.is_ok();
        if has_lean != expect_lean {
            return Err(format!(
                "{name}: expected lean={expect_lean}, got {lean_res:?}"
            ));
        }
        if let Err(err) = &lean_res {
            if !err.contains("no Lean export") {
                return Err(format!("{name}: unexpected Lean refusal: {err}"));
            }
        }
        report.push(json!({
            "name": name,
            "value": got,
            "verified": true,
            "lean_export": has_lean,
            "work": out["work"],
        }));
    }

    // Negative controls: invalid row sums, infinite hitting time, non-positive weights, unsupported sum/count.
    let bad_requests = [
        (
            "non-stochastic-row",
            json!({
                "operation": "manifest",
                "manifest": {
                    "version": 1,
                    "unknowns": {
                        "c": {
                            "type": "markov",
                            "states": ["A", "B"],
                            "start": "A",
                            "transitions": [["1/2", "1/3"], [0, 1]]
                        }
                    },
                    "goal": {"probability": "B"}
                }
            }),
        ),
        (
            "infinite-hitting-time",
            json!({
                "operation": "manifest",
                "manifest": {
                    "version": 1,
                    "unknowns": {
                        "c": {
                            "type": "markov",
                            "states": ["A", "B", "Trap"],
                            "start": "A",
                            "transitions": [[0, "1/2", "1/2"], [0, 1, 0], [0, 0, 1]]
                        }
                    },
                    "goal": {"expectation": "steps(B)"}
                }
            }),
        ),
        (
            "nonpositive-discrete-weight",
            json!({
                "operation": "manifest",
                "manifest": {
                    "version": 1,
                    "unknowns": {"x": {"discrete": [[0, 0], [1, 1]]}},
                    "goal": {"expectation": "x"}
                }
            }),
        ),
        (
            "weighted-space-sum-rejected",
            json!({"operation": "construct", "problem": "Space x in [1:2,2:3]; sum x"}),
        ),
        (
            "weighted-space-count-rejected",
            json!({"operation": "construct", "problem": "Space x in [1:2,2:3]; count"}),
        ),
    ];
    let mut rejected = Vec::new();
    for (name, req) in bad_requests {
        let reason = match execute(&req) {
            Err(err) => err,
            Ok(v) if v["status"] == "unknown" && v["certificate"].is_null() => {
                v["reason"].as_str().unwrap_or("rejected").to_owned()
            }
            Ok(v) => {
                return Err(format!(
                    "{name}: invalid request unexpectedly succeeded with {v}"
                ))
            }
        };
        rejected.push(json!({"name": name, "error": reason}));
    }

    Ok(json!({
        "cases": report,
        "rejected": rejected,
    }))
}
