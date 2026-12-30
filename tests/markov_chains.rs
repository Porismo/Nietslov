use nietslov::execute;
use serde_json::{json, Value};

fn gambler_manifest(goal: Value) -> Value {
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
}

fn weather_manifest(goal: Value) -> Value {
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
            "weather": {
                "type": "markov",
                "states": ["Sunny", "Rainy"],
                "start": "Rainy",
                "matrix": "P",
                "rewards": [10, 1]
            }
        },
        "goal": goal
    })
}

#[test]
fn markov_chains_verify_and_reject_tampering() {
    let cases = [
        (gambler_manifest(json!({"probability": "S3"})), "1/7"),
        (
            gambler_manifest(json!({"probability": "S3 before S0"})),
            "1/7",
        ),
        (gambler_manifest(json!({"probability": "at(2, S3)"})), "1/9"),
        (gambler_manifest(json!({"expectation": "steps"})), "12/7"),
        (gambler_manifest(json!({"expectation": "reward"})), "33/7"),
        (
            gambler_manifest(json!({"expectation": "at(2, reward)"})),
            "4/9",
        ),
        (weather_manifest(json!({"find": "Sunny"})), "2/3"),
        (
            weather_manifest(json!({"find": "stationary(Rainy)"})),
            "1/3",
        ),
        (weather_manifest(json!({"find": "reward"})), "7"),
        (weather_manifest(json!({"find": "3*Sunny - Rainy"})), "5/3"),
        (
            weather_manifest(json!({"probability": "at(3, Sunny)"})),
            "21/32",
        ),
        (
            weather_manifest(json!({"expectation": "steps(Sunny)"})),
            "2",
        ),
    ];
    for (manifest, expected) in cases {
        let out = execute(&json!({"operation": "manifest", "manifest": manifest})).unwrap();
        assert_eq!(out["status"], "found");
        assert_eq!(out["answer"]["value"], expected);
        let ver = execute(&json!({
            "operation": "verify",
            "certificate": out["certificate"],
            "manifest": manifest
        }))
        .unwrap();
        assert_eq!(ver["valid"], true);
        let lean = execute(&json!({
            "operation": "lean_source",
            "certificate": out["certificate"],
            "manifest": manifest
        }))
        .unwrap();
        assert!(lean.as_str().unwrap().contains("theorem certified"));
    }

    // Tampered answer value must fail native verification.
    let m = gambler_manifest(json!({"probability": "S3"}));
    let mut cert =
        execute(&json!({"operation": "manifest", "manifest": m})).unwrap()["certificate"].clone();
    cert["proof"]["answer"]["value"] = json!("2/7");
    let ver = execute(&json!({"operation": "verify", "certificate": cert, "manifest": m})).unwrap();
    assert_eq!(ver["valid"], false);
}

#[test]
fn weighted_spaces_and_discrete_laws_verify() {
    let disc = json!({
        "version": 1,
        "unknowns": {
            "x": {"discrete": [[0, "1/2"], [1, "1/3"], [3, "1/6"]]},
            "y": {"discrete": [[-1, 1], [2, 3]]}
        },
        "goal": {"expectation": "(x + y)^2"}
    });
    let out = execute(&json!({"operation": "manifest", "manifest": disc})).unwrap();
    assert_eq!(out["answer"]["value"], "43/6");
    let ver = execute(&json!({
        "operation": "verify",
        "certificate": out["certificate"],
        "manifest": disc
    }))
    .unwrap();
    assert_eq!(ver["valid"], true);
    let lean = execute(&json!({
        "operation": "lean_source",
        "certificate": out["certificate"],
        "manifest": disc
    }))
    .unwrap();
    assert!(lean.as_str().unwrap().contains(".discrete ["));

    // Weighted manifest with conditioning + huge-weight fallback.
    let w_prob = json!({
        "version": 1,
        "unknowns": {
            "die": {"values": [1, 2, 3], "weights": [1, 2, 3]},
            "coin": {"values": [0, 1], "weights": ["1/4", "3/4"]}
        },
        "constraints": ["die + coin >= 3"],
        "goal": {"probability": "die = 3"}
    });
    let out = execute(&json!({"operation": "manifest", "manifest": w_prob})).unwrap();
    assert_eq!(out["answer"]["value"], "2/3");
    assert_eq!(
        execute(&json!({
            "operation": "verify",
            "certificate": out["certificate"],
            "manifest": w_prob
        }))
        .unwrap()["valid"],
        true
    );
    let err = execute(&json!({
        "operation": "lean_source",
        "certificate": out["certificate"],
        "manifest": w_prob
    }))
    .unwrap_err();
    assert!(err.contains("no Lean export"), "unexpected error: {err}");

    // Huge weights > 2^52 fall back cleanly to exact BigRational enumeration.
    let huge = execute(&json!({
        "operation": "construct",
        "problem": "Space a in [1:1,4:10000000000000000000]; b in [2:1,5:2]; expectation a+b"
    }))
    .unwrap();
    assert_eq!(huge["status"], "found");
    assert_eq!(
        execute(&json!({"operation": "verify", "certificate": huge["certificate"]})).unwrap()
            ["valid"],
        true
    );
}

#[test]
#[ignore = "requires Lean 4.37.1"]
fn markov_chains_and_discrete_laws_verify_in_lean() {
    let manifests = [
        gambler_manifest(json!({"probability": "S3"})),
        gambler_manifest(json!({"expectation": "steps"})),
        gambler_manifest(json!({"expectation": "reward"})),
        gambler_manifest(json!({"probability": "at(2, S3)"})),
        weather_manifest(json!({"find": "Sunny"})),
        weather_manifest(json!({"find": "reward"})),
        json!({
            "version": 1,
            "unknowns": {
                "x": {"discrete": [[0, "1/2"], [1, "1/3"], [3, "1/6"]]},
                "y": {"discrete": [[-1, 1], [2, 3]]}
            },
            "goal": {"expectation": "(x + y)^2"}
        }),
        json!({
            "version": 1,
            "unknowns": {
                "x": {"discrete": [[0, "1/2"], [1, "1/3"], [3, "1/6"]]},
                "y": {"discrete": [[-1, 1], [2, 3]]}
            },
            "goal": {"evaluate": "expectation((x + y)^2) - expectation(x + y)^2"}
        }),
    ];
    for manifest in manifests {
        let out = execute(&json!({"operation": "manifest", "manifest": manifest})).unwrap();
        assert_eq!(out["status"], "found", "manifest failed: {manifest}");
        let ver = execute(&json!({
            "operation": "verify",
            "verifier": "lean",
            "certificate": out["certificate"],
            "manifest": manifest
        }))
        .unwrap_or_else(|e| panic!("Lean failed on {manifest}: {e}"));
        assert_eq!(ver["valid"], true, "Lean rejected {manifest}: {ver}");
    }
}
