//! Whether a proof can be exported is a property of the certificate.
//! The answer cannot depend on the Lean installed on this machine.
use nietslov::{execute, lean};
use serde_json::{json, Value};
use std::{
    io::Write,
    process::{Command, Stdio},
};

#[path = "common/worked.rs"]
mod worked;

fn solved(request: &Value) -> Value {
    let found = execute(request).unwrap();
    assert_eq!(found["status"], "found", "{request}");
    found["certificate"].clone()
}

// Ask for a Lean check on a machine that has no Lean.
fn refusal(certificate: &Value) -> String {
    let request = json!({"operation":"verify","verifier":"lean","certificate":certificate});
    let mut child = Command::new(env!("CARGO_BIN_EXE_nietslov"))
        .arg("agent")
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(request.to_string().as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    let reply: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(reply["ok"], false, "{reply}");
    reply["error"].as_str().unwrap().into()
}

#[test]
fn a_bound_on_averages_says_it_has_no_export() {
    let request = json!({"operation":"manifest","budget":1000000,"manifest":{"version":1,
        "given":{"J":"1..13"},"unknowns":{"w":{"type":"vectors","count":13,"dimension":12}},
        "constraints":[{"forall":{"a":"J"},"require":"norm2(w(a))=3"},
            {"forall":{"a":"J","b":"J"},"where":"b>a","require":"distance2(w(a),w(b))>0"}],
        "goal":{"minimum":"sum(a in J,b in J where b>a: 1/distance2(w(a),w(b)))"}}});
    let c = solved(&request);
    assert_eq!(c["proof"]["answer"]["value"], "12");
    let native = json!({"operation":"verify","certificate":c,"budget":1000000});
    assert_eq!(execute(&native).unwrap()["valid"], true);
    let expected = "a bound on averages has no Lean export";
    let source = json!({"operation":"lean_source","certificate":c});
    assert_eq!(execute(&source).unwrap_err(), expected);
    assert_eq!(refusal(&c), expected);
}

#[test]
fn a_missing_lean_is_reported_only_where_lean_could_help() {
    let c = solved(&json!({"operation":"construct",
        "problem":"Model real x,y; x^2+y^2<=1; minimum x+y"}));
    assert_eq!(refusal(&c), "an irrational best value has no Lean export");
    // The proof of this one is a plain identity.
    let c = solved(&worked::request("products-with-a-given-sum"));
    assert!(refusal(&c).contains(lean::TOOLCHAIN.trim()));
    // Native replay never stands in for the pinned Lean.
    let mut c =
        solved(&json!({"operation":"construct","problem":"Determine (r+s)^2 given r+s=13"}));
    assert!(refusal(&c).contains(lean::TOOLCHAIN.trim()));
    c["answer"]["value"] = json!("170");
    assert_eq!(refusal(&c), "answer does not follow");
}

#[test]
fn a_refusal_does_not_wait_for_a_replay() {
    let names: Vec<_> = (1..=24i64).map(|i| (i.pow(5), format!("x{i}"))).collect();
    let half = names.iter().map(|(p, _)| p).sum::<i64>() / 2;
    let sum: Vec<_> = names.iter().map(|(p, x)| format!("{p}*{x}")).collect();
    let names: Vec<_> = names.into_iter().map(|(_, x)| x).collect();
    let split = json!({"operation":"construct","problem":format!(
        "Space {} in 0..1; where {}={half}; count", names.join(","), sum.join("+"))});
    for (request, reason) in [
        (
            worked::request("markov-triples"),
            "several long ranges have no Lean export",
        ),
        (
            worked::request("largest-determinant-of-bits"),
            "factored search has no Lean export",
        ),
        (split, "Lean table limit"),
        // This table has a proof, so its replay comes first.
        (worked::request("trees-on-five-points"), "budget exhausted"),
    ] {
        let c = solved(&request);
        // One unit of work is too little to replay any of these answers.
        let mut request = json!({"operation":"verify","certificate":c,"budget":1});
        assert_eq!(execute(&request).unwrap_err(), "budget exhausted");
        request["operation"] = json!("lean_source");
        assert_eq!(execute(&request).unwrap_err(), reason);
    }
}
