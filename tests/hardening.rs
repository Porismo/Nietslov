use nietslov::execute;
use serde_json::{json, Value};
use std::io::Write;
use std::process::{Command, Stdio};

fn cli(args: &[&str], stdin: Option<&str>) -> std::process::Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_nietslov"));
    cmd.args(args).stdout(Stdio::piped()).stderr(Stdio::piped());
    if stdin.is_some() {
        cmd.stdin(Stdio::piped());
    }
    let mut child = cmd.spawn().unwrap();
    if let Some(input) = stdin {
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
    }
    child.wait_with_output().unwrap()
}

#[test]
fn cli_verify_and_lean_source_accept_manifest_bound_objects() {
    let manifest = r#"
version: 1
given: {V: 1..4}
unknowns:
  color: {type: function, from: "subsets(V,2)", to: [0,1]}
constraints:
  - forall: {T: "subsets(V,3)"}
    require: "not all_equal(e in subsets(T,2): color(e))"
goal: {count: color}
"#;
    let out = cli(&["manifest", "-"], Some(manifest));
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let solved: Value = serde_json::from_slice(&out.stdout).unwrap();
    let payload = json!({
        "manifest": manifest,
        "certificate": solved["certificate"],
    })
    .to_string();

    let checked = cli(&["verify", "--verifier", "native", "-"], Some(&payload));
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let verdict: Value = serde_json::from_slice(&checked.stdout).unwrap();
    assert_eq!(verdict["valid"], true);
    assert_eq!(verdict["binding"], "against_input");

    let dup = cli(
        &["verify", "--verifier", "native", "-"],
        Some(
            &json!({
                "manifest": manifest,
                "certificate": solved["certificate"],
                "verifier": "native"
            })
            .to_string(),
        ),
    );
    assert!(!dup.status.success());

    let raw = cli(&["lean_source", "--raw", "-"], Some(&payload));
    assert!(
        raw.status.success(),
        "{}",
        String::from_utf8_lossy(&raw.stderr)
    );
    assert!(String::from_utf8_lossy(&raw.stdout).contains("theorem certified"));
}

#[test]
fn cli_rejects_duplicate_json_keys_in_non_manifest_requests() {
    let out = cli(
        &["construct", "-"],
        Some(r#"{"problem":"Evaluate 1+1","problem":"Evaluate 2+2"}"#),
    );
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("duplicate key"));

    let solved = execute(&json!({"operation":"construct","problem":"Evaluate 2+2"})).unwrap();
    let cert = serde_json::to_string(&solved["certificate"]).unwrap();
    let dup_inner = format!(
        r#"{{"certificate":{}}}"#,
        cert.replace(r#""value":"4""#, r#""value":"999","value":"4""#)
    );
    let out = cli(&["verify", "-"], Some(&dup_inner));
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("duplicate key"));

    let dup_outer = format!(
        r#"{{"certificate":{{"manifest":{{"version":1,"goal":{{"evaluate":"1"}}}}}},"certificate":{cert}}}"#
    );
    let out = cli(&["verify", "-"], Some(&dup_outer));
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("duplicate key"));
}

#[test]
fn max_extended_budget_reports_actual_work_for_tables_and_fraction_sums() {
    let big = usize::MAX;
    let m = execute(&json!({
        "operation": "manifest",
        "budget": big,
        "manifest": {"version": 1, "goal": {"evaluate": "1+1"}}
    }))
    .unwrap();
    assert_eq!(m["answer"]["value"], "2");
    assert!(m["work"].as_u64().unwrap() < 100, "work={}", m["work"]);

    let table = execute(&json!({
        "operation": "manifest",
        "budget": big,
        "manifest": {
            "version": 1,
            "tables": {"T": {"indices": ["n"], "rules": [{"value": 1}]}},
            "goal": {"evaluate": "T(0)"}
        }
    }))
    .unwrap();
    assert_eq!(table["answer"]["value"], "1");
    assert!(
        table["work"].as_u64().unwrap() < 100,
        "work={}",
        table["work"]
    );

    let frac = execute(&json!({
        "operation": "construct",
        "budget": big,
        "problem": "Count 1/u+1/v+1/w=1 over positive integers"
    }))
    .unwrap();
    assert_eq!(frac["answer"]["count"], "10");
    assert!(
        frac["work"].as_u64().unwrap() < 10_000,
        "work={}",
        frac["work"]
    );
}

#[test]
fn manifest_index_mod_requires_positive_modulus() {
    let err = execute(&json!({
        "operation": "compile_manifest",
        "manifest": {
            "version": 1,
            "unknowns": {"x": {"type": "function", "from": "1..mod(5,-3)", "to": "0..1"}},
            "goal": {"count": "x"}
        }
    }))
    .unwrap_err();
    assert!(err.contains("index"), "{err}");
}
