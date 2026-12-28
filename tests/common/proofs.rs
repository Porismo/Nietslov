//! Ask, export and hand the text to the pinned Lean.
#![allow(dead_code)]
use nietslov::{execute, lean};
use serde_json::{json, Value};
use std::{
    io::Write,
    process::{Command, Stdio},
};

pub fn space(problem: &str) -> Value {
    json!({"operation":"construct","problem":problem})
}

pub fn manifest(manifest: Value) -> Value {
    json!({"operation":"manifest","manifest":manifest,"budget":1000000})
}

/// The certificate of an answer.
pub fn solved(request: &Value) -> Value {
    let found = execute(request).unwrap();
    assert_eq!(found["status"], "found", "{request}: {}", found["reason"]);
    found["certificate"].clone()
}

pub fn source(certificate: &Value) -> Result<String, String> {
    let reply = execute(&json!({"operation":"lean_source","certificate":certificate}))?;
    Ok(reply.as_str().unwrap().into())
}

/// The answer sits deeper in the certificate of a manifest.
pub fn answer(certificate: &mut Value) -> &mut Value {
    match certificate.get("proof").is_some() {
        true => &mut certificate["proof"]["answer"],
        false => &mut certificate["answer"],
    }
}

pub fn accepts(source: &str) -> bool {
    let mut child = Command::new("lean")
        .env("ELAN_TOOLCHAIN", lean::TOOLCHAIN.trim())
        .args(["-DwarningAsError=true", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    let sent = child.stdin.take().unwrap().write_all(source.as_bytes());
    let status = child.wait().unwrap();
    sent.is_ok() && status.success()
}

/// Lean accepts the certificate itself.
pub fn certified(certificate: &Value) {
    let request = json!({"operation":"verify","verifier":"lean","certificate":certificate});
    assert_eq!(execute(&request).unwrap()["valid"], true, "{request}");
}

/// Lean refuses the text once a part of it says something else.
pub fn rejects(source: &str, part: &str, change: &str) {
    assert!(source.contains(part), "{part}: {source}");
    assert!(!accepts(&source.replace(part, change)), "{change}");
}
