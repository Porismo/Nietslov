//! Which certificates can Lean check? Ask for a proof of every worked
//! example of the operations and of every question in `examples/`. A refusal
//! must say that no export exists or that Lean would take too long. The
//! verifier must repeat it with or without Lean.
use super::examples;
use crate::{api, execute, Result};
use serde_json::{json, Value};
use std::collections::BTreeMap;

/// Why the answer to a request has no Lean source, if it has none. Some
/// examples show a search that stops without an answer.
fn refusal(request: &Value) -> Result<Option<Option<String>>> {
    let certificate = &execute(request)?["certificate"];
    if certificate.is_null() {
        return Ok(None);
    }
    // Allow each check the budget that found the answer.
    let ask = |mut check: Value| {
        check["certificate"] = certificate.clone();
        for key in ["budget", "include"] {
            if let Some(own) = request.get(key) {
                check[key] = own.clone();
            }
        }
        execute(&check)
    };
    if ask(json!({"operation":"verify"}))?["valid"] != true {
        return Err("does not replay".into());
    }
    let refusal = ask(json!({"operation":"lean_source"})).err();
    if let Some(reason) = &refusal {
        let verdict = ask(json!({"operation":"verify","verifier":"lean"}));
        let known = reason.contains("no Lean export") || reason == "Lean table limit";
        if !known || verdict.as_ref() != Err(reason) {
            return Err(format!("gives {reason:?} and then {verdict:?}"));
        }
    }
    Ok(Some(refusal))
}

pub fn study() -> Result<Value> {
    let mut list = vec![];
    for operation in ["construct", "manifest"] {
        let worked = api::specification(operation)?;
        let worked = worked.as_object().ok_or("missing examples")?.iter();
        for (name, request) in worked.filter(|(name, _)| name.ends_with("example")) {
            list.push((operation, name.clone(), request.clone()));
        }
    }
    let files = examples::read(None)?["examples"].take();
    for file in files.as_array().ok_or("missing examples")? {
        let name = file["name"].as_str().ok_or("missing name")?;
        let request = examples::read(Some(name))?["request"].take();
        list.push(("examples", name.into(), request));
    }
    let mut out = json!({});
    let mut cases = vec![];
    let found = examples::all(&list, |(_, _, request)| refusal(request));
    for from in ["worked", "examples"] {
        let mut refusals = BTreeMap::<String, usize>::new();
        let mut certificates = 0;
        for ((of, name, _), found) in list.iter().zip(&found) {
            if (*of == "examples") != (from == "examples") {
                continue;
            }
            let found = found.as_ref().map_err(|e| format!("{of} {name} {e}"))?;
            let Some(refusal) = found else { continue };
            certificates += 1;
            if let Some(reason) = refusal {
                *refusals.entry(reason.clone()).or_default() += 1;
            }
            cases.push(json!({"operation":of,"example":name,"refusal":refusal}));
        }
        let native = refusals.values().sum::<usize>();
        out[from] = json!({"certificates":certificates,"exported":certificates-native,
            "native_only":native,"refusals":refusals});
    }
    out["cases"] = json!(cases);
    Ok(out)
}
