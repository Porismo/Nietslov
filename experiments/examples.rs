//! Questions with known answers, kept as data in `examples/`. The engine has
//! no code of its own for any of them.
//!
//! Each question, its changed versions and disguises of all of them have to
//! give the known answer, with a certificate that replays. An example that no
//! rule solves yet says so and stays in.
//!
//! Then every question is asked again without each rule that its search asked.
//! At least two examples have to need every rule, or it is a rule for one
//! question.
use super::disguises::{self, Dice, Names};
use crate::{
    execute,
    goal::{DEFAULT_BUDGET, RULES},
    Result,
};
use serde::Deserialize;
use serde_json::{json, Map, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::atomic::{AtomicUsize, Ordering},
    thread,
};

const FILES: &str = include_str!(concat!(env!("OUT_DIR"), "/examples.json"));
/// Disguises of every version.
const DISGUISES: u64 = 3;
/// A rule that fewer examples need belongs to them.
const NEEDED: usize = 2;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Example {
    title: String,
    /// Where the known answer comes from.
    source: String,
    #[serde(default)]
    include: Value,
    #[serde(default)]
    budget: Value,
    #[serde(default)]
    problem: Value,
    #[serde(default)]
    manifest: Value,
    expected: Value,
    /// Why no rule solves it yet.
    open: Option<String>,
    changed: Vec<Change>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Change {
    change: String,
    #[serde(default)]
    problem: Value,
    /// More conditions for the declaration of the example.
    #[serde(default)]
    add: Vec<Value>,
    /// Other values for what is given, or another range for an unknown.
    #[serde(default)]
    set: Map<String, Value>,
    expected: Value,
    open: Option<String>,
}

struct Question {
    example: String,
    version: String,
    disguise: u64,
    request: Value,
    names: Names,
    expected: Value,
    open: bool,
}

fn changed(manifest: &Value, c: &Change) -> Result<Value> {
    let mut m = manifest.clone();
    if !c.add.is_empty() {
        if !m["constraints"].is_array() {
            m["constraints"] = json!([]);
        }
        m["constraints"]
            .as_array_mut()
            .unwrap()
            .extend(c.add.iter().cloned());
    }
    for (name, value) in &c.set {
        if let Some(own) = m["given"].get_mut(name) {
            *own = value.clone();
        } else if let Some(own) = m["unknowns"].get_mut(name).and_then(|u| u.get_mut("to")) {
            *own = value.clone();
        } else {
            return Err(format!("nothing is called {name}"));
        }
    }
    Ok(m)
}

fn questions(name: &str, e: &Example) -> Result<Vec<Question>> {
    if e.title.is_empty() || e.source.is_empty() || e.changed.is_empty() {
        return Err("needs a title, a source and a changed version".into());
    }
    let first = (
        "as it is".to_owned(),
        e.problem.clone(),
        e.manifest.clone(),
        &e.expected,
        e.open.is_some(),
    );
    let mut versions = vec![first];
    for c in &e.changed {
        let manifest = match e.manifest {
            Value::Null => Value::Null,
            _ => changed(&e.manifest, c)?,
        };
        let open = c.open.is_some();
        versions.push((
            c.change.clone(),
            c.problem.clone(),
            manifest,
            &c.expected,
            open,
        ));
    }
    let mut out = vec![];
    for (version, problem, manifest, expected, open) in versions {
        for disguise in 0..=DISGUISES {
            let seed = name.bytes().chain(version.bytes());
            let seed = seed.fold(disguise, |s, b| s.wrapping_mul(31).wrapping_add(b.into()));
            let mut dice = Dice::new(seed);
            let mut names = Names::default();
            let mut request = match (&problem, &manifest) {
                (Value::Null, Value::Object(_)) => {
                    let mut m = manifest.clone();
                    if disguise > 0 {
                        (m, names) = disguises::declaration(&m, &mut dice);
                    }
                    json!({"operation": "manifest", "manifest": m})
                }
                (Value::String(text), Value::Null) => {
                    let mut text = text.clone();
                    if disguise > 0 {
                        (text, names) = disguises::text(&text, expected.is_object(), &mut dice);
                    }
                    json!({"operation": "construct", "problem": text})
                }
                (Value::Object(_), Value::Null) => {
                    let mut q = problem.clone();
                    if disguise > 0 {
                        q = disguises::operator(&q, &mut dice);
                    }
                    json!({"operation": "construct", "problem": q})
                }
                _ => return Err("needs a problem or a manifest".into()),
            };
            if !e.include.is_null() {
                request["include"] = e.include.clone();
            }
            let work = e.budget.as_u64().unwrap_or(DEFAULT_BUDGET as u64);
            // A question about an unknown polynomial has no rules to choose from.
            request["budget"] = match problem.is_object() {
                true => json!(work),
                false => json!({"work": work}),
            };
            out.push(Question {
                example: name.into(),
                version: version.clone(),
                disguise,
                request,
                names,
                expected: expected.clone(),
                open,
            });
        }
    }
    Ok(out)
}

pub(super) fn same(answer: &Value, expected: &Value) -> bool {
    match expected {
        Value::String(_) => {
            let value = answer.get("value").or_else(|| answer.get("count"));
            value.is_some_and(|v| v == expected || v.get("closed") == Some(expected))
        }
        Value::Array(_) => answer.get("values") == Some(expected),
        Value::Object(map) => map.iter().all(|(k, v)| answer.get(k) == Some(v)),
        _ => false,
    }
}

/// Ask, compare and replay. The error says what is wrong.
fn ask(q: &Question) -> Result<Value> {
    let found = execute(&q.request)?;
    let certificate = &found["certificate"];
    if certificate.is_null() {
        return if q.open {
            Ok(json!({"work": found["work"], "open": true}))
        } else {
            Err(format!("no answer: {}", found["reason"]))
        };
    }
    let answer = q.names.back(&found["answer"]);
    if !same(&answer, &q.expected) {
        return Err(format!("the answer is {answer}, not {}", q.expected));
    }
    let replay = execute(&json!({"operation": "verify", "certificate": certificate}))?;
    if replay["valid"] != true {
        return Err("the certificate does not replay".into());
    }
    if q.open {
        return Err("solved, so it is no longer open".into());
    }
    Ok(json!({"work": found["work"], "rules": found["resources"]["rules"]}))
}

/// Whether a question loses its answer without a rule.
fn needs(q: &Question, rule: &str) -> Result<bool> {
    let mut request = q.request.clone();
    request["budget"]["without"] = json!([rule]);
    let found = execute(&request)?;
    if found["certificate"].is_null() {
        return Ok(true);
    }
    let answer = q.names.back(&found["answer"]);
    if same(&answer, &q.expected) {
        Ok(false)
    } else {
        let (name, version) = (&q.example, &q.version);
        Err(format!(
            "{name}, {version}: without {rule} the answer is {answer}"
        ))
    }
}

/// Several questions at once. Every question has a budget of its own, so the
/// answers do not depend on the number of threads.
pub(super) fn all<T: Sync, R: Send>(items: &[T], ask: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let workers = thread::available_parallelism().map_or(1, usize::from);
    let work = || {
        let mut own = vec![];
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            let Some(item) = items.get(i) else { return own };
            own.push((i, ask(item)));
        }
    };
    let mut out: Vec<(usize, R)> = thread::scope(|s| {
        let running: Vec<_> = (0..workers).map(|_| s.spawn(work)).collect();
        let done = running.into_iter().flat_map(|w| w.join().unwrap());
        done.collect()
    });
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}

pub fn study() -> Result<Value> {
    let files: Map<String, Value> = serde_json::from_str(FILES).map_err(|e| e.to_string())?;
    let mut list = vec![];
    for (name, file) in &files {
        let e: Example =
            serde_json::from_value(file.clone()).map_err(|e| format!("{name}: {e}"))?;
        list.extend(questions(name, &e).map_err(|e| format!("{name}: {e}"))?);
    }
    let found = all(&list, ask);
    let mut wrong = vec![];
    let mut report = Map::new();
    let mut open = 0;
    for (q, r) in list.iter().zip(found) {
        let version = match q.disguise {
            0 => q.version.clone(),
            k => format!("{}, disguise {k}", q.version),
        };
        match r {
            Ok(r) => {
                open += usize::from(r["open"] == true);
                let own = report.entry(q.example.clone()).or_insert_with(|| json!({}));
                own[version] = r;
            }
            Err(e) => {
                let asked = q
                    .request
                    .get("problem")
                    .or_else(|| q.request.get("manifest"));
                let asked = asked.map(Value::to_string).unwrap_or_default();
                wrong.push(format!("{}, {version}: {e}\n    {asked}", q.example));
            }
        }
    }
    let needed = rules(&list, &report)?;
    if !wrong.is_empty() {
        let (n, of) = (wrong.len(), list.len());
        return Err(format!("{n} of {of} questions fail:\n{}", wrong.join("\n")));
    }
    let few: Vec<&str> = needed
        .iter()
        .filter(|(_, by)| by.len() < NEEDED)
        .map(|(name, _)| *name)
        .collect();
    if !few.is_empty() {
        let few = few.join(", ");
        return Err(format!("fewer than {NEEDED} examples need the rules {few}"));
    }
    Ok(json!({
        "examples": files.len(), "questions": list.len(), "open": open, "rules": needed,
        "work": report,
    }))
}

/// The examples that need each rule.
fn rules(
    list: &[Question],
    report: &Map<String, Value>,
) -> Result<BTreeMap<&'static str, BTreeSet<String>>> {
    let mut tries = vec![];
    for q in list.iter().filter(|q| q.disguise == 0) {
        let asked = report[&q.example][&q.version]["rules"].as_array();
        for (_, name, _) in RULES {
            if asked.is_some_and(|a| a.iter().any(|r| r == name)) {
                tries.push((q, *name));
            }
        }
    }
    let mut out: BTreeMap<_, _> = RULES.iter().map(|r| (r.1, BTreeSet::new())).collect();
    let found = all(&tries, |(q, rule)| needs(q, rule));
    for ((q, rule), needed) in tries.iter().zip(found) {
        if needed? {
            out.get_mut(rule).unwrap().insert(q.example.clone());
        }
    }
    Ok(out)
}
