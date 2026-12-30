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
    /// A declaration of its own.
    #[serde(default)]
    manifest: Value,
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

/// An example as it is, or one of its changes.
struct Version<'a> {
    name: &'a str,
    problem: Value,
    manifest: Value,
    expected: &'a Value,
    open: Option<&'a str>,
}

impl Version<'_> {
    fn request(&self, e: &Example) -> Result<Value> {
        let mut request = match (&self.problem, &self.manifest) {
            (Value::Null, Value::Object(_)) => {
                json!({"operation": "manifest", "manifest": self.manifest})
            }
            (Value::String(_) | Value::Object(_), Value::Null) => {
                json!({"operation": "construct", "problem": self.problem})
            }
            _ => return Err("needs a problem or a manifest".into()),
        };
        for (key, value) in [("include", &e.include), ("budget", &e.budget)] {
            if !value.is_null() {
                request[key] = value.clone();
            }
        }
        Ok(request)
    }
}

fn versions(e: &Example) -> Result<Vec<Version<'_>>> {
    let mut out = vec![Version {
        name: "as it is",
        problem: e.problem.clone(),
        manifest: e.manifest.clone(),
        expected: &e.expected,
        open: e.open.as_deref(),
    }];
    for c in &e.changed {
        out.push(Version {
            name: &c.change,
            problem: c.problem.clone(),
            manifest: match (&c.manifest, &e.manifest) {
                (Value::Null, Value::Null) => Value::Null,
                (Value::Null, whole) => changed(whole, c)?,
                (own, _) => own.clone(),
            },
            expected: &c.expected,
            open: c.open.as_deref(),
        });
    }
    Ok(out)
}

fn files() -> Result<Map<String, Value>> {
    serde_json::from_str(FILES).map_err(|e| e.to_string())
}

fn parse(name: &str, file: &Value) -> Result<Example> {
    Example::deserialize(file).map_err(|e| format!("{name}: {e}"))
}

/// All names with their titles, or one example with a request for each of its
/// versions.
pub(crate) fn read(name: Option<&str>) -> Result<Value> {
    let files = files()?;
    let Some(name) = name else {
        let all = files.iter();
        let all = all.map(|(name, e)| json!({"name": name, "title": e["title"]}));
        return Ok(json!({"examples": all.collect::<Vec<_>>()}));
    };
    let file = files.get(name).ok_or(format!("unknown example {name}"))?;
    let e = parse(name, file)?;
    let mut out = json!({"name": name, "title": e.title, "source": e.source});
    let mut changed = vec![];
    for (k, v) in versions(&e)?.iter().enumerate() {
        let mut own = json!({"change": v.name});
        let to = if k == 0 { &mut out } else { &mut own };
        to["request"] = v.request(&e)?;
        to["expected"] = v.expected.clone();
        if let Some(why) = v.open {
            to["open"] = json!(why);
        }
        if k > 0 {
            changed.push(own);
        }
    }
    out["changed"] = json!(changed);
    Ok(out)
}

fn questions(name: &str, e: &Example) -> Result<Vec<Question>> {
    if e.title.is_empty() || e.source.is_empty() || e.changed.is_empty() {
        return Err("needs a title, a source and a changed version".into());
    }
    let mut out = vec![];
    for v in versions(e)? {
        for disguise in 0..=DISGUISES {
            let seed = name.bytes().chain(v.name.bytes());
            let seed = seed.fold(disguise, |s, b| s.wrapping_mul(31).wrapping_add(b.into()));
            let mut dice = Dice::new(seed);
            let mut names = Names::default();
            let mut request = v.request(e)?;
            if disguise > 0 {
                if let Value::Object(_) = v.manifest {
                    (request["manifest"], names) = disguises::declaration(&v.manifest, &mut dice);
                } else if let Value::String(text) = &v.problem {
                    let (text, own) = disguises::text(text, v.expected.is_object(), &mut dice);
                    (request["problem"], names) = (json!(text), own);
                } else {
                    request["problem"] = disguises::operator(&v.problem, &mut dice);
                }
            }
            // A question about an unknown polynomial has no rules to choose from.
            let work = e.budget.as_u64().unwrap_or(DEFAULT_BUDGET as u64);
            request["budget"] = match v.problem.is_object() {
                true => json!(work),
                false => json!({"work": work}),
            };
            out.push(Question {
                example: name.into(),
                version: v.name.into(),
                disguise,
                request,
                names,
                expected: v.expected.clone(),
                open: v.open.is_some(),
            });
        }
    }
    Ok(out)
}

/// Whether an answer lists exactly these real solutions. One without square
/// roots is known by its polynomial.
fn solutions(answer: &Value, expected: &[Value]) -> bool {
    let Some(roots) = answer.get("roots").and_then(Value::as_array) else {
        return false;
    };
    let mut pairs = roots.iter().zip(expected);
    roots.len() == expected.len()
        && pairs.all(|(root, x)| {
            let value = &root["value"];
            match x {
                Value::Object(_) => x.get("polynomial") == value.get("polynomial"),
                _ => value == x || value.get("closed") == Some(x),
            }
        })
}

/// Two rules may write one number as `0 + 1*sqrt(3)` and as `sqrt(3)`.
fn plain(number: &Value) -> Option<String> {
    let text = number.as_str()?.trim_start_matches("0 + ");
    let root = text.strip_prefix("1*sqrt(");
    Some(root.map_or_else(|| text.into(), |rest| format!("sqrt({rest}")))
}

/// Whether an answer lists exactly these multivariate real points (independent
/// of variable order after renaming disguises back).
fn real_points(answer: &Value, expected: &[Value]) -> bool {
    if answer.get("kind").and_then(Value::as_str) != Some("real_points") {
        return false;
    }
    let Some(vars) = answer.get("variables").and_then(Value::as_array) else {
        return false;
    };
    let Some(pts) = answer.get("points").and_then(Value::as_array) else {
        return false;
    };
    if pts.len() != expected.len() {
        return false;
    }
    let coord_matches = |got: &Value, exp: &Value| match exp {
        Value::Object(_) => exp.get("polynomial") == got.get("polynomial"),
        _ => {
            got == exp
                || got.get("closed") == Some(exp)
                || plain(got).is_some() && plain(got) == plain(exp)
        }
    };
    let mut used = vec![false; pts.len()];
    for exp_pt in expected {
        let Some(exp_map) = exp_pt.as_object() else {
            return false;
        };
        if exp_map.len() != vars.len() {
            return false;
        }
        let found = pts.iter().enumerate().position(|(idx, pt)| {
            if used[idx] {
                return false;
            }
            let Some(coords) = pt.as_array() else {
                return false;
            };
            if coords.len() != vars.len() {
                return false;
            }
            vars.iter().zip(coords).all(|(v, c)| {
                v.as_str()
                    .and_then(|name| exp_map.get(name))
                    .is_some_and(|exp_c| coord_matches(c, exp_c))
            })
        });
        let Some(idx) = found else {
            return false;
        };
        used[idx] = true;
    }
    true
}

pub(super) fn same(answer: &Value, expected: &Value) -> bool {
    match expected {
        Value::String(_) => {
            let value = answer.get("value").or_else(|| answer.get("count"));
            value.is_some_and(|v| {
                v.get("closed") == Some(expected)
                    || plain(v).is_some() && plain(v) == plain(expected)
            })
        }
        Value::Array(xs) => {
            answer.get("values") == Some(expected)
                || solutions(answer, xs)
                || real_points(answer, xs)
        }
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
    let files = files()?;
    let mut list = vec![];
    for (name, file) in &files {
        let e = parse(name, file)?;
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
    if !wrong.is_empty() {
        let (n, of) = (wrong.len(), list.len());
        return Err(format!("{n} of {of} questions fail:\n{}", wrong.join("\n")));
    }
    let needed = rules(&list, &report)?;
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
