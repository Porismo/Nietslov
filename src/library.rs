//! Definitions that a caller shares between questions. This module puts the
//! ones that a question uses into the question. No solver reads a library, so
//! an answer depends only on what the question then says.
use crate::{
    manifest::{Definition, Given, Manifest, Table},
    Result,
};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeSet;

/// A file of definitions. A text question uses the statements `type`, `rel`
/// and `unit`. A manifest uses the given values, definitions and tables.
#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Library {
    pub title: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub statements: Vec<String>,
    #[serde(default, skip_serializing_if = "IndexMap::is_empty")]
    pub given: IndexMap<String, Given>,
    #[serde(default, skip_serializing_if = "IndexMap::is_empty")]
    pub definitions: IndexMap<String, Definition>,
    #[serde(default, skip_serializing_if = "IndexMap::is_empty")]
    pub tables: IndexMap<String, Table>,
}

/// The files that come with the package. A caller names the ones to use.
const SHIPPED: &[(&str, &str)] = &[
    ("curves", include_str!("../library/curves.json")),
    ("diagrams", include_str!("../library/diagrams.json")),
    ("maps", include_str!("../library/maps.json")),
    ("quantities", include_str!("../library/quantities.json")),
    ("relations", include_str!("../library/relations.json")),
    ("shapes", include_str!("../library/shapes.json")),
    ("units", include_str!("../library/units.json")),
];

/// Every file that comes with the package, by name.
pub fn shipped() -> Vec<(&'static str, Library)> {
    let read = |&(name, _): &(&'static str, &str)| {
        let file = Library::shipped(name).expect("a shipped library is valid");
        (name, file)
    };
    SHIPPED.iter().map(read).collect()
}

/// The names, titles and defined words of the files with the package.
pub fn catalog() -> Value {
    let files = shipped();
    let row = |(name, file): &(&str, Library)| json!({"name":name,"title":file.title,"defines":file.defines()});
    json!({"files":files.iter().map(row).collect::<Vec<_>>()})
}

/// A text question with every definition that it uses from the files with the
/// package.
pub fn complete(problem: &str) -> Result<String> {
    let files: Vec<_> = shipped().into_iter().map(|(_, file)| file).collect();
    include(problem, &files)
}

// Whole words, with the text before and after each.
fn words(text: &str) -> impl Iterator<Item = (&str, &str, &str)> {
    let part = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut at = 0;
    std::iter::from_fn(move || {
        let start = at + text[at..].find(part)?;
        let end = text[start..]
            .find(|c| !part(c))
            .map_or(text.len(), |n| start + n);
        at = end;
        Some((&text[..start], &text[start..end], &text[end..]))
    })
}

struct Statement<'a> {
    kind: &'a str,
    names: Vec<&'a str>,
    text: &'a str,
}

impl<'a> Statement<'a> {
    fn read(text: &'a str) -> Option<Self> {
        let (kind, rest) = text.trim().split_once(' ')?;
        let names = match kind {
            "type" | "rel" => vec![rest.split_once('(')?.0.trim()],
            "unit" => rest.split('=').next()?.split_whitespace().collect(),
            _ => return None,
        };
        Some(Self {
            kind,
            names,
            text: text.trim(),
        })
    }

    fn names_like(&self, other: &Self) -> bool {
        self.kind == other.kind && self.names.iter().any(|name| other.names.contains(name))
    }

    // Each kind of name has its own place in a text.
    fn used(&self, text: &str) -> bool {
        words(text).any(|(before, word, after)| {
            self.names.contains(&word)
                && match self.kind {
                    "type" => before.trim_end().ends_with(':'),
                    "rel" => after.trim_start().starts_with('('),
                    _ => true,
                }
        })
    }
}

impl Library {
    pub fn from_value(value: &Value) -> Result<Self> {
        let library = Self::deserialize(value).map_err(|e| format!("library: {e}"))?;
        for s in &library.statements {
            if s.contains(';') || Statement::read(s).is_none() {
                return Err("library: expected statements type, rel or unit".into());
            }
        }
        Ok(library)
    }

    pub fn parse(text: &str) -> Result<Self> {
        Self::from_value(&serde_json::from_str(text).map_err(|e| format!("library: {e}"))?)
    }

    /// A file that comes with the package.
    pub fn shipped(name: &str) -> Result<Self> {
        let found = SHIPPED.iter().find(|(id, _)| *id == name);
        Self::parse(
            found
                .ok_or_else(|| format!("unknown library {name}, use library"))?
                .1,
        )
    }

    /// Every word that the file defines. A unit can serve both kinds of
    /// question and counts once.
    pub fn defines(&self) -> IndexSet<&str> {
        let first = |s| Statement::read(s).and_then(|s| s.names.first().copied());
        let statements = self.statements.iter().filter_map(|s| first(s));
        let names = self.given.keys().chain(self.definitions.keys());
        statements
            .chain(names.chain(self.tables.keys()).map(String::as_str))
            .collect()
    }
}

fn twice(name: &str) -> String {
    format!("the included files define {name} in two ways")
}
// An included definition must not take a word from the question instead.
fn taken(name: &str) -> String {
    format!("an included definition uses {name}, which the question defines differently")
}

/// Put the statements that a text question uses at its beginning. A name
/// that the question declares itself keeps its own meaning. An included
/// statement that needs another meaning of that name is refused.
pub fn include(problem: &str, libraries: &[Library]) -> Result<String> {
    let Some((head, body)) = problem.trim().split_once(' ') else {
        return Ok(problem.into());
    };
    let kinds: &[&str] = match head {
        "Model" => &["rel"],
        "Theory" | "Space" => &["type"],
        "Measure" => &["unit", "type"],
        _ => return Ok(problem.into()),
    };
    let own: Vec<_> = body.split(';').filter_map(Statement::read).collect();
    let mut known = Vec::<Statement>::new();
    for s in libraries.iter().flat_map(|l| &l.statements) {
        let s = Statement::read(s).ok_or("library: expected a statement")?;
        if !kinds.contains(&s.kind) {
            continue;
        }
        match known.iter().find(|o| o.names_like(&s)) {
            Some(o) if o.text != s.text => return Err(twice(s.names[0])),
            Some(_) => {}
            None => known.push(s),
        }
    }
    let mut chosen = BTreeSet::new();
    let mut pending = vec![(body, false)];
    while let Some((text, shared)) = pending.pop() {
        for (i, s) in known.iter().enumerate() {
            let own = own.iter().find(|o| o.names_like(s));
            if chosen.contains(&i) || !s.used(text) || own.is_some() && !shared {
                continue;
            }
            if own.is_some_and(|o| o.text != s.text) {
                return Err(taken(s.names[0]));
            }
            chosen.insert(i);
            pending.push((s.text, true));
        }
    }
    let mut out = format!("{head} ");
    for s in chosen.into_iter().map(|i| &known[i]) {
        if !own.iter().any(|o| o.names_like(s)) {
            out += s.text;
            out += "; ";
        }
    }
    Ok(out + body)
}

impl Manifest {
    /// Add the definitions that the declaration uses. A name that it declares
    /// or binds itself keeps its own meaning. An included definition that
    /// needs another meaning of that name is refused.
    pub fn include(&mut self, libraries: &[Library]) -> Result<()> {
        let mut chosen = BTreeSet::new();
        let mut pending = vec![(json!(self), false)];
        while let Some((said, shared)) = pending.pop() {
            for name in free(&said) {
                if chosen.contains(&name) {
                    continue;
                }
                let own = self.declared(&name);
                if own.is_some() && !shared {
                    continue;
                }
                match (lookup(libraries, &name)?, own) {
                    (Some(said), Some(own)) if said != own => return Err(taken(&name)),
                    // The words of an equal definition need their shared
                    // meaning, too.
                    (Some(said), _) => {
                        pending.push((said, true));
                        chosen.insert(name);
                    }
                    _ => {}
                }
            }
        }
        chosen.retain(|name| self.declared(name).is_none());
        // A definition can use the ones before it in its file.
        fn merge<'a, T: Clone + 'a>(
            own: &mut IndexMap<String, T>,
            shared: impl Iterator<Item = &'a IndexMap<String, T>>,
            chosen: &BTreeSet<String>,
        ) {
            let mut all = IndexMap::new();
            for (name, v) in shared.flatten().filter(|(name, _)| chosen.contains(*name)) {
                all.entry(name.clone()).or_insert_with(|| v.clone());
            }
            all.append(own);
            *own = all;
        }
        merge(&mut self.given, libraries.iter().map(|l| &l.given), &chosen);
        merge(
            &mut self.definitions,
            libraries.iter().map(|l| &l.definitions),
            &chosen,
        );
        merge(
            &mut self.tables,
            libraries.iter().map(|l| &l.tables),
            &chosen,
        );
        Ok(())
    }

    // What the declaration says about a name, in the form of `lookup`.
    fn declared(&self, name: &str) -> Option<Value> {
        let said = |kind: &str, v: Value| json!({ kind: v });
        let given = self.given.get(name).map(|v| said("given", json!(v)));
        given
            .or_else(|| self.definitions.get(name).map(|v| said("value", json!(v))))
            .or_else(|| self.tables.get(name).map(|v| said("table", json!(v))))
            .or_else(|| self.unknowns.get(name).map(|v| said("unknown", json!(v))))
    }
}

// What the files say about a name. Two files can agree on it.
fn lookup(libraries: &[Library], name: &str) -> Result<Option<Value>> {
    let mut found = libraries.iter().flat_map(|l| {
        let given = l.given.get(name).map(|v| json!({"given":v}));
        let value = l.definitions.get(name).map(|v| json!({"value":v}));
        let table = l.tables.get(name).map(|v| json!({"table":v}));
        given.into_iter().chain(value).chain(table)
    });
    let first = found.next();
    if found.any(|other| Some(&other) != first.as_ref()) {
        return Err(twice(name));
    }
    Ok(first)
}

// The words in the texts of a definition that it does not bind itself.
fn free(said: &Value) -> BTreeSet<String> {
    fn walk(v: &Value, bound: &mut BTreeSet<String>, used: &mut BTreeSet<String>) {
        match v {
            Value::String(s) => {
                for (_, word, after) in words(s) {
                    if after.starts_with(" in ") {
                        bound.insert(word.into());
                    }
                    used.insert(word.into());
                }
            }
            Value::Array(xs) => xs.iter().for_each(|v| walk(v, bound, used)),
            Value::Object(map) => {
                for (key, v) in map {
                    match (key.as_str(), v) {
                        ("forall" | "indices", Value::Object(names)) => {
                            bound.extend(names.keys().cloned())
                        }
                        ("indices", Value::Array(_)) | ("parameter" | "index" | "variable", _) => {
                            walk(v, &mut BTreeSet::new(), bound)
                        }
                        _ => {}
                    }
                    walk(v, bound, used);
                }
            }
            _ => {}
        }
    }
    let (mut bound, mut used) = (BTreeSet::new(), BTreeSet::new());
    walk(said, &mut bound, &mut used);
    &used - &bound
}
