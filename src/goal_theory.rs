//! Interpret a typed object as the simultaneous laws of its fields. The
//! question declares every type that it uses. No inverse rules.
use super::{model, Problem, LIMIT};
use crate::Result;
use std::collections::{BTreeMap, BTreeSet};

const INVALID: &str = "invalid theory";

fn unknown(kind: &str) -> String {
    format!("unknown type {kind}, declare it or include a file that does")
}

fn scalar(kind: &str) -> bool {
    matches!(
        kind,
        "real" | "nonnegative" | "positive" | "natural" | "integer"
    )
}

fn ident(s: &str) -> Result<&str> {
    let s = s.trim();
    if s.len() > 24
        || !s.starts_with(|x: char| x.is_ascii_alphabetic())
        || !s.bytes().all(|x| x.is_ascii_alphanumeric())
    {
        return Err(INVALID.into());
    }
    Ok(s)
}

struct Kind<'a> {
    fields: &'a str,
    laws: Option<&'a str>,
    required: bool,
}

/// A field `name:kind`. A unit can follow the kind, and `named` after it says
/// that an observation without a role never means this field.
pub(super) struct Field<'a> {
    pub name: &'a str,
    pub kind: &'a str,
    pub unit: &'a str,
    pub named: bool,
}

fn field(s: &str) -> Result<Field<'_>> {
    let (name, rest) = s.split_once(':').ok_or(INVALID)?;
    let (kind, unit) = rest.trim().split_once(' ').unwrap_or((rest.trim(), ""));
    let (unit, named) = match unit.trim().strip_suffix("named") {
        Some(unit) => (unit.trim(), true),
        None => (unit.trim(), false),
    };
    Ok(Field {
        name: ident(name)?,
        kind: ident(kind)?,
        unit,
        named,
    })
}

#[derive(Default)]
pub(super) struct Theory<'a> {
    kinds: BTreeMap<&'a str, Kind<'a>>,
    fields: BTreeMap<String, &'a str>,
    facts: Vec<String>,
    instances: usize,
}

impl<'a> Theory<'a> {
    pub(super) fn define(&mut self, s: &'a str) -> Result<()> {
        let (name, rest) = s.split_once('(').ok_or(INVALID)?;
        let name = ident(name)?;
        let (fields, rest) = rest.split_once(')').ok_or(INVALID)?;
        let laws = match rest.trim() {
            "" => None,
            s => Some(s.strip_prefix('=').ok_or(INVALID)?),
        };
        if scalar(name)
            || self
                .kinds
                .insert(
                    name,
                    Kind {
                        fields,
                        laws,
                        required: true,
                    },
                )
                .is_some()
        {
            return Err(INVALID.into());
        }
        Ok(())
    }

    /// Every scalar in an object of this type, under its full role.
    pub(super) fn leaves(
        &self,
        kind: &str,
        role: &str,
        depth: usize,
        visit: &mut impl FnMut(String, &Field<'a>) -> Result<()>,
    ) -> Result<()> {
        if depth > 8 {
            return Err(LIMIT.into());
        }
        let record = self.kinds.get(kind).ok_or_else(|| unknown(kind))?;
        for f in record.fields.split(',') {
            let f = field(f)?;
            let role = format!("{role}{}", f.name);
            if scalar(f.kind) {
                visit(role, &f)?;
            } else {
                self.leaves(f.kind, &format!("{role}."), depth + 1, visit)?;
            }
        }
        Ok(())
    }

    pub(super) fn declares(&self, kind: &str) -> bool {
        self.kinds.contains_key(kind)
    }

    pub(super) fn instantiate(&mut self, path: String, kind: &'a str, depth: usize) -> Result<()> {
        self.instances += 1;
        if depth > 8 || self.instances > 128 || path.len() > 24 {
            return Err(LIMIT.into());
        }
        if scalar(kind) {
            self.fields.insert(path, kind);
            return Ok(());
        }
        let record = self.kinds.get_mut(kind).ok_or_else(|| unknown(kind))?;
        record.required = false;
        let (fields, laws) = (record.fields, record.laws);
        let mut keys = BTreeSet::new();
        for f in fields.split(',') {
            let f = field(f)?;
            if !keys.insert(f.name) {
                return Err(INVALID.into());
            }
            self.instantiate(format!("{path}_{}", f.name), f.kind, depth + 1)?;
        }
        if let Some(laws) = laws {
            for fact in laws.split('&') {
                self.fact(fact, &format!("{path}_"))?
            }
        }
        Ok(())
    }

    // Only the current object's leaves are visible inside its laws.
    // User identifiers exclude underscores, making this flattening injective.
    fn resolve(&self, mut s: &str, prefix: &str) -> Result<String> {
        let mut out = String::new();
        while !s.is_empty() {
            let c = s.as_bytes()[0];
            if c.is_ascii_alphabetic() {
                let n = s
                    .bytes()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == b'.')
                    .count();
                let (id, tail) = s.split_at(n);
                // Resolve only bindings here. The expression reader checks calls.
                if tail.trim_start().starts_with('(') && !id.contains('.') {
                    out.push_str(id);
                } else {
                    let key = format!("{prefix}{}", id.replace('.', "_"));
                    if !self.fields.contains_key(&key) {
                        return Err("unknown attribute".into());
                    }
                    out.push_str(&key);
                }
                s = tail;
            } else {
                if !c.is_ascii_digit()
                    && !c.is_ascii_whitespace()
                    && !b".()[]+-*/^,=<>!%".contains(&c)
                {
                    return Err(INVALID.into());
                }
                out.push(c as char);
                s = &s[1..];
            }
            if out.len() > 1024 {
                return Err(LIMIT.into());
            }
        }
        Ok(out)
    }

    pub(super) fn fact(&mut self, s: &str, prefix: &str) -> Result<()> {
        if self.facts.len() >= 128 {
            return Err(LIMIT.into());
        }
        if !s.contains(['=', '<', '>']) {
            return Err(INVALID.into());
        }
        let row = self.resolve(s.trim(), prefix)?;
        self.facts.push(row);
        Ok(())
    }

    pub(super) fn compile(&self, query: &str, axes: &[&str]) -> Result<String> {
        if self.fields.is_empty() || self.kinds.values().any(|k| k.required) {
            return Err(INVALID.into());
        }
        // Prefer literal observations, then orient one defining equality
        // per scalar. Dependencies are resolved before emitting each let.
        // Leave integrality, cycles and all competing equations intact.
        let mut definitions = BTreeMap::new();
        for symbolic in [false, true] {
            for (i, fact) in self.facts.iter().enumerate() {
                if fact.contains(['!', '<', '>']) {
                    continue;
                }
                let Some((a, b)) = fact.split_once('=') else {
                    continue;
                };
                for (id, rhs) in [(a.trim(), b.trim()), (b.trim(), a.trim())] {
                    if axes.contains(&id)
                        || !matches!(
                            self.fields.get(id),
                            Some(&("real" | "positive" | "nonnegative"))
                        )
                    {
                        continue;
                    }
                    if symbolic != rhs.bytes().any(|x| x.is_ascii_alphabetic()) {
                        continue;
                    }
                    if let std::collections::btree_map::Entry::Vacant(slot) = definitions.entry(id)
                    {
                        let deps = rhs
                            .split(|x: char| !x.is_ascii_alphanumeric() && x != '_')
                            .filter(|v| self.fields.contains_key(*v))
                            .collect::<BTreeSet<_>>();
                        if deps.contains(id) && !axes.is_empty() {
                            continue;
                        }
                        slot.insert((i, rhs, deps));
                        break;
                    }
                }
            }
        }
        let mut rows = vec![];
        let mut used = BTreeSet::new();
        let mut known = BTreeSet::new();
        let query = self.resolve(query.trim(), "")?;
        for (id, kind) in &self.fields {
            if !definitions.contains_key(id.as_str()) {
                rows.push(format!("{kind} {id}"));
            }
        }
        while !definitions.is_empty() {
            let ready = definitions
                .iter()
                .find(|(_, (_, _, deps))| deps.iter().all(|v| !definitions.contains_key(v)))
                .map(|(&id, _)| id);
            // Break a cycle by keeping a coordinate free. Its equation
            // remains among the constraints checked by the solver.
            let id = ready.unwrap_or_else(|| *definitions.first_key_value().unwrap().0);
            let (i, rhs, deps) = definitions.remove(id).unwrap();
            let kind = self.fields[id];
            let closed = deps.iter().all(|d| known.contains(d));
            // A guard on a free observation can refute a projected root.
            // Keep that coordinate until the possible values are known.
            if ready.is_none() || (axes.is_empty() && !closed && id == query && kind != "real") {
                rows.push(format!("{kind} {id}"));
                continue;
            }
            if closed {
                known.insert(id);
            }
            used.insert(i);
            rows.push(format!("let {id}={rhs}"));
            match kind {
                "positive" => rows.push(format!("{id}>0")),
                "nonnegative" => rows.push(format!("{id}>=0")),
                _ => {}
            }
        }
        for (i, fact) in self.facts.iter().enumerate() {
            if !used.contains(&i) {
                rows.push(fact.clone())
            }
        }
        rows.push(format!("find {query}"));
        let body = rows.join("; ");
        if body.len() + 6 > 1024 {
            return Err(LIMIT.into());
        }
        Ok(body)
    }
}

pub(super) fn expand(body: &str, axes: &[&str]) -> Result<String> {
    let (facts, goal) = body.rsplit_once(';').ok_or(INVALID)?;
    let query = goal.trim().strip_prefix("find ").ok_or(INVALID)?;
    let mut t = Theory::default();
    let mut keys = BTreeSet::new();
    for fact in facts.split(';').map(str::trim) {
        if let Some(rest) = fact.strip_prefix("let ").filter(|_| !axes.is_empty()) {
            let (id, expr) = rest.split_once('=').ok_or(INVALID)?;
            let id = ident(id)?;
            if !keys.insert(id) {
                return Err(INVALID.into());
            }
            let expr = t.resolve(expr, "")?;
            t.instantiate(id.into(), "real", 0)?;
            t.facts.push(format!("{id}={expr}"));
        } else if let Some(def) = fact.strip_prefix("type ") {
            t.define(def)?;
        } else if let Some((ids, kind)) = fact.split_once(':') {
            for id in ids.split(',') {
                let id = ident(id)?;
                if !keys.insert(id) {
                    return Err(INVALID.into());
                }
                t.instantiate(id.into(), ident(kind)?, 0)?;
            }
        } else {
            t.fact(fact, "")?;
        }
    }
    t.compile(query, axes)
}

pub(super) fn read(body: &str, deferred: &mut Option<String>) -> Result<Problem> {
    model::interpreted(expand(body, &[])?, deferred)
}
