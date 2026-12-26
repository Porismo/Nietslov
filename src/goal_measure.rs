//! Recover observations in a coherent basis before doing any algebra.
//! The query fixes the basis. Every recorded equality keeps its dimensions.
//! The question declares its units, and its types with the units of their
//! fields. No unit or type is known here.
use super::{theory, Problem, Q};
use crate::{goal::Clause, polynomial, Result};
use num_traits::One;
use serde_json::json;
use std::collections::BTreeMap;

const BAD: &str = "invalid measurement";
const ROLE: &str = "missing or ambiguous measurement role";
const UNITS: &str = "missing or incompatible units";

// The most base units in one question.
const AXES: usize = 8;
type Dimension = [i32; AXES];

#[derive(Clone)]
struct Unit {
    dim: Dimension,
    scale: Q,
    // The first-power unit behind each axis. A unit such as 231 cubic inches
    // is the cube of no exact length, so it has none.
    basis: [Option<Q>; AXES],
}
impl Unit {
    fn pure() -> Self {
        Self {
            dim: [0; AXES],
            scale: Q::one(),
            basis: std::array::from_fn(|_| None),
        }
    }
    fn first(&self) -> bool {
        self.dim.iter().map(|d| d.abs()).sum::<i32>() == 1
    }
    // An axis that the answer does not mention keeps its base unit.
    fn conversion(&self, to: &Self) -> Result<Q> {
        let mut q = self.scale.clone();
        for (i, &d) in self.dim.iter().enumerate().filter(|(_, &d)| d != 0) {
            if to.dim[i] != 0 {
                q /= to.basis[i].as_ref().ok_or(UNITS)?.pow(d);
            }
        }
        Ok(q)
    }
}

#[derive(Default)]
struct Units<'a> {
    names: BTreeMap<&'a str, usize>,
    // An answer uses the first spelling.
    atoms: Vec<(&'a str, Unit)>,
    axes: usize,
}
impl<'a> Units<'a> {
    // `NAMES` is a base unit. `NAMES=60 s`, `NAMES=dm^3` and
    // `NAMES=kg*m/s^2` build on earlier units.
    fn declare(&mut self, s: &'a str) -> Result<()> {
        let (names, value) = s.split_once('=').map_or((s, None), |(a, b)| (a, Some(b)));
        let mut unit = Unit::pure();
        if let Some(value) = value {
            let value = value.trim();
            let (scale, expr) = match value.split_once(' ') {
                Some((q, e)) if q.starts_with(|c: char| c.is_ascii_digit()) => {
                    (polynomial::rational(&json!(q))?, e.trim())
                }
                _ => (Q::one(), value),
            };
            unit = self.parse(expr)?;
            if scale <= Q::from_integer(0.into()) {
                return Err(BAD.into());
            }
            if !scale.is_one() {
                let first = unit.first();
                for (b, d) in unit.basis.iter_mut().zip(unit.dim) {
                    *b = b.take().filter(|_| first).map(|q| q * scale.pow(d));
                }
                unit.scale *= scale;
            }
        } else {
            *unit.dim.get_mut(self.axes).ok_or(super::LIMIT)? = 1;
            unit.basis[self.axes] = Some(Q::one());
            self.axes += 1;
        }
        let mut names = names.split_whitespace().peekable();
        let first = *names.peek().ok_or(BAD)?;
        for name in names {
            if !name.bytes().all(|c| c.is_ascii_alphabetic())
                || self.names.insert(name, self.atoms.len()).is_some()
            {
                return Err(BAD.into());
            }
        }
        self.atoms.push((first, unit));
        Ok(())
    }
    fn parse(&self, name: &str) -> Result<Unit> {
        let mut u = Unit::pure();
        let (top, bottom) = name
            .split_once('/')
            .or_else(|| name.split_once(" per "))
            .map_or((name, None), |(a, b)| (a, Some(b)));
        for (part, sign) in [(Some(top), 1), (bottom, -1)] {
            for atom in part.into_iter().flat_map(|s| s.split('*')) {
                self.include(&mut u, atom.trim(), sign)?;
            }
        }
        Ok(u)
    }
    fn include(&self, u: &mut Unit, atom: &str, sign: i32) -> Result<()> {
        let (s, power) = if let Some(s) = atom
            .strip_prefix("square ")
            .or_else(|| atom.strip_suffix("^2"))
            .or_else(|| atom.strip_suffix('²'))
        {
            (s, 2)
        } else if let Some(s) = atom
            .strip_prefix("cubic ")
            .or_else(|| atom.strip_suffix("^3"))
            .or_else(|| atom.strip_suffix('³'))
        {
            (s, 3)
        } else {
            (atom, 1)
        };
        let &at = self
            .names
            .get(s)
            .ok_or("unknown unit, declare it or include a file that does")?;
        let unit = &self.atoms[at].1;
        if power != 1 && !unit.first() {
            return Err(UNITS.into());
        }
        for (i, &d) in unit.dim.iter().enumerate().filter(|(_, &d)| d != 0) {
            if u.dim[i] != 0 {
                return Err(UNITS.into());
            }
            u.dim[i] = sign * power * d;
            u.basis[i] = unit.basis[i].clone();
        }
        u.scale *= unit.scale.pow(sign * power);
        Ok(())
    }
}

// An omitted result unit is recoverable only when one consistent
// basis is present. No default metre or second can enter the answer.
#[derive(Default)]
struct Observed {
    physical: Option<bool>,
    axes: [Option<Q>; AXES],
}
impl Observed {
    fn include(&mut self, unit: Option<&Unit>) -> Result<()> {
        if self
            .physical
            .replace(unit.is_some())
            .is_some_and(|p| p != unit.is_some())
        {
            return Err(UNITS.into());
        }
        if let Some(u) = unit {
            for (i, _) in u.dim.iter().enumerate().filter(|(_, &p)| p != 0) {
                let basis = u.basis[i].clone().ok_or(UNITS)?;
                if self.axes[i]
                    .replace(basis.clone())
                    .is_some_and(|q| q != basis)
                {
                    return Err(UNITS.into());
                }
            }
        }
        Ok(())
    }
    fn label(&self, dim: Dimension, units: &Units) -> Result<String> {
        let mut result = String::new();
        for sign in [1, -1] {
            let mut join = if sign > 0 { "" } else { "/" };
            for (i, p) in dim.iter().enumerate().filter(|(_, p)| p.signum() == sign) {
                let base = self.axes[i].as_ref();
                let (name, _) = units
                    .atoms
                    .iter()
                    .find(|(_, u)| u.first() && u.dim[i] == 1 && u.basis[i].as_ref() == base)
                    .ok_or(UNITS)?;
                result += join;
                result += name;
                join = "*";
                if p.abs() != 1 {
                    result += &format!("^{}", p.abs());
                }
            }
        }
        Ok(result)
    }
}

struct Slot {
    role: String,
    dim: Option<Dimension>,
    named: bool,
}

fn slot<'a>(slots: &'a [Slot], label: &str, dim: Option<Dimension>) -> Result<&'a Slot> {
    let mut slots = slots
        .iter()
        .filter(|s| (label.is_empty() && !s.named) || s.role == label)
        .peekable();
    slots.peek().ok_or(ROLE)?;
    let mut possible = slots.filter(|s| dim.is_none_or(|d| s.dim == Some(d)));
    let found = possible.next().ok_or(UNITS)?;
    if possible.next().is_some() || label.is_empty() && dim.is_none() {
        return Err(ROLE.into());
    }
    Ok(found)
}

fn literal<'a>(s: &'a str, units: &Units) -> Result<(&'a str, Option<Unit>)> {
    let n = s
        .bytes()
        .take_while(|b| b.is_ascii_digit() || matches!(*b, b'.' | b'/' | b'-'))
        .count();
    let (a, t) = s.split_at(n);
    let b = a.strip_prefix('-').unwrap_or(a);
    if b.is_empty() || b.contains('-') || a.len() > 48 || !b.ends_with(|c: char| c.is_ascii_digit())
    {
        return Err(BAD.into());
    }
    polynomial::rational(&json!(a))?;
    let tail = t.trim();
    Ok((
        a,
        if tail.is_empty() {
            None
        } else {
            Some(units.parse(tail)?)
        },
    ))
}

fn question<'a>(target: &'a str, units: &Units) -> Result<(&'a str, Option<(&'a str, Unit)>)> {
    match target.split_once(" in ") {
        Some((role, unit)) => Ok((role.trim(), Some((unit, units.parse(unit)?)))),
        None => Ok((target.trim(), None)),
    }
}

struct Frame<'a> {
    source: &'a str,
    observed: Observed,
    units: Units<'a>,
    types: theory::Theory<'a>,
    output: Option<(&'a str, Unit)>,
    objects: BTreeMap<&'a str, Vec<Slot>>,
    theory: Vec<String>,
    evidence: Vec<Clause>,
}
impl<'a> Frame<'a> {
    // Keep unit-bearing statements for replay and convert only the equations
    // consumed by the theory reader.
    fn record(&mut self, span: &str, statement: String, measured: Option<String>) {
        self.theory.push(statement.clone());
        self.quote(span, measured.unwrap_or(statement));
    }
    fn quote(&mut self, span: &str, statement: String) {
        let start = span.as_ptr() as usize - self.source.as_ptr() as usize;
        self.evidence.push(Clause {
            start,
            end: start + span.len(),
            statements: vec![statement],
        });
    }
    fn declare(&mut self, span: &str, id: &'a str, kind: &str) -> Result<()> {
        if !id.starts_with(|c: char| c.is_ascii_alphabetic())
            || !id.bytes().all(|c| c.is_ascii_alphanumeric())
        {
            return Err(BAD.into());
        }
        if !self.types.declares(kind) {
            return Err("unknown measurement type, declare it or include a file that does".into());
        }
        let mut slots = vec![];
        let units = &self.units;
        self.types.leaves(kind, "", 0, &mut |role, field| {
            if slots.len() >= 128 {
                return Err(super::LIMIT.into());
            }
            let unit = Some(field.unit).filter(|u| !u.is_empty());
            slots.push(Slot {
                role,
                dim: unit.map(|u| units.parse(u)).transpose()?.map(|u| u.dim),
                named: field.named,
            });
            Ok(())
        })?;
        if self.objects.insert(id, slots).is_some() {
            return Err(BAD.into());
        }
        self.record(span, format!("{id}:{kind}"), None);
        Ok(())
    }
    fn resolve(&self, key: &str, dim: Option<Dimension>) -> Result<(String, Option<Dimension>)> {
        let (id, role) = match key.split_once('.') {
            Some((_, "")) => return Err(BAD.into()),
            Some(pair) => pair,
            None => (key, ""),
        };
        let found = slot(self.objects.get(id).ok_or(BAD)?, role, dim)?;
        Ok((format!("{id}.{}", found.role), found.dim))
    }
    fn observe(&mut self, span: &str, key: &str, data: &str) -> Result<()> {
        let (x, u) = literal(data, &self.units)?;
        let (field, _) = self.resolve(key, u.as_ref().map(|u| u.dim))?;
        let rhs = match (&u, &self.output) {
            (Some(from), Some((_, to))) => {
                let scale = from.conversion(to)?;
                if scale.is_one() {
                    x.to_string()
                } else {
                    format!("({x})*({scale})")
                }
            }
            (_, None) => {
                self.observed.include(u.as_ref())?;
                x.to_string()
            }
            _ => return Err(UNITS.into()),
        };
        self.record(
            span,
            format!("{field}={rhs}"),
            u.map(|_| format!("{field}={data}")),
        );
        Ok(())
    }
    fn finish(mut self, span: &str, target: &str) -> Result<Problem> {
        let (name, dimension) = self.resolve(target, self.output.as_ref().map(|(_, u)| u.dim))?;
        self.record(
            span,
            format!("find {name}"),
            self.output
                .as_ref()
                .map(|(u, _)| format!("find {name} in {u}")),
        );
        let theory = self.theory.join("; ");
        let mut p = theory::read(&theory, &mut None)?;
        p.unit = match self.output {
            Some((u, _)) => Some(u.to_string()),
            None if self.observed.physical == Some(true) => {
                Some(self.observed.label(dimension.ok_or(UNITS)?, &self.units)?)
            }
            _ => None,
        };
        p.interpretation = Some(if p.unit.is_some() {
            let rows = self
                .evidence
                .iter()
                .flat_map(|c| &c.statements)
                .map(String::as_str)
                .collect::<Vec<_>>();
            let text = format!("Measure {}", rows.join("; "));
            if super::fits(&text) {
                text
            } else {
                self.source.to_owned()
            }
        } else {
            format!("Theory {theory}")
        });
        p.clauses = self.evidence;
        Ok(p)
    }
}

pub(super) fn read(source: &str, body: &str) -> Result<Problem> {
    let (facts, query) = body.rsplit_once(';').ok_or(BAD)?;
    let mut frame = Frame {
        source,
        output: None,
        observed: Observed::default(),
        units: Units::default(),
        types: theory::Theory::default(),
        objects: BTreeMap::new(),
        theory: vec![],
        evidence: vec![],
    };
    let mut spans = vec![];
    for span in facts.split(';').map(str::trim) {
        if let Some(def) = span.strip_prefix("unit ") {
            frame.units.declare(def)?;
            frame.quote(span, span.into());
        } else if let Some(def) = span.strip_prefix("type ") {
            frame.types.define(def)?;
            frame.record(span, span.into(), None);
        } else {
            spans.push(span);
        }
    }
    let target = query.trim().strip_prefix("find ").ok_or(BAD)?;
    let (target, output) = question(target, &frame.units)?;
    frame.output = output;
    for span in spans {
        if let Some((id, kind)) = span.split_once(':') {
            frame.declare(span, id.trim(), kind.trim())?;
        } else {
            let (left, right) = span.split_once('=').ok_or(BAD)?;
            let right = right.trim();
            if right.starts_with(|x: char| x.is_ascii_alphabetic()) {
                let (a, da) = frame.resolve(left.trim(), None)?;
                let (b, db) = frame.resolve(right, None)?;
                if da != db || frame.output.is_some() && da.is_none() {
                    return Err(UNITS.into());
                }
                frame.record(span, format!("{a}={b}"), None);
            } else {
                frame.observe(span, left.trim(), right)?;
            }
        }
    }
    frame.finish(query.trim(), target)
}
