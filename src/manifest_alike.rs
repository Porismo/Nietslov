//! Conditions on pairs of points, and changes that turn a choice into one
//! that counts as the same.
use super::*;

/// Two points with one minus or arrow between them. Points with a minus of
/// their own need parentheses.
fn ends(s: &str) -> Option<(&str, &'static str, &str)> {
    if let Some((a, b)) = s.split_once("->") {
        return Some((a, "->", b));
    }
    match goal::parts(s, '-').ok()?[..] {
        [a, b] => Some((a, "-", b)),
        _ => None,
    }
}

impl Compiler {
    /// `joined(points, pairs)` or `loop_free(pairs)`. A pair is `i-j` or
    /// `i->j`, perhaps with `if` and a condition. Pairs in parentheses can
    /// range over indices like the terms of a sum.
    pub(super) fn paths(&mut self, kind: &str, body: &str) -> Result<String> {
        if !self.finite {
            return Err(format!("{kind} needs unknowns with finite domains"));
        }
        let mut out = vec![];
        let mut rest = body.trim();
        if kind == "joined" {
            let end = match rest.find(']') {
                Some(i) if rest.starts_with('[') => i + 1,
                _ => rest.find(',').unwrap_or(rest.len()),
            };
            let (points, pairs) = rest.split_at(end);
            let points = match serde_json::from_str::<Vec<i64>>(points) {
                Ok(xs) => xs,
                Err(_) => self.axis(points.trim())?,
            };
            out.push(values(&points)?);
            rest = pairs.trim_start().strip_prefix(',').unwrap_or("").trim();
        }
        if quantified(rest)?.is_some() {
            self.pairs(rest, &mut out)?;
        } else if !rest.is_empty() {
            for item in goal::parts(rest, ',')? {
                let item = item.trim();
                match call(item).ok().filter(|_| item.starts_with('(')) {
                    Some((inner, "")) if quantified(inner)?.is_some() => {
                        self.pairs(inner, &mut out)?
                    }
                    _ => out.push(self.pair(item)?),
                }
            }
        }
        Ok(format!("{kind}({})", out.join(",")))
    }

    fn pairs(&mut self, body: &str, out: &mut Vec<String>) -> Result<()> {
        let (vars, filter, term) = quantified(body)?.ok_or("expected indexed pairs")?;
        self.for_indices(&vars, filter, &mut |c| {
            out.push(c.pair(term)?);
            Ok(())
        })
    }

    fn pair(&mut self, s: &str) -> Result<String> {
        let (pair, when) = match s.split_once(" if ") {
            Some((pair, when)) => (pair, Some(when)),
            None => (s, None),
        };
        let (a, arrow, b) = ends(pair).ok_or("expected a pair i-j or i->j")?;
        let point = |s: &str| -> Result<i64> {
            (self.integer(s, 0).ok())
                .filter(|&n| n >= 0)
                .ok_or_else(|| format!("expected a natural number for the point {}", s.trim()))
        };
        let mut text = format!("{}{arrow}{}", point(a)?, point(b)?);
        if let Some(when) = when {
            text = format!("{text} if {}", self.clause(when, 0)?.join(" & "));
        }
        self.charge(text.len() + 1)?;
        Ok(text)
    }

    /// Changes in cycle notation. Neighbouring swaps stand for all
    /// arrangements of a list.
    pub(super) fn alike(&mut self, d: &Declaration) -> Result<Option<String>> {
        if d.alike.is_empty() {
            return Ok(None);
        }
        if !self.finite || !matches!(d.goal, Goal::Count(_)) {
            return Err("alike needs finite domains and the goal count".into());
        }
        let mut out = vec![];
        for change in &d.alike {
            let mut lists = Names::new();
            for (id, domain) in &change.permute {
                self.bind(id)?;
                let axis = self.axis(domain)?;
                self.arrangements
                    .insert(id.clone(), axis.iter().map(|&v| (v, v)).collect());
                lists.insert(id.clone(), axis);
            }
            if change.map.is_empty() {
                return Err("a change needs a map".into());
            }
            let mut steps = vec![];
            for (id, axis) in &lists {
                for w in axis.windows(2) {
                    steps.push(Some((id.clone(), w[0], w[1])));
                }
            }
            if lists.is_empty() {
                steps.push(None);
            }
            for step in steps {
                if let Some((id, a, b)) = &step {
                    let table = &mut self.arrangements[id];
                    table.insert(*a, *b);
                    table.insert(*b, *a);
                }
                out.push(self.change(d, &change.map)?);
                if let Some((id, a, b)) = &step {
                    let table = &mut self.arrangements[id];
                    table.insert(*a, *a);
                    table.insert(*b, *b);
                }
            }
            for id in lists.keys() {
                self.arrangements.shift_remove(id);
            }
        }
        out.retain(|c| !c.is_empty());
        Ok((!out.is_empty()).then(|| format!("alike {}", out.join(","))))
    }

    /// `new coordinate = expression in one old coordinate`, for all indices.
    fn change(&mut self, d: &Declaration, map: &Names<String>) -> Result<String> {
        // From an old coordinate and value to the new ones.
        let mut to: BTreeMap<(String, i64), (String, i64)> = BTreeMap::new();
        let mut whole = true;
        for (left, right) in map {
            let (id, args) = match left.split_once('(') {
                Some((id, args)) => (id.trim(), args.trim_end().strip_suffix(')')),
                None => (left.trim(), Some("")),
            };
            let bad = || format!("expected an unknown with its indices in place of {left}");
            let args = args.ok_or_else(bad)?;
            let names: Vec<&str> = match args.trim() {
                "" => vec![],
                args => args.split(',').map(str::trim).collect(),
            };
            let cells = self.cells.get(id).ok_or_else(bad)?.clone();
            for (i, name) in names.iter().enumerate() {
                self.bind(name)?;
                if names[..i].contains(name) {
                    return Err(bad());
                }
            }
            for (key, new) in cells {
                if key.len() != names.len() {
                    return Err(bad());
                }
                for (name, &k) in names.iter().zip(&key) {
                    self.indices.insert(name.to_string(), k);
                }
                let result = (|| {
                    let (head, old, tail, from) = self.source(right)?;
                    for v in self.range(d, &from)? {
                        let w = self.integer(&format!("{head}({v}){tail}"), 0)?;
                        whole &= v == w;
                        let target = (new.clone(), w);
                        let known = to.insert((old.clone(), v), target.clone());
                        if known.is_some_and(|k| k != target) {
                            return Err("a change can move a coordinate only once".to_string());
                        }
                    }
                    Ok(())
                })();
                for name in &names {
                    self.indices.shift_remove(*name);
                }
                result?;
                self.charge(new.len() + right.len())?;
            }
        }
        let mut text = String::new();
        while let Some((start, mut next)) = to.pop_first() {
            let mut cycle = vec![start.clone()];
            while next != start {
                cycle.push(next.clone());
                next = to.remove(&next).ok_or("a change has to be reversible")?;
            }
            if cycle.len() > 1 {
                if whole {
                    // The same for all values, so name the unknowns alone.
                    let ids: Vec<&str> = cycle.iter().map(|c| c.0.as_str()).collect();
                    to.retain(|k, _| !ids.contains(&k.0.as_str()));
                    text.push_str(&format!("({})", ids.join(",")));
                } else {
                    let ids: Vec<String> =
                        cycle.iter().map(|(id, v)| format!("{id}={v}")).collect();
                    text.push_str(&format!("({})", ids.join(",")));
                }
            }
        }
        Ok(text)
    }

    /// Split an expression at the only coordinate in it. Returns the text
    /// before, the coordinate, the text after and the name of the unknown.
    fn source<'a>(&mut self, s: &'a str) -> Result<(&'a str, String, &'a str, String)> {
        let mut found = None;
        let mut i = 0;
        while i < s.len() {
            let n = (s[i..].bytes())
                .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
                .count();
            if n == 0 {
                i += s[i..].chars().next().map_or(1, char::len_utf8);
                continue;
            }
            let id = &s[i..i + n];
            let Some(cells) = self.cells.get(id) else {
                i += n;
                continue;
            };
            let (key, tail) = if cells.contains_key(&vec![]) {
                (vec![], &s[i + n..])
            } else {
                let (body, tail) = call(s[i + n..].trim_start())?;
                let mut key = (goal::parts(body, ',')?.into_iter())
                    .map(|a| self.integer(a, 0))
                    .collect::<Result<Vec<_>>>()?;
                if self.set_functions.contains(id) {
                    key.sort_unstable();
                }
                (key, tail)
            };
            let symbol = self.cell(id, &key)?;
            if found
                .replace((&s[..i], symbol, tail, id.to_string()))
                .is_some()
            {
                return Err("a change maps from one coordinate at a time".into());
            }
            i = s.len() - tail.len();
        }
        found.ok_or_else(|| format!("expected a coordinate in {s}"))
    }

    fn range(&self, d: &Declaration, id: &str) -> Result<Vec<i64>> {
        let domain = match &d.unknowns[id] {
            Unknown::Scalar(domain)
            | Unknown::Object(
                Object::Matrix { domain, .. } | Object::Function { to: domain, .. },
            ) => domain,
            _ => return Err("a change needs finite domains".into()),
        };
        match domain {
            Domain::Values(xs) => Ok(xs.clone()),
            Domain::Named(s) => self.axis(s),
            Domain::Weighted { .. } => Err("weighted domains do not support alike".into()),
            Domain::Random(_) => Err("a change needs finite domains".into()),
        }
    }
}
