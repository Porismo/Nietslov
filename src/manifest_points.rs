//! A family of points asked about as a whole. Rows and goals about all
//! points or all pairs are passed on as such, without any coordinates.
use super::*;

/// A family with more coordinates of pairs than this is not written out.
const WRITTEN: usize = 640;
const TERMS: [&str; 4] = ["norm2", "dot", "distance2", "indicator"];

/// Index names of a declaration and the place of each in a pair.
type Places<'a> = Vec<(&'a str, char)>;

struct Points<'a> {
    compiler: &'a Compiler,
    name: &'a str,
    count: usize,
}

/// The word that opens a text, and the rest.
fn word(s: &str) -> (&str, &str) {
    let end = s.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'));
    s.split_at(end.unwrap_or(s.len()))
}

impl Points<'_> {
    /// Every index becomes the first or the second one of a pair.
    fn term(&self, s: &str, places: &Places) -> Option<String> {
        let (mut out, mut rest) = (String::new(), s.trim());
        while let Some(c) = rest.chars().next() {
            if !c.is_ascii_alphabetic() {
                out.push(c);
                rest = &rest[c.len_utf8()..];
                continue;
            }
            let (id, tail) = word(rest);
            rest = tail;
            if let Some((_, k)) = places.iter().find(|(n, _)| *n == id) {
                out.push(*k);
            } else if id == self.name || TERMS.contains(&id) {
                out += id;
            } else {
                out += &format!("({})", self.compiler.numbers.get(id)?);
            }
        }
        Some(out)
    }

    /// The points or pairs that the indices run through.
    fn range<'a>(
        &self,
        vars: &[(&'a str, &str)],
        filter: Option<&str>,
    ) -> Result<Option<Vec<(&'static str, Places<'a>)>>> {
        let all = (1..=self.count as i64).collect::<Vec<_>>();
        for (id, domain) in vars {
            self.compiler.bind(id)?;
            let mut axis = self.compiler.axis(domain)?;
            axis.sort_unstable();
            if axis != all {
                return Ok(None);
            }
        }
        let pair = |a: &&'a str, b: &&'a str| ("i<j", vec![(*a, 'i'), (*b, 'j')]);
        Ok(match (vars, filter) {
            ([(a, _)], None) => Some(vec![("i", vec![(*a, 'i')])]),
            ([(a, _), (b, _)], filter) if a != b => {
                let filter = filter.map(|f| f.replace(' ', ""));
                let is = |x: &str, op: &str, y: &str| {
                    filter.as_ref().is_some_and(|f| *f == format!("{x}{op}{y}"))
                };
                if is(a, "<", b) || is(b, ">", a) {
                    Some(vec![pair(a, b)])
                } else if is(b, "<", a) || is(a, ">", b) {
                    Some(vec![pair(b, a)])
                } else if is(a, "!=", b) || is(b, "!=", a) {
                    Some(vec![pair(a, b), pair(b, a)])
                } else if filter.is_none() {
                    let same = ("i", vec![(*a, 'i'), (*b, 'i')]);
                    Some(vec![pair(a, b), pair(b, a), same])
                } else {
                    None
                }
            }
            _ => None,
        })
    }

    fn goal(&self, s: &str) -> Result<Option<String>> {
        let (mut out, mut rest) = (String::new(), s.trim());
        while let Some(c) = rest.chars().next() {
            if !c.is_ascii_alphabetic() {
                out.push(c);
                rest = &rest[c.len_utf8()..];
                continue;
            }
            let (id, tail) = word(rest);
            if let Some(n) = self.compiler.numbers.get(id) {
                out += &format!("({n})");
                rest = tail;
                continue;
            }
            if !["sum", "product", "min", "max"].contains(&id) || !tail.starts_with('(') {
                return Ok(None);
            }
            let (body, tail) = call(tail)?;
            rest = tail;
            let Some((vars, filter, term)) = quantified(body)? else {
                return Ok(None);
            };
            let Some(ranges) = self.range(&vars, filter)? else {
                return Ok(None);
            };
            let mut parts = vec![];
            for (range, places) in ranges {
                let Some(term) = self.term(term, &places) else {
                    return Ok(None);
                };
                parts.push(format!("{id}({range}: {term})"));
            }
            match &parts[..] {
                [part] => out += part,
                parts if id == "sum" => out += &format!("({})", parts.join("+")),
                _ => return Ok(None),
            }
        }
        Ok(Some(out))
    }
}

/// The question without coordinates, or None if they have to be written.
pub(super) fn compile(compiler: &Compiler, d: &Declaration) -> Result<Option<String>> {
    let (op, goal) = match &d.goal {
        Goal::Minimum(goal) => ("minimum", goal),
        Goal::Maximum(goal) => ("maximum", goal),
        _ => return Ok(None),
    };
    let Some((name, Unknown::Object(Object::Vectors { count, dimension }))) = d.unknowns.first()
    else {
        return Ok(None);
    };
    let whole = goal.contains("product(") || goal.contains("indicator(");
    let size = (count * count.saturating_sub(1) / 2).saturating_mul(*dimension);
    if d.unknowns.len() > 1 || !d.definitions.is_empty() || size <= WRITTEN && !whole {
        return Ok(None);
    }
    let points = Points {
        compiler,
        name,
        count: *count,
    };
    let mut text = format!("Model points {name}[{count}] in {dimension}");
    for c in &d.constraints {
        let Constraint::Each {
            forall,
            filter,
            require,
        } = c
        else {
            return Ok(None);
        };
        let vars = forall.iter().map(|(a, b)| (a.as_str(), b.as_str()));
        let Some(ranges) = points.range(&vars.collect::<Vec<_>>(), filter.as_deref())? else {
            return Ok(None);
        };
        for (range, places) in ranges {
            let Some(row) = points
                .term(require, &places)
                .filter(|r| !r.contains(['&', '|']))
            else {
                return Ok(None);
            };
            text += &format!("; all {range}: {row}");
        }
    }
    let Some(goal) = points.goal(goal)? else {
        return Ok(None);
    };
    Ok(Some(format!("{text}; {op} {goal}")))
}
