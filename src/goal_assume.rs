//! A statement that a question brings along, such as a published theorem.
//! It acts like any other condition, and every answer that rests on it
//! lists it. Nothing here checks whether it is true.
use crate::Result;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::borrow::Cow;

/// Taken as true without proof. One that contradicts the other conditions
/// makes every conclusion provable.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Assumption {
    /// Where the statement comes from, such as "Watson 1918".
    pub name: String,
    /// A condition on the unknowns, written like a constraint.
    pub statement: String,
}

const MARK: &str = "assume ";
const SPELLING: &str = "expected assume NAME: STATEMENT between the unknowns and the question";

// The name ends at the first colon. A statement can contain colons itself.
fn marked(part: &str) -> Option<(&str, &str)> {
    let (name, statement) = part.trim_start().strip_prefix(MARK)?.split_once(':')?;
    Some((name.trim(), statement.trim()))
}

/// A name must survive the one-line form unchanged.
pub(crate) fn valid_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 256
        && name == name.trim()
        && !name.contains([';', ':'])
        && !name.chars().any(char::is_control)
}

/// Read every `assume NAME: STATEMENT` part of a model or a finite space and
/// leave each statement in its place as an ordinary condition.
pub(crate) fn split(text: &str) -> Result<(Cow<'_, str>, Vec<Assumption>)> {
    let parts: Vec<&str> = text.split(';').collect();
    if !parts.iter().any(|s| marked(s).is_some()) {
        return Ok((Cow::Borrowed(text), vec![]));
    }
    let head = text.trim_start();
    let space = head.starts_with("Space ");
    if !space && !head.starts_with("Model ") {
        return Err("assume needs a Model or Space question".into());
    }
    let mut list = vec![];
    let mut plain = Vec::with_capacity(parts.len());
    for (i, part) in parts.iter().enumerate() {
        let Some((name, statement)) = marked(part) else {
            plain.push(Cow::Borrowed(*part));
            continue;
        };
        if i + 1 == parts.len() || !valid_name(name) || statement.is_empty() {
            return Err(SPELLING.into());
        }
        list.push(Assumption {
            name: name.into(),
            statement: statement.into(),
        });
        // A finite space reads its conditions after where.
        plain.push(Cow::Owned(if space {
            format!(" where {statement}")
        } else {
            format!(" {statement}")
        }));
    }
    Ok((Cow::Owned(plain.join(";")), list))
}

/// The same question without its assumptions.
pub(crate) fn without(text: &str) -> String {
    let parts: Vec<&str> = text.split(';').filter(|s| marked(s).is_none()).collect();
    parts.join(";")
}

/// The one-line spelling of an assumption.
pub(crate) fn spell(name: &str, statement: &str) -> String {
    format!("{MARK}{name}: {statement}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statements_stay_as_conditions() {
        let text = "Model natural x,y; x*(x+1)=2*y; assume Watson 1918: x<=24; maximum x+y";
        let (plain, list) = split(text).unwrap();
        assert_eq!(plain, "Model natural x,y; x*(x+1)=2*y; x<=24; maximum x+y");
        assert_eq!(list[0].name, "Watson 1918");
        assert_eq!(list[0].statement, "x<=24");
        assert_eq!(without(text), "Model natural x,y; x*(x+1)=2*y; maximum x+y");
        let space = "Space x in 0..9; assume A: x>2; count";
        assert_eq!(split(space).unwrap().0, "Space x in 0..9; where x>2; count");
        for bad in [
            "Model natural x; x>0; assume : x<3; minimum x",
            "Model natural x; x>0; assume A: ; minimum x",
            "Model natural x; x>0; assume A: x<3",
            "Count x=1; assume A: x<3 over nonnegative integers",
        ] {
            assert!(split(bad).is_err(), "{bad}");
        }
        // Without a colon the part is an ordinary row.
        let row = "Model natural assume; assume >1; minimum assume";
        assert!(split(row).unwrap().1.is_empty());
    }
}
