//! The rows and the objective of a question as Lean source, in the order in
//! which its statement lists them.
use super::{minors, Domain, Graph, Node, Problem};
use crate::Result;

/// Longer source would only keep Lean busy.
const LENGTH: usize = 1 << 17;

#[derive(Default)]
pub(in crate::goal) struct Rows {
    pub least: Vec<String>,
    pub apart: Vec<String>,
    pub equal: Vec<String>,
    pub target: String,
}

fn long() -> String {
    "an expression of this length has no Lean export".into()
}

impl Graph {
    fn lean_nodes(&self) -> Result<Vec<Option<String>>> {
        let mut out: Vec<Option<String>> = vec![];
        for node in &self.nodes {
            let get = |i: usize| out[i].as_ref();
            let next = match node {
                Node::Var(i) => Some(format!("v{i}")),
                Node::Num(n) => Some(format!("({n} : K)")),
                Node::Binary(op @ ('+' | '-' | '*' | '/'), a, b) => {
                    get(*a).zip(get(*b)).map(|(a, b)| format!("({a} {op} {b})"))
                }
                Node::Binary(..) => None,
                Node::Power(a, k) => get(*a).map(|a| format!("({a} ^ {k})")),
                Node::Det(ids) => minors(ids, "1".to_string(), |sum, i, minor, plus| {
                    if sum.len() + minor.len() > LENGTH {
                        return None;
                    }
                    if sum.is_empty() {
                        sum.push('0');
                    }
                    *sum += &format!(" {} {} * ({minor})", if plus { '+' } else { '-' }, get(i)?);
                    Some(())
                })
                .map(|s| format!("({s})")),
            };
            out.push(next.filter(|s| s.len() <= LENGTH));
        }
        Ok(out)
    }

    fn lean_rows(&self) -> Result<Rows> {
        let nodes = self.lean_nodes()?;
        let get = |i: usize| nodes[i].clone().ok_or_else(long);
        let mut rows = Rows {
            target: get(self.target)?,
            ..Rows::default()
        };
        for (i, d) in self.domains.iter().enumerate() {
            match d {
                Domain::Nonnegative => rows.least.push(format!("0 ≤ v{i}")),
                Domain::Positive => rows.least.push(format!("0 < v{i}")),
                Domain::Finite(values) => {
                    let factors: Vec<_> = values.iter().map(|v| format!("(v{i} - ({v} : K))")).collect();
                    rows.equal.push(format!("{} = 0", factors.join(" * ")));
                }
                _ => {}
            }
        }
        for &(a, op, b) in &self.rows {
            let (a, b) = (get(a)?, get(b)?);
            match op {
                "=" => rows.equal.push(format!("{a} = {b}")),
                "!=" => rows.apart.push(format!("{a} ≠ {b}")),
                "<=" => rows.least.push(format!("{a} ≤ {b}")),
                "<" => rows.least.push(format!("{a} < {b}")),
                ">=" => rows.least.push(format!("{b} ≤ {a}")),
                _ => rows.least.push(format!("{b} < {a}")),
            }
        }
        Ok(rows)
    }
}

impl Problem {
    /// The question in Lean over an ordered field K.
    pub(in crate::goal) fn lean_rows(&self) -> Result<Rows> {
        match &self.space {
            Some(super::super::Space::Factored(g)) => g.lean_rows(),
            Some(_) => Err(long()),
            None => {
                let mut rows = Rows {
                    target: self.target.as_ref().ok_or_else(long)?.0.lean(),
                    equal: self.original.iter().map(|e| format!("{} = 0", e.lean())).collect(),
                    ..Rows::default()
                };
                for g in &self.guards {
                    let claim = g.claim().replace("Rat", "K");
                    if claim.contains('≠') { &mut rows.apart } else { &mut rows.least }.push(claim);
                }
                Ok(rows)
            }
        }
    }
}
