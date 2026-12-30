//! A Lean proof for averages over random unknowns. The file states the laws
//! and the polynomials as they are. A mean is any function that treats
//! polynomials as every mean does.
use super::*;
use std::fmt::Write;

const THEORY: &str = include_str!("../lean/Means.lean");
/// Lean needs up to fifteen seconds for this many exponents.
const EXPONENTS: usize = 1 << 13;

/// One average that the question asks for.
pub(in super::super) struct Average {
    pub body: String,
    pub names: Vec<String>,
    pub terms: crate::polynomial::Terms,
    pub den: crate::Int,
    pub value: Q,
}

/// It stands for an average. A declared name is never as long.
pub(super) fn name(i: usize) -> String {
    format!("average_over_random_unknowns_{i}")
}

/// Put something else in the place of each variable of a formula.
fn filled(text: &str, with: impl Fn(usize) -> Option<String>) -> Result<String> {
    let mut parts = text.split('v');
    let mut out = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        let end = part.find(|c: char| !c.is_ascii_digit());
        let (i, rest) = part.split_at(end.unwrap_or(part.len()));
        out += &i.parse().ok().and_then(&with).ok_or("unknown variable")?;
        out += rest;
    }
    Ok(out)
}

impl Compiler {
    /// `text` is the compiled question with a name for each average.
    pub(in super::super) fn lean_averages(
        &mut self,
        text: &str,
        averages: &[Average],
        answer: &goal::Answer,
    ) -> Result<String> {
        const NONE: &str = "this function of averages has no Lean export";
        let goal::Answer::Value { value } = answer else {
            return Err(NONE.into());
        };
        let value = value.parse::<Q>().map_err(|_| NONE)?;
        let names = (0..averages.len()).map(name).collect::<Vec<_>>();
        let outer = text.strip_prefix("Evaluate ").ok_or(NONE)?;
        let outer = goal::lean_formula(outer, &names).map_err(|e| match e == goal::LIMIT {
            true => e,
            false => NONE.into(),
        })?;
        // Every unknown that an average mentions, and its highest exponent.
        let mut tops = Names::<usize>::new();
        for (id, _) in &self.laws {
            let top = averages.iter().filter_map(|a| {
                let i = a.names.iter().position(|n| n == id)?;
                a.terms.iter().map(|(m, _)| m[i]).max()
            });
            if let Some(top) = top.max() {
                tops.insert(id.clone(), top);
            }
        }
        let size = averages.iter().map(|a| a.terms.len()).sum::<usize>();
        if size * (tops.len() + 1) > EXPONENTS {
            return Err("Lean table limit".into());
        }
        let laws = (tops.iter())
            .map(|(id, &top)| {
                let law = match self.laws[id].clone() {
                    Law::Normal { mean, variance } => {
                        let (m, v) = (self.exact(&mean)?, self.exact(&variance)?);
                        format!(".normal ({m}) ({v})")
                    }
                    Law::Uniform([a, b]) => {
                        format!(".uniform ({}) ({})", self.exact(&a)?, self.exact(&b)?)
                    }
                    law @ Law::Moments(_) => {
                        let list = self.moments(&law, top)?;
                        let list = list.iter().map(Q::to_string).collect::<Vec<_>>();
                        format!(".given [{}]", list.join(", "))
                    }
                    Law::Discrete(pairs) => {
                        let mut parts = Vec::with_capacity(pairs.len());
                        for [x, w] in &pairs {
                            let (xv, wv) = (self.exact(x)?, self.exact(w)?);
                            parts.push(format!("(({xv}), ({wv}))"));
                        }
                        format!(".discrete [{}]", parts.join(", "))
                    }
                };
                Ok(format!("  {law}"))
            })
            .collect::<Result<Vec<_>>>()?;
        let known = tops.keys().enumerate();
        let known = known.map(|(i, id)| format!(" x {i} is {id}."));
        let known = known.collect::<String>();
        let mut proof = String::new();
        let mut bodies = vec![];
        for (n, a) in averages.iter().enumerate() {
            let at = |i: usize| tops.get_index_of(a.names.get(i)?);
            let body = goal::lean_formula(&a.body, &a.names)?;
            let body = filled(&body, |i| at(i).map(|i| format!("x {i}")))?;
            let x = if body.contains('x') { "x" } else { "_" };
            let parts = a.terms.iter().map(|(m, c)| {
                let mut powers = vec![0; tops.len()];
                for (i, k) in m.iter().enumerate() {
                    powers[at(i).ok_or("unknown variable")?] = *k;
                }
                Ok(format!("⟨{c}, {}, {powers:?}⟩", a.den))
            });
            let parts = parts.collect::<Result<Vec<_>>>()?.join(",\n      ");
            let (over, under) = (a.value.numer(), a.value.denom());
            writeln!(
                proof,
                "  have e{n} := mean_eq mean (f := fun {x} => {body})
    (l := [{parts}])
    (fun x => by simp only [sum, power]; grind (ringSteps := 500000))
    (a := {over}) (b := {under}) (by decide) (by decide +kernel)"
            )
            .unwrap();
            bodies.push(format!("E (fun {x} => {body})"));
        }
        let claim = filled(&outer, |i| bodies.get(i).cloned())?;
        let used = (0..averages.len()).map(|n| format!("e{n}"));
        Ok(format!(
            "import Std

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

{THEORY}
open Nietslov.Means

/-- The laws of the random unknowns.{known} -/
def laws : List Law := [
{}]

/-- What every mean over independent unknowns with these laws gives. -/
theorem certified {{K : Type}} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
    (E : ((Nat → K) → K) → K) (mean : Mean laws E) :
    {claim} = ({value} : K) := by
{proof}  rw [{}]
  grind
#print axioms certified
",
            laws.join(",\n"),
            used.collect::<Vec<_>>().join(", ")
        ))
    }
}
