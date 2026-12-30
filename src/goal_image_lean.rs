//! Lean proofs for images of one unknown under comparisons. The equations
//! leave finitely many values. The comparisons and the target are then
//! statements about numbers.
use super::{
    cofinite::several, number, spend, Answer, Problem, Projection, Result, HEADER, LIMIT, ORDERED,
    Q, UNKNOWN, ZEROS,
};
use crate::Int;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::{collections::VecDeque, fmt::Write};

/// Pieces of the line to try for one factor.
const PIECES: usize = 256;

/// A part of the line, and a polynomial in the distances from its ends.
struct Piece {
    from: Option<Q>,
    to: Option<Q>,
    terms: Vec<Int>,
}

/// Coefficients of `y^n * f(x/y)` for two linear forms in `u`.
fn moved(f: &[Q], x: &[Q; 2], y: &[Q; 2]) -> Vec<Q> {
    let times = |f: &[Q], x: &[Q; 2]| {
        let mut out = vec![Q::zero(); f.len() + 1];
        for (i, c) in f.iter().enumerate() {
            out[i] += c * &x[0];
            out[i + 1] += c * &x[1];
        }
        out
    };
    let (mut out, mut power) = (vec![Q::zero()], vec![Q::one()]);
    for c in f.iter().rev() {
        out = times(&out, x);
        for (o, p) in out.iter_mut().zip(&power) {
            *o += p * c;
        }
        power = times(&power, y);
    }
    out.truncate(f.len());
    out
}

/// Written in the distances from the ends of a piece, a polynomial without a
/// negative coefficient has no zero there. Cut the line until all pieces are
/// of this kind. A polynomial without real zeros has such pieces.
fn pieces(f: &[Q], left: &mut usize) -> Result<Vec<Piece>> {
    let one = [Q::one(), Q::zero()];
    let mut open = VecDeque::from([(None, Some(Q::zero())), (Some(Q::zero()), None)]);
    let mut done = vec![];
    while let Some((from, to)) = open.pop_front() {
        spend(left, f.len() * f.len())?;
        let cs = match (&from, &to) {
            (Some(a), Some(b)) => moved(f, &[a.clone(), b.clone()], &[Q::one(), Q::one()]),
            (Some(a), None) => moved(f, &[a.clone(), Q::one()], &one),
            (None, Some(b)) => moved(f, &[b.clone(), -Q::one()], &one),
            _ => return Err(UNKNOWN.into()),
        };
        let zero = Q::zero();
        if cs[0] > zero && cs[f.len() - 1] > zero && cs.iter().all(|c| *c >= zero) {
            let scale = cs.iter().fold(Int::one(), |d, c| d.lcm(c.denom()));
            let terms = cs.iter().map(|c| (c * &scale).to_integer()).collect();
            done.push(Piece { from, to, terms });
            continue;
        }
        if done.len() + open.len() > PIECES {
            return Err(LIMIT.into());
        }
        let two = Q::from_integer(2.into());
        let far = |end: &Q| if end.is_zero() { Q::one() } else { end * &two };
        let cut = match (&from, &to) {
            (Some(a), Some(b)) => (a + b) / two,
            (Some(a), None) => far(a),
            (None, Some(b)) => -far(&-b),
            _ => return Err(UNKNOWN.into()),
        };
        open.extend([(from, Some(cut.clone())), (Some(cut), to)]);
    }
    // The piece without a lower end comes first.
    done.sort_by(|a, b| a.from.cmp(&b.from));
    Ok(done)
}

/// A factor and the proof that it has no zero.
pub(in crate::goal) fn apart(f: &[Q], left: &mut usize) -> Result<(String, String)> {
    let terms = f.iter().enumerate().filter(|(_, c)| !c.is_zero());
    let terms = terms.map(|(i, c)| format!("({c} : K) * t ^ {i}"));
    let factor = terms.collect::<Vec<_>>().join(" + ");
    let mut proof = String::new();
    for Piece { from, to, terms } in pieces(f, left)? {
        let (u, w) = match (&from, &to) {
            (Some(a), Some(b)) => (format!("t - ({a} : K)"), format!("({b} : K) - t")),
            (Some(a), None) => (format!("t - ({a} : K)"), "1".into()),
            (None, Some(b)) => (format!("({b} : K) - t"), "1".into()),
            _ => return Err(UNKNOWN.into()),
        };
        if let Some(b) = &to {
            writeln!(
                proof,
                "  rcases Std.le_total (a := t) (b := ({b} : K)) with h | h"
            )
            .unwrap();
        }
        let (first, last) = (&terms[0], &terms[terms.len() - 1]);
        let inner = terms[1..terms.len() - 1].iter().map(Int::to_string);
        writeln!(
            proof,
            "  · have := blend_pos (u := {u}) (w := {w}) (by grind) (by grind) (by grind)
      (c := {first}) (d := {last}) [{}] (by decide) (by decide)
    simp only [blend, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    grind (ringSteps := 500000)",
            inner.collect::<Vec<_>>().join(", ")
        )
        .unwrap();
    }
    Ok((
        factor.clone(),
        format!("theorem apart{ORDERED} (t : K) : {factor} ≠ 0 := by\n  intro zero\n{proof}"),
    ))
}

impl Projection {
    pub(super) fn filtered_lean(
        &self,
        p: &Problem,
        a: &Answer,
        roots: &[String],
        left: &mut usize,
    ) -> Result<String> {
        let Answer::Image { values, examples } = a else {
            return Err(UNKNOWN.into());
        };
        let mut eq = p.original.iter().map(|e| e.lean()).collect::<Vec<_>>();
        let facts = eq.iter().map(|e| format!("{e} = 0")).collect::<Vec<_>>();
        let given = facts.iter().enumerate();
        let given = given.map(|(i, f)| format!(" (h{i} : {f})"));
        let given = given.collect::<String>();
        let names = (0..eq.len()).map(|i| format!("h{i}")).collect::<Vec<_>>();
        eq.push("(t - v0)".into());
        let (mut extra, mut lemma, mut cases) = <(String, String, String)>::default();
        for (i, r) in roots.iter().enumerate() {
            let own = if i + 1 < roots.len() { "(.inl e)" } else { "e" };
            let at = format!("{}{own}{}", "(.inr ".repeat(i), ")".repeat(i));
            // The last factor comes off first.
            cases = format!(
                "  rcases split ident with ident | e
  rotate_left
  · have e : t = ({r} : K) := by have := power e; grind only
    exact {at}
{cases}"
            );
        }
        if !self.positive_factor.is_empty() {
            let cs = self.positive_factor.iter().map(|c| number(c));
            let factor;
            (factor, lemma) = apart(&cs.collect::<Result<Vec<_>>>()?, left)?;
            extra = format!(" * ({factor})");
            cases = format!(
                "  rcases split ident with ident | e
  rotate_left
  · exact absurd e (apart t)
{cases}"
            );
        }
        let identity = self.identity(&eq, 1, roots, &extra)?;
        let any = |l: Vec<String>| match l.is_empty() {
            true => "False".into(),
            false => l.join(" ∨ "),
        };
        let covered = any(roots.iter().map(|r| format!("t = ({r} : K)")).collect());
        let query = p.target.as_ref().ok_or(UNKNOWN)?.0.lean();
        let is = |r: &String| format!("{query} = ({r} : K)");
        let (facts, guards) = (facts.join(" ∧ "), p.order_claim());
        let (mut claim, mut points) = <(String, String)>::default();
        for (r, x) in values.iter().zip(examples) {
            claim += &format!("(∃ v0 : K, {facts} ∧ ({guards}) ∧ {}) ∧ ", is(r));
            points += &format!("⟨({} : K), by grind⟩, ", x[&p.vars[0]]);
        }
        let taken = any(values.iter().map(is).collect());
        claim += &format!("∀ v0 : K, {facts} → ({guards}) → {taken}");
        // Without a value there is nothing but the last part.
        let points = match values.is_empty() {
            true => points,
            false => format!("refine ⟨{points}?_⟩\n  "),
        };
        let end = match roots.len() {
            0 => ".elim".into(),
            n => format!(" with {}\n  all_goals grind", vec!["rfl"; n].join(" | ")),
        };
        let theorem = p.theorem(
            ORDERED,
            &claim,
            &format!(
                "by
  {points}rintro v0 {} guard
  {} cover v0 v0 {} (by grind only){end}",
                several(&names),
                if roots.is_empty() { "exact" } else { "rcases" },
                names.join(" ")
            ),
        );
        Ok(format!(
            "{HEADER}{ZEROS}{lemma}theorem cover{ORDERED} (t v0 : K){given} (h : t - v0 = 0) :
    {covered} := by
  {identity}
  simp only [{}, h] at ident
  replace ident := ident.trans (show _ = (0 : K) by grind only)
{cases}  exact absurd ident (by grind only)
{theorem}
#print axioms certified
",
            names.join(", ")
        ))
    }
}
