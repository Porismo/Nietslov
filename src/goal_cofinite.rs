//! Project independent linear equations A(x)y + B(x) = 0 onto x.
//! Off the zeros of A, choose y = -B/A. At a zero any y works exactly
//! when B also vanishes. This argument works over both Q and R.
use super::{candidates, number, spend, Answer, Problem, HEADER, Q, UNKNOWN, ZEROS};
use crate::{
    goal::{input::Expr, Goal},
    questions, Int, Result,
};
use num_traits::Zero;
use std::{collections::BTreeSet, fmt::Write};

/// One equation A(x)y + B(x) = 0.
struct Row {
    place: usize,
    hidden: usize,
    /// A(x) is this number times the powers of all x - root.
    scale: Q,
    roots: Vec<Root>,
    /// The coefficients of B, lowest degree first.
    rest: Vec<Q>,
}

struct Root {
    at: Q,
    power: usize,
    /// B does not vanish there.
    excluded: bool,
}

pub(in crate::goal) fn image(p: &Problem, left: &mut usize) -> Result<Answer> {
    let roots = rows(p, left)?.into_iter().flat_map(|r| r.roots);
    let excluded = roots.filter(|r| r.excluded).map(|r| r.at);
    let excluded = excluded.collect::<BTreeSet<_>>();
    Ok(Answer::Cofinite {
        excluded: excluded.iter().map(ToString::to_string).collect(),
    })
}

fn rows(p: &Problem, left: &mut usize) -> Result<Vec<Row>> {
    let Some((Expr::Variable(x), _, _)) = &p.target else {
        return Err(UNKNOWN.into());
    };
    if p.task != Goal::Image
        || p.quotient.is_some()
        || p.finite.is_some()
        || p.space.is_some()
        || p.periodic.is_some()
        || !p.guards.is_empty()
        || p.original.len() != p.rows.len()
    {
        return Err(UNKNOWN.into());
    }
    spend(left, 1)?;
    let mut used = BTreeSet::new();
    let mut out = vec![];
    for (place, (row, den)) in p.rows.iter().enumerate() {
        spend(left, row.len() + 1)?;
        if row.is_empty() {
            continue;
        }
        let mut hidden = None;
        let mut coefficients = [vec![], vec![]];
        for (m, c) in row {
            let degree = m[*x];
            if degree > super::MAX_DEGREE || c.bits() > 1024 {
                return Err(UNKNOWN.into());
            }
            let mut k = 0;
            for (j, &d) in m.iter().enumerate() {
                if j != *x && d != 0 {
                    if d != 1 || k != 0 || hidden.replace(j).is_some_and(|h| h != j) {
                        return Err(UNKNOWN.into());
                    }
                    k = 1;
                }
            }
            let v = &mut coefficients[k];
            if v.len() <= degree {
                v.resize(degree + 1, Int::zero());
            }
            v[degree] += c;
        }
        let [b, mut a] = coefficients;
        let hidden = hidden.ok_or(UNKNOWN)?;
        // A shared hidden coordinate could impose a consistency equation.
        if !used.insert(hidden) || a.last().is_none_or(Zero::is_zero) {
            return Err(UNKNOWN.into());
        }
        let scale = Q::new(a.last().unwrap().clone(), den.clone());
        let mut roots = vec![];
        let cs = a.iter().cloned().map(Q::from_integer).collect::<Vec<_>>();
        let found = match a.len() {
            1 => vec![],
            _ => candidates(&cs, left)?,
        };
        for r in found {
            let factor = [-r.numer(), r.denom().clone()];
            let degree = a.len();
            while a.len() > 1 {
                spend(left, a.len())?;
                let Some(next) = questions::divide(&a, &factor) else {
                    break;
                };
                a = next;
            }
            if a.len() == degree {
                return Err(UNKNOWN.into());
            }
            spend(left, b.len())?;
            let excluded = !b.is_empty() && questions::divide(&b, &factor).is_none();
            if excluded {
                number(&r.to_string())?;
            }
            roots.push(Root {
                at: r,
                power: degree - a.len(),
                excluded,
            });
        }
        // Every possible exception must be covered by exact division.
        if a.len() != 1 {
            return Err(UNKNOWN.into());
        }
        out.push(Row {
            place,
            hidden,
            scale,
            roots,
            rest: b.into_iter().map(|c| Q::new(c, den.clone())).collect(),
        });
    }
    Ok(out)
}

/// The parts of a conjunction. A single one has no brackets.
pub(in crate::goal) fn several(parts: &[String]) -> String {
    match parts {
        [one] => one.clone(),
        _ => format!("⟨{}⟩", parts.join(", ")),
    }
}

/// The observed values are exactly those outside the list. This holds in
/// every field that contains the rational numbers.
pub(in crate::goal) fn lean(p: &Problem, left: &mut usize) -> Result<String> {
    let rows = rows(p, left)?;
    let Some((Expr::Variable(x), _, _)) = &p.target else {
        return Err(UNKNOWN.into());
    };
    let excluded = |r: &&Root| r.excluded;
    let all = rows.iter().flat_map(|r| r.roots.iter().filter(excluded));
    let all = all.map(|r| &r.at).collect::<BTreeSet<_>>();
    let all = all.into_iter().collect::<Vec<_>>();
    // An unknown without an equation of its own can have any value.
    let own = |i: usize| i == *x || rows.iter().any(|r| r.hidden == i);
    let names = (0..p.vars.len()).map(|i| match own(i) {
        true => format!("v{i}"),
        false => format!("_v{i}"),
    });
    let names = names.collect::<Vec<_>>();
    let mut facts = String::new();
    for e in &p.original {
        write!(facts, "{} = 0 ∧ ", e.lean()).unwrap();
    }
    let outside = match all[..] {
        [] => "True".into(),
        _ => all
            .iter()
            .map(|r| format!("t ≠ ({r} : K)"))
            .collect::<Vec<_>>()
            .join(" ∧ "),
    };
    let claim = format!("(∃ {} : K, {facts}v{x} = t) ↔ {outside}", names.join(" "));
    let mut proof = String::from("by\n  constructor\n");
    // An excluded value makes its equation a false one between numbers.
    let given = (0..p.original.len())
        .map(|i| format!("h{i}, "))
        .collect::<String>();
    match all[..] {
        [] => proof.push_str("  · exact fun _ => trivial\n"),
        _ => writeln!(
            proof,
            "  · rintro ⟨{}, {given}rfl⟩\n    refine {}",
            names.join(", "),
            several(&vec!["?_".into(); all.len()])
        )
        .unwrap(),
    }
    for r in &all {
        let fails = |row: &&Row| row.roots.iter().any(|q| q.excluded && q.at == **r);
        let place = rows.iter().find(fails).ok_or(UNKNOWN)?.place;
        writeln!(proof, "    · intro e; rw [e] at h{place}; grind only").unwrap();
    }
    // Any other value leaves each equation a solution of its own.
    let apart = (0..all.len()).map(|i| format!("n{i}")).collect::<Vec<_>>();
    let apart = match all[..] {
        [] => "_".into(),
        _ => several(&apart),
    };
    writeln!(proof, "  · revert t; rintro v{x} {apart}").unwrap();
    for row in &rows {
        let mut factors = format!("({} : K)", row.scale);
        let mut cases = String::new();
        let terms = row.rest.iter().enumerate().filter(|(_, c)| !c.is_zero());
        let rest = terms.map(|(k, c)| format!(" + ({c} : K) * v{x} ^ {k}"));
        let rest = rest.collect::<String>();
        for Root {
            at,
            power,
            excluded,
        } in &row.roots
        {
            write!(factors, " * (v{x} - ({at} : K)) ^ {power}").unwrap();
            let end = match all.iter().position(|e| *excluded && *e == at) {
                Some(i) => format!("exact absurd e n{i}"),
                None if rest.is_empty() => "rfl".into(),
                None => "rw [e]; grind only".into(),
            };
            // The last factor comes off first.
            cases = format!(
                "      rcases split z with z | z
      rotate_left
      · have e : v{x} = ({at} : K) := by have := power z; grind only
        {end}
{cases}"
            );
        }
        writeln!(
            proof,
            "    obtain ⟨v{}, h{}⟩ : ∃ v{} : K, {} = 0 := by
      refine solve _ ({factors}) (0{rest}) (fun _ => ?_) fun z => ?_
      · grind
{cases}      exact absurd z (by grind only)",
            row.hidden,
            row.place,
            row.hidden,
            p.original[row.place].lean()
        )
        .unwrap();
    }
    let point = names
        .iter()
        .map(|n| if n.starts_with('_') { "0" } else { n });
    let point = point.collect::<Vec<_>>().join(", ");
    let solved = |i| rows.iter().any(|r| r.place == i);
    let facts = (0..p.original.len()).map(|i| match solved(i) {
        true => format!("h{i}, "),
        // An equation without unknowns.
        false => "by grind, ".into(),
    });
    let facts = facts.collect::<String>();
    writeln!(proof, "    exact ⟨{point}, {facts}rfl⟩").unwrap();
    let params = " {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (t : K)";
    let theorem = p.theorem(params, &claim, &proof);
    Ok(format!(
        "{HEADER}{ZEROS}{theorem}\n#print axioms certified\n"
    ))
}
