//! Recover the affine hull of a nonempty real model. Equalities give
//! containment. Independent feasible displacements prove completeness.
use super::{
    feasible::{affine, charge, refuted, Sign},
    scalar, Answer, Goal, Problem, Terms, Test, Q,
};
use crate::{
    goal::{projection, Trial},
    linear, Result,
};
use num_traits::{One, Signed, Zero};

const MISSING: &str = "no certified affine hull";

fn row(terms: &Terms, n: usize) -> Vec<Q> {
    let mut r = vec![Q::zero(); n + 1];
    for (m, c) in terms {
        r[m.iter().position(|&e| e == 1).unwrap_or(n)] = Q::from_integer(c.clone());
    }
    r
}

struct Hull {
    origin: Vec<Q>,
    axes: linear::Kernel,
    point: Vec<Q>,
    tight: String,
}

impl Problem {
    /// The steps of a proof that inequality `i` is never positive, if the
    /// conditions add up to one.
    fn forced_zero(&self, i: usize, left: &mut usize) -> Result<Option<String>> {
        let (mut rows, guards) = self.affine_rows(left)?;
        let equations = rows.len() - guards.len();
        let own = equations + guards.iter().position(|&g| g == i).ok_or(MISSING)?;
        rows[own].sign = Sign::Positive;
        let Some(weights) = refuted(&rows, left)? else {
            return Ok(None);
        };
        let by = weights[own].clone();
        if !by.is_positive() {
            return Err(MISSING.into());
        }
        let named = (0..self.rows.len()).filter(|&k| affine(&self.rows[k].0));
        let mut sum = "(0 : K)".to_string();
        let mut used = String::new();
        for (k, w) in named.zip(&weights).filter(|x| !x.1.is_zero()) {
            sum += &format!(" + ({} : K) * {}", w / &by, self.original[k].lean());
            used += &format!("  rw [h{k}] at ident\n");
        }
        for (&g, w) in guards.iter().zip(&weights[equations..]) {
            if !w.is_zero() && g != i {
                sum += &format!(" + ({} : K) * {}", w / &by, self.guards[g].expr.lean());
            }
        }
        let zero = self.guards[i].expr.lean();
        Ok(Some(format!(
            "have ident : (0 : K) - {zero} = {sum} := by grind (ringSteps := 500000)\n{used}  grind"
        )))
    }

    fn hull(&mut self, left: &mut usize, trace: &mut Vec<Trial>, emit: bool) -> Result<Hull> {
        if !self.real_coordinates
            || self.finite.is_some()
            || self.quotient.is_some()
            || !self.affine()
            || self
                .guards
                .iter()
                .any(|g| !affine(&g.terms) || !matches!(g.test, Test::Nonnegative | Test::Positive))
        {
            return Err("expected real affine constraints".into());
        }
        let n = self.vars.len();
        let mut rows = self
            .rows
            .iter()
            .map(|(ts, _)| row(ts, n))
            .collect::<Vec<_>>();
        let solve = |rows: &[Vec<Q>], left: &mut usize| -> Result<_> {
            charge(left, rows.len() * (n + 1))?;
            let mut k = linear::nullspace(rows)?;
            if k.free.pop() != Some(n) {
                return Err(MISSING.into());
            }
            let mut o = k.basis.pop().ok_or(MISSING)?;
            o.pop();
            Ok((o, k))
        };
        let (mut origin, mut axes) = solve(&rows, left)?;
        let point = if self.guards.is_empty() {
            origin.clone()
        } else {
            self.feasible_point(&origin, &axes.basis, left)?
                .ok_or(MISSING)?
        };
        let mut tight = String::new();
        // The point keeps every inequality above zero that can be. The others
        // need a proof before they count as equalities.
        for i in 0..self.guards.len() {
            let g = &self.guards[i];
            if !matches!(g.test, Test::Nonnegative)
                || !Self::evaluate_terms(&g.terms, &point).is_zero()
            {
                continue;
            }
            let r = row(&g.terms, n);
            charge(left, (n + 1) * axes.basis.len())?;
            if axes.basis.iter().all(|d| linear::project(&r, d).is_zero()) {
                continue;
            }
            let steps = self.forced_zero(i, left)?.ok_or(MISSING)?;
            if emit {
                let steps = steps.replace('\n', "\n  ");
                let expr = self.guards[i].expr.lean();
                let mut lo = "guard".to_owned() + &".2".repeat(i);
                if i + 1 < self.guards.len() {
                    lo += ".1";
                }
                tight += &format!("  have hi{i} : 0 ≤ (0 : K) - {expr} := by\n    {steps}\n  have tight{i} : {expr} = 0 := Std.le_antisymm (Lean.Grind.OrderedAdd.sub_nonneg_iff.mp hi{i}) {lo}\n");
            }
            rows.push(r);
            (origin, axes) = solve(&rows, left)?;
        }
        trace.push(Trial {
            depth: 0,
            equations: rows.len(),
            coordinates: n + 1,
            parameters: Some(axes.free.len()),
            index: None,
        });
        Ok(Hull {
            origin,
            axes,
            point,
            tight,
        })
    }

    fn points(&self, h: &Hull, left: &mut usize) -> Result<Vec<Vec<String>>> {
        let mut points = vec![h.point.iter().map(ToString::to_string).collect()];
        let mut steps = vec![Q::one(); h.axes.free.len()];
        for g in &self.guards {
            charge(left, (self.vars.len() + 1) * steps.len())?;
            let r = row(&g.terms, self.vars.len());
            let slack = Self::evaluate_terms(&g.terms, &h.point) / &g.den;
            for (step, d) in steps.iter_mut().zip(&h.axes.basis) {
                let slope = linear::project(&r, d) / &g.den;
                if slope.is_negative() {
                    *step = step.clone().min(&slack / (-&slope - &slope));
                }
            }
        }
        for (d, step) in h.axes.basis.iter().zip(steps) {
            let point = h
                .point
                .iter()
                .zip(d)
                .map(|(x, a)| x + a * &step)
                .collect::<Vec<_>>();
            if !step.is_positive() || !self.satisfies(&point) || !self.admissible(&point, left)? {
                return Err(MISSING.into());
            }
            points.push(point.iter().map(ToString::to_string).collect());
        }
        Ok(points)
    }

    pub(in crate::goal) fn observables(
        &mut self,
        left: &mut usize,
        trace: &mut Vec<Trial>,
        emit: bool,
    ) -> Result<(Answer, String)> {
        if self.task != Goal::Observables {
            return Err(MISSING.into());
        }
        let h = self.hull(left, trace, emit)?;
        let mut basis = vec![];
        for &i in &h.axes.pivots {
            let mut a = vec![String::from("0"); self.vars.len()];
            a[i] = "1".into();
            for (&j, d) in h.axes.free.iter().zip(&h.axes.basis) {
                a[j] = (-&d[i]).to_string();
            }
            basis.push((a, h.origin[i].to_string()));
        }
        let answer = Answer::Observables {
            variables: self.vars.clone(),
            basis,
            free_columns: h.axes.free.clone(),
            points: self.points(&h, left)?,
        };
        let source = if emit {
            self.hull_proof(&h, &answer)?
        } else {
            String::new()
        };
        Ok((answer, source))
    }

    fn hull_proof(&self, h: &Hull, answer: &Answer) -> Result<String> {
        let names = (0..self.vars.len()).map(|i| format!("v{i}"));
        let names = names.collect::<Vec<_>>().join(" ");
        let params = format!("{} ({names} : K)", projection::ORDERED);
        let mut claim = self.order_claim();
        let mut intro = String::new();
        for (i, e) in self.original.iter().enumerate() {
            claim += &format!(" → {} = 0", e.lean());
            intro += &format!(" h{i}");
        }
        let mut facts = vec![];
        let mut proof = format!("by\n  intro guard{intro}\n{}", h.tight);
        let mut names = vec![];
        for &i in &h.axes.pivots {
            let mut fact = format!("v{i} = ({}:K)", h.origin[i]);
            for (&j, d) in h.axes.free.iter().zip(&h.axes.basis) {
                if !d[i].is_zero() {
                    fact += &format!(" + ({}:K)*v{j}", d[i]);
                }
            }
            proof += &format!("  have axis{i} : {fact} := by grind\n");
            facts.push(fact);
            names.push(format!("axis{i}"));
        }
        let Answer::Observables {
            points,
            free_columns,
            ..
        } = answer
        else {
            return Err(MISSING.into());
        };
        let mut witnesses = vec![];
        for (i, p) in points.iter().enumerate() {
            let bind = p
                .iter()
                .enumerate()
                .map(|(j, x)| format!("let v{j} : Rat := {x}; "))
                .collect::<String>();
            let mut tests = self.guards.iter().map(|g| g.claim()).collect::<Vec<_>>();
            tests.extend(
                self.original
                    .iter()
                    .map(|e| format!("{} = 0", e.lean_over("Rat"))),
            );
            for (k, &j) in free_columns.iter().enumerate() {
                let cmp = if i == k + 1 { ">" } else { "=" };
                tests.push(format!("v{j} {cmp} ({}:Rat)", points[0][j]));
            }
            witnesses.push(format!("({bind}{})", tests.join(" ∧ ")));
        }
        let (witness, exact) = scalar::conjunction(&witnesses);
        let rhs = if facts.is_empty() {
            "True".into()
        } else {
            facts.join(" ∧ ")
        };
        let proof = if names.is_empty() {
            "by intros; trivial".into()
        } else {
            let body = names
                .into_iter()
                .rev()
                .reduce(|tail, x| format!("(And.intro {x} {tail})"))
                .unwrap();
            format!("{proof}  exact {body}")
        };
        let mut theorem = self.theorem(
            &params,
            &format!("({witness}) ∧ ({claim} → {rhs})"),
            &format!("And.intro {exact} ({proof})"),
        );
        for j in 0..self.vars.len() {
            theorem = theorem.replace(&format!("v{j}"), &format!("_v{j}"));
        }
        Ok(format!(
            "{}{theorem}\n#print axioms certified\n",
            projection::HEADER
        ))
    }
}

#[cfg(test)]
mod tests {
    use crate::goal::{input::parse, DEFAULT_BUDGET};

    #[test]
    fn a_point_on_an_edge_does_not_make_a_guard_an_equality() {
        let left = &mut { DEFAULT_BUDGET };
        let p = parse("Model real x,y; x+y=1; x>=0; y>=0; observables").unwrap();
        assert!((0..2).all(|i| p.forced_zero(i, left).unwrap().is_none()));
        let p = parse("Model real x,y; x+y=1; x>=0; y>=1; observables").unwrap();
        assert!((0..2).all(|i| p.forced_zero(i, left).unwrap().is_some()));
    }
}
