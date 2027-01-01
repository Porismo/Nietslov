//! Try relaxations of growing size until one of them proves a value.
use super::{
    guide::Guide,
    ideal::Ideal,
    lend,
    number::{rational, Field},
    part,
    point::{Dice, Finder, Region, Tie},
    polynomial::{float, simplest, Monomial, Poly},
    round::Certificate,
    scalar::{Extension, Rationals, Scalars},
    search::{cliques, Numeric, Relaxation},
    steps::{Stage, Step},
    symmetry::Permutation,
    view::{layout, Reach, View},
    SquareBlock, Squares, Statement, DEGREE, SPENT, WIDTH,
};
use crate::{
    goal::rules::{may, Rule},
    Int, Rational as Q, Result,
};
use num_traits::{FromPrimitive, One, Signed, Zero};
use std::{
    collections::{BTreeSet, HashMap},
    rc::Rc,
};

/// A proved value. Without a point it is only a bound.
pub(in crate::goal) struct Found {
    pub value: Poly,
    pub field: Field,
    pub point: Option<Vec<Poly>>,
    pub proof: Squares,
}

/// Exact check of trivial rational points (`0`, `1`, `-1` broadcast across all
/// variables) against the non-strict subsystem (`equal == 0`, `least >= 0`).
/// If any point satisfies every non-strict row, Stage 1 Positivstellensatz
/// (without Rabinowitsch inverses) is mathematically infeasible by soundness.
fn trivial_nonstrict_feasible(s: &Statement) -> bool {
    // Check x = (0, ..., 0): value of every polynomial is its constant term.
    let zero_ok = s.equal.iter().all(|p| p.get(Monomial::ONE).is_zero())
        && s.least.iter().all(|p| !p.get(Monomial::ONE).is_negative());
    if zero_ok {
        return true;
    }
    // Check x = (1, ..., 1): value of every polynomial is sum of its coefficients.
    let eval_one = |p: &Poly| -> Q { p.0.values().cloned().sum() };
    let one_ok = s.equal.iter().all(|p| eval_one(p).is_zero())
        && s.least.iter().all(|p| !eval_one(p).is_negative());
    if one_ok {
        return true;
    }
    // Check x = (-1, ..., -1): alternating sum by monomial total degree parity.
    let eval_neg = |p: &Poly| -> Q {
        let mut acc = Q::zero();
        for (m, c) in &p.0 {
            if m.degree() % 2 == 0 {
                acc += c;
            } else {
                acc -= c;
            }
        }
        acc
    };
    s.equal.iter().all(|p| eval_neg(p).is_zero())
        && s.least.iter().all(|p| !eval_neg(p).is_negative())
}

impl Statement {
    /// Show that the equations fix the objective.
    pub fn determine(&self, left: &mut usize) -> Result<Option<Found>> {
        let mut stage = Stage::new(self.clone(), Field::default());
        if !stage.express(left)? {
            let samples = Finder::plain(self).samples(&mut Dice::new(1), left)?;
            if !stage.tighten(&samples, left)? {
                return Ok(None);
            }
            stage.settle(false, left)?;
            if !stage.express(left)? {
                return Ok(None);
            }
        }
        let mut climb = Climb::new(self);
        climb.constant(&stage, left)
    }

    /// The least and the largest value of the objective, if they agree.
    pub fn between(&self, left: &mut usize) -> Result<Option<(Found, Squares)>> {
        // Points with different values show at once that they do not.
        let samples = Finder::plain(self).samples(&mut Dice::new(1), left)?;
        let values: Vec<f64> = samples.iter().map(|x| self.objective.at(x)).collect();
        let (low, high) = values
            .iter()
            .fold((f64::MAX, f64::MIN), |(a, b), v| (a.min(*v), b.max(*v)));
        if high < low || high - low > 1e-6 * low.abs().max(1.0) {
            return Ok(None);
        }
        let Some(low) = self.solve(left)?.filter(|f| f.point.is_some()) else {
            return Ok(None);
        };
        let mut back = self.clone();
        back.objective = back.objective.scaled(&-Q::one());
        // The point that has the least value should have the largest one too.
        let point = low.point.clone().map(|x| (low.field.clone(), x));
        let climb = Climb {
            point,
            ..Climb::new(&back)
        };
        let Some(high) = back.search(climb, left)?.filter(|f| f.point.is_some()) else {
            return Ok(None);
        };
        let same = low.field.write(&low.value) == high.field.write(&high.value.scaled(&-Q::one()));
        Ok(same.then_some((low, high.proof)))
    }

    /// The least value, or else a proved bound without a point.
    pub fn solve(&self, left: &mut usize) -> Result<Option<Found>> {
        self.search(Climb::new(self), left)
    }

    /// The same, but a proof that nothing is below this value is enough.
    pub fn above(&self, value: &Q, left: &mut usize) -> Result<Option<Found>> {
        let enough = Some(value.clone());
        let climb = Climb {
            enough,
            ..Climb::new(self)
        };
        self.search(climb, left)
    }

    /// Look for an exact feasible point meeting all rows (and integer/rational
    /// coordinate requirements), with rational declared coordinates.
    pub fn witness(&self, declared: usize, left: &mut usize) -> Result<Option<(Field, Vec<Poly>)>> {
        let field = Field::default();
        let n = self.names.len();
        let mut candidates: Vec<Vec<f64>> = vec![vec![0.0; n], vec![1.0; n]];
        let samples = Finder::plain(self).samples(&mut Dice::new(1), left)?;
        candidates.extend(samples);
        let ok_declared = |x: &[Poly]| {
            (0..declared)
                .all(|i| self.lifted.iter().any(|l| l.var() == i) || rational(&x[i]).is_some())
                && self.lifted.iter().all(|l| match l {
                    super::Lifted::Trig { sin, cos, .. } => {
                        rational(&x[*sin]).is_some() && rational(&x[*cos]).is_some()
                    }
                    super::Lifted::Exp { exp, .. } => rational(&x[*exp]).is_some(),
                })
        };
        for pt in &candidates {
            for tol in [1e-6, 1e-3, 1e-1] {
                let mut x = Vec::with_capacity(n);
                let mut valid = true;
                for (i, &v) in pt.iter().enumerate() {
                    let is_whole = self.exact.iter().any(|&(k, w)| k == i && w);
                    let q = if is_whole {
                        Int::from_f64(v.round()).map(Q::from_integer)
                    } else {
                        simplest(v - tol, v + tol)
                    };
                    if let Some(q) = q {
                        x.push(Poly::constant(q));
                    } else {
                        valid = false;
                        break;
                    }
                }
                if !valid {
                    continue;
                }
                self.complete(&field, &mut x, left)?;
                if self.attained(&field, &x, left)? && ok_declared(&x) {
                    return Ok(Some((field, x)));
                }
            }
        }
        let mut stage = Stage::new(self.clone(), Field::default());
        if stage.settle(false, left).is_ok() {
            let mut climb = Climb::new(self);
            if let Ok(Some(f)) = climb.constant(&stage, left) {
                if let Some(x) = f.point {
                    if self.attained(&f.field, &x, left)? && ok_declared(&x) {
                        return Ok(Some((f.field, x)));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Prove that no real point meets all rows by exhibiting a Positivstellensatz
    /// certificate for `-1 = squares + equations` (with Rabinowitsch inverses
    /// for `!=` and strict `>` rows when needed).
    /// Attempt exact Hilbert Nullstellensatz refutation (`-1 = sum w_i * equal_i`)
    /// via graded reverse lexicographic Gröbner basis (`Rule::Grobner`).
    pub fn nullstellensatz(&self, left: &mut usize) -> Result<Option<Squares>> {
        if !self.open.is_empty()
            || (self.equal.is_empty() && self.apart.is_empty())
            || self.names.len() > WIDTH
            || !may(Rule::Grobner)
        {
            return Ok(None);
        }
        let mut base = self.clone();
        base.objective = Poly::default();
        let try_stage = |stage: &Stage, left: &mut usize| -> Result<Option<Squares>> {
            if stage.s.equal.is_empty() {
                return Ok(None);
            }
            let basis = match crate::goal::grobner::Basis::compute(
                stage.s.names.len(),
                stage.s.equal.clone(),
                left,
            ) {
                Ok(b) => b,
                Err(e) if e == SPENT => return Err(e),
                Err(_) => return Ok(None),
            };
            if !basis.has_one() {
                return Ok(None);
            }
            let Some(mults) = basis.multipliers(&Poly::constant(Q::one()), left)? else {
                return Ok(None);
            };
            let equations: Vec<(usize, String)> = mults
                .into_iter()
                .map(|(i, w)| (i, w.scaled(&-Q::one()).write(&stage.s.names)))
                .collect();
            let proof = Squares {
                hidden: vec![],
                steps: stage.steps.clone(),
                power: 0,
                squares: vec![],
                equations,
                divisors: vec![],
                averages: None,
            };
            let ok = self.proves(Field::default(), &Poly::constant(Q::one()), &proof, left)?;
            Ok(ok.then_some(proof))
        };
        let stage = Stage::new(base.clone(), Field::default());
        if let Some(proof) = try_stage(&stage, left)? {
            return Ok(Some(proof));
        }
        if !base.apart.is_empty() && base.names.len() + base.apart.len() <= WIDTH {
            let mut stage = Stage::new(base.clone(), Field::default());
            let mut ok = true;
            for row in 0..base.apart.len() {
                if stage
                    .apply(Step::Inverse { strict: false, row }, left)
                    .is_err()
                {
                    ok = false;
                    break;
                }
            }
            if ok {
                if let Some(proof) = try_stage(&stage, left)? {
                    return Ok(Some(proof));
                }
            }
        }
        Ok(None)
    }

    /// Tier 0 Motzkin/Farkas fast check executed before random-start Newton
    /// witness search: if the linear/strict-linear subsystem already has an
    /// exact Farkas refutation, no real witness can exist by soundness.
    pub fn farkas_only(&self, left: &mut usize) -> Result<Option<Squares>> {
        if !may(Rule::Refutation)
            || !self.open.is_empty()
            || !self.least.iter().any(|p| !p.is_zero() && p.degree() <= 1)
        {
            return Ok(None);
        }
        let mut base = self.clone();
        base.objective = Poly::default();
        let mut stage = Stage::new(base.clone(), Field::default());
        let _ = stage.settle(false, left);
        base.farkas_refute(&stage, left)
    }

    pub fn refute(&self, left: &mut usize) -> Result<Option<Squares>> {
        if !may(Rule::Refutation) || !self.open.is_empty() {
            return Ok(None);
        }
        let mut base = self.clone();
        base.objective = Poly::default();
        // Stage 1: direct Positivstellensatz without adding inverses.
        let mut stage = Stage::new(base.clone(), Field::default());
        let _ = stage.settle(false, left);
        // Tier 0 dissolution: decide linear / strict-linear real infeasibility
        // via Motzkin's Transposition Theorem directly into a degree-0/1 exact
        // `Squares` certificate without invoking SOS/SDP relaxations.
        if let Some(proof) = base.farkas_refute(&stage, left)? {
            return Ok(Some(proof));
        }
        // If `apart` or `strict` rows exist and a trivial exact rational point
        // already satisfies all non-strict constraints (`equal == 0`, `least >= 0`),
        // Stage 1 cannot possibly refute `-1` (soundness); skip directly to Stage 2/3.
        let has_strict = base.strict.iter().any(|&s| s);
        let stage1_feasible =
            (!base.apart.is_empty() || has_strict) && trivial_nonstrict_feasible(&stage.s);
        if !stage1_feasible {
            if let Some(proof) = base.refute_stage(&stage, left)? {
                return Ok(Some(proof));
            }
        }
        // Stage 2: invert nonzero (`apart`) rows via Rabinowitsch trick.
        if !base.apart.is_empty() && base.names.len() + base.apart.len() <= WIDTH {
            let mut stage = Stage::new(base.clone(), Field::default());
            let mut ok = true;
            for row in 0..base.apart.len() {
                if stage
                    .apply(Step::Inverse { strict: false, row }, left)
                    .is_err()
                {
                    ok = false;
                    break;
                }
            }
            if ok {
                let _ = stage.settle(false, left);
                if let Some(proof) = base.refute_stage(&stage, left)? {
                    return Ok(Some(proof));
                }
            }
        }
        // Stage 3: invert strict (`>`) rows (and any `apart` rows).
        // When multiple strict rows exist, probe single strict rows first to avoid
        // simultaneous Rabinowitsch variable explosion before inverting all together.
        let strict_rows: Vec<usize> = base
            .strict
            .iter()
            .enumerate()
            .filter_map(|(i, &s)| s.then_some(i))
            .collect();
        if strict_rows.len() > 1 && base.names.len() + base.apart.len() < WIDTH {
            for &row in &strict_rows {
                let mut stage = Stage::new(base.clone(), Field::default());
                let mut ok = true;
                for apart_row in 0..base.apart.len() {
                    if stage
                        .apply(
                            Step::Inverse {
                                strict: false,
                                row: apart_row,
                            },
                            left,
                        )
                        .is_err()
                    {
                        ok = false;
                        break;
                    }
                }
                if ok
                    && stage
                        .apply(Step::Inverse { strict: true, row }, left)
                        .is_ok()
                {
                    let _ = stage.settle(false, left);
                    if let Some(proof) = lend(left, 4, |left| base.refute_stage(&stage, left))? {
                        return Ok(Some(proof));
                    }
                }
            }
        }
        if !strict_rows.is_empty()
            && base.names.len() + base.apart.len() + strict_rows.len() <= WIDTH
        {
            let mut stage = Stage::new(base.clone(), Field::default());
            let mut ok = true;
            for row in 0..base.apart.len() {
                if stage
                    .apply(Step::Inverse { strict: false, row }, left)
                    .is_err()
                {
                    ok = false;
                    break;
                }
            }
            for row in strict_rows {
                if !ok
                    || stage
                        .apply(Step::Inverse { strict: true, row }, left)
                        .is_err()
                {
                    ok = false;
                    break;
                }
            }
            if ok {
                let _ = stage.settle(false, left);
                if let Some(proof) = base.refute_stage(&stage, left)? {
                    return Ok(Some(proof));
                }
            }
        }
        Ok(None)
    }

    /// Tier 0 Motzkin/Farkas dissolution for linear and strict-linear real
    /// refutations: finds exact nonnegative multipliers `lambda_i >= 0` for
    /// linear inequalities `g_i >= 0` and `mu_j` for linear equalities `h_j = 0`
    /// with `sum lambda_i g_i + sum mu_j h_j = -s` (`s >= 0`) and
    /// `s + sum_{strict i} lambda_i = 1`. Emits an exact, Lean-verifiable
    /// `Squares` certificate directly without entering SOS/SDP.
    fn farkas_refute(&self, stage: &Stage, left: &mut usize) -> Result<Option<Squares>> {
        let s = &stage.s;
        let le_lin: Vec<usize> = s
            .least
            .iter()
            .enumerate()
            .filter_map(|(i, p)| (!p.is_zero() && p.degree() <= 1).then_some(i))
            .collect();
        if le_lin.is_empty() {
            return Ok(None);
        }
        let eq_lin: Vec<usize> = s
            .equal
            .iter()
            .enumerate()
            .filter_map(|(i, p)| (!p.is_zero() && p.degree() <= 1).then_some(i))
            .collect();
        let mut var_set = BTreeSet::new();
        for &i in &le_lin {
            for m in s.least[i].0.keys() {
                for (v, _) in m.powers() {
                    var_set.insert(v);
                }
            }
        }
        for &j in &eq_lin {
            for m in s.equal[j].0.keys() {
                for (v, _) in m.powers() {
                    var_set.insert(v);
                }
            }
        }
        let vars: Vec<usize> = var_set.into_iter().collect();
        let (m_le, m_eq) = (le_lin.len(), eq_lin.len());
        let s_col = m_le + 2 * m_eq;
        let n_cols = s_col + 1;
        // Skip oversized linear subsystems so Farkas stays strictly cheap.
        if n_cols > 192 || vars.len() > 96 {
            return Ok(None);
        }
        let mut rows: Vec<Vec<Q>> = Vec::with_capacity(vars.len() + 2);
        // Zero-gradient rows for every variable appearing in the linear subsystem.
        for &v in &vars {
            let mv = Monomial::power(v, 1);
            let mut row = vec![Q::zero(); n_cols + 1];
            for (k, &i) in le_lin.iter().enumerate() {
                row[k] = s.least[i].get(mv);
            }
            for (k, &j) in eq_lin.iter().enumerate() {
                let c = s.equal[j].get(mv);
                row[m_le + k] = c.clone();
                row[m_le + m_eq + k] = -c;
            }
            if row.iter().any(|c| !c.is_zero()) {
                rows.push(row);
            }
        }
        // Constant row: sum lambda_k g_k(0) + sum mu_k h_k(0) + s = 0.
        let mut const_row = vec![Q::zero(); n_cols + 1];
        for (k, &i) in le_lin.iter().enumerate() {
            const_row[k] = s.least[i].get(Monomial::ONE);
        }
        for (k, &j) in eq_lin.iter().enumerate() {
            let c = s.equal[j].get(Monomial::ONE);
            const_row[m_le + k] = c.clone();
            const_row[m_le + m_eq + k] = -c;
        }
        const_row[s_col] = Q::one();
        rows.push(const_row);
        // Motzkin normalization row: s + sum_{strict k} lambda_k = 1.
        let mut norm_row = vec![Q::zero(); n_cols + 1];
        norm_row[s_col] = Q::one();
        for (k, &i) in le_lin.iter().enumerate() {
            if s.strict.get(i).copied().unwrap_or(false) {
                norm_row[k] = Q::one();
            }
        }
        norm_row[n_cols] = Q::one();
        rows.push(norm_row);
        // Prefer a non-strict proof (maximizing `s`, i.e., minimizing `-s`) so
        // no Rabinowitsch inverse is added unless strictness is genuinely needed.
        let mut cost = vec![Q::zero(); n_cols + 1];
        cost[s_col] = -Q::one();
        let found = lend(left, 8, |left| {
            crate::goal::input::cheapest(rows, cost, left)
        })?;
        let Some([y, _]) = found else {
            return Ok(None);
        };
        let one = Poly::constant(Q::one());
        let s_val = &y[s_col];
        if s_val.is_positive() {
            let mut squares = Vec::new();
            for (k, &i) in le_lin.iter().enumerate() {
                if y[k].is_positive() {
                    squares.push(SquareBlock {
                        rows: vec![i],
                        basis: vec!["1".into()],
                        gram: vec![vec![(&y[k] / s_val).to_string()]],
                    });
                }
            }
            let mut equations = Vec::new();
            for (k, &j) in eq_lin.iter().enumerate() {
                let mu = &y[m_le + k] - &y[m_le + m_eq + k];
                if !mu.is_zero() {
                    equations.push((j, (mu / s_val).to_string()));
                }
            }
            let proof = Squares {
                steps: stage.steps.clone(),
                squares,
                equations,
                ..Squares::default()
            };
            if self.proves(Field::default(), &one, &proof, left)? {
                return Ok(Some(proof));
            }
            return Ok(None);
        }
        // Strict Farkas (`s == 0`): invert one strict row `r` with `lambda_r > 0`.
        let Some(r_k) = le_lin.iter().enumerate().find_map(|(k, &i)| {
            (s.strict.get(i).copied().unwrap_or(false) && y[k].is_positive()).then_some(k)
        }) else {
            return Ok(None);
        };
        if s.names.len() >= WIDTH {
            return Ok(None);
        }
        let r_row = le_lin[r_k];
        let lam_r = &y[r_k];
        let mut inv_stage = stage.clone();
        if inv_stage
            .apply(
                Step::Inverse {
                    strict: true,
                    row: r_row,
                },
                left,
            )
            .is_err()
        {
            return Ok(None);
        }
        let t_idx = inv_stage.s.names.len() - 1;
        let eq_inv = inv_stage.s.equal.len() - 1;
        let least_inv = inv_stage.s.least.len() - 1;
        let mut squares = Vec::new();
        for (k, &i) in le_lin.iter().enumerate() {
            if k != r_k && y[k].is_positive() {
                squares.push(SquareBlock {
                    rows: vec![i, least_inv],
                    basis: vec!["1".into()],
                    gram: vec![vec![(&y[k] / lam_r).to_string()]],
                });
            }
        }
        let mut equations = Vec::new();
        for (k, &j) in eq_lin.iter().enumerate() {
            let mu = &y[m_le + k] - &y[m_le + m_eq + k];
            if !mu.is_zero() {
                let mult = Poly::term(Monomial::power(t_idx, 1), mu / lam_r);
                equations.push((j, mult.write(&inv_stage.s.names)));
            }
        }
        equations.push((eq_inv, "1".into()));
        let proof = Squares {
            steps: inv_stage.steps,
            squares,
            equations,
            ..Squares::default()
        };
        if self.proves(Field::default(), &one, &proof, left)? {
            return Ok(Some(proof));
        }
        Ok(None)
    }

    fn refute_stage(&self, stage: &Stage, left: &mut usize) -> Result<Option<Squares>> {
        let one = Poly::constant(Q::one());
        // Direct constant contradictions after settlement.
        for (i, p) in stage.s.equal.iter().enumerate() {
            if p.degree() == 0 && !p.is_zero() {
                let c = p.get(Monomial::ONE);
                let proof = Squares {
                    steps: stage.steps.clone(),
                    equations: vec![(i, (-c.recip()).to_string())],
                    ..Squares::default()
                };
                if self.proves(Field::default(), &one, &proof, left)? {
                    return Ok(Some(proof));
                }
            }
        }
        for (i, p) in stage.s.least.iter().enumerate() {
            if p.degree() == 0 && p.get(Monomial::ONE).is_negative() {
                let c = -p.get(Monomial::ONE);
                let proof = Squares {
                    steps: stage.steps.clone(),
                    squares: vec![SquareBlock {
                        rows: vec![i],
                        basis: vec!["1".into()],
                        gram: vec![vec![c.recip().to_string()]],
                    }],
                    ..Squares::default()
                };
                if self.proves(Field::default(), &one, &proof, left)? {
                    return Ok(Some(proof));
                }
            }
        }
        let live = stage.s.live();
        if live.is_empty() {
            return Ok(None);
        }
        let size = vec![1.0; stage.s.names.len()];
        let groups = cliques(&stage.s);
        let largest = groups.iter().map(Vec::len).max().unwrap_or(0);
        let mut group_sets = Vec::new();
        if groups.len() > 1 && largest <= 6 && largest < live.len() {
            group_sets.push(groups);
        }
        group_sets.push(vec![live]);
        let rows = stage.s.equal.iter().chain(&stage.s.least);
        let top = rows
            .map(Poly::degree)
            .max()
            .unwrap_or(0)
            .next_multiple_of(2)
            .max(2);
        let count = stage.s.least.iter().filter(|p| p.degree() > 0).count();
        let max_level = count.min(3);
        let has_eq = stage.s.equal.iter().any(|p| !p.is_zero());
        for clique_groups in group_sets {
            let view = View::shifted(stage.clone(), clique_groups, vec![], size.clone(), left)?;
            for degree in (2..=(top + 4).min(DEGREE)).step_by(2) {
                let mut ideal = view.ideal(degree, left)?;
                if has_eq && ideal.reduce(&one, left)?.is_zero() {
                    if let Some(proof) = view.write(&one, vec![], 0, &ideal, left)? {
                        if self.proves(Field::default(), &one, &proof, left)? {
                            return Ok(Some(proof));
                        }
                    }
                }
                let min_level = usize::from(!has_eq && count > 0);
                for level in min_level..=max_level {
                    let reach = Reach {
                        degree,
                        level,
                        power: 0,
                    };
                    let Some(r) = view.relax(reach, &mut ideal, left)? else {
                        continue;
                    };
                    let found = lend(left, 2, |left| {
                        r.feasible(&Rationals, &Q::one(), &size, left)
                    });
                    let cert = match found {
                        Ok(Some(c)) => c,
                        Ok(None) => continue,
                        Err(e) if e == SPENT => return Err(e),
                        Err(_) => continue,
                    };
                    if let Some(proof) = view.write(&one, cert, 0, &ideal, left)? {
                        if self.proves(Field::default(), &one, &proof, left)? {
                            return Ok(Some(proof));
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn search(&self, mut climb: Climb, left: &mut usize) -> Result<Option<Found>> {
        let mut stage = Stage::new(self.clone(), Field::default());
        stage.inverses(left)?;
        stage.settle(true, left)?;
        let mut samples = Finder::plain(&stage.s).samples(&mut climb.dice, left)?;
        if stage.tighten(&samples, left)? {
            stage.settle(true, left)?;
            samples = Finder::plain(&stage.s).samples(&mut climb.dice, left)?;
        }
        let groups = cliques(&stage.s);
        let largest = groups.iter().map(Vec::len).max().unwrap_or(0);
        if groups.len() > 1 && largest <= 6 && largest < stage.s.live().len() {
            if let Some(f) = climb.run(&stage, groups, samples, vec![], left)? {
                return Ok(Some(f));
            }
        }
        // Later steps may hide what makes unknowns alike, and solved rows hide
        // motions.
        let mut more: Vec<Stage> = vec![];
        more.extend(stage.sorted(left)?);
        stage.slide(left)?;
        stage.turn(left)?;
        stage.settle(false, left)?;
        stage.scale(left)?;
        stage.settle(false, left)?;
        if let Some(row) = stage.floor() {
            let mut next = stage.clone();
            next.apply(Step::Square { row }, left)?;
            more.push(next);
        }
        let live = stage.s.live();
        let samples = Finder::plain(&stage.s).samples(&mut climb.dice, left)?;
        if let Some(f) = climb.run(&stage, vec![live], samples, more, left)? {
            return Ok(Some(f));
        }
        match climb.rise(&stage, left) {
            Ok(None) => {}
            Err(e) => climb.short |= e == SPENT,
            found => return found,
        }
        climb.finish(left)
    }
}

type Samples = Rc<Vec<Vec<f64>>>;
/// The numbers of a point: its unknowns in the view and in the question.
type Optimum = (Field, Vec<Poly>, Vec<Poly>);

/// The search for one question.
pub(super) struct Climb<'a> {
    question: &'a Statement,
    /// A point that may be optimal.
    point: Option<(Field, Vec<Poly>)>,
    /// Permutations that keep the question, once they are needed.
    group: Option<Vec<Permutation>>,
    pub(super) dice: Dice,
    /// The programs that were solved without success, indexed by hash and
    /// checked by exact structural equality (never hash-only skipping).
    /// Stored via `Rc<Relaxation>` so recording a seen relaxation performs zero deep clones.
    done: HashMap<u64, Vec<Rc<Relaxation>>>,
    /// The last bound in each view, with points that meet its rows.
    last: Vec<(Rc<View>, Reach, Samples)>,
    /// Views whose best bound is only reached where a strict row is zero.
    edge: Vec<Rc<View>>,
    /// The best bound that is proved without a point.
    pub(super) below: Option<(Q, Squares)>,
    /// Whether a program needed more work than it had.
    short: bool,
    /// A bound that is good enough.
    enough: Option<Q>,
    /// Cached ideal + monomial normal-form tables keyed by `(view_ptr, degree)`.
    /// Retains `Rc<View>` alongside the `Ideal` so the heap address cannot be
    /// reused by a later `View` with different equations/cliques (preventing ABA hits).
    ideals: HashMap<(usize, u32), (Rc<View>, Ideal)>,
}

/// How long to look for a point that meets a bound.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Effort {
    /// As long as it took to find the bound.
    Even,
    All,
}

impl<'a> Climb<'a> {
    pub fn new(question: &'a Statement) -> Self {
        Self {
            question,
            point: None,
            group: None,
            dice: Dice::new(1),
            done: HashMap::new(),
            last: vec![],
            edge: vec![],
            below: None,
            short: false,
            enough: None,
            ideals: HashMap::new(),
        }
    }

    /// Try the stage in several coordinates, and then the others as they are.
    pub(super) fn run(
        &mut self,
        stage: &Stage,
        groups: Vec<Vec<usize>>,
        samples: Vec<Vec<f64>>,
        more: Vec<Stage>,
        left: &mut usize,
    ) -> Result<Option<Found>> {
        let s = &stage.s;
        if s.objective.degree() == 0 {
            return self.constant(stage, left);
        }
        let (centre, plain, inner) = layout(&samples, s.names.len(), &s.symmetries(left)?);
        let mut views = vec![];
        if groups.len() == 1 {
            views.extend(View::merged(stage.clone(), &samples));
        }
        views.push(View::shifted(
            stage.clone(),
            groups.clone(),
            vec![],
            plain,
            left,
        )?);
        if !centre.iter().all(Q::is_zero) {
            let next = View::shifted(stage.clone(), groups, centre, inner, left)?;
            // An origin that removes terms is the better one.
            let terms = |v: &View| v.s.rows().map(|p| p.0.len()).sum::<usize>();
            if views.last().is_some_and(|v| terms(&next) < terms(v)) {
                views.pop();
            }
            views.push(next);
        }
        let samples = Rc::new(samples);
        let mut all: Vec<_> = views.into_iter().map(|v| (v, samples.clone())).collect();
        for stage in more {
            let samples = Finder::plain(&stage.s).samples(&mut self.dice, left)?;
            let (_, size, _) = layout(&samples, stage.s.names.len(), &[]);
            let live = vec![stage.s.live()];
            all.push((
                View::shifted(stage, live, vec![], size, left)?,
                Rc::new(samples),
            ));
        }
        let views: Vec<(Rc<View>, Vec<Reach>, Samples)> = all
            .into_iter()
            .map(|(v, samples)| (v.reaches(), Rc::new(v), samples))
            .map(|(r, v, samples)| (v, r, samples))
            .collect();
        let steps = views.iter().map(|v| v.1.len()).max().unwrap_or(0);
        let mut done = vec![false; views.len()];
        for step in 0..steps {
            for ((v, reaches, samples), done) in views.iter().zip(&mut done) {
                let Some(&reach) = reaches.get(step).filter(|_| !*done) else {
                    continue;
                };
                // A program that needs more than half of the work leaves the
                // rest to a longer look at the bounds before it.
                let mut own = part(*left, 2);
                let mut spare = *left - own;
                let found = self.attempt(v, reach, Effort::Even, samples, &mut spare, &mut own);
                *left = own + spare;
                match found {
                    Ok((Some(f), _)) => return Ok(Some(f)),
                    Ok((None, true)) => {
                        self.last.retain(|x| !Rc::ptr_eq(&x.0, v));
                        self.last.push((v.clone(), reach, samples.clone()));
                        // No program proves more than the edge allows.
                        *done = self.edge.iter().any(|x| Rc::ptr_eq(x, v));
                    }
                    Ok((None, false)) => {}
                    // The next ones are larger still.
                    Err(e) => {
                        self.short |= e == SPENT;
                        *done = true;
                    }
                }
            }
        }
        Ok(None)
    }

    /// Look longer for points that meet the best bounds. Without one, a
    /// bound is all there is.
    fn finish(&mut self, left: &mut usize) -> Result<Option<Found>> {
        self.done.clear();
        while let Some((v, reach, samples)) = self.last.pop() {
            match self.attempt(&v, reach, Effort::All, &samples, &mut 0, left) {
                Ok((Some(f), _)) => return Ok(Some(f)),
                Ok(_) => {}
                Err(e) => {
                    self.short |= e == SPENT;
                    break;
                }
            }
        }
        let bound = self.below.take().map(|(value, proof)| Found {
            value: Poly::constant(value),
            field: Field::default(),
            point: None,
            proof,
        });
        if bound.is_none() && self.short {
            return Err(SPENT.into());
        }
        Ok(bound)
    }

    /// Any point is optimal if the equations fix the objective.
    fn constant(&mut self, stage: &Stage, left: &mut usize) -> Result<Option<Found>> {
        let value = stage.s.objective.get(Monomial::ONE);
        let ties = Tie::all(&stage.s, &[], left)?;
        let mut hunt = Hunt {
            question: self.question,
            stage,
            finder: Finder::plain(&stage.s),
            bound: float(&value),
            around: Region::even(stage.s.names.len(), ties),
            guide: None,
            tries: 20,
            known: vec![],
            again: 0,
            edges: None,
        };
        let point = hunt.first(usize::MAX, &mut self.dice, left)?;
        Ok(point.map(|(field, _, x)| Found {
            value: Poly::constant(value),
            field,
            point: Some(x),
            proof: Squares {
                steps: stage.steps.clone(),
                ..Squares::default()
            },
        }))
    }

    /// The answer, if this program proves it, and whether it gave a bound.
    pub fn attempt(
        &mut self,
        v: &Rc<View>,
        reach: Reach,
        effort: Effort,
        samples: &[Vec<f64>],
        spare: &mut usize,
        left: &mut usize,
    ) -> Result<(Option<Found>, bool)> {
        let key = (Rc::as_ptr(v) as usize, reach.degree);
        let mut ideal = match self.ideals.remove(&key) {
            Some((_, cached)) => cached,
            None => v.ideal(reach.degree, left)?,
        };
        let res = self.attempt_with_ideal(v, reach, effort, samples, spare, &mut ideal, left);
        self.ideals.insert(key, (Rc::clone(v), ideal));
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn attempt_with_ideal(
        &mut self,
        v: &Rc<View>,
        reach: Reach,
        effort: Effort,
        samples: &[Vec<f64>],
        spare: &mut usize,
        ideal: &mut Ideal,
        left: &mut usize,
    ) -> Result<(Option<Found>, bool)> {
        let Reach { degree, power, .. } = reach;
        let before = *left;
        let Some(r) = v.relax(reach, ideal, left)? else {
            return Ok((None, false));
        };
        let r = Rc::new(r);
        let bucket = self.done.entry(r.print()).or_default();
        if bucket.iter().any(|seen| seen.same_as(&r)) {
            return Ok((None, false));
        }
        bucket.push(Rc::clone(&r));
        let mut size = v.size.clone();
        let Some(mut n) = r.numeric(&size, left)? else {
            return Ok((None, false));
        };
        let better = n.typical(&size);
        if better
            .iter()
            .zip(&size)
            .any(|(a, b)| !(0.4..2.5).contains(&(a / b)))
        {
            if let Some(m) = r.numeric(&better, left)? {
                // Two solutions that disagree are not equally good.
                let same = (m.bound - n.bound).abs() < 1e-5 * n.bound.abs().max(1.0);
                if !n.converged || m.converged && (same || m.error() < n.error()) {
                    (n, size) = (m, better);
                }
            }
        }
        if !n.converged {
            return Ok((None, false));
        }
        // Exact numbers are found best where all unknowns have size one.
        let fit = n.typical(&size);
        let room = 1e-6 * n.bound.abs().max(1.0);
        let enough = self.enough.clone().filter(|q| float(q) + room < n.bound);
        if let Some(q) = enough.filter(|_| v.stage.squared.is_none()) {
            let c = r.within(&Rationals, &q, &r.faces(), &n, &fit, left)?;
            let value = Poly::constant(q);
            let write = |c| v.write(&value, c, power, ideal, left);
            if let Some(proof) = c.map(write).transpose()?.flatten() {
                let field = Field::default();
                if self.question.proves(field.clone(), &value, &proof, left)? {
                    let point = None;
                    return Ok((
                        Some(Found {
                            value,
                            field,
                            point,
                            proof,
                        }),
                        true,
                    ));
                }
            }
        }
        // A point whose value meets the bound shows that the bound is tight.
        let around = v.region(&n.moments, samples, ideal, left)?;
        let mut hunt = Hunt {
            question: self.question,
            stage: &v.stage,
            finder: Finder::new(&v.stage.s, &around.size()),
            bound: n.bound,
            around,
            guide: Some(Guide::new(
                v.stage.s.names.len(),
                &v.places(),
                &r,
                &n,
                &size,
            )),
            tries: 0,
            known: vec![],
            again: 0,
            edges: (!n.inside(&v.stage.s)).then_some(0),
        };
        let share = if effort == Effort::All {
            usize::MAX
        } else {
            before - *left
        };
        let mut found = None;
        if let Some((field, x)) = &self.point {
            let s = &v.stage.s;
            if s.names.len() == x.len() && s.attained(field, x, left)? {
                hunt.note(field, x);
                found = Some((field.clone(), x.clone(), x.clone()));
            }
        }
        if found.is_none() && !self.edge.iter().any(|x| Rc::ptr_eq(x, v)) {
            // The last look keeps some work for a bound without a point.
            let own = if effort == Effort::All {
                *left - *left / 8
            } else {
                *left
            };
            let mut rest = own;
            let next = hunt.first(share, &mut self.dice, &mut rest);
            *left -= own - rest;
            if hunt.edges == Some(EDGES) {
                self.edge.push(v.clone());
            }
            found = if effort == Effort::All {
                next.unwrap_or(None)
            } else {
                next?
            };
        }
        let Some((field, x, point)) = found else {
            if effort == Effort::All {
                self.below(v, reach, ideal, &r, &n, &fit, left)?;
            }
            return Ok((None, true));
        };
        // Only the proof is missing now. It may use half of the spare work too.
        let more = *spare / 2;
        *spare -= more;
        *left += more;
        let value = field.value(&v.stage.s.objective, &x, left)?;
        let first = (&field, x.as_slice());
        let proof = if let Some(q) = rational(&value) {
            let c = self.certificate(&Rationals, &q, first, &mut hunt, v, &r, &n, &fit, left)?;
            let level = Poly::constant(q);
            c.map(|c| v.write(&level, c, power, ideal, left))
                .transpose()?
                .flatten()
        } else {
            // The certificate needs the roots in the value. They get names.
            let mut stage = v.stage.clone();
            stage.field = Field::default();
            for number in field.roots_of(&value) {
                stage.apply(Step::Root { number }, left)?;
            }
            let roots = stage.field.clone();
            let next = v.again(stage, left)?;
            let numbers = next.as_ref().and_then(|n| Extension::new(roots, n.roots()));
            let own = numbers.as_ref().and_then(|k| k.split(&field, &value));
            let own = own
                .filter(|v| v.len() == 1)
                .and_then(|mut v| v.remove(&Monomial::ONE));
            match (next, numbers, own) {
                (Some(next), Some(k), Some(q)) => {
                    let c = self.certificate(&k, &q, first, &mut hunt, v, &r, &n, &fit, left)?;
                    let write = |c| {
                        let ideal = next.ideal(degree, left)?;
                        next.write(&k.level(&q), c, power, &ideal, left)
                    };
                    c.map(write).transpose()?.flatten()
                }
                _ => None,
            }
        };
        let Some(proof) = proof else {
            return Ok((None, true));
        };
        let value = field.value(&self.question.objective, &point, left)?;
        let ok = self.question.proves(field.clone(), &value, &proof, left)?;
        let point = Some(point);
        Ok((
            ok.then_some(Found {
                value,
                field,
                point,
                proof,
            }),
            true,
        ))
    }

    /// Prove a simple bound that is as good as the numerical one, or almost.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn below(
        &mut self,
        v: &View,
        reach: Reach,
        ideal: &Ideal,
        r: &Relaxation,
        n: &Numeric,
        size: &[f64],
        left: &mut usize,
    ) -> Result<()> {
        let unit = n.bound.abs().max(1.0);
        for (far, near) in [(1e-6, -1e-6), (1e-5, 1e-6), (1e-3, 1e-4), (3e-2, 1e-2)] {
            let (low, high) = (n.bound - far * unit, n.bound - near * unit);
            // A bound on the square of a row has to be a square.
            let pair = if let Some((c, d)) = &v.stage.squared {
                let k = v.stage.power;
                let root = |x: f64| x.max(0.0).powf(1.0 / f64::from(k));
                let near = simplest(root(low), root(high));
                near.map(|w| (num_traits::Pow::pow(&w, k), (w - d) / c))
            } else {
                simplest(low, high).map(|q| (q.clone(), q))
            };
            let Some((q, asked)) = pair else {
                return Ok(());
            };
            if self.below.as_ref().is_some_and(|b| b.0 >= asked) {
                return Ok(());
            }
            let mut c = r.within(&Rationals, &q, &r.faces(), n, size, left)?;
            if c.is_none() && near < 0.0 {
                c = r.exact(&Rationals, &q, n, size, false, left)?;
            }
            let Some(c) = c else { continue };
            let value = Poly::constant(q.clone());
            if let Some(proof) = v.write(&value, c, reach.power, ideal, left)? {
                let value = Poly::constant(asked.clone());
                if self
                    .question
                    .proves(Field::default(), &value, &proof, left)?
                {
                    self.below = Some((asked, proof));
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    /// Every square vanishes at every optimal point. Together they give the
    /// face that holds the certificates.
    #[allow(clippy::too_many_arguments)]
    fn certificate<S: Scalars>(
        &mut self,
        scalars: &S,
        value: &S::N,
        first: (&Field, &[Poly]),
        hunt: &mut Hunt,
        v: &View,
        r: &Relaxation,
        n: &Numeric,
        size: &[f64],
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        // Often the numbers show all of it. If they mislead, that takes long.
        let look = |left: &mut usize| r.exact(scalars, value, n, size, true, left);
        if let Ok(Some(c)) = super::lend(left, 4, look) {
            return Ok(Some(c));
        }
        let group = match self.group.take() {
            Some(group) => group,
            None => self.question.symmetries(left)?,
        };
        let mut faces = r.faces();
        let mut near = Some((first.0.clone(), first.1.to_vec()));
        let mut idle = 0;
        while idle < 8 && hunt.tries < 200 {
            idle += 1;
            if let Some((field, x)) = near {
                let own = field.value(&v.stage.s.objective, &x, left)?;
                let mut own = scalars.split(&field, &own).unwrap_or_default();
                let at = own.remove(&Monomial::ONE);
                // Every symmetry of the question moves optimal points to
                // optimal points.
                let mut open = vec![];
                if own.is_empty() && at.unwrap_or_else(|| scalars.number(&Q::zero())) == *value {
                    open.push(hunt.whole(&field, &x, left)?);
                }
                while let Some(full) = open.pop() {
                    // Equations that were solved and rows that a step added
                    // must hold there too.
                    if hunt.whole(&field, &full, left)? != full
                        || !v.stage.s.attained(&field, &full, left)?
                    {
                        continue;
                    }
                    let x = v.inward(&field, &full, left)?;
                    hunt.note(&field, &full);
                    if !v.meets(&field, &x, left)? {
                        continue;
                    }
                    let tight = v.tight(&field, &x, left)?;
                    if r.touch(scalars, &mut faces, (&field, &x), &tight, left)? {
                        idle = 0;
                        for g in &group {
                            let mut next = full.clone();
                            full.iter().zip(g).for_each(|(x, i)| next[*i] = x.clone());
                            open.push(next);
                        }
                    }
                }
            }
            near = hunt.next(&mut self.dice, left)?;
        }
        self.group = Some(group);
        if let Some(c) = r.within(scalars, value, &faces, n, size, left)? {
            return Ok(Some(c));
        }
        if let Some(c) = r.exact(scalars, value, n, size, false, left)? {
            return Ok(Some(c));
        }
        r.narrow(scalars, value, &faces, size, left)
    }
}

/// Exact points whose value is the numerical bound.
struct Hunt<'a> {
    question: &'a Statement,
    stage: &'a Stage,
    finder: Finder,
    bound: f64,
    around: Region,
    guide: Option<Guide>,
    tries: u32,
    /// Points that need no second look, and how often they came up again.
    known: Vec<Vec<f64>>,
    again: u32,
    /// How often only a strict row excluded the point. Not counted where the
    /// numerical solution keeps away from the edges, as other points have the
    /// same value then.
    edges: Option<u32>,
}

/// So many points on an excluded edge, and none inside, end the hunt.
const EDGES: u32 = 8;

impl Hunt<'_> {
    /// Start near the middle, later farther away, and in every second round
    /// where the unknowns fit together.
    fn next(&mut self, dice: &mut Dice, left: &mut usize) -> Result<Option<(Field, Vec<Poly>)>> {
        let start = if self.tries % 2 == 1 {
            self.around.together(dice)
        } else {
            self.around
                .apart((0.05 * f64::from(self.tries)).min(1.0), dice)
        };
        let guide = self.guide.as_ref().filter(|_| self.tries % 4 > 1);
        self.tries += 1;
        let Some(x) = self.finder.approach(start, self.bound, guide, left)? else {
            return Ok(None);
        };
        let live = self.stage.s.live();
        let same = |k: &&Vec<f64>| {
            live.iter()
                .all(|&i| (k[i] - x[i]).abs() < 1e-4 * x[i].abs().max(1.0))
        };
        if self.known.iter().any(|k| same(&k)) {
            self.again += 1;
            return Ok(None);
        }
        let found = self.finder.exact(&x, self.bound, left);
        let edge = self.finder.edge.take();
        self.edges = self.edges.map(|k| k + u32::from(edge));
        found
    }

    /// Take note of a point, given with all unknowns of the stage.
    fn note(&mut self, field: &Field, x: &[Poly]) {
        self.known.push(x.iter().map(|v| field.float(v)).collect());
    }

    /// All unknowns of the stage, also those that were solved for.
    fn whole(&self, field: &Field, x: &[Poly], left: &mut usize) -> Result<Vec<Poly>> {
        let mut x = x.to_vec();
        self.stage.complete(field, &mut x, left)?;
        Ok(x)
    }

    /// The first point, and all of its declared unknowns. A few tries are
    /// always made, more only up to the given work.
    fn first(
        &mut self,
        share: usize,
        dice: &mut Dice,
        left: &mut usize,
    ) -> Result<Option<Optimum>> {
        let start = *left;
        for k in 0..60 {
            if k >= 12 && start - *left > share || self.again > 4 || self.edges == Some(EDGES) {
                break;
            }
            if let Some((field, x)) = self.next(dice, left)? {
                let mut full = self.whole(&field, &x, left)?;
                self.note(&field, &full);
                full.truncate(self.question.names.len());
                if self.question.attained(&field, &full, left)? {
                    return Ok(Some((field, x, full)));
                }
            }
        }
        Ok(None)
    }
}

impl Numeric {
    /// How far the solution is from meeting its conditions.
    fn error(&self) -> f64 {
        self.outcome
            .miss
            .max(self.outcome.slack)
            .max(self.outcome.gap)
    }

    /// Whether no strict row comes close to zero on average. A row with
    /// products that the moments do not hold says nothing.
    fn inside(&self, s: &Statement) -> bool {
        let clear = |p: &Poly| {
            let one = |(m, c): (&Monomial, &Q)| Some(float(c) * self.moments.get(m)?);
            let parts: Option<Vec<f64>> = p.0.iter().map(one).collect();
            parts.is_none_or(|v| {
                let size: f64 = v.iter().map(|x| x.abs()).sum();
                v.iter().sum::<f64>().abs() > 1e-3 * size
            })
        };
        let strict = s.least.iter().zip(&s.strict).filter(|r| *r.1);
        strict.map(|r| r.0).chain(&s.apart).all(clear)
    }

    /// Sizes of the unknowns under the moments.
    pub fn typical(&self, size: &[f64]) -> Vec<f64> {
        let one = |(i, old): (usize, &f64)| {
            let second = self.moments.get(&Monomial::power(i, 2)).copied();
            let first = self.moments.get(&Monomial::power(i, 1)).copied();
            let v = second.map_or_else(|| first.map(f64::abs), |s| Some(s.max(0.0).sqrt()));
            v.filter(|v| v.is_finite() && *v > 1e-3)
                .map_or(*old, |v| v.min(1e4))
        };
        size.iter().enumerate().map(one).collect()
    }
}
