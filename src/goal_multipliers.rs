//! Weight the constraints so that the objective falls apart into pieces that
//! share no unknown, and prove every piece alone. Floating point only proposes
//! the point and the weights. The bound is checked over the rationals.
use super::{spend, Domain, Graph, Id, Node};
use crate::{
    goal::{
        rules::{may, Rule},
        squares::rows::holds,
        Answer, BoundProof, Goal, Problem,
    },
    Rational as Q, Result,
};
use std::collections::{BTreeMap, BTreeSet};

#[path = "goal_multiplier_pieces.rs"]
mod pieces;
#[path = "goal_multiplier_points.rs"]
mod points;
#[path = "goal_multiplier_proof.rs"]
mod proof;
pub(in crate::goal) use proof::{Above, Parts, Shown, Sum};
#[path = "goal_multiplier_search.rs"]
mod search;
#[path = "goal_surd.rs"]
mod surd;
use surd::Surd;

pub(super) type Monomial = Vec<(usize, u32)>;
pub(in crate::goal) type Poly = BTreeMap<Monomial, Surd>;
const TERMS: usize = 20_000;
const BAD: &str = "invalid multiplier bound";

pub(super) fn constant(q: Surd) -> Poly {
    let mut p = Poly::new();
    add(&mut p, vec![], q);
    p
}

pub(super) fn add(p: &mut Poly, m: Monomial, c: Surd) {
    use std::collections::btree_map::Entry;
    if c.is_zero() {
        return;
    }
    match p.entry(m) {
        Entry::Vacant(e) => {
            e.insert(c);
        }
        Entry::Occupied(mut e) => {
            *e.get_mut() += c;
            if e.get().is_zero() {
                e.remove();
            }
        }
    }
}

pub(super) fn combine(p: &mut Poly, q: &Poly, scale: &Surd) {
    if scale.is_zero() {
        return;
    }
    let one = *scale == Surd::one();
    let neg_one = !one && *scale == -Surd::one();
    for (m, c) in q {
        let term = if one {
            c.clone()
        } else if neg_one {
            -c
        } else {
            c * scale
        };
        if let Some(existing) = p.get_mut(m) {
            *existing += term;
            if existing.is_zero() {
                p.remove(m);
            }
        } else {
            add(p, m.clone(), term);
        }
    }
}

/// The multiple of `a` that removes the most terms of `p`, and what is left.
fn without(p: &Poly, a: &Poly) -> (Surd, Poly) {
    let shared = a.iter().filter(|t| !t.0.is_empty());
    let factors: Vec<_> = shared.filter_map(|(m, c)| Some(p.get(m)? / c)).collect();
    let often = |f: &&Surd| factors.iter().filter(|g| g == f).count();
    let most = factors.iter().max_by_key(often);
    let (by, mut q) = (most.cloned().unwrap_or_else(Surd::zero), p.clone());
    combine(&mut q, a, &-&by);
    (by, q)
}

fn merge(a: &Monomial, b: &Monomial) -> Monomial {
    if a.is_empty() {
        return b.clone();
    }
    if b.is_empty() {
        return a.clone();
    }
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].0.cmp(&b[j].0) {
            std::cmp::Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                out.push((a[i].0, a[i].1 + b[j].1));
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

pub(super) fn times(a: &Poly, b: &Poly, left: &mut usize) -> Result<Poly> {
    spend(left, a.len() * b.len() + 1)?;
    let mut p = Poly::new();
    for (m, c) in a {
        for (n, d) in b {
            add(&mut p, merge(m, n), c * d);
        }
    }
    if p.len() > TERMS {
        return Err("polynomial term limit".into());
    }
    Ok(p)
}

pub(super) fn support(p: &Poly) -> BTreeSet<usize> {
    p.keys().flatten().map(|x| x.0).collect()
}

pub(super) fn degree(p: &Poly) -> u32 {
    p.keys()
        .map(|m| m.iter().map(|x| x.1).sum())
        .max()
        .unwrap_or(0)
}

/// Minimize `objective` where every `equal` is zero and every `least` is
/// nonnegative. The first `given` unknowns are declared, the others name sums.
#[derive(Clone)]
pub(super) struct System {
    pub given: usize,
    pub positive: Vec<bool>,
    pub nonnegative: Vec<bool>,
    pub equal: Vec<Poly>,
    pub least: Vec<Poly>,
    pub strict: Vec<bool>,
    /// Rows that must not be zero. Only a point uses them.
    pub apart: Vec<Poly>,
    pub names: Vec<Poly>,
    pub objective: Poly,
    /// The row that only fixes a free common scale, if there is one.
    pub scale: Option<usize>,
    /// Whether another row was shortened with that one.
    pub tied: bool,
    /// The multiples of equations that rows have lost, in this order: the
    /// row, the factor and the equation. Numbers run over `equal` and `least`.
    pub taken: Vec<(usize, Surd, usize)>,
}

type SeenKey = Vec<(Monomial, (Q, Q, u64))>;

struct Lower<'a> {
    graph: &'a Graph,
    names: Vec<Poly>,
    seen: BTreeMap<SeenKey, usize>,
    memo: BTreeMap<Id, Poly>,
}

impl Lower<'_> {
    // A sum that is multiplied by something else would tie all its unknowns
    // together. Give it a name, shared by every occurrence.
    fn named(&mut self, p: &Poly) -> Poly {
        let lead = p.values().next().unwrap().clone();
        let unit: Poly = p.iter().map(|(m, c)| (m.clone(), c / &lead)).collect();
        let key: Vec<_> = unit
            .iter()
            .map(|(m, c)| {
                let (a, b, d) = c.parts();
                (m.clone(), (a.clone(), b.clone(), d))
            })
            .collect();
        let next = self.graph.domains.len() + self.names.len();
        let v = *self.seen.entry(key).or_insert_with(|| {
            self.names.push(unit);
            next
        });
        Poly::from([(vec![(v, 1)], lead)])
    }

    fn product(&mut self, a: &Poly, b: &Poly, same: bool, left: &mut usize) -> Result<Poly> {
        let wide = |p: &Poly| p.len() > 1 && support(p).len() > 1;
        let nonconstant = |p: &Poly| degree(p) > 0;
        let high = degree(a) + degree(b) > 2 || !same;
        if high && nonconstant(a) && nonconstant(b) && (wide(a) || wide(b)) {
            let x = if wide(a) { self.named(a) } else { a.clone() };
            let y = if wide(b) { self.named(b) } else { b.clone() };
            return times(&x, &y, left);
        }
        times(a, b, left)
    }

    fn read(&mut self, id: Id, left: &mut usize) -> Result<Option<Poly>> {
        if let Some(p) = self.memo.get(&id) {
            return Ok(Some(p.clone()));
        }
        // Nodes only refer to earlier nodes, so fill the table in order.
        let mut todo = vec![id];
        while let Some(&i) = todo.last() {
            if self.memo.contains_key(&i) {
                todo.pop();
                continue;
            }
            spend(left, 1)?;
            let need: Vec<Id> = match self.graph.nodes[i] {
                Node::Binary(_, a, b) => vec![a, b],
                Node::Power(a, _) => vec![a],
                _ => vec![],
            };
            let missing: Vec<_> = need
                .into_iter()
                .filter(|j| !self.memo.contains_key(j))
                .collect();
            if !missing.is_empty() {
                todo.extend(missing);
                continue;
            }
            let p = match self.graph.nodes[i] {
                Node::Var(v) => Poly::from([(vec![(v, 1)], Surd::one())]),
                Node::Num(n) => constant(Surd::int(n)),
                Node::Binary(op @ ('+' | '-'), a, b) => {
                    let mut p = self.memo[&a].clone();
                    let s = if op == '+' { Surd::one() } else { -Surd::one() };
                    spend(left, self.memo[&b].len())?;
                    combine(&mut p, &self.memo[&b], &s);
                    p
                }
                Node::Binary('*', a, b) => {
                    let (x, y) = (self.memo[&a].clone(), self.memo[&b].clone());
                    self.product(&x, &y, a == b, left)?
                }
                Node::Power(a, k) => {
                    let mut x = self.memo[&a].clone();
                    if x.len() > 1 && support(&x).len() > 1 && degree(&x) * k > 2 {
                        x = self.named(&x);
                    }
                    let mut p = constant(Surd::one());
                    for _ in 0..k {
                        p = times(&p, &x, left)?;
                    }
                    p
                }
                _ => return Ok(None),
            };
            self.memo.insert(i, p);
            todo.pop();
        }
        Ok(self.memo.get(&id).cloned())
    }
}

impl Graph {
    fn system(&self, task: Goal, left: &mut usize) -> Result<Option<System>> {
        let real = |d: &Domain| matches!(d, Domain::Real | Domain::Nonnegative | Domain::Positive);
        if !matches!(task, Goal::Minimum | Goal::Maximum)
            || !self.distinct.is_empty()
            || !self.domains.iter().all(real)
        {
            return Ok(None);
        }
        let mut lower = Lower {
            graph: self,
            names: vec![],
            seen: BTreeMap::new(),
            memo: BTreeMap::new(),
        };
        let Some(mut objective) = lower.read(self.target, left)? else {
            return Ok(None);
        };
        if task == Goal::Maximum {
            for c in objective.values_mut() {
                *c = -&*c;
            }
        }
        let (mut equal, mut least, mut strict, mut apart) = (vec![], vec![], vec![], vec![]);
        for &(a, op, b) in &self.rows {
            let (a, b) = match op {
                "=" | ">=" | ">" | "!=" => (a, b),
                "<=" | "<" => (b, a),
                _ => return Ok(None),
            };
            let (Some(mut p), Some(q)) = (lower.read(a, left)?, lower.read(b, left)?) else {
                return Ok(None);
            };
            combine(&mut p, &q, &-Surd::one());
            match op {
                "=" => equal.push(p),
                "!=" => apart.push(p),
                _ => {
                    least.push(p);
                    strict.push(matches!(op, "<" | ">"));
                }
            }
        }
        let given = self.domains.len();
        for (i, p) in lower.names.iter().enumerate() {
            let mut row = p.clone();
            add(&mut row, vec![(given + i, 1)], -Surd::one());
            equal.push(row);
        }
        let mut positive: Vec<_> = self
            .domains
            .iter()
            .map(|d| *d == Domain::Positive)
            .collect();
        let mut nonnegative: Vec<_> = self.domains.iter().map(|d| *d != Domain::Real).collect();
        for p in &lower.names {
            let plus = p.values().all(|c| c.is_positive());
            let all = |f: &Vec<bool>| plus && p.keys().flatten().all(|&(v, k)| f[v] || k % 2 == 0);
            let strict = plus && p.keys().flatten().all(|&(v, _)| positive[v]);
            let weak = all(&nonnegative);
            positive.push(strict);
            nonnegative.push(weak);
        }
        let mut s = System {
            given,
            positive,
            nonnegative,
            equal,
            least,
            strict,
            apart,
            names: lower.names,
            objective,
            scale: None,
            tied: false,
            taken: vec![],
        };
        s.trim();
        s.fix_scale(left)?;
        s.shorten(left)?;
        Ok(Some(s))
    }

    /// The least value that weighted rows prove and a point attains. A caller
    /// may know such a point already. The meter counts single operations.
    pub(in crate::goal) fn multipliers(
        &self,
        p: &Problem,
        known: Option<&BTreeMap<String, String>>,
        left: &mut usize,
    ) -> Result<Option<Answer>> {
        let signed = |v: &Surd| {
            if p.task == Goal::Maximum {
                -v
            } else {
                v.clone()
            }
        };
        if !may(Rule::Split) {
            return Ok(None);
        }
        let Some(s) = self.system(p.task, left)? else {
            return Ok(None);
        };
        if !s.can_split() {
            return Ok(None);
        }
        let Some(mut search) = search::Search::new(&s) else {
            return Ok(None);
        };
        while let Some(found) = search.next(left)? {
            let mut tried = vec![];
            for way in found.roundings() {
                let rounded = found.rounded(way, left)?;
                if tried.contains(&rounded) {
                    continue;
                }
                tried.push(rounded.clone());
                let (value, mut weights, shares) = rounded;
                // A share is written as a weight whose number lies after the rows.
                let rows = s.equal.len() + s.least.len();
                weights.extend(shares.into_iter().map(|(i, c)| (rows + i, c)));
                if !s.proves(&value, &weights, left)? {
                    continue;
                }
                let shown = signed(&value).to_string();
                let (example, points) = match known {
                    Some(x) if self.reaches(p, x, &shown, left)? => (x.clone(), vec![]),
                    _ => {
                        let Some(point) = s.exact(&found.x, &value, left)? else {
                            continue;
                        };
                        point.write(&p.vars)
                    }
                };
                let weights = weights
                    .into_iter()
                    .map(|(i, w)| (i, w.to_string()))
                    .collect();
                return Ok(Some(Answer::Bound {
                    value: shown,
                    example,
                    points,
                    proof: BoundProof::Split { weights },
                }));
            }
        }
        Ok(None)
    }

    /// Repeat the exact part only. Nothing is searched.
    pub(in crate::goal) fn check_multipliers(
        &self,
        p: &Problem,
        a: &Answer,
        left: &mut usize,
    ) -> Result<()> {
        let Answer::Bound {
            value,
            example,
            points,
            proof: BoundProof::Split { weights },
        } = a
        else {
            return Err(BAD.into());
        };
        let s = self.system(p.task, left)?.ok_or(BAD)?;
        let met = points.is_empty() && self.reaches(p, example, value, left)?;
        let (value, weights) = stated(p.task, value, weights)?;
        let met = met
            || !points.is_empty() && {
                let mut point = s.stated(&p.vars, example, points, left)?.ok_or(BAD)?;
                s.attains(&mut point, &value, left)?
            };
        let ok = met && s.proves(&value, &weights, left)?;
        ok.then_some(()).ok_or_else(|| BAD.into())
    }

    /// The parts of such a proof, for its export.
    pub(in crate::goal) fn explained(
        &self,
        task: Goal,
        value: &str,
        weights: &[(usize, String)],
        left: &mut usize,
    ) -> Result<Option<Parts>> {
        let s = self.system(task, left)?.ok_or(BAD)?;
        let (value, weights) = stated(task, value, weights)?;
        s.explained(&value, &weights, left)
    }
}

/// The least value of the objective, and the weights of the rows. All numbers
/// share one root.
fn stated(
    task: Goal,
    value: &str,
    weights: &[(usize, String)],
) -> Result<(Surd, Vec<(usize, Surd)>)> {
    let value = Surd::read(value)?;
    let value = if task == Goal::Maximum { -value } else { value };
    let weights = weights
        .iter()
        .map(|(i, w)| Ok((*i, Surd::read(w)?)))
        .collect::<Result<Vec<_>>>()?;
    let all = weights.iter().map(|w| w.1.root()).chain([value.root()]);
    let mut roots = all.filter(|d| *d > 0);
    let first = roots.next();
    if roots.any(|d| Some(d) != first) {
        return Err(BAD.into());
    }
    Ok((value, weights))
}

impl System {
    pub(super) fn width(&self) -> usize {
        self.positive.len()
    }

    /// Leave out the rows that hold for all numbers of these signs. They
    /// would hide a common factor.
    fn trim(&mut self) {
        let rows = std::mem::take(&mut self.least).into_iter();
        for (p, strict) in rows.zip(std::mem::take(&mut self.strict)) {
            let one = |(m, c): (&Monomial, &Surd)| Some((m.clone(), c.rational()?.clone()));
            let terms: Option<Vec<_>> = p.iter().map(one).collect();
            let even = |&(v, k): &(usize, u32)| self.nonnegative[v] || k % 2 == 0;
            let plus = p.values().all(|c| c.is_positive()) && p.keys().flatten().all(even);
            let above = |m: &Monomial| m.iter().all(|x| self.positive[x.0]);
            let idle = plus && (!strict || p.keys().any(above));
            if !idle && !terms.is_some_and(|t| holds(&t, strict)) {
                self.least.push(p);
                self.strict.push(strict);
            }
        }
    }

    /// If all rows survive a common factor on some positive unknowns and the
    /// objective ignores it, their sum may be taken as one.
    fn fix_scale(&mut self, left: &mut usize) -> Result<()> {
        let n = self.width();
        let mut rows: BTreeSet<Vec<(usize, i64)>> = BTreeSet::new();
        let mut difference = |a: &Monomial, b: &Monomial| {
            let mut d: BTreeMap<usize, i64> = a.iter().map(|&(v, k)| (v, k as i64)).collect();
            for &(v, k) in b {
                *d.entry(v).or_default() -= k as i64;
            }
            d.retain(|_, k| *k != 0);
            rows.insert(d.into_iter().collect());
        };
        for p in self.equal.iter().chain(&self.least) {
            let first = p.keys().next();
            for m in p.keys().skip(1) {
                difference(first.unwrap(), m);
            }
        }
        for m in self.objective.keys() {
            difference(m, &vec![]);
        }
        // Weights in {0, 1} that solve every difference: propagate from one.
        spend(left, rows.len() * n + 1)?;
        for seed in (0..self.given).filter(|&v| self.positive[v]) {
            let mut w = vec![None; n];
            w[seed] = Some(1i64);
            loop {
                let mut changed = false;
                spend(left, rows.len())?;
                for r in &rows {
                    let open: Vec<_> = r.iter().filter(|(v, _)| w[*v].is_none()).collect();
                    let sum: i64 = r.iter().map(|&(v, k)| w[v].unwrap_or(0) * k).sum();
                    if let [&(v, k)] = open[..] {
                        if sum % k != 0 {
                            continue;
                        }
                        w[v] = Some(-sum / k);
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            let w: Vec<_> = w.into_iter().map(|x| x.unwrap_or(0)).collect();
            let solved = rows
                .iter()
                .all(|r| r.iter().map(|&(v, k)| w[v] * k).sum::<i64>() == 0);
            let group: Vec<_> = (0..self.given).filter(|&v| w[v] == 1).collect();
            let legal =
                w.iter().all(|x| [0, 1].contains(x)) && group.iter().all(|&v| self.positive[v]);
            if solved && legal && group.len() > 1 {
                let mut row: Poly = group.iter().map(|&v| (vec![(v, 1)], Surd::one())).collect();
                add(&mut row, vec![], -Surd::one());
                self.scale = Some(self.equal.len());
                self.equal.push(row);
                return Ok(());
            }
        }
        Ok(())
    }

    /// Take a multiple of a linear equation from every row that is left with
    /// fewer unknowns. A sum of all but one then only holds that one. The
    /// equation that saves the most goes first.
    fn shorten(&mut self, left: &mut usize) -> Result<()> {
        loop {
            let (mut most, mut by, mut changed) = (0, 0, vec![]);
            for (i, a) in self.equal.iter().enumerate() {
                if degree(a) != 1 {
                    continue;
                }
                let (mut saved, mut next) = (0, vec![]);
                for (j, p) in self.equal.iter().chain(&self.least).enumerate() {
                    if j == i || Some(j) == self.scale {
                        continue;
                    }
                    spend(left, a.len() + p.len())?;
                    let (f, q) = without(p, a);
                    let (before, after) = (support(p).len(), support(&q).len());
                    if after > 0 && after < before {
                        saved += before - after;
                        next.push((j, f, q));
                    }
                }
                if saved > most {
                    (most, by, changed) = (saved, i, next);
                }
            }
            if most == 0 {
                return Ok(());
            }
            self.tied |= self.scale == Some(by);
            let all = self.equal.len();
            for (j, f, q) in changed {
                self.taken.push((j, f, by));
                match j.checked_sub(all) {
                    Some(k) => self.least[k] = q,
                    None => self.equal[j] = q,
                }
            }
        }
    }

    /// Tier 0 admissibility pre-check: rejects systems where at least one
    /// objective component is untouched by any active cross-part row (so
    /// `Search::found` cannot assign nonzero weights to it) and mathematically
    /// cannot be proved by either `quadratic` or `Piece::holds` for any shift.
    fn can_split(&self) -> bool {
        let parts = self.parts();
        let n = self.width();
        let all_rows: Vec<&Poly> = self.equal.iter().chain(&self.least).collect();
        // Identify cross-part rows and check if any cross-part row is forced to
        // have weight 0 because one of its parts has a unique degree > 2 term
        // and no `Fraction` or free-var elimination available.
        let mut cross_indices: Vec<usize> = Vec::new();
        for (idx, row) in all_rows.iter().enumerate() {
            let sup = support(row);
            let mut it = sup.iter().map(|&v| parts[v]);
            if let Some(first) = it.next() {
                if it.any(|p| p != first) {
                    cross_indices.push(idx);
                }
            }
        }
        let mut part_rows: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for &idx in &cross_indices {
            let mut seen = BTreeSet::new();
            for v in support(all_rows[idx]) {
                if seen.insert(parts[v]) {
                    part_rows.entry(parts[v]).or_default().push(idx);
                }
            }
        }
        let mut active_cross = vec![false; all_rows.len()];
        for &idx in &cross_indices {
            active_cross[idx] = true;
        }
        // A cross-part row touching a part `part` with NO other cross-part rows
        // and NO objective terms in `part` cannot take a nonzero weight if its
        // restriction to `part` has degree > 2, > 1 variables, no `Fraction`,
        // and at least 2 variables that cannot be free linear variables.
        let obj_parts_set: BTreeSet<usize> = self
            .objective
            .keys()
            .filter_map(|m| m.first().map(|&(v, _)| parts[v]))
            .collect();
        for (&part, ridxs) in &part_rows {
            if ridxs.len() != 1 || obj_parts_set.contains(&part) {
                continue;
            }
            let ridx = ridxs[0];
            let mut proj = Poly::new();
            for (m, c) in all_rows[ridx] {
                if let Some(&(v, _)) = m.first() {
                    if parts[v] == part {
                        proj.insert(m.clone(), c.clone());
                    }
                }
            }
            if degree(&proj) <= 2 || support(&proj).len() <= 1 {
                continue;
            }
            let inside = |q: &&Poly| {
                let v = support(q);
                !v.is_empty() && v.iter().all(|&v| parts[v] == part)
            };
            let eq_in: Vec<&Poly> = self.equal.iter().filter(inside).collect();
            let le_in: Vec<&Poly> = self.least.iter().filter(inside).collect();
            let has_fraction = eq_in.iter().any(|row| {
                support(row)
                    .into_iter()
                    .any(|v| pieces::Fraction::new(self, row, v).is_some())
            });
            let has_free = support(&proj).iter().any(|&v| {
                self.nonnegative[v]
                    && pieces::along(&proj, v).len() == 2
                    && eq_in.iter().chain(&le_in).all(|r| !support(r).contains(&v))
            });
            if !has_fraction && !has_free {
                active_cross[ridx] = false;
                continue;
            }
            // If all equations in `part` that admit `Fraction::new` are linear
            // and leave >= 2 non-`nonnegative` variables untouched in a pure
            // monomial of `proj` (and untouched by every other `Fraction`-able
            // equation, with remaining nonlinear equations having degree >= 2 in
            // every variable), then `Piece::holds` can never reduce `proj` to <= 1
            // variable, so `ridx` is forced to weight 0.
            let frac_eqs: Vec<&Poly> = eq_in
                .iter()
                .copied()
                .filter(|row| {
                    support(row)
                        .into_iter()
                        .any(|v| pieces::Fraction::new(self, row, v).is_some())
                })
                .collect();
            let non_frac_eqs: Vec<&Poly> = eq_in
                .iter()
                .copied()
                .filter(|row| {
                    !support(row)
                        .into_iter()
                        .any(|v| pieces::Fraction::new(self, row, v).is_some())
                })
                .collect();
            if !frac_eqs.is_empty() && frac_eqs.iter().all(|e| degree(e) == 1) {
                let mut lin_vars = BTreeSet::new();
                for e in &frac_eqs {
                    lin_vars.extend(support(e));
                }
                // Check every non-frac equation stays degree >= 2 in all outside
                // variables even after arbitrary linear substitutions of `lin_vars`.
                let non_frac_locked = non_frac_eqs.iter().all(|e| {
                    support(e).into_iter().all(|v| {
                        lin_vars.contains(&v)
                            || pieces::along(e, v).len() > 2
                            || pieces::along(e, v).get(1).is_none_or(Poly::is_empty)
                    })
                });
                if non_frac_locked {
                    let mut outside_monomial_vars = BTreeSet::new();
                    for m in proj.keys() {
                        if !m.is_empty()
                            && m.iter()
                                .all(|&(v, _)| !lin_vars.contains(&v) && !self.nonnegative[v])
                        {
                            for &(v, _) in m {
                                outside_monomial_vars.insert(v);
                            }
                        }
                    }
                    if outside_monomial_vars.len() >= 2 {
                        active_cross[ridx] = false;
                    }
                }
            }
        }
        let mut touched_by_cross = vec![false; n];
        for &idx in &cross_indices {
            if active_cross[idx] {
                for v in support(all_rows[idx]) {
                    touched_by_cross[parts[v]] = true;
                }
            }
        }
        let mut obj_parts: BTreeMap<usize, Poly> = BTreeMap::new();
        for (m, c) in &self.objective {
            if let Some(&(v, _)) = m.first() {
                obj_parts
                    .entry(parts[v])
                    .or_default()
                    .insert(m.clone(), c.clone());
            }
        }
        for (&part, obj_p) in &obj_parts {
            if touched_by_cross[part] {
                continue;
            }
            let d = degree(obj_p);
            if d == 0 {
                continue;
            }
            let inside = |q: &&Poly| {
                let v = support(q);
                !v.is_empty() && v.iter().all(|&v| parts[v] == part)
            };
            let eq_in: Vec<&Poly> = self.equal.iter().filter(inside).collect();
            let le_in: Vec<&Poly> = self.least.iter().filter(inside).collect();
            let vars = support(obj_p);
            if d == 2 {
                // If an untouched degree-2 single-variable unconstrained real
                // piece has a negative leading coefficient (e.g. `-n0^2` after
                // dropping a forced-zero cross-row), neither `quadratic` nor
                // `line` can ever certify it nonnegative for any constant shift.
                if vars.len() == 1 && eq_in.is_empty() && le_in.is_empty() {
                    let v = *vars.first().unwrap();
                    if !self.nonnegative[v]
                        && obj_p.get(&vec![(v, 2)]).is_some_and(Surd::is_negative)
                    {
                        return false;
                    }
                }
                continue;
            }
            if vars.len() <= 1 {
                continue;
            }
            let has_fraction = eq_in.iter().any(|row| {
                support(row)
                    .into_iter()
                    .any(|v| pieces::Fraction::new(self, row, v).is_some())
            });
            let has_free = vars.iter().any(|&v| {
                self.nonnegative[v]
                    && pieces::along(obj_p, v).len() == 2
                    && eq_in.iter().chain(&le_in).all(|r| !support(r).contains(&v))
            });
            if !has_fraction && !has_free {
                return false;
            }
            if !has_free && pieces::linear_tangent_obstructed(self, obj_p, &eq_in, &le_in) {
                return false;
            }
        }
        true
    }

    /// Unknowns that meet in a monomial belong to one piece.
    pub(super) fn parts(&self) -> Vec<usize> {
        fn root(up: &mut [usize], mut i: usize) -> usize {
            while up[i] != i {
                up[i] = up[up[i]];
                i = up[i];
            }
            i
        }
        let mut up: Vec<_> = (0..self.width()).collect();
        let rows = self.equal.iter().chain(&self.least);
        for m in rows.chain([&self.objective]).flat_map(|p| p.keys()) {
            for w in m.windows(2) {
                let (a, b) = (root(&mut up, w[0].0), root(&mut up, w[1].0));
                up[a.max(b)] = a.min(b);
            }
        }
        // A short row between unknowns with a sign defines one by the others.
        for p in self.equal.iter().chain(&self.least) {
            let v = support(p);
            if v.len() <= 3 && v.iter().all(|&v| self.nonnegative[v]) {
                let v: Vec<_> = v.into_iter().collect();
                for w in v.windows(2) {
                    let (a, b) = (root(&mut up, w[0]), root(&mut up, w[1]));
                    up[a.max(b)] = a.min(b);
                }
            }
        }
        (0..up.len()).map(|i| root(&mut up, i)).collect()
    }

    /// objective - value - sum of weights * rows is nonnegative, piece by piece.
    /// Row numbers run over `equal` and then `least`.
    pub(super) fn proves(
        &self,
        value: &Surd,
        weights: &[(usize, Surd)],
        left: &mut usize,
    ) -> Result<bool> {
        let mut rest = self.objective.clone();
        add(&mut rest, vec![], -value);
        let mut last = None;
        let rows = self.equal.len() + self.least.len();
        let mut shares = vec![];
        for (i, w) in weights {
            if last.is_some_and(|j| j >= *i) || *i >= rows + self.width() {
                return Ok(false);
            }
            last = Some(*i);
            if *i >= rows {
                shares.push((*i - rows, w.clone()));
                continue;
            }
            let row = match self.equal.get(*i) {
                Some(row) => row,
                None => {
                    if w.is_negative() {
                        return Ok(false);
                    }
                    &self.least[*i - self.equal.len()]
                }
            };
            spend(left, row.len())?;
            combine(&mut rest, row, &-w);
        }
        pieces::nonnegative(self, rest, &shares, left)
    }
}
