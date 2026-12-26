//! Weight the constraints so that the objective falls apart into pieces that
//! share no unknown, and prove every piece alone. Floating point only proposes
//! the point and the weights. The bound is checked over the rationals.
use super::{Domain, Graph, Id, Node, EXHAUSTED};
use crate::{
    goal::{
        rules::{may, Rule},
        squares::rows::holds,
        Answer, BoundProof, Goal, Problem,
    },
    Rational as Q, Result,
};
use num_traits::{Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};

#[path = "goal_multiplier_pieces.rs"]
mod pieces;
#[path = "goal_multiplier_points.rs"]
mod points;
#[path = "goal_multiplier_search.rs"]
mod search;
#[path = "goal_surd.rs"]
mod surd;
use surd::Surd;

pub(super) type Monomial = Vec<(usize, u32)>;
pub(super) type Poly = BTreeMap<Monomial, Surd>;
const TERMS: usize = 20_000;
const BAD: &str = "invalid multiplier bound";

fn spend(left: &mut usize, n: usize) -> Result<()> {
    *left = left.checked_sub(n).ok_or(EXHAUSTED)?;
    Ok(())
}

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
    for (m, c) in q {
        add(p, m.clone(), c * scale);
    }
}

/// `p` less the multiple of `a` that removes the most terms.
fn without(p: &Poly, a: &Poly) -> Poly {
    let shared = a.iter().filter(|t| !t.0.is_empty());
    let factors: Vec<_> = shared.filter_map(|(m, c)| Some(p.get(m)? / c)).collect();
    let often = |f: &&Surd| factors.iter().filter(|g| g == f).count();
    let mut q = p.clone();
    if let Some(f) = factors.iter().max_by_key(often) {
        combine(&mut q, a, &-f);
    }
    q
}

fn merge(a: &Monomial, b: &Monomial) -> Monomial {
    let mut m: BTreeMap<usize, u32> = a.iter().copied().collect();
    for &(v, k) in b {
        *m.entry(v).or_default() += k;
    }
    m.into_iter().collect()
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
}

struct Lower<'a> {
    graph: &'a Graph,
    names: Vec<Poly>,
    seen: BTreeMap<Vec<(Monomial, String)>, usize>,
    memo: BTreeMap<Id, Poly>,
    name: bool,
}

impl Lower<'_> {
    // A sum that is multiplied by something else would tie all its unknowns
    // together. Give it a name, shared by every occurrence.
    fn named(&mut self, p: &Poly) -> Poly {
        let lead = p.values().next().unwrap().clone();
        let unit: Poly = p.iter().map(|(m, c)| (m.clone(), c / &lead)).collect();
        let key: Vec<_> = unit
            .iter()
            .map(|(m, c)| (m.clone(), c.to_string()))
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
        if self.name && high && nonconstant(a) && nonconstant(b) && (wide(a) || wide(b)) {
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
                    if self.name && x.len() > 1 && support(&x).len() > 1 && degree(&x) * k > 2 {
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
    fn system(&self, task: Goal, name: bool, left: &mut usize) -> Result<Option<System>> {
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
            name,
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
        let plain = match may(Rule::Powers) {
            true => self.system(p.task, false, left)?,
            false => None,
        };
        if let Some(s) = plain {
            if let Some((value, x)) = s.powers(left)? {
                let texts = x.iter().map(ToString::to_string);
                let example = p.vars.iter().cloned().zip(texts).collect();
                let value = signed(&value.into()).to_string();
                if self.reaches(p, &example, &value, left)? {
                    return Ok(Some(Answer::Bound {
                        value,
                        example,
                        points: vec![],
                        proof: BoundProof::Powers,
                    }));
                }
            }
        }
        if !may(Rule::Split) {
            return Ok(None);
        }
        let Some(s) = self.system(p.task, true, left)? else {
            return Ok(None);
        };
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
            proof,
        } = a
        else {
            return Err(BAD.into());
        };
        let split = matches!(proof, BoundProof::Split { .. });
        let s = self.system(p.task, split, left)?.ok_or(BAD)?;
        let met = points.is_empty() && self.reaches(p, example, value, left)?;
        let value = Surd::read(value)?;
        let value = if p.task == Goal::Maximum {
            -value
        } else {
            value
        };
        let met = met
            || !points.is_empty() && {
                let mut point = s.stated(&p.vars, example, points, left)?.ok_or(BAD)?;
                s.attains(&mut point, &value, left)?
            };
        let ok = met
            && match proof {
                BoundProof::Split { weights } => {
                    let weights = weights
                        .iter()
                        .map(|(i, w)| Ok((*i, Surd::read(w)?)))
                        .collect::<Result<Vec<_>>>()?;
                    let mut roots = weights
                        .iter()
                        .map(|w| w.1.root())
                        .chain([value.root()])
                        .filter(|d| *d > 0);
                    let first = roots.next();
                    if roots.any(|d| Some(d) != first) {
                        return Err(BAD.into());
                    }
                    s.proves(&value, &weights, left)?
                }
                BoundProof::Powers => {
                    let x = p
                        .vars
                        .iter()
                        .map(|v| crate::goal::projection::number(example.get(v).ok_or(BAD)?))
                        .collect::<Result<Vec<_>>>()?;
                    s.balanced(&x, left)?
                }
                BoundProof::Squares(_)
                | BoundProof::Rank { .. }
                | BoundProof::Levels { .. }
                | BoundProof::Inner { .. } => false,
            };
        ok.then_some(()).ok_or_else(|| BAD.into())
    }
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
                    let q = without(p, a);
                    let (before, after) = (support(p).len(), support(&q).len());
                    if after > 0 && after < before {
                        saved += before - after;
                        next.push((j, q));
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
            for (j, q) in changed {
                match j.checked_sub(all) {
                    Some(k) => self.least[k] = q,
                    None => self.equal[j] = q,
                }
            }
        }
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

    /// A sum of positive powers under rules `power = constant * power` is
    /// convex in the logarithms, so a balanced point is the least one.
    pub(super) fn balanced(&self, x: &[Q], left: &mut usize) -> Result<bool> {
        let Some((rules, terms)) = self.exponents() else {
            return Ok(false);
        };
        if x.len() < self.width() || x.iter().any(|x| !x.is_positive()) {
            return Ok(false);
        }
        let n = self.width();
        spend(
            left,
            (rules.len() + 1) * (rules.len() + n) * n + terms.len() * n,
        )?;
        let mut target = vec![Q::zero(); n];
        for (m, c) in &terms {
            let v = m
                .iter()
                .fold(c.clone(), |a, &(v, k)| a * x[v].pow(k as i32));
            for &(i, k) in m {
                target[i] += &v * Q::from_integer(k.into());
            }
        }
        // The gradient in the logarithms must be a combination of the rules.
        let mut basis: Vec<(usize, Vec<Q>)> = vec![];
        let reduce = |basis: &[(usize, Vec<Q>)], mut row: Vec<Q>| {
            for (p, b) in basis {
                if !row[*p].is_zero() {
                    let c = row[*p].clone();
                    for (x, y) in row.iter_mut().zip(b) {
                        *x -= &c * y;
                    }
                }
            }
            row
        };
        for r in &rules {
            let mut row = vec![Q::zero(); n];
            for &(v, k) in &r.0 {
                row[v] = Q::from_integer(k.into());
            }
            let row = reduce(&basis, row);
            if let Some(p) = row.iter().position(|x| !x.is_zero()) {
                let c = row[p].clone();
                basis.push((p, row.into_iter().map(|x| x / &c).collect()));
            }
        }
        Ok(reduce(&basis, target).iter().all(Zero::is_zero))
    }

    // Every rule as exponent differences and the logarithm's argument.
    #[allow(clippy::type_complexity)]
    fn exponents(&self) -> Option<(Vec<(Vec<(usize, i64)>, Q)>, Vec<(Monomial, Q)>)> {
        if !self.positive.iter().all(|&p| p) || !self.least.is_empty() {
            return None;
        }
        let mut rules = vec![];
        for (i, p) in self.equal.iter().enumerate() {
            if self.scale == Some(i) {
                continue;
            }
            let v: Vec<_> = p.iter().collect();
            let [(a, c), (b, d)] = v[..] else {
                return None;
            };
            if c.is_positive() == d.is_positive() {
                return None;
            }
            let mut e: BTreeMap<usize, i64> = a.iter().map(|&(v, k)| (v, k as i64)).collect();
            for &(v, k) in b {
                *e.entry(v).or_default() -= k as i64;
            }
            e.retain(|_, k| *k != 0);
            rules.push((e.into_iter().collect(), -(d / c).rational()?));
        }
        let terms: Vec<_> = self
            .objective
            .iter()
            .filter(|(m, _)| !m.is_empty())
            .map(|(m, c)| Some((m.clone(), c.rational()?.clone())))
            .collect::<Option<_>>()?;
        (!terms.is_empty() && terms.iter().all(|t| t.1.is_positive())).then_some((rules, terms))
    }

    fn powers(&self, left: &mut usize) -> Result<Option<(Q, Vec<Q>)>> {
        let Some((rules, terms)) = self.exponents() else {
            return Ok(None);
        };
        let n = self.width();
        let logs = |q: &Q| {
            let f = |n: &crate::Int| {
                let b = n.bits().saturating_sub(60);
                (n >> b).to_f64().unwrap_or(1.0).ln() + b as f64 * std::f64::consts::LN_2
            };
            f(q.numer()) - f(q.denom())
        };
        let r: Vec<(Vec<(usize, f64)>, f64)> = rules
            .iter()
            .map(|(e, q)| (e.iter().map(|&(v, k)| (v, k as f64)).collect(), logs(q)))
            .collect();
        let t: Vec<(Vec<(usize, f64)>, f64)> = terms
            .iter()
            .map(|(m, c)| (m.iter().map(|&(v, k)| (v, k as f64)).collect(), logs(c)))
            .collect();
        let Some(y) = search::geometric(n, &r, &t, left)? else {
            return Ok(None);
        };
        // Directions that change neither a rule nor a term are free. Move
        // along them until as many unknowns as possible are one.
        let rows: Vec<Vec<f64>> = r
            .iter()
            .chain(&t)
            .map(|(e, _)| {
                let mut row = vec![0.0; n];
                for &(v, k) in e {
                    row[v] = k;
                }
                row
            })
            .collect();
        let y = search::gauge(rows, y);
        let x: Vec<Q> = y.iter().map(|y| search::rational(y.exp(), 1e-9)).collect();
        Ok(self
            .balanced(&x, left)?
            .then(|| (value(&self.objective, &x), x)))
    }
}

pub(super) fn value(p: &Poly, x: &[Q]) -> Q {
    p.iter()
        .map(|(m, c)| {
            let c = c.rational().cloned().unwrap_or_else(Q::zero);
            m.iter().fold(c, |a, &(v, k)| a * x[v].pow(k as i32))
        })
        .sum()
}
