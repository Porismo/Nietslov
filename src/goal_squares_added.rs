//! Bounds that add up given rows with constant weights. The equations first
//! rewrite products, so an inequality between large polynomials is used as
//! it stands. There may be any number of unknowns.
use super::{
    number::Field,
    point::{Dice, Finder},
    polynomial::{bounded, float, read, write, Poly, Ring, Term},
    semidefinite,
    solve::Found,
    spend,
    wide::{join, Wide},
    SquareBlock, Squares, Statement, BAD,
};
use crate::{
    goal::{input::cheapest, projection::number},
    Rational as Q, Result,
};
use num_traits::{One, Signed, Zero};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
};

/// Rows of the largest linear program that is tried.
const ROWS: usize = 256;

/// By degree, then by the powers of the first unknowns. A rule for the
/// largest product of an equation only leads to smaller ones.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Graded(Term);

impl Ord for Graded {
    fn cmp(&self, o: &Self) -> Ordering {
        let degree = |t: &Term| t.iter().map(|x| x.1).sum::<u32>();
        degree(&self.0).cmp(&degree(&o.0)).then_with(|| {
            let differ = self.0.iter().zip(&o.0).find(|(a, b)| a != b);
            differ.map_or(Ordering::Equal, |(a, b)| b.0.cmp(&a.0).then(a.1.cmp(&b.1)))
        })
    }
}
impl PartialOrd for Graded {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

/// An equation as a rule for its largest product.
struct Rule {
    row: usize,
    lead: Term,
    rest: Vec<(Term, Q)>,
    by: Q,
}

struct Rules(Vec<Rule>);

impl Rules {
    fn new(equations: &[Wide]) -> Self {
        let one = |(row, p): (usize, &Wide)| {
            let lead =
                p.0.keys()
                    .max_by_key(|m| Graded((*m).clone()))
                    .filter(|m| !m.is_empty())?
                    .clone();
            let by = p.0[&lead].recip();
            let rest = p.0.iter().filter(|x| *x.0 != lead);
            let rest = rest.map(|(m, c)| (m.clone(), -(c * &by))).collect();
            Some(Rule {
                row,
                lead,
                rest,
                by,
            })
        };
        Self(equations.iter().enumerate().filter_map(one).collect())
    }

    /// Rewrite until no rule fits. `used` collects the multiples of the
    /// equations.
    fn apply(&self, p: &Wide, used: &mut BTreeMap<usize, Wide>, left: &mut usize) -> Result<Wide> {
        let mut open: BTreeMap<Graded, Q> =
            p.0.iter()
                .map(|(m, c)| (Graded(m.clone()), c.clone()))
                .collect();
        let mut out = Wide::default();
        while let Some((Graded(m), c)) = open.pop_last() {
            spend(left, 4 + self.0.len())?;
            if c.is_zero() {
                continue;
            }
            let Some((r, rest)) = self.0.iter().find_map(|r| Some((r, over(&m, &r.lead)?))) else {
                out.0.insert(m, c);
                continue;
            };
            spend(left, 8 * r.rest.len())?;
            for (k, v) in &r.rest {
                *open.entry(Graded(join(k, &rest))).or_insert_with(Q::zero) += v * &c;
            }
            used.entry(r.row).or_default().add(rest, c * &r.by);
        }
        Ok(out)
    }
}

/// a / b, if b divides a.
fn over(a: &Term, b: &Term) -> Option<Term> {
    let mut out = a.clone();
    for (i, k) in b {
        let at = out.iter().position(|x| x.0 == *i && x.1 >= *k)?;
        out[at].1 -= k;
    }
    out.retain(|x| x.1 > 0);
    Some(out)
}

fn constant(p: &Wide) -> Q {
    p.0.get(&vec![]).cloned().unwrap_or_else(Q::zero)
}

impl Statement<Wide> {
    /// The best value, if the given rows add up to it. Without a point the
    /// sum is only a bound.
    pub fn added(&self, left: &mut usize) -> Result<Option<Found>> {
        let Some((value, proof, near)) = self.sum(left)? else {
            return Ok(None);
        };
        let point = self.reached(&value, &proof, near, left);
        let (field, point) = point.ok().flatten().unzip();
        Ok(Some(Found {
            value: Poly::constant(value),
            field: field.unwrap_or_default(),
            point,
            proof,
        }))
    }

    /// The largest lower bound of this kind. The weights of the terms are
    /// their values at a best point, if there is one with such values.
    fn sum(&self, left: &mut usize) -> Result<Option<(Q, Squares, Vec<Q>)>> {
        let rules = Rules::new(&self.equal);
        let goal = rules.apply(&self.objective, &mut BTreeMap::new(), left)?;
        let mut rows = vec![];
        for (i, p) in self.least.iter().enumerate() {
            rows.push((i, rules.apply(p, &mut BTreeMap::new(), left)?));
        }
        // A term of a row must cancel with another row or belong to the goal.
        let sign = |c: &Q| c.is_positive();
        loop {
            let mut seen: BTreeMap<&Term, [bool; 2]> = BTreeMap::new();
            for (m, c) in rows.iter().flat_map(|r| &r.1 .0) {
                seen.entry(m).or_default()[usize::from(sign(c))] = true;
            }
            let keep = |(m, c): (&Term, &Q)| {
                m.is_empty()
                    || seen[m][usize::from(!sign(c))]
                    || goal.0.get(m).is_some_and(|g| sign(g) == sign(c))
            };
            let good: Vec<bool> = rows.iter().map(|r| r.1 .0.iter().all(keep)).collect();
            spend(left, rows.iter().map(|r| r.1 .0.len()).sum())?;
            if good.iter().all(|g| *g) {
                break;
            }
            let mut good = good.into_iter();
            rows.retain(|_| good.next().unwrap());
        }
        let n = rows.len();
        let held = |(m, g): (&Term, &Q)| {
            m.is_empty()
                || rows
                    .iter()
                    .any(|r| r.1 .0.get(m).is_some_and(|c| sign(c) == sign(g)))
        };
        if n > ROWS || !goal.0.iter().all(held) {
            return Ok(None);
        }
        // One equation for every term, up to a factor.
        let mut lines: BTreeMap<Vec<Q>, (&Term, Q)> = BTreeMap::new();
        let terms: BTreeSet<&Term> = rows
            .iter()
            .flat_map(|r| r.1 .0.keys())
            .filter(|m| !m.is_empty())
            .collect();
        for m in terms {
            spend(left, n + 1)?;
            let all = rows.iter().map(|r| &r.1).chain([&goal]);
            let mut line: Vec<Q> = all
                .map(|p| p.0.get(m).cloned().unwrap_or_else(Q::zero))
                .collect();
            let by = line.iter().find(|v| !v.is_zero()).unwrap().recip();
            line.iter_mut().for_each(|v| *v *= &by);
            lines.entry(line).or_insert((m, by));
        }
        let cost = rows
            .iter()
            .map(|r| constant(&r.1))
            .chain([Q::zero()])
            .collect();
        let (lines, terms): (Vec<_>, Vec<_>) = lines.into_iter().unzip();
        let Some([by, weights]) = cheapest(lines, cost, left)? else {
            return Ok(None);
        };
        let mut value = constant(&goal);
        let mut rest = self.objective.clone();
        let mut proof = Squares::default();
        for ((i, p), w) in rows.iter().zip(&by).filter(|x| !x.1.is_zero()) {
            value -= constant(p) * w;
            rest.combine(&self.least[*i], &-w);
            proof.squares.push(SquareBlock {
                rows: vec![*i],
                basis: vec!["1".into()],
                gram: vec![vec![w.to_string()]],
            });
        }
        rest.combine(&Wide::constant(value.clone()), &-Q::one());
        let mut used = BTreeMap::new();
        if !rules.apply(&rest, &mut used, left)?.0.is_empty() {
            return Ok(None);
        }
        let used = used.into_iter().filter(|x| !x.1 .0.is_empty());
        proof.equations = used.map(|(i, p)| (i, write(&p, &self.names))).collect();
        let terms = terms.into_iter().zip(&weights);
        let mut at: BTreeMap<&Term, Q> = terms.map(|((m, by), w)| (m, -(by * w))).collect();
        let one = vec![];
        at.insert(&one, Q::one());
        let mut near = vec![];
        for i in 0..self.names.len() {
            let p = rules.apply(&Wide::unknown(i), &mut BTreeMap::new(), left)?;
            let known = p.0.iter().filter_map(|(m, c)| Some(at.get(m)? * c));
            near.push(known.sum());
        }
        Ok(Some((value, proof, near)))
    }

    /// A point with this value, first `near` itself. Every row of the sum is
    /// zero there.
    fn reached(
        &self,
        value: &Q,
        proof: &Squares,
        near: Vec<Q>,
        left: &mut usize,
    ) -> Result<Option<(Field, Vec<Poly>)>> {
        let n = self.names.len();
        if proof.squares.iter().any(|b| self.strict[b.rows[0]]) {
            return Ok(None);
        }
        let fits = |field: &Field, x: &[Poly], left: &mut usize| -> Result<bool> {
            let same = field.value(&self.objective, x, left)? == Poly::constant(value.clone());
            Ok(same && self.attained(field, x, left)?)
        };
        let first: Vec<f64> = near.iter().map(float).collect();
        let near: Vec<Poly> = near.into_iter().map(Poly::constant).collect();
        if fits(&Field::default(), &near, left)? {
            return Ok(Some((Field::default(), near)));
        }
        let finder = Finder::plain(self);
        let bound = float(value);
        let mut dice = Dice::new(1);
        for k in 0..24 {
            let far = [1.0, 0.3, 3.0, 0.1][k % 4];
            let start = match k {
                0 => first.clone(),
                1 => vec![1.0; n],
                _ => (0..n).map(|_| far * dice.normal()).collect(),
            };
            let Some(x) = finder.approach(start, bound, None, left)? else {
                continue;
            };
            let Some((field, x)) = finder.exact(&x, bound, left)? else {
                continue;
            };
            if fits(&field, &x, left)? {
                return Ok(Some((field, x)));
            }
        }
        Ok(None)
    }

    /// Expand an identity without steps.
    pub fn proves(&self, value: &Q, proof: &Squares, left: &mut usize) -> Result<bool> {
        let more = proof.averages.is_some() || !proof.divisors.is_empty();
        if more || !proof.steps.is_empty() || proof.power > 0 {
            return Ok(false);
        }
        let polynomial = |s: &str| -> Result<Wide> {
            let mut p = Wide::default();
            for (m, c) in read(s, &self.names)? {
                if p.0.insert(m, c).is_some() {
                    return Err(BAD.into());
                }
            }
            Ok(p)
        };
        let mut rest = self.objective.clone();
        rest.combine(&Wide::constant(value.clone()), &-Q::one());
        for block in &proof.squares {
            let n = block.basis.len();
            if block.gram.len() != n || block.gram.iter().enumerate().any(|(i, r)| r.len() != i + 1)
            {
                return Err(BAD.into());
            }
            let half = block
                .gram
                .iter()
                .map(|r| r.iter().map(|v| number(v)).collect())
                .collect::<Result<Vec<Vec<Q>>>>()?;
            let gram: Vec<Vec<Q>> = (0..n)
                .map(|i| (0..n).map(|j| half[i.max(j)][i.min(j)].clone()).collect())
                .collect();
            if !semidefinite(&gram, left)? {
                return Ok(false);
            }
            let basis = block
                .basis
                .iter()
                .map(|b| polynomial(b))
                .collect::<Result<Vec<_>>>()?;
            let mut sum = Wide::default();
            for (b, row) in basis.iter().zip(&gram) {
                let mut r = Wide::default();
                basis.iter().zip(row).for_each(|(c, q)| r.combine(c, q));
                sum.combine(&b.product(&r, left)?, &Q::one());
            }
            for r in &block.rows {
                sum = sum.product(self.least.get(*r).ok_or(BAD)?, left)?;
            }
            rest.combine(&sum, &-Q::one());
            bounded(rest.0.len())?;
        }
        for (i, w) in &proof.equations {
            let p = polynomial(w)?.product(self.equal.get(*i).ok_or(BAD)?, left)?;
            rest.combine(&p, &-Q::one());
            bounded(rest.0.len())?;
        }
        Ok(rest.0.is_empty())
    }
}
