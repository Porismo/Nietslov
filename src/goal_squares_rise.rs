//! Objectives that grow without end where the rows have a higher degree, as
//! x+y where x*y >= 16. No sum of squares bounds x+y itself there, but one
//! bounds its square. The way there has three steps: signs that the rows
//! force, a first bound as a row, and the power of that row that has one
//! degree with products of the other rows.
use super::{
    point::Finder,
    solve::{Climb, Found},
    spend,
    steps::{Stage, Step},
    view::{layout, View},
    Monomial, Poly, SquareBlock, Squares, Statement, BAD,
};
use crate::{goal::input::cheapest, Int, Rational as Q, Result};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::BTreeMap;

/// Exponents that are compared, and the largest degree of a power.
const COLUMNS: usize = 400;
const TOP: u32 = 12;
/// So many signs are added.
const SIGNS: usize = 12;
/// So many points show the scale, each after at most so many steps down.
const LOW: usize = 4;
const DOWN: usize = 40;

/// Whether a number is negative, or else positive, and whether it is never
/// zero.
pub(super) type Sign = (bool, bool);

/// The sign of a polynomial, if all its terms have the same one.
fn sign(p: &Poly, known: &[Option<Sign>]) -> Option<Sign> {
    let mut all: Option<Sign> = None;
    for (m, c) in &p.0 {
        let mut own = (c.is_negative(), true);
        for (i, k) in m.powers() {
            let (negative, never) = match known[i] {
                None if k % 2 == 1 => return None,
                None => (false, false),
                Some(sign) => sign,
            };
            own = (own.0 ^ (negative && k % 2 == 1), own.1 && never);
        }
        let (negative, never) = *all.get_or_insert(own);
        if negative != own.0 {
            return None;
        }
        all = Some((negative, never || own.1));
    }
    all.or(Some((false, false)))
}

impl Statement {
    /// The signs that rows with a single unknown show.
    pub(super) fn signs(&self) -> Vec<Option<Sign>> {
        let mut out: Vec<Option<Sign>> = vec![None; self.names.len()];
        for (p, strict) in self.least.iter().zip(&self.strict) {
            let c = p.get(Monomial::ONE);
            let mut rest = p.0.iter().filter(|t| *t.0 != Monomial::ONE);
            let (Some((m, a)), None) = (rest.next(), rest.next()) else {
                continue;
            };
            let never = *strict || !c.is_zero();
            let Some((i, 1)) = m.powers().next().filter(|_| m.degree() == 1) else {
                continue;
            };
            if !c.is_positive() && out[i].is_none_or(|old| never && !old.1) {
                out[i] = Some((a.is_negative(), never));
            }
        }
        out
    }

    /// The sign of a polynomial, by its terms or by a row.
    fn shown(&self, p: &Poly, known: &[Option<Sign>]) -> Option<Sign> {
        let row = || {
            let (plus, minus) = (p.primitive(), p.primitive().scaled(&-Q::one()));
            let mut rows = self.least.iter().zip(&self.strict);
            rows.find_map(|(q, strict)| {
                let q = q.primitive();
                (q == plus || q == minus).then_some((q == minus, *strict))
            })
        };
        sign(p, known).or_else(row)
    }

    /// What a row or an equation shows, if it is a power of this unknown times
    /// a factor, less something that is not negative: known signs give one of
    /// the two a sign, and the other one has it as well. The first one must
    /// not be zero, by its own sign or because the product is not.
    pub(super) fn forced(
        &self,
        known: &[Option<Sign>],
        (equation, row): (bool, usize),
        i: usize,
        left: &mut usize,
    ) -> Result<Option<(Poly, bool)>> {
        let all = if equation { &self.equal } else { &self.least };
        let p = all.get(row).ok_or(BAD)?;
        spend(left, 2 * p.0.len() + known.len())?;
        let strict = !equation && self.strict[row];
        let powers = p.0.keys().map(|m| m.get(i)).filter(|k| *k > 0);
        let Some(k) = powers.min() else {
            return Ok(None);
        };
        for by in [Q::one(), -Q::one()].iter().take(1 + usize::from(equation)) {
            let (mut factor, mut rest) = (Poly::default(), Poly::default());
            for (m, c) in &p.0 {
                match m.get(i) {
                    0 => rest.add(*m, -(c * by)),
                    _ => factor.add(m.over(Monomial::power(i, k)), c * by),
                }
            }
            let Some((false, never)) = self.shown(&rest, known) else {
                continue;
            };
            let strict = never || strict;
            let own = known[i].map(|s| (s.0 && k % 2 == 1, s.1));
            let (open, (negative, never)) = match (self.shown(&factor, known), own) {
                (Some(sign), None) if k % 2 == 1 => (Poly::unknown(i), sign),
                (None, Some(sign)) => (factor, sign),
                _ => continue,
            };
            if never || strict {
                let by = if negative { -Q::one() } else { Q::one() };
                return Ok(Some((open.scaled(&by), strict)));
            }
        }
        Ok(None)
    }
}

impl Stage {
    /// Give an inverse the sign of what it is the inverse of. Programs of low
    /// degree see it only where that is linear.
    pub(super) fn inverses(&mut self, left: &mut usize) -> Result<()> {
        for row in 0..self.s.equal.len() {
            for i in 0..self.s.names.len() {
                let (p, known) = (&self.s.equal[row], self.s.signs());
                spend(left, p.0.len() + self.s.least.len())?;
                let inverse = |m: &Monomial| (*m == Monomial::ONE) != (m.get(i) > 0);
                if p.degree() > 2
                    && known[i].is_none()
                    && p.0.keys().all(inverse)
                    && self.s.forced(&known, (true, row), i, left)?.is_some()
                {
                    let step = Step::Sign {
                        equation: true,
                        row,
                        unknown: self.s.names[i].clone(),
                    };
                    self.apply(step, left)?;
                }
            }
        }
        Ok(())
    }

    /// Give unknowns and factors the signs that the rows force.
    fn sign(&mut self, left: &mut usize) -> Result<()> {
        'next: for _ in 0..SIGNS {
            let (s, known) = (&self.s, self.s.signs());
            let mut live = s.live();
            live.retain(|i| !self.named.values().any(|k| k == i));
            let rows = (0..s.equal.len()).map(|k| (true, k));
            for (equation, row) in rows.chain((0..s.least.len()).map(|k| (false, k))) {
                for &i in &live {
                    let Some((p, _)) = s.forced(&known, (equation, row), i, left)? else {
                        continue;
                    };
                    if !s.least.iter().any(|q| q.primitive() == p.primitive()) {
                        let unknown = s.names[i].clone();
                        let step = Step::Sign {
                            equation,
                            row,
                            unknown,
                        };
                        self.apply(step, left)?;
                        continue 'next;
                    }
                }
            }
            break;
        }
        Ok(())
    }

    /// The power of a row that can be compared with products of the others.
    /// An average of the exponents in the row has to be a sum of exponents
    /// that the other rows gain, as (1,1) for x*y >= 16. The weights of these
    /// rows, times the power, are whole numbers.
    fn balance(&self, row: usize, left: &mut usize) -> Result<Option<u32>> {
        let (s, signs) = (&self.s, self.s.signs());
        let live = s.live();
        let line = |m: Monomial, n: Monomial| -> Vec<Q> {
            let one =
                |i: &usize| Q::from_integer((i64::from(m.get(*i)) - i64::from(n.get(*i))).into());
            live.iter().map(one).collect()
        };
        // Terms that count as positive, and as negative.
        let split = |p: &Poly| -> [Vec<Monomial>; 2] {
            let minus = |(m, c): &(&Monomial, &Q)| {
                let odd = m.powers().filter(|x| x.1 % 2 == 1);
                let flips = odd.filter(|x| signs[x.0].is_some_and(|s| s.0)).count();
                c.is_negative() != (flips % 2 == 1)
            };
            let (minus, plus): (Vec<_>, Vec<_>) = p.0.iter().partition(minus);
            [plus, minus].map(|v| v.into_iter().map(|t| *t.0).collect())
        };
        // The row that a gain belongs to, the exponents and the price. The
        // terms of the row itself come first, without a price.
        let mut columns: Vec<(Option<usize>, Vec<Q>, i64)> = vec![];
        let [plus, _] = split(&s.least[row]);
        for m in plus.into_iter().filter(|m| *m != Monomial::ONE) {
            columns.push((None, line(m, Monomial::ONE), 0));
        }
        let rows = s.least.iter().enumerate().filter(|x| x.0 != row);
        let rows = rows.map(|(_, p)| (p, false));
        for (k, (p, equal)) in rows.chain(s.equal.iter().map(|p| (p, true))).enumerate() {
            let [plus, minus] = split(p);
            if columns.len() + 2 * plus.len() * minus.len() > COLUMNS {
                return Ok(None);
            }
            // A bound of one unknown is used only where nothing else serves.
            let price = if p.degree() == 1 && p.0.len() <= 2 {
                1000
            } else {
                1
            };
            for (m, n) in plus.iter().flat_map(|m| minus.iter().map(move |n| (m, n))) {
                columns.push((Some(k), line(*n, *m), price));
                if equal {
                    columns.push((Some(k), line(*m, *n), price));
                }
            }
        }
        let mut lines = vec![];
        for i in 0..live.len() {
            let own = columns.iter().map(|c| c.1[i].clone());
            lines.push(own.chain([Q::zero()]).collect());
        }
        let whole = |n: i64| Q::from_integer(n.into());
        let own = columns.iter().map(|c| whole(c.0.is_none().into()));
        lines.push(own.chain([Q::one()]).collect());
        let cost = columns.iter().map(|c| whole(c.2)).chain([Q::zero()]);
        let Some([x, _]) = cheapest(lines, cost.collect(), left)? else {
            return Ok(None);
        };
        let mut totals = BTreeMap::<usize, Q>::new();
        for (c, x) in columns.iter().zip(x) {
            if let Some(k) = c.0 {
                *totals.entry(k).or_insert_with(Q::zero) += x;
            }
        }
        let common = totals.values().fold(Int::one(), |a, v| a.lcm(v.denom()));
        let fits = |k: &u32| *k > 1 && k * s.least[row].degree() <= TOP;
        Ok(common.to_u32().filter(|k| *k <= TOP).filter(fits))
    }
}

impl Climb<'_> {
    /// Look at a power of the distance from a first bound.
    pub fn rise(&mut self, stage: &Stage, left: &mut usize) -> Result<Option<Found>> {
        if stage.squared.is_some() {
            return Ok(None);
        }
        let mut next = stage.clone();
        next.sign(left)?;
        let finder = Finder::plain(&next.s);
        let samples = finder.samples(&mut self.dice, left)?;
        let samples = finder.lower(samples, left)?;
        if let Some(step) = self.ground(&next, &samples, left)? {
            next.apply(step, left)?;
            let row = next.s.least.len() - 1;
            let step = match next.balance(row, left)? {
                Some(power) if power > 2 => Step::Power { row, power },
                _ => Step::Square { row },
            };
            next.apply(step, left)?;
        }
        if next.steps.len() == stage.steps.len() {
            return Ok(None);
        }
        let live = vec![next.s.live()];
        self.run(&next, live, samples, vec![], left)
    }

    /// The bound that the smallest program proves, as a row.
    fn ground(
        &mut self,
        stage: &Stage,
        samples: &[Vec<f64>],
        left: &mut usize,
    ) -> Result<Option<Step>> {
        let (_, size, _) = layout(samples, stage.s.names.len(), &[]);
        let live = vec![stage.s.live()];
        let v = View::shifted(stage.clone(), live, vec![], size.clone(), left)?;
        // The step has no place for a common multiplier.
        for reach in v.reaches().into_iter().take(4).filter(|r| r.power == 0) {
            let mut ideal = v.ideal(reach.degree, left)?;
            let Some(r) = v.relax(reach, &mut ideal, left)? else {
                continue;
            };
            let Some(n) = r.numeric(&size, left)?.filter(|n| n.converged) else {
                continue;
            };
            // A better bound from before stays, but it may need other steps.
            let best = self.below.take();
            let done = self.below(&v, reach, &ideal, &r, &n, &n.typical(&size), left);
            let found = self.below.clone();
            let value = |b: &Option<(Q, Squares)>| b.as_ref().map(|b| b.0.clone());
            if value(&best) > value(&found) {
                self.below = best;
            }
            done?;
            if let Some((value, proof)) = found {
                let used = |b: &SquareBlock| b.gram.iter().flatten().any(|c| c != "0");
                return Ok(Some(Step::Floor {
                    value: value.to_string(),
                    squares: proof.squares.into_iter().filter(used).collect(),
                    equations: proof.equations,
                }));
            }
        }
        Ok(None)
    }
}

impl Finder {
    /// Points where the objective is low, from the lowest of these. Where the
    /// rows leave an end open, the others lie far away and show no scale.
    fn lower(&self, mut all: Vec<Vec<f64>>, left: &mut usize) -> Result<Vec<Vec<f64>>> {
        all.sort_by(|a, b| self.value(a).total_cmp(&self.value(b)));
        all.truncate(LOW);
        for x in &mut all {
            let mut part = 0.75;
            for _ in 0..DOWN {
                if part < 0.05 {
                    break;
                }
                let (now, by) = (self.value(x), part * self.value(x).abs().max(1e-3));
                match self.approach(x.clone(), now - by, None, left)? {
                    Some(y) if self.value(&y) < now - by / 2.0 => *x = y,
                    _ => part /= 4.0,
                }
            }
        }
        Ok(all)
    }
}
