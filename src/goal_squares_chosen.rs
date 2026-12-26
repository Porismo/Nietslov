//! Elements that count only when they are chosen. A yes/no unknown, with
//! b = b^2, marks each element, the rows do not change when alike elements
//! change places, and the objective adds a weight for each chosen element.
//! The best value then takes the best weights of as many elements as can be
//! chosen together. Placed points show that many. For one more, all chosen,
//! the rows break on average by a margin: with a slack on each pair the
//! least slack is positive, and without the slack the identity says that a
//! negative number is a sum of squares and tables.
use super::{
    crowd::{Crowd, Kind},
    number::Field,
    place::{Placed, Seeker},
    point::{Dice, Finder},
    polynomial::{simplest, Monomial, Poly},
    scalar::Rationals,
    steps::Stage,
    typical::TOP,
    view::layout,
    wide::Wide,
    Squares, Statement,
};
use crate::{goal::PointTable, Rational as Q, Result};
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet, HashMap},
};

/// How many elements a bound chooses at most.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Choose {
    pub count: usize,
    /// One more chosen element breaks the rows on average by this much.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub margin: Option<String>,
}

/// The weights of a question about chosen elements.
pub(super) struct Choice {
    /// The marks of the first and of the second element of a typical pair.
    own: [usize; 2],
    constant: Q,
    /// By place in the kind: the weight and the mark in the whole question.
    weights: Vec<Q>,
    marks: Vec<usize>,
}

/// A best value with its example and proof.
pub(super) struct Picked {
    pub value: Q,
    pub example: BTreeMap<String, String>,
    pub points: Vec<PointTable>,
    pub proof: Squares,
}

/// What a search for chosen points found.
enum Placing {
    Found(Field, Vec<Vec<Poly>>),
    /// The rows seem to break for this many points.
    Broken,
    Lost,
}

#[derive(Clone, Copy, PartialEq)]
enum Slack {
    Without,
    /// One number for all pairs: the search for points uses it.
    Shared,
    /// One for each pair, at least zero: its average is the margin.
    Each,
}

/// The unknown x of an equation x^2 = x.
fn mark(p: &Wide) -> Option<usize> {
    let q = p.primitive(true);
    let [(a, c), (b, d)] = &q.0.iter().collect::<Vec<_>>()[..] else {
        return None;
    };
    match (&a[..], &b[..]) {
        ([(x, 1)], [(y, 2)]) if x == y && *c == &-*d => Some(*x),
        _ => None,
    }
}

/// The same in a typical pair.
fn marked(p: &Poly, x: usize) -> bool {
    let (one, two) = (Monomial::power(x, 1), Monomial::power(x, 2));
    p.0.len() == 2 && !p.get(one).is_zero() && p.get(one) == -p.get(two)
}

/// A question whose objective counts chosen elements, read as if every
/// element counted alike.
pub(super) fn read(s: Statement<Wide>, left: &mut usize) -> Result<Option<(Crowd, Choice)>> {
    let marks: BTreeSet<usize> = s.equal.iter().filter_map(mark).collect();
    if marks.is_empty() {
        return Ok(None);
    }
    let mut constant = Q::zero();
    let mut weight: HashMap<usize, Q> = HashMap::new();
    for (m, c) in &s.objective.0 {
        match m[..] {
            [] => constant = c.clone(),
            [(x, 1)] if marks.contains(&x) => {
                weight.insert(x, c.clone());
            }
            _ => return Ok(None),
        }
    }
    let mut even = s;
    even.objective = Wide::default();
    for x in &marks {
        even.objective.add(vec![(*x, 1)], Q::one());
    }
    let Some(crowd) = Crowd::read(even, left)? else {
        return Ok(None);
    };
    let ([kind], Some(w)) = (&crowd.kinds[..], &crowd.whole) else {
        return Ok(None);
    };
    let ([a], [b]) = (&kind.own[0][..], &kind.own[1][..]) else {
        return Ok(None);
    };
    let typical = |x: usize| crowd.s.equal.iter().any(|p| marked(p, x));
    if !typical(*a) || !typical(*b) || kind.size != marks.len() {
        return Ok(None);
    }
    let mut by_place = vec![None; kind.size];
    for (i, (k, at)) in w.place.iter().enumerate() {
        match w.numbers[i][..] {
            [x] if *k == 0 && marks.contains(&x) => by_place[*at] = Some(x),
            _ => return Ok(None),
        }
    }
    let Some(marks) = by_place.into_iter().collect::<Option<Vec<usize>>>() else {
        return Ok(None);
    };
    let weights = marks
        .iter()
        .map(|x| weight.get(x).cloned().unwrap_or_default())
        .collect();
    let choice = Choice {
        own: [*a, *b],
        constant,
        weights,
        marks,
    };
    Ok(Some((crowd, choice)))
}

impl Choice {
    /// Places whose choice lowers the objective, the best first.
    fn gains(&self) -> Vec<usize> {
        let mut out: Vec<usize> = (0..self.weights.len())
            .filter(|i| self.weights[*i].is_negative())
            .collect();
        out.sort_by(|a, b| self.weights[*a].cmp(&self.weights[*b]).then(a.cmp(b)));
        out
    }

    /// The constant and the best weights of `count` elements.
    fn bound(&self, count: usize) -> Q {
        let gains = self.gains();
        let best = gains.iter().take(count).map(|i| &self.weights[*i]);
        best.fold(self.constant.clone(), |s, w| s + w)
    }

    /// `size` elements, all chosen, without rows over all elements. A slack
    /// eases the rows that held marks, and the objective is the slack.
    fn crowd(&self, c: &Crowd, size: usize, slack: Slack) -> Result<Crowd> {
        let one = |p: &Poly| {
            let mut out = Poly::default();
            for (m, q) in &p.0 {
                let m = self
                    .own
                    .iter()
                    .fold(*m, |m, x| m.over(Monomial::power(*x, m.get(*x))));
                out.add(m, q.clone());
            }
            out
        };
        let mut s = c.s.clone();
        let eased: Vec<bool> = s
            .least
            .iter()
            .map(|p| self.own.iter().any(|x| p.uses(*x)))
            .collect();
        s.equal = s.equal.iter().map(one).filter(|p| !p.is_zero()).collect();
        s.least = s.least.iter().map(one).collect();
        s.apart = s.apart.iter().map(one).collect();
        s.objective = Poly::default();
        let mut globals = c.globals.clone();
        let mut dots = c.dots.clone();
        if slack != Slack::Without {
            let t = s.fresh()?;
            let i = s.names.len() - 1;
            for (p, e) in s.least.iter_mut().zip(&eased) {
                if *e {
                    p.combine(&t, &Q::one());
                }
            }
            s.objective = t.clone();
            if slack == Slack::Shared {
                globals.push(i);
            } else {
                let Some(pair) = dots.get_mut(&(0, 0)) else {
                    return Err(super::BAD.into());
                };
                pair.1.push(i);
                s.least.push(t);
                s.strict.push(false);
            }
        }
        let kind = Kind {
            size,
            own: [vec![], vec![]],
            norm: c.kinds[0].norm.clone(),
        };
        Ok(Crowd {
            dimension: c.dimension,
            kinds: vec![kind],
            s,
            globals,
            dots,
            means: vec![],
            whole: None,
        })
    }

    /// Exact dot products of `size` chosen points.
    fn place(&self, c: &Crowd, size: usize, left: &mut usize) -> Result<Placing> {
        let length = c.kinds[0].norm[0].clone().unwrap_or_default();
        if size == 1 {
            return Ok(Placing::Found(Field::default(), vec![vec![length]]));
        }
        let sub = self.crowd(c, size, Slack::Shared)?;
        let (Some((_, radius)), Some(mut seeker)) = (sub.sphere(), Seeker::new(&sub, false)) else {
            return Ok(Placing::Lost);
        };
        let room = 1e-6 * radius;
        let mut placed = None;
        // Points with room to spare may as well have rational directions.
        if seeker.until(-room, left)? {
            for bits in [6, 10, 16, 24, 32] {
                let near = seeker.rounded(bits, left)?;
                let fine = |(p, v): &(Placed, Poly)| p.field.sign(v) != Some(Ordering::Greater);
                placed = near.filter(fine).map(|p| p.0);
                if placed.is_some() {
                    break;
                }
            }
        }
        // Others are read as they are.
        if placed.is_none() && seeker.low() <= room {
            placed = seeker.best(None, left, &mut |p, left| sub.fits(p, left))?;
        }
        let Some(p) = placed else {
            let broken = seeker.low() > room;
            return Ok(if broken {
                Placing::Broken
            } else {
                Placing::Lost
            });
        };
        let slack = sub.average_of(&p.field, &p.points, left)?;
        if p.field.sign(&slack) == Some(Ordering::Greater) {
            return Ok(Placing::Broken);
        }
        let dot = sub.dots[&(0, 0)].0.unwrap_or(0);
        let entry = |i: usize, j: usize| {
            if i == j {
                return length.clone();
            }
            let (i, j) = (i.min(j), i.max(j));
            p.points[p.pairs[j * (j - 1) / 2 + i]].0[dot].clone()
        };
        let table = (0..size)
            .map(|i| (0..size).map(|j| entry(i, j)).collect())
            .collect();
        Ok(Placing::Found(p.field, table))
    }

    /// A proof that `size` elements are never all chosen.
    fn margin(&self, c: &Crowd, size: usize, left: &mut usize) -> Result<Option<(Q, Squares)>> {
        let eased = self.crowd(c, size, Slack::Each)?;
        let plain = self.crowd(c, size, Slack::Without)?;
        let mut dice = Dice::new(1);
        let samples = Finder::plain(&eased.s).samples(&mut dice, left)?;
        let (_, plain_size, _) = layout(&samples, eased.s.names.len(), &[]);
        let t = eased.s.names.len() - 1;
        for degree in 2..=TOP {
            for level in 1..=2 {
                let Some(r) = eased.relax(degree, level, &[], left)? else {
                    continue;
                };
                let mut size = plain_size.clone();
                let Some(mut n) = r.numeric(&size, left)? else {
                    continue;
                };
                let better = n.typical(&size);
                if better
                    .iter()
                    .zip(&size)
                    .any(|(a, b)| !(0.4..2.5).contains(&(a / b)))
                {
                    if let Some(m) = r.numeric(&better, left)? {
                        if m.converged || !n.converged {
                            (n, size) = (m, better);
                        }
                    }
                }
                let room = n.bound > 1e-6;
                if !n.converged || !room {
                    continue;
                }
                // Rounding keeps the directions where the numbers vanish, so
                // only the bound itself can round.
                let near = 1e-7 * n.bound.max(1.0);
                let Some(v) = simplest(n.bound - near, n.bound + near) else {
                    continue;
                };
                let Some(found) = r.exact(&Rationals, &v, &n, &size, false, left)? else {
                    continue;
                };
                let stage = Stage::new(eased.s.clone(), Field::default());
                let value = Poly::constant(v.clone());
                let Some(proof) = eased.write(&stage, &value, found, degree, left)? else {
                    continue;
                };
                let proof = without(proof, &eased.s.names, t, eased.s.least.len() - 1)?;
                if plain.replays(Field::default(), &value, &proof, left)? {
                    return Ok(Some((v, proof)));
                }
            }
        }
        Ok(None)
    }

    /// The best value: the best weights of as many elements as can be chosen
    /// together, with chosen points and the others on top of the first.
    /// Among equal weights, the elements that `pins` fix at one come first
    /// and those fixed at zero last.
    pub fn best(
        &self,
        c: &Crowd,
        pins: &[(String, Q)],
        left: &mut usize,
    ) -> Result<Option<Picked>> {
        let Some(w) = &c.whole else { return Ok(None) };
        if !plain(c) {
            return Ok(None);
        }
        let gains = self.gains();
        let top = gains.len().min(limit(c, self.own[0]).unwrap_or(usize::MAX));
        // Points with room to spare need not be exact, only the most. As
        // many as may be chosen can lie so tightly that a search finds them
        // only all together, and fewer are among them, so they come first,
        // with half of the work that is left.
        let mut found = (Field::default(), vec![]);
        let (mut count, mut most) = (0, 0);
        let mut last = None;
        if top > 1 {
            match super::lend(left, 2, |left| self.place(c, top, left)) {
                Ok(Placing::Found(field, table)) => {
                    (found, count, most) = ((field, table), top, top);
                }
                Ok(other) => last = Some(other),
                Err(e) if e == super::SPENT => {}
                Err(e) => return Err(e),
            }
        }
        while most < top {
            let again = if most + 1 == top { last.take() } else { None };
            let placing = match again {
                Some(p) => p,
                None => self.place(c, most + 1, left)?,
            };
            match placing {
                Placing::Found(field, table) => (found, count) = ((field, table), most + 1),
                Placing::Broken => break,
                Placing::Lost => {}
            }
            most += 1;
        }
        if count < most {
            return Ok(None);
        }
        let mut proof = Squares::default();
        let mut margin = None;
        if count < top {
            let Some((v, p)) = self.margin(c, count + 1, left)? else {
                return Ok(None);
            };
            (margin, proof) = (Some(v.to_string()), p);
        }
        let (field, table) = found;
        let n = self.weights.len();
        let fixed = |i: &usize| {
            let at = pins
                .iter()
                .find(|(name, _)| *name == w.s.names[self.marks[*i]]);
            at.map_or(1, |(_, v)| if v.is_one() { 0 } else { 2 })
        };
        let mut gains = gains;
        gains.sort_by(|a, b| {
            let weight = self.weights[*a].cmp(&self.weights[*b]);
            weight.then(fixed(a).cmp(&fixed(b))).then(a.cmp(b))
        });
        let mut slot = vec![0; n];
        let mut chosen = vec![false; n];
        for (k, i) in gains.iter().take(count).enumerate() {
            (slot[*i], chosen[*i]) = (k, true);
        }
        let length = c.kinds[0].norm[0].clone().unwrap_or_default();
        let entry = |i: usize, j: usize| {
            let (a, b) = (w.place[i].1, w.place[j].1);
            match (a == b, table.get(slot[a]).and_then(|r| r.get(slot[b]))) {
                (false, Some(v)) if count > 0 => field.write(v),
                _ => field.write(&length),
            }
        };
        let Some(p) = &w.points else { return Ok(None) };
        let points = vec![PointTable {
            coordinates: (0..c.dimension)
                .map(|k| p.0.iter().map(|p| w.s.names[p[k]].clone()).collect())
                .collect(),
            products: (0..n)
                .map(|i| (0..n).map(|j| entry(i, j)).collect())
                .collect(),
        }];
        let example: BTreeMap<String, String> = (self.marks.iter().zip(&chosen))
            .map(|(x, b)| (w.s.names[*x].clone(), u8::from(*b).to_string()))
            .collect();
        let mut check = Field::default();
        if c.attains(&mut check, &example, &[], &points, left)?
            .is_none()
        {
            return Ok(None);
        }
        let averages = proof.averages.get_or_insert_with(Default::default);
        averages.chosen = Some(Choose { count, margin });
        Ok(Some(Picked {
            value: self.bound(count),
            example,
            points,
            proof,
        }))
    }

    /// Whether a recorded bound with its example holds: `value` as the
    /// statement minimizes.
    #[allow(clippy::too_many_arguments)]
    pub fn check(
        &self,
        c: &Crowd,
        value: &Q,
        example: &BTreeMap<String, String>,
        hidden: &[String],
        points: &[PointTable],
        proof: &Squares,
        left: &mut usize,
    ) -> Result<bool> {
        let (Some(w), Some(a)) = (&c.whole, &proof.averages) else {
            return Ok(false);
        };
        let Some(choose) = &a.chosen else {
            return Ok(false);
        };
        if !plain(c) || !hidden.is_empty() {
            return Ok(false);
        }
        let mut field = Field::default();
        if c.attains(&mut field, example, hidden, points, left)?
            .is_none()
        {
            return Ok(false);
        }
        // The example's value: its marks are zero or one.
        let mut got = self.constant.clone();
        for (x, weight) in self.marks.iter().zip(&self.weights) {
            let Some(b) = example.get(&w.s.names[*x]) else {
                return Ok(false);
            };
            match b.as_str() {
                "0" => {}
                "1" => got += weight,
                _ => return Ok(false),
            }
        }
        let gains = self.gains().len();
        if got != *value || self.bound(choose.count) != *value || choose.count > gains {
            return Ok(false);
        }
        let given = limit(c, self.own[0]).is_some_and(|l| l <= choose.count);
        if choose.count == gains || given {
            let averages = Some(super::Averages {
                chosen: a.chosen.clone(),
                ..Default::default()
            });
            let bare = Squares {
                averages,
                ..Default::default()
            };
            return Ok(choose.margin.is_none() && *proof == bare);
        }
        // One element alone has no pair whose rows could break.
        let Some(margin) = choose.margin.as_ref().filter(|_| choose.count > 0) else {
            return Ok(false);
        };
        let v = Field::default().read(margin)?;
        if !super::rational(&v).is_some_and(|v| v.is_positive()) {
            return Ok(false);
        }
        let plain = self.crowd(c, choose.count + 1, Slack::Without)?;
        plain.replays(Field::default(), &v, proof, left)
    }
}

/// Whether the elements have only their points and marks: no numbers that
/// all share or that stand for pairs, and nothing hidden.
fn plain(c: &Crowd) -> bool {
    let Some(w) = &c.whole else { return false };
    let hidden = w.s.names.iter().any(|n| n.starts_with('~'));
    c.globals.is_empty() && w.shared.is_empty() && !hidden && w.points.is_some()
}

/// The most elements whose mark can be one, as a row over all elements
/// says: a number plus a negative multiple of the sum of the marks.
fn limit(c: &Crowd, x: usize) -> Option<usize> {
    let one = Monomial::power(x, 1);
    let most = |m: &super::crowd::Mean| {
        let ([single], true) = (&m.single[..], m.double.is_empty()) else {
            return None;
        };
        let a = single.get(one);
        if single.0.len() != 1 || !(a.is_negative() || m.equal && !a.is_zero()) {
            return None;
        }
        let k = super::rational(&m.constant)? / -a;
        usize::try_from(k.floor().to_integer()).ok()
    };
    c.means.iter().filter_map(most).min()
}

/// The same proof with the slack set to zero. Squares on the row of the
/// slack itself vanish.
fn without(mut proof: Squares, names: &[String], t: usize, row: usize) -> Result<Squares> {
    let zero = |text: &String| -> Result<String> {
        let p = Poly::read(text, names)?;
        let mut out = Poly::default();
        for (m, c) in &p.0 {
            if m.get(t) == 0 {
                out.add(*m, c.clone());
            }
        }
        Ok(out.write(names))
    };
    proof.squares.retain(|b| !b.rows.contains(&row));
    for b in &mut proof.squares {
        b.basis = b.basis.iter().map(zero).collect::<Result<_>>()?;
    }
    for (_, p) in &mut proof.equations {
        *p = zero(p)?;
    }
    if let Some(a) = &mut proof.averages {
        for t in &mut a.tables {
            for line in &mut t.basis {
                for (_, p) in line.iter_mut() {
                    *p = zero(p)?;
                }
            }
        }
        for (_, _, p) in &mut a.rows {
            *p = zero(p)?;
        }
    }
    Ok(proof)
}
