//! Alike unknowns with a fixed sum are best at their ends or with one common
//! value, by the theorem in `lean/Levels.lean`.
use super::{
    common, found, measure, refused, tree, Monomial, Part, Poly, Question, Row, Tree, Zeros, BAD,
};
use crate::{
    goal::squares::{levels::Sums, sign, spend},
    Int, Rational as Q, Result,
};
use num_traits::{One, Zero};
use std::collections::BTreeMap;

pub(super) const CHECKER: &str = include_str!("../lean/Levels.lean");

/// More terms than this would only keep Lean busy.
const TERMS: u64 = 1 << 13;

pub(super) fn bound(question: &Question, sums: &Sums, left: &mut usize) -> Result<Part> {
    // In these units all numbers are whole.
    let unit = Q::from_integer(common(sums.ends.iter().chain([&sums.sum])));
    let mut by = Q::one();
    let mut parts = vec![];
    for c in &sums.parts {
        parts.push(c / &by);
        by *= &unit;
    }
    let best = super::rational(&question.worth).ok_or(BAD)? * sign(question.task);
    let scale = Q::from_integer(common(parts.iter().chain([&best])));
    let whole = |q: &Q, by: &Q| (q * by).to_integer();
    let few = Few {
        unknowns: (sums.unknowns.iter())
            .map(|p| tree(&p.scaled(&unit), 0))
            .collect(),
        ends: [&sums.ends[0], &sums.ends[1]].map(|q| whole(q, &unit)),
        sum: whole(&sums.sum, &unit),
        parts: parts.iter().map(|c| whole(c, &scale)).collect(),
        best: whole(&best, &scale),
    };
    if !few.fits(left)? {
        return Err(refused("a bound for alike unknowns with further rows"));
    }

    let known = question.known(0, left)?.known;
    let point = known.point();
    let solved = Solved::new(&known.zero);
    let plain: Vec<Poly> = (0..question.names.len()).map(Poly::unknown).collect();
    let mut value = |t: &Tree| super::value(t, &plain, left);
    let (sum, gap) = (few.whole(), few.gap()?);
    let [least, most] = question.sides();
    let mut rest = value(most)?.minus(&value(least)?);
    rest.combine(&value(&gap)?, &-scale.recip());
    let (whole, rest) = (value(&sum)?, solved.multiples(rest, left)?);
    let whole = solved.multiples(whole, left)?;
    let (by, degree) = measure(&sum, &[]);
    let whole = known.show("few.whole", (&by.into(), degree), &[], &whole, true)?;
    let mut line = format!("    have near := few.least {point} (by decide +kernel) {whole}");
    for upper in [false, true] {
        let mut all = "no_rows".to_string();
        for x in few.unknowns.iter().rev() {
            let end = Tree::Number(few.ends[usize::from(upper)].clone());
            let own = if upper { (&end, x) } else { (x, &end) };
            let shown = question.not_below(&Tree::both('-', own.0, own.1), left)?;
            let shown = shown.ok_or_else(|| refused("a range of another form"))?;
            all = format!("(row {shown} {all})");
        }
        line += &format!(" {all}");
    }
    let near = found("few.gap".into(), "near", measure(&gap, &[]));
    let last = question.last(vec![(near, scale.recip())], (&known, &rest))?;
    Ok(Part {
        data: few.data(),
        script: question.opening("h")? + &question.shown() + &line + "\n" + &last,
    })
}

/// The question as the theorem has it.
struct Few {
    unknowns: Vec<Tree>,
    ends: [Int; 2],
    sum: Int,
    parts: Vec<Int>,
    best: Int,
}

impl Few {
    fn data(&self) -> String {
        let unknowns: Vec<_> = self.unknowns.iter().map(Tree::data).collect();
        let parts: Vec<_> = self.parts.iter().map(Int::to_string).collect();
        format!(
            "def few : Nietslov.Levels.Few where
  unknowns := [{}]
  low := {}
  high := {}
  sum := {}
  parts := [{}]
  best := {}
",
            unknowns.join(", "),
            self.ends[0],
            self.ends[1],
            self.sum,
            parts.join(", "),
            self.best
        )
    }

    /// Whether no point with a unknowns at the lower end, b at the upper one
    /// and the same value for all others is better.
    fn fits(&self, left: &mut usize) -> Result<bool> {
        let n = self.unknowns.len();
        let take = |x: &Int, y: &Int, list: &mut Vec<Int>| {
            for j in 0..list.len() {
                list[j] *= y;
                if let Some(next) = list.get(j + 1) {
                    let more = x * next;
                    list[j] += more;
                }
            }
        };
        let [low, high] = &self.ends;
        let mut first = self.parts.clone();
        for a in 0..=n {
            let mut own = first.clone();
            for b in 0..=n - a {
                spend(left, n * n)?;
                let k = n - a - b;
                let value = &self.sum - low * a - high * b;
                if low * k <= value && value <= high * k {
                    let mut all = own.clone();
                    (0..k).for_each(|_| take(&value, &k.into(), &mut all));
                    if &self.best * Int::from(k).pow(k as u32) > all[0] {
                        return Ok(false);
                    }
                }
                take(high, &Int::one(), &mut own);
            }
            take(low, &Int::one(), &mut first);
        }
        Ok(true)
    }

    fn whole(&self) -> Tree {
        let zero = Tree::Number(Int::zero());
        let sum = |all: Tree, x: &Tree| Tree::both('+', x, &all);
        let sum = self.unknowns.iter().rev().fold(zero, sum);
        Tree::both('-', &sum, &Tree::Number(self.sum.clone()))
    }

    fn gap(&self) -> Result<Tree> {
        // A tree without zeros, and how many terms it has.
        let parts = self.parts.iter().map(|c| {
            let there = !c.is_zero();
            (there.then(|| Tree::Number(c.clone())), u64::from(there))
        });
        let mut parts: Vec<(Option<Tree>, u64)> = parts.collect();
        for x in &self.unknowns {
            for j in 1..parts.len() {
                let (last, next) = parts.split_at_mut(j);
                let ((own, count), (more, others)) = (&mut last[j - 1], &next[0]);
                let Some(more) = more else { continue };
                let more = Tree::both('*', x, more);
                *own = Some(match own {
                    Some(own) => Tree::both('+', own, &more),
                    None => more,
                });
                *count = count.saturating_add(*others);
            }
        }
        if parts[0].1 > TERMS {
            return Err(refused("a bound for so many alike unknowns"));
        }
        let own = parts.swap_remove(0).0;
        let own = own.unwrap_or_else(|| Tree::Number(Int::zero()));
        Ok(Tree::both('-', &own, &Tree::Number(self.best.clone())))
    }
}

/// An equation of degree one with one times this unknown, as a sum of
/// multiples of the given equations. Later ones do not have the unknown.
struct Line {
    unknown: usize,
    poly: Poly,
    from: BTreeMap<usize, Q>,
}

struct Solved(Vec<Line>);

impl Solved {
    fn new(equations: &[Option<Row>]) -> Self {
        let mut out: Vec<Line> = vec![];
        for (k, row) in equations.iter().enumerate() {
            let Some(row) = row.as_ref().filter(|r| r.poly.degree() == 1) else {
                continue;
            };
            let (mut poly, mut from) = (row.poly.clone(), BTreeMap::from([(k, Q::one())]));
            for line in &out {
                let c = -poly.get(Monomial::power(line.unknown, 1));
                poly.combine(&line.poly, &c);
                for (j, d) in &line.from {
                    *from.entry(*j).or_default() += d * &c;
                }
            }
            let Some((m, c)) = poly.0.iter().find(|t| t.0.degree() == 1) else {
                continue;
            };
            let (unknown, c) = (m.powers().next().map_or(0, |x| x.0), c.recip());
            from.values_mut().for_each(|d| *d *= &c);
            out.push(Line {
                unknown,
                poly: poly.scaled(&c),
                from,
            });
        }
        Self(out)
    }

    /// The multiples of the given equations with this sum.
    fn multiples(&self, mut p: Poly, left: &mut usize) -> Result<Vec<Zeros>> {
        let mut out: BTreeMap<usize, Poly> = BTreeMap::new();
        for line in &self.0 {
            let (i, mut by) = (line.unknown, Poly::default());
            while let Some(k) = p.0.keys().map(|m| m.get(i)).max().filter(|k| *k > 0) {
                let mut own = Poly::default();
                for (m, c) in p.0.iter().filter(|t| t.0.get(i) == k) {
                    own.add(m.over(Monomial::power(i, 1)), c.clone());
                }
                p = p.minus(&own.product(&line.poly, left)?);
                by.combine(&own, &Q::one());
            }
            for (j, c) in &line.from {
                out.entry(*j).or_default().combine(&by, c);
            }
        }
        if !p.is_zero() {
            return Err(BAD.into());
        }
        let all = out.into_iter().filter(|x| !x.1.is_zero());
        Ok(all.map(|(j, by)| Zeros { by, rows: vec![j] }).collect())
    }
}
