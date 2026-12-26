//! Objectives of degree one in each unknown that stay the same when unknowns
//! of a group swap places. In two unknowns of a group with x + y held, such an
//! objective is a + c * x * y. Moving the two together or apart is then never
//! worse, so some best point has every unknown of a group at the lower end, at
//! the upper end, or equal to the others in between. The few points of this
//! form are compared exactly.
use super::{
    polynomial::{Ring, Term},
    spend,
    wide::Wide,
    Statement,
};
use crate::{Rational as Q, Result};
use num_traits::{One, Signed, Zero};

/// The most points that are compared.
const POINTS: usize = 1 << 14;

struct Group {
    unknowns: Vec<usize>,
    low: Option<Q>,
    high: Option<Q>,
    sum: Option<Q>,
}

pub(super) struct Exchange {
    size: usize,
    objective: Wide,
    groups: Vec<Group>,
    /// Unknown y is a + b * x, as (y, a, x, b). Later ones are used first.
    written: Vec<(usize, Q, usize, Q)>,
}

/// The constant and the factors of a polynomial of degree one.
fn line(p: &Wide) -> Option<(Q, Vec<(usize, Q)>)> {
    let (mut constant, mut terms) = (Q::zero(), vec![]);
    for (m, c) in &p.0 {
        match m[..] {
            [] => constant = c.clone(),
            [(i, 1)] => terms.push((i, c.clone())),
            _ => return None,
        }
    }
    Some((constant, terms))
}

/// The polynomial a + b * x.
fn straight(a: &Q, x: usize, b: &Q) -> Wide {
    let mut out = Wide::constant(a.clone());
    out.add(vec![(x, 1)], b.clone());
    out
}

/// Write `by` for unknown y.
fn replace(p: &Wide, y: usize, by: &Wide, left: &mut usize) -> Result<Wide> {
    let mut out = Wide::default();
    for (m, c) in &p.0 {
        let k = m.iter().find(|x| x.0 == y).map_or(0, |x| x.1);
        let rest: Term = m.iter().copied().filter(|x| x.0 != y).collect();
        let mut own = Wide::default();
        own.add(rest, c.clone());
        for _ in 0..k {
            own = own.product(by, left)?;
        }
        out.combine(&own, &Q::one());
    }
    Ok(out)
}

fn alike(p: &Wide, a: usize, b: usize) -> bool {
    let swap = |i| if i == a { b } else if i == b { a } else { i };
    p.renamed(swap) == *p
}

impl Exchange {
    pub fn read(mut s: Statement<Wide>, left: &mut usize) -> Result<Option<Self>> {
        if !s.apart.is_empty() {
            return Ok(None);
        }
        let size = s.names.len();
        let mut out = Self { size, objective: std::mem::take(&mut s.objective), groups: vec![], written: vec![] };
        let mut open = vec![true; size];
        // Two unknowns that share an equation of degree one count as one.
        while let Some((at, (c, terms))) = (s.equal.iter().enumerate())
            .find_map(|(i, p)| line(p).filter(|l| l.1.len() == 2).map(|l| (i, l)))
        {
            s.equal.swap_remove(at);
            let ((x, a), (y, b)) = (&terms[0], &terms[1]);
            let (start, slope) = (-c / b, -a / b);
            for p in s.equal.iter_mut().chain(&mut s.least) {
                spend(left, p.0.len())?;
                *p = replace(p, *y, &straight(&start, *x, &slope), left)?;
            }
            open[*y] = false;
            out.write(*y, start, *x, slope, left)?;
        }
        let mut ends: Vec<[Option<Q>; 2]> = vec![[None, None]; size];
        for p in &s.least {
            let Some((c, terms)) = line(p) else {
                return Ok(None);
            };
            match &terms[..] {
                [] if !c.is_negative() => {}
                [(i, a)] => {
                    let (end, side) = (-c / a, usize::from(a.is_negative()));
                    let tighter = |old: &Q| if side == 0 { end > *old } else { end < *old };
                    if ends[*i][side].as_ref().is_none_or(tighter) {
                        ends[*i][side] = Some(end);
                    }
                }
                _ => return Ok(None),
            }
        }
        let mut rows: Vec<Wide> = vec![];
        for p in s.equal.iter().filter(|p| !p.0.is_empty()).map(|p| p.primitive(true)) {
            if !rows.contains(&p) {
                rows.push(p);
            }
        }
        for p in rows {
            let Some((c, terms)) = line(&p) else {
                return Ok(None);
            };
            if terms.is_empty() || terms.iter().any(|x| !std::mem::take(&mut open[x.0])) || !out.tied(-c, terms, &ends, left)? {
                return Ok(None);
            }
        }
        for i in (0..size).filter(|&i| open[i]) {
            // One range is as good as another, so all go from zero to one.
            let [Some(low), Some(high)] = &ends[i] else {
                return Ok(None);
            };
            out.write(i, low.clone(), i, high - low, left)?;
            out.free(i, left)?;
        }
        let straight = out.objective.0.keys().flatten().all(|x| x.1 == 1);
        Ok(straight.then_some(out))
    }

    /// Write a + b * x for unknown y from now on.
    fn write(&mut self, y: usize, a: Q, x: usize, b: Q, left: &mut usize) -> Result<()> {
        spend(left, self.objective.0.len())?;
        self.objective = replace(&self.objective, y, &straight(&a, x, &b), left)?;
        self.written.push((y, a, x, b));
        Ok(())
    }

    /// Unknowns with a fixed weighted sum. Their weights and ranges are made
    /// equal. False if the unknowns are not alike then.
    fn tied(&mut self, mut sum: Q, terms: Vec<(usize, Q)>, ends: &[[Option<Q>; 2]], left: &mut usize) -> Result<bool> {
        let range = |(i, c): &(usize, Q)| {
            let mut own = ends[*i].clone().map(|e| e.map(|e| e * c));
            if c.is_negative() {
                own.reverse();
            }
            own
        };
        let ranges: Vec<[Option<Q>; 2]> = terms.iter().map(range).collect();
        // One closed end and the sum leave no way to infinity.
        let Some(side) = (0..2).find(|&k| ranges.iter().all(|r| r[k].is_some())) else {
            return Ok(false);
        };
        let mut found: Option<[Option<Q>; 2]> = None;
        for ((i, c), r) in terms.iter().zip(&ranges) {
            let start = r[side].clone().unwrap_or_default();
            let own = r.clone().map(|e| e.map(|e| e - &start));
            if found.get_or_insert_with(|| own.clone()) != &own {
                return Ok(false);
            }
            self.write(*i, &start / c, *i, c.recip(), left)?;
            sum -= start;
        }
        let [low, high] = found.unwrap_or_default();
        let unknowns: Vec<usize> = terms.into_iter().map(|x| x.0).collect();
        spend(left, 4 * self.objective.0.len() * unknowns.len())?;
        let same = unknowns.windows(2).all(|w| alike(&self.objective, w[0], w[1]));
        self.groups.push(Group { unknowns, low, high, sum: Some(sum) });
        Ok(same)
    }

    /// An unknown between zero and one. It joins a group that it can swap
    /// places with, if need be after it has turned round.
    fn free(&mut self, i: usize, left: &mut usize) -> Result<()> {
        let (zero, one) = (Q::zero(), Q::one());
        for turned in [false, true] {
            if turned {
                self.write(i, one.clone(), i, -one.clone(), left)?;
            }
            spend(left, 4 * self.objective.0.len() * self.groups.len())?;
            let near = |g: &&mut Group| g.sum.is_none() && alike(&self.objective, g.unknowns[0], i);
            if let Some(g) = self.groups.iter_mut().find(near) {
                g.unknowns.push(i);
                return Ok(());
            }
        }
        self.groups.push(Group { unknowns: vec![i], low: Some(zero), high: Some(one), sum: None });
        Ok(())
    }

    /// The least value and a point that has it. None without any point.
    pub fn best(&self, left: &mut usize) -> Result<Option<(Q, Vec<Q>)>> {
        let mut choices: Vec<Vec<Vec<Q>>> = vec![];
        for g in &self.groups {
            choices.push(g.points());
        }
        let count = choices.iter().try_fold(1usize, |n, c| n.checked_mul(c.len()));
        let Some(count) = count.filter(|n| *n <= POINTS) else {
            return Ok(None);
        };
        spend(left, count * (self.size + self.objective.0.len()))?;
        let mut best: Option<(Q, Vec<Q>)> = None;
        for k in 0..count {
            let (mut rest, mut x) = (k, vec![Q::zero(); self.size]);
            for (g, c) in self.groups.iter().zip(&choices) {
                let own = &c[rest % c.len()];
                rest /= c.len();
                g.unknowns.iter().zip(own).for_each(|(i, v)| x[*i] = v.clone());
            }
            let term = |(m, c): (&Term, &Q)| m.iter().fold(c.clone(), |p, (i, _)| p * &x[*i]);
            let value: Q = self.objective.0.iter().map(term).sum();
            if best.as_ref().is_none_or(|b| value < b.0) {
                best = Some((value, x));
            }
        }
        Ok(best.map(|(value, mut x)| {
            for (y, a, from, b) in self.written.iter().rev() {
                x[*y] = a + b * &x[*from];
            }
            (value, x)
        }))
    }
}

impl Group {
    fn points(&self) -> Vec<Vec<Q>> {
        let n = self.unknowns.len();
        let number = |k: usize| Q::from_integer(k.into());
        let mut out = vec![];
        let most = |end: &Option<Q>| if end.is_some() { n } else { 0 };
        for k in 0..=most(&self.low) {
            for m in 0..=most(&self.high).min(n - k) {
                let r = n - k - m;
                let low = self.low.iter().cycle().take(k).cloned();
                let high = self.high.iter().cycle().take(m).cloned();
                let mut x: Vec<Q> = low.chain(high).collect();
                match &self.sum {
                    None if r > 0 => continue,
                    None => {}
                    Some(sum) => {
                        let rest = sum - x.iter().sum::<Q>();
                        if r == 0 && !rest.is_zero() {
                            continue;
                        }
                        if r > 0 {
                            let v = rest / number(r);
                            if self.low.as_ref().is_some_and(|l| v < *l) || self.high.as_ref().is_some_and(|h| v > *h) {
                                continue;
                            }
                            x.resize(n, v);
                        }
                    }
                }
                out.push(x);
            }
        }
        out
    }
}
