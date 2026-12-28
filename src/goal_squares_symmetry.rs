//! Permutations of the unknowns that keep every row and the objective.
use super::{
    polynomial::{Monomial, Poly},
    spend, Statement,
};
use crate::{Rational as Q, Result};
use num_traits::{One, Signed};
use std::{
    collections::{hash_map::DefaultHasher, BTreeMap, HashSet},
    hash::{Hash, Hasher},
};

/// The image of every unknown.
pub(super) type Permutation = Vec<usize>;

pub(super) fn moved(m: Monomial, g: &[usize]) -> Monomial {
    let image = |n: Monomial, (i, k)| n.times(Monomial::power(g[i], k));
    m.powers().fold(Monomial::ONE, image)
}

pub(super) fn permuted(p: &Poly, g: &[usize]) -> Poly {
    Poly(p.0.iter().map(|(m, c)| (moved(*m, g), c.clone())).collect())
}

struct Rows {
    /// A kind and a polynomial with a leading coefficient of one or, where
    /// the sign matters, of either one or minus one.
    list: Vec<(u8, Poly)>,
    set: HashSet<(u8, Vec<(Monomial, Q)>)>,
    terms: usize,
}

fn normal(kind: u8, p: &Poly) -> Poly {
    match kind {
        0 | 3 => {
            let p = p.primitive();
            let down = p.0.values().next_back().is_some_and(Q::is_negative);
            p.scaled(&if down { -Q::one() } else { Q::one() })
        }
        1 | 2 => p.primitive(),
        _ => p.clone(),
    }
}

fn key(kind: u8, p: &Poly) -> (u8, Vec<(Monomial, Q)>) {
    (kind, p.0.iter().map(|(m, c)| (*m, c.clone())).collect())
}

impl Rows {
    fn new(s: &Statement) -> Self {
        let mut list = vec![];
        let least = s
            .least
            .iter()
            .zip(&s.strict)
            .map(|(p, s)| (1 + u8::from(*s), p));
        let all = (s.equal.iter().map(|p| (0, p))).chain(least);
        let all = all
            .chain(s.apart.iter().map(|p| (3, p)))
            .chain([(4, &s.objective)]);
        for (kind, p) in all.filter(|x| !x.1.is_zero()) {
            list.push((kind, normal(kind, p)));
        }
        Self {
            set: list.iter().map(|(k, p)| key(*k, p)).collect(),
            terms: list.iter().map(|x| x.1 .0.len()).sum(),
            list,
        }
    }

    fn keeps(&self, g: &[usize]) -> bool {
        let one = |(k, p): &(u8, Poly)| self.set.contains(&key(*k, &normal(*k, &permuted(p, g))));
        self.list.iter().all(one)
    }

    /// Whether two unknowns can change places. One term without its image
    /// already tells that they cannot.
    fn swaps(&self, i: usize, j: usize, n: usize, left: &mut usize) -> Result<bool> {
        let mut g: Permutation = (0..n).collect();
        g.swap(i, j);
        let (mut cost, mut same) = (0, true);
        for (_, p) in self.list.iter().filter(|x| x.0 == 4) {
            let mut terms = p.0.iter();
            same &= terms.all(|(m, c)| {
                cost += 1;
                p.0.get(&moved(*m, &g)) == Some(c)
            });
        }
        spend(left, cost + if same { self.terms } else { 0 })?;
        Ok(same && self.keeps(&g))
    }

    /// Refine a colouring until it is stable. Only equal colours can be
    /// exchanged by a permutation that keeps the colouring.
    fn refine(&self, mut colour: Vec<u64>, left: &mut usize) -> Result<Vec<u64>> {
        let hash = |x: &dyn Fn(&mut DefaultHasher)| {
            let mut h = DefaultHasher::new();
            x(&mut h);
            h.finish()
        };
        let count = |c: &[u64]| c.iter().collect::<HashSet<_>>().len();
        let mut parts = count(&colour);
        loop {
            spend(left, 4 * self.terms)?;
            let mut seen: Vec<Vec<u64>> = vec![vec![]; colour.len()];
            for (kind, p) in &self.list {
                // Signs of whole equations are free, so ignore them.
                let loose = matches!(kind, 0 | 3);
                let term = |(m, c): (&Monomial, &Q)| {
                    let mut own: Vec<_> = m.powers().map(|(i, k)| (colour[i], k)).collect();
                    own.sort_unstable();
                    let c = if loose { c.abs() } else { c.clone() };
                    hash(&|h| (&own, &c).hash(h))
                };
                let terms: Vec<u64> = p.0.iter().map(term).collect();
                let mut all = terms.clone();
                all.sort_unstable();
                let row = hash(&|h| (kind, &all).hash(h));
                for (m, t) in p.0.keys().zip(&terms) {
                    for (i, k) in m.powers() {
                        seen[i].push(hash(&|h| (row, t, k).hash(h)));
                    }
                }
            }
            for (c, mut s) in colour.iter_mut().zip(seen) {
                s.sort_unstable();
                *c = hash(&|h| (*c, &s).hash(h));
            }
            let now = count(&colour);
            if now == parts {
                return Ok(colour);
            }
            parts = now;
        }
    }

    /// Extend equal colourings to a permutation from one to the other.
    fn matching(
        &self,
        a: Vec<u64>,
        b: Vec<u64>,
        tries: &mut usize,
        left: &mut usize,
    ) -> Result<Option<Permutation>> {
        let (a, b) = (self.refine(a, left)?, self.refine(b, left)?);
        let mut classes: BTreeMap<u64, (Vec<usize>, Vec<usize>)> = BTreeMap::new();
        for (i, c) in a.iter().enumerate() {
            classes.entry(*c).or_default().0.push(i);
        }
        for (i, c) in b.iter().enumerate() {
            classes.entry(*c).or_default().1.push(i);
        }
        if classes.values().any(|(x, y)| x.len() != y.len()) || *tries == 0 {
            return Ok(None);
        }
        let open = classes.values().filter(|c| c.0.len() > 1);
        let Some((x, y)) = open.min_by_key(|c| c.0.len()) else {
            *tries -= 1;
            let mut g = vec![0; a.len()];
            for (x, y) in classes.values() {
                g[x[0]] = y[0];
            }
            return Ok(self.keeps(&g).then_some(g));
        };
        let (x, y) = (x[0], y.clone());
        for y in y {
            let (mut c, mut d) = (a.clone(), b.clone());
            (c[x], d[y]) = (1, 1);
            if let Some(g) = self.matching(c, d, tries, left)? {
                return Ok(Some(g));
            }
        }
        Ok(None)
    }
}

impl Statement {
    /// Whether any two of these unknowns can change places.
    pub(super) fn exchanges(&self, all: &[usize]) -> bool {
        let rows = Rows::new(self);
        let distinct = all.iter().collect::<HashSet<_>>().len() == all.len();
        distinct
            && all.windows(2).all(|pair| {
                let mut g: Permutation = (0..self.names.len()).collect();
                g.swap(pair[0], pair[1]);
                rows.keeps(&g)
            })
    }

    /// The largest set of unknowns of which any two can change places.
    pub(super) fn alike(&self, left: &mut usize) -> Result<Vec<usize>> {
        let rows = Rows::new(self);
        let mut sets: Vec<Vec<usize>> = vec![];
        'next: for i in self.live() {
            for set in &mut sets {
                if rows.swaps(set[0], i, self.names.len(), left)? {
                    set.push(i);
                    continue 'next;
                }
            }
            sets.push(vec![i]);
        }
        Ok(sets.into_iter().max_by_key(Vec::len).unwrap_or_default())
    }

    /// Permutations that generate all symmetries, or a large part of them.
    pub(super) fn symmetries(&self, left: &mut usize) -> Result<Vec<Permutation>> {
        let rows = Rows::new(self);
        let n = self.names.len();
        let mut out: Vec<Permutation> = vec![];
        let base = rows.refine(vec![0; n], left)?;
        let live = self.live();
        let mut tries = 400;
        // Fix the unknowns one after another, the last ones first.
        for (at, &i) in live.iter().enumerate().rev() {
            let mut fixed = base.clone();
            for (k, j) in live[..at].iter().enumerate() {
                fixed[*j] = 2 + k as u64;
            }
            for &j in &live[at + 1..] {
                if base[i] != base[j] || orbit(&out, i).contains(&j) {
                    continue;
                }
                let (mut a, mut b) = (fixed.clone(), fixed.clone());
                (a[i], b[j]) = (1, 1);
                out.extend(rows.matching(a, b, &mut tries, left)?);
            }
        }
        Ok(out)
    }
}

/// Everything that the permutations reach from i.
pub(super) fn orbit(group: &[Permutation], i: usize) -> Vec<usize> {
    let mut all = vec![i];
    let mut at = 0;
    while at < all.len() {
        for g in group {
            let j = g[all[at]];
            if !all.contains(&j) {
                all.push(j);
            }
        }
        at += 1;
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;
    fn order(rows: &[&str], objective: &str, names: &[&str]) -> usize {
        let names: Vec<String> = names.iter().map(|s| s.to_string()).collect();
        let s = Statement {
            equal: rows
                .iter()
                .map(|r| Poly::read(r, &names).unwrap())
                .collect(),
            objective: Poly::read(objective, &names).unwrap(),
            names,
            ..Statement::default()
        };
        let g = s.symmetries(&mut 1_000_000).unwrap();
        // Count the group by closing the set of its elements.
        let mut all = vec![(0..s.names.len()).collect::<Vec<_>>()];
        let mut at = 0;
        while at < all.len() {
            for h in &g {
                let next: Vec<_> = all[at].iter().map(|i| h[*i]).collect();
                if !all.contains(&next) {
                    all.push(next);
                }
            }
            at += 1;
        }
        all.len()
    }
    #[test]
    fn finds_whole_groups() {
        assert_eq!(order(&["-1 + x + y + z"], "x*y*z", &["x", "y", "z"]), 6);
        // A cycle of four unknowns that keeps its direction.
        let cycle = "a*b^2 + b*c^2 + c*d^2 + a^2*d";
        assert_eq!(order(&[], cycle, &["a", "b", "c", "d"]), 4);
        assert_eq!(order(&["-1 + a + 2*b"], "a*b", &["a", "b"]), 1);
        // The sign of an equation does not matter.
        assert_eq!(order(&["a + -1*b"], "a^2 + b^2", &["a", "b"]), 2);
    }
}
