//! Conditions that say nothing: they hold everywhere, or another one says as
//! much. They must not hide that unknowns are alike.
use super::{Statement, Terms};
use crate::Rational as Q;
use num_traits::{Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// The powers of the unknowns in one term, and its number.
pub(in crate::goal) type Term = (Vec<(usize, u32)>, Q);

/// Whether a polynomial is nowhere negative, and nowhere zero if `strict`.
/// Read here are sums of even powers and everything of degree two.
pub(in crate::goal) fn holds(terms: &[Term], strict: bool) -> bool {
    let enough = |q: &Q| q.is_positive() || (!strict && q.is_zero());
    let known = terms.iter().filter(|t| t.0.is_empty()).map(|t| &t.1);
    if !enough(&known.sum()) {
        return false;
    }
    let even = |(m, c): &Term| c.is_positive() && m.iter().all(|x| x.1 % 2 == 0);
    terms.iter().all(even) || least(terms).is_some_and(|q| enough(&q))
}

/// The least value of a polynomial of degree two, by completing one square
/// after another. None if there is none.
fn least(terms: &[Term]) -> Option<Q> {
    const ONE: usize = usize::MAX;
    let mut table: BTreeMap<usize, BTreeMap<usize, Q>> = BTreeMap::new();
    let mut add = |i: usize, j: usize, q: Q| {
        *table.entry(i).or_default().entry(j).or_insert_with(Q::zero) += q;
    };
    for (m, c) in terms {
        let (i, j) = match m[..] {
            [] => (ONE, ONE),
            [(i, 1)] => (i, ONE),
            [(i, 2)] => (i, i),
            [(i, 1), (j, 1)] => (i, j),
            _ => return None,
        };
        let half = c / Q::from_integer(2.into());
        add(i, j, half.clone());
        add(j, i, half);
    }
    while let Some((i, mut row)) = table.pop_first() {
        let own = row.remove(&i).unwrap_or_else(Q::zero);
        if i == ONE {
            return Some(own);
        }
        row.retain(|_, q| !q.is_zero());
        if own.is_negative() || (own.is_zero() && !row.is_empty()) {
            return None;
        }
        for (j, a) in &row {
            let line = table.get_mut(j)?;
            line.remove(&i);
            for (k, b) in &row {
                *line.entry(*k).or_insert_with(Q::zero) -= a * b / &own;
            }
        }
    }
    Some(Q::zero())
}

/// Whether a polynomial is nowhere negative, and nowhere zero if `strict`.
pub(in crate::goal) fn nonnegative(p: &impl Terms, strict: bool) -> bool {
    holds(&listed(p), strict)
}

fn listed(p: &impl Terms) -> Vec<Term> {
    p.terms().map(|(m, c)| (m.collect(), c.clone())).collect()
}

/// The same for every multiple of a polynomial. The last number is the
/// constant, which counts for the first part only if `whole`.
fn shape(p: &impl Terms, whole: bool, signed: bool) -> (Vec<Term>, Q) {
    let mut terms = listed(p);
    let mut known = Q::zero();
    if !whole {
        terms.retain(|(m, c)| {
            if m.is_empty() {
                known += c;
            }
            !m.is_empty()
        });
    }
    if let Some(by) = terms.first().map(|t| t.1.clone()) {
        let by = if signed { by.abs() } else { by };
        terms.iter_mut().for_each(|t| t.1 /= &by);
        known /= by;
    }
    (terms, known)
}

impl<P: Terms> Statement<P> {
    /// Leave out the rows that say nothing.
    pub fn trimmed(mut self) -> Self {
        let rows = std::mem::take(&mut self.least).into_iter();
        let strict = std::mem::take(&mut self.strict);
        // For each expression only its tightest limit stays.
        let mut seen: BTreeMap<Vec<Term>, (usize, Q)> = BTreeMap::new();
        for (p, strict) in rows.zip(strict) {
            if holds(&listed(&p), strict) {
                continue;
            }
            let (key, limit) = shape(&p, false, true);
            match seen.get_mut(&key) {
                Some((i, old)) if *old < limit || (*old == limit && !strict) => {
                    debug_assert!(*i < self.least.len());
                }
                Some((i, old)) => {
                    (self.least[*i], self.strict[*i], *old) = (p, strict, limit);
                }
                None => {
                    seen.insert(key, (self.least.len(), limit));
                    self.least.push(p);
                    self.strict.push(strict);
                }
            }
        }
        let mut seen = BTreeSet::new();
        self.equal.retain(|p| {
            let key = shape(p, true, false).0;
            !key.is_empty() && seen.insert(key)
        });
        let mut seen = BTreeSet::new();
        self.apart.retain(|p| {
            let mut terms = listed(p);
            let mut idle = holds(&terms, true);
            terms.iter_mut().for_each(|t| t.1 = -&t.1);
            idle |= holds(&terms, true);
            !idle && seen.insert(shape(p, true, false).0)
        });
        self
    }
}

#[test]
fn idle_rows_are_found() {
    let q = |n: i64| Q::from_integer(n.into());
    // (x-1)^2, x^2-x+1 and x^4+3y^2 are never negative, x^2-x-1 and xy are.
    let square = [(vec![], q(1)), (vec![(0, 1)], q(-2)), (vec![(0, 2)], q(1))];
    assert!(holds(&square, false) && !holds(&square, true));
    let above = [(vec![], q(1)), (vec![(0, 1)], q(-1)), (vec![(0, 2)], q(1))];
    assert!(holds(&above, false) && holds(&above, true));
    let even = [(vec![(0, 4)], q(1)), (vec![(1, 2)], q(3))];
    assert!(holds(&even, false) && !holds(&even, true));
    let below = [(vec![], q(-1)), (vec![(0, 1)], q(-1)), (vec![(0, 2)], q(1))];
    assert!(!holds(&below, false));
    assert!(!holds(&[(vec![(0, 1), (1, 1)], q(1))], false));
    // (x-y)^2+(y-1)^2, and the same with a mixed term that is too large.
    let two = |mixed: i64| {
        let own = [(vec![], 1), (vec![(1, 1)], -2), (vec![(0, 2)], 1)];
        let own = own.map(|(m, c)| (m, q(c)));
        let mixed = [(vec![(0, 1), (1, 1)], q(mixed)), (vec![(1, 2)], q(2))];
        [own.to_vec(), mixed.to_vec()].concat()
    };
    assert!(holds(&two(-2), false) && !holds(&two(-2), true) && !holds(&two(-3), false));
}
