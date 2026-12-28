//! Take a sum over finitely many choices apart into products. If each factor
//! depends on one unknown, it goes along with that unknown and needs neither
//! a condition nor a bound on how large the product gets.
use super::{Graph, Id, Node};
use crate::Rational as Q;
use num_traits::{One, Zero};
use std::{collections::BTreeMap, ops::AddAssign};

/// A sum of more products stays as it is.
const TERMS: usize = 1 << 10;
/// So many steps to take it apart.
const STEPS: usize = 1 << 14;
/// No expression is taken to a higher power.
const POWER: u32 = 1 << 10;
/// Constant parts with longer numbers are left to the search.
const BITS: u64 = 1 << 16;

fn bits(q: &Q) -> u64 {
    q.numer().bits() + q.denom().bits()
}

/// Expressions with at most one unknown, each to a power.
pub(super) type Factors = BTreeMap<Id, u32>;

/// Products with several unknowns are open, by the last node that has them.
#[derive(Default)]
struct Sum {
    open: BTreeMap<(Id, u32, Factors), Q>,
    done: BTreeMap<Factors, Q>,
}

impl Graph {
    /// The first unknown that each node depends on. Are there others?
    fn depends(&self) -> Vec<(Option<usize>, bool)> {
        let mut on: Vec<(Option<usize>, bool)> = Vec::with_capacity(self.nodes.len());
        for n in &self.nodes {
            let mut own = (None, false);
            if let Node::Var(v) = n {
                own.0 = Some(*v);
            }
            n.args(|i| {
                let (v, more) = on[i];
                own.1 |= more || own.0.zip(v).is_some_and(|(a, b)| a != b);
                own.0 = own.0.or(v);
            });
            on.push(own);
        }
        on
    }

    /// The exact value of each part without unknowns, unless it is long.
    pub(super) fn constants(&self) -> Vec<Option<Q>> {
        let mut out: Vec<Option<Q>> = Vec::with_capacity(self.nodes.len());
        for n in &self.nodes {
            let x = |i: &Id| out[*i].as_ref();
            let v = match n {
                Node::Num(n) => Some(Q::from_integer((*n).into())),
                Node::Binary(op, a, b) => x(a).zip(x(b)).and_then(|(a, b)| match op {
                    '+' => Some(a + b),
                    '-' => Some(a - b),
                    '*' => Some(a * b),
                    '/' if !b.is_zero() => Some(a / b),
                    _ => None,
                }),
                Node::Power(a, k) => x(a)
                    .filter(|a| bits(a) * u64::from(*k) <= BITS)
                    .map(|a| a.pow(*k as i32)),
                _ => None,
            };
            out.push(v.filter(|v| bits(v) <= BITS));
        }
        out
    }

    /// The target as a sum of products. Is there one with several unknowns?
    pub(super) fn products(&self) -> Option<(BTreeMap<Factors, Q>, bool)> {
        let on = self.depends();
        let fixed = self.constants();
        let open = |i: Id| {
            let by = |n: &Node| match n {
                Node::Binary('*', a, b) => fixed[*a].is_some() || fixed[*b].is_some(),
                Node::Binary('/', _, b) => fixed[*b].is_some(),
                _ => false,
            };
            on[i].1 || by(&self.nodes[i])
        };
        let mut sum = Sum::default();
        // Constant parts go into the coefficient, however large they are.
        let put = |sum: &mut Sum, mut of: Factors, mut k: Q| {
            of.retain(|&i, p| match &fixed[i] {
                Some(c) if bits(c) * u64::from(*p) <= BITS => {
                    k *= c.pow(*p as i32);
                    false
                }
                _ => *p > 0,
            });
            // A sum on its own is the sum of its parts, even in one unknown.
            let lone = |i: Id| {
                let sum = matches!(self.nodes[i], Node::Binary('+' | '-', ..));
                sum && of.len() == 1 && of[&i] == 1
            };
            let place = match of.keys().rev().copied().find(|&i| open(i) || lone(i)) {
                Some(i) => {
                    let p = of.remove(&i).unwrap();
                    sum.open.entry((i, p, of))
                }
                None => return sum.done.entry(of).or_insert_with(Q::zero).add_assign(k),
            };
            place.or_insert_with(Q::zero).add_assign(k);
        };
        put(&mut sum, [(self.target, 1)].into(), Q::one());
        let mut steps = 0;
        while let Some(((i, p, rest), k)) = sum.open.pop_last() {
            steps += 1;
            if steps > STEPS || sum.open.len() + sum.done.len() > TERMS {
                return None;
            }
            let with = |more: &[(Id, u32)]| {
                let mut of = rest.clone();
                more.iter()
                    .for_each(|&(j, p)| *of.entry(j).or_default() += p);
                of
            };
            match self.nodes[i] {
                Node::Binary(op @ ('+' | '-'), a, b) => {
                    let other = if op == '-' { -&k } else { k.clone() };
                    put(&mut sum, with(&[(a, 1), (i, p - 1)]), k);
                    put(&mut sum, with(&[(b, 1), (i, p - 1)]), other);
                }
                Node::Binary('*', a, b) => put(&mut sum, with(&[(a, p), (b, p)]), k),
                Node::Binary('/', a, b) => match &fixed[b] {
                    Some(c) if !c.is_zero() && bits(c) * u64::from(p) <= BITS => {
                        let by = c.pow(p as i32);
                        put(&mut sum, with(&[(a, p)]), k / by);
                    }
                    _ => return None,
                },
                Node::Power(a, e) if p * e <= POWER => put(&mut sum, with(&[(a, p * e)]), k),
                _ => return None,
            }
        }
        sum.done.retain(|_, k| !k.is_zero());
        let several = |of: &Factors| {
            let mut own = of.keys().filter_map(|&i| on[i].0);
            own.next().is_some_and(|v| own.any(|u| u != v))
        };
        let joint = sum.done.keys().any(several);
        Some((sum.done, joint))
    }

    /// The nodes that no condition and none of these products needs.
    pub(super) fn idle(&self, products: &BTreeMap<Factors, Q>) -> Vec<bool> {
        let mut idle = vec![true; self.nodes.len()];
        let mut need = |i: Id| idle[i] = false;
        self.rows
            .iter()
            .for_each(|r| [r.0, r.2].into_iter().for_each(&mut need));
        self.distinct.iter().copied().for_each(&mut need);
        let pairs = self.paths.iter().flat_map(|p| &p.pairs);
        pairs.filter_map(|p| p.2).for_each(&mut need);
        products
            .keys()
            .flat_map(|f| f.keys().copied())
            .for_each(need);
        for (i, n) in self.nodes.iter().enumerate().rev() {
            if !idle[i] {
                n.args(|j| idle[j] = false);
            }
        }
        idle
    }
}
