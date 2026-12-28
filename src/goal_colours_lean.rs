//! Counts of choices in which unknowns must differ, such as colourings and
//! Latin squares. `lean/Colours.lean` proves that values which the same open
//! unknowns must not take have equally many continuations, so one step stands
//! for all of them. This finds an order in which few steps are left.
use super::{Question, Row, Term, PLAN, THEOREM};
use crate::{Int, Nat};
use indexmap::IndexMap;
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
};

// A step with a class of values takes Lean as long as so many units of a table.
const STEP: usize = 33;

/// The open unknowns that must not take a value, one digit for each, and how
/// many values agree in them.
type Classes = BTreeMap<Nat, usize>;

pub(super) struct Colours {
    order: Vec<usize>,
    values: Vec<i64>,
    count: Int,
}

impl Colours {
    pub(super) fn count(&self) -> Int {
        self.count.clone()
    }

    /// The proof that `output` has as many entries as were counted.
    pub(super) fn counted(&self, question: &Question) -> String {
        format!(
            "{}def values : List Int := {:?}
theorem counted : output.length = {} :=
  Nietslov.Colours.colours (vals := values) (order := order) reads (by decide +kernel)\n",
            question.boxed("order", self.order.iter().copied()),
            self.values,
            self.count
        )
    }
}

/// What a question asks if no condition tells two values apart, except those
/// about a single unknown.
struct Apart {
    // The unknowns that each must differ from.
    near: Vec<BTreeSet<usize>>,
    // The values that each may have.
    free: Vec<BTreeSet<i64>>,
    values: BTreeSet<i64>,
    // What Lean has to look through before the first step.
    looks: usize,
}

impl Question<'_> {
    fn apart(&self) -> Option<Apart> {
        if self.long.is_some() || self.digits.is_some() || !self.nets.is_empty() {
            return None;
        }
        let n = self.domains.len();
        let mut near = vec![BTreeSet::new(); n];
        let mut pairs = 0;
        let mut differ = |i: usize, j: usize| {
            near[i].insert(j);
            near[j].insert(i);
            pairs += 1;
        };
        for g in &self.groups {
            for (at, &i) in g.iter().enumerate() {
                g[..at].iter().for_each(|&j| differ(i, j));
            }
        }
        let mut own: Vec<Vec<Row>> = vec![vec![]; n];
        for t in &self.tests {
            let mut ids = vec![];
            t.left.reads(&mut ids);
            t.right.reads(&mut ids);
            ids.dedup();
            match (&t.left, t.op, &t.right, &ids[..]) {
                (Term::Var(_), "!=", Term::Var(_), &[i, j]) => differ(i, j),
                (.., &[j]) => own[j].push(t.row()?),
                (.., &[]) => own.first_mut()?.push(t.row()?),
                _ => return None,
            }
        }
        let lists = self.domains.iter().map(|d| &d.of);
        let values = lists.clone().flatten().copied().collect::<BTreeSet<_>>();
        let mut looks = (n * pairs).saturating_mul(8);
        for d in lists.clone().collect::<BTreeSet<_>>() {
            looks = looks.saturating_add(d.len() * values.len());
        }
        let mut free = vec![];
        for (own, list) in own.iter().zip(lists) {
            let mut left = list.iter().copied().collect::<BTreeSet<_>>();
            if left.len() < list.len() {
                return None;
            }
            for row in own {
                let mut keep = BTreeSet::new();
                for &v in &left {
                    if row.rel.holds(row.alone(v)?) {
                        keep.insert(v);
                    }
                }
                left = keep;
            }
            free.push(left);
        }
        Some(Apart {
            near,
            free,
            values,
            looks,
        })
    }

    /// Count by classes of values if that takes at most `limit` units, and say
    /// how many.
    pub(super) fn colours(&self, limit: usize) -> Option<(Colours, usize)> {
        let apart = self.apart()?;
        let fixed = apart.looks.saturating_add(THEOREM);
        let mut limit = limit.checked_sub(fixed)? / STEP;
        let mut best = None;
        let few = apart.few();
        for order in self.orders().into_iter().chain(few) {
            if let Some((steps, count)) = apart.count(&order, limit) {
                limit = steps.saturating_sub(1);
                best = Some((order, count, fixed + STEP * steps));
            }
        }
        let (order, count, cost) = best?;
        let values = apart.values.into_iter().collect();
        let found = Colours {
            order,
            values,
            count,
        };
        Some((found, cost))
    }
}

impl Row {
    /// The sum if its only unknown has this value.
    fn alone(&self, v: i64) -> Option<i128> {
        let any = |t: &Term| t.map(&mut |t| matches!(t, Term::Var(_)).then_some(Term::Choice));
        let at = |t: &Term| any(t).value(v.into(), &[]);
        let add = |z: i128, (c, t): &(i128, Term)| z.checked_add(c.checked_mul(at(t)?)?);
        self.rest.iter().try_fold(at(&self.sum)?, add)
    }
}

impl Apart {
    /// The number of steps in this order and of allowed choices.
    fn count(&self, order: &[usize], limit: usize) -> Option<(usize, Int)> {
        let digits = |left: &[usize], mark: &dyn Fn(usize) -> bool| {
            let mut mask = Nat::ZERO;
            let marked = (0..).zip(left).filter(|(_, &j)| mark(j));
            marked.for_each(|(at, _)| mask.set_bit(at, true));
            mask
        };
        let mut start = Classes::new();
        for v in &self.values {
            let mask = digits(order, &|j| !self.free[j].contains(v));
            *start.entry(mask).or_default() += 1;
        }
        let mut steps = 0;
        let mut states = IndexMap::from([(start, Int::from(1))]);
        for (at, &j) in order.iter().enumerate() {
            let new = digits(&order[at + 1..], &|k| self.near[j].contains(&k));
            let mut next = IndexMap::<Classes, Int>::new();
            for (state, ways) in &states {
                for (mask, &copies) in state.iter().filter(|(m, _)| !m.bit(0)) {
                    steps += 1;
                    if steps > limit {
                        return None;
                    }
                    let mut to = Classes::new();
                    for (m, &c) in state {
                        let left = c - usize::from(m == mask);
                        if left > 0 {
                            *to.entry(m >> 1u8).or_default() += left;
                        }
                    }
                    *to.entry((mask >> 1u8) | &new).or_default() += 1;
                    *next.entry(to).or_insert(Int::ZERO) += ways * copies;
                }
            }
            states = next;
        }
        Some((steps, states.pop().map_or(Int::ZERO, |(_, ways)| ways)))
    }

    /// Try every unknown as the first one while the plan allows it.
    fn few(&self) -> Option<Vec<usize>> {
        let n = self.near.len();
        let pairs = self.near.iter().map(BTreeSet::len).sum::<usize>();
        let starts = 32 * PLAN / (n * (n + pairs) + 1) + 1;
        let mut first = (0..n).collect::<Vec<_>>();
        first.sort_by_key(|&j| self.near[j].len());
        let all = first.into_iter().take(starts).map(|j| self.from(j));
        all.min().map(|(_, order)| order)
    }

    /// Two open unknowns are of one kind if they must differ from the same
    /// chosen ones, and a partial result tells a value by the kinds that it
    /// has met. So keep the kinds few. Return a guess at the partial results
    /// and the order.
    fn from(&self, first: usize) -> (u128, Vec<usize>) {
        let n = self.near.len();
        // The first kind has met nothing yet.
        let mut kinds: Vec<Vec<usize>> = vec![(0..n).collect()];
        let (mut guess, mut order) = (0u128, vec![]);
        let mut next = Some(first);
        while let Some(j) = next {
            order.push(j);
            let mut split = vec![vec![]];
            for (i, kind) in kinds.into_iter().enumerate() {
                let kind = kind.into_iter().filter(|&k| k != j);
                let (met, rest) = kind.partition(|k| self.near[j].contains(k));
                match i {
                    0 => split[0] = rest,
                    _ => split.push(rest),
                }
                split.push(met);
            }
            let mut i = 0;
            split.retain(|kind| {
                i += 1;
                i == 1 || !kind.is_empty()
            });
            kinds = split;
            guess = guess.saturating_add(3u128.saturating_pow(kinds.len() as u32 - 1));
            let mut kind_of = vec![None; n];
            for (i, kind) in kinds.iter().enumerate() {
                kind.iter().for_each(|&k| kind_of[k] = Some(i));
            }
            let rank = |&c: &usize| {
                let mut met = vec![0; kinds.len()];
                let open = self.near[c].iter().filter_map(|&k| kind_of[k]);
                open.for_each(|i| met[i] += 1);
                let open = met.iter().sum::<usize>();
                let (mut count, mut least) = (0, usize::MAX);
                for (i, kind) in kinds.iter().enumerate() {
                    let rest = kind.len() - met[i] - usize::from(kind_of[c] == Some(i));
                    for size in [met[i], rest * usize::from(i > 0)] {
                        if size > 0 {
                            count += 1;
                            least = least.min(size);
                        }
                    }
                }
                let chosen = self.near[c].len() - open;
                (count, Reverse(chosen), least, open, c)
            };
            next = (0..n).filter(|&c| kind_of[c].is_some()).min_by_key(rank);
        }
        (guess, order)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{listing, List, Test};
    use super::*;
    use std::rc::Rc;

    /// Random lists, pairs, draws and conditions on one unknown.
    #[test]
    fn classes_of_values_count_every_choice() {
        let mut dice = listing::dice();
        let mut seen = BTreeSet::new();
        for _ in 0..400 {
            let n = 1 + dice(6) as usize;
            let list = |id| List {
                id,
                of: (-2..3).filter(|_| dice(5) > 0).collect(),
            };
            let domains = (0..n).map(list).map(Rc::new).collect();
            let mut tests = vec![];
            for i in 0..n {
                for j in 0..i {
                    if dice(3) == 0 {
                        let (left, right) = (Term::Var(i), Term::Var(j));
                        tests.push(Test {
                            left,
                            op: "!=",
                            right,
                        });
                    }
                }
                if dice(4) == 0 {
                    tests.push(Test {
                        left: Term::Power(Term::Var(i).into(), 2),
                        op: "<=",
                        right: Term::Num(dice(5).into()),
                    });
                }
            }
            let group = (0..n).filter(|_| dice(3) == 0).collect();
            let question = listing::question(domains, vec![group], tests);
            let (mut found, _) = question.colours(usize::MAX).unwrap();
            let count = listing::count(&question);
            assert_eq!(found.count, Int::from(count));
            found.order.sort();
            assert!(found.order.into_iter().eq(0..n));
            seen.insert(count);
        }
        assert!(seen.len() > 100, "{}", seen.len());
    }
}
