//! Draws in which disjoint teams of unknowns have given sums. `lean/Values.lean`
//! deals out one value after the other and proves that only the open places and
//! the open sum of each team matter, so teams that agree in both are one state.
use super::{literal, Question, Rel, Term, THEOREM};
use crate::{linear, Int, Rational};
use indexmap::IndexMap;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::{collections::BTreeMap, fmt::Write};

// A value for a class of teams takes Lean as long as so many units of a table.
const STEP: usize = 15;

/// The open places of each team and how much more they need than the least
/// value each, as one number, and how many teams have it.
type Classes = BTreeMap<u128, usize>;

pub(super) enum Values {
    Dealt {
        least: i64,
        // The base of the numbers above, and the values without the least one.
        base: usize,
        above: Vec<i64>,
        teams: Vec<(Vec<usize>, Int)>,
        // Each team is a multiple of a mix of the tests, and each test is a
        // mix of the teams.
        into: Vec<(Int, Vec<Int>)>,
        back: Vec<Vec<i128>>,
        count: Int,
    },
    /// The mix has factors that the number divides, but not their sum.
    Never(Int, Vec<Int>),
}

/// Whole multiples of these weights, and by which number.
fn whole(weights: &[Rational]) -> (Int, Vec<Int>) {
    let by = (weights.iter()).fold(Int::one(), |by, w| by.lcm(w.denom()));
    let times = weights.iter().map(|w| (w * &by).to_integer()).collect();
    (by, times)
}

impl Question<'_> {
    /// Count value by value if that takes at most `limit` units, and say how many.
    pub(super) fn dealt(&self, limit: usize) -> Option<(Values, usize)> {
        let n = self.domains.len();
        let plain = self.long.is_none() && self.digits.is_none() && self.nets.is_empty();
        if !plain || self.groups.is_empty() || self.tests.is_empty() {
            return None;
        }
        let sorted = |of: &[usize]| {
            let mut of = of.to_vec();
            of.sort();
            of
        };
        if self.groups.iter().any(|g| sorted(g).into_iter().ne(0..n)) {
            return None;
        }
        let mut lists = self.domains.iter().map(|d| {
            let mut of = d.of.clone();
            of.sort();
            of
        });
        let values = lists.next()?;
        let repeats = values.windows(2).any(|w| w[0] == w[1]);
        if repeats || values.len() < n || lists.any(|of| of != values) {
            return None;
        }
        // Unknowns that count alike in every test are one team.
        let mut columns = vec![vec![0i128; self.tests.len()]; n];
        let (mut right, mut terms) = (vec![], 0);
        for (i, t) in self.tests.iter().enumerate() {
            let row = t.row()?;
            let (Rel::Eq, Term::Num(sum)) = (row.rel, row.sum) else {
                return None;
            };
            for (c, t) in &row.rest {
                let Term::Var(j) = *t else { return None };
                columns[j][i] = columns[j][i].checked_add(*c)?;
                terms += 1;
            }
            right.push(Rational::from(-Int::from(sum)));
        }
        let mut teams = IndexMap::<_, Vec<usize>>::new();
        for (j, column) in columns.into_iter().enumerate() {
            teams.entry(column).or_default().push(j);
        }
        let row = |i| teams.keys().map(|c| Int::from(c[i]).into()).collect();
        let mut rows: Vec<Vec<Rational>> = (0..self.tests.len()).map(row).collect();
        if values.len() == n {
            // All values are used, so all unknowns have their sum.
            rows.push(vec![Rational::one(); teams.len()]);
            right.push(values.iter().map(|&v| Int::from(v)).sum::<Int>().into());
        }
        let unit = |t| {
            let digits = (0..teams.len()).map(|s| Rational::from(Int::from(usize::from(s == t))));
            digits.collect()
        };
        let units = (0..teams.len()).map(unit).collect::<Vec<Vec<_>>>();
        let known = linear::factor(&rows, &units).ok()?;
        let spread = |weights: &[Rational]| {
            let mut all = vec![Rational::zero(); rows.len()];
            for (&i, w) in known.ports.iter().zip(weights) {
                all[i] = w.clone();
            }
            all
        };
        let sum = |weights: &[Rational]| -> Rational {
            weights.iter().zip(&right).map(|(w, b)| w * b).sum()
        };
        let looks = (terms + n).checked_mul(teams.len() + self.tests.len())?;
        let looks = looks.checked_mul(6 * n)?;
        let looks = looks.checked_add(values.len().checked_mul(values.len())?.checked_mul(10)?)?;
        let limit = limit.checked_sub(looks.checked_add(THEOREM)?)? / STEP;
        let never = |divisor, mix| Some((Values::Never(divisor, mix), looks + THEOREM));
        for (i, weights) in known.weights.iter().enumerate() {
            let mut mix = spread(weights);
            mix[i] -= Rational::one();
            if !sum(&mix).is_zero() {
                return never(Int::ZERO, whole(&mix).1);
            }
        }
        let (mut into, mut sums) = (vec![], vec![]);
        for weights in known.queries {
            let mix = spread(&weights?);
            let total = sum(&mix);
            let (by, mix) = whole(&mix);
            if !total.is_integer() {
                return never(by, mix);
            }
            into.push((by, mix));
            sums.push(total.to_integer());
        }
        let back = (0..self.tests.len()).map(|i| teams.keys().map(|c| c[i]).collect());
        let back = back.collect();
        let teams = teams.into_values().zip(sums).collect::<Vec<_>>();
        let least = values[0];
        let base = teams.iter().map(|t| t.0.len()).max()? + 1;
        let above = values.iter().rev().map(|v| v.checked_sub(least));
        let above = above.collect::<Option<Vec<_>>>()?;
        let mut start = Classes::new();
        for (team, sum) in &teams {
            let more = sum - Int::from(least) * Int::from(team.len());
            if more.is_negative() {
                return None;
            }
            let code = more * Int::from(base) + Int::from(team.len());
            *start.entry(code.try_into().ok()?).or_default() += 1;
        }
        let (steps, count) = deal(start, base as u128, &above, limit)?;
        let found = Values::Dealt {
            least,
            base,
            above,
            teams,
            into,
            back,
            count,
        };
        Some((found, looks + THEOREM + STEP * steps))
    }
}

/// The number of steps and of ways to give each team what it needs.
fn deal(start: Classes, base: u128, above: &[i64], limit: usize) -> Option<(usize, Int)> {
    let mut steps = 0;
    let mut states = IndexMap::from([(start, Int::one())]);
    for (at, &v) in above.iter().enumerate() {
        let mut next = IndexMap::<Classes, Int>::new();
        let cost = u128::from(v.unsigned_abs())
            .checked_mul(base)?
            .checked_add(1)?;
        for (state, ways) in states {
            steps += state.len() + 1;
            if steps > limit {
                return None;
            }
            let places = |(code, copies): (&u128, &usize)| (code % base) as usize * copies;
            let open = state.iter().map(places).sum::<usize>();
            for (&code, &copies) in state.iter().filter(|(&code, _)| code >= cost) {
                let left = code - cost;
                if left > 0 && left % base == 0 {
                    continue;
                }
                let mut to = state.clone();
                match copies {
                    1 => drop(to.remove(&code)),
                    _ => *to.get_mut(&code)? -= 1,
                }
                if left > 0 {
                    *to.entry(left).or_default() += 1;
                }
                let ways = &ways * copies * Int::from(code % base);
                *next.entry(to).or_insert(Int::ZERO) += ways;
            }
            // The value stays out.
            if open < above.len() - at {
                *next.entry(state).or_insert(Int::ZERO) += ways;
            }
        }
        states = next;
    }
    Some((steps, states.pop().map_or(Int::ZERO, |(_, ways)| ways)))
}

impl Values {
    pub(super) fn count(&self) -> Int {
        match self {
            Values::Dealt { count, .. } => count.clone(),
            Values::Never(..) => Int::ZERO,
        }
    }

    /// The proof that `output` has as many entries as were counted.
    pub(super) fn counted(&self, question: &Question) -> String {
        let mut out = format!("theorem counted : output.length = {} :=\n", self.count());
        match self {
            Values::Dealt {
                least,
                base,
                above,
                teams,
                into,
                back,
                ..
            } => {
                let pair = |(a, b): (String, &Int)| format!("({a}, {b})");
                let teams = teams.iter().map(|(t, sum)| pair((format!("{t:?}"), sum)));
                let teams = teams.collect::<Vec<_>>().join(", ");
                let list = |of: &[Int]| {
                    let of = of.iter().map(Int::to_string).collect::<Vec<_>>();
                    format!("[{}]", of.join(", "))
                };
                let into = into
                    .iter()
                    .map(|(by, mix)| format!("({by}, {})", list(mix)));
                let into = into.collect::<Vec<_>>().join(", ");
                let least = literal((*least).into());
                write!(
                    out,
                    "  Nietslov.Values.dealt (m := {least}) (w := {base}) (N := {above:?})
    (ts := [{teams}])
    (into := [{into}])
    (back := {back:?}) reads (by decide +kernel)\n"
                )
            }
            Values::Never(by, mix) => {
                let mix = mix
                    .iter()
                    .map(Int::to_string)
                    .collect::<Vec<_>>()
                    .join(", ");
                let values = question.domains[0].id;
                write!(
                    out,
                    "  Nietslov.Values.undealt (V := d{values}) (g := {by}) (mix := [{mix}]) reads
    (by decide +kernel)\n"
                )
            }
        }
        .unwrap();
        out
    }
}

#[cfg(test)]
mod tests {
    use super::super::{listing, List, Test};
    use super::*;
    use std::{collections::BTreeSet, rc::Rc};

    /// Random draws from one list, with rows in which few weights differ.
    #[test]
    fn values_dealt_out_count_every_draw() {
        let mut dice = listing::dice();
        let (mut seen, mut never) = (BTreeSet::new(), 0);
        for _ in 0..600 {
            let mut of = (-3..5).collect::<Vec<i64>>();
            while of.len() > 6 || of.len() > 2 && dice(3) == 0 {
                of.remove(dice(of.len() as u64) as usize);
            }
            let n = 2 + dice(of.len() as u64 - 1) as usize;
            let team = (0..n).map(|_| dice(3) as usize).collect::<Vec<_>>();
            let mut row = || {
                let weights = [0; 3].map(|_| i128::from(dice(6)) - 2);
                let mut sum = i128::from(dice(3)) / 2;
                let term = |j: usize| {
                    sum += weights[team[j]] * i128::from(of[j]);
                    let (weight, unknown) = (Term::Num(weights[team[j]]), Term::Var(j));
                    Term::Binary('*', weight.into(), unknown.into())
                };
                let terms = (0..n).map(term).collect::<Vec<_>>();
                let all = |a: Term, b: Term| Term::Binary('+', a.into(), b.into());
                Test {
                    left: terms.into_iter().reduce(all).unwrap(),
                    op: "=",
                    right: Term::Num(sum),
                }
            };
            let tests = vec![row(), row()];
            let list = Rc::new(List { id: 0, of });
            let question = listing::question(vec![list; n], vec![(0..n).collect()], tests);
            let Some((found, _)) = question.dealt(usize::MAX) else {
                continue;
            };
            let count = listing::count(&question);
            assert_eq!(found.count(), Int::from(count));
            seen.insert(count);
            never += usize::from(matches!(found, Values::Never(..)));
        }
        assert!(seen.len() > 10 && never > 10, "{} {never}", seen.len());
    }
}
