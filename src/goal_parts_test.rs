//! Each rule of choice on its own, against a list of all choices.
use super::{
    super::{
        form::{compact, Form, Look},
        links::Link,
        name::{Drawn, Net, CASES, LINE},
        setup::{Factor, Question},
        Cost, Total, EXHAUSTED,
    },
    *,
};
use crate::{
    goal::{ResourceUsage, Resources},
    Int, Nat,
};
use std::sync::Arc;

struct Dice(u64);

impl Dice {
    fn roll(&mut self, n: usize) -> usize {
        self.0 = (self.0.wrapping_mul(6_364_136_223_846_793_005)).wrapping_add(1);
        (self.0 >> 33) as usize % n
    }
    /// Different numbers below n, at most so many.
    fn some(&mut self, n: usize, most: usize) -> Vec<usize> {
        let mut all: Vec<usize> = (0..n).collect();
        (1..n).for_each(|i| all.swap(i, self.roll(i + 1)));
        all.truncate(most);
        all
    }

    /// An expression of one to three unknowns.
    fn steps(&mut self, sizes: &[usize]) -> Vec<Step> {
        let count = 1 + self.roll(3);
        let mut s: Vec<Step> = (self.some(sizes.len(), count).into_iter())
            .map(|v| {
                let list = (0..sizes[v]).map(|_| self.roll(5) as i64 - 1).collect();
                Step::Read(v as u32, list)
            })
            .collect();
        for _ in 0..s.len() + self.roll(2) {
            let (a, b) = (self.roll(s.len()) as u32, s.len() as u32 - 1);
            s.push(match self.roll(8) {
                0 => Step::Times(a, b),
                1 => Step::Most(a, b),
                2 => Step::Fewest(a, b),
                3 => Step::Power(b, 2),
                _ => Step::Sum(
                    self.roll(3) as i64,
                    vec![(1, a), ([-1, 1, 2][self.roll(3)], b)],
                ),
            });
        }
        let last = s.len() as u32 - 1;
        compact(s, last)
    }

    fn op(&mut self) -> Op {
        [Op::AtMost, Op::AtMost, Op::Equal, Op::Differ][self.roll(4)]
    }

    /// Any condition on the positions of some unknowns, as a table of its
    /// truth values.
    fn table(
        &mut self,
        sizes: &[usize],
        of: &[usize],
        mut holds: impl FnMut(&[i64]) -> bool,
    ) -> Form {
        let args: Vec<Vec<i64>> = of.iter().map(|&v| (0..sizes[v] as i64).collect()).collect();
        let mut at = vec![vec![]];
        for list in &args {
            let more = |a: &Vec<i64>| {
                list.iter()
                    .map(|x| [&a[..], &[*x]].concat())
                    .collect::<Vec<_>>()
            };
            at = at.iter().flat_map(more).collect();
        }
        let mut steps: Vec<Step> = (of.iter().zip(&args))
            .map(|(&v, xs)| Step::Read(v as u32, xs[..].into()))
            .collect();
        steps.push(Step::Look(
            (0..of.len() as u32).collect(),
            Arc::new(Look {
                id: self.roll(1 << 30) as u32,
                args,
                values: at.iter().map(|a| holds(a).into()).collect(),
                ends: (0, 1),
            }),
        ));
        Form::new(Op::Equal, 1, steps)
    }

    fn links(&mut self, sizes: &[usize]) -> Links {
        let (points, joined) = (3 + self.roll(3), self.roll(2) == 0);
        let mut l = Links {
            joined,
            directed: self.roll(2) == 0,
            needed: (0..points).map(|_| joined && self.roll(4) > 0).collect(),
            pairs: vec![],
            fixed: vec![],
        };
        for _ in 0..2 * sizes.len() {
            let ends = self.some(points, 2);
            let by = self.roll(sizes.len());
            l.pairs.push(Link {
                a: ends[0] as u32,
                b: ends[1] as u32,
                by: by as u32,
                yes: self.roll(1 << sizes[by]) as Mask,
            });
        }
        if self.roll(3) == 0 {
            let ends = self.some(points, 2);
            l.fixed.push((ends[0] as u32, ends[1] as u32));
        }
        l
    }

    fn question(&mut self, kind: usize) -> Question {
        let mut q = Question::default();
        if kind == 4 {
            // Different labels of which only the order counts.
            let n = 4 + self.roll(2);
            let labels = n + self.roll(2);
            q.sizes = vec![labels; n];
            let own: List = (0..labels as i64).collect();
            q.distinct = vec![(0..n as u32)
                .map(|v| vec![Step::Read(v, own.clone())])
                .collect()];
            for _ in 0..1 + self.roll(4) {
                let count = 2 + self.roll(2);
                let of = self.some(n, count);
                let good = self.roll(63) + 1;
                let rank = |a: &[i64]| {
                    (0..a.len()).fold(0, |r, i| {
                        2 * r + a[..i].iter().filter(|x| **x < a[i]).count()
                    })
                };
                q.forms
                    .push(self.table(&q.sizes, &of, |a| good >> rank(a) & 1 == 1));
            }
            if self.roll(3) == 0 {
                let (v, no) = (self.roll(n), self.roll(labels) as i64);
                q.forms.push(self.table(&q.sizes, &[v], |a| a[0] != no));
            }
        } else {
            let mut all = 1;
            while all < 200 && q.sizes.len() < 7 {
                q.sizes.push(2 + self.roll(3));
                all *= q.sizes[q.sizes.len() - 1];
            }
            for _ in 0..1 + self.roll(3) {
                let steps = self.steps(&q.sizes);
                q.forms
                    .push(Form::new(self.op(), self.roll(6) as i64, steps));
            }
            if kind == 1 {
                for _ in 0..1 + self.roll(3) {
                    let count = 2 + self.roll(2);
                    let of = self.some(q.sizes.len(), count);
                    let bits = self.roll(1 << 30) | 1;
                    q.forms.push(self.table(&q.sizes, &of, |a| {
                        bits >> (a.iter().fold(7, |h, x| (h * 5 + x) % 29)) & 1 == 1
                    }));
                }
            }
            if kind == 2 {
                for _ in 0..1 + self.roll(2) {
                    let count = 2 + self.roll(3);
                    q.distinct
                        .push((0..count).map(|_| self.steps(&q.sizes)).collect());
                }
            }
            if kind == 3 {
                (0..1 + self.roll(2)).for_each(|_| q.links.push(self.links(&q.sizes)));
            }
        }
        q.target = self.steps(&q.sizes);
        q
    }
}

fn linked(l: &Links, at: &[usize]) -> bool {
    let n = l.needed.len();
    let chosen = l
        .pairs
        .iter()
        .filter(|p| p.yes >> at[p.by as usize] & 1 == 1);
    let arcs = l.fixed.iter().copied().chain(chosen.map(|p| (p.a, p.b)));
    let arcs: Vec<_> = arcs.map(|(a, b)| (a as usize, b as usize)).collect();
    let mut reach = vec![vec![false; n]; n];
    for &(a, b) in &arcs {
        reach[a][b] = true;
        reach[b][a] |= !l.directed;
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                reach[i][j] |= reach[i][k] && reach[k][j];
            }
        }
    }
    if l.joined {
        let needed = || (0..n).filter(|&i| l.needed[i]);
        needed().all(|i| needed().all(|j| i == j || reach[i][j]))
    } else if l.directed {
        (0..n).all(|i| !reach[i][i])
    } else {
        let parts = (0..n).filter(|&i| (0..i).all(|j| !reach[i][j])).count();
        arcs.len() + parts == n
    }
}

/// See the positions of every allowed choice.
fn allowed(q: &Question, mut see: impl FnMut(&[usize])) {
    for mut k in 0..q.sizes.iter().product() {
        let digit = |s: &usize| {
            let p = k % s;
            k /= s;
            p
        };
        let at: Vec<usize> = q.sizes.iter().map(digit).collect();
        let value = |s: &Vec<Step>| {
            let f = Form::new(Op::Equal, 0, s.clone());
            f.run(|v| at[v as usize], &mut vec![])
        };
        let differ = |all: &Vec<Vec<Step>>| {
            let xs: Vec<i64> = all.iter().map(value).collect();
            (0..xs.len()).all(|i| !xs[..i].contains(&xs[i]))
        };
        if q.forms.iter().all(|f| f.op.holds(value(&f.steps), f.rhs))
            && q.distinct.iter().all(differ)
            && q.links.iter().all(|l| linked(l, &at))
        {
            see(&at);
        }
    }
}

/// How many choices there are, what they add up to, and the least.
fn listed(q: &Question) -> (Total, Cost) {
    let (mut all, mut least) = (Total(Nat::from(0u8), Int::from(0)), Cost(None));
    let target = Form::new(Op::Equal, 0, q.target.clone());
    allowed(q, |at| {
        let x = target.run(|v| at[v as usize], &mut vec![]);
        all.0 += 1u8;
        all.1 += x;
        least = Cost(Some(least.0.map_or(x, |y: i64| y.min(x))));
    });
    (all, least)
}

/// By all rules together, by one of them, or along one order. None if this
/// way does not suit the question. Tells how often a line had to stop, and how
/// often one that numbers its labels anew.
fn by<W: Weight>(q: &Question, way: Option<u8>, d: &mut Dice, stops: &mut [usize; 2]) -> Option<W> {
    let set = q.state::<W>()?;
    // With little memory a line has to forget what it does not need.
    let limits = Resources {
        table_bytes: 1 << (13 + d.roll(12)),
        ..Resources::default()
    };
    let (mut left, mut usage) = (usize::MAX, ResourceUsage::new(limits));
    let mut s = Solver::new(set.count, &mut left, &mut usage);
    s.whole = set.whole;
    let mut track = Track::New;
    // Many short turns come to the same as a long one.
    let mut slice = d.roll(3);
    let w = loop {
        slice += 1 + slice / 4;
        let found = match way {
            None => s.start(set.state.clone(), None),
            Some(LINE) => match s.along(&set.state, None, &mut track, slice).unwrap() {
                Some(w) => Ok(w),
                None => {
                    let Track::Open(l) = &mut track else {
                        return None;
                    };
                    stops[0] += 1;
                    let ranks = l.walk.as_ref().map(|w| w.line.ranks.is_some());
                    stops[1] += usize::from(ranks == Some(true));
                    continue;
                }
            },
            Some(way) => {
                (s.way, s.stop) = (way, s.steps + slice);
                s.solve(set.state.clone(), None, None)
            }
        };
        match found {
            Err(e) if e == TURN => {}
            w => break w.unwrap(),
        }
    };
    Some(w.times(&set.base))
}

#[test]
fn every_rule_gives_what_a_list_has() {
    let mut d = Dice(3);
    let (mut used, mut stops) = ([0; 5], [0; 2]);
    for turn in 0..600 {
        let kind = turn % 5;
        let q = d.question(kind);
        let (all, least) = listed(&q);
        for way in [None, Some(CASES), Some(LINE)] {
            let count = by::<Nat>(&q, way, &mut d, &mut stops);
            let total = by::<Total>(&q, way, &mut d, &mut stops);
            let cost = by::<Cost>(&q, way, &mut d, &mut stops);
            used[kind] += usize::from(way == Some(LINE) && count.is_some());
            assert!(way == Some(LINE) || cost.is_some());
            let sizes = &q.sizes;
            let told = || {
                let found = (
                    count.as_ref(),
                    total.as_ref().map(|t| (&t.0, &t.1)),
                    cost.as_ref().map(|c| c.0),
                );
                let real = (&all.0, &all.1, least.0);
                format!(
                    "{turn} {way:?} {found:?} not {real:?} {sizes:?} {:?} {:?} {:?} {:?}",
                    q.forms, q.distinct, q.links, q.target
                )
            };
            assert!(count.as_ref().is_none_or(|n| *n == all.0), "{}", told());
            assert!(total.as_ref().is_none_or(|t| *t == all), "{}", told());
            assert!(cost.as_ref().is_none_or(|c| *c == least), "{}", told());
        }
    }
    assert!(
        used.iter().all(|&n| n > 90) && stops.iter().all(|&n| n > 100),
        "{used:?} {stops:?}"
    );
}

/// The work that an answer reports is enough to find it again. A search that
/// has less uses all of it up.
#[test]
fn a_budget_is_enough_or_used_up() {
    let mut d = Dice(8);
    let mut short = 0;
    for turn in 0..300 {
        let q = d.question(turn % 5);
        let least = |budget: usize| {
            let (mut left, mut usage) = (budget, ResourceUsage::new(Resources::default()));
            let found = q.least(&mut left, &mut usage).unwrap();
            (found.map(|c| c.0), budget - left)
        };
        let (found, work) = least(usize::MAX);
        assert_eq!(least(work), (found, work), "{turn}");
        let less = d.roll(work.max(1));
        if less < work {
            assert_eq!(least(less), (Err(EXHAUSTED.into()), less), "{turn}");
            short += 1;
        }
    }
    assert!(short > 100, "{short}");
}

/// Only the very same drawing has the name that was kept for it.
#[test]
fn a_kept_name_is_for_the_same_drawing() {
    let one = Net::different(&[3; 4], &[vec![0, 1, 2]]);
    let other = Net::different(&[3; 4], &[vec![0, 1, 3]]);
    let mut drawn = Drawn::default();
    assert_eq!(drawn.find(&one), None);
    drawn.keep([1].into(), 1 << 12);
    assert_eq!(drawn.find(&one).as_deref(), Some(&[1][..]));
    assert_eq!(drawn.find(&other), None);
    // One without room takes nothing, and the others go.
    drawn.keep([2].into(), 8);
    assert_eq!((drawn.find(&one), drawn.bytes), (None, 0));
    // Where hardly any come back, none is kept.
    (0..256).for_each(|_| assert_eq!(drawn.find(&other), None));
    drawn.keep([2].into(), 1 << 12);
    assert_eq!((drawn.find(&other), drawn.bytes), (None, 0));
}

/// Factors of either sign, some of them zero, several for one unknown.
#[test]
fn products_add_up_to_what_a_list_has() {
    let mut d = Dice(5);
    for turn in 0..400 {
        let q = d.question(turn % 5);
        let mut factor = |_| {
            let v = d.roll(q.sizes.len());
            let list = (0..q.sizes[v]).map(|_| d.roll(9) as i64 - 3).collect();
            (v as u32, list, 1 + d.roll(3) as u32)
        };
        let mut lists: Vec<Vec<Factor>> = vec![vec![]];
        lists.extend((1..6).map(|k| (0..k).map(&mut factor).collect()));
        let mut real = vec![Int::from(0); lists.len()];
        allowed(&q, |at| {
            for (sum, of) in real.iter_mut().zip(&lists) {
                let one = |f: &Factor| Int::from(f.1[at[f.0 as usize]]).pow(f.2);
                *sum += of.iter().map(one).product::<Int>();
            }
        });
        let (mut left, mut usage) = (usize::MAX, ResourceUsage::new(Resources::default()));
        let found = q.products(&lists, &mut left, &mut usage);
        assert_eq!(found, Some(Ok(real)), "{turn} {:?} {:?}", q.sizes, q.forms);
    }
}

/// Together with the labels, the sum of one group says what the other adds up
/// to. That is news to a part without the first group, if it has no solution.
#[test]
fn groups_of_labels_have_the_sums_a_recurrence_has() {
    let (mut d, mut stops) = (Dice(11), [0; 2]);
    for (n, k) in [(8, 3), (12, 6), (13, 5), (20, 10)] {
        // The choices of c labels below n that add up to s.
        let top = n * (n - 1) / 2;
        let mut some = vec![vec![0u64; top + 1]; k + 1];
        some[0][0] = 1;
        for label in 0..n {
            for c in (0..k).rev() {
                for s in 0..=top - label {
                    some[c + 1][s + label] += some[c][s];
                }
            }
        }
        let read = |v: usize| Step::Read(v as u32, (0..n as i64).collect());
        let sum = |of: std::ops::Range<usize>, rhs: usize| {
            let mut steps: Vec<Step> = of.clone().map(read).collect();
            steps.push(Step::Sum(0, (0..of.len() as u32).map(|i| (1, i)).collect()));
            Form::new(Op::Equal, rhs as i64, compact(steps, of.len() as u32))
        };
        for t in (0..=top).filter(|t| n < 20 || *t == top / 2) {
            let q = Question {
                sizes: vec![n; n],
                target: vec![read(0)],
                forms: vec![sum(0..k, t), sum(k..n, top - t)],
                distinct: vec![(0..n).map(|v| vec![read(v)]).collect()],
                ..Question::default()
            };
            let orders = (1..=k).chain(1..=n - k).map(Nat::from).product::<Nat>();
            for way in [None, Some(CASES)] {
                let count = by::<Nat>(&q, way, &mut d, &mut stops).unwrap();
                assert_eq!(count, &orders * some[k][t], "{n} {k} {t} {way:?}");
            }
        }
    }
}

/// Long chains of equations are combined again and again. Nearly all of them
/// hold for one hidden choice, and some contradict the others.
#[test]
fn many_equations_have_the_solutions_a_list_has() {
    let (mut d, mut none, mut stops) = (Dice(7), 0, [0; 2]);
    for turn in 0..600 {
        let size = 2 + d.roll(3);
        let n = [13, 8, 6][size - 2];
        let hidden: Vec<usize> = (0..n).map(|_| d.roll(size)).collect();
        let (shape, wide, clash) = (d.roll(3), 2 + d.roll(n - 2), d.roll(5) == 0);
        let count = [n - wide + 1, n, 2 + d.roll(n)][shape];
        let rows: Vec<(Vec<(usize, i64)>, i64)> = (0..count)
            .map(|i| {
                let terms: Vec<(usize, i64)> = if shape < 2 {
                    (i..i + wide).map(|v| (v % n, 1)).collect()
                } else {
                    let count = 1 + d.roll(5);
                    let of = d.some(n, count);
                    of.into_iter()
                        .map(|v| (v, [1, 1, -1, 2, -4][d.roll(5)]))
                        .collect()
                };
                let sum: i64 = terms.iter().map(|&(v, k)| k * hidden[v] as i64).sum();
                (terms, sum + i64::from(clash && d.roll(3) == 0))
            })
            .collect();
        let mut q = Question {
            sizes: vec![size; n],
            target: d.steps(&vec![size; n]),
            ..Question::default()
        };
        for (terms, rhs) in &rows {
            let read = |t: &(usize, i64)| Step::Read(t.0 as u32, (0..size as i64).collect());
            let mut steps: Vec<Step> = terms.iter().map(read).collect();
            let sum = terms.iter().zip(0..).map(|(t, i)| (t.1, i)).collect();
            steps.push(Step::Sum(0, sum));
            let last = steps.len() as u32 - 1;
            q.forms
                .push(Form::new(Op::Equal, *rhs, compact(steps, last)));
        }
        let holds = |k: usize| {
            let at = |v: usize| (k / size.pow(v as u32) % size) as i64;
            (rows.iter()).all(|(ts, rhs)| ts.iter().map(|&(v, k)| k * at(v)).sum::<i64>() == *rhs)
        };
        let listed = Nat::from((0..size.pow(n as u32)).filter(|&k| holds(k)).count());
        none += usize::from(listed == Nat::from(0u8));
        for way in [None, Some(CASES), Some(LINE)] {
            let count = by::<Nat>(&q, way, &mut d, &mut stops);
            let right = count.as_ref().is_none_or(|c| *c == listed);
            assert!(
                right,
                "{turn} {way:?} {count:?} not {listed} {size} {rows:?}"
            );
        }
    }
    assert!(none > 20, "{none}");
}

/// Lists that rise, fall or do neither, by their order and in full.
#[test]
fn the_order_of_a_list_says_what_all_of_it_says() {
    let mut d = Dice(13);
    for turn in 0..3000 {
        let n = 1 + d.roll(128);
        let mut xs: Vec<i64> = (0..n).map(|_| d.roll(40) as i64 - 20).collect();
        if turn % 3 < 2 {
            xs.sort_unstable();
        }
        if turn % 3 == 1 {
            xs.reverse();
        }
        let list = List::from(&xs[..]);
        let set = |of: Vec<usize>| of.iter().fold(0, |m: Mask, i| m | 1 << i);
        let m = set((0..n).filter(|_| d.roll(3) > 0).collect());
        let own: Vec<i64> = bits(m).map(|i| xs[i]).collect();
        let low = own.iter().min().map_or(i64::MAX, |x| *x);
        let high = own.iter().max().map_or(i64::MIN, |x| *x);
        assert_eq!(list.ends(m), (low, high), "{xs:?} {m}");
        let rhs = d.roll(44) as i64 - 22;
        for op in [Op::AtMost, Op::Equal, Op::Differ] {
            let good = set(bits(m).filter(|&i| op.holds(xs[i], rhs)).collect());
            assert_eq!(op.within(&list, m, rhs), good, "{op:?} {rhs} {xs:?} {m}");
        }
    }
}
