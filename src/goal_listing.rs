//! Visit every choice and compute with exact fractions of any size. For
//! numbers that are too large for the search.
use super::{assignment, compare, exact, Domain, Goal, Graph, Measure, Node, Problem, OVERFLOW};
use crate::{goal::Answer, Int, Nat, Rational as Q, Result};
use num_traits::{One, Zero};

/// What was found so far.
struct Tally {
    count: Nat,
    weight: Q,
    sum: Q,
    best: Option<(Q, Vec<i128>)>,
}

impl Graph {
    pub(super) fn listed(&self, p: &Problem, left: &mut usize) -> Result<Answer> {
        if !self.alike.is_empty() {
            return Err(OVERFLOW.into());
        }
        let mut lists: Vec<&[i64]> = vec![];
        for d in &self.domains {
            let Domain::Finite(xs) = d else {
                return Err(OVERFLOW.into());
            };
            lists.push(xs);
        }
        // An unknown that nothing reads only multiplies.
        let mut read = vec![false; lists.len()];
        for n in &self.nodes {
            n.args(|i| {
                if let Node::Var(j) = self.nodes[i] {
                    read[j] = true;
                }
            });
        }
        let ends = self.rows.iter().flat_map(|r| [r.0, r.2]);
        let paths = (self.paths.iter()).flat_map(|l| l.pairs.iter().filter_map(|q| q.2));
        for i in ends
            .chain(paths)
            .chain(self.distinct.iter().copied())
            .chain([self.target])
        {
            if let Node::Var(j) = self.nodes[i] {
                read[j] = true;
            }
        }
        let mut block = vec![None; lists.len()];
        for d in &self.drawn {
            for &j in &d.axes {
                block[j] = Some(d);
                read[j] = true;
            }
        }
        let mut times = Nat::one();
        let mut idle_weight = Q::one();
        let weighted = self.has_weights();
        for ((idx, list), &is_read) in lists.iter_mut().enumerate().zip(&read) {
            if !is_read {
                times *= list.len();
                if weighted {
                    if let Some(ws) = &self.weights[idx] {
                        idle_weight *= ws.iter().cloned().sum::<Q>();
                    } else {
                        idle_weight *= Q::from_integer(list.len().into());
                    }
                }
                *list = &list[..1];
            }
        }
        let mut t = Tally {
            count: Nat::zero(),
            weight: Q::zero(),
            sum: Q::zero(),
            best: None,
        };
        // The last unknown changes slowest, so of equally good choices the
        // first one met has the smallest places.
        let n = lists.len();
        let mut at = vec![0; n];
        let mut i = n;
        // Unknowns from `i` on have a place. Move on with the one before.
        let mut fresh = true;
        loop {
            if i == 0 {
                self.weigh(p, &lists, &at, &read, &times, &idle_weight, &mut t)?;
                fresh = false;
            }
            if fresh {
                i -= 1;
                at[i] = 0;
            } else {
                at[i] += 1;
            }
            while i < n && at[i] == lists[i].len() {
                i += 1;
                if i < n {
                    at[i] += 1;
                }
            }
            if i == n {
                break;
            }
            *left = left.checked_sub(1).ok_or("budget exhausted")?;
            fresh = block[i].is_none_or(|d| {
                let later = d.axes.iter().filter(|&&j| j > i);
                later.into_iter().all(|&j| {
                    if d.ordered {
                        at[i] < at[j]
                    } else {
                        at[i] != at[j]
                    }
                })
            });
        }
        self.told(p, t)
    }

    /// Check the conditions at one choice and add what is asked.
    #[allow(clippy::too_many_arguments)]
    fn weigh(
        &self,
        p: &Problem,
        lists: &[&[i64]],
        at: &[usize],
        read: &[bool],
        times: &Nat,
        idle_weight: &Q,
        t: &mut Tally,
    ) -> Result<()> {
        let x: Vec<i128> = (lists.iter().zip(at))
            .map(|(xs, &k)| xs[k].into())
            .collect();
        let out = exact(&self.nodes, &x)?;
        let (given, event) = match self.measure {
            Some(Measure::Probability(k)) => self.rows.split_at(k),
            _ => (&self.rows[..], &[][..]),
        };
        let met = |rows: &[(usize, &'static str, usize)], event: bool| {
            rows.iter().all(|&(i, op, j)| compare(op, &out[i], &out[j]))
                && (self.paths.iter()).all(|l| l.event != event || l.hold(&out))
        };
        if !met(given, false) || !self.differ(&out) {
            return Ok(());
        }
        t.count += times;
        let w = if self.has_weights() {
            let mut w = idle_weight.clone();
            for (idx, (&pos, &is_read)) in at.iter().zip(read).enumerate() {
                if is_read {
                    if let Some(ws) = &self.weights[idx] {
                        w *= &ws[pos];
                    }
                }
            }
            w
        } else {
            Q::from_integer(Int::from(times.clone()))
        };
        t.weight += &w;
        let worth = match self.measure {
            Some(Measure::Probability(_)) => Q::from_integer(u8::from(met(event, true)).into()),
            _ => out[self.target].clone(),
        };
        if let Some(Measure::Same) = self.measure {
            let (v, _) = t.best.get_or_insert_with(|| (worth.clone(), vec![]));
            if *v != worth {
                return Err("quantity varies".into());
            }
        }
        match p.task {
            Goal::Minimum | Goal::Maximum => {
                let better = t.best.as_ref().is_none_or(|(v, _)| match p.task {
                    Goal::Minimum => worth < *v,
                    _ => worth > *v,
                });
                if better {
                    t.best = Some((worth, x));
                }
            }
            _ => t.sum += worth * w,
        }
        Ok(())
    }

    fn told(&self, p: &Problem, t: Tally) -> Result<Answer> {
        let value = |v: Q| {
            Ok(Answer::Value {
                value: v.to_string(),
            })
        };
        match (p.task, self.measure, t.best) {
            (Goal::Count, ..) => Ok(Answer::Count {
                count: t.count.to_string(),
            }),
            (_, Some(Measure::Sum), _) => value(t.sum),
            (_, Some(_), _) if !t.weight.is_zero() => value(t.sum / t.weight),
            (_, _, Some((v, x))) if self.witness => Ok(assignment(p, v.to_string(), &x, None)),
            (_, _, Some((v, _))) => value(v),
            _ if self.witness => Ok(Answer::Empty),
            _ => Err(super::choices::EMPTY.into()),
        }
    }
}
