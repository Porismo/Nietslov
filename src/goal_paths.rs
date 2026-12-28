//! Points, and pairs of them that conditions choose. `joined(1..4, 1-2 if
//! a=1, 2-3)` asks that the chosen pairs lead from each listed point to every
//! other one, `loop_free(1->2 if a=1, 2->1)` that they close no loop. A pair
//! `a->b` can only be passed in that direction.
use super::{model, space, Graph, Id, Result, LIMIT, SYNTAX};
use indexmap::IndexSet;
use num_traits::Zero;

#[derive(Clone)]
pub(super) struct Paths {
    pub joined: bool,
    pub directed: bool,
    /// The points as the question names them. All else counts from zero.
    pub names: Vec<i64>,
    pub needed: Vec<bool>,
    /// Two points and the node that is one if the pair is chosen and else
    /// zero. Without a node the pair is always there.
    pub pairs: Vec<(u32, u32, Option<Id>)>,
    /// It belongs to the event of a probability, not to what is given.
    pub event: bool,
}

const PAIRS: usize = 65536;

impl Graph {
    /// None: the text is no condition of this kind.
    pub(super) fn paths(&mut self, s: &str, symbols: &model::Symbols) -> Result<Option<Paths>> {
        let Some((kind, body)) = (s.trim().strip_suffix(')')).and_then(|s| s.split_once('('))
        else {
            return Ok(None);
        };
        let joined = match kind.trim() {
            "joined" => true,
            "loop_free" => false,
            _ => return Ok(None),
        };
        let mut names = IndexSet::new();
        let mut rest = body.trim_start();
        if joined {
            let end = match rest.find(']') {
                Some(i) if rest.starts_with('[') => i + 1,
                _ => rest.find(',').unwrap_or(rest.len()),
            };
            let (points, pairs) = rest.split_at(end);
            names.extend(space::values_with_limit(points.trim(), 4096)?);
            rest = pairs.trim_start();
            if !rest.is_empty() {
                rest = rest.strip_prefix(',').ok_or(SYNTAX)?;
            }
        }
        let count = names.len();
        let pairs = match rest.trim() {
            "" => vec![],
            pairs => space::parts(pairs, ',')?,
        };
        if pairs.len() > PAIRS {
            return Err(LIMIT.into());
        }
        let mut ways = vec![];
        for pair in pairs {
            let (ends, when) = match pair.split_once(" if ") {
                Some((ends, when)) => (ends, Some(when)),
                None => (pair, None),
            };
            let (ends, arrow) = match ends.split_once("->") {
                Some(ends) => (ends, true),
                None => (ends.split_once('-').ok_or(SYNTAX)?, false),
            };
            let mut point = |s: &str| {
                let s = s.trim();
                let plain = s.bytes().all(|b| b.is_ascii_digit());
                let n = s.parse::<i64>().ok().filter(|_| plain).ok_or(SYNTAX)?;
                Ok::<_, String>(names.insert_full(n).0 as u32)
            };
            let (a, b) = (point(ends.0)?, point(ends.1)?);
            let when = when.map(|w| self.test(w, symbols)).transpose()?;
            ways.push((a, b, when, arrow));
        }
        let directed = ways.iter().any(|w| w.3);
        if directed && !joined && ways.iter().any(|w| !w.3) {
            return Err("loop_free needs pairs of one kind".into());
        }
        let mut pairs = Vec::with_capacity(ways.len());
        for (a, b, when, arrow) in ways {
            pairs.push((a, b, when));
            if directed && !arrow {
                pairs.push((b, a, when));
            }
        }
        Ok(Some(Paths {
            joined,
            directed,
            needed: (0..names.len()).map(|i| i < count).collect(),
            names: names.into_iter().collect(),
            pairs,
            event: false,
        }))
    }
}

impl Paths {
    /// Check one choice by walking, without anything the search uses.
    pub(super) fn hold<T: Zero>(&self, out: &[T]) -> bool {
        let n = self.needed.len();
        let mut chosen: Vec<(usize, usize)> = (self.pairs.iter())
            .filter(|p| p.2.is_none_or(|i| !out[i].is_zero()))
            .map(|p| (p.0 as usize, p.1 as usize))
            .collect();
        if self.joined {
            let from = |chosen: &[(usize, usize)], s: usize| {
                let mut seen = vec![false; n];
                seen[s] = true;
                let mut stack = vec![s];
                while let Some(v) = stack.pop() {
                    for &(a, b) in chosen {
                        for (a, b) in [(a, b), (b, a)] {
                            if a == v && !seen[b] {
                                seen[b] = true;
                                stack.push(b);
                            }
                            if self.directed {
                                break;
                            }
                        }
                    }
                }
                seen
            };
            let all = |seen: Vec<bool>| self.needed.iter().zip(seen).all(|(n, s)| s || !n);
            let Some(s) = self.needed.iter().position(|n| *n) else {
                return true;
            };
            let there = all(from(&chosen, s));
            chosen.iter_mut().for_each(|(a, b)| std::mem::swap(a, b));
            return there && all(from(&chosen, s));
        }
        // Take away points that no loop can use until none is left.
        loop {
            let into = |p: usize| chosen.iter().filter(|c| c.1 == p).count();
            let from = |p: usize| chosen.iter().filter(|c| c.0 == p).count();
            let loose = |p: usize| {
                let (i, o) = (into(p), from(p));
                i + o > 0
                    && if self.directed {
                        i == 0 || o == 0
                    } else {
                        i + o == 1
                    }
            };
            let Some(p) = (0..n).find(|&p| loose(p)) else {
                return chosen.is_empty();
            };
            chosen.retain(|&(a, b)| a != p && b != p);
        }
    }
}

impl super::Drawn {
    /// Can these values be taken from different places of the list?
    pub(super) fn hold(&self, list: &[i64], x: &[i128]) -> bool {
        let mut list: Vec<i128> = list.iter().map(|&v| v.into()).collect();
        let mut from = 0;
        self.axes.iter().all(|&i| {
            let Some(p) = list[from..].iter().position(|&v| v == x[i]) else {
                return false;
            };
            if self.ordered {
                from += p + 1;
            } else {
                list.swap_remove(p);
            }
            true
        })
    }
}
