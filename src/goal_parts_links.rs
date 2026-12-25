//! Points, and pairs of them that unknowns choose. The chosen pairs have
//! to join all the needed points, or must not close a loop.
use super::{add, Con, Field, List, Mask, Op, Out, Rc, Row};

/// The pair `a`, `b` is chosen while unknown `by` takes a position in `yes`.
#[derive(Clone, Debug)]
pub(crate) struct Link {
    pub a: u32,
    pub b: u32,
    pub by: u32,
    pub yes: Mask,
}
#[derive(Clone, Debug)]
pub(crate) struct Links {
    pub joined: bool,
    pub needed: Vec<bool>,
    pub pairs: Vec<Link>,
}

fn top(root: &mut [usize], mut i: usize) -> usize {
    while root[i] != i {
        root[i] = root[root[i]];
        i = root[i];
    }
    i
}

impl Links {
    /// Points joined for good become one. What is left falls apart at
    /// points that every connection between two sides has to pass.
    pub(super) fn revise(self: &Rc<Self>, f: &mut Field, out: &mut Out) -> bool {
        let n = self.needed.len();
        let mut root: Vec<usize> = (0..n).collect();
        let mut open = vec![];
        for l in &self.pairs {
            let m = f.get(l.by);
            if m & l.yes == 0 {
                continue;
            }
            if m & !l.yes != 0 {
                open.push(l);
                continue;
            }
            let (a, b) = (top(&mut root, l.a as usize), top(&mut root, l.b as usize));
            if a != b {
                root[a] = b;
            } else if !self.joined {
                return false;
            }
        }
        let mut near: Vec<Vec<(usize, usize)>> = vec![vec![]; n];
        let mut ends = Vec::with_capacity(open.len());
        for (e, l) in open.iter().enumerate() {
            let (a, b) = (top(&mut root, l.a as usize), top(&mut root, l.b as usize));
            ends.push((a, b));
            if a != b {
                near[a].push((b, e));
                near[b].push((a, e));
            } else if !self.joined && !f.keep(l.by, !l.yes) {
                return false;
            }
        }
        let mut need = vec![0usize; n];
        for i in 0..n {
            if self.needed[i] {
                need[top(&mut root, i)] = 1;
            }
        }
        let total: usize = need.iter().sum();
        if self.joined && total < 2 {
            return true;
        }
        let mut walk = Walk {
            near: &near,
            order: vec![0; n],
            low: vec![0; n],
            time: 0,
            edges: vec![],
        };
        let starts: Vec<usize> = if self.joined {
            need.iter().position(|&k| k > 0).into_iter().collect()
        } else {
            (0..n).collect()
        };
        for s in starts {
            if walk.order[s] > 0 {
                continue;
            }
            let mut blocks = vec![];
            walk.from(s, |u, block| blocks.push((u, block)));
            for (u, block) in blocks {
                // Needed points on the far side of a point count at it.
                let mut points: Vec<usize> = vec![u];
                for &e in &block {
                    for p in [ends[e].0, ends[e].1] {
                        if !points.contains(&p) {
                            points.push(p);
                        }
                    }
                }
                let beyond: usize = points[1..].iter().map(|&p| need[p]).sum();
                if self.joined {
                    let wanted: Vec<bool> = points
                        .iter()
                        .map(|&p| if p == u { total > beyond } else { need[p] > 0 })
                        .collect();
                    need[u] += beyond;
                    if wanted.iter().filter(|w| **w).count() < 2 {
                        continue;
                    }
                    if !self.block(&points, wanted, &block, &open, &ends, f, out) {
                        return false;
                    }
                } else if block.len() > 1 {
                    let wanted = vec![false; points.len()];
                    if !self.block(&points, wanted, &block, &open, &ends, f, out) {
                        return false;
                    }
                }
            }
            if self.joined && need[s] < total {
                return false;
            }
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn block(
        &self,
        points: &[usize],
        needed: Vec<bool>,
        block: &[usize],
        open: &[&Link],
        ends: &[(usize, usize)],
        f: &mut Field,
        out: &mut Out,
    ) -> bool {
        if points.len() == 2 {
            // Two points: at least one of the pairs, or at most one.
            let sign = if self.joined { -1 } else { 1 };
            let mut terms: Vec<(u32, List)> = vec![];
            for &e in block {
                let l = open[e];
                let xs = (0..128).map(|p| sign * (l.yes >> p & 1) as i64).collect();
                add(&mut terms, l.by, xs);
            }
            let (op, rhs) = (Op::AtMost, sign);
            let implied = false;
            return Rc::new(Row {
                op,
                implied,
                rhs,
                terms,
            })
            .revise(f, out);
        }
        let at = |p: usize| points.iter().position(|&q| q == p).unwrap() as u32;
        let pairs = block.iter().map(|&e| Link {
            a: at(ends[e].0),
            b: at(ends[e].1),
            ..open[e].clone()
        });
        out.cons.push(Con::Links(Rc::new(Links {
            joined: self.joined,
            needed,
            pairs: pairs.collect(),
        })));
        true
    }

    pub(super) fn renamed(&self, out: u32, by: u32, pull: &impl Fn(Mask) -> Mask) -> Links {
        let mut l = self.clone();
        for p in l.pairs.iter_mut().filter(|p| p.by == out) {
            p.by = by;
            p.yes = pull(p.yes);
        }
        l
    }
}

/// Walk along the pairs and cut the walk into blocks. No single point
/// separates a block.
struct Walk<'a> {
    near: &'a [Vec<(usize, usize)>],
    order: Vec<usize>,
    low: Vec<usize>,
    time: usize,
    edges: Vec<usize>,
}
impl Walk<'_> {
    fn enter(&mut self, v: usize) {
        self.time += 1;
        self.order[v] = self.time;
        self.low[v] = self.time;
    }
    fn from(&mut self, s: usize, mut found: impl FnMut(usize, Vec<usize>)) {
        self.enter(s);
        let mut stack = vec![(s, usize::MAX, 0)];
        while let Some((v, from, i)) = stack.last_mut() {
            let (v, from) = (*v, *from);
            if let Some(&(w, e)) = self.near[v].get(*i) {
                *i += 1;
                if e == from {
                    continue;
                }
                if self.order[w] == 0 {
                    self.edges.push(e);
                    self.enter(w);
                    stack.push((w, e, 0));
                } else if self.order[w] < self.order[v] {
                    self.edges.push(e);
                    self.low[v] = self.low[v].min(self.order[w]);
                }
                continue;
            }
            stack.pop();
            if let Some(&(u, _, _)) = stack.last() {
                self.low[u] = self.low[u].min(self.low[v]);
                if self.low[v] >= self.order[u] {
                    let at = self.edges.iter().rposition(|&e| e == from).unwrap();
                    found(u, self.edges.split_off(at));
                }
            }
        }
    }
}
