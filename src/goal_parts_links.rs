//! Points, and pairs of them that unknowns choose. The chosen pairs have
//! to join all the needed points, or must not close a loop. A directed pair
//! can only be passed from `a` to `b`.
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
    pub directed: bool,
    pub needed: Vec<bool>,
    pub pairs: Vec<Link>,
    /// Pairs that are chosen in any case.
    pub fixed: Vec<(u32, u32)>,
}

/// A directed pair, chosen unless it still depends on an unknown.
#[derive(Clone)]
struct Arc {
    a: usize,
    b: usize,
    by: Option<(u32, Mask)>,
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
        if self.directed {
            return self.arcs(f, out);
        }
        let n = self.needed.len();
        let mut root: Vec<usize> = (0..n).collect();
        let mut open = vec![];
        for &(a, b) in &self.fixed {
            let (a, b) = (top(&mut root, a as usize), top(&mut root, b as usize));
            if a != b {
                root[a] = b;
            } else if !self.joined {
                return false;
            }
        }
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
            return Rc::new(Row::new(Op::AtMost, false, sign, terms)).revise(f, out);
        }
        let at = |p: usize| points.iter().position(|&q| q == p).unwrap() as u32;
        let pairs = block.iter().map(|&e| Link {
            a: at(ends[e].0),
            b: at(ends[e].1),
            ..open[e].clone()
        });
        out.cons.push(Con::Links(Rc::new(Links {
            joined: self.joined,
            directed: false,
            needed,
            pairs: pairs.collect(),
            fixed: vec![],
        })));
        true
    }

    /// The same for directed pairs. Points that reach each other for good
    /// become one. Only pairs between points that could still reach each
    /// other matter.
    fn arcs(&self, f: &mut Field, out: &mut Out) -> bool {
        let n = self.needed.len();
        let mut needed = self.needed.clone();
        let sure = self.fixed.iter().map(|&(a, b)| Arc {
            a: a as usize,
            b: b as usize,
            by: None,
        });
        let open = self.pairs.iter().map(|l| Arc {
            a: l.a as usize,
            b: l.b as usize,
            by: Some((l.by, l.yes)),
        });
        let mut arcs: Vec<Arc> = sure.chain(open).collect();
        loop {
            arcs.retain_mut(|x| {
                let Some((v, yes)) = x.by else { return true };
                let m = f.get(v);
                if m & !yes == 0 {
                    x.by = None;
                }
                m & yes != 0
            });
            let part = strong(n, &arcs, |_| true);
            let one = strong(n, &arcs, |x| x.by.is_none());
            let merged = (0..n).any(|p| one[p] != p);
            if self.joined {
                arcs.iter_mut()
                    .for_each(|x| (x.a, x.b) = (one[x.a], one[x.b]));
                for p in (0..n).filter(|&p| one[p] != p) {
                    needed[one[p]] |= std::mem::take(&mut needed[p]);
                }
                let mut homes = (0..n).filter(|&p| needed[p]).map(|p| part[p]);
                let Some(home) = homes.next() else {
                    return true;
                };
                let mut others = homes.peekable();
                if others.peek().is_none() {
                    return true;
                }
                if others.any(|p| p != home) {
                    return false;
                }
                arcs.retain(|x| x.a != x.b && part[x.a] == home && part[x.b] == home);
            } else {
                if merged || arcs.iter().any(|x| x.by.is_none() && x.a == x.b) {
                    return false;
                }
                arcs.retain(|x| part[x.a] == part[x.b]);
            }
            let far = reach(n, &arcs);
            let mut stable = !merged;
            if !self.joined {
                for x in &arcs {
                    let Some((v, yes)) = x.by else { continue };
                    if x.a == x.b || far[x.b][x.a] {
                        stable = false;
                        if !f.keep(v, !yes) {
                            return false;
                        }
                    }
                }
            }
            // What a chosen way says already need not be said again.
            let count = arcs.len();
            let mut seen: Vec<(usize, usize)> = vec![];
            let ways: Vec<(usize, usize)> = (arcs.iter())
                .filter(|x| x.by.is_none())
                .map(|x| (x.a, x.b))
                .collect();
            arcs.retain(|x| {
                if x.by.is_some() {
                    return !far[x.a][x.b];
                }
                let around = |&(a, c): &(usize, usize)| a == x.a && c != x.b && far[c][x.b];
                let new = !seen.contains(&(x.a, x.b));
                seen.push((x.a, x.b));
                new && !ways.iter().any(around)
            });
            stable &= arcs.len() == count;
            for (p, &needed) in needed.iter().enumerate().take(n) {
                for into in [true, false] {
                    let here = |x: &&Arc| if into { x.b == p } else { x.a == p };
                    let mut at = arcs.iter().filter(here);
                    let Some(first) = at.next() else { continue };
                    if self.joined && needed {
                        // Some pair has to lead here, and some away.
                        let Some((v, mut some)) = first.by else {
                            continue;
                        };
                        let alone = at.all(|x| {
                            let own = x.by.filter(|b| b.0 == v);
                            some |= own.map_or(0, |b| b.1);
                            own.is_some()
                        });
                        if alone && f.get(v) & !some != 0 {
                            stable = false;
                            if !f.keep(v, some) {
                                return false;
                            }
                        }
                    } else if !self.joined && first.by.is_none() && at.next().is_none() {
                        // Every loop through here takes this pair.
                        let (a, b) = (first.a, first.b);
                        arcs.retain(|x| (x.a, x.b) != (a, b));
                        for x in &mut arcs {
                            for e in [&mut x.a, &mut x.b] {
                                *e = if *e == p { a + b - p } else { *e };
                            }
                        }
                        stable = false;
                        break;
                    }
                }
            }
            if stable && self.joined {
                // Dominator-tree strong-bridge forcing (Lengauer-Tarjan 1979 /
                // Cooper-Harvey-Kennedy 2001): find all single-arc strong bridges
                // in O(n + m) for arbitrary graph sizes, and filter multi-arc
                // variable candidates to those hitting a forward/reverse spanning
                // arborescence before testing strong connectivity.
                if let Some(root) = (0..n).find(|&p| needed[p]) {
                    let forced = strong_bridge_candidates(n, &arcs, &needed, root, f);
                    for (v, yes) in forced {
                        if f.get(v) & !yes != 0 {
                            stable = false;
                            if !f.keep(v, yes) {
                                return false;
                            }
                        }
                    }
                }
            }
            if stable {
                break;
            }
        }
        let part = strong(n, &arcs, |_| true);
        let mut homes: Vec<usize> = arcs.iter().map(|x| part[x.a]).collect();
        homes.sort_unstable();
        homes.dedup();
        if self.joined && homes.is_empty() {
            return false;
        }
        for home in homes {
            let here = || arcs.iter().filter(|x| part[x.a] == home);
            if here().all(|x| x.by.is_none()) {
                if self.joined {
                    return false;
                }
                continue;
            }
            let mut points: Vec<usize> = here().flat_map(|x| [x.a, x.b]).collect();
            points.sort_unstable();
            points.dedup();
            let at = |p: usize| points.binary_search(&p).unwrap() as u32;
            out.cons.push(Con::Links(Rc::new(Links {
                joined: self.joined,
                directed: true,
                needed: points.iter().map(|&p| self.joined && needed[p]).collect(),
                pairs: (here())
                    .filter_map(|x| {
                        let (by, yes) = x.by?;
                        let (a, b) = (at(x.a), at(x.b));
                        Some(Link { a, b, by, yes })
                    })
                    .collect(),
                fixed: (here().filter(|x| x.by.is_none()))
                    .map(|x| (at(x.a), at(x.b)))
                    .collect(),
            })));
        }
        true
    }
}

/// Compute immediate dominators from `root` on directed graph `adj` via
/// iterative reverse-postorder intersection (Cooper-Harvey-Kennedy 2001).
/// Returns `(idom, rpo, tree_edges)` where `idom[v]` is the immediate dominator
/// of `v` (`usize::MAX` if unreachable), `rpo` is the reverse postorder list,
/// and `tree_edges` marks arc indices lying on the DFS spanning arborescence.
fn dominators(
    n: usize,
    arcs: &[Arc],
    root: usize,
    reverse: bool,
) -> (Vec<usize>, Vec<usize>, Vec<bool>) {
    let mut adj: Vec<Vec<(usize, usize)>> = vec![vec![]; n];
    let mut pred: Vec<Vec<usize>> = vec![vec![]; n];
    for (idx, x) in arcs.iter().enumerate() {
        let (u, w) = if reverse { (x.b, x.a) } else { (x.a, x.b) };
        adj[u].push((w, idx));
        pred[w].push(u);
    }
    let mut seen = vec![false; n];
    let mut post = Vec::with_capacity(n);
    let mut tree_edge = vec![false; arcs.len()];
    seen[root] = true;
    let mut stack = vec![(root, 0usize)];
    while let Some((v, i)) = stack.last_mut() {
        if let Some(&(w, e_idx)) = adj[*v].get(*i) {
            *i += 1;
            if !std::mem::replace(&mut seen[w], true) {
                tree_edge[e_idx] = true;
                stack.push((w, 0));
            }
        } else {
            post.push(*v);
            stack.pop();
        }
    }
    post.reverse();
    let rpo = post;
    let mut rpo_idx = vec![usize::MAX; n];
    for (pos, &v) in rpo.iter().enumerate() {
        rpo_idx[v] = pos;
    }
    let mut idom = vec![usize::MAX; n];
    idom[root] = root;
    let intersect = |mut a: usize, mut b: usize, idom: &[usize]| -> usize {
        while a != b {
            while rpo_idx[a] > rpo_idx[b] {
                a = idom[a];
            }
            while rpo_idx[b] > rpo_idx[a] {
                b = idom[b];
            }
        }
        a
    };
    let mut changed = true;
    while changed {
        changed = false;
        for &v in rpo.iter().skip(1) {
            let mut new_idom = usize::MAX;
            for &p in &pred[v] {
                if idom[p] != usize::MAX {
                    new_idom = if new_idom == usize::MAX {
                        p
                    } else {
                        intersect(p, new_idom, &idom)
                    };
                }
            }
            if new_idom != usize::MAX && idom[v] != new_idom {
                idom[v] = new_idom;
                changed = true;
            }
        }
    }
    (idom, rpo, tree_edge)
}

/// True if `anc` dominates `node` in the dominator tree `idom` rooted at `root`.
fn dom_is_ancestor(idom: &[usize], root: usize, anc: usize, mut node: usize) -> bool {
    while node != anc {
        if node == root || node == usize::MAX {
            return false;
        }
        let next = idom[node];
        if next == node {
            return false;
        }
        node = next;
    }
    true
}

/// Identify all open `(var, mask)` controls whose removal disconnects at least
/// one needed vertex from `root` in either `G` or `G^R`.
/// - Single-arc controls are decided in O(n + m) via forward & reverse dominator
///   trees without any Kosaraju re-runs (works for unbounded graph sizes).
/// - Multi-arc controls are filtered to those containing at least one spanning
///   arborescence edge before checking strong connectivity.
fn strong_bridge_candidates(
    n: usize,
    arcs: &[Arc],
    needed: &[bool],
    root: usize,
    f: &Field,
) -> Vec<(u32, Mask)> {
    let mut forced: Vec<(u32, Mask)> = Vec::new();

    // Count arcs per open `(v, yes)` control.
    let mut counts: Vec<((u32, Mask), usize)> = Vec::new();
    for x in arcs {
        if let Some(by) = x.by {
            match counts.iter_mut().find(|c| c.0 == by) {
                Some(entry) => entry.1 += 1,
                None => counts.push((by, 1)),
            }
        }
    }
    if counts.is_empty() {
        return forced;
    }

    let (idom_f, rpo_f, tree_f) = dominators(n, arcs, root, false);
    let (idom_r, rpo_r, tree_r) = dominators(n, arcs, root, true);

    // 1. Exact O(n + m) dominator-tree strong bridges (covers all single-arc
    //    bridges AND any single arc of a multi-arc control that is already a bridge).
    for (idom, rpo, rev) in [(&idom_f, &rpo_f, false), (&idom_r, &rpo_r, true)] {
        let mut sub_needed = needed.to_vec();
        for &v in rpo.iter().rev() {
            if v != root && idom[v] != usize::MAX && sub_needed[v] {
                sub_needed[idom[v]] = true;
            }
        }
        // For each vertex `w != root` with `sub_needed[w]`, count arcs `(u -> w)`
        // originating outside `w`'s dominator subtree. If exactly one exists, it
        // is a strong bridge!
        let mut incoming_count = vec![0u32; n];
        let mut incoming_arc = vec![usize::MAX; n];
        for (idx, x) in arcs.iter().enumerate() {
            let (u, w) = if rev { (x.b, x.a) } else { (x.a, x.b) };
            if w == root || idom[u] == usize::MAX || !sub_needed[w] {
                continue;
            }
            if !dom_is_ancestor(idom, root, w, u) {
                incoming_count[w] = incoming_count[w].saturating_add(1);
                incoming_arc[w] = idx;
            }
        }
        for w in 0..n {
            if incoming_count[w] == 1 {
                if let Some(by) = arcs[incoming_arc[w]].by {
                    if !forced.contains(&by) {
                        forced.push(by);
                    }
                }
            }
        }
    }

    // 2. Multi-arc controls: only a control hitting a forward or reverse spanning
    //    arborescence edge can break strong connectivity among needed vertices.
    if n <= 128 {
        let mut multi_hits: Vec<(u32, Mask)> = Vec::new();
        for (idx, x) in arcs.iter().enumerate() {
            if !(tree_f[idx] || tree_r[idx]) {
                continue;
            }
            let Some(by) = x.by else { continue };
            if forced.contains(&by) || f.get(by.0) & !by.1 == 0 {
                continue;
            }
            let is_multi = counts.iter().any(|&(k, cnt)| k == by && cnt > 1);
            if is_multi && !multi_hits.contains(&by) {
                multi_hits.push(by);
            }
        }
        for (v, yes) in multi_hits.into_iter().take(64) {
            let without = strong(n, arcs, |x| x.by != Some((v, yes)));
            let mut homes = (0..n).filter(|&p| needed[p]).map(|p| without[p]);
            if let Some(first_home) = homes.next() {
                if homes.any(|h| h != first_home) && !forced.contains(&(v, yes)) {
                    forced.push((v, yes));
                }
            }
        }
    }
    forced
}

/// For each point one of those that it reaches and that reach it back.
fn strong(n: usize, arcs: &[Arc], with: impl Fn(&Arc) -> bool) -> Vec<usize> {
    let mut next = vec![vec![]; n];
    let mut back = vec![vec![]; n];
    for x in arcs.iter().filter(|x| with(x)) {
        next[x.a].push(x.b);
        back[x.b].push(x.a);
    }
    let mut seen = vec![false; n];
    let mut done = Vec::with_capacity(n);
    for s in 0..n {
        if std::mem::replace(&mut seen[s], true) {
            continue;
        }
        let mut stack = vec![(s, 0)];
        while let Some((v, i)) = stack.last_mut() {
            if let Some(&w) = next[*v].get(*i) {
                *i += 1;
                if !std::mem::replace(&mut seen[w], true) {
                    stack.push((w, 0));
                }
            } else {
                done.push(*v);
                stack.pop();
            }
        }
    }
    let mut part = vec![usize::MAX; n];
    for s in done.into_iter().rev() {
        if part[s] != usize::MAX {
            continue;
        }
        part[s] = s;
        let mut stack = vec![s];
        while let Some(v) = stack.pop() {
            for &w in &back[v] {
                if part[w] == usize::MAX {
                    part[w] = s;
                    stack.push(w);
                }
            }
        }
    }
    part
}

/// Which points a point reaches along pairs that are chosen for good.
fn reach(n: usize, arcs: &[Arc]) -> Vec<Vec<bool>> {
    let mut next = vec![vec![]; n];
    for x in arcs.iter().filter(|x| x.by.is_none()) {
        next[x.a].push(x.b);
    }
    (0..n)
        .map(|s| {
            let mut seen = vec![false; n];
            let mut stack = vec![s];
            while let Some(v) = stack.pop() {
                for &w in &next[v] {
                    if !std::mem::replace(&mut seen[w], true) {
                        stack.push(w);
                    }
                }
            }
            seen
        })
        .collect()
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
