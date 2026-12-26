//! Unknowns that a row fixes. A row that holds an unknown in one term c*y^k
//! alone, beside terms without it, gives that unknown as an exact root once
//! the rest of the row is known, so it is never listed. The other unknowns
//! are listed row by row, the row with the fewest unknowns still open first.
//! What a row allows is listed once and sorted by the unknowns it shares
//! with the rows before it, and every row is checked as soon as its
//! unknowns are known, so rows that share unknowns act as a join.
use super::super::{compare, Answer, Goal, Graph, Id, Node, Problem, Result, EXHAUSTED};
use super::{Row, Span, WIDEST};
use crate::goal::ResourceUsage;
use indexmap::IndexSet;
use num_integer::Roots;

/// The most choices that one row, or the unknowns no equation reads, may
/// list in one box.
const ROOM: i128 = 1 << 22;
/// So many rows at most.
const ROWS: usize = 1024;
/// So many rows listed in turn at most.
const BLOCKS: usize = 64;

/// Whether a box can be listed this way.
pub(super) enum Planned {
    /// Not in this box nor in a smaller one: a node that this way does not
    /// work out, or an unknown with an end missing that no row gives.
    Never,
    /// A row has too many choices in this box.
    Large,
    Ready(Plan),
}

/// c*y^k is the sum of the signed nodes.
#[derive(Clone)]
struct Root {
    var: usize,
    c: i128,
    k: u32,
    rest: Vec<(i128, Id)>,
    span: Span,
}

enum Step {
    /// The row holds. The nodes to work out first come with it.
    Holds(Row, Vec<Id>),
    /// The row gives an unknown.
    Gives(Root, Vec<Id>),
}

struct Block {
    /// Unknowns known before, by which the records are sorted.
    key: Vec<usize>,
    /// Unknowns that a record gives, after the key.
    gives: Vec<usize>,
    /// Unknowns listed to make the records, with their ends.
    list: Vec<(usize, i128, i128)>,
    /// Steps that make the records.
    own: Vec<Step>,
    /// Steps for each record, which read earlier unknowns too.
    after: Vec<Step>,
}

/// A row that could be listed next.
struct Next {
    /// Unknowns not known before, choices, and the row.
    rank: (usize, i128, usize),
    /// The unknown that the row gives, and the ones it lists.
    give: Option<usize>,
    list: Vec<usize>,
}

/// The records of a block one after another, and their order by key.
struct Table {
    cols: usize,
    flat: Vec<i128>,
    order: Vec<u32>,
}

impl Table {
    fn record(&self, i: u32) -> &[i128] {
        &self.flat[i as usize * self.cols..][..self.cols]
    }
}

pub(super) struct Plan {
    start: Vec<Step>,
    blocks: Vec<Block>,
    /// The nodes of the value and of the ones that have to differ.
    last: Vec<Id>,
}

impl Plan {
    /// So many choices are listed to make the records.
    pub(super) fn size(&self) -> i128 {
        let wide = |l: &(usize, i128, i128)| (l.2 - l.1 + 1).max(0);
        let all = self.blocks.iter().map(|b| {
            let wide = b.list.iter().map(wide);
            wide.fold(1, i128::saturating_mul)
        });
        all.fold(0, i128::saturating_add)
    }
}

/// Every node below the given ones, in the order they are worked out.
fn below(nodes: &IndexSet<Node>, tops: &[Id]) -> Vec<Id> {
    let mut seen = vec![false; nodes.len()];
    let mut todo = tops.to_vec();
    while let Some(i) = todo.pop() {
        if !std::mem::replace(&mut seen[i], true) {
            nodes[i].args(|a| todo.push(a));
        }
    }
    (0..nodes.len()).filter(|&i| seen[i]).collect()
}

/// The unknowns among the nodes.
fn unknowns(nodes: &IndexSet<Node>, order: &[Id]) -> Vec<usize> {
    let mut out: Vec<usize> = (order.iter())
        .filter_map(|&i| match nodes[i] {
            Node::Var(j) => Some(j),
            _ => None,
        })
        .collect();
    out.sort_unstable();
    out
}

/// The terms of a sum, with their signs.
fn terms(nodes: &IndexSet<Node>, top: Id) -> Vec<(i128, Id)> {
    let (mut out, mut todo) = (vec![], vec![(1, top)]);
    while let Some((sign, i)) = todo.pop() {
        match nodes[i] {
            Node::Binary('+', a, b) => todo.extend([(sign, b), (sign, a)]),
            Node::Binary('-', a, b) => todo.extend([(-sign, b), (sign, a)]),
            _ => out.push((sign, i)),
        }
    }
    out
}

/// The node as c*y^k, if it is one.
fn monomial(nodes: &IndexSet<Node>, mut i: Id) -> Option<(i128, usize, u32)> {
    let mut c: i128 = 1;
    loop {
        match nodes[i] {
            Node::Binary('*', a, b) => match (&nodes[a], &nodes[b]) {
                (Node::Num(n), _) => (c, i) = (c.checked_mul(*n)?, b),
                (_, Node::Num(n)) => (c, i) = (c.checked_mul(*n)?, a),
                _ => return None,
            },
            Node::Var(j) => return (c != 0).then_some((c, j, 1)),
            Node::Power(a, k) if k > 0 => {
                return match nodes[a] {
                    Node::Var(j) if c != 0 => Some((c, j, k)),
                    _ => None,
                }
            }
            _ => return None,
        }
    }
}

/// The unknowns that the row gives, each from all the others.
fn roots(nodes: &IndexSet<Node>, (l, op, r): Row, var: &[Id], span: &[Span]) -> Vec<Root> {
    let mut out: Vec<Root> = vec![];
    if op != "=" {
        return out;
    }
    let reads = |i: Id| unknowns(nodes, &below(nodes, &[i]));
    for (side, other) in [(l, r), (r, l)] {
        let terms = terms(nodes, side);
        let read: Vec<Vec<usize>> = terms.iter().map(|&(_, t)| reads(t)).collect();
        let beyond = reads(other);
        for (n, &(sign, t)) in terms.iter().enumerate() {
            let Some((c, j, k)) = monomial(nodes, t) else {
                continue;
            };
            let alone = !beyond.contains(&j)
                && (read.iter().enumerate()).all(|(m, r)| m == n || !r.contains(&j));
            // An even power has one root only where the unknown has no sign.
            let one = k % 2 == 1 || span[var[j]].0.is_some_and(|a| a >= 0);
            let Some(c) = c.checked_mul(sign).filter(|_| alone && one) else {
                continue;
            };
            if out.iter().all(|f| f.var != j) {
                let rest = (terms.iter().enumerate())
                    .filter(|&(m, _)| m != n)
                    .map(|(_, &(s, t))| (-s, t));
                out.push(Root {
                    var: j,
                    c,
                    k,
                    rest: [(1, other)].into_iter().chain(rest).collect(),
                    span: span[var[j]],
                });
            }
        }
    }
    out
}

/// The number of values from one end to the other.
fn width(s: Span) -> Option<i128> {
    match s {
        (Some(a), Some(b)) => b.checked_sub(a)?.checked_add(1).map(|w| w.max(0)),
        _ => None,
    }
}

struct Planner<'a> {
    nodes: &'a IndexSet<Node>,
    rows: &'a [Row],
    order: Vec<Vec<Id>>,
    reads: Vec<Vec<usize>>,
    roots: Vec<Vec<Root>>,
    done: Vec<bool>,
}

impl Planner<'_> {
    /// Steps for the rows that are ready with these unknowns known, and that
    /// read no others than `within`.
    fn ready(&mut self, known: &mut [bool], within: Option<&[usize]>, steps: &mut Vec<Step>) {
        loop {
            let mut more = false;
            for r in 0..self.rows.len() {
                let inside = |j: &usize| within.is_none_or(|w| w.contains(j));
                if self.done[r] || !self.reads[r].iter().all(inside) {
                    continue;
                }
                let open: Vec<usize> = (self.reads[r].iter().copied())
                    .filter(|&j| !known[j])
                    .collect();
                match open[..] {
                    [] => steps.push(Step::Holds(self.rows[r], self.order[r].clone())),
                    [y] => match self.roots[r].iter().find(|f| f.var == y) {
                        Some(f) => {
                            steps.push(self.gives(f.clone()));
                            known[y] = true;
                        }
                        None => continue,
                    },
                    _ => continue,
                }
                self.done[r] = true;
                more = true;
            }
            if !more {
                break;
            }
        }
    }

    fn gives(&self, f: Root) -> Step {
        let tops: Vec<Id> = f.rest.iter().map(|&(_, i)| i).collect();
        Step::Gives(f, below(self.nodes, &tops))
    }
}

impl Graph {
    /// How to list the box with these ranges, if it can be listed this way.
    pub(super) fn plan(&self, nodes: &IndexSet<Node>, rows: &[Row], span: &[Span]) -> Planned {
        let n = self.domains.len();
        let var = self.unknowns(nodes);
        let tops: Vec<Id> = (rows.iter().flat_map(|r| [r.0, r.2]))
            .chain([self.target])
            .chain(self.distinct.iter().copied())
            .collect();
        let worked = |i: &Id| {
            matches!(
                nodes[*i],
                Node::Var(_)
                    | Node::Num(_)
                    | Node::Power(..)
                    | Node::Binary('+' | '-' | '*' | '>' | '<', ..)
            )
        };
        if rows.len() > ROWS
            || !self.drawn.is_empty()
            || !self.paths.is_empty()
            || var.contains(&usize::MAX)
            || !below(nodes, &tops).iter().all(worked)
        {
            return Planned::Never;
        }
        let order: Vec<Vec<Id>> = rows.iter().map(|r| below(nodes, &[r.0, r.2])).collect();
        let mut p = Planner {
            nodes,
            rows,
            reads: order.iter().map(|o| unknowns(nodes, o)).collect(),
            roots: rows.iter().map(|&r| roots(nodes, r, &var, span)).collect(),
            order,
            done: vec![false; rows.len()],
        };
        let wide = |j: usize| width(span[var[j]]);
        let fits = |list: &[usize]| {
            let mut all: i128 = 1;
            for &j in list {
                match wide(j) {
                    Some(w) if w < WIDEST => all = all.saturating_mul(w),
                    _ => return false,
                }
            }
            all <= ROOM
        };
        let mut set = vec![false; n];
        let mut start = vec![];
        p.ready(&mut set, None, &mut start);
        let mut blocks = vec![];
        loop {
            // The row with the fewest unknowns still open, listing the fewest
            // choices, without the unknown it can give.
            let mut best: Option<Next> = None;
            let mut large = false;
            for r in (0..rows.len()).filter(|&r| !p.done[r] && rows[r].1 == "=") {
                let reads = &p.reads[r];
                let give = (p.roots[r].iter().map(|f| f.var))
                    .max_by_key(|&j| (wide(j).unwrap_or(i128::MAX), usize::MAX - j));
                let list: Vec<usize> = reads.iter().copied().filter(|&j| Some(j) != give).collect();
                if list.iter().any(|&j| wide(j).is_none()) {
                    continue;
                }
                if !fits(&list) {
                    large = true;
                    continue;
                }
                let open = (list.iter()).filter(|&&j| !set[j]).count();
                let cost = list.iter().map(|&j| wide(j).unwrap_or(1)).product::<i128>();
                let rank = (open, cost, r);
                if best.as_ref().is_none_or(|b| rank < b.rank) {
                    best = Some(Next { rank, give, list });
                }
            }
            let pending = (0..rows.len()).any(|r| !p.done[r] && rows[r].1 == "=");
            let (row, list) = match best {
                Some(Next {
                    rank: (_, _, r),
                    give,
                    list,
                }) => {
                    let mut own = vec![];
                    let mut inside = vec![false; n];
                    list.iter().for_each(|&j| inside[j] = true);
                    match give {
                        Some(y) => {
                            let f = p.roots[r].iter().find(|f| f.var == y).cloned();
                            own.extend(f.map(|f| p.gives(f)));
                            inside[y] = true;
                        }
                        None => own.push(Step::Holds(rows[r], p.order[r].clone())),
                    }
                    p.done[r] = true;
                    let reads = p.reads[r].clone();
                    p.ready(&mut inside, Some(&reads), &mut own);
                    ((reads, own), list)
                }
                None if pending => {
                    return if large {
                        Planned::Large
                    } else {
                        Planned::Never
                    }
                }
                None => {
                    let list: Vec<usize> = (0..n).filter(|&j| !set[j]).collect();
                    if list.is_empty() {
                        break;
                    }
                    if list.iter().any(|&j| wide(j).is_none()) {
                        return Planned::Never;
                    }
                    if !fits(&list) {
                        return Planned::Large;
                    }
                    let mut own = vec![];
                    let mut inside = vec![false; n];
                    list.iter().for_each(|&j| inside[j] = true);
                    p.ready(&mut inside, Some(&list), &mut own);
                    ((list.clone(), own), list)
                }
            };
            let ((reads, own), list) = (row, list);
            let key: Vec<usize> = reads.iter().copied().filter(|&j| set[j]).collect();
            let gives: Vec<usize> = reads.iter().copied().filter(|&j| !set[j]).collect();
            gives.iter().for_each(|&j| set[j] = true);
            let mut after = vec![];
            p.ready(&mut set, None, &mut after);
            let list = (list.iter())
                .filter_map(|&j| Some((j, span[var[j]].0?, span[var[j]].1?)))
                .collect();
            blocks.push(Block {
                key,
                gives,
                list,
                own,
                after,
            });
            if blocks.len() > BLOCKS {
                return Planned::Never;
            }
        }
        let tops: Vec<Id> = [self.target]
            .into_iter()
            .chain(self.distinct.iter().copied())
            .collect();
        Planned::Ready(Plan {
            start,
            blocks,
            last: below(nodes, &tops),
        })
    }

    /// The best value in the box, Empty if it holds no point, or None if the
    /// arithmetic cannot tell.
    pub(super) fn join(
        &self,
        p: &Problem,
        nodes: &IndexSet<Node>,
        plan: &Plan,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Result<Option<Answer>> {
        let mut tables = usage.tables();
        let mut w = Walk {
            nodes,
            x: vec![0; self.domains.len()],
            out: vec![0; nodes.len()],
            left,
            max: p.task == Goal::Maximum,
            target: self.target,
            distinct: &self.distinct,
            best: None,
        };
        match w.steps(&plan.start)? {
            None => return Ok(None),
            Some(false) => return Ok(Some(Answer::Empty)),
            Some(true) => {}
        }
        let mut made = vec![];
        for block in &plan.blocks {
            let cols = block.key.len() + block.gives.len();
            let mut flat = vec![];
            let mut at: Vec<i128> = block.list.iter().map(|l| l.1).collect();
            if block.list.iter().all(|l| l.1 <= l.2) {
                'list: loop {
                    for (&(j, ..), &v) in block.list.iter().zip(&at) {
                        w.x[j] = v;
                    }
                    *w.left = w.left.checked_sub(1).ok_or(EXHAUSTED)?;
                    match w.steps(&block.own)? {
                        None => return Ok(None),
                        Some(true) => {
                            tables.reserve(16 * cols + 4)?;
                            flat.extend(block.key.iter().chain(&block.gives).map(|&j| w.x[j]));
                        }
                        Some(false) => {}
                    }
                    let mut i = at.len();
                    loop {
                        if i == 0 {
                            break 'list;
                        }
                        i -= 1;
                        if at[i] < block.list[i].2 {
                            at[i] += 1;
                            break;
                        }
                        at[i] = block.list[i].1;
                    }
                }
            }
            // A block lists at most ROOM choices, and each record differs from
            // the others, so the order is the same whatever way it is sorted.
            let count = flat.len().checked_div(cols).unwrap_or(0) as u32;
            let mut table = Table {
                cols,
                flat,
                order: (0..count).collect(),
            };
            let mut order = std::mem::take(&mut table.order);
            order.sort_unstable_by(|&i, &j| table.record(i).cmp(table.record(j)));
            table.order = order;
            made.push(table);
        }
        // Listing may have moved the unknowns that the first steps give.
        if w.steps(&plan.start)? != Some(true) || w.walk(plan, &made, 0)?.is_none() {
            return Ok(None);
        }
        Ok(Some(match w.best {
            Some((value, x)) => Answer::Extremum {
                value: value.to_string(),
                example: (p.vars.iter().cloned())
                    .zip(x.iter().map(i128::to_string))
                    .collect(),
                weights: vec![],
                identity: None,
            },
            None => Answer::Empty,
        }))
    }
}

struct Walk<'a> {
    nodes: &'a IndexSet<Node>,
    x: Vec<i128>,
    out: Vec<i128>,
    left: &'a mut usize,
    max: bool,
    target: Id,
    distinct: &'a [Id],
    best: Option<(i128, Vec<i128>)>,
}

impl Walk<'_> {
    /// Work out the nodes in order, or None if a value leaves the arithmetic.
    fn work_out(&mut self, order: &[Id]) -> Result<Option<()>> {
        *self.left = self.left.checked_sub(order.len()).ok_or(EXHAUSTED)?;
        for &i in order {
            let out = &self.out;
            let v = match self.nodes[i] {
                Node::Var(j) => Some(self.x[j]),
                Node::Num(n) => Some(n),
                Node::Power(a, k) => out[a].checked_pow(k),
                Node::Binary('+', a, b) => out[a].checked_add(out[b]),
                Node::Binary('-', a, b) => out[a].checked_sub(out[b]),
                Node::Binary('*', a, b) => out[a].checked_mul(out[b]),
                Node::Binary('>', a, b) => Some(out[a].max(out[b])),
                Node::Binary('<', a, b) => Some(out[a].min(out[b])),
                _ => None,
            };
            let Some(v) = v else {
                return Ok(None);
            };
            self.out[i] = v;
        }
        Ok(Some(()))
    }

    /// Do the steps hold? None if the arithmetic cannot tell.
    fn steps(&mut self, steps: &[Step]) -> Result<Option<bool>> {
        for step in steps {
            match step {
                Step::Holds((a, op, b), order) => {
                    if self.work_out(order)?.is_none() {
                        return Ok(None);
                    }
                    if !compare(op, &self.out[*a], &self.out[*b]) {
                        return Ok(Some(false));
                    }
                }
                Step::Gives(f, order) => {
                    if self.work_out(order)?.is_none() {
                        return Ok(None);
                    }
                    let mut g: i128 = 0;
                    for &(s, i) in &f.rest {
                        match s.checked_mul(self.out[i]).and_then(|t| g.checked_add(t)) {
                            Some(v) => g = v,
                            None => return Ok(None),
                        }
                    }
                    let y = match root(g, f.c, f.k) {
                        None => return Ok(None),
                        Some(None) => return Ok(Some(false)),
                        Some(Some(y)) => y,
                    };
                    let inside = f.span.0.is_none_or(|a| a <= y) && f.span.1.is_none_or(|b| y <= b);
                    if !inside {
                        return Ok(Some(false));
                    }
                    self.x[f.var] = y;
                }
            }
        }
        Ok(Some(true))
    }

    /// Every full choice that the records allow from block `b` on.
    fn walk(&mut self, plan: &Plan, made: &[Table], b: usize) -> Result<Option<()>> {
        let Some(block) = plan.blocks.get(b) else {
            return self.leaf(plan);
        };
        let k = block.key.len();
        let key: Vec<i128> = block.key.iter().map(|&j| self.x[j]).collect();
        let table = &made[b];
        let order = &table.order;
        let first = order.partition_point(|&i| table.record(i)[..k] < key[..]);
        let end = first + order[first..].partition_point(|&i| table.record(i)[..k] == key[..]);
        for &i in &order[first..end] {
            for (&j, &v) in block.gives.iter().zip(&table.record(i)[k..]) {
                self.x[j] = v;
            }
            *self.left = self.left.checked_sub(1).ok_or(EXHAUSTED)?;
            match self.steps(&block.after)? {
                None => return Ok(None),
                Some(false) => continue,
                Some(true) => {}
            }
            if self.walk(plan, made, b + 1)?.is_none() {
                return Ok(None);
            }
        }
        Ok(Some(()))
    }

    fn leaf(&mut self, plan: &Plan) -> Result<Option<()>> {
        if self.work_out(&plan.last)?.is_none() {
            return Ok(None);
        }
        let mut seen: Vec<i128> = self.distinct.iter().map(|&i| self.out[i]).collect();
        seen.sort_unstable();
        if seen.windows(2).any(|w| w[0] == w[1]) {
            return Ok(Some(()));
        }
        let v = self.out[self.target];
        // Of equal ones, that with the smaller last unknowns.
        let first = |x: &[i128]| self.x.iter().rev().lt(x.iter().rev());
        let better = |b: &(i128, Vec<i128>)| {
            let ahead = if self.max { v > b.0 } else { v < b.0 };
            ahead || v == b.0 && first(&b.1)
        };
        if self.best.as_ref().is_none_or(better) {
            self.best = Some((v, self.x.clone()));
        }
        Ok(Some(()))
    }
}

/// The whole y with c*y^k = g, if there is one, or None if the arithmetic
/// cannot tell. An even power gives the root without a sign.
fn root(g: i128, c: i128, k: u32) -> Option<Option<i128>> {
    if g.checked_rem(c)? != 0 {
        return Some(None);
    }
    let q = g.checked_div(c)?;
    if q < 0 && k % 2 == 0 {
        return Some(None);
    }
    let a = q.checked_abs()?;
    let r = a.nth_root(k);
    Some((r.checked_pow(k) == Some(a)).then_some(if q < 0 { -r } else { r }))
}
