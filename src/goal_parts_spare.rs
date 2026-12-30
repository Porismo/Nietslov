//! Conditions that say nothing new. They exclude no choice, but they hide what
//! is alike in the others: a question that repeats one of many equal conditions
//! seems to have a special place.
use super::{
    bits, bound::Floor, Con, Cost, Group, List, Mask, Op, Pair, Rc, Row, Solver, State, Weight,
    GONE, ROUNDS,
};
use std::collections::HashMap;

/// The small steps that this may take in each of its two parts.
const STEPS: usize = 1 << 22;
/// So many rows of a kind of their own are looked at.
const ODD: usize = 32;

/// What is known of the sum of a row: at least the first, at most the second.
type Span = (Option<i64>, Option<i64>);

impl Row {
    fn kept(&self, (lo, hi): Span) -> bool {
        match self.op {
            Op::AtMost => hi.is_some_and(|h| h <= self.rhs),
            Op::Equal => lo == hi && hi == Some(self.rhs),
            Op::Differ => hi.is_some_and(|h| h < self.rhs) || lo.is_some_and(|l| l > self.rhs),
        }
    }

    /// Does the other row imply this one? `spot` finds the terms of the other.
    fn follows(&self, by: &Row, spot: &[u32], dom: &[Mask], at: impl Fn(u32) -> usize) -> bool {
        // This sum is the other one, or its opposite, and a rest.
        [1, -1].into_iter().any(|sign| {
            let (mut lo, mut hi, mut met) = (0, 0, 0);
            for (v, xs) in &self.terms {
                let ys = by.terms.get(spot[at(*v)] as usize).map(|t| &t.1);
                met += usize::from(ys.is_some());
                let rest = |p: usize| xs[p] - ys.map_or(0, |ys| sign * ys[p]);
                let ends = bits(dom[at(*v)]).map(rest);
                let ends = ends.fold((i64::MAX, i64::MIN), |(a, b), r| (a.min(r), b.max(r)));
                (lo, hi) = (lo + ends.0, hi + ends.1);
            }
            let (lo, hi) = (lo + sign * by.rhs, hi + sign * by.rhs);
            met == by.terms.len()
                && match by.op {
                    Op::Equal => self.kept((Some(lo), Some(hi))),
                    Op::AtMost if sign > 0 => self.kept((None, Some(hi))),
                    Op::AtMost => self.kept((Some(lo), None)),
                    Op::Differ => self.op == Op::Differ && lo == hi && hi == self.rhs,
                }
        })
    }

    /// Does the pair imply this row?
    fn paired(&self, by: &Pair, dom: &[Mask], at: impl Fn(u32) -> usize) -> bool {
        let list = |v: u32| self.terms.iter().find(|t| t.0 == v).map(|t| &t.1);
        let (Some(xs), Some(ys)) = (list(by.a), list(by.b)) else {
            return false;
        };
        let (mut lo, mut hi) = (i64::MAX, i64::MIN);
        for i in bits(dom[at(by.a)]) {
            for j in bits(by.with(i) & dom[at(by.b)]) {
                (lo, hi) = (lo.min(xs[i] + ys[j]), hi.max(xs[i] + ys[j]));
            }
        }
        for (v, xs) in self.terms.iter().filter(|t| t.0 != by.a && t.0 != by.b) {
            let ends = xs.ends(dom[at(*v)]);
            (lo, hi) = (lo.saturating_add(ends.0), hi.saturating_add(ends.1));
        }
        self.kept((Some(lo), Some(hi)))
    }
}

impl Con {
    /// What this says of the marked unknowns alone, whatever the others do.
    fn within(&self, dom: &[Mask], inside: &[bool], at: impl Fn(u32) -> usize) -> Vec<Con> {
        let mine = |v: u32| inside[at(v)];
        let mut count = 0;
        self.each(|v| count += usize::from(mine(v)));
        if count < 2 {
            return vec![];
        }
        match self {
            Con::Group(g) => {
                let terms = g.terms.iter().filter(|t| mine(t.0)).cloned().collect();
                let labels = g.labels;
                vec![Con::Group(Rc::new(Group::new(terms, labels)))]
            }
            Con::Row(r) if r.op != Op::Differ => {
                let ends = |t: &(u32, List)| t.1.ends(dom[at(t.0)]);
                let (lo, hi) = (r.terms.iter().filter(|t| !mine(t.0)).map(ends))
                    .fold((0, 0), |s, e| (s.0 + e.0, s.1 + e.1));
                let row = |sign: i64, rhs: i64| {
                    let terms = r.terms.iter().filter(|t| mine(t.0));
                    let terms = terms.map(|(v, xs)| (*v, xs.iter().map(|x| sign * x).collect()));
                    let terms = terms.collect();
                    Con::Row(Rc::new(Row::new(Op::AtMost, false, rhs, terms)))
                };
                let mut out = vec![row(1, r.rhs - lo)];
                if r.op == Op::Equal {
                    out.push(row(-1, hi - r.rhs));
                }
                out
            }
            _ => vec![],
        }
    }
}

impl<W: Weight> Solver<'_, W> {
    /// Drop what one other condition implies. Mark what all others together
    /// imply, if no other row looks like it. True if a condition has gone.
    pub(super) fn spare(&mut self, st: &mut State<W>) -> bool {
        for (i, &v) in st.vars.iter().enumerate() {
            self.place[v as usize] = i as u32;
        }
        let count = st.cons.len();
        self.weaker(st);
        self.follows(st);
        st.cons.len() < count
    }

    fn weaker(&mut self, st: &mut State<W>) {
        let at = |v: u32| self.place[v as usize] as usize;
        let row = |c: &Con| match c {
            Con::Row(r) => Some(r.clone()),
            _ => None,
        };
        let rows: Vec<Rc<Row>> = st.cons.iter().filter_map(row).collect();
        let n = st.vars.len();
        // A few bits of each scope tell most pairs of rows apart.
        let mark = |r: &Row| r.terms.iter().fold(0u64, |s, t| s | 1 << (at(t.0) % 64));
        let marks: Vec<u64> = rows.iter().map(|r| mark(r)).collect();
        let mut near: Vec<Vec<u32>> = vec![vec![]; n];
        for (k, r) in rows.iter().enumerate() {
            (r.terms.iter()).for_each(|t| near[at(t.0)].push(k as u32));
        }
        let mut gone = vec![false; rows.len()];
        let mut spot = vec![GONE; n];
        let mut steps = 0;
        for (k, by) in rows.iter().enumerate() {
            if by.implied || gone[k] || steps > STEPS {
                continue;
            }
            for (j, t) in by.terms.iter().enumerate() {
                spot[at(t.0)] = j as u32;
            }
            let rare = by.terms.iter().map(|t| at(t.0));
            let rare = rare.min_by_key(|&i| near[i].len());
            for &j in rare.map_or(&[][..], |i| &near[i]) {
                let j = j as usize;
                steps += 1;
                if j == k || gone[j] || marks[k] & !marks[j] != 0 {
                    continue;
                }
                steps += rows[j].terms.iter().map(|t| t.1.len()).sum::<usize>();
                gone[j] = rows[j].follows(by, &spot, &st.dom, at);
            }
            (by.terms.iter()).for_each(|t| spot[at(t.0)] = GONE);
        }
        for p in &st.pairs {
            let (a, b) = (at(p.a), at(p.b));
            let few = if near[a].len() < near[b].len() { a } else { b };
            for &j in &near[few] {
                let j = j as usize;
                let both = 1 << (a % 64) | 1 << (b % 64);
                steps += 1;
                if gone[j] || marks[j] & both != both || steps > STEPS {
                    continue;
                }
                steps += p.ok.len() + rows[j].terms.len();
                gone[j] = rows[j].paired(p, &st.dom, at);
            }
        }
        self.toil += steps >> 14;
        let mut gone = gone.into_iter();
        (st.cons).retain(|c| !matches!(c, Con::Row(_)) || !gone.next().unwrap());
    }

    fn follows(&mut self, st: &mut State<W>) {
        type Kind = (Op, i64, Vec<List>);
        let mut kinds: HashMap<Kind, (usize, usize)> = HashMap::default();
        for (k, c) in st.cons.iter().enumerate() {
            if let Con::Row(r) = c {
                let mut lists: Vec<List> = r.terms.iter().map(|t| t.1.clone()).collect();
                lists.sort_unstable();
                kinds.entry((r.op, r.rhs, lists)).or_insert((0, k)).0 += 1;
            }
        }
        let mut odd: Vec<usize> = (kinds.values())
            .filter_map(|&(count, k)| (count == 1).then_some(k))
            .collect();
        odd.sort_unstable();
        // Where every condition is of its own kind there is nothing to hide.
        if odd.len() > ODD || odd.len() == st.cons.len() && st.pairs.is_empty() {
            return;
        }
        let at = |v: u32| self.place[v as usize] as usize;
        let (mut steps, mut floor) = (0, Floor::default());
        for k in odd {
            let Con::Row(r) = &st.cons[k] else { continue };
            if r.implied || steps > STEPS {
                continue;
            }
            let mut inside = vec![false; st.vars.len()];
            (r.terms.iter()).for_each(|t| inside[at(t.0)] = true);
            let others = st.cons.iter().enumerate();
            let others = others.filter(|(j, c)| *j != k && !c.implied());
            let near: Vec<Con> = others
                .flat_map(|(_, c)| c.within(&st.dom, &inside, at))
                .collect();
            let pairs = |p: &&Rc<Pair>| inside[at(p.a)] && inside[at(p.b)];
            let dom: Vec<Mask> = (st.dom.iter().zip(&inside))
                .map(|(m, i)| if *i { *m } else { 0 })
                .collect();
            let mut side = |sign: i64, goal: i64| {
                let mut gain: Vec<Option<Rc<Vec<Cost>>>> = vec![None; dom.len()];
                for (v, xs) in &r.terms {
                    let costs = xs.iter().map(|x| Cost(Some(sign * x))).collect();
                    gain[at(*v)] = Some(Rc::new(costs));
                }
                let pairs = st.pairs.iter().filter(pairs);
                floor.read(&dom, &gain, near.iter(), pairs, at)?;
                let goal = floor.goal(sign * goal);
                let (low, rounds) = floor.climb(goal, 4 * ROUNDS, false);
                steps += floor.size() * (rounds + 1);
                (low > goal).then_some(())
            };
            // One more or one less than the row allows is out of reach.
            let (more, less) = (r.rhs + 1, r.rhs - 1);
            let spared = match r.op {
                Op::AtMost => side(-1, more).is_some(),
                Op::Equal => side(-1, more).is_some() && side(1, less).is_some(),
                Op::Differ => side(-1, r.rhs).is_some() || side(1, r.rhs).is_some(),
            };
            if spared {
                let row = Row::new(r.op, true, r.rhs, r.terms.clone());
                st.cons[k] = Con::Row(Rc::new(row));
            }
        }
        self.toil += steps >> 14;
    }
}
