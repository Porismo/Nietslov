//! Bring a question into the form the search works on: sums over lists of
//! weights, small tables and labels that all differ.
use super::{
    ends, Con, Cost, Form, Fun, Group, Links, List, Mask, Op, Rc, Result, Row, Solver, State, Step,
    Table, Total, Weight, BOUND,
};
use crate::{goal::ResourceUsage, Nat};
use std::collections::{BTreeMap, HashMap, HashSet};

/// Unknowns that take one of `sizes[i]` positions, and conditions on them.
#[derive(Clone, Default)]
pub(crate) struct Question {
    pub sizes: Vec<usize>,
    pub forms: Vec<Form>,
    pub links: Vec<Links>,
    /// Lists of expressions whose values all differ.
    pub distinct: Vec<Vec<Vec<Step>>>,
    /// What a choice is worth, as the last of these steps.
    pub target: Vec<Step>,
}

/// Tables with more entries or more values stay expressions.
const ENTRIES: usize = 1 << 14;
const VALUES: usize = 128;

struct Setup {
    sizes: Vec<usize>,
    funs: Vec<Con>,
    rows: Vec<Row>,
    known: HashMap<(Vec<u32>, Vec<i64>), (u32, List)>,
    tables: HashMap<(Vec<usize>, Vec<u8>), Rc<Fun>>,
}

impl Setup {
    fn unknown(&mut self, values: &[i64]) -> (u32, List) {
        self.sizes.push(values.len());
        (self.sizes.len() as u32 - 1, values.into())
    }

    /// One more unknown for the value of `eval` over some others.
    fn table(&mut self, args: Vec<u32>, eval: &mut dyn FnMut(&[usize]) -> i64) -> Option<(u32, List)> {
        let sizes: Vec<usize> = args.iter().map(|&v| self.sizes[v as usize]).collect();
        let size = sizes.iter().try_fold(1usize, |n, &s| n.checked_mul(s))?;
        if size > ENTRIES {
            return None;
        }
        let mut pick = vec![0; sizes.len()];
        let mut out = Vec::with_capacity(size);
        for mut k in 0..size {
            for (p, s) in pick.iter_mut().zip(&sizes) {
                *p = k % s;
                k /= s;
            }
            out.push(eval(&pick));
        }
        let key = (args, out);
        if let Some(known) = self.known.get(&key) {
            return Some(known.clone());
        }
        let mut values = key.1.clone();
        values.sort_unstable();
        values.dedup();
        if values.len() > VALUES {
            return None;
        }
        let to: Vec<u8> = key
            .1
            .iter()
            .map(|x| values.binary_search(x).unwrap() as u8)
            .collect();
        let id = self.tables.len() as u32;
        let commutes = matches!(sizes[..], [n, m] if n == m && (0..size).all(|t| to[t] == to[t / n + t % n * n]));
        let fun = self
            .tables
            .entry((sizes.clone(), to.clone()))
            .or_insert_with(|| {
                Rc::new(Fun {
                    id,
                    sizes,
                    to,
                    commutes,
                })
            })
            .clone();
        let new = self.unknown(&values);
        let slots = key.0.iter().chain([&new.0]).map(|&v| (v, 0)).collect();
        self.funs.push(Con::Table(Rc::new(Table { fun, slots })));
        self.known.insert(key, new.clone());
        Some(new)
    }

    /// Read step `i` off a single unknown, if need be a new one.
    fn read(&mut self, steps: &[Step], i: u32) -> Option<(u32, List)> {
        if let Step::Read(v, xs) = &steps[i as usize] {
            return Some((*v, xs[..self.sizes[*v as usize]].into()));
        }
        let form = Form::new(Op::Equal, 0, super::form::compact(steps.to_vec(), i));
        let scope = form.scope.clone();
        let size = scope
            .iter()
            .fold(1usize, |n, &v| n.saturating_mul(self.sizes[v as usize]));
        if size <= ENTRIES {
            let mut regs = vec![];
            let slot = |v: u32| scope.iter().position(|&u| u == v).unwrap();
            let new = self.table(scope.clone(), &mut |pick| {
                form.run(|v| pick[slot(v)], &mut regs)
            });
            if new.is_some() {
                return new;
            }
        }
        match &steps[i as usize] {
            Step::Sum(c, ts) => {
                let mut terms = vec![];
                for (k, j) in ts {
                    let (v, xs) = self.read(steps, *j)?;
                    super::add(&mut terms, v, xs.iter().map(|x| k * x).collect());
                }
                let mut sums = HashSet::from([*c]);
                for (_, xs) in &terms {
                    let mut next = HashSet::new();
                    for s in &sums {
                        for x in xs.iter() {
                            next.insert(s + x);
                        }
                        if next.len() > VALUES {
                            return None;
                        }
                    }
                    sums = next;
                }
                let mut values: Vec<i64> = sums.into_iter().collect();
                values.sort_unstable();
                let new = self.unknown(&values);
                terms.push((new.0, new.1.iter().map(|x| -x).collect()));
                self.rows.push(Row {
                    op: Op::Equal,
                    rhs: -c,
                    terms,
                });
                Some(new)
            }
            s => {
                let mut args = vec![];
                s.args(|j| args.push(j));
                let mut reads = vec![];
                for j in args {
                    reads.push(self.read(steps, j)?);
                }
                let power = if let Step::Power(_, k) = s { *k } else { 1 };
                let mut on: Vec<u32> = reads.iter().map(|r| r.0).collect();
                on.sort_unstable();
                on.dedup();
                let slots: Vec<usize> = reads
                    .iter()
                    .map(|r| on.iter().position(|&v| v == r.0).unwrap())
                    .collect();
                let s = s.clone();
                self.table(on, &mut |pick| {
                    let x = reads[0].1[pick[slots[0]]];
                    match s {
                        Step::Power(..) => x.pow(power),
                        _ => super::form::apply(&s, x, reads[1].1[pick[slots[1]]]),
                    }
                })
            }
        }
    }

    /// A condition as a sum, with new unknowns for its harder terms.
    fn condition(&mut self, form: &Form) -> Option<Con> {
        let size = form
            .scope
            .iter()
            .fold(1usize, |n, &v| n.saturating_mul(self.sizes[v as usize]));
        if let Some(row) = form.linear() {
            self.rows.push(row);
            return None;
        }
        if size <= 4096 {
            return Some(Con::Form(Rc::new(form.clone())));
        }
        let keep = (self.sizes.len(), self.funs.len(), self.rows.len());
        let last = form.steps.len() as u32 - 1;
        let (c, ts) = match &form.steps[last as usize] {
            Step::Sum(c, ts) => (*c, ts.clone()),
            _ => (0, vec![(1, last)]),
        };
        let mut terms = vec![];
        for (k, j) in ts {
            let Some((v, xs)) = self.read(&form.steps, j) else {
                self.sizes.truncate(keep.0);
                self.funs.truncate(keep.1);
                self.rows.truncate(keep.2);
                self.known.retain(|_, x| (x.0 as usize) < keep.0);
                return Some(Con::Form(Rc::new(form.clone())));
            };
            super::add(&mut terms, v, xs.iter().map(|x| k * x).collect());
        }
        self.rows.push(Row {
            op: form.op,
            rhs: form.rhs - c,
            terms,
        });
        None
    }
}

impl Setup {
    /// Values that all differ are labels, if each can be read off.
    fn differ(&mut self, all: &[Vec<Step>]) -> Option<Option<Con>> {
        let mut reads = vec![];
        for steps in all {
            reads.push(self.read(steps, steps.len() as u32 - 1)?);
        }
        if let [(a, xs), (b, ys)] = &reads[..] {
            let down = |ys: &List| ys.iter().map(|y| -y).collect();
            let terms = vec![(*a, xs.clone()), (*b, down(ys))];
            let (op, rhs) = (Op::Differ, 0);
            self.rows.push(Row { op, rhs, terms });
            return Some(None);
        }
        let mut names: Vec<i64> = reads.iter().flat_map(|r| r.1.iter().copied()).collect();
        names.sort_unstable();
        names.dedup();
        let labels = names.len();
        let terms = reads.into_iter().map(|(v, xs)| {
            let l = xs.iter().map(|x| names.binary_search(x).unwrap() as u16);
            (v, l.collect())
        });
        let terms = terms.collect();
        Some((labels <= 1 << 16).then(|| Con::Group(Rc::new(Group { terms, labels }))))
    }
}

/// Differences between two unknowns that together say "all different".
fn groups(rows: &mut Vec<Row>, sizes: &[usize]) -> Vec<Con> {
    // For each unknown: the others it differs from, as two lists of labels.
    type Side = (u32, List, List);
    let mut near: BTreeMap<u32, Vec<Side>> = BTreeMap::new();
    let mut seen: HashSet<(u32, u32, List, List)> = HashSet::new();
    let mut count = 0;
    let norm = |v: u32, xs: &List, ys: &List| -> (List, List) {
        let (lo, hi) = ends(xs, Mask::MAX >> (128 - sizes[v as usize]));
        let up: Vec<i64> = xs.iter().map(|x| x - lo).collect();
        let down: Vec<i64> = xs.iter().map(|x| hi - x).collect();
        if up <= down {
            (up.into(), ys.iter().map(|y| y - lo).collect())
        } else {
            (down.into(), ys.iter().map(|y| hi - y).collect())
        }
    };
    let ok = |r: &Row| r.op == Op::Differ && r.terms.len() == 2;
    if rows.iter().filter(|r| ok(r)).count() > 20_000 {
        return vec![];
    }
    for r in rows.iter().filter(|r| ok(r)) {
        let [(a, xs), (b, ys)] = &r.terms[..] else {
            continue;
        };
        for ((a, xs), (b, ys)) in [((a, xs), (b, ys)), ((b, ys), (a, xs))] {
            let other: List = ys.iter().map(|y| r.rhs - y).collect();
            let (xs, ys) = norm(*a, xs, &other);
            if seen.insert((*a, *b, xs.clone(), ys.clone())) {
                near.entry(*a).or_default().push((*b, xs, ys));
            }
        }
        count += 1;
    }
    if count == 0 {
        return vec![];
    }
    let mut out = vec![];
    let mut covered: HashSet<(u32, u32, List, List)> = HashSet::new();
    for (&a, sides) in &near {
        for (b, xs, ys) in sides {
            if a > *b || covered.contains(&(a, *b, xs.clone(), ys.clone())) {
                continue;
            }
            let mut group: Vec<(u32, List)> = vec![(a, xs.clone()), (*b, ys.clone())];
            for (c, us, zs) in sides {
                if us != xs || group.iter().any(|g| g.0 == *c) {
                    continue;
                }
                let fits = group[1..].iter().all(|(v, ls)| {
                    let (p, q) = norm(*v, ls, zs);
                    seen.contains(&(*v, *c, p, q))
                });
                if fits {
                    group.push((*c, zs.clone()));
                }
            }
            if group.len() < 3 {
                continue;
            }
            for (i, (v, ls)) in group.iter().enumerate() {
                for (u, zs) in group[..i].iter().chain(&group[i + 1..]) {
                    let (p, q) = norm(*v, ls, zs);
                    covered.insert((*v, *u, p, q));
                }
            }
            let mut names: Vec<i64> = group.iter().flat_map(|g| g.1.iter().copied()).collect();
            names.sort_unstable();
            names.dedup();
            let terms = group.into_iter().map(|(v, ls)| {
                let l = ls.iter().map(|x| names.binary_search(x).unwrap() as u16);
                (v, l.collect())
            });
            out.push(Con::Group(Rc::new(Group {
                terms: terms.collect(),
                labels: names.len(),
            })));
        }
    }
    rows.retain(|r| {
        if !ok(r) {
            return true;
        }
        let [(a, xs), (b, ys)] = &r.terms[..] else {
            return true;
        };
        let other: List = ys.iter().map(|y| r.rhs - y).collect();
        let (xs, ys) = norm(*a, xs, &other);
        !covered.contains(&(*a, *b, xs, ys))
    });
    out
}

impl Question {
    /// None: some value or some list is beyond what the search can hold.
    fn state<W: Weight>(&self) -> Option<(State<W>, usize, W)> {
        if self.sizes.iter().any(|&n| n == 0 || n > VALUES) {
            return None;
        }
        let mut s = Setup {
            sizes: self.sizes.clone(),
            funs: vec![],
            rows: vec![],
            known: HashMap::new(),
            tables: HashMap::new(),
        };
        let mut cons: Vec<Con> = self
            .links
            .iter()
            .map(|l| Con::Links(Rc::new(l.clone())))
            .collect();
        for f in &self.forms {
            cons.extend(s.condition(f));
        }
        for all in &self.distinct {
            cons.extend(s.differ(all)?);
        }
        let mut base = 0;
        let mut worth: BTreeMap<u32, Vec<i64>> = BTreeMap::new();
        if W::PRICED && !self.target.is_empty() {
            let last = self.target.len() as u32 - 1;
            let ts = match &self.target[last as usize] {
                Step::Sum(c, ts) => {
                    base = *c;
                    ts.clone()
                }
                _ => vec![(1, last)],
            };
            for (k, j) in ts {
                let (v, xs) = s.read(&self.target, j)?;
                let w = worth.entry(v).or_insert_with(|| vec![0; xs.len()]);
                w.iter_mut().zip(xs.iter()).for_each(|(w, x)| *w += k * x);
            }
        }
        let mut rows = std::mem::take(&mut s.rows);
        cons.extend(groups(&mut rows, &s.sizes));
        cons.extend(rows.into_iter().map(|r| Con::Row(Rc::new(r))));
        cons.append(&mut s.funs);
        let count = s.sizes.len();
        let mut gain = vec![None; count];
        for (v, w) in worth {
            if w.iter().any(|x| x.abs() >= BOUND) {
                return None;
            }
            gain[v as usize] = Some(Rc::new(w.into_iter().map(W::worth).collect()));
        }
        let state = State {
            vars: (0..count as u32).collect(),
            dom: s.sizes.iter().map(|&n| Mask::MAX >> (128 - n)).collect(),
            gain,
            cons,
            pairs: vec![],
        };
        Some((state, count, W::worth(base)))
    }

    fn run<W: Weight + Send>(
        &self,
        cap: Option<i64>,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<W>> {
        self.within(|| {
            let (state, count, base) = self.state::<W>()?;
            let mut s = Solver::new(count, left, usage);
            Some(s.solve(state, cap).map(|w| w.times(&base)))
        })
    }

    /// Every open unknown can add a level of nesting.
    fn within<T: Send>(&self, work: impl FnOnce() -> Option<T> + Send) -> Option<T> {
        std::thread::scope(|scope| {
            let thread = std::thread::Builder::new().stack_size(1 << 28);
            thread.spawn_scoped(scope, work).ok()?.join().ok()?
        })
    }

    /// The least worth and the first choice that has it: smaller positions
    /// first, the last unknown counting most.
    #[allow(clippy::type_complexity)]
    pub(crate) fn best(
        &self,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Option<(i64, Vec<usize>)>>> {
        self.within(|| {
            let (mut state, count, base) = self.state::<Cost>()?;
            let mut s = Solver::new(count, left, usage);
            Some((|| {
                let Some(v) = s.solve(state.clone(), None)?.0 else {
                    return Ok(None);
                };
                let mut at = vec![0; self.sizes.len()];
                for i in (0..at.len()).rev() {
                    let all = self.sizes[i];
                    for p in 0..all {
                        let mut next = state.clone();
                        next.dom[i] = 1 << p;
                        if p + 1 == all || s.solve(next.clone(), Some(v + 1))?.0.is_some() {
                            state = next;
                            at[i] = p;
                            break;
                        }
                    }
                }
                Ok(Some((v + base.0.unwrap(), at)))
            })())
        })
    }

    pub(crate) fn count(&self, left: &mut usize, usage: &mut ResourceUsage) -> Option<Result<Nat>> {
        self.run(None, left, usage)
    }
    pub(crate) fn total(&self, left: &mut usize, usage: &mut ResourceUsage) -> Option<Result<Total>> {
        self.run(None, left, usage)
    }
    pub(crate) fn least(&self, left: &mut usize, usage: &mut ResourceUsage) -> Option<Result<Cost>> {
        self.run(None, left, usage)
    }
}
