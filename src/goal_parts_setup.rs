//! Bring a question into the form the search works on: sums over lists of
//! weights, small tables and labels that all differ.
use super::{
    bits, small, BigCost, Con, Cost, Form, Fun, Group, Links, List, Mask, Op, Pair, Product,
    ProductVec, Rc, Result, Row, Solver, State, Step, Table, Total, Weight,
};
use crate::{
    goal::{
        rules::{may, Rule},
        ResourceUsage,
    },
    Int, Nat,
};
use num_traits::{One, Zero};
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
    /// So many of the last unknowns follow from the others.
    pub helpers: usize,
}

/// A function of one unknown, to a power.
pub(crate) type Factor = (u32, List, u32);
/// An arbitrary-precision integer weight times a product of small-domain factors.
pub(crate) type BigTerm = (Int, Vec<Factor>);

/// Tables with more entries or more values stay expressions.
const ENTRIES: usize = 1 << 14;
const VALUES: usize = 128;
/// A condition with at most so many combinations is not taken apart.
const SMALL: usize = 1 << 12;
/// Along a line one on at most so many unknowns stays whole as well.
const FEW: usize = 6;
/// Longer lists and larger numbers are split into digits up to this.
pub(crate) const BASE: i64 = 64;

struct Setup {
    sizes: Vec<usize>,
    funs: Vec<Con>,
    rows: Vec<Row>,
    known: HashMap<(Vec<u32>, Vec<i64>), (u32, List)>,
    tables: HashMap<(Vec<usize>, Vec<u8>), Rc<Fun>>,
    /// Leave conditions on few unknowns whole. Would that make a difference?
    whole: bool,
    few: bool,
}

/// A question as the search takes it.
pub(super) struct Setting<W> {
    pub state: State<W>,
    /// The same with fewer new unknowns, if that is not the same.
    pub whole: Option<State<W>>,
    pub count: usize,
    pub base: W,
    digits: Vec<Digit>,
}

impl Setup {
    fn unknown(&mut self, values: &[i64]) -> (u32, List) {
        self.sizes.push(values.len());
        (self.sizes.len() as u32 - 1, values.into())
    }

    /// One more unknown for the value of `eval` over some others.
    fn table(
        &mut self,
        args: Vec<u32>,
        eval: &mut dyn FnMut(&[usize]) -> i64,
    ) -> Option<(u32, List)> {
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
        match &steps[i as usize] {
            Step::Read(v, xs) => return Some((*v, xs[..self.sizes[*v as usize]].into())),
            Step::Det(_) => return None,
            _ => {}
        }
        let form = Form::new(Op::Equal, 0, super::form::compact(steps.to_vec(), i));
        let scope = form.scope.clone();
        if let [v] = scope[..] {
            let mut regs = vec![];
            let all = 0..self.sizes[v as usize];
            return Some((v, all.map(|p| form.run(|_| p, &mut regs)).collect()));
        }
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
                self.rows.push(Row::new(Op::Equal, false, -c, terms));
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
                    let x = |i: usize| reads[i].1[pick[slots[i]]];
                    match &s {
                        Step::Power(..) => x(0).pow(power),
                        Step::Look(args, l) => l.at((0..args.len()).map(x)),
                        _ => super::form::apply(&s, x(0), x(1)),
                    }
                })
            }
        }
    }

    /// Read step `i` off as a sum. A term with many values gets an unknown
    /// for each digit of what it exceeds its least value by.
    fn digits(&mut self, steps: &[Step], i: u32) -> (i64, Vec<(u32, List)>) {
        if let Some(one) = self.read(steps, i) {
            return (0, vec![one]);
        }
        if let Step::Sum(c, ts) = &steps[i as usize] {
            let (mut base, mut terms) = (*c, vec![]);
            for (k, j) in ts {
                let (c, part) = self.digits(steps, *j);
                base += k * c;
                for (v, xs) in part {
                    super::add(&mut terms, v, xs.iter().map(|x| k * x).collect());
                }
            }
            return (base, terms);
        }
        let mut steps = super::form::compact(steps.to_vec(), i);
        let (lo, hi) = Form::new(Op::Equal, 0, steps.clone()).range(&self.sizes);
        let value = steps.len() as u32 - 1;
        let (mut out, mut sum) = (vec![], vec![(1, value)]);
        let (mut unit, mut rest) = (1, hi - lo);
        while rest > 0 || out.is_empty() {
            let digit: Vec<i64> = (0..=rest.min(BASE - 1)).map(|d| d * unit).collect();
            let new = self.unknown(&digit);
            sum.push((-1, steps.len() as u32));
            steps.push(Step::Read(new.0, new.1.clone()));
            out.push(new);
            unit *= BASE;
            rest /= BASE;
        }
        steps.push(Step::Sum(0, sum));
        let form = Form::new(Op::Equal, lo, steps);
        self.funs.push(Con::Form(Rc::new(form)));
        (lo, out)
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
        if size <= SMALL {
            return Some(Con::Form(Rc::new(form.clone())));
        }
        if form.scope.len() <= FEW && size <= 1 << 24 {
            self.few = true;
            if self.whole {
                return Some(Con::Form(Rc::new(form.clone())));
            }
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
        self.rows
            .push(Row::new(form.op, false, form.rhs - c, terms));
        None
    }
}

impl Setup {
    /// Values that all differ are labels, if each can be read off.
    fn differ(&mut self, all: &[Vec<Step>]) -> Vec<Con> {
        let reads = (all.iter()).map(|steps| self.read(steps, steps.len() as u32 - 1));
        let reads = reads.collect::<Option<Vec<_>>>().filter(|r| r.len() < 512);
        let Some(reads) = reads else {
            let mut out = vec![];
            for (i, a) in all.iter().enumerate() {
                for b in &all[..i] {
                    let form = Form::new(Op::Differ, 0, super::form::minus(a, b));
                    out.extend(self.condition(&form));
                }
            }
            return out;
        };
        if let [(a, xs), (b, ys)] = &reads[..] {
            let mut terms = vec![(*a, xs.clone())];
            super::add(&mut terms, *b, ys.iter().map(|y| -y).collect());
            self.rows.push(Row::new(Op::Differ, false, 0, terms));
            return vec![];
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
        vec![Con::Group(Rc::new(Group::new(terms, labels)))]
    }
}

/// For each pair of unknowns the positions that exclude each other.
type Apart = BTreeMap<(u32, u32), Vec<Mask>>;

/// Conditions on two unknowns, whatever expression states them. Those that
/// together say "all different" become one condition on labels.
fn groups(rows: &mut Vec<Row>, cons: &mut Vec<Con>, sizes: &[usize]) {
    let mut room = 1usize << 21;
    let mut apart = Apart::new();
    let mut regs = vec![];
    let mut put = |a: u32, b: u32, holds: &mut dyn FnMut(usize, usize) -> bool| -> bool {
        let (n, m) = (sizes[a as usize], sizes[b as usize]);
        let Some(rest) = room.checked_sub(n * m) else {
            return false;
        };
        room = rest;
        let no = apart.entry((a, b)).or_insert_with(|| vec![0; n]);
        for (i, no) in no.iter_mut().enumerate() {
            for j in (0..m).filter(|&j| !holds(i, j)) {
                *no |= 1 << j;
            }
        }
        true
    };
    rows.retain(|r| match &r.terms[..] {
        [(a, xs), (b, ys)] if a < b => !put(*a, *b, &mut |i, j| r.op.holds(xs[i] + ys[j], r.rhs)),
        [(b, ys), (a, xs)] => !put(*a, *b, &mut |i, j| r.op.holds(xs[i] + ys[j], r.rhs)),
        _ => true,
    });
    cons.retain(|c| match c {
        Con::Form(f) if f.scope.len() == 2 => {
            let (a, b) = (f.scope[0], f.scope[1]);
            !put(a, b, &mut |i, j| {
                f.op.holds(f.run(|v| if v == a { i } else { j }, &mut regs), f.rhs)
            })
        }
        _ => true,
    });
    apart.retain(|_, no| no.iter().any(|m| *m != 0));
    let mut near: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for &(a, b) in apart.keys() {
        near.entry(a).or_default().push(b);
        near.entry(b).or_default().push(a);
    }
    let mut done: HashSet<(u32, u32)> = HashSet::new();
    let mut rest = apart.clone();
    for &(a, b) in apart.keys() {
        if done.contains(&(a, b)) {
            continue;
        }
        // Positions of the first unknown are the labels. New ones follow.
        let mut fresh = sizes[a as usize];
        let mut group = vec![(a, (0..fresh).collect())];
        let Some(ys) = labels(&apart, &group, b, sizes, &mut fresh) else {
            continue;
        };
        group.push((b, ys));
        for &c in near[&a].iter().filter(|&&c| c != b) {
            if !group.iter().all(|g| apart.contains_key(&order(g.0, c))) {
                continue;
            }
            // Best if all of the group agree on what it excludes.
            let start = fresh;
            let found = labels(&apart, &group, c, sizes, &mut fresh);
            let one = |g| labels(&apart, std::slice::from_ref(g), c, sizes, &mut fresh);
            let found = found.or_else(|| group.iter().find_map(one));
            let fits = found.filter(|zs| group.iter().all(|(v, xs)| differ(&apart, *v, xs, c, zs)));
            match fits {
                Some(zs) => group.push((c, zs)),
                None => fresh = start,
            }
        }
        if group.len() < 3 {
            continue;
        }
        for (i, (v, xs)) in group.iter().enumerate() {
            for (u, ys) in &group[..i] {
                let key = order(*v, *u);
                done.insert(key);
                // What the labels say need not be said again.
                let no = rest.get_mut(&key).unwrap();
                let (xs, ys) = if key.0 == *v { (xs, ys) } else { (ys, xs) };
                for (i, no) in no.iter_mut().enumerate() {
                    for j in (0..ys.len()).filter(|&j| xs[i] == ys[j]) {
                        *no &= !(1 << j);
                    }
                }
            }
        }
        let terms = group
            .into_iter()
            .map(|(v, xs)| (v, xs.iter().map(|&x| x as u16).collect()));
        cons.push(Con::Group(Rc::new(Group::new(terms.collect(), fresh))));
    }
    for ((a, b), no) in rest {
        if no.iter().any(|m| *m != 0) {
            let all = Mask::MAX >> (128 - sizes[b as usize]);
            let ok = no.iter().map(|m| all & !m).collect();
            cons.push(Con::Pair(Rc::new(Pair { a, b, ok })));
        }
    }
}

fn order(a: u32, b: u32) -> (u32, u32) {
    (a.min(b), a.max(b))
}

/// Label the positions of `b` so that equal labels are exactly what its
/// pairs with the others exclude. None if one excludes more than that.
fn labels(
    apart: &Apart,
    group: &[(u32, Vec<usize>)],
    b: u32,
    sizes: &[usize],
    fresh: &mut usize,
) -> Option<Vec<usize>> {
    let mut ys = vec![usize::MAX; sizes[b as usize]];
    let no = |a: u32, i: usize, j: usize| {
        let (p, q) = if a < b { (i, j) } else { (j, i) };
        apart[&order(a, b)][p] >> q & 1 == 1
    };
    for (a, xs) in group {
        for (i, &x) in xs.iter().enumerate() {
            for (_, y) in (ys.iter_mut().enumerate()).filter(|(j, _)| no(*a, i, *j)) {
                if *y != usize::MAX && *y != x {
                    return None;
                }
                *y = x;
            }
        }
    }
    let mut next = *fresh;
    for y in ys.iter_mut().filter(|y| **y == usize::MAX) {
        *y = next;
        next += 1;
    }
    let mut each = group.iter().flat_map(|(a, xs)| {
        let (all, count) = (xs.iter().enumerate(), ys.len());
        all.flat_map(move |(i, x)| (0..count).map(move |j| (*a, i, *x, j)))
    });
    if next > 1 << 16 || !each.all(|(a, i, x, j)| (x == ys[j]) == no(a, i, j)) {
        return None;
    }
    *fresh = next;
    Some(ys)
}

/// Does the pair exclude all equal labels?
fn differ(apart: &Apart, a: u32, xs: &[usize], b: u32, ys: &[usize]) -> bool {
    let no = &apart[&order(a, b)];
    xs.iter().enumerate().all(|(i, x)| {
        ys.iter().enumerate().all(|(j, y)| {
            let (p, q) = if a < b { (i, j) } else { (j, i) };
            x != y || no[p] >> q & 1 == 1
        })
    })
}

/// Which unknown a declared one is part of, and as which digit.
pub(super) struct Digit {
    pub of: u32,
    pub step: usize,
    pub size: usize,
}
impl Digit {
    fn at(&self, p: usize) -> usize {
        p / self.step % self.size
    }
    /// The positions of the joint unknown in which this one is at `p`.
    pub fn mask(&self, all: usize, p: usize) -> Mask {
        (0..all)
            .filter(|&q| self.at(q) == p)
            .fold(0, |s, q| s | 1 << q)
    }
}

impl Question {
    /// Unknowns that the same conditions speak of become one, as long as
    /// it has few positions.
    fn tied(&self) -> (Question, Vec<Digit>) {
        let n = self.sizes.len();
        let mut uses: Vec<Vec<(usize, usize, usize)>> = vec![vec![]; n];
        for (k, f) in self
            .forms
            .iter()
            .enumerate()
            .filter(|f| f.1.scope.len() > 1)
        {
            f.scope
                .iter()
                .for_each(|&v| uses[v as usize].push((0, k, 0)));
        }
        for (k, l) in self.links.iter().enumerate() {
            for p in &l.pairs {
                let (a, b) = order(p.a, p.b);
                uses[p.by as usize].push((k + 1, a as usize, b as usize));
            }
        }
        for (k, all) in self.distinct.iter().enumerate() {
            for (i, steps) in all.iter().enumerate() {
                for s in steps {
                    if let Step::Read(v, _) = s {
                        uses[*v as usize].push((usize::MAX, k, i));
                    }
                }
            }
        }
        let mut same: HashMap<Vec<(usize, usize, usize)>, u32> = HashMap::new();
        let mut sizes: Vec<usize> = vec![];
        let mut digits = Vec::with_capacity(n);
        for (v, mut u) in uses.into_iter().enumerate() {
            let size = self.sizes[v];
            u.sort_unstable();
            u.dedup();
            // One shared condition alone is a sum that the search handles.
            let old = if u.len() > 1 {
                same.get(&u).copied()
            } else {
                None
            };
            let fits = old.filter(|&w| sizes[w as usize] * size <= VALUES);
            let of = fits.unwrap_or(sizes.len() as u32);
            if fits.is_none() {
                same.insert(u, of);
                sizes.push(1);
            }
            let step = sizes[of as usize];
            sizes[of as usize] *= size;
            digits.push(Digit { of, step, size });
        }
        if sizes.len() == n {
            return (self.clone(), digits);
        }
        let at: Vec<(u32, Vec<u32>)> = (digits.iter())
            .map(|d| {
                let all = 0..sizes[d.of as usize];
                (d.of, all.map(|p| d.at(p) as u32).collect())
            })
            .collect();
        (self.onto(sizes, &at), digits)
    }

    /// The same conditions on other unknowns. `at` says which of them decides
    /// an old one now, and which old position each of its positions means.
    pub(crate) fn onto(&self, sizes: Vec<usize>, at: &[(u32, Vec<u32>)]) -> Question {
        let read = |steps: &[Step]| -> Vec<Step> {
            let one = |s: &Step| match s {
                Step::Read(v, xs) => {
                    let (of, ps) = &at[*v as usize];
                    Step::Read(*of, ps.iter().map(|&p| xs[p as usize]).collect())
                }
                s => s.clone(),
            };
            steps.iter().map(one).collect()
        };
        let links = self.links.iter().map(|l| {
            let mut l = l.clone();
            for p in &mut l.pairs {
                let (of, ps) = &at[p.by as usize];
                p.yes = (ps.iter().zip(0..))
                    .filter(|(&q, _)| p.yes >> q & 1 == 1)
                    .fold(0, |s, (_, q)| s | 1 << q);
                p.by = *of;
            }
            l
        });
        Question {
            forms: (self.forms.iter())
                .map(|f| Form::new(f.op, f.rhs, read(&f.steps)))
                .collect(),
            links: links.collect(),
            distinct: (self.distinct.iter())
                .map(|all| all.iter().map(|s| read(s)).collect())
                .collect(),
            target: read(&self.target),
            sizes,
            helpers: 0,
        }
    }

    /// Ask for the conditions of the other question as well.
    pub(crate) fn join(&mut self, other: Question) {
        self.forms.extend(other.forms);
        self.links.extend(other.links);
        self.distinct.extend(other.distinct);
    }

    /// Conditions in one fixed spelling. Two questions with equal lists say
    /// the same. None: a condition has no spelling that shows it.
    pub(crate) fn spelled(&self, names: &mut HashMap<Vec<i64>, i64>) -> Option<Vec<i64>> {
        let mut name = |key: Vec<i64>| {
            let n = names.len() as i64;
            *names.entry(key).or_insert(n)
        };
        let mut steps = |steps: &[Step]| -> i64 {
            let mut ids: Vec<i64> = Vec::with_capacity(steps.len());
            for s in steps {
                let two = |k: i64, a: &u32, b: &u32| {
                    let (a, b) = (ids[*a as usize], ids[*b as usize]);
                    vec![k, a.min(b), a.max(b)]
                };
                let key = match s {
                    Step::Read(v, xs) => {
                        let xs = &xs[..self.sizes[*v as usize]];
                        [0, (*v).into()].iter().chain(xs).copied().collect()
                    }
                    Step::Sum(c, ts) => {
                        let mut ts: Vec<(i64, i64)> =
                            ts.iter().map(|(k, i)| (ids[*i as usize], *k)).collect();
                        ts.sort_unstable();
                        let ts = ts.iter().flat_map(|t| [t.0, t.1]);
                        [1, *c].into_iter().chain(ts).collect()
                    }
                    Step::Times(a, b) => two(2, a, b),
                    Step::Power(a, k) => vec![3, ids[*a as usize], (*k).into()],
                    Step::Most(a, b) => two(4, a, b),
                    Step::Fewest(a, b) => two(5, a, b),
                    Step::Rest(a, b) => vec![6, ids[*a as usize], ids[*b as usize]],
                    Step::Look(args, l) => [11, l.id.into()]
                        .into_iter()
                        .chain(args.iter().map(|&a| ids[a as usize]))
                        .collect(),
                    Step::Det(args) => [12]
                        .into_iter()
                        .chain(args.iter().map(|&a| ids[a as usize]))
                        .collect(),
                };
                ids.push(name(key));
            }
            *ids.last().unwrap()
        };
        let mut out = vec![];
        let mut keys = vec![];
        for f in &self.forms {
            let Some(row) = f.linear() else {
                keys.push(vec![8, f.op as i64, f.rhs, steps(&f.steps)]);
                continue;
            };
            let spell = |sign: i64| {
                let mut terms: Vec<(u32, Vec<i64>)> = vec![];
                let mut rhs = sign * row.rhs;
                for (v, xs) in &row.terms {
                    let xs = xs[..self.sizes[*v as usize]].iter().map(|x| sign * x);
                    let low = xs.clone().min().unwrap();
                    rhs -= low;
                    terms.push((*v, xs.map(|x| x - low).collect()));
                }
                terms.sort_unstable();
                let mut key = vec![7, row.op as i64, rhs];
                for (v, xs) in terms {
                    key.push(v.into());
                    key.extend(xs);
                }
                key
            };
            // An equation says the same with all signs turned.
            let key = spell(1);
            keys.push(if row.op == Op::AtMost {
                key
            } else {
                key.min(spell(-1))
            });
        }
        for l in &self.links {
            // Points have no names. What meets there tells them apart, as
            // long as no two pairs depend on the same thing.
            let mut seen = HashSet::new();
            if !l.fixed.is_empty() || !l.pairs.iter().all(|p| seen.insert((p.by, p.yes))) {
                return None;
            }
            let mut points: Vec<Vec<[i64; 4]>> = vec![vec![]; l.needed.len()];
            for p in &l.pairs {
                let (low, high) = (p.yes as i64, (p.yes >> 64) as i64);
                let to = i64::from(l.directed);
                points[p.a as usize].push([p.by.into(), low, high, 0]);
                points[p.b as usize].push([p.by.into(), low, high, to]);
            }
            let mut all: Vec<Vec<i64>> = vec![];
            for (mut at, &needed) in points.into_iter().zip(&l.needed) {
                at.sort_unstable();
                let head = [i64::from(needed), at.len() as i64];
                all.push(head.into_iter().chain(at.into_iter().flatten()).collect());
            }
            all.sort_unstable();
            let head = [9, i64::from(l.joined), i64::from(l.directed)];
            keys.push(head.into_iter().chain(all.into_iter().flatten()).collect());
        }
        for all in &self.distinct {
            let mut ids: Vec<i64> = all.iter().map(|s| steps(s)).collect();
            ids.sort_unstable();
            keys.push([10].into_iter().chain(ids).collect());
        }
        for key in keys {
            let n = names.len() as i64;
            out.push(*names.entry(key).or_insert(n));
        }
        out.sort_unstable();
        out.dedup();
        Some(out)
    }

    /// None: some value or some list is beyond what the search can hold.
    pub(super) fn state<W: Weight>(&self) -> Option<Setting<W>> {
        if self.sizes.iter().any(|&n| n == 0 || n > VALUES) {
            return None;
        }
        let (tied, digits) = self.tied();
        let (state, base, few) = tied.plain(false)?;
        let whole = if few { tied.plain(true) } else { None }.map(|p| p.0);
        let sizes = [Some(&state), whole.as_ref()];
        let count = sizes.into_iter().flatten().map(|s| s.vars.len()).max()?;
        Some(Setting {
            state,
            whole,
            count,
            base,
            digits,
        })
    }

    /// Determinants as sums of products.
    fn spelled_out(&self, steps: &[Step]) -> Vec<Step> {
        if !steps.iter().any(Step::is_det) {
            return steps.to_vec();
        }
        let all = |v: u32| Mask::MAX >> (128 - self.sizes[v as usize]);
        super::form::known(steps, all, true).unwrap_or_else(|n| vec![Step::Sum(n, vec![])])
    }

    /// Is a term of the target a determinant whose cells nothing else reads?
    fn apart(&self) -> bool {
        let of = |i: u32| match &self.target[i as usize] {
            Step::Det(ids) => Some(ids),
            _ => None,
        };
        let last = self.target.len() as u32;
        let ids = match self.target.last() {
            Some(Step::Sum(_, ts)) => ts.iter().find_map(|t| of(t.1)),
            Some(_) => of(last - 1),
            None => None,
        };
        let Some(ids) = ids else {
            return false;
        };
        let mut uses = vec![0; self.sizes.len()];
        let mut see = |steps: &[Step]| {
            for s in steps {
                if let Step::Read(v, _) = s {
                    uses[*v as usize] += 1;
                }
            }
        };
        see(&self.target);
        self.forms.iter().for_each(|f| see(&f.steps));
        self.distinct.iter().flatten().for_each(|s| see(s));
        for p in self.links.iter().flat_map(|l| &l.pairs) {
            uses[p.by as usize] += 2;
        }
        ids.iter().all(|&i| match &self.target[i as usize] {
            Step::Read(v, _) => uses[*v as usize] == 1,
            Step::Sum(_, ts) => ts.is_empty(),
            _ => false,
        })
    }

    fn plain<W: Weight>(&self, whole: bool) -> Option<(State<W>, W, bool)> {
        let mut s = Setup {
            sizes: self.sizes.clone(),
            funs: vec![],
            rows: vec![],
            known: HashMap::new(),
            tables: HashMap::new(),
            whole,
            few: false,
        };
        let mut cons: Vec<Con> = self
            .links
            .iter()
            .map(|l| Con::Links(Rc::new(l.clone())))
            .collect();
        let spelled = |steps: &[Step]| self.spelled_out(steps);
        for f in &self.forms {
            cons.extend(s.condition(&Form::new(f.op, f.rhs, spelled(&f.steps))));
        }
        for all in &self.distinct {
            let all: Vec<_> = all.iter().map(|steps| spelled(steps)).collect();
            cons.extend(s.differ(&all));
        }
        let target = if W::LEAST && self.apart() {
            self.target.clone()
        } else {
            spelled(&self.target)
        };
        let mut base = 0;
        let mut worth: BTreeMap<u32, Vec<i64>> = BTreeMap::new();
        if W::PRICED && !target.is_empty() {
            let last = target.len() as u32 - 1;
            let ts = match &target[last as usize] {
                Step::Sum(c, ts) => {
                    base = *c;
                    ts.clone()
                }
                _ => vec![(1, last)],
            };
            for (k, j) in ts {
                let (c, terms) = s.digits(&target, j);
                base += k * c;
                for (v, xs) in terms {
                    let w = worth.entry(v).or_insert_with(|| vec![0; xs.len()]);
                    w.iter_mut().zip(xs.iter()).for_each(|(w, x)| *w += k * x);
                }
            }
        }
        let mut rows = std::mem::take(&mut s.rows);
        groups(&mut rows, &mut cons, &s.sizes);
        if rows.len() > 1 && may(Rule::ShortRows) {
            super::thin::thin(&mut rows, &cons);
        }
        cons.extend(rows.into_iter().map(|r| Con::Row(Rc::new(r))));
        cons.append(&mut s.funs);
        let count = s.sizes.len();
        let mut gain = vec![None; count];
        for (v, w) in worth {
            if !w.iter().all(|&x| small(x)) {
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
        Some((state, W::worth(base), s.few))
    }

    fn run<W: Weight + Send>(
        &self,
        cap: Option<i64>,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<W>> {
        self.within(|| {
            let set = self.state::<W>()?;
            let mut s = Solver::new(set.count, left, usage);
            s.whole = set.whole;
            let w = s.start(set.state, cap).map(|w| w.times(&set.base));
            if w.is_err() {
                s.leave(set.base.cost());
            }
            Some(w)
        })
    }

    /// Every open unknown can add a level of nesting.
    fn within<T: Send>(&self, work: impl FnOnce() -> Option<T> + Send) -> Option<T> {
        let helper = crate::goal::rules::helper();
        std::thread::scope(|scope| {
            let thread = std::thread::Builder::new().stack_size(1 << 28);
            let work = move || helper.run(work);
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
            let Setting {
                mut state,
                mut whole,
                count,
                base,
                digits,
            } = self.state::<Cost>()?;
            let mut s = Solver::new(count, left, usage);
            s.whole = whole.clone();
            let found = (|| {
                let Some(v) = s.start(state.clone(), None)?.0 else {
                    return Ok(None);
                };
                s.least = Some(v);
                // Replay verifies the recorded example directly and only needs
                // the optimality step above, not the witness-construction calls.
                let saved = s.usage.record.take();
                let built = (|| -> Result<Vec<usize>> {
                    // Nothing costs less, so a choice that cannot cost this much
                    // has no way to go on.
                    let reach = |st: &State<Cost>| -> i64 {
                        let most = |(i, m): (usize, &Mask)| {
                            let g = st.gain[i].as_ref()?;
                            super::bits(*m).filter_map(|p| g[p].cost()).max()
                        };
                        st.dom.iter().enumerate().filter_map(most).sum()
                    };
                    let mut at = vec![0; self.sizes.len()];
                    for i in (0..at.len() - self.helpers).rev() {
                        let (d, all) = (&digits[i], self.sizes[i]);
                        let of = d.of as usize;
                        for p in 0..all {
                            let mut next = state.clone();
                            next.dom[of] &= d.mask(128, p);
                            s.whole = whole.clone();
                            if let Some(w) = &mut s.whole {
                                w.dom[of] &= d.mask(128, p);
                            }
                            if p + 1 == all
                                || reach(&next) >= v
                                    && s.start(next.clone(), Some(v + 1))?.0.is_some()
                            {
                                state = next;
                                whole = s.whole.take();
                                at[i] = p;
                                break;
                            }
                        }
                    }
                    Ok(at)
                })();
                s.usage.record = saved;
                let at = built?;
                Ok(Some((v + base.0.unwrap(), at)))
            })();
            if found.is_err() {
                s.leave(base.0);
            }
            Some(found)
        })
    }

    pub(crate) fn count(&self, left: &mut usize, usage: &mut ResourceUsage) -> Option<Result<Nat>> {
        self.run(None, left, usage)
    }
    pub(crate) fn total(
        &self,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Total>> {
        self.run(None, left, usage)
    }
    /// For each list of factors, what their product adds up to.
    /// When 2..=32 lists are requested, evaluates all of them in a single pass
    /// of the decomposed finite solver using the canonical `ProductVec` semiring.
    pub(crate) fn products(
        &self,
        lists: &[Vec<Factor>],
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Vec<Int>>> {
        if lists.is_empty() {
            return Some(Ok(vec![]));
        }
        if (2..=32).contains(&lists.len()) {
            let t_count = lists.len();
            return self.within(|| {
                let set = self.state::<ProductVec>()?;
                let priced = |st: &State<ProductVec>| {
                    let mut st = st.clone();
                    let mut by_var: BTreeMap<usize, Vec<Vec<Int>>> = BTreeMap::new();
                    for (t_idx, of) in lists.iter().enumerate() {
                        for (v, xs, k) in of {
                            let d = &set.digits[*v as usize];
                            let of_idx = d.of as usize;
                            let all = st.dom[of_idx];
                            let len = 128 - all.leading_zeros() as usize;
                            let grid = by_var
                                .entry(of_idx)
                                .or_insert_with(|| vec![vec![Int::one(); t_count]; len]);
                            for (p, row) in grid.iter_mut().enumerate() {
                                row[t_idx] *= Int::from(xs[d.at(p)]).pow(*k);
                            }
                        }
                    }
                    for (of_idx, grid) in by_var {
                        let gain: Vec<ProductVec> =
                            grid.into_iter().map(ProductVec::from_vec).collect();
                        st.gain[of_idx] = Some(Rc::new(gain));
                    }
                    st
                };
                let mut s = Solver::new(set.count, left, usage);
                s.whole = set.whole.as_ref().map(priced);
                Some(
                    s.start(priced(&set.state), None)
                        .map(|w| w.into_vec(t_count)),
                )
            });
        }
        self.within(|| {
            let set = self.state::<Product>()?;
            let priced = |st: &State<Product>, of: &[Factor]| {
                let mut st = st.clone();
                for (v, xs, k) in of {
                    let d = &set.digits[*v as usize];
                    let (all, at) = (st.dom[d.of as usize], &mut st.gain[d.of as usize]);
                    let old = at.take();
                    let gain = (0..128 - all.leading_zeros() as usize).map(|p| {
                        let one = Product(Int::from(xs[d.at(p)]).pow(*k));
                        old.as_ref().map_or(one.clone(), |g| g[p].times(&one))
                    });
                    *at = Some(Rc::new(gain.collect()));
                }
                st
            };
            let mut s = Solver::new(set.count, left, usage);
            let sums = lists.iter().map(|of| {
                s.whole = set.whole.as_ref().map(|st| priced(st, of));
                s.start(priced(&set.state, of), None).map(|w| w.0)
            });
            Some(sums.collect())
        })
    }
    /// For each list of arbitrary-precision factors `(var, values_per_seat)`,
    /// compute the exact product-sum over all feasible assignments using `Product(Int)`
    /// (or single-pass `ProductVec` when 2..=32 lists are evaluated together).
    pub(crate) fn products_big(
        &self,
        lists: &[Vec<(u32, Vec<Int>)>],
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Vec<Int>>> {
        if lists.is_empty() {
            return Some(Ok(vec![]));
        }
        if (2..=32).contains(&lists.len()) {
            let t_count = lists.len();
            return self.within(|| {
                let set = self.state::<ProductVec>()?;
                let priced = |st: &State<ProductVec>| {
                    let mut st = st.clone();
                    let mut by_var: BTreeMap<usize, Vec<Vec<Int>>> = BTreeMap::new();
                    for (t_idx, of) in lists.iter().enumerate() {
                        for (v, xs) in of {
                            let d = &set.digits[*v as usize];
                            let of_idx = d.of as usize;
                            let all = st.dom[of_idx];
                            let len = 128 - all.leading_zeros() as usize;
                            let grid = by_var
                                .entry(of_idx)
                                .or_insert_with(|| vec![vec![Int::one(); t_count]; len]);
                            for (p, row) in grid.iter_mut().enumerate() {
                                row[t_idx] *= &xs[d.at(p)];
                            }
                        }
                    }
                    for (of_idx, grid) in by_var {
                        let gain: Vec<ProductVec> =
                            grid.into_iter().map(ProductVec::from_vec).collect();
                        st.gain[of_idx] = Some(Rc::new(gain));
                    }
                    st
                };
                let mut s = Solver::new(set.count, left, usage);
                s.whole = set.whole.as_ref().map(priced);
                Some(
                    s.start(priced(&set.state), None)
                        .map(|w| w.into_vec(t_count)),
                )
            });
        }
        self.within(|| {
            let set = self.state::<Product>()?;
            let priced = |st: &State<Product>, of: &[(u32, Vec<Int>)]| {
                let mut st = st.clone();
                for (v, xs) in of {
                    let d = &set.digits[*v as usize];
                    let (all, at) = (st.dom[d.of as usize], &mut st.gain[d.of as usize]);
                    let old = at.take();
                    let gain = (0..128 - all.leading_zeros() as usize).map(|p| {
                        let one = Product(xs[d.at(p)].clone());
                        old.as_ref().map_or(one.clone(), |g| g[p].times(&one))
                    });
                    *at = Some(Rc::new(gain.collect()));
                }
                st
            };
            let mut s = Solver::new(set.count, left, usage);
            let sums = lists.iter().map(|of| {
                s.whole = set.whole.as_ref().map(|st| priced(st, of));
                s.start(priced(&set.state, of), None).map(|w| w.0)
            });
            Some(sums.collect())
        })
    }

    pub(crate) fn least(
        &self,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Cost>> {
        self.run(None, left, usage)
    }

    /// Guided replay of a least-cost question with a known claimed total.
    pub(crate) fn least_capped(
        &self,
        expected: Option<i64>,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Cost>> {
        self.within(|| {
            let set = self.state::<Cost>()?;
            let cap = match expected {
                Some(v) => {
                    let base = set.base.0?;
                    let Some(inner) = v.checked_sub(base) else {
                        return Some(Err(super::BAD_PLAN.into()));
                    };
                    inner.checked_add(1)
                }
                None => None,
            };
            let mut s = Solver::new(set.count, left, usage);
            s.whole = set.whole;
            let w = s.start(set.state, cap).map(|w| w.times(&set.base));
            if w.is_err() {
                s.leave(set.base.cost());
            }
            Some(w)
        })
    }

    /// Guided replay of an optimizer certificate: after the witness point has
    /// been verified independently, prove that no feasible choice costs less.
    pub(crate) fn no_better(
        &self,
        expected: i64,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<bool>> {
        self.within(|| {
            let set = self.state::<Cost>()?;
            let base = set.base.0?;
            let Some(inner) = expected.checked_sub(base) else {
                return Some(Err(super::BAD_PLAN.into()));
            };
            let mut s = Solver::new(set.count, left, usage);
            s.whole = set.whole;
            Some(s.start(set.state, Some(inner)).map(|w| w.0.is_none()))
        })
    }

    /// Build a `BigCost` state with arbitrary-precision additive/factored objective
    /// weights (lifting the `2^52` `BOUND` cap on finite optimization).
    fn state_big(&self, terms: &[BigTerm], mut base: Int) -> Option<Setting<BigCost>> {
        if self.sizes.iter().any(|&n| n == 0 || n > VALUES) {
            return None;
        }
        let mut bare = self.clone();
        bare.target.clear();
        let (tied, digits) = bare.tied();
        let (mut state, _, few) = tied.plain::<BigCost>(false)?;
        let mut whole = if few {
            tied.plain::<BigCost>(true)
        } else {
            None
        }
        .map(|p| p.0);
        let mut next_fun_id = 1u32 << 28;
        let add_gain = |st: &mut State<BigCost>, var: usize, delta: &[Int]| {
            let m = st.dom[var];
            let len = 128 - m.leading_zeros() as usize;
            let mut cur = match st.gain[var].take() {
                Some(g) => (*g).clone(),
                None => vec![BigCost::unit(); len],
            };
            if cur.len() < len {
                cur.resize(len, BigCost::unit());
            }
            for (g, d) in cur.iter_mut().zip(delta) {
                *g = g.times(&BigCost(Some(d.clone())));
            }
            st.gain[var] = Some(Rc::new(cur));
        };
        for (coeff, factors) in terms {
            if factors.is_empty() {
                base += coeff;
                continue;
            }
            if let [(v, xs, power)] = &factors[..] {
                let d = &digits[*v as usize];
                let of = d.of as usize;
                let len = tied.sizes[of];
                let delta: Vec<Int> = (0..len)
                    .map(|p| coeff * Int::from(xs[d.at(p)]).pow(*power))
                    .collect();
                add_gain(&mut state, of, &delta);
                if let Some(w) = &mut whole {
                    add_gain(w, of, &delta);
                }
                continue;
            }
            // Multi-variable product with large coefficient: compute its small table
            // into a helper variable and attach the arbitrary-precision weight there.
            let mut grouped: BTreeMap<u32, Vec<(usize, List, u32)>> = BTreeMap::new();
            for (v, xs, power) in factors {
                let d = &digits[*v as usize];
                grouped
                    .entry(d.of)
                    .or_default()
                    .push((*v as usize, xs.clone(), *power));
            }
            let args: Vec<u32> = grouped.keys().copied().collect();
            let sizes: Vec<usize> = args.iter().map(|&u| tied.sizes[u as usize]).collect();
            let total_combos = sizes.iter().try_fold(1usize, |n, &s| n.checked_mul(s))?;
            if total_combos > ENTRIES {
                return None;
            }
            let mut pick = vec![0usize; sizes.len()];
            let mut out = Vec::with_capacity(total_combos);
            for mut k in 0..total_combos {
                for (p, s) in pick.iter_mut().zip(&sizes) {
                    *p = k % s;
                    k /= s;
                }
                let mut prod = 1i64;
                for (&u, &pos) in args.iter().zip(&pick) {
                    for (orig_v, xs, power) in &grouped[&u] {
                        let d = &digits[*orig_v];
                        let val = xs[d.at(pos)].checked_pow(*power)?;
                        prod = prod.checked_mul(val)?;
                    }
                }
                out.push(prod);
            }
            let mut values = out.clone();
            values.sort_unstable();
            values.dedup();
            if values.len() > VALUES {
                return None;
            }
            let to: Vec<u8> = out
                .iter()
                .map(|x| values.binary_search(x).unwrap() as u8)
                .collect();
            let commutes = matches!(sizes[..], [n, m] if n == m && (0..total_combos).all(|t| to[t] == to[t / n + t % n * n]));
            let fun = Rc::new(Fun {
                id: next_fun_id,
                sizes,
                to,
                commutes,
            });
            next_fun_id += 1;
            let helper_gain: Vec<BigCost> = values
                .iter()
                .map(|&val| BigCost(Some(coeff * Int::from(val))))
                .collect();
            let helper_dom = Mask::MAX >> (128 - values.len());
            for st in [Some(&mut state), whole.as_mut()].into_iter().flatten() {
                let u = st.vars.len() as u32;
                st.vars.push(u);
                st.dom.push(helper_dom);
                st.gain.push(Some(Rc::new(helper_gain.clone())));
                let slots = args.iter().chain([&u]).map(|&v| (v, 0)).collect();
                st.cons.push(Con::Table(Rc::new(Table {
                    fun: fun.clone(),
                    slots,
                })));
            }
        }
        let count = state
            .vars
            .len()
            .max(whole.as_ref().map_or(0, |w| w.vars.len()));
        Some(Setting {
            state,
            whole,
            count,
            base: BigCost(Some(base)),
            digits,
        })
    }

    /// Arbitrary-precision minimum over finite choices (no `2^52` cap).
    pub(crate) fn least_big(
        &self,
        terms: &[BigTerm],
        base: Int,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<BigCost>> {
        self.within(|| {
            let set = self.state_big(terms, base)?;
            let mut s = Solver::new(set.count, left, usage);
            s.whole = set.whole;
            Some(s.start(set.state, None).map(|w| w.times(&set.base)))
        })
    }

    /// Arbitrary-precision minimum with attaining assignment (no `2^52` cap).
    #[allow(clippy::type_complexity)]
    pub(crate) fn best_big(
        &self,
        terms: &[BigTerm],
        base: Int,
        left: &mut usize,
        usage: &mut ResourceUsage,
    ) -> Option<Result<Option<(Int, Vec<usize>)>>> {
        self.within(|| {
            let Setting {
                mut state,
                mut whole,
                count,
                base,
                digits,
            } = self.state_big(terms, base)?;
            let mut s = Solver::new(count, left, usage);
            s.whole = whole.clone();
            let found = (|| {
                let Some(v) = s.start(state.clone(), None)?.0 else {
                    return Ok(None);
                };
                let saved = s.usage.record.take();
                s.big_cap = Some(&v + Int::one());
                let built = (|| -> Result<Vec<usize>> {
                    let bounds = |st: &State<BigCost>| -> (Int, Int) {
                        let mut lo = Int::zero();
                        let mut hi = Int::zero();
                        for (i, &m) in st.dom.iter().enumerate() {
                            let Some(g) = &st.gain[i] else { continue };
                            let mut v_lo: Option<&Int> = None;
                            let mut v_hi: Option<&Int> = None;
                            for p in bits(m) {
                                if let Some(c) = g[p].big_cost() {
                                    v_lo = Some(v_lo.map_or(c, |old| old.min(c)));
                                    v_hi = Some(v_hi.map_or(c, |old| old.max(c)));
                                }
                            }
                            if let Some(c) = v_lo {
                                lo += c;
                            }
                            if let Some(c) = v_hi {
                                hi += c;
                            }
                        }
                        (lo, hi)
                    };
                    let mut at = vec![0; self.sizes.len()];
                    for i in (0..at.len() - self.helpers).rev() {
                        let (d, all) = (&digits[i], self.sizes[i]);
                        let of = d.of as usize;
                        for p in 0..all {
                            let mut next = state.clone();
                            next.dom[of] &= d.mask(128, p);
                            if next.dom[of] == 0 {
                                continue;
                            }
                            s.whole = whole.clone();
                            if let Some(w) = &mut s.whole {
                                w.dom[of] &= d.mask(128, p);
                            }
                            if p + 1 == all {
                                state = next;
                                whole = s.whole.take();
                                at[i] = p;
                                break;
                            }
                            let (lo, hi) = bounds(&next);
                            if lo <= v
                                && hi >= v
                                && s.start(next.clone(), None)?.0.as_ref() == Some(&v)
                            {
                                state = next;
                                whole = s.whole.take();
                                at[i] = p;
                                break;
                            }
                        }
                    }
                    Ok(at)
                })();
                s.big_cap = None;
                s.usage.record = saved;
                let at = built?;
                Ok(Some((v + base.0.unwrap(), at)))
            })();
            Some(found)
        })
    }
}
