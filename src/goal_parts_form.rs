//! A condition on an exact integer expression. Whatever becomes known is
//! put in, and an expression of one unknown becomes a list of its values.
use super::{
    add, bits, det, first, name::mix, single, Con, Field, List, Mask, Op, Out, Pair, Rc, Row,
};
use num_integer::Integer;
use std::sync::Arc;

/// One step of an expression. Steps refer to earlier ones by index.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Step {
    /// What the position of one unknown is worth.
    Read(u32, List),
    Sum(i64, Vec<(i64, u32)>),
    Times(u32, u32),
    Power(u32, u32),
    Most(u32, u32),
    Fewest(u32, u32),
    Rest(u32, u32),
    /// Any other function, given by its values.
    Look(Vec<u32>, Arc<Look>),
    /// The determinant of a square of steps, row by row.
    Det(Vec<u32>),
}
/// A function of a few numbers. Each argument has a sorted list of values,
/// the last one counts fastest.
#[derive(Debug, PartialEq, Eq, Hash)]
pub(crate) struct Look {
    /// No two tables of one question share it.
    pub id: u32,
    pub args: Vec<Vec<i64>>,
    pub values: Vec<i64>,
    pub ends: (i64, i64),
}
impl Look {
    pub(crate) fn at(&self, xs: impl Iterator<Item = i64>) -> i64 {
        let index = xs.zip(&self.args).fold(0, |n, (x, list)| {
            n * list.len() + list.binary_search(&x).unwrap_or(0)
        });
        self.values[index]
    }
}
#[derive(Clone, Debug)]
pub(crate) struct Form {
    pub op: Op,
    pub rhs: i64,
    pub steps: Vec<Step>,
    pub scope: Vec<u32>,
}

/// A step once the known positions are put in.
#[derive(Clone)]
pub(super) enum Val {
    Num(i64),
    One(u32, List),
    Many(u32),
}

pub(super) fn apply(s: &Step, a: i64, b: i64) -> i64 {
    match s {
        Step::Times(..) => a * b,
        Step::Power(_, k) => a.pow(*k),
        Step::Most(..) => a.max(b),
        Step::Fewest(..) => a.min(b),
        _ => a % b,
    }
}

impl Form {
    pub(crate) fn new(op: Op, rhs: i64, steps: Vec<Step>) -> Self {
        let mut f = Self {
            op,
            rhs,
            steps,
            scope: vec![],
        };
        f.find_scope();
        f
    }
    fn find_scope(&mut self) {
        self.scope = self
            .steps
            .iter()
            .filter_map(|s| match s {
                Step::Read(v, _) => Some(*v),
                _ => None,
            })
            .collect();
        self.scope.sort_unstable();
        self.scope.dedup();
    }

    /// Which part every unknown plays: the way from it to the result.
    pub(super) fn roles(&self, mut add: impl FnMut(u32, u64)) {
        let mut way = vec![0u64; self.steps.len()];
        *way.last_mut().unwrap() = 1;
        for (i, s) in self.steps.iter().enumerate().rev() {
            let own = way[i];
            let kind = match s {
                Step::Read(v, xs) => {
                    add(*v, xs.iter().fold(own, |h, &x| mix(h, x as u64)));
                    continue;
                }
                Step::Sum(_, ts) => {
                    for &(k, j) in ts {
                        let j = &mut way[j as usize];
                        *j = j.wrapping_add(mix(own, k as u64));
                    }
                    continue;
                }
                Step::Times(..) => 1,
                Step::Power(_, k) => 16 + u64::from(*k),
                Step::Most(..) => 2,
                Step::Fewest(..) => 3,
                Step::Rest(..) => 4,
                Step::Look(_, l) => u64::from(l.id) << 32 | 5,
                Step::Det(_) => 6,
            };
            // The arguments of these functions differ by their place.
            let apart = matches!(s, Step::Rest(..) | Step::Look(..));
            let mut slot = 0;
            s.args(|j| {
                let j = &mut way[j as usize];
                *j = j.wrapping_add(mix(mix(own, kind), slot));
                slot += u64::from(apart);
            });
        }
    }

    /// The value of every step at one choice of positions.
    pub(super) fn run(&self, at: impl Fn(u32) -> usize, regs: &mut Vec<i64>) -> i64 {
        regs.clear();
        for s in &self.steps {
            let r = |i: &u32| regs[*i as usize];
            let v = match s {
                Step::Read(v, xs) => xs[at(*v)],
                Step::Sum(c, ts) => c + ts.iter().map(|(k, i)| k * r(i)).sum::<i64>(),
                Step::Power(a, _) => apply(s, r(a), 0),
                Step::Times(a, b) | Step::Most(a, b) | Step::Fewest(a, b) | Step::Rest(a, b) => {
                    apply(s, r(a), r(b))
                }
                Step::Look(args, l) => l.at(args.iter().map(r)),
                Step::Det(ids) => {
                    let cells = ids.iter().map(|i| r(i).into()).collect();
                    det::value(ids.len().isqrt(), cells)
                }
            };
            regs.push(v);
        }
        *regs.last().unwrap()
    }

    /// The least and the greatest value still possible of each step, or wider.
    fn reach(&self, get: impl Fn(u32) -> Mask) -> Vec<(i64, i64)> {
        let mut at: Vec<(i64, i64)> = Vec::with_capacity(self.steps.len());
        for s in &self.steps {
            let r = |i: &u32| at[*i as usize];
            let v = match s {
                Step::Read(v, xs) => super::ends(xs, get(*v)),
                Step::Sum(c, ts) => ts.iter().fold((*c, *c), |(lo, hi), (k, i)| {
                    let (a, b) = (r(i).0 * k, r(i).1 * k);
                    (lo + a.min(b), hi + a.max(b))
                }),
                Step::Times(a, b) if a == b => square(r(a), 2),
                Step::Times(a, b) => {
                    let ((a, b), (c, d)) = (r(a), r(b));
                    let all = [a * c, a * d, b * c, b * d];
                    (*all.iter().min().unwrap(), *all.iter().max().unwrap())
                }
                Step::Power(a, k) => square(r(a), *k),
                Step::Most(a, b) => (r(a).0.max(r(b).0), r(a).1.max(r(b).1)),
                Step::Fewest(a, b) => (r(a).0.min(r(b).0), r(a).1.min(r(b).1)),
                Step::Rest(a, b) => {
                    let top = r(b).0.abs().max(r(b).1.abs()) - 1;
                    let (lo, hi) = r(a);
                    (
                        if lo < 0 { -top } else { 0 },
                        if hi > 0 { top.min(hi) } else { 0 },
                    )
                }
                Step::Look(_, l) => l.ends,
                Step::Det(ids) => det::reach(&ids.iter().map(r).collect::<Vec<_>>()),
            };
            at.push(v);
        }
        at
    }

    /// The least and the greatest value over all positions, or wider.
    pub(super) fn range(&self, sizes: &[usize]) -> (i64, i64) {
        let all = |v: u32| Mask::MAX >> (128 - sizes[v as usize]);
        *self.reach(all).last().unwrap()
    }

    /// What the rest of the expression allows bounds each part of it, down
    /// to the positions of the unknowns. False: nothing fits.
    fn narrow(&self, f: &mut Field, at: &[(i64, i64)]) -> bool {
        let mut want = at.to_vec();
        let last = at.len() - 1;
        want[last] = match self.op {
            Op::Equal => (self.rhs, self.rhs),
            Op::AtMost => (at[last].0, self.rhs),
            Op::Differ => return true,
        };
        let meet = |x: &mut (i64, i64), lo: i64, hi: i64| *x = (x.0.max(lo), x.1.min(hi));
        for i in (0..=last).rev() {
            let (lo, hi) = (want[i].0.max(at[i].0), want[i].1.min(at[i].1));
            if lo > hi {
                return false;
            }
            match &self.steps[i] {
                Step::Read(v, xs) => {
                    if (lo, hi) == at[i] {
                        continue;
                    }
                    let fits = bits(f.get(*v)).filter(|&p| (lo..=hi).contains(&xs[p]));
                    let keep = fits.fold(0, |m, p| m | 1 << p);
                    if !f.keep(*v, keep) {
                        return false;
                    }
                }
                Step::Sum(_, ts) => {
                    for &(k, j) in ts.iter().filter(|t| t.0 != 0) {
                        let (a, b) = at[j as usize];
                        let (a, b) = ((a * k).min(b * k), (a * k).max(b * k));
                        // The others add up to at least this and at most that.
                        let (low, high) = (at[i].0 - a, at[i].1 - b);
                        let (a, b) = quotient((lo - high, hi - low), (k, k));
                        meet(&mut want[j as usize], a, b);
                    }
                }
                &Step::Times(a, b) if a != b => {
                    for (x, y) in [(a, b), (b, a)] {
                        let by = at[y as usize];
                        if by.0 > 0 || by.1 < 0 {
                            let (a, b) = quotient((lo, hi), by);
                            meet(&mut want[x as usize], a, b);
                        }
                    }
                }
                &Step::Times(a, _) | &Step::Power(a, 2) => {
                    let r = root(hi, 2);
                    meet(&mut want[a as usize], -r, r);
                }
                &Step::Power(a, k) if at[a as usize].0 >= 0 => {
                    meet(&mut want[a as usize], 0, root(hi, k));
                }
                &Step::Most(a, b) => {
                    for (x, y) in [(a, b), (b, a)] {
                        let least = if at[y as usize].1 < lo { lo } else { i64::MIN };
                        meet(&mut want[x as usize], least, hi);
                    }
                }
                &Step::Fewest(a, b) => {
                    for (x, y) in [(a, b), (b, a)] {
                        let most = if at[y as usize].0 > hi { hi } else { i64::MAX };
                        meet(&mut want[x as usize], lo, most);
                    }
                }
                _ => {}
            }
        }
        true
    }

    /// Put in what is known. The result reads open unknowns only.
    fn fold(&self, f: &Field) -> Result<Form, i64> {
        let steps = known(&self.steps, |v| f.get(v), false)?;
        Ok(Form::new(self.op, self.rhs, steps))
    }
    /// Terms of the sum on the left, if every one reads one unknown only.
    pub(super) fn linear(&self) -> Option<Row> {
        let row = |rhs, terms| Some(Row::new(self.op, false, rhs, terms));
        match self.steps.last().unwrap() {
            Step::Read(v, xs) => row(self.rhs, vec![(*v, xs.clone())]),
            Step::Sum(c, ts) => {
                let mut terms = vec![];
                for (k, i) in ts {
                    let Step::Read(v, xs) = &self.steps[*i as usize] else {
                        return None;
                    };
                    add(&mut terms, *v, xs.iter().map(|x| k * x).collect());
                }
                row(self.rhs - c, terms)
            }
            _ => None,
        }
    }

    pub(super) fn revise(self: &Rc<Self>, f: &mut Field, out: &mut Out) -> bool {
        let mut form = self.clone();
        if self.scope.iter().any(|&v| !f.open(v)) {
            match self.fold(f) {
                Err(n) => return self.op.holds(n, self.rhs),
                Ok(new) => form = Rc::new(new),
            }
            if let Some(row) = form.linear() {
                return Rc::new(row).revise(f, out);
            }
        }
        let at = form.reach(|v| f.get(v));
        let (lo, hi) = at[at.len() - 1];
        match self.op {
            Op::AtMost if lo > self.rhs => return false,
            Op::AtMost if hi <= self.rhs => return true,
            Op::Equal if lo > self.rhs || hi < self.rhs => return false,
            Op::Equal if lo == hi => return true,
            Op::Differ if lo > self.rhs || hi < self.rhs => return true,
            Op::Differ if lo == hi => return false,
            _ => {}
        }
        let ways = form.scope.iter().fold(1usize, |n, &v| {
            n.saturating_mul(f.get(v).count_ones() as usize)
        });
        if ways > 4096 {
            let fits = form.narrow(f, &at);
            out.cons.push(Con::Form(form));
            return fits;
        }
        let n = form.scope.len();
        let mut seen: Vec<Mask> = vec![0; n];
        let mut full = true;
        let mut ok = vec![];
        if n == 2 {
            ok = vec![0; 128 - f.get(form.scope[0]).leading_zeros() as usize];
        }
        form.combos(f, |pick, v| {
            if self.op.holds(v, self.rhs) {
                seen.iter_mut().zip(pick).for_each(|(s, &p)| *s |= 1 << p);
                if let [a, b] = *pick {
                    ok[a] |= 1 << b;
                }
            } else {
                full = false;
            }
        });
        if full {
            return true;
        }
        if form.scope.iter().zip(&seen).any(|(&v, &s)| !f.keep(v, s)) {
            return false;
        }
        match form.scope[..] {
            [_] => {}
            [a, b] => out.pairs.push(Pair { a, b, ok }),
            _ => out.cons.push(Con::Form(form)),
        }
        true
    }

    /// Visit every choice of positions with the value of the expression.
    fn combos(&self, f: &Field, mut see: impl FnMut(&[usize], i64)) {
        let lists: Vec<Vec<usize>> = self
            .scope
            .iter()
            .map(|&v| bits(f.get(v)).collect())
            .collect();
        let mut at = vec![0; lists.len()];
        let mut pick: Vec<usize> = lists.iter().map(|l| l[0]).collect();
        let slot = |v: u32| self.scope.iter().position(|&u| u == v).unwrap();
        let mut regs = Vec::with_capacity(self.steps.len());
        loop {
            let v = self.run(|v| pick[slot(v)], &mut regs);
            see(&pick, v);
            let mut i = 0;
            loop {
                if i == at.len() {
                    return;
                }
                at[i] += 1;
                if at[i] < lists[i].len() {
                    pick[i] = lists[i][at[i]];
                    break;
                }
                at[i] = 0;
                pick[i] = lists[i][0];
                i += 1;
            }
        }
    }

    pub(super) fn renamed(&self, out: u32, by: u32, through: &impl Fn(&List) -> List) -> Form {
        let steps = self.steps.iter().map(|s| match s {
            Step::Read(v, xs) if *v == out => Step::Read(by, through(xs)),
            _ => s.clone(),
        });
        Form::new(self.op, self.rhs, steps.collect())
    }
    pub(super) fn reads(&self, mut see: impl FnMut(u32, &List)) {
        for s in &self.steps {
            if let Step::Read(v, xs) = s {
                see(*v, xs);
            }
        }
    }
}

/// The steps with everything known put in, or the number that they come to.
/// If need be, determinants become sums of products.
pub(super) fn known(
    steps: &[Step],
    get: impl Fn(u32) -> Mask,
    spell: bool,
) -> Result<Vec<Step>, i64> {
    let mut out: Vec<Step> = vec![];
    let mut vals: Vec<Val> = Vec::with_capacity(steps.len());
    for s in steps {
        let v = match s {
            Step::Read(v, xs) => {
                let m = get(*v);
                let x = xs[first(m)];
                if single(m) || bits(m).all(|p| xs[p] == x) {
                    Val::Num(x)
                } else {
                    Val::One(*v, xs.clone())
                }
            }
            Step::Sum(c, ts) => sum(*c, ts, &vals, &mut out, &get),
            Step::Power(a, _) => binary(s, vals[*a as usize].clone(), Val::Num(0), &mut out),
            Step::Times(a, b) | Step::Most(a, b) | Step::Fewest(a, b) | Step::Rest(a, b) => {
                let (a, b) = (vals[*a as usize].clone(), vals[*b as usize].clone());
                binary(s, a, b, &mut out)
            }
            Step::Look(args, l) => {
                look(l, args.iter().map(|&a| vals[a as usize].clone()), &mut out)
            }
            Step::Det(ids) => {
                let cells: Vec<Val> = ids.iter().map(|&a| vals[a as usize].clone()).collect();
                if spell {
                    minors(&cells, &mut out, &get)
                } else {
                    filled(cells, &mut out, &get)
                }
            }
        };
        vals.push(v);
    }
    let last = match vals.pop().unwrap() {
        Val::Num(n) => return Err(n),
        v => emit(v, &mut out),
    };
    Ok(compact(out, last))
}

/// A determinant as sums of products: minors of the last rows first, each
/// shared by all that need it.
fn minors(cells: &[Val], out: &mut Vec<Step>, get: impl Fn(u32) -> Mask) -> Val {
    let n = cells.len().isqrt();
    let mut minors = vec![Val::Num(1)];
    for mask in 1usize..1 << n {
        let row = n - mask.count_ones() as usize;
        let (mut vals, mut terms) = (vec![], vec![]);
        for (k, j) in (0..n).filter(|j| mask >> j & 1 == 1).enumerate() {
            let (a, b) = (cells[row * n + j].clone(), minors[mask ^ 1 << j].clone());
            if matches!(a, Val::Num(0)) || matches!(b, Val::Num(0)) {
                continue;
            }
            terms.push((if k % 2 == 0 { 1 } else { -1 }, vals.len() as u32));
            vals.push(binary(&Step::Times(0, 0), a, b, out));
        }
        minors.push(sum(0, &terms, &vals, out, &get));
    }
    minors.pop().unwrap()
}

/// A determinant with some cells known.
fn filled(cells: Vec<Val>, out: &mut Vec<Step>, get: impl Fn(u32) -> Mask) -> Val {
    let n = cells.len().isqrt();
    let known = |k: usize| match cells[k] {
        Val::Num(x) => Some(x),
        _ => None,
    };
    let zero = |at: &dyn Fn(usize) -> usize| (0..n).all(|j| known(at(j)) == Some(0));
    if (0..n).any(|i| zero(&|j| i * n + j) || zero(&|j| j * n + i)) {
        return Val::Num(0);
    }
    let open: Vec<usize> = (0..n * n).filter(|&k| known(k).is_none()).collect();
    let Some(&at) = open.first() else {
        let cells = (0..n * n).map(|k| known(k).unwrap().into());
        return Val::Num(det::value(n, cells.collect()));
    };
    // It is a sum over the cells of any one line.
    let row = open.iter().all(|k| k / n == at / n);
    if row || open.iter().all(|k| k % n == at % n) {
        let place = |i: usize, j: usize| if row { i * n + j } else { j * n + i };
        let line = if row { at / n } else { at % n };
        let by = det::cofactors(n, line, |i, j| known(place(i, j)).unwrap());
        let ts: Vec<(i64, u32)> = by.into_iter().zip(0..).collect();
        let cells: Vec<Val> = (0..n).map(|j| cells[place(line, j)].clone()).collect();
        return sum(0, &ts, &cells, out, get);
    }
    let mut seen: Vec<(i64, u32)> = vec![];
    let ids = cells.into_iter().map(|v| {
        let Val::Num(x) = v else {
            return emit(v, out);
        };
        let old = seen.iter().find(|s| s.0 == x).map(|s| s.1);
        old.unwrap_or_else(|| {
            let i = emit(v, out);
            seen.push((x, i));
            i
        })
    });
    let ids = ids.collect();
    out.push(Step::Det(ids));
    Val::Many(out.len() as u32 - 1)
}

/// Whole numbers x with x*y between lo and hi for some y between c and d,
/// which have the same sign.
fn quotient((lo, hi): (i64, i64), (c, d): (i64, i64)) -> (i64, i64) {
    if d < 0 {
        return quotient((-hi, -lo), (-d, -c));
    }
    let low = if lo > 0 { d } else { c };
    let high = if hi > 0 { c } else { d };
    (Integer::div_ceil(&lo, &low), Integer::div_floor(&hi, &high))
}

/// The greatest r >= 0 whose power is at most x >= 0.
fn root(x: i64, k: u32) -> i64 {
    let (mut r, mut step) = (0, 1i64 << (62 / k.max(1)));
    while step > 0 {
        if (r + step).checked_pow(k).is_some_and(|p| p <= x) {
            r += step;
        }
        step /= 2;
    }
    r
}

fn square((lo, hi): (i64, i64), k: u32) -> (i64, i64) {
    let (a, b) = (lo.pow(k), hi.pow(k));
    if k % 2 == 1 {
        (a, b)
    } else if lo <= 0 && hi >= 0 {
        (0, a.max(b))
    } else {
        (a.min(b), a.max(b))
    }
}

fn emit(v: Val, out: &mut Vec<Step>) -> u32 {
    out.push(match v {
        Val::Many(i) => return i,
        Val::One(v, xs) => Step::Read(v, xs),
        Val::Num(n) => Step::Sum(n, vec![]),
    });
    out.len() as u32 - 1
}

fn binary(s: &Step, a: Val, b: Val, out: &mut Vec<Step>) -> Val {
    let zip = |xs: &List, ys: &List| -> List {
        xs.iter()
            .zip(ys.iter())
            .map(|(x, y)| apply(s, *x, *y))
            .collect()
    };
    match (&a, &b) {
        (Val::Num(x), Val::Num(y)) => return Val::Num(apply(s, *x, *y)),
        (Val::One(v, xs), Val::Num(y)) => {
            return Val::One(*v, xs.iter().map(|x| apply(s, *x, *y)).collect())
        }
        (Val::Num(x), Val::One(v, ys)) if !matches!(s, Step::Rest(..)) => {
            return Val::One(*v, ys.iter().map(|y| apply(s, *x, *y)).collect())
        }
        (Val::One(v, xs), Val::One(w, ys)) if v == w && !matches!(s, Step::Rest(..)) => {
            return Val::One(*v, zip(xs, ys))
        }
        (Val::Many(i), Val::Num(k)) | (Val::Num(k), Val::Many(i))
            if matches!(s, Step::Times(..)) =>
        {
            if *k == 0 {
                return Val::Num(0);
            }
            let ts = match &out[*i as usize] {
                Step::Sum(c, ts) => (c * k, ts.iter().map(|(q, j)| (q * k, *j)).collect()),
                _ => (0, vec![(*k, *i)]),
            };
            out.push(Step::Sum(ts.0, ts.1));
            return Val::Many(out.len() as u32 - 1);
        }
        _ => {}
    }
    let power = matches!(s, Step::Power(..));
    let a = emit(a, out);
    let b = if power { 0 } else { emit(b, out) };
    out.push(match s {
        Step::Times(..) => Step::Times(a.min(b), a.max(b)),
        Step::Most(..) => Step::Most(a.min(b), a.max(b)),
        Step::Fewest(..) => Step::Fewest(a.min(b), a.max(b)),
        Step::Power(_, k) => Step::Power(a, *k),
        _ => Step::Rest(a, b),
    });
    Val::Many(out.len() as u32 - 1)
}

/// A table with some arguments known.
fn look(l: &Arc<Look>, args: impl Iterator<Item = Val>, out: &mut Vec<Step>) -> Val {
    let args: Vec<Val> = args.collect();
    let mut on: Option<(u32, usize)> = None;
    let plain = args.iter().all(|a| match a {
        Val::Num(_) => true,
        Val::One(v, xs) => on.get_or_insert((*v, xs.len())).0 == *v,
        Val::Many(_) => false,
    });
    if plain {
        let at = |p: usize| {
            l.at(args.iter().map(|a| match a {
                Val::One(_, xs) => xs[p],
                Val::Num(n) => *n,
                Val::Many(_) => unreachable!(),
            }))
        };
        return match on {
            None => Val::Num(at(0)),
            Some((v, n)) => Val::One(v, (0..n).map(at).collect()),
        };
    }
    let args = args.into_iter().map(|a| emit(a, out)).collect();
    out.push(Step::Look(args, l.clone()));
    Val::Many(out.len() as u32 - 1)
}

fn sum(
    c: i64,
    ts: &[(i64, u32)],
    vals: &[Val],
    out: &mut Vec<Step>,
    get: impl Fn(u32) -> Mask,
) -> Val {
    let mut c = c;
    let mut ones: Vec<(u32, List)> = vec![];
    let mut many: Vec<(i64, u32)> = vec![];
    let scaled = |xs: &List, k: i64| -> List {
        if k == 1 {
            xs.clone()
        } else {
            xs.iter().map(|x| k * x).collect()
        }
    };
    for (k, i) in ts {
        match &vals[*i as usize] {
            Val::Num(n) => c += k * n,
            Val::One(v, xs) => add(&mut ones, *v, scaled(xs, *k)),
            Val::Many(j) => match &out[*j as usize] {
                Step::Sum(d, us) => {
                    c += k * d;
                    for (q, j) in us {
                        match &out[*j as usize] {
                            Step::Read(v, xs) => add(&mut ones, *v, scaled(xs, k * q)),
                            _ => many.push((k * q, *j)),
                        }
                    }
                }
                _ => many.push((*k, *j)),
            },
        }
    }
    many.sort_unstable_by_key(|t| t.1);
    many.dedup_by(|a, b| {
        let same = a.1 == b.1;
        if same {
            b.0 += a.0;
        }
        same
    });
    many.retain(|t| t.0 != 0);
    ones.retain(|(v, xs)| {
        let m = get(*v);
        let x = xs[first(m)];
        let flat = bits(m).all(|p| xs[p] == x);
        if flat {
            c += x;
        }
        !flat
    });
    match (&ones[..], &many[..]) {
        ([], []) => return Val::Num(c),
        ([(v, xs)], []) => return Val::One(*v, xs.iter().map(|x| x + c).collect()),
        ([], [(1, i)]) if c == 0 => return Val::Many(*i),
        _ => {}
    }
    let mut terms = vec![];
    for (v, xs) in ones {
        terms.push((1, emit(Val::One(v, xs), out)));
    }
    terms.extend(many);
    out.push(Step::Sum(c, terms));
    Val::Many(out.len() as u32 - 1)
}

/// The steps of a difference.
pub(super) fn minus(a: &[Step], b: &[Step]) -> Vec<Step> {
    let mut out = vec![];
    let (mut base, mut terms) = (0, vec![]);
    for (sign, steps) in [(1, a), (-1, b)] {
        let (start, last) = (out.len() as u32, steps.len() as u32 - 1);
        match &steps[last as usize] {
            Step::Sum(c, ts) => {
                base += sign * c;
                terms.extend(ts.iter().map(|(k, j)| (sign * k, start + j)));
            }
            _ => terms.push((sign, start + last)),
        }
        out.extend(steps.iter().map(|s| s.moved(|j| start + j)));
    }
    out.push(Step::Sum(base, terms));
    let last = out.len() as u32 - 1;
    compact(out, last)
}

/// Keep the steps that the last one needs.
pub(super) fn compact(steps: Vec<Step>, last: u32) -> Vec<Step> {
    let mut need = vec![false; last as usize + 1];
    need[last as usize] = true;
    for i in (0..=last as usize).rev() {
        if need[i] {
            steps[i].args(|j| need[j as usize] = true);
        }
    }
    let mut new = vec![0; need.len()];
    let mut out = vec![];
    for (i, s) in steps.iter().enumerate().take(need.len()) {
        if need[i] {
            new[i] = out.len() as u32;
            out.push(s.moved(|j| new[j as usize]));
        }
    }
    out
}

impl Step {
    pub(super) fn is_det(&self) -> bool {
        matches!(self, Step::Det(_))
    }
    /// The same step on other places.
    fn moved(&self, at: impl Fn(u32) -> u32) -> Step {
        match self {
            Step::Read(..) => self.clone(),
            Step::Sum(c, ts) => Step::Sum(*c, ts.iter().map(|&(k, j)| (k, at(j))).collect()),
            &Step::Times(a, b) => Step::Times(at(a), at(b)),
            &Step::Power(a, k) => Step::Power(at(a), k),
            &Step::Most(a, b) => Step::Most(at(a), at(b)),
            &Step::Fewest(a, b) => Step::Fewest(at(a), at(b)),
            &Step::Rest(a, b) => Step::Rest(at(a), at(b)),
            Step::Look(args, l) => Step::Look(args.iter().map(|&a| at(a)).collect(), l.clone()),
            Step::Det(ids) => Step::Det(ids.iter().map(|&a| at(a)).collect()),
        }
    }
    pub(super) fn args(&self, mut see: impl FnMut(u32)) {
        match self {
            Step::Read(..) => {}
            Step::Sum(_, ts) => ts.iter().for_each(|t| see(t.1)),
            Step::Power(a, _) => see(*a),
            Step::Times(a, b) | Step::Most(a, b) | Step::Fewest(a, b) | Step::Rest(a, b) => {
                see(*a);
                see(*b);
            }
            Step::Look(args, _) | Step::Det(args) => args.iter().for_each(|&a| see(a)),
        }
    }
}
