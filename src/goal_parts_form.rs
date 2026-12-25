//! A condition on an exact integer expression. Whatever becomes known is
//! put in, and an expression of one unknown becomes a list of its values.
use super::{add, bits, first, single, Con, Field, List, Mask, Op, Out, Pair, Rc, Row};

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
            };
            regs.push(v);
        }
        *regs.last().unwrap()
    }

    /// The least and the greatest value still possible, or wider.
    fn reach(&self, f: &Field) -> (i64, i64) {
        let mut at: Vec<(i64, i64)> = Vec::with_capacity(self.steps.len());
        for s in &self.steps {
            let r = |i: &u32| at[*i as usize];
            let v = match s {
                Step::Read(v, xs) => super::ends(xs, f.get(*v)),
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
            };
            at.push(v);
        }
        *at.last().unwrap()
    }

    /// Put in what is known. The result reads open unknowns only.
    fn fold(&self, f: &Field) -> Result<Form, i64> {
        let mut out: Vec<Step> = vec![];
        let mut vals: Vec<Val> = Vec::with_capacity(self.steps.len());
        for s in &self.steps {
            let v = match s {
                Step::Read(v, xs) => {
                    let m = f.get(*v);
                    let x = xs[first(m)];
                    if single(m) || bits(m).all(|p| xs[p] == x) {
                        Val::Num(x)
                    } else {
                        Val::One(*v, xs.clone())
                    }
                }
                Step::Sum(c, ts) => sum(*c, ts, &vals, &mut out, |v| f.get(v)),
                Step::Power(a, _) => binary(s, vals[*a as usize].clone(), Val::Num(0), &mut out),
                Step::Times(a, b) | Step::Most(a, b) | Step::Fewest(a, b) | Step::Rest(a, b) => {
                    let (a, b) = (vals[*a as usize].clone(), vals[*b as usize].clone());
                    binary(s, a, b, &mut out)
                }
            };
            vals.push(v);
        }
        let last = match vals.pop().unwrap() {
            Val::Num(n) => return Err(n),
            v => emit(v, &mut out),
        };
        Ok(Form::new(self.op, self.rhs, compact(out, last)))
    }

    /// Terms of the sum on the left, if every one reads one unknown only.
    pub(super) fn linear(&self) -> Option<Row> {
        let row = |rhs, terms| {
            Some(Row {
                op: self.op,
                implied: false,
                rhs,
                terms,
            })
        };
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
        let (lo, hi) = form.reach(f);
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
            out.cons.push(Con::Form(form));
            return true;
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
    for (i, s) in steps.into_iter().enumerate().take(need.len()) {
        if need[i] {
            new[i] = out.len() as u32;
            let at = |j: u32| new[j as usize];
            out.push(match s {
                Step::Read(..) => s,
                Step::Sum(c, ts) => Step::Sum(c, ts.into_iter().map(|(k, j)| (k, at(j))).collect()),
                Step::Times(a, b) => Step::Times(at(a), at(b)),
                Step::Power(a, k) => Step::Power(at(a), k),
                Step::Most(a, b) => Step::Most(at(a), at(b)),
                Step::Fewest(a, b) => Step::Fewest(at(a), at(b)),
                Step::Rest(a, b) => Step::Rest(at(a), at(b)),
            });
        }
    }
    out
}

impl Step {
    pub(super) fn args(&self, mut see: impl FnMut(u32)) {
        match self {
            Step::Read(..) => {}
            Step::Sum(_, ts) => ts.iter().for_each(|t| see(t.1)),
            Step::Power(a, _) => see(*a),
            Step::Times(a, b) | Step::Most(a, b) | Step::Fewest(a, b) | Step::Rest(a, b) => {
                see(*a);
                see(*b);
            }
        }
    }
}
