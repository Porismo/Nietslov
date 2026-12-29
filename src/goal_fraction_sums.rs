//! Count the positive whole solutions of one sum of fractions w/x^k, a term
//! for each unknown, that equals a positive number. Every term falls as its
//! unknown grows and some term is at least the average, so take each set of
//! terms that are, with each of their finitely many values: the others stay
//! below the average, and the same question recurs on what is left.
//! Unknowns of the same weight and power are interchangeable, so what is
//! left depends only on how many of each remain.
use super::{Answer, Expr, Goal, Problem, Result, Q};
use crate::goal::resources::{Credit, Pool, GRAIN};
use crate::goal::ResourceUsage;
use num_integer::{Integer, Roots};
use num_traits::{One, Signed, ToPrimitive};
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

#[path = "goal_fraction_sums_lean.rs"]
mod lean;

const LIMIT: &str = "fraction arithmetic limit";
const EXHAUSTED: &str = "budget exhausted";

/// A fraction in lowest terms, zero as (0, 1).
type Frac = (u128, u128);

pub(super) struct Sum {
    /// The weight and the power of each kind of term.
    kinds: Vec<(Frac, u32)>,
    /// How many unknowns have each kind.
    many: Vec<u8>,
    /// The kind of each unknown.
    each: Vec<usize>,
    total: Frac,
}

impl Sum {
    /// The sum of fractions that a count over positive whole numbers asks
    /// for, if it asks for one.
    pub(super) fn read(p: &Problem) -> Option<Self> {
        if p.task != Goal::Count || p.positive_rows.is_none() || p.vars.is_empty() {
            return None;
        }
        let [Expr::Apply('-', a, b)] = p.original.as_slice() else {
            return None;
        };
        let (sum, total) = match (a.constant(), b.constant()) {
            (None, Some(q)) => (a, q),
            (Some(q), None) => (b, q),
            _ => return None,
        };
        if !total.is_positive() {
            return None;
        }
        let mut parts = vec![];
        split(sum, &mut parts);
        let mut seen = vec![None; p.vars.len()];
        let mut out = Self {
            kinds: vec![],
            many: vec![],
            each: vec![],
            total: frac(&total)?,
        };
        for part in parts {
            let (x, w, k) = term(part)?;
            let kind = (frac(&w)?, k);
            let t = match out.kinds.iter().position(|&t| t == kind) {
                Some(i) => i,
                None => {
                    out.kinds.push(kind);
                    out.many.push(0);
                    out.many.len() - 1
                }
            };
            out.many[t] = out.many[t].checked_add(1)?;
            if seen.get_mut(x)?.replace(t).is_some() {
                return None;
            }
        }
        out.each = seen.into_iter().collect::<Option<_>>()?;
        Some(out)
    }

    pub(super) fn count(&self, left: &mut usize, usage: &mut ResourceUsage) -> Result<Answer> {
        *left = left.checked_sub(1).ok_or(EXHAUSTED)?;
        let lanes = usage.limits.parallelism(*left);
        usage.workers_used = lanes;
        let room = usage.limits.table_bytes / lanes;
        let peak = AtomicUsize::new(0);
        let start = left.saturating_mul(GRAIN);
        let mut steps = start;
        let count = Pool::run(lanes, &mut steps, |lane, credit| {
            let mut c = Count {
                kinds: &self.kinds,
                memo: HashMap::new(),
                credit,
                lane,
                lanes,
                depth: 0,
                branch: 0,
                room,
                used: 0,
            };
            let r = c.below(&self.many, self.total, None);
            peak.fetch_add(c.used, Relaxed);
            r
        });
        *left -= (start - steps).div_ceil(GRAIN).min(*left);
        usage.table(peak.into_inner())?;
        Ok(Answer::Count {
            count: count?.to_string(),
        })
    }
}

fn split<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Apply('+', a, b) = e {
        split(a, out);
        split(b, out)
    } else {
        out.push(e)
    }
}

/// w/(c x^k) as the unknown x, the positive weight w/c and the power k.
fn term(e: &Expr) -> Option<(usize, Q, u32)> {
    let Expr::Apply('/', w, d) = e else {
        return None;
    };
    let (c, x) = factor(d)?;
    let (x, k) = x?;
    let w = w.constant()? / c;
    w.is_positive().then_some((x, w, k))
}

/// A positive constant times at most one power of one unknown.
fn factor(e: &Expr) -> Option<(Q, Option<(usize, u32)>)> {
    match e {
        Expr::Variable(i) => Some((Q::one(), Some((*i, 1)))),
        Expr::Power(x, k) => match **x {
            Expr::Variable(i) if *k > 0 => Some((Q::one(), Some((i, u32::try_from(*k).ok()?)))),
            _ => None,
        },
        Expr::Apply('*', a, b) => {
            let ((c, x), (d, y)) = (factor(a)?, factor(b)?);
            if x.is_some() && y.is_some() {
                return None;
            }
            Some((c * d, x.or(y)))
        }
        _ => Some((e.constant().filter(|c| c.is_positive())?, None)),
    }
}

fn frac(q: &Q) -> Option<Frac> {
    Some((q.numer().to_u128()?, q.denom().to_u128()?))
}

fn reduce(n: u128, d: u128) -> Frac {
    let g = n.gcd(&d);
    (n / g, d / g)
}

fn mul(a: u128, b: u128) -> Result<u128> {
    a.checked_mul(b).ok_or_else(|| LIMIT.into())
}

fn add(a: u128, b: u128) -> Result<u128> {
    a.checked_add(b).ok_or_else(|| LIMIT.into())
}

/// a - b, for a at least b.
fn minus((a, b): Frac, (c, d): Frac) -> Result<Frac> {
    let g = b.gcd(&d);
    let n = mul(a, d / g)?.checked_sub(mul(c, b / g)?).ok_or(LIMIT)?;
    Ok(reduce(n, mul(b / g, d)?))
}

/// Is a at least b?
fn least((a, b): Frac, (c, d): Frac) -> Result<bool> {
    Ok(mul(a, d)? >= mul(c, b)?)
}

/// The least x with x^k at least n.
fn ceil_root(n: u128, k: u32) -> u128 {
    let r = n.nth_root(k);
    if r.checked_pow(k).is_some_and(|v| v >= n) {
        r
    } else {
        r + 1
    }
}

type Key = (Vec<u8>, Frac, Option<Frac>);

struct Count<'a, 'b> {
    kinds: &'a [(Frac, u32)],
    memo: HashMap<Key, u128>,
    credit: &'a mut Credit<'b>,
    /// Each lane takes every lanes-th choice at the top.
    lane: usize,
    lanes: usize,
    depth: usize,
    branch: usize,
    /// Bytes the memory may hold, and holds.
    room: usize,
    used: usize,
}

impl Count<'_, '_> {
    /// The ways for these unknowns, told apart, to add up to q with every
    /// term below the cap.
    fn below(&mut self, many: &[u8], q: Frac, cap: Option<Frac>) -> Result<u128> {
        self.credit.spend(1)?;
        // Only one lane answers a question that does not branch at the top.
        let alone = self.depth > 0 || self.lane == 0;
        let n: u128 = many.iter().map(|&m| u128::from(m)).sum();
        if n == 0 || q.0 == 0 {
            return Ok(u128::from(alone && n == 0 && q.0 == 0));
        }
        if let Some((c, d)) = cap {
            // Below the cap, n terms stay below n times it.
            if least(q, reduce(mul(c, n)?, d))? {
                return Ok(0);
            }
        }
        if n == 1 {
            let t = many.iter().position(|&m| m == 1).ok_or(LIMIT)?;
            let ((w, v), k) = self.kinds[t];
            // w/(v x^k) = q, so x^k = w q.1 / (v q.0).
            let (top, bottom) = (mul(w, q.1)?, mul(v, q.0)?);
            let x = top / bottom;
            let whole = top % bottom == 0 && x.nth_root(k).checked_pow(k) == Some(x);
            return Ok(u128::from(alone && whole));
        }
        let key = (many.to_vec(), q, cap);
        if let Some(&c) = self.memo.get(&key) {
            return Ok(c);
        }
        let average = reduce(q.0, mul(q.1, n)?);
        let mut rest = many.to_vec();
        self.depth += 1;
        let count = self.kind(0, &mut rest, q, average, cap, 1, false);
        self.depth -= 1;
        let count = count?;
        let size = std::mem::size_of::<(Key, u128)>() + many.len();
        if self.depth > 0 && self.used + size <= self.room {
            self.used += size;
            self.memo.insert(key, count);
        }
        Ok(count)
    }

    /// Choose the unknowns of kind t and later whose terms are at least the
    /// average a, then count the others below it. `ways` counts the orders
    /// of what was chosen so far.
    #[allow(clippy::too_many_arguments)]
    fn kind(
        &mut self,
        t: usize,
        rest: &mut [u8],
        q: Frac,
        a: Frac,
        cap: Option<Frac>,
        ways: u128,
        any: bool,
    ) -> Result<u128> {
        if t == self.kinds.len() {
            if !any {
                return Ok(0);
            }
            if self.depth == 1 {
                let mine = self.branch % self.lanes == self.lane;
                self.branch += 1;
                if !mine {
                    return Ok(0);
                }
            }
            return mul(ways, self.below(rest, q, Some(a))?);
        }
        let mut count = self.kind(t + 1, rest, q, a, cap, ways, any)?;
        if rest[t] > 0 {
            count = add(count, self.large(t, rest, q, a, cap, ways, 1, 0)?)?;
        }
        Ok(count)
    }

    /// One more unknown of kind t whose term is at least the average a,
    /// with x at least `from`, the value of the last `run` chosen.
    #[allow(clippy::too_many_arguments)]
    fn large(
        &mut self,
        t: usize,
        rest: &mut [u8],
        q: Frac,
        a: Frac,
        cap: Option<Frac>,
        ways: u128,
        from: u128,
        run: u128,
    ) -> Result<u128> {
        if q.0 == 0 {
            return Ok(0);
        }
        let ((w, v), k) = self.kinds[t];
        // a <= w/(v x^k) <= q, and below the cap.
        let high = (mul(w, a.1)? / mul(v, a.0)?).nth_root(k);
        let mut low = ceil_root(mul(w, q.1)?.div_ceil(mul(v, q.0)?), k).max(from);
        if let Some((c, d)) = cap {
            let past = (mul(w, d)? / mul(v, c)?).nth_root(k);
            low = low.max(past.checked_add(1).ok_or(LIMIT)?);
        }
        let mut count = 0;
        for x in low..=high {
            self.credit.spend(1)?;
            let run = if x == from { run + 1 } else { 1 };
            // In order, then once for each order of equal values: the
            // product of the unknowns left over the factorials of the runs.
            let ways = mul(ways, u128::from(rest[t]))? / run;
            let q = minus(q, reduce(w, mul(v, x.checked_pow(k).ok_or(LIMIT)?)?))?;
            rest[t] -= 1;
            count = add(count, self.kind(t + 1, rest, q, a, cap, ways, true)?)?;
            if rest[t] > 0 {
                count = add(count, self.large(t, rest, q, a, cap, ways, x, run)?)?;
            }
            rest[t] += 1;
        }
        Ok(count)
    }
}
