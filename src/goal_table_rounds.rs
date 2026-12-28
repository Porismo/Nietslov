//! One range of a question can have more values than a list holds. Once the
//! other choices are made, such a question only sees what division by a period
//! leaves of the long one. Then one round and the rest after the last whole
//! round stand for all of it, as `lean/Ranges.lean` proves.
use super::{literal, Part, Program, Question, Stage, State, Sum, Term};
use num_integer::Integer;

/// The whole numbers from `low` on, for one unknown.
#[derive(Clone, Copy)]
pub(super) struct Long {
    pub axis: usize,
    pub low: i64,
    pub count: i128,
}

/// What the other choices leave of the question.
pub(super) struct Tail {
    pub rows: Vec<super::Row>,
    pub base: i128,
    pub gain: Sum,
}

impl Term {
    /// `Nietslov.Table.Term.smooth`
    fn smooth(&self, j: usize) -> bool {
        match self {
            Term::Binary('+' | '-' | '*', a, b) if a.smooth(j) && b.smooth(j) => true,
            Term::Binary(..) | Term::Look(..) => !self.has(j),
            Term::Power(a, _) => a.smooth(j),
            _ => true,
        }
    }

    /// `Nietslov.Table.Term.turns`
    fn turns(&self, j: usize, p: i128, saved: &[i128]) -> bool {
        let whole = |m: &Term| m.value(0, saved).is_some_and(|m| m != 0 && p % m == 0);
        match self {
            Term::Binary('%', a, m) if a.smooth(j) && whole(m) => true,
            Term::Binary(_, a, b) => a.turns(j, p, saved) && b.turns(j, p, saved),
            Term::Power(a, _) | Term::Look(_, a) => a.turns(j, p, saved),
            Term::Var(i) => *i != j,
            _ => true,
        }
    }

    /// `Nietslov.Table.Term.round`
    fn round(&self, j: usize, saved: &[i128]) -> Option<i128> {
        match self {
            Term::Binary('%', a, m) if a.smooth(j) => m.value(0, saved)?.checked_abs(),
            Term::Binary(_, a, b) => common(a.round(j, saved)?, b.round(j, saved)?),
            Term::Power(a, _) | Term::Look(_, a) => a.round(j, saved),
            _ => Some(1),
        }
    }
}

fn common(a: i128, b: i128) -> Option<i128> {
    match a.gcd(&b) {
        0 => Some(0),
        d => (a / d).checked_mul(b),
    }
}

impl Tail {
    /// The length of a round after these choices, if the question has one.
    fn round(&self, j: usize, saved: &[i128]) -> Option<i128> {
        let sums = self.rows.iter().map(|r| &r.rest);
        let terms = || sums.clone().chain([&self.gain]).flatten().map(|(_, t)| t);
        let mut p = 1;
        for t in terms().filter(|t| t.has(j)) {
            p = common(t.round(j, saved)?, p)?;
        }
        (p > 0 && terms().all(|t| t.turns(j, p, saved))).then_some(p)
    }

    /// The function for the last stage, given the one for a list of values.
    pub(super) fn code(&self, long: &Long, args: &str, stage: usize) -> String {
        let sum = |s: &Sum| {
            let all = (s.iter()).map(|(c, t)| format!("({}, {})", literal(*c), t.data()));
            format!("[{}]", all.collect::<Vec<_>>().join(", "))
        };
        let rows = self.rows.iter().map(|r| {
            let rel = match r.rel {
                super::Rel::Eq => "eq",
                super::Rel::Ne => "ne",
                super::Rel::Le => "le",
            };
            format!("⟨.{rel}, {}, {}⟩", r.sum.code(), sum(&r.rest))
        });
        format!(
            "turned s slow {} {} {} [{}] {} {} (r{stage} s{args})",
            long.axis,
            literal(long.low.into()),
            long.count,
            rows.collect::<Vec<_>>().join(",\n    "),
            literal(self.base),
            sum(&self.gain)
        )
    }
}

impl Question<'_> {
    /// Does every condition only see remainders of the long range? Which ones
    /// is known once the other choices are made.
    pub(super) fn turns(&self, j: usize) -> bool {
        fn sees(t: &Term, j: usize) -> bool {
            match t {
                Term::Binary('%', a, m) if a.smooth(j) && !m.has(j) => false,
                Term::Binary(_, a, b) => sees(a, j) || sees(b, j),
                Term::Power(a, _) | Term::Look(_, a) => sees(a, j),
                _ => t.has(j),
            }
        }
        let tests = self.tests.iter().flat_map(|t| [&t.left, &t.right]);
        !tests.chain([&self.target]).any(|t| sees(t, j))
    }

    /// All values of the long range after some choices. Give up beyond `limit`.
    pub(super) fn rounds<T: Part>(
        &self,
        long: &Long,
        program: &Program,
        (state, total): (&State, &T),
        stage: &Stage,
        (spent, limit): (&mut usize, usize),
    ) -> Option<Option<T>> {
        let p = program.tail.as_ref()?.round(long.axis, &state.0)?;
        let mut all: Option<T> = None;
        for (values, copies) in [(p, long.count / p), (long.count % p, 1)] {
            if values > (limit - *spent) as i128 {
                return None;
            }
            let mut part: Option<T> = None;
            for x in (long.low..).take(values as usize) {
                let Some((_, gain)) = stage.visit(state, x, 1, spent)? else {
                    continue;
                };
                let new = T::one().shift(gain)?;
                match &mut part {
                    Some(part) => part.join(new),
                    None => part = Some(new),
                }
                if *spent > limit {
                    return None;
                }
            }
            let Some(part) = part.filter(|_| copies > 0) else {
                continue;
            };
            let new = total.with(&part, copies)?;
            match &mut all {
                Some(all) => all.join(new),
                None => all = Some(new),
            }
        }
        Some(all)
    }
}
