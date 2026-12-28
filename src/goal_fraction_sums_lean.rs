//! The count of a sum of fractions for Lean. `lean/Fractions.lean` proves
//! once that a search by the smallest value finds each solution once, and
//! the kernel runs that search. The same search here says how long it takes.
use super::{least, minus, mul, reduce, Answer, Expr, Frac, Problem, Result, Sum, LIMIT};
use num_integer::{Integer, Roots};
use std::collections::HashMap;
use std::fmt::Write;

/// The kernel needs about fifteen seconds for this many choices.
const STEPS: usize = 100_000;
const LARGE: &str = "Lean table limit";
const THEORY: &str = include_str!("../lean/Fractions.lean");

struct Search<'a> {
    kinds: &'a [(Frac, u32)],
    /// A common multiple of the lower numbers and the least power.
    common: u128,
    power: u32,
    memo: HashMap<(Vec<u8>, Frac, u128), u128>,
    steps: usize,
}

impl Search<'_> {
    fn step(&mut self) -> Result<()> {
        self.steps += 1;
        match self.steps > STEPS {
            true => Err(LARGE.into()),
            false => Ok(()),
        }
    }

    /// The solutions of `many` unknowns with the sum q and no value below `low`.
    fn solve(&mut self, many: &[u8], q: Frac, low: u128) -> Result<u128> {
        self.step()?;
        let n: u128 = many.iter().map(|&m| u128::from(m)).sum();
        if n == 0 || q.0 == 0 {
            return Ok(u128::from(n == 0 && q.0 == 0));
        }
        if n == 1 {
            let t = many.iter().position(|&m| m == 1).ok_or(LIMIT)?;
            let ((w, v), k) = self.kinds[t];
            let (top, bottom) = (mul(w, q.1)?, mul(v, q.0)?);
            let x = (top / bottom).nth_root(k);
            let whole = x.checked_pow(k).and_then(|p| p.checked_mul(bottom)) == Some(top);
            return Ok(u128::from(whole && x >= low));
        }
        let key = (many.to_vec(), q, low);
        if let Some(&c) = self.memo.get(&key) {
            return Ok(c);
        }
        // Together the terms are at most `weight / (common * x^power)`.
        let mut weight = 0u128;
        for (&m, ((w, v), _)) in many.iter().zip(self.kinds) {
            let part = mul(mul(*w, self.common)?.div_ceil(*v), u128::from(m))?;
            weight = weight.checked_add(part).ok_or(LIMIT)?;
        }
        let high = (mul(weight, q.1)? / mul(self.common, q.0)?).nth_root(self.power);
        let mut count = 0u128;
        for x in low..=high {
            self.step()?;
            count = count
                .checked_add(self.each(0, &mut many.to_vec(), q, x, false)?)
                .ok_or(LIMIT)?;
        }
        self.memo.insert(key, count);
        Ok(count)
    }

    /// Say for the kinds from t on how many unknowns have the value x.
    fn each(&mut self, t: usize, rest: &mut [u8], q: Frac, x: u128, any: bool) -> Result<u128> {
        let Some(&((w, v), k)) = self.kinds.get(t) else {
            return if any {
                self.solve(rest, q, x + 1)
            } else {
                Ok(0)
            };
        };
        let term = reduce(w, mul(v, x.checked_pow(k).ok_or(LIMIT)?)?);
        let (m, mut q, mut ways) = (rest[t], q, 1);
        let mut count = 0u128;
        for j in 0..=m {
            if j > 0 {
                if !least(q, term)? {
                    break;
                }
                self.step()?;
                q = minus(q, term)?;
                ways = mul(ways, u128::from(m - j + 1))? / u128::from(j);
            }
            rest[t] = m - j;
            let others = self.each(t + 1, rest, q, x, any || j > 0)?;
            count = count.checked_add(mul(ways, others)?).ok_or(LIMIT)?;
        }
        rest[t] = m;
        Ok(count)
    }
}

impl Sum {
    /// The theorem that a list of this length holds each solution once.
    pub(in super::super) fn proof(&self, p: &Problem, answer: &Answer) -> Result<String> {
        let [Expr::Apply('-', a, b)] = p.original.as_slice() else {
            return Err("invalid sum of fractions".into());
        };
        let common = self.kinds.iter().map(|((_, v), _)| *v);
        let mut search = Search {
            kinds: &self.kinds,
            common: common.reduce(|a, b| a.lcm(&b)).ok_or(LIMIT)?,
            power: self.kinds.iter().map(|t| t.1).min().ok_or(LIMIT)?,
            memo: HashMap::new(),
            steps: 0,
        };
        // Numbers too long for this search are too long for the kernel.
        let count = search
            .solve(&self.many, self.total, 1)
            .map_err(|_| LARGE.to_string())?;
        let count = count.to_string();
        if !matches!(answer, Answer::Count { count: c } if *c == count) {
            return Err("answer does not follow".into());
        }
        let kind = |&((w, v), k): &(Frac, u32)| format!("⟨{w}, {v}, {k}⟩");
        let list = |items: Vec<String>| items.join(", ");
        let kinds = list(self.kinds.iter().map(kind).collect());
        let terms = list(self.each.iter().map(|&t| kind(&self.kinds[t])).collect());
        let many = list(self.many.iter().map(u8::to_string).collect());
        let (above, below) = self.total;
        let n = self.each.len();
        let vars = (0..n).map(|i| format!("v{i}")).collect::<Vec<_>>();
        let positive = vars.iter().map(|v| format!("0 < {v} ∧ "));
        let short = (0..n).map(|i| format!("[{}]", vec!["_"; i].join(", ")));
        let mut out = format!(
            "set_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n\n{THEORY}\n\
             /-- The question, for {}. -/\ndef Solves : List Nat → Prop\n  | [{}] => {}{} = {}\n  | _ => False\n\n",
            p.vars.join(", "),
            vars.join(", "),
            positive.collect::<String>(),
            a.lean_over("Rat"),
            b.lean_over("Rat"),
        );
        write!(
            out,
            "open Nietslov.Fractions in\n\
             theorem reads : ∀ x, Sol (List.map (·, 1) [{terms}]) ({above} / {below}) x ↔ Solves x\n  \
             | {} => by simp [Sol, Solves]\n  | [{}] => by\n    \
             simp only [List.map, Sol, Solves, Kind.term, Nat.succ_le_iff]\n    grind\n  \
             | {}_ => by simp [Sol, Solves]\n\n\
             open Nietslov.Fractions in\n\
             theorem certified : ∃ l : List (List Nat), l.Nodup ∧ (∀ x, x ∈ l ↔ Solves x) ∧ l.length = {count} :=\n  \
             count (a := {above}) (b := {below}) (ts := [{kinds}]) (ms := [{many}]) {} {} reads\n    \
             (by decide +kernel) (by decide +kernel) (by decide +kernel)\n#print axioms certified\n",
            short.collect::<Vec<_>>().join(" | "),
            vars.join(", "),
            "_ :: ".repeat(n + 1),
            search.common,
            search.power,
        )
        .map_err(|e| e.to_string())?;
        Ok(out)
    }
}
