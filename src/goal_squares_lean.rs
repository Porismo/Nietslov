//! A certificate as Lean source. The proof repeats the steps, shows that no
//! product of a square and rows is negative, and leaves the identity to
//! ring normal forms.
use super::{
    number::{rational, Field},
    polynomial::{Monomial, Poly},
    read,
    steps::{Stage, Step},
    typical::symmetric,
    Squares, Statement, BAD,
};
use crate::{
    goal::{
        projection::{number, HEADER, ORDERED},
        Goal,
    },
    Rational as Q, Result,
};
use num_traits::{One, Signed, Zero};
use std::{
    cmp::Ordering,
    collections::BTreeMap,
};

/// Intermediate values, for an example that needs roots of polynomials.
const VALUE: &str = "def value {K : Type} [Lean.Grind.Field K] (p : List K) (x : K) : K := p.foldr (fun c s => c + x * s) 0\n";
const ROOTS: &str = " (roots : ∀ (p : List K) (a b : K), a ≤ b → value p a ≤ 0 → 0 ≤ value p b → ∃ z : K, a ≤ z ∧ z ≤ b ∧ value p z = 0)";
const RING: &str = "grind (ringSteps := 500000)";
const IDENTITY: &str = "grobner (ringSteps := 5000000)";

fn refused(what: &str) -> String {
    format!("{what} has no Lean export")
}

fn text(p: &Poly, names: &[String]) -> String {
    let term = |(m, c): (&Monomial, &Q)| {
        let mut out = format!("({c}:K)");
        for (i, k) in m.powers() {
            out += &format!("*{}", names[i]);
            if k > 1 {
                out += &format!("^{k}");
            }
        }
        out
    };
    let terms: Vec<_> = p.0.iter().map(term).collect();
    match &terms[..] {
        [] => "(0:K)".into(),
        terms => format!("({})", terms.join("+")),
    }
}

/// Multiples of squares of linear forms, with the same sum as a positive
/// semidefinite matrix.
fn split(mut a: Vec<Vec<Q>>) -> Vec<(Q, Vec<Q>)> {
    let mut out = vec![];
    for k in 0..a.len() {
        if a[k][k].is_zero() {
            continue;
        }
        let top = a[k].clone();
        for i in k + 1..a.len() {
            for j in k + 1..a.len() {
                let v = &top[i] * &top[j] / &top[k];
                a[i][j] -= v;
            }
        }
        let row: Vec<Q> = (0..a.len()).map(|j| if j < k { Q::zero() } else { &top[j] / &top[k] }).collect();
        let by = common(&row);
        out.push((&top[k] / &by / &by, row.iter().map(|v| v * &by).collect()));
    }
    out
}

/// The least number that makes all of them whole.
fn common<'a>(all: impl IntoIterator<Item = &'a Q>) -> Q {
    let lcm = all.into_iter().fold(crate::Int::one(), |n, q| num_integer::Integer::lcm(&n, q.denom()));
    Q::from_integer(lcm)
}

/// A multiple of a value that is not negative, or of one that is zero.
struct Term {
    by: Q,
    factor: Option<String>,
    value: String,
    fact: String,
}

/// Whole coefficients without a common divisor, and the multiple taken out.
/// Fractions would be new unknowns to Lean.
fn whole(p: &Poly) -> (Poly, Q) {
    let q = p.primitive();
    let by = p.0.iter().next().map_or(Q::one(), |(m, c)| c / q.get(*m));
    (q, by)
}

/// Where an equation comes from.
#[derive(Clone, Copy)]
enum Source {
    Row(usize),
    Opposite(usize, usize),
}

struct Writer {
    first: Statement,
    stage: Stage,
    /// All names, first those of the question, and the one that each unknown
    /// has now.
    bound: Vec<String>,
    names: Vec<String>,
    /// The rows of the question. The equations start at `zero`.
    claims: Vec<String>,
    zero: usize,
    sources: Vec<Source>,
    /// Each unknown that is given by the others.
    solved: Vec<String>,
    /// Statements about polynomials alone, and their use in the proof. A
    /// proof in one context would search among all rows.
    lemmas: String,
    script: String,
    known: BTreeMap<String, String>,
    blocks: usize,
}

impl Writer {
    /// A fact that follows from given facts and some solved unknowns.
    fn fact(&mut self, claim: &str, given: &[(String, String)], solved: usize) -> String {
        if let Some(name) = self.known.get(claim) {
            return name.clone();
        }
        let name = format!("f{}", self.known.len());
        let (all, solved) = (self.bound.join(" "), 0..solved);
        let mut binders = if all.is_empty() { String::new() } else { format!("({all} : K)") };
        for k in solved.clone() {
            binders += &format!(" (s{k} : {})", self.solved[k]);
        }
        for (k, (_, claim)) in given.iter().enumerate() {
            binders += &format!(" (h{k} : {claim})");
        }
        let subst: String = solved.clone().map(|k| format!("subst s{k}; ")).collect();
        self.lemmas += &format!("private theorem {name}_ {ORDERED} {binders} : {claim} := by {subst}{}\n", if claim.contains('≤') { RING } else { IDENTITY });
        let using: String = solved.map(|k| format!(" s{k}")).chain(given.iter().map(|g| format!(" {}", g.0))).collect();
        self.script += &format!("    have {name} := {name}_ {all}{using}\n");
        self.known.insert(claim.into(), name.clone());
        name
    }

    /// A row of the question.
    fn given(&self, k: usize) -> (String, String) {
        let last = k + 1 == self.claims.len();
        let path = "h".to_string() + &".2".repeat(k) + if last { "" } else { ".1" };
        (path, self.claims[k].clone())
    }

    fn least(&mut self, i: usize) -> Result<(String, String)> {
        let (row, _) = whole(self.first.least.get(i).ok_or(BAD)?);
        let claim = format!("0 ≤ {}", text(&row, &self.bound));
        let given = self.given(i);
        Ok((self.fact(&claim, &[given], 0), claim))
    }

    fn zero(&mut self, i: usize) -> (String, String) {
        let claim = format!("{} = 0", text(&whole(&self.first.equal[i]).0, &self.bound));
        let given = self.given(self.zero + i);
        (self.fact(&claim, &[given], 0), claim)
    }

    /// The equation as it stands now, a proof, and the multiple taken out.
    fn equation(&mut self, i: usize) -> Result<(String, String, Q)> {
        let (row, by) = whole(self.stage.s.equal.get(i).ok_or(BAD)?);
        let value = text(&row, &self.names);
        let given = match self.sources[i] {
            Source::Row(j) => vec![self.zero(j)],
            Source::Opposite(a, b) => vec![self.least(a)?, self.least(b)?],
        };
        let fact = self.fact(&format!("{value} = 0"), &given, self.solved.len());
        Ok((value, fact, by))
    }

    fn row(&mut self, i: usize) -> Result<(String, String, Q)> {
        let (row, by) = whole(self.stage.s.least.get(i).ok_or(BAD)?);
        let value = text(&row, &self.names);
        let given = [self.least(i)?];
        let fact = self.fact(&format!("0 ≤ {value}"), &given, self.solved.len());
        Ok((value, fact, by))
    }

    fn step(&mut self, step: &Step, left: &mut usize) -> Result<()> {
        match step {
            Step::Opposite { first, second } => {
                self.stage.apply(step.clone(), left)?;
                self.sources.push(Source::Opposite(*first, *second));
            }
            Step::Solve { equation, .. } => {
                let (value, fact, _) = self.equation(*equation)?;
                self.stage.apply(step.clone(), left)?;
                let (i, by) = self.stage.solved.last().ok_or(BAD)?;
                let claim = format!("{} = {}", self.names[*i], text(by, &self.names));
                let k = self.solved.len();
                let name = self.fact(&claim, &[(fact, format!("{value} = 0"))], k);
                self.script += &format!("    have s{k} := {name}\n");
                self.solved.push(claim);
            }
            Step::Express { .. } => self.stage.apply(step.clone(), left)?,
            Step::Shift { from } => {
                for (n, c) in from {
                    let i = self.stage.s.names.iter().position(|m| m == n).ok_or(BAD)?;
                    let (old, new, k) = (self.names[i].clone(), format!("w{i}"), self.solved.len());
                    self.script += &format!("    obtain ⟨{new}, s{k}⟩ : ∃ w : K, {old} = w + ({c}:K) := ⟨{old} - ({c}:K), by grind⟩\n");
                    self.solved.push(format!("{old} = {new} + ({c}:K)"));
                    self.names[i] = new.clone();
                    self.bound.push(new);
                }
                self.stage.apply(step.clone(), left)?;
            }
            _ => return Err(refused("a bound with a change of coordinates")),
        }
        Ok(())
    }

    /// Squares times rows. That the matrix is positive is a fact about its
    /// numbers, so the lemma has an unknown for each polynomial b and one for
    /// each row r of the matrix times all b.
    fn block(&mut self, basis: &[Poly], gram: &[Vec<Poly>], factors: &[(String, String, Q)]) -> Result<Option<Term>> {
        let live: Vec<usize> = (0..basis.len()).filter(|&i| !gram[i][i].is_zero()).collect();
        if live.is_empty() {
            return Ok(None);
        }
        let forms: Vec<(Poly, Q)> = live.iter().map(|&i| whole(&basis[i])).collect();
        let mut a = vec![];
        for (&i, (_, u)) in live.iter().zip(&forms) {
            let entry = |(&j, (_, v)): (&usize, &(Poly, Q))| Some(rational(&gram[i][j])? * u * v);
            let row = live.iter().zip(&forms).map(entry).collect::<Option<Vec<_>>>();
            a.push(row.ok_or(BAD)?);
        }
        let mut by = common(a.iter().flatten());
        a.iter_mut().flatten().for_each(|v| *v *= &by);
        let line = |row: &[Q]| {
            let all = row.iter().enumerate().filter(|x| !x.1.is_zero());
            let all: Vec<_> = all.map(|(j, c)| format!("({c}:K)*b{j}")).collect();
            all.join("+")
        };
        let n = a.len();
        let (mut given, mut rows, mut subst) = (String::new(), vec![], String::new());
        let (mut plain, mut open, mut value) = (vec![], vec![], vec![]);
        for (i, row) in a.iter().enumerate() {
            let mut sum = Poly::default();
            row.iter().zip(&forms).for_each(|(c, f)| sum.combine(&f.0, c));
            let (own, sum) = (text(&forms[i].0, &self.names), text(&sum, &self.names));
            let all = row.iter().zip(&forms).filter(|x| !x.0.is_zero());
            let all: Vec<_> = all.map(|(c, f)| format!("({c}:K)*{}", text(&f.0, &self.names))).collect();
            rows.push(self.fact(&format!("{} = {sum}", all.join("+")), &[], 0));
            given += &format!(" (h{i} : {} = r{i})", line(row));
            subst += &format!("subst h{i}; ");
            plain.push(format!("b{i}*({})", line(row)));
            open.push(format!("b{i}*r{i}"));
            value.push((own, sum));
        }
        let squares = split(a);
        let all = common(squares.iter().map(|x| &x.0));
        let (mut total, mut fact) = (String::from("(0:K)"), String::from("start_"));
        for (c, row) in &squares {
            total += &format!(" + ({}:K)*(({})^2)", c * &all, line(row));
            fact = format!("(more_ _ _ _ {fact} (by grind) (Lean.Grind.OrderedRing.sq_nonneg))");
        }
        let name = format!("g{}", self.blocks);
        self.blocks += 1;
        let list = |c: char| (0..n).map(|i| format!(" {c}{i}")).collect::<String>();
        self.lemmas += &format!(
            "private theorem {name}_ {ORDERED} ({}{} : K){given} : 0 ≤ {} := by
  {subst}have e : ({all}:K)*({}) = {total} := by {IDENTITY}
  exact part_ ({all}:K) _ (by grind) (by rw [e]; exact {fact})\n",
            list('b'),
            list('r'),
            open.join(" + "),
            plain.join(" + "),
        );
        let polynomials = value.iter().map(|v| format!(" {}", v.0)).chain(value.iter().map(|v| format!(" {}", v.1)));
        let polynomials: String = polynomials.collect();
        let rows: String = rows.iter().map(|r| format!(" {r}")).collect();
        self.script += &format!("    have {name} := {name}_{polynomials}{rows}\n");
        let value: Vec<_> = value.iter().map(|(b, r)| format!("{b}*{r}")).collect();
        let (mut value, mut fact) = (format!("({})", value.join(" + ")), name);
        by = by.recip();
        for (row, name, unit) in factors {
            by *= unit;
            value = format!("({value}*{row})");
            fact = format!("(Lean.Grind.OrderedRing.mul_nonneg {fact} {name})");
        }
        Ok(Some(Term {
            by,
            factor: None,
            value,
            fact,
        }))
    }

    /// What this step takes away from the objective is zero.
    fn express(&mut self, terms: &[(String, Vec<(usize, u32)>)], sum: &mut Vec<Term>) -> Result<()> {
        for (c, powers) in terms {
            // One factor is enough to make a product zero.
            let first = powers.iter().position(|x| x.1 > 0).ok_or(BAD)?;
            let (value, fact, mut by) = self.equation(powers[first].0)?;
            by *= number(c)?;
            let mut factors = vec![];
            for (at, (i, k)) in powers.iter().enumerate() {
                let k = k - u32::from(at == first);
                if k > 0 {
                    let (value, _, unit) = self.equation(*i)?;
                    by *= num_traits::Pow::pow(unit, k);
                    factors.push(format!("{value}^{k}"));
                }
            }
            if factors.is_empty() {
                factors.push("(1:K)".into());
            }
            sum.push(Term {
                by,
                factor: Some(factors.join("*")),
                value,
                fact,
            });
        }
        Ok(())
    }
}

/// The example. A polynomial has a root where its values change sign.
fn example(s: &Statement, field: &Field, x: &[Poly], left: &mut usize) -> Result<String> {
    let names: Vec<_> = (0..field.len()).map(|r| format!("z{r}")).collect();
    let mut out = String::new();
    for r in 0..field.len() {
        let (lower, upper) = field.bounds(r);
        let mut low = Poly::default();
        for c in field.equation(r).iter().rev() {
            low = low.scaled(&lower);
            low.combine(c, &Q::one());
        }
        let up = if field.sign(&low) == Some(Ordering::Greater) { -Q::one() } else { Q::one() };
        let list: Vec<_> = field.equation(r).iter().map(|c| text(&c.scaled(&up), &names)).collect();
        let show = "(by simp only [value, List.foldr]; grind)";
        out += &format!(
            "    obtain ⟨z{r}, l{r}, u{r}, q{r}⟩ := roots [{}] ({lower}:K) ({upper}:K) (by grind) {show} {show}\n    simp only [value, List.foldr] at q{r}\n",
            list.join(", ")
        );
    }
    // The bounds of the roots have to show that the example meets a row.
    let apart = s.apart.iter().map(|p| (p, None));
    for (p, strict) in s.least.iter().zip(s.strict.iter().map(Some)).chain(apart) {
        let v = field.value(p, x, left)?;
        let constant = v.get(Monomial::ONE);
        let (mut low, mut high) = (constant.clone(), constant);
        for (m, c) in v.0.iter().filter(|t| t.0.degree() > 0) {
            let i = (0..field.len()).find(|&i| *m == Monomial::power(i, 1));
            let (a, b) = field.bounds(i.ok_or_else(|| refused("this example"))?);
            let (a, b) = if c.is_negative() { (b, a) } else { (a, b) };
            low += c * a;
            high += c * b;
        }
        let seen = match strict {
            Some(false) => !low.is_negative(),
            Some(true) => low.is_positive(),
            None => low.is_positive() || high.is_negative(),
        };
        if !seen {
            return Err(refused("this example"));
        }
    }
    let point: Vec<_> = x.iter().map(|x| text(x, &names)).collect();
    let point = if point.is_empty() { String::new() } else { format!("    refine ⟨{}, ?_⟩\n", point.join(", ")) };
    Ok(format!("{out}{point}    {RING}\n"))
}

pub(in crate::goal) fn lean(
    question: &str,
    value: &str,
    known: &BTreeMap<String, String>,
    proofs: &[Squares],
    left: &mut usize,
) -> Result<String> {
    let [proof] = proofs else {
        return Err(refused("a value between two bounds"));
    };
    if proof.averages.is_some() {
        return Err(refused("a bound on averages"));
    }
    let Ok(Some((p, s))) = read(question, left) else {
        return Err(refused("a bound with so many unknowns"));
    };
    if s.names.len() != p.vars.len() {
        return Err(refused("a bound with hidden unknowns"));
    }
    if proof.power > 0 {
        return Err(refused("a bound with a common multiplier"));
    }
    let mut field = Field::default();
    let mut x = vec![];
    for n in &p.vars {
        x.push(field.read(known.get(n).ok_or(BAD)?)?);
    }
    let best = rational(&field.read(value)?).ok_or_else(|| refused("an irrational best value"))?;

    let r = p.lean_rows()?;
    let zero = r.least.len() + r.apart.len();
    let mut claims = [r.least, r.apart, r.equal].concat();
    if claims.is_empty() {
        claims.push("True".into());
    }
    let (rows, target) = (claims.join(" ∧ "), r.target);
    let mentioned = |n: &str| {
        let mut words = rows.split(|c: char| !c.is_alphanumeric());
        words.any(|w| w == n) || target.split(|c: char| !c.is_alphanumeric()).any(|w| w == n)
    };
    let names: Vec<_> = (0..p.vars.len())
        .map(|i| format!("v{i}"))
        .map(|n| if mentioned(&n) { n } else { format!("_{n}") })
        .collect();
    let bind = |all: &str| match &names[..] {
        [] => String::new(),
        names => format!("{all} {} : K, ", names.join(" ")),
    };
    let difference = match p.task {
        Goal::Maximum => format!("({best}:K) - {target}"),
        _ => format!("{target} - ({best}:K)"),
    };
    let fixed = p.task == Goal::Determine;

    let shown = example(&s, &field, &x, left)?;
    let mut w = Writer {
        first: s.clone(),
        sources: (0..s.equal.len()).map(Source::Row).collect(),
        stage: Stage::new(s, Field::default()),
        names: names.clone(),
        bound: names.clone(),
        claims,
        zero,
        solved: vec![],
        lemmas: String::new(),
        script: String::new(),
        known: BTreeMap::new(),
        blocks: 0,
    };
    let mut sum = vec![];
    let last = proof.steps.iter().rposition(|s| !matches!(s, Step::Express { .. }));
    for (at, step) in proof.steps.iter().enumerate() {
        w.step(step, left)?;
        if let Step::Express { terms } = step {
            if Some(at) < last {
                return Err(refused("this order of steps"));
            }
            w.express(terms, &mut sum)?;
        }
    }
    for block in &proof.squares {
        let names = w.stage.s.names.clone();
        let basis = block.basis.iter().map(|b| Poly::read(b, &names)).collect::<Result<Vec<_>>>()?;
        let gram = symmetric(&block.gram, basis.len(), &names)?;
        let mut factors = vec![];
        for r in &block.rows {
            factors.push(w.row(*r)?);
        }
        if let Some(term) = w.block(&basis, &gram, &factors)? {
            sum.push(term);
        }
    }
    for (i, by) in &proof.equations {
        let (factor, unit) = whole(&Poly::read(by, &w.stage.s.names)?);
        let (value, fact, by) = w.equation(*i)?;
        sum.push(Term {
            by: by * unit,
            factor: Some(text(&factor, &w.names)),
            value,
            fact,
        });
    }
    // Every partial sum is zero or not negative.
    let common = common(sum.iter().map(|t| &t.by));
    let is = if fixed { "=" } else { "≤" };
    let (mut total, mut fact) = (String::from("(0:K)"), String::from("start_"));
    for (k, t) in sum.iter().enumerate() {
        let by = &t.by * &common;
        if let Some(factor) = &t.factor {
            total += &format!(" + (({by}:K)*{factor})*{}", t.value);
            fact = format!("(same_ _ _ _ {fact} {})", t.fact);
        } else {
            w.lemmas += &format!("private theorem c{k}_ {ORDERED} : 0 ≤ ({by}:K) := by grind\n");
            total += &format!(" + ({by}:K)*{}", t.value);
            fact = format!("(more_ _ _ _ {fact} c{k}_ {})", t.fact);
        }
    }
    let solved = w.solved.len();
    let identity = w.fact(&format!("({common}:K)*({difference}) = {total}"), &[], solved);
    let base = format!(
        "private theorem start_ {ORDERED} : (0:K) {is} (0:K) := by grind
private theorem same_ {ORDERED} (a y x : K) (h : 0 {is} a) (z : x = 0) : 0 {is} a + y*x := by subst z; grind
private theorem more_ {ORDERED} (a c x : K) (h : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 ≤ x) : 0 ≤ a + c*x := by
  have := Lean.Grind.OrderedRing.mul_nonneg hc hx
  grind
private theorem common_ {ORDERED} : (0:K) < ({common}:K) := by grind
private theorem part_ {ORDERED} (n d : K) (hn : 0 < n) (h : 0 {is} n*d) : 0 {is} d := by
  {}
",
        if fixed {
            "rcases Lean.Grind.Field.of_mul_eq_zero h.symm with e | e <;> grind"
        } else {
            "by_cases hd : 0 ≤ d
  · exact hd
  · have := Lean.Grind.OrderedRing.mul_pos (a := n) (b := -d) hn (by grind)
    grind"
        }
    );

    let (define, roots) = if field.len() == 0 { ("", "") } else { (VALUE, ROOTS) };
    let claim = format!("0 {is} ({difference})");
    Ok([
        HEADER,
        define,
        "set_option linter.unusedVariables false\n",
        &base,
        &w.lemmas,
        &format!("theorem certified {ORDERED}{roots} : "),
        &format!("({}{rows} ∧ {target} = ({best}:K)) ∧ ", bind("∃")),
        &format!("({}({rows}) → {claim}) := by\n  constructor\n", bind("∀")),
        &format!("  · skip\n{shown}  · intro {} h\n{}", names.join(" "), w.script),
        &format!("    exact part_ ({common}:K) ({difference}) common_ (by rw [{identity}]; exact {fact})\n"),
        "#print axioms certified\n",
    ]
    .concat())
}
