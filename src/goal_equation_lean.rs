//! Lean sources for the real solutions of an equation in one unknown. Each
//! absolute value, minimum and maximum is decided in turn. What is left is a
//! polynomial that has to vanish, so the unknown is near one of its real
//! roots. A root that meets all conditions is the only one near it, and near
//! every other root some condition has the wrong sign. Bernstein coefficients
//! show all these signs.
use super::{
    super::{
        critical::Rule,
        parameter::lean::{
            bernstein, bullet, dense, divide, indent, number, scale, shifted, tree_lines,
            Certifier, LIBRARY,
        },
        real::{range, roots, Real},
        Expr, Int, Problem, Test, Q,
    },
    cases, charge, gaps, polynomial, solutions, Case,
};
use crate::{
    goal::projection::{HEADER, ORDERED},
    Result,
};
use num_traits::{One, Signed, Zero};

const REFUSED: &str = "these real solutions have no Lean export";
const HALVINGS: usize = 64;

type Poly = Vec<Q>;
type Condition = (Expr, Rule);

fn whole(k: usize) -> Q {
    Q::from_integer(Int::from(k))
}

fn rational(p: &[Int]) -> Poly {
    p.iter().cloned().map(Q::from_integer).collect()
}

fn at(p: &[Q], x: &Q) -> Q {
    p.iter().rev().fold(Q::zero(), |acc, c| acc * x + c)
}

/// The rational with the least denominator strictly between two others.
fn simplest(a: &Q, b: &Q) -> Q {
    let below = a.floor();
    let (first, last) = (&below + Q::one(), b.ceil() - Q::one());
    if first <= last {
        // The integer closest to zero.
        return first.max(last.min(Q::zero()));
    }
    let (low, high) = (a - &below, b - &below);
    let inverse = match low.is_zero() {
        true => high.recip().floor() + Q::one(),
        false => simplest(&high.recip(), &low.recip()),
    };
    below + inverse.recip()
}

/// A rational with small numbers in the middle half between two others.
fn middle(a: &Q, b: &Q) -> Q {
    let quarter = (b - a) / whole(4);
    simplest(&(a + &quarter), &(b - &quarter))
}

// The polynomial or its negative, whichever is positive at a point.
fn upright(p: &[Q], x: &Q) -> Poly {
    let one = Q::one();
    scale(p, &if at(p, x).is_negative() { -one } else { one })
}

fn positive(p: &[Q], a: &Q, b: &Q) -> bool {
    !p.is_empty() && bernstein(p, a, b).iter().all(Signed::is_positive)
}

/// A polynomial in the distance from a point near a root, with a linear term
/// that outweighs all higher ones. So there is only one root this near.
struct Local {
    center: Q,
    width: Q,
    terms: Poly,
}

impl Local {
    fn new(p: &[Q], (a, b): (&Q, &Q), left: &mut usize) -> Result<Option<Self>> {
        charge(left, p.len() * p.len())?;
        let center = middle(a, b);
        let width = (&center - a).max(b - &center);
        let terms = shifted(p, &center, &Q::one());
        // Bounds for the values and the difference quotients of what is left
        // after taking the square of the distance out of the higher terms.
        let (mut size, mut slope) = (Q::zero(), Q::zero());
        for d in terms.iter().skip(2).rev() {
            slope = &size + &width * slope;
            size = d.abs() + &width * size;
        }
        let rest = &width * (&size + &size + &width * slope);
        let alone = terms.get(1).is_some_and(|d| rest < d.abs());
        Ok(alone.then_some(Self {
            center,
            width,
            terms,
        }))
    }
}

/// The proof of one of several alternatives.
fn alternative(i: usize, count: usize, proof: &str) -> String {
    let mut out = match i + 1 < count {
        true => format!("(Or.inl {proof})"),
        false => proof.to_string(),
    };
    for _ in 0..i {
        out = format!("(Or.inr {out})");
    }
    out
}

fn conjunction(parts: &[String]) -> String {
    match parts {
        [only] => only.clone(),
        _ => format!("⟨{}⟩", parts.join(", ")),
    }
}

/// The next part to decide. Its own parts come first.
fn undecided(e: &Expr) -> Option<&Expr> {
    match e {
        Expr::Apply(_, a, b) => undecided(a).or_else(|| undecided(b)),
        Expr::Power(x, _) => undecided(x),
        Expr::Scalar(_, xs) => Some(xs.iter().find_map(undecided).unwrap_or(e)),
        _ => None,
    }
}

fn apply(op: char, a: Expr, b: Expr) -> Expr {
    Expr::Apply(op, Box::new(a), Box::new(b))
}

fn minus(e: Expr) -> Expr {
    apply('-', Expr::Number(Q::zero()), e)
}

/// A part with a test, and what it is where the test holds or fails.
struct Choice {
    part: Expr,
    /// The test compares this with zero.
    gap: Expr,
    strict: bool,
    sides: [Expr; 2],
}

impl Choice {
    fn new(part: &Expr) -> Result<Self> {
        let Expr::Scalar(name, xs) = part else {
            return Err(REFUSED.into());
        };
        let (gap, strict, sides) = match (name.as_str(), xs.as_slice()) {
            ("abs", [x]) => (x.clone(), true, [minus(x.clone()), x.clone()]),
            ("min" | "max", [a, b]) => {
                let gap = apply('-', a.clone(), b.clone());
                let sides = match name.as_str() {
                    "min" => [a.clone(), b.clone()],
                    _ => [b.clone(), a.clone()],
                };
                (gap, false, sides)
            }
            _ => return Err(REFUSED.into()),
        };
        let part = part.clone();
        Ok(Self {
            part,
            gap,
            strict,
            sides,
        })
    }

    fn test(&self, x: &str) -> Result<String> {
        Ok(match (&self.gap, self.strict) {
            (gap, true) => format!("{} < 0", text(gap, x)?),
            (Expr::Apply(_, a, b), false) => format!("{} ≤ {}", text(a, x)?, text(b, x)?),
            _ => return Err(REFUSED.into()),
        })
    }

    // The test, or that it fails, as the sign of an expression.
    fn condition(&self, holds: bool) -> Condition {
        let gap = match holds {
            true => minus(self.gap.clone()),
            false => self.gap.clone(),
        };
        let strict = holds == self.strict;
        let rule = if strict {
            Rule::Positive
        } else {
            Rule::Nonnegative
        };
        (gap, rule)
    }

    fn taken(&self, holds: bool, conditions: &[Condition]) -> Vec<Condition> {
        let side = &self.sides[usize::from(!holds)];
        let own = |(e, rule): &Condition| (exchanged(e, &self.part, side), *rule);
        conditions.iter().map(own).collect()
    }
}

fn exchanged(e: &Expr, part: &Expr, by: &Expr) -> Expr {
    if e == part {
        return by.clone();
    }
    let own = |x: &Expr| Box::new(exchanged(x, part, by));
    match e {
        Expr::Apply(op, a, b) => Expr::Apply(*op, own(a), own(b)),
        Expr::Power(x, k) => Expr::Power(own(x), *k),
        Expr::Scalar(name, xs) => {
            let xs = xs.iter().map(|x| exchanged(x, part, by));
            Expr::Scalar(name.clone(), xs.collect())
        }
        _ => e.clone(),
    }
}

// A list of more than two is the least of the first two and the others.
fn paired(e: &Expr) -> Expr {
    let own = |x: &Expr| Box::new(paired(x));
    match e {
        Expr::Apply(op, a, b) => Expr::Apply(*op, own(a), own(b)),
        Expr::Power(x, k) => Expr::Power(own(x), *k),
        Expr::Scalar(name, xs) if name != "abs" => {
            let join = |a, b| Expr::Scalar(name.clone(), vec![a, b]);
            xs.iter()
                .map(paired)
                .reduce(join)
                .unwrap_or_else(|| e.clone())
        }
        Expr::Scalar(name, xs) => Expr::Scalar(name.clone(), xs.iter().map(paired).collect()),
        _ => e.clone(),
    }
}

/// An expression without choices as one quotient.
fn plain(e: &Expr, left: &mut usize) -> Result<Case> {
    match <[Case; 1]>::try_from(cases(e, left)?) {
        Ok([only]) => Ok(only),
        Err(_) => Err(REFUSED.into()),
    }
}

fn text(e: &Expr, x: &str) -> Result<String> {
    Ok(match e {
        Expr::Number(q) => number(q),
        Expr::Variable(_) => x.into(),
        Expr::Apply('-', a, b) if matches!(&**a, Expr::Number(q) if q.is_zero()) => {
            format!("(-{})", text(b, x)?)
        }
        Expr::Apply(op, a, b) => format!("({} {op} {})", text(a, x)?, text(b, x)?),
        Expr::Power(a, k) => format!("({} ^ {k})", text(a, x)?),
        Expr::Scalar(..) => {
            let c = Choice::new(e)?;
            let [yes, no] = &c.sides;
            format!(
                "(if {} then {} else {})",
                c.test(x)?,
                text(yes, x)?,
                text(no, x)?
            )
        }
        _ => return Err(REFUSED.into()),
    })
}

fn stated((e, rule): &Condition, x: &str) -> Result<String> {
    let e = text(e, x)?;
    Ok(match rule {
        Rule::Zero => format!("{e} = 0"),
        Rule::Positive => format!("0 < {e}"),
        Rule::Nonnegative => format!("0 ≤ {e}"),
        Rule::Nonzero => format!("{e} ≠ 0"),
    })
}

fn all(conditions: &[Condition], x: &str) -> Result<String> {
    let parts = conditions.iter().map(|c| stated(c, x));
    Ok(parts.collect::<Result<Vec<_>>>()?.join(" ∧ "))
}

// Lean gives a division by zero a value, so every divisor is a condition.
fn divisors(e: &Expr, out: &mut Vec<Condition>) {
    match e {
        Expr::Apply(op, a, b) => {
            divisors(a, out);
            divisors(b, out);
            let own = ((**b).clone(), Rule::Nonzero);
            if *op == '/' && b.constant().is_none() && !out.contains(&own) {
                out.push(own);
            }
        }
        Expr::Power(x, _) => divisors(x, out),
        Expr::Scalar(_, xs) => xs.iter().for_each(|x| divisors(x, out)),
        _ => {}
    }
}

fn side(x: &Real, p: &[Int], left: &mut usize) -> Result<i8> {
    if x.root_of(p, left)? {
        return Ok(0);
    }
    let mut x = x.clone();
    loop {
        let (lo, hi) = range(p, &x.lower, &x.upper);
        if lo.is_positive() {
            return Ok(1);
        }
        if hi.is_negative() {
            return Ok(-1);
        }
        x.refine(left)?;
    }
}

/// A real root with the interval that a proof keeps around it.
#[derive(Clone)]
struct Near {
    root: Real,
    poly: Poly,
    ends: (Q, Q),
    /// Its place among the solutions.
    place: Option<usize>,
}

struct Sign {
    poly: Poly,
    ends: (Option<Q>, Option<Q>),
    name: String,
}

struct Writer<'a> {
    found: Vec<Real>,
    lemmas: Vec<String>,
    signs: Vec<Sign>,
    left: &'a mut usize,
}

impl Writer<'_> {
    // Show that a polynomial is positive on a closed piece of the line.
    fn sign(&mut self, p: &[Q], ends: (Option<&Q>, Option<&Q>)) -> Result<String> {
        let ends = (ends.0.cloned(), ends.1.cloned());
        if let Some(s) = self.signs.iter().find(|s| s.poly == p && s.ends == ends) {
            return Ok(s.name.clone());
        }
        let left = &mut *self.left;
        let tree = Certifier { left, leaves: 0 }.certify(p, ends.0.as_ref(), ends.1.as_ref(), 0)?;
        let lines = tree_lines(&tree.ok_or(REFUSED)?, p.len() - 1);
        let name = format!("sign{}", self.signs.len());
        let low = ends
            .0
            .as_ref()
            .map(|q| format!(" (_l : {} ≤ t)", number(q)));
        let high = ends
            .1
            .as_ref()
            .map(|q| format!(" (_h : t ≤ {})", number(q)));
        self.lemmas.push(format!(
            "theorem {name}{ORDERED} (t : K){}{} : 0 < {} := by\n{}",
            low.unwrap_or_default(),
            high.unwrap_or_default(),
            dense(p, "t"),
            indent(lines, 2).join("\n")
        ));
        let (poly, own) = (p.to_vec(), name.clone());
        self.signs.push(Sign {
            poly,
            ends,
            name: own,
        });
        Ok(name)
    }

    // The interval around a solution has no other root of its polynomial.
    fn only(&mut self, x: &Near) -> Result<String> {
        let (p, (a, b)) = (&x.poly, &x.ends);
        let Local {
            center,
            width,
            terms,
        } = Local::new(p, (a, b), self.left)?.ok_or(REFUSED)?;
        let close = "(by constructor <;> grind)";
        let term = |d: &Q| format!("{} {} {close}", number(d), number(&d.abs()));
        let (last, rest) = terms.split_last().ok_or(REFUSED)?;
        let mut tame = format!("tame {} {}", number(&width), term(last));
        let mut nested = number(last);
        for (k, d) in rest.iter().enumerate().rev() {
            if k > 1 {
                tame = format!("({tame}).step {}", term(d));
            }
            nested = format!("{} + (y - {}) * ({nested})", number(d), number(&center));
        }
        let side = if terms[1].is_negative() {
            "Or.inr"
        } else {
            "Or.inl"
        };
        let lines = vec![
            format!("have move (y : K) (z : {} = 0) : {nested} = 0 := by", dense(p, "y")),
            "  rw [← z]".into(),
            "  grind (ringSteps := 500000)".into(),
            format!(
                "have k := ({tame}).alone (c := {}) ({side} (by grind)) (u := x - {c}) (v := t - {c})",
                number(&terms[1]),
                c = number(&center)
            ),
            format!("  {close} {close} (move x zx) (move t zt)"),
            "grind".into(),
        ];
        let name = format!("only{}", self.lemmas.len());
        self.lemmas.push(format!(
            "theorem {name}{ORDERED} (x t : K) (zx : {} = 0) (zt : {} = 0) (_a : {} < x) (_b : x < {}) (_l : {} ≤ t) (_h : t ≤ {}) : x = t := by\n{}",
            dense(p, "x"),
            dense(p, "t"),
            number(a),
            number(b),
            number(a),
            number(b),
            indent(lines, 2).join("\n")
        ));
        Ok(name)
    }

    // The place of a root among the solutions. The solution's own interval
    // and polynomial are the ones that the theorem states.
    fn near(&mut self, x: &Real, between: (Q, Q), wrong: &[(Vec<Int>, Rule)]) -> Result<Near> {
        let mut place = None;
        for (k, y) in self.found.iter().enumerate() {
            if x.clone().compare(&mut y.clone(), self.left)?.is_eq() {
                place = Some(k);
            }
        }
        let root = place.map_or(x, |k| &self.found[k]).clone();
        if x.exact().is_none() && x.poly != root.poly {
            return Err(REFUSED.into());
        }
        let poly = rational(&root.poly);
        let ends = between;
        let mut near = Near {
            root,
            poly,
            ends,
            place,
        };
        if near.root.exact().is_some() {
            return Ok(near);
        }
        for _ in 0..HALVINGS {
            let (a, b) = (&near.ends.0, &near.ends.1);
            let fits = match place {
                Some(_) => Local::new(&near.poly, (a, b), self.left)?.is_some(),
                None => self.against(&near, wrong)?.is_some(),
            };
            if fits {
                return Ok(near);
            }
            let (lo, hi) = (&near.root.lower, &near.root.upper);
            if a >= lo || hi >= b {
                break;
            }
            near.ends = (middle(a, lo), middle(hi, b));
        }
        Err(REFUSED.into())
    }

    // Every zero of a polynomial is near one of its real roots. The other
    // conditions decide how near.
    fn zeros(&mut self, n: &[Int], wrong: &[(Vec<Int>, Rule)]) -> Result<(String, Vec<Near>)> {
        let mut found = vec![];
        for x in roots(n, self.left)? {
            found.push(x.narrow(self.left)?);
        }
        for i in 1..found.len() {
            while found[i - 1].upper >= found[i].lower {
                found[i - 1].refine(self.left)?;
                found[i].refine(self.left)?;
            }
        }
        let mut nears = vec![];
        for (i, x) in found.iter().enumerate() {
            let a = match i.checked_sub(1) {
                Some(j) => middle(&found[j].upper, &x.lower),
                None => x.lower.floor() - whole(1),
            };
            let b = match found.get(i + 1) {
                Some(y) => middle(&x.upper, &y.lower),
                None => x.upper.ceil() + whole(1),
            };
            nears.push(self.near(x, (a, b), wrong)?);
        }
        // Take every root out of the polynomial. What is left has none.
        let mut rest = rational(n);
        let mut factors: Vec<(Poly, usize)> = vec![];
        for x in &nears {
            let mut m = 0;
            while let (q, true) = {
                let (q, r) = divide(&rest, &x.poly, self.left)?;
                (q, r.is_empty())
            } {
                rest = q;
                m += 1;
            }
            if m > 0 {
                factors.push((x.poly.clone(), m));
            }
        }
        let lead = if at(&rest, &Q::zero()).is_negative() {
            -Q::one()
        } else {
            Q::one()
        };
        let rest = scale(&rest, &lead);
        let shown = self.sign(&rest, (None, None))?;
        let mut product = dense(&rest, "x");
        for (p, m) in &factors {
            product = format!("({product} * {} ^ {m})", dense(p, "x"));
        }
        let source = dense(&rational(n), "x");
        let mut lines = vec![
            format!(
                "have k : {product} = {} * {source} := by grind (ringSteps := 500000)",
                number(&lead)
            ),
            format!("have k : {product} = 0 := k.trans (by rw [h]; grind)"),
        ];
        for (p, _) in factors.iter().rev() {
            // The last factor stands on the right.
            lines.push("rcases (zero_mul k).symm with k | k".into());
            let mut own = vec!["have z := zero_pow k".to_string()];
            own.extend(self.around(p, &nears)?);
            lines.extend(bullet(own));
        }
        lines.push(format!("exact absurd k (ne_pos ({shown} x))"));
        let claims = nears.iter().map(|x| match x.root.exact() {
            Some(q) => format!("x = {}", number(q)),
            None => {
                let (a, b) = (number(&x.ends.0), number(&x.ends.1));
                format!("({} = 0 ∧ {a} < x ∧ x < {b})", dense(&x.poly, "x"))
            }
        });
        let claims = claims.collect::<Vec<_>>();
        let goal = match claims.is_empty() {
            true => "False".into(),
            false => claims.join(" ∨ "),
        };
        let name = format!("zeros{}", self.lemmas.len());
        self.lemmas.push(format!(
            "theorem {name}{ORDERED} (x : K) (h : {source} = 0) : {goal} := by\n{}",
            indent(lines, 2).join("\n")
        ));
        Ok((name, nears))
    }

    // Walk along the line where `z` says that a squarefree factor vanishes.
    fn around(&mut self, p: &Poly, nears: &[Near]) -> Result<Vec<String>> {
        let count = nears.len();
        let own = nears.iter().enumerate().filter(|(_, x)| x.poly == *p);
        let own = own.map(|(i, x)| (i, x.clone())).collect::<Vec<_>>();
        if let [(i, x)] = own.as_slice() {
            if x.root.exact().is_some() {
                return Ok(vec![format!(
                    "exact {}",
                    alternative(*i, count, "(by grind)")
                )]);
            }
        }
        let end = "· exfalso; subst c; grind".to_string();
        let mut lines = vec![];
        let mut from: Option<Q> = None;
        for (i, x) in &own {
            let (a, b) = (&x.ends.0, &x.ends.1);
            if from.as_ref() != Some(a) {
                let shown = self.sign(&upright(p, a), (from.as_ref(), Some(a)))?;
                let low = if from.is_some() { " (nonneg_le d)" } else { "" };
                lines.push(format!("rcases cases x {} with c | c | c", number(a)));
                lines.push(format!(
                    "· exfalso; have s := {shown} x{low} (nonneg_le c); grind"
                ));
                lines.push(end.clone());
                lines.push("have d := c".into());
            }
            lines.push(format!("rcases cases x {} with c | c | c", number(b)));
            lines.push(format!("· exact {}", alternative(*i, count, "⟨z, d, c⟩")));
            lines.push(end.clone());
            lines.push("have d := c".into());
            from = Some(b.clone());
        }
        let last = from.ok_or(REFUSED)?;
        let shown = self.sign(&upright(p, &last), (Some(&last), None))?;
        lines.push(format!("exfalso; have s := {shown} x (nonneg_le d); grind"));
        Ok(lines)
    }

    /// From `h`, all conditions on `v0`, one of the solutions. The choices so
    /// far are the conditions `c0`, `c1` and so on.
    fn forward(&mut self, conditions: &[Condition], path: &[Condition]) -> Result<Vec<String>> {
        let depth = path.len();
        if let Some(part) = conditions.iter().find_map(|(e, _)| undecided(e)) {
            let choice = Choice::new(part)?;
            let mut lines = vec![format!("by_cases a : {}", choice.test("v0")?)];
            for (holds, lemma) in [(true, "ite_eq_left"), (false, "ite_eq_right")] {
                let mut path = path.to_vec();
                path.push(choice.condition(holds));
                let mut own = vec![
                    format!("simp only [{lemma} a] at h"),
                    format!(
                        "have c{depth} : {} := by grind",
                        stated(&path[depth], "v0")?
                    ),
                    "clear a".into(),
                ];
                own.extend(self.forward(&choice.taken(holds, conditions), &path)?);
                lines.extend(bullet(own));
            }
            return Ok(lines);
        }
        let mut rules = vec![];
        let mut quotients = vec![];
        for (e, rule) in path.iter().chain(conditions) {
            let case = plain(e, self.left)?;
            let zero = *rule == Rule::Zero;
            rules.push((if zero { case.num.clone() } else { case.sign() }, *rule));
            quotients.push(case);
        }
        let main = |(p, rule): &(Vec<Int>, Rule)| *rule == Rule::Zero && !p.is_empty();
        let n = rules.iter().find(|x| main(x)).ok_or(REFUSED)?.0.clone();
        let (name, nears) = self.zeros(&n, &rules)?;
        let names = (0..conditions.len()).map(|i| format!("h{i}"));
        let mut lines = match conditions.len() {
            1 => vec!["have h0 := h".to_string()],
            _ => vec![format!(
                "obtain {} := h",
                conjunction(&names.collect::<Vec<_>>())
            )],
        };
        let zero = dense(&rational(&n), "v0");
        lines.push(format!("have z : {zero} = 0 := by grind"));
        if nears.is_empty() {
            lines.push(format!("exact ({name} v0 z).elim"));
            return Ok(lines);
        }
        let pattern = vec!["e"; nears.len()].join(" | ");
        lines.push(format!("rcases {name} v0 z with {pattern}"));
        for x in &nears {
            let own = match (x.place, x.root.exact()) {
                (Some(k), Some(_)) => {
                    vec![format!("exact {}", alternative(k, self.found.len(), "e"))]
                }
                (Some(k), None) => {
                    let only = self.only(x)?;
                    let proof =
                        format!("({only} v0 t{k} e.1 q{k}.1 e.2.1 e.2.2 (by grind) (by grind))");
                    vec![format!(
                        "exact {}",
                        alternative(k, self.found.len(), &proof)
                    )]
                }
                (None, Some(_)) => vec!["exfalso".into(), "subst e".into(), "grind".into()],
                (None, None) => {
                    let (i, p) = self.against(x, &rules)?.ok_or(REFUSED)?;
                    let sign = self.sign(&p, (Some(&x.ends.0), Some(&x.ends.1)))?;
                    let mut own = vec![
                        "exfalso".to_string(),
                        format!("have s := {sign} v0 (nonneg_le e.2.1) (nonneg_le e.2.2)"),
                    ];
                    let (condition, name) = match i.checked_sub(depth) {
                        Some(j) => (&conditions[j], format!("h{j}")),
                        None => (&path[i], format!("c{i}")),
                    };
                    own.extend(scaled(condition, &quotients[i], &name)?);
                    own.push("grind".into());
                    own
                }
            };
            lines.extend(bullet(own));
        }
        Ok(lines)
    }

    // A condition with the wrong sign on the whole interval around a root,
    // and the polynomial that is positive there.
    fn against(&mut self, x: &Near, rules: &[(Vec<Int>, Rule)]) -> Result<Option<(usize, Poly)>> {
        for (i, (p, rule)) in rules.iter().enumerate() {
            let s = side(&x.root, p, self.left)?;
            if s < 0 && *rule != Rule::Nonzero || s > 0 && *rule == Rule::Zero {
                let p = upright(&rational(p), &x.root.lower);
                if positive(&p, &x.ends.0, &x.ends.1) {
                    return Ok(Some((i, p)));
                }
            }
        }
        Ok(None)
    }

    // That a condition without choices holds at a solution.
    fn meets(&mut self, k: usize, x: &str, condition: &Condition) -> Result<String> {
        let (e, rule) = condition;
        let q = plain(e, self.left)?;
        let p = match rule {
            Rule::Zero => q.num.clone(),
            _ => q.sign(),
        };
        let root = self.found[k].clone();
        let mut proof = String::new();
        if root.exact().is_none() && side(&root, &p, self.left)? != 0 {
            let p = upright(&rational(&p), &root.lower);
            let sign = self.sign(&p, (Some(&root.lower), Some(&root.upper)))?;
            proof = format!("have s := {sign} {x} (nonneg_le q{k}.2.1) (nonneg_le q{k}.2.2); ");
        }
        let lemma = match rule {
            Rule::Positive => "pos_of_sign",
            Rule::Nonnegative => "nonneg_of_sign",
            _ => "",
        };
        proof += &if q.den.len() > 1 && !lemma.is_empty() {
            let same = quotient(e, &q, x)?;
            format!("exact {lemma} {same} (by grind) (by grind)")
        } else {
            "grind".into()
        };
        Ok(format!("{} := by {proof}", stated(condition, x)?))
    }

    /// All conditions at one solution.
    fn backward(&mut self, k: usize, conditions: &[Condition]) -> Result<Vec<String>> {
        let root = self.found[k].clone();
        let x = match root.exact() {
            Some(q) => number(q),
            None => format!("t{k}"),
        };
        let mut conditions = conditions.to_vec();
        let mut lines = vec![];
        let mut rewrites = vec![];
        while let Some(part) = conditions.iter().find_map(|(e, _)| undecided(e)) {
            let choice = Choice::new(part)?;
            let s = side(&root, &plain(&choice.gap, self.left)?.sign(), self.left)?;
            let holds = s < 0 || s == 0 && !choice.strict;
            let i = rewrites.len();
            let (test, lemma) = match holds {
                true => (choice.test(&x)?, "ite_eq_left"),
                false => (format!("¬ {}", choice.test(&x)?), "ite_eq_right"),
            };
            let shown = self.meets(k, &x, &choice.condition(holds))?;
            lines.push(format!("have c{i} : {shown}"));
            lines.push(format!("have b{i} : {test} := by grind"));
            rewrites.push(format!("{lemma} b{i}"));
            conditions = choice.taken(holds, &conditions);
        }
        if !rewrites.is_empty() {
            lines.push(format!("simp only [{}]", rewrites.join(", ")));
        }
        let mut names = vec![];
        for (i, condition) in conditions.iter().enumerate() {
            lines.push(format!("have g{i} : {}", self.meets(k, &x, condition)?));
            names.push(format!("g{i}"));
        }
        lines.push(format!("exact {}", conjunction(&names)));
        Ok(lines)
    }
}

// That a quotient times its divisor is its numerator.
fn quotient(e: &Expr, q: &Case, x: &str) -> Result<String> {
    let [num, den] = [&q.num, &q.den].map(|p| dense(&rational(p), x));
    let e = text(e, x)?;
    Ok(format!("(show {e} * {den} = {num} by grind)"))
}

// The sign of a quotient as the sign of a polynomial.
fn scaled((e, rule): &Condition, q: &Case, name: &str) -> Result<Option<String>> {
    if q.den.len() < 2 {
        return Ok(None);
    }
    let same = quotient(e, q, "v0")?;
    Ok(match rule {
        Rule::Positive => Some(format!("have w := rule_pos {name} {same} (by grind)")),
        Rule::Nonnegative => Some(format!("have w := rule_nonneg {name} {same}")),
        _ => None,
    })
}

/// A polynomial of the integer `v0`, lemmas and a proof that it is not zero.
/// It has one sign on each piece between the real roots.
pub(in crate::goal) fn no_integer(
    p: &Vec<Int>,
    left: &mut usize,
) -> Result<(String, String, String)> {
    let gaps = gaps(p, left)?.ok_or(REFUSED)?;
    let (found, lemmas, signs) = (vec![], vec![], vec![]);
    let mut writer = Writer {
        found,
        lemmas,
        signs,
        left,
    };
    let q = rational(p);
    let own = dense(&q, "v0").replace(" : K)", " : Int)");
    let over = dense(&q, "(v0 : Rat)").replace(" : K)", " : Rat)");
    let mut pieces = vec![];
    let mut proofs = vec![];
    for i in 0..=gaps.len() {
        let lo = i.checked_sub(1).map(|i| &gaps[i] + 1);
        let hi = gaps.get(i).cloned();
        let bounds = |v: &str, kind: &str| {
            let low = lo.iter().map(|a| format!("({a} : {kind}) ≤ {v}"));
            let high = hi.iter().map(|b| format!("{v} ≤ ({b} : {kind})"));
            low.chain(high).collect::<Vec<_>>()
        };
        if !gaps.is_empty() {
            pieces.push(format!("({})", bounds("v0", "Int").join(" ∧ ")));
        }
        if let Some(only) = lo.as_ref().filter(|_| lo == hi) {
            // A single integer between two roots.
            let one = format!("obtain rfl : v0 = {only} := by omega");
            proofs.push(vec![one, "revert z; decide".into()]);
            continue;
        }
        let ends = [&lo, &hi].map(|x| x.clone().map(Q::from_integer));
        let at = ends[0].as_ref().or(ends[1].as_ref());
        let side = upright(&q, at.unwrap_or(&Q::zero()));
        let shown = writer.sign(&side, (ends[0].as_ref(), ends[1].as_ref()))?;
        let mut lines = vec![];
        let mut names = String::new();
        let both = lo.is_some() && hi.is_some();
        for (j, bound) in bounds("(v0 : Rat)", "Rat").iter().enumerate() {
            let own = if both {
                format!("c.{}", j + 1)
            } else {
                "c".into()
            };
            lines.push(format!("have b{j} : {bound} := by"));
            lines.push(format!("  have b := {own}"));
            lines.push("  rw [← Rat.intCast_le_intCast] at b".into());
            lines.push("  simpa using b".into());
            names += &format!(" b{j}");
        }
        lines.push(format!("have s := {shown} (v0 : Rat){names}"));
        lines.push("grind".into());
        proofs.push(lines);
    }
    let mut lines = vec![
        "intro z".to_string(),
        format!("have y : {over} = 0 := by"),
        "  have y := congrArg (fun n : Int => (n : Rat)) z".into(),
        "  simp at y".into(),
        "  grind".into(),
    ];
    if pieces.is_empty() {
        lines.extend(proofs.remove(0));
    } else {
        let names = vec!["c"; pieces.len()].join(" | ");
        let pieces = pieces.join(" ∨ ");
        lines.push(format!("rcases (show {pieces} by omega) with {names}"));
        lines.extend(proofs.into_iter().flat_map(bullet));
    }
    let library = format!("{LIBRARY}\nopen Nietslov.Signs\n\n");
    let lemmas = format!("{library}{}\n\n", writer.lemmas.join("\n\n"));
    Ok((own, lemmas, indent(lines, 4).join("\n")))
}

/// A theorem for every ordered field that has the irrational solutions. The
/// signs at the ends of their intervals show that the real numbers have them.
pub(in crate::goal) fn lean(p: &Problem, left: &mut usize) -> Result<String> {
    let mut conditions: Vec<Condition> = vec![];
    let equations = p.original.iter().map(|e| (paired(e), Rule::Zero));
    let guards = p.guards.iter().map(|g| {
        let rule = match g.test {
            Test::Positive => Rule::Positive,
            Test::Nonnegative => Rule::Nonnegative,
            Test::Nonzero => Rule::Nonzero,
            Test::Integer => return Err(REFUSED),
        };
        Ok((paired(&g.expr), rule))
    });
    let own = equations
        .map(Ok)
        .chain(guards)
        .collect::<std::result::Result<Vec<_>, _>>()?;
    own.iter().for_each(|(e, _)| divisors(e, &mut conditions));
    conditions.extend(own);
    let mut found = vec![];
    for x in solutions(p, left)? {
        found.push(x.narrow(left)?);
    }
    let mut writer = Writer {
        found,
        lemmas: vec![],
        signs: vec![],
        left,
    };
    let forward = writer.forward(&conditions, &[])?;
    let count = writer.found.len();
    let mut proof = vec!["intro v0".to_string()];
    let mut claim = format!("({})", all(&conditions, "v0")?);
    let mut alternatives = vec![];
    let mut exists = vec![];
    let mut assumed = vec![];
    for (k, x) in writer.found.iter().enumerate() {
        if let Some(q) = x.exact() {
            alternatives.push(format!("v0 = {}", number(q)));
            continue;
        }
        alternatives.push(format!("v0 = t{k}"));
        let q = rational(&x.poly);
        let (lo, hi) = (&x.lower, &x.upper);
        let ends = [lo, hi].map(|x| {
            let own = dense(&q, "t").replace(" : K)", " : Rat)");
            format!("(let t : Rat := ({x} : Rat); {own})")
        });
        exists.push(format!("{} * {} < 0", ends[0], ends[1]));
        assumed.push((
            k,
            format!(
                "{} = 0 ∧ {} < t{k} ∧ t{k} < {}",
                dense(&q, &format!("t{k}")),
                number(lo),
                number(hi)
            ),
        ));
    }
    claim += " ↔ ";
    claim += &match alternatives.is_empty() {
        true => "False".into(),
        false => format!("({})", alternatives.join(" ∨ ")),
    };
    let mut product = None;
    if let (Some(n), [e]) = (polynomial(p), p.original.as_slice()) {
        // The factors carry the multiplicities.
        let mut rest = rational(&n);
        let mut factors = String::new();
        for x in &writer.found {
            let q = rational(&x.poly);
            let mut m = 0;
            loop {
                let (next, r) = divide(&rest, &q, writer.left)?;
                if !r.is_empty() {
                    break;
                }
                rest = next;
                m += 1;
            }
            if m > 0 {
                factors += &format!(" * {} ^ {m}", dense(&q, "v0"));
            }
        }
        let rest = scale(&rest, &Q::new(Int::one(), p.rows[0].1.clone()));
        product = Some(format!(
            "{} = {}{factors}",
            text(e, "v0")?,
            dense(&rest, "v0")
        ));
    }
    let start = proof.len();
    proof.push("constructor".into());
    let mut into = vec!["intro h".to_string()];
    into.extend(forward);
    proof.extend(bullet(into));
    let mut back = vec!["intro h".to_string()];
    if count == 0 {
        back.push("exact h.elim".into());
    } else {
        back.push(match count {
            1 => "have e := h".into(),
            _ => format!("rcases h with {}", vec!["e"; count].join(" | ")),
        });
        for k in 0..count {
            let mut own = vec!["rw [e]".to_string()];
            own.extend(writer.backward(k, &conditions)?);
            back.extend(bullet(own));
        }
    }
    proof.extend(bullet(back));
    if let Some(product) = product {
        claim = format!("({product}) ∧ ({claim})");
        let rest = proof.split_off(start);
        proof.push("refine ⟨by grind (ringSteps := 500000), ?_⟩".into());
        proof.extend(rest);
    }
    let mut claim = format!("∀ v0 : K, {claim}");
    for (k, fact) in assumed.iter().rev() {
        claim = format!("∀ t{k} : K, ({fact}) → {claim}");
        proof.insert(0, format!("intro t{k} q{k}"));
    }
    let mut proof = format!("by\n{}", indent(proof, 2).join("\n"));
    if !exists.is_empty() {
        let exists = exists.iter().map(|s| format!("({s})")).collect::<Vec<_>>();
        claim = format!("({}) ∧ ({claim})", exists.join(" ∧ "));
        proof = format!("And.intro (by decide +kernel) ({proof})");
    }
    let theorem = p.theorem(ORDERED, &claim, &proof);
    Ok(format!(
        "{HEADER}{LIBRARY}\nopen Nietslov.Signs\nopen scoped Classical\n\n{}\n\n{theorem}\n#print axioms certified\n",
        writer.lemmas.join("\n\n")
    ))
}
