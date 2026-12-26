//! Every real solution of equations and comparisons in one unknown. An
//! absolute value, a minimum or a maximum can go several ways. Each choice
//! leaves quotients of polynomials and conditions on their signs. The real
//! roots of all these polynomials are the only places where a condition can
//! change, so the solutions are the roots that meet every condition.
use super::{
    critical::{points, Rule},
    feasible::charge,
    real::{derivative, difference, product, roots, Real},
    Expr, Int, Problem, Test, Q,
};
use crate::{
    goal::{
        rules::{may, Rule as Search},
        Answer, Goal, RealRoot,
    },
    questions::Poly,
    Result,
};
use num_traits::{One, Zero};
use std::cmp::Ordering;

#[path = "goal_equation_lean.rs"]
mod lean;
pub(in crate::goal) use lean::{lean, no_integer};

const CHOICES: usize = 256;
const DEGREE: usize = 64;
const LIMIT: &str = "equation limit";
const UNSUPPORTED: &str = "unsupported expression";

/// The quotient of two polynomials and what a choice requires of it.
#[derive(Clone)]
struct Case {
    num: Poly,
    den: Poly,
    rules: Vec<(Poly, Rule)>,
}

impl Case {
    fn new(num: Poly, den: Poly) -> Self {
        let rules = vec![];
        Self { num, den, rules }
    }

    // It has the sign of the quotient wherever that is defined.
    fn sign(&self) -> Poly {
        product(&self.num, &self.den)
    }

    fn with(mut self, other: &Self) -> Self {
        for rule in &other.rules {
            if !self.rules.contains(rule) {
                self.rules.push(rule.clone());
            }
        }
        self
    }

    fn negated(&self) -> Self {
        let mut out = self.clone();
        out.num.iter_mut().for_each(|c| *c = -&*c);
        out
    }

    // None if the divisor is zero everywhere.
    fn apply(&self, op: char, other: &Self) -> Result<Option<Self>> {
        let (n, d) = (&other.num, &other.den);
        let across = [product(&self.num, d), product(n, &self.den)];
        let one = Int::one();
        let mut out = match op {
            '*' => Self::new(product(&self.num, n), product(&self.den, d)),
            '/' => Self::new(across[0].clone(), across[1].clone()),
            '+' | '-' => {
                let sign = if op == '+' { -Int::one() } else { Int::one() };
                let num = difference(&one, &across[0], &sign, &across[1]);
                Self::new(num, product(&self.den, d))
            }
            _ => return Err(UNSUPPORTED.into()),
        };
        out = out.with(self).with(other);
        if op == '/' {
            if n.is_empty() {
                return Ok(None);
            }
            let rule = (n.clone(), Rule::Nonzero);
            if n.len() > 1 && !out.rules.contains(&rule) {
                out.rules.push(rule);
            }
        }
        if out.num.len().max(out.den.len()) > DEGREE + 1 {
            return Err(LIMIT.into());
        }
        Ok(Some(out))
    }

    // The same value where this one is at most the other.
    fn below(&self, other: &Self) -> Result<Self> {
        let gap = other.apply('-', self)?.ok_or(LIMIT)?;
        let mut out = self.clone().with(&gap);
        out.rules.push((gap.sign(), Rule::Nonnegative));
        Ok(out)
    }
}

fn pairs(
    a: &[Case],
    b: &[Case],
    left: &mut usize,
    join: impl Fn(&Case, &Case) -> Result<Vec<Case>>,
) -> Result<Vec<Case>> {
    if a.len() * b.len() > CHOICES {
        return Err(LIMIT.into());
    }
    let mut out = vec![];
    for x in a {
        for y in b {
            charge(
                left,
                1 + (x.num.len() + x.den.len()) * (y.num.len() + y.den.len()) / 16,
            )?;
            out.extend(join(x, y)?);
        }
    }
    Ok(out)
}

fn cases(e: &Expr, left: &mut usize) -> Result<Vec<Case>> {
    let zero = |c: &Int| if c.is_zero() { vec![] } else { vec![c.clone()] };
    Ok(match e {
        Expr::Number(q) => vec![Case::new(zero(q.numer()), vec![q.denom().clone()])],
        Expr::Variable(0) => vec![Case::new(vec![Int::zero(), Int::one()], vec![Int::one()])],
        Expr::Power(x, k) => {
            let one = Case::new(vec![Int::one()], vec![Int::one()]);
            let mut out = vec![];
            for x in cases(x, left)? {
                let mut power = one.clone();
                for _ in 0..*k {
                    charge(left, 1 + power.num.len() * x.num.len() / 16)?;
                    power = power.apply('*', &x)?.ok_or(LIMIT)?;
                }
                // Even x^0 needs a value for x.
                out.push(power.with(&x));
            }
            out
        }
        Expr::Apply(op, a, b) => {
            let (a, b) = (cases(a, left)?, cases(b, left)?);
            pairs(&a, &b, left, |x, y| {
                Ok(x.apply(*op, y)?.into_iter().collect())
            })?
        }
        Expr::Scalar(name, xs) => {
            let (first, rest) = xs.split_first().ok_or(UNSUPPORTED)?;
            let first = cases(first, left)?;
            match name.as_str() {
                "abs" if rest.is_empty() => first
                    .into_iter()
                    .flat_map(|x| {
                        let other = x.negated();
                        [x, other].map(|mut x| {
                            x.rules.push((x.sign(), Rule::Nonnegative));
                            x
                        })
                    })
                    .collect(),
                "min" | "max" => {
                    let mut out = first;
                    for x in rest {
                        let x = cases(x, left)?;
                        out = pairs(&out, &x, left, |x, y| {
                            Ok(if name == "min" {
                                vec![x.below(y)?, y.below(x)?]
                            } else {
                                // The greater one is the least after a change of sign.
                                let (x, y) = (x.negated(), y.negated());
                                vec![x.below(&y)?.negated(), y.below(&x)?.negated()]
                            })
                        })?;
                    }
                    out
                }
                _ => return Err(UNSUPPORTED.into()),
            }
        }
        _ => return Err(UNSUPPORTED.into()),
    })
}

/// Whether nothing but this method reads the question.
pub(in crate::goal) fn alone(p: &Problem) -> bool {
    p.task == Goal::Solutions && p.vars.len() == 1 && p.rows.is_empty()
}

/// Whether an expression is no polynomial, but has the cases above.
pub(in crate::goal) fn splits(e: &Expr) -> bool {
    match e {
        Expr::Apply(op, a, b) => *op == '/' && b.constant().is_none() || splits(a) || splits(b),
        Expr::Power(x, _) => splits(x),
        Expr::Scalar(..) => true,
        _ => false,
    }
}

// What each choice requires of the unknown for all conditions together.
fn systems(p: &Problem, left: &mut usize) -> Result<Vec<Vec<(Poly, Rule)>>> {
    let equations = p.original.iter().map(|e| (e, Rule::Zero));
    let guards = p.guards.iter().map(|g| {
        let rule = match g.test {
            Test::Positive => Rule::Positive,
            Test::Nonnegative => Rule::Nonnegative,
            Test::Nonzero => Rule::Nonzero,
            Test::Integer => return Err(UNSUPPORTED),
        };
        Ok((&g.expr, rule))
    });
    let mut out: Vec<Vec<(Poly, Rule)>> = vec![vec![]];
    for condition in equations.map(Ok).chain(guards) {
        let (e, rule) = condition?;
        let own = cases(e, left)?;
        if out.len() * own.len() > CHOICES {
            return Err(LIMIT.into());
        }
        let mut next = vec![];
        for rules in &out {
            for case in &own {
                let mut rules = rules.clone();
                let main = if rule == Rule::Zero {
                    case.num.clone()
                } else {
                    case.sign()
                };
                for rule in std::iter::once((main, rule)).chain(case.rules.iter().cloned()) {
                    if !rules.contains(&rule) {
                        rules.push(rule);
                    }
                }
                next.push(rules);
            }
        }
        out = next;
    }
    Ok(out)
}

fn solutions(p: &Problem, left: &mut usize) -> Result<Vec<Real>> {
    let mut out: Vec<Real> = vec![];
    for rules in systems(p, left)? {
        for mut x in points(&rules, left)? {
            let mut k = 0;
            while let Some(y) = out.get_mut(k) {
                match x.compare(y, left)? {
                    Ordering::Greater => k += 1,
                    Ordering::Equal => break,
                    Ordering::Less => {
                        out.insert(k, x.clone());
                        break;
                    }
                }
            }
            if k == out.len() {
                out.push(x);
            }
        }
    }
    Ok(out)
}

/// The rational ones among the real roots.
pub(in crate::goal) fn rational(poly: &Poly, left: &mut usize) -> Result<Vec<Q>> {
    let found = roots(poly, left)?;
    Ok(found.iter().filter_map(|x| x.exact().cloned()).collect())
}

/// For every real root the integer just below it. None if one of the roots
/// is an integer.
pub(in crate::goal) fn gaps(poly: &Poly, left: &mut usize) -> Result<Option<Vec<Int>>> {
    if !may(Search::RealRoots) {
        return Ok(None);
    }
    let mut out = vec![];
    for mut x in roots(poly, left)? {
        if x.exact().is_some_and(Q::is_integer) {
            return Ok(None);
        }
        while x.upper > x.lower.floor() + Q::one() {
            x.refine(left)?;
        }
        let below = x.lower.floor().to_integer();
        if out.last() != Some(&below) {
            out.push(below);
        }
    }
    Ok(Some(out))
}

/// The only polynomial equation, if there is nothing else.
pub(in crate::goal) fn polynomial(p: &Problem) -> Option<Poly> {
    let ([(terms, _)], true) = (p.rows.as_slice(), p.guards.is_empty()) else {
        return None;
    };
    if p.vars.len() != 1 || !(1..=DEGREE).contains(&terms.last()?.0[0]) {
        return None;
    }
    let mut out = vec![Int::zero(); terms.last()?.0[0] + 1];
    for (m, c) in terms {
        out[m[0]] = c.clone();
    }
    Some(out)
}

pub(in crate::goal) fn solve(p: &Problem, left: &mut usize) -> Result<Answer> {
    if !may(Search::RealRoots) {
        return Err(UNSUPPORTED.into());
    }
    let source = polynomial(p);
    let mut roots = vec![];
    let mut degree = 0;
    for x in solutions(p, left)? {
        let multiplicity = match &source {
            None => None,
            Some(f) => {
                let (mut f, mut m) = (f.clone(), 0);
                while x.root_of(&f, left)? {
                    f = derivative(&f);
                    m += 1;
                }
                Some(m)
            }
        };
        degree += multiplicity.unwrap_or(0);
        let value = x.number(left)?;
        roots.push(RealRoot {
            value,
            multiplicity,
        });
    }
    // Without a domain the complex numbers count too.
    if !p.real_coordinates && source.is_none_or(|f| degree + 1 != f.len()) {
        return Err("unresolved factor".into());
    }
    Ok(Answer::RealRoots {
        variable: p.vars[0].clone(),
        roots,
    })
}
