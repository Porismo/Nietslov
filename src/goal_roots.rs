//! Discover on an integer lattice. Certify only by exact polynomial division.
use super::{input::equation, Answer, Goal, Problem};
use crate::{
    grid,
    questions::{divide, primitive, Poly},
    Int, Nat, Rational as Q, Result,
};
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use serde_json::json;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinearFactor {
    pub linear: String,
    pub constant: String,
    pub multiplicity: usize,
}

#[derive(Debug, Serialize)]
pub struct RootSearch {
    pub scale: String,
    pub radius: String,
    pub states: usize,
    pub candidates: usize,
    pub remaining_degree: usize,
}

const LIMIT: usize = 12;
const EXHAUSTED: &str = "budget exhausted";
const UNRESOLVED: &str = "unresolved factor";

pub(super) fn applies(p: &Problem) -> bool {
    equation::alone(p)
        || matches!(
            p.task,
            Goal::Factor | Goal::Eigenvalues | Goal::IntegerSolutions
        )
        || (p.task == Goal::Solutions
            && p.finite.is_none()
            && p.rows.len() == 1
            && p.vars.len() == 1
            && p.rows[0].0.last().is_some_and(|(m, _)| m[0] >= 2))
}

fn coefficients(p: &Problem) -> Result<Poly> {
    let terms = &p.rows[0].0;
    if p.vars.len() != 1 || terms.last().is_none_or(|(m, _)| m[0] == 0 || m[0] > LIMIT) {
        return Err("expected a univariate polynomial of degree 1 through 12".into());
    }
    let mut poly = vec![Int::zero(); terms.last().unwrap().0[0] + 1];
    for (m, c) in terms {
        poly[m[0]] = c.clone();
    }
    Ok(poly)
}

// Each distinct candidate must divide the input. Preserve the signed content
// and denominator, even though neither affects the zero set.
fn complete(
    p: &Problem,
    mut poly: Poly,
    candidates: Vec<Q>,
    left: &mut usize,
    degree: &mut usize,
) -> Result<Answer> {
    if candidates.windows(2).any(|w| w[0] >= w[1]) {
        return Err("unordered roots".into());
    }
    let mut roots = vec![];
    let mut factors = vec![];
    let mut values = vec![];
    for root in candidates {
        let divisor = [-root.numer(), root.denom().clone()];
        let mut multiplicity = 0;
        while poly.len() > 1 {
            *left = left.checked_sub(1).ok_or(EXHAUSTED)?;
            let Some(q) = divide(&poly, &divisor) else {
                break;
            };
            poly = q;
            *degree = poly.len() - 1;
            multiplicity += 1;
        }
        if multiplicity == 0 {
            return Err("invalid root".into());
        }
        if p.task == Goal::IntegerSolutions && root.is_integer() {
            values.push(root.to_string());
        }
        match p.task {
            Goal::Factor | Goal::IntegerSolutions => factors.push(LinearFactor {
                linear: divisor[1].to_string(),
                constant: divisor[0].to_string(),
                multiplicity,
            }),
            _ => roots.push((root.to_string(), multiplicity)),
        }
    }
    let mut rest = None;
    if poly.len() != 1 {
        // Integers only need a factor that none of them makes zero.
        let integral = p.task != Goal::IntegerSolutions;
        if integral || equation::gaps(&poly, left)?.is_none() {
            return Err(UNRESOLVED.into());
        }
        rest = Some(poly.iter().map(Int::to_string).collect());
    }
    let variable = p.vars[0].clone();
    Ok(if p.task == Goal::Factor {
        Answer::Factors {
            variable,
            scalar: Q::new(poly.remove(0), p.rows[0].1.clone()).to_string(),
            factors,
        }
    } else if p.task == Goal::IntegerSolutions {
        Answer::IntegerRoots {
            variable,
            values,
            factors,
            rest,
        }
    } else if p.task == Goal::Eigenvalues {
        Answer::Eigenvalues { roots }
    } else {
        Answer::Roots { variable, roots }
    })
}

pub(super) fn discover(
    p: &Problem,
    left: &mut usize,
    trace: &mut Option<RootSearch>,
) -> Result<Answer> {
    if *left == 0 {
        return Err(EXHAUSTED.into());
    }
    if equation::alone(p) {
        return equation::solve(p, left);
    }
    let found = coefficients(p).and_then(|poly| {
        let candidates = candidates(&poly, left, trace)?;
        let rest = &mut trace.as_mut().unwrap().remaining_degree;
        complete(p, poly, candidates, left, rest)
    });
    // Rational roots alone leave a factor or are out of reach.
    let Err(reason) = found else { return found };
    let found = match p.task {
        _ if reason == EXHAUSTED => return Err(reason),
        Goal::Solutions | Goal::Eigenvalues => equation::solve(p, left),
        Goal::IntegerSolutions if reason != UNRESOLVED => equation::polynomial(p)
            .ok_or_else(|| reason.clone())
            .and_then(|poly| {
                let candidates = equation::rational(&poly, left)?;
                complete(p, poly, candidates, left, &mut 0)
            }),
        _ => return Err(reason),
    };
    found.map_err(|e| if e == EXHAUSTED { e } else { reason })
}

// A projected equation can also supply just one existence witness.
// Only a caller that checks the full factorization may claim exhaustiveness.
pub(super) fn candidates(
    poly: &Poly,
    left: &mut usize,
    trace: &mut Option<RootSearch>,
) -> Result<Vec<Q>> {
    if *left == 0 || !(2..=LIMIT + 1).contains(&poly.len()) {
        return Err(EXHAUSTED.into());
    }
    let mut base = primitive(poly.clone());
    // If a is the primitive leading coefficient, a*x is integral at
    // every rational root. Cauchy's bound gives |a*x| <= a + max |c_i|.
    let a = base.pop().unwrap();
    let radius = &a + base.iter().map(Signed::abs).max().unwrap();
    if radius.bits() > 64 {
        return Err("root lattice limit".into());
    }
    let x = json!([
        "*",
        ["-", "x0", radius.to_string()],
        Q::new(Int::one(), a.clone()).to_string()
    ]);
    let mut h = json!(a.to_string());
    for c in base.iter().rev() {
        h = json!(["+", ["*", h, x], c.to_string()]);
    }
    let score = json!(["-", 0, ["*", h, h]]);
    let index = grid::index(&[radius.magnitude() << 1], &score, None, Some(*left), false)?;
    let states = index.stats["states"];
    *left = left.checked_sub(states).ok_or(EXHAUSTED)?;
    let graph = index.graph.ok_or(EXHAUSTED)?;
    let n = graph
        .count()
        .to_usize()
        .filter(|&n| n < poly.len())
        .ok_or("invalid root count")?;
    *left = left.checked_sub(n).ok_or(EXHAUSTED)?;
    let mut candidates = Vec::with_capacity(n);
    for i in 0..n {
        let u = graph.point(&Nat::from(i))?.remove(0);
        candidates.push(Q::new(Int::from(u) - &radius, a.clone()));
    }
    candidates.sort_unstable();
    *trace = Some(RootSearch {
        scale: a.to_string(),
        radius: radius.to_string(),
        states,
        candidates: n,
        remaining_degree: poly.len() - 1,
    });
    Ok(candidates)
}

// No grid, candidate bound or search transcript is trusted on replay.
pub(super) fn verify(p: &Problem, answer: &Answer, mut left: usize) -> Result<bool> {
    if let Answer::RealRoots { .. } = answer {
        let several = matches!(p.task, Goal::Solutions | Goal::Eigenvalues);
        return Ok(several && p.vars.len() == 1 && equation::solve(p, &mut left)? == *answer);
    }
    if equation::alone(p) {
        return Ok(false);
    }
    if (p.task == Goal::IntegerSolutions) != matches!(answer, Answer::IntegerRoots { .. }) {
        return Ok(false);
    }
    let small = |s: &str| (s.len() <= 64).then(|| s.parse::<Int>().ok()).flatten();
    let candidates: Option<Vec<Q>> = match answer {
        Answer::Roots { roots, .. } | Answer::Eigenvalues { roots } if roots.len() <= LIMIT => {
            roots
                .iter()
                .map(|(r, _)| {
                    if r.len() > 128 {
                        return None;
                    }
                    r.parse().ok()
                })
                .collect()
        }
        Answer::Factors { factors, .. } | Answer::IntegerRoots { factors, .. }
            if factors.len() <= LIMIT =>
        {
            factors
                .iter()
                .map(|f| {
                    let d = small(&f.linear)?;
                    if !d.is_positive() {
                        return None;
                    }
                    Some(Q::new(-small(&f.constant)?, d))
                })
                .collect()
        }
        _ => None,
    };
    let poly = match p.task {
        Goal::IntegerSolutions => equation::polynomial(p),
        _ => coefficients(p).ok(),
    };
    let (Some(poly), Some(candidates)) = (poly, candidates) else {
        return Ok(false);
    };
    if p.task != Goal::IntegerSolutions {
        // Preserve the existing fixed bound for rational product replay.
        left = 2 * LIMIT;
    }
    let mut degree = poly.len() - 1;
    match complete(p, poly, candidates, &mut left, &mut degree) {
        Ok(recovered) => Ok(&recovered == answer),
        Err(e) if e == EXHAUSTED => Err(e),
        Err(_) => Ok(false),
    }
}

// Establish the identity over Int, then let Presburger arithmetic check
// the zero set of each linear factor, including nonintegral exclusions. The
// signs between its real roots show that a remaining factor is not zero.
pub(super) fn integer_proof(
    p: &Problem,
    values: &[String],
    factors: &[LinearFactor],
    rest: bool,
    left: &mut usize,
) -> Result<String> {
    let residual = super::finite::lean(&p.original[0]);
    let (terms, denominator) = &p.rows[0];
    let mut scale = denominator.clone();
    let mut product = format!(
        "({} : Int)",
        terms.last().ok_or("missing leading coefficient")?.1
    );
    let mut lemmas = String::new();
    let mut nonzero = String::new();
    if rest {
        // Dividing by the linear factors keeps the coefficients integral.
        let mut poly = equation::polynomial(p).ok_or("missing polynomial")?;
        for f in factors {
            let small = |s: &str| s.parse::<Int>().map_err(|_| "invalid linear factor");
            let divisor = [small(&f.constant)?, small(&f.linear)?];
            for _ in 0..f.multiplicity {
                poly = divide(&poly, &divisor).ok_or("invalid linear factor")?;
            }
        }
        let own = equation::no_integer(&poly, left)?;
        product = own.0;
        lemmas = own.1;
        nonzero = format!("  have r : {product} ≠ 0 := by\n{}\n", own.2);
    }
    for f in factors {
        let a = f
            .linear
            .parse::<Int>()
            .map_err(|_| "invalid linear factor")?;
        for _ in 0..f.multiplicity {
            if !rest {
                scale *= &a;
            }
            product += &format!(" * ({} * v0 + ({} : Int))", f.linear, f.constant);
        }
    }
    let rhs = if values.is_empty() {
        "False".into()
    } else {
        values
            .iter()
            .map(|r| format!("v0 = ({r} : Int)"))
            .collect::<Vec<_>>()
            .join(" ∨ ")
    };
    let claim = format!("{residual} = 0 ↔ ({rhs})");
    let rules = if values.is_empty() {
        "Int.mul_eq_zero, iff_false"
    } else {
        "Int.mul_eq_zero"
    };
    let end = match (rest, factors.is_empty()) {
        (true, true) => "exact ⟨fun z => absurd z r, False.elim⟩".into(),
        (true, false) => format!("simp only [{rules}, r, false_or] <;> omega"),
        (false, _) => format!("simp only [{rules}]\n  omega"),
    };
    let proof = format!(
        "by
{nonzero}  have h : ({scale} : Int) * {residual} = {product} := by grind
  have hz : ({scale} : Int) * {residual} = 0 ↔ {residual} = 0 := by omega
  rw [← hz, h]
  {end}"
    );
    let theorem = p.theorem(" (v0 : Int)", &claim, &proof);
    Ok(format!(
        "import Std\nset_option maxHeartbeats 4000000\n{lemmas}{theorem}\n#print axioms certified\n"
    ))
}
