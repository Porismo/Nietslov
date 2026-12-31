//! Discover a representation subject to the requested mathematical conclusion.
//! A linear relaxation can exclude solutions or force coordinates. It cannot
//! establish existence. Check every forced point against the original rows.
use crate::{linear, polynomial::Terms, Int, Rational as Q, Result};
use indexmap::IndexSet;
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[path = "goal_assume.rs"]
pub(crate) mod assume;
pub use assume::Assumption;
#[path = "goal_cad.rs"]
mod cad;
pub use cad::CadProof;
#[path = "goal_calculus.rs"]
mod calculus;
#[path = "goal_composition.rs"]
mod composition;
pub use composition::{Composition, Plan as CompositionPlan, Split as CompositionSplit};
#[path = "goal_diophantine.rs"]
mod diophantine;
pub use diophantine::DiophantineProof;
#[path = "goal_factor.rs"]
pub(crate) mod factor;
pub use factor::IrreducibleFactor;
#[path = "goal_finite.rs"]
mod finite;
#[path = "goal_grobner.rs"]
mod grobner;
pub use grobner::{KktProof, RurComponent, RurProof};
#[path = "goal_input.rs"]
mod input;
pub(crate) use input::{fits, lean_formula, parts, polynomial_terms, series, EXPANSION, LIMIT};
#[path = "goal_milp.rs"]
mod milp;
pub use milp::{MilpNode, MilpProof};
#[path = "goal_operator.rs"]
mod identities;
#[path = "goal_parts.rs"]
mod parts;
#[path = "goal_projection.rs"]
mod projection;
#[path = "goal_squares.rs"]
mod squares;
pub(crate) use identities::{coefficients as operator_coefficients, request as operator_request};
pub use projection::{Projection, QuadraticWitness};
pub use squares::{
    AverageTable, Averages, CaseBound, Choose, CrowdSum, Move as SquareMove, SquareBlock, Squares,
    Step as SquareStep,
};
#[path = "goal_resources.rs"]
mod resources;
pub(crate) use resources::GRAIN;
pub use resources::{ResourceUsage, Resources};
#[path = "goal_roots.rs"]
mod roots;
#[path = "goal_rules.rs"]
pub(crate) mod rules;
use rules::may;
pub use rules::{Rule, Rules, RULES};
#[path = "goal_series_closed.rs"]
mod series_closed;
pub use series_closed::{ClosedForm, RecurrenceTerm};
#[path = "goal_sum.rs"]
mod sum;
pub use finite::IndexTrial;
pub use input::{BoundDirection, Factorization, PartialBound, BOUND_SCHEMA};
pub use parts::{FinitePlan, FiniteStep, LinePart};
pub use roots::{LinearFactor, RootSearch};

// The original problem travels with a projection. Admission and the
// expression reader must agree on the envelope for its source text.
pub(crate) fn image_input(text: &str) -> bool {
    text.len() <= 2_097_152 && text.trim_start().starts_with("Image ")
}

/// Read a request without searching.
pub(crate) fn readable(text: &str) -> Result<()> {
    input::parse(text).map(drop)
}

pub const SCHEMA: &str = "nietslov/goal/v1";
pub const DEFAULT_BUDGET: usize = 16_384;
/// Work for a proof that Lean can check, before the methods without one.
const SHORT: usize = 128;
/// Largest representable explicit work request.
pub const MAX_EXTENDED_BUDGET: usize = usize::MAX;
const DEPTH: usize = 2;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Goal {
    Measure,
    Value,
    Polynomial,
    Solutions,
    IntegerSolutions,
    Impossible,
    Determine,
    Observables,
    Minimum,
    Maximum,
    Infimum,
    Supremum,
    Image,
    Count,
    Factor,
    Matrix,
    Eigenvalues,
    Sum,
    Recurrence,
    Derivative,
    Integral,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BoundIdentity {
    Sublevel,
    Critical,
}

/// A real algebraic number. If the ends agree, it is that rational number,
/// written as a fraction. Otherwise it is the only root between them of the
/// integer polynomial, whose coefficients ascend.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(into = "WrittenNumber", try_from = "WrittenNumber")]
pub struct AlgebraicNumber {
    /// The same number in radicals, when a square root suffices.
    pub closed: Option<String>,
    pub polynomial: Vec<String>,
    pub lower: String,
    pub upper: String,
}

#[derive(Serialize, Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum WrittenNumber {
    Fraction(String),
    Root {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        closed: Option<String>,
        polynomial: Vec<String>,
        lower: String,
        upper: String,
    },
}

impl From<AlgebraicNumber> for WrittenNumber {
    fn from(x: AlgebraicNumber) -> Self {
        match x.polynomial.len() {
            2 => Self::Fraction(x.lower),
            _ => Self::Root {
                closed: x.closed,
                polynomial: x.polynomial,
                lower: x.lower,
                upper: x.upper,
            },
        }
    }
}

impl TryFrom<WrittenNumber> for AlgebraicNumber {
    type Error = String;

    fn try_from(x: WrittenNumber) -> Result<Self> {
        Ok(match x {
            WrittenNumber::Fraction(text) => {
                let x: Q = text.parse().map_err(|_| "expected a fraction")?;
                Self {
                    closed: Some(text.clone()),
                    polynomial: vec![(-x.numer()).to_string(), x.denom().to_string()],
                    lower: text.clone(),
                    upper: text,
                }
            }
            WrittenNumber::Root {
                closed,
                polynomial,
                lower,
                upper,
            } => Self {
                closed,
                polynomial,
                lower,
                upper,
            },
        })
    }
}

/// A real solution of an equation in one unknown.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RealRoot {
    pub value: AlgebraicNumber,
    /// How often it is a root, if the equation has no condition beside it and
    /// is a polynomial.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub multiplicity: Option<usize>,
}

/// Coordinate k of point i is the unknown `coordinates[k][i]`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PointTable {
    pub coordinates: Vec<Vec<String>>,
    pub products: Vec<Vec<String>>,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum BoundProof {
    /// Subtract these multiples of the rows. The rest falls apart into pieces
    /// that share no unknown, and each piece is nonnegative.
    Split { weights: Vec<(usize, String)> },
    /// A sum of powers of positive unknowns is convex in their logarithms, so
    /// it is least where its slope is a combination of the slopes of rows.
    Powers(squares::Balance),
    /// Squares and multiples of the rows add up to the objective less its
    /// value.
    Squares(Box<squares::Squares>),
    /// The question is how close a product of two thin tables comes to a given
    /// one. The example keeps every direction whose squared width is above
    /// this number, and none below it.
    Rank { cut: String },
    /// Unknowns of a group can change places, and the degrees are low. Some
    /// best point then has few different values in the group. The replay lists
    /// these cases. One that leaves unknowns open has a bound here.
    Levels {
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        cases: Vec<squares::CaseBound>,
    },
    /// The objective wraps one inner expression, whose best values are
    /// questions of their own. With weights the inner expression is a
    /// determinant, and the question asks for that weighted sum of entries.
    Inner {
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        weights: Vec<Vec<String>>,
        bounds: Vec<Certificate>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Answer {
    PolynomialIdentity {
        value: String,
        coefficients: Vec<String>,
        order: usize,
        weights: Vec<String>,
    },
    Value {
        value: String,
    },
    Polynomial {
        variables: Vec<String>,
        terms: Vec<(Vec<usize>, String)>,
    },
    Unique {
        values: BTreeMap<String, String>,
    },
    /// One admissible point refutes an impossibility claim.
    Witness {
        values: BTreeMap<String, String>,
    },
    /// Each (coefficients, value) is a constant linear observation.
    /// The base point and one displacement per free column witness completeness.
    Observables {
        variables: Vec<String>,
        basis: Vec<(Vec<String>, String)>,
        free_columns: Vec<usize>,
        points: Vec<Vec<String>>,
    },
    Determined {
        value: String,
        example: BTreeMap<String, String>,
    },
    Extremum {
        value: String,
        example: BTreeMap<String, String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        identity: Option<BoundIdentity>,
    },
    /// A proved bound and an exact point that attains it. Points that only
    /// matter through dot products are given by the table of those products.
    Bound {
        value: String,
        example: BTreeMap<String, String>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        points: Vec<PointTable>,
        proof: BoundProof,
    },
    /// A bound attained at a point with an irrational coordinate or value.
    AlgebraicExtremum {
        value: AlgebraicNumber,
        example: BTreeMap<String, AlgebraicNumber>,
    },
    /// An exact greatest lower bound or least upper bound, whether attained or
    /// approached asymptotically or at an open boundary.
    LimitBound {
        value: AlgebraicNumber,
        attained: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        example: Option<BTreeMap<String, AlgebraicNumber>>,
    },
    /// Every element of the declared field except these sorted rationals.
    Cofinite {
        excluded: Vec<String>,
    },
    Image {
        values: Vec<String>,
        examples: Vec<BTreeMap<String, String>>,
    },
    Count {
        count: String,
    },
    Points {
        variables: Vec<String>,
        points: Vec<Vec<u32>>,
    },
    /// Distinct integer solutions. Factors also retain nonintegral roots
    /// so that a verifier can establish completeness without a search. The
    /// coefficients in `rest`, from the constant upwards, belong to a factor
    /// that no integer makes zero.
    IntegerRoots {
        variable: String,
        values: Vec<String>,
        factors: Vec<LinearFactor>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        rest: Option<Vec<String>>,
    },
    Roots {
        variable: String,
        roots: Vec<(String, usize)>,
    },
    /// Every real solution in increasing order.
    RealRoots {
        variable: String,
        roots: Vec<RealRoot>,
    },
    /// Every real solution of a zero-dimensional multivariate polynomial system,
    /// sorted lexicographically.
    RealPoints {
        variables: Vec<String>,
        points: Vec<Vec<AlgebraicNumber>>,
    },
    /// The number times the powers of the factors is the polynomial.
    Factors {
        variables: Vec<String>,
        scalar: String,
        factors: Vec<IrreducibleFactor>,
    },
    Sum {
        start: String,
        upper: String,
        coefficients: Vec<String>,
        below_start: String,
        value: Option<String>,
    },
    /// A hypergeometric sum closed form proved by Gosper telescoping.
    ClosedSum {
        start: String,
        upper: String,
        formula: String,
        closed_form: ClosedForm,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        value: Option<String>,
    },
    /// A C-finite linear recurrence closed form.
    ClosedSequence {
        name: String,
        variable: String,
        terms: Vec<RecurrenceTerm>,
        formula: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        value: Option<String>,
    },
    Derivative {
        variable: String,
        coefficients: Vec<String>,
        at: Option<String>,
        value: Option<String>,
    },
    Antiderivative {
        variable: String,
        coefficients: Vec<String>,
        arbitrary_constant: bool,
    },
    Integral {
        variable: String,
        from: String,
        to: String,
        primitive: Vec<String>,
        value: String,
    },
    Eigenvalues {
        roots: Vec<(String, usize)>,
    },
    Rank {
        rank: usize,
        independent_rows: Vec<usize>,
        weights: Vec<Vec<String>>,
    },
    Inverse {
        entries: Vec<Vec<String>>,
    },
    Singular {
        left_kernel: Vec<String>,
    },
    Nullspace {
        basis: Vec<Vec<String>>,
        free_columns: Vec<usize>,
    },
    Empty,
    All,
}

#[derive(Debug, Clone, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub schema: String,
    pub problem: String,
    pub depth: usize,
    pub answer: Answer,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub projection: Option<Projection>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub composition: Option<Composition>,
    /// Strategy choices recorded during finite discovery for guided native replay.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub finite: Option<FinitePlan>,
    /// What the problem assumes. Replay demands the same list.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assumptions: Vec<Assumption>,
}

#[derive(Debug, Serialize)]
pub struct Trial {
    pub depth: usize,
    pub equations: usize,
    pub coordinates: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub parameters: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub index: Option<IndexTrial>,
}

/// A recovered premise or target, indexed by a half-open UTF-8 byte range
/// in the original problem. The model statements are in dependency order.
#[derive(Clone, Debug, Serialize)]
pub struct Clause {
    pub start: usize,
    pub end: usize,
    pub statements: Vec<String>,
}

/// Two points that satisfy the model and give the asked expression
/// different values. There is no single value to find.
#[derive(Debug, Serialize)]
pub struct Counterexample {
    pub points: [BTreeMap<String, String>; 2],
    pub values: [String; 2],
}

#[derive(Debug, Default, Serialize)]
pub struct Discovery {
    /// A one-sided deduction when the original question remains open.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub partial: Option<PartialBound>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<Counterexample>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub resources: Option<ResourceUsage>,
    /// Structural reductions of a model beyond dense expansion limits.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub factorization: Option<Factorization>,
    pub goal: Option<Goal>,
    /// Equivalent request after lowering a formal object or relation.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub interpretation: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub clauses: Vec<Clause>,
    /// Requested or inferred output unit for a physical measurement.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unit: Option<String>,
    pub work: usize,
    pub trials: Vec<Trial>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub root_search: Option<RootSearch>,
    pub reason: Option<String>,
    pub certificate: Option<Certificate>,
    /// The answer depends on these statements, which are not proved here.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub assumptions: Vec<Assumption>,
    /// Set when nothing satisfies the conditions only with the assumptions.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub warning: Option<String>,
}

impl Discovery {
    fn settle(&mut self, c: Certificate) {
        self.reason = None;
        self.partial = None;
        self.certificate = Some(c);
    }
}

struct Problem {
    real_coordinates: bool,
    // The coordinates that must be rational, as a set of bits.
    rational: u64,
    space: Option<input::Space>,
    periodic: Option<input::Periodic>,
    clauses: Vec<Clause>,
    unit: Option<String>,
    interpretation: Option<String>,
    guards: Vec<input::Guard>,
    checks: Vec<input::Check>,
    task: Goal,
    sum: Option<sum::Range>,
    hyper_sum: Option<Box<series_closed::HyperSum>>,
    recurrence: Option<Box<series_closed::Recurrence>>,
    quantified: Vec<cad::QuantifiedClause>,
    matrix: Option<input::Matrix>,
    calculus: Option<calculus::Operation>,
    finite: Option<finite::Domain>,
    // Cleared residuals on successor coordinates, only for positive counts.
    positive_rows: Option<Box<[input::Expr]>>,
    quotient: Option<Box<input::Quotient>>,
    target: Option<(input::Expr, Terms, Int)>,
    // An extremum of a quotient has this in place of a polynomial target.
    objective: Option<Box<input::Objective>>,
    vars: Vec<String>,
    original: Vec<input::Expr>,
    rows: Vec<(Terms, Int)>,
}

fn rational_root(q: &Q) -> Option<Q> {
    if num_traits::Signed::is_negative(q) {
        return None;
    }
    let s = Q::new(q.numer().sqrt(), q.denom().sqrt());
    (&s * &s == *q).then_some(s)
}

fn coordinate(n: usize, i: usize) -> Vec<usize> {
    let mut m = vec![0; n];
    m[i] = 1;
    m
}

impl Problem {
    fn observation(task: Goal, vars: Vec<String>) -> Self {
        Self {
            task,
            vars,
            real_coordinates: false,
            rational: 0,
            periodic: None,
            space: None,
            clauses: vec![],
            unit: None,
            interpretation: None,
            guards: vec![],
            checks: vec![],
            sum: None,
            hyper_sum: None,
            recurrence: None,
            quantified: vec![],
            matrix: None,
            calculus: None,
            finite: None,
            positive_rows: None,
            quotient: None,
            target: None,
            objective: None,
            original: vec![],
            rows: vec![],
        }
    }

    // Dense rational coordinates shared by finite differences and calculus.
    fn coefficients(&self) -> Result<Vec<Q>> {
        let (terms, den) = &self.rows[0];
        let degree = terms.last().map_or(0, |(m, _)| m[0]);
        if degree > 12 || den.bits() > 1024 || terms.iter().any(|(_, c)| c.bits() > 1024) {
            return Err("polynomial degree or coefficient limit".into());
        }
        let mut a = vec![Q::zero(); degree + 1];
        for (m, c) in terms {
            a[m[0]] = Q::new(c.clone(), den.clone());
        }
        Ok(a)
    }

    fn affine(&self) -> bool {
        self.rows
            .iter()
            .all(|(row, _)| row.iter().all(|(m, _)| m.iter().sum::<usize>() <= 1))
    }

    fn normalized(&self) -> Answer {
        let (terms, den) = &self.rows[0];
        let exact = |c: &Int| Q::new(c.clone(), den.clone()).to_string();
        if self.vars.is_empty() {
            return Answer::Value {
                value: terms.first().map_or_else(|| "0".into(), |(_, c)| exact(c)),
            };
        }
        Answer::Polynomial {
            variables: self.vars.clone(),
            terms: terms.iter().map(|(m, c)| (m.clone(), exact(c))).collect(),
        }
    }

    fn evaluate_terms(terms: &Terms, point: &[Q]) -> Q {
        terms
            .iter()
            .map(|(m, c)| {
                m.iter()
                    .zip(point)
                    .filter(|(d, _)| **d != 0)
                    .fold(Q::from_integer(c.clone()), |v, (&d, q)| v * q.pow(d as i32))
            })
            .sum()
    }

    // Whether the values are exactly one admissible point.
    fn witnessed(&self, values: &BTreeMap<String, String>, left: &mut usize) -> Result<bool> {
        let read = |key: &String| values.get(key)?.parse::<Q>().ok();
        let point = self.vars.iter().map(read).collect::<Option<Vec<_>>>();
        let point = point.filter(|p| p.len() == values.len() && self.satisfies(p));
        point.map_or(Ok(false), |p| self.admissible(&p, left))
    }

    fn satisfies(&self, point: &[Q]) -> bool {
        self.rows
            .iter()
            .all(|(ts, _)| Self::evaluate_terms(ts, point).is_zero())
    }

    // Multiply zero equations by all monomials up to a small total degree.
    // Order original coordinates first and the unit last. Each monomial
    // occurring anywhere in a round is represented by a single column.
    fn trial(
        &self,
        depth: usize,
        remaining: &mut usize,
        trials: &mut Vec<Trial>,
    ) -> Result<Option<Answer>> {
        let n = self.vars.len();
        let zero = vec![0; n];
        let mut shifts = vec![zero.clone()];
        if depth >= 1 {
            shifts.extend((0..n).map(|i| coordinate(n, i)));
        }
        if depth >= 2 {
            for i in 0..n {
                for j in i..n {
                    let mut m = coordinate(n, i);
                    m[j] += 1;
                    shifts.push(m);
                }
            }
        }
        let mut columns: IndexSet<Vec<usize>> = (0..n).map(|i| coordinate(n, i)).collect();
        // A polynomial observation of an affine space needs no columns for
        // products. Work directly in a basis of its free parameters.
        let parametric = depth == 0
            && self.target.as_ref().is_some_and(|(_, terms, _)| {
                terms.iter().any(|(m, _)| m.iter().sum::<usize>() > 1)
            })
            && self.affine();
        if let Some((_, target, _)) = self.target.as_ref().filter(|_| !parametric) {
            columns.extend(
                target
                    .iter()
                    .filter(|(m, _)| m != &zero)
                    .map(|(m, _)| m.clone()),
            );
            if columns.len() > 128 {
                return Err("coordinate limit".into());
            }
        }
        let mut sparse = vec![];
        for shift in shifts {
            for (terms, _) in &self.rows {
                if terms.is_empty() {
                    continue;
                }
                let mut row = vec![];
                for (powers, c) in terms {
                    let m: Vec<_> = powers.iter().zip(&shift).map(|(a, b)| a + b).collect();
                    let index = if m == zero {
                        None
                    } else {
                        Some(columns.insert_full(m).0)
                    };
                    row.push((index, c));
                    if columns.len() > 128 {
                        return Err("coordinate limit".into());
                    }
                }
                sparse.push(row);
            }
        }
        let width = columns.len() + 1;
        let cost = (width * sparse.len()).max(1);
        *remaining = remaining.checked_sub(cost).ok_or("budget exhausted")?;
        trials.push(Trial {
            depth,
            equations: sparse.len(),
            coordinates: width,
            parameters: None,
            index: None,
        });
        if sparse.is_empty() && self.target.is_none() && self.task != Goal::Impossible {
            return Ok(Some(Answer::All));
        }
        let mut rows = vec![vec![Q::zero(); width]; sparse.len()];
        if rows.is_empty() {
            rows.push(vec![Q::zero(); width]);
        }
        for (out, terms) in rows.iter_mut().zip(sparse) {
            for (j, c) in terms {
                out[j.unwrap_or(width - 1)] = Q::from_integer(c.clone());
            }
        }
        let kernel = linear::nullspace(&rows)?;
        // A genuine solution gives a kernel vector whose last entry is
        // one. If that entry cannot vary, the equations are inconsistent.
        if kernel.free.last() != Some(&(width - 1)) {
            if self.target.is_some() {
                return Err("inconsistent conditions".into());
            }
            return Ok(Some(Answer::Empty));
        }
        let (origin, directions) = kernel.basis.split_last().unwrap();
        let assignment = |point: &[Q]| {
            self.vars
                .iter()
                .cloned()
                .zip(point.iter().map(ToString::to_string))
                .collect()
        };
        if self.task == Goal::Impossible {
            // A free lifted monomial need not move any original coordinate.
            // Only a forced point can prove emptiness by failing a guard.
            let fixed = directions.iter().all(|d| d[..n].iter().all(Zero::is_zero));
            if self.satisfies(&origin[..n]) && self.admissible(&origin[..n], remaining)? {
                return Ok(Some(Answer::Witness {
                    values: assignment(origin),
                }));
            }
            if fixed {
                return Ok(Some(Answer::Empty));
            }
            if depth == 0 {
                if let Some(point) = projection::model_point(self, remaining)? {
                    return Ok(Some(Answer::Witness {
                        values: assignment(&point),
                    }));
                }
            }
            return Ok(None);
        }
        // A requested quantity can be forced even when every input varies.
        if let Some((expr, target, den)) = &self.target {
            if !self.satisfies(&origin[..n]) {
                return Ok(None);
            }
            let admitted = self.admissible(&origin[..n], remaining)?;
            if !admitted && (depth != 0 || directions.is_empty() || !self.affine()) {
                return Ok(None);
            }
            let value = if parametric {
                *remaining = remaining.checked_sub(1).ok_or("budget exhausted")?;
                let Ok(answer) = expr.on_space(&origin[..n], directions) else {
                    return Ok(None);
                };
                trials.last_mut().unwrap().parameters = Some(directions.len());
                let Some(v) = answer else { return Ok(None) };
                v
            } else {
                let mut query = vec![Q::zero(); width];
                for (m, c) in target {
                    query[columns.get_index_of(m).unwrap_or(width - 1)] =
                        Q::new(c.clone(), den.clone());
                }
                if directions
                    .iter()
                    .any(|d| !linear::project(&query, d).is_zero())
                {
                    return Ok(None);
                }
                linear::project(&query, origin)
            };
            // Constancy is independent of which point witnesses existence.
            // Reuse the same free coordinates only if the origin was illegal.
            let example = if admitted {
                assignment(origin)
            } else {
                let Some(point) = self.feasible_point(origin, directions, remaining)? else {
                    return Ok(None);
                };
                assignment(&point)
            };
            return Ok(Some(Answer::Determined {
                value: value.to_string(),
                example,
            }));
        }
        if directions
            .iter()
            .any(|d| d[..n].iter().any(|q| !q.is_zero()))
        {
            return Ok(None);
        }
        if !self.satisfies(&origin[..n]) {
            // No assignment can have both the forced values and the original products.
            return Ok(Some(Answer::Empty));
        }
        Ok(Some(Answer::Unique {
            values: assignment(origin),
        }))
    }

    fn replay_budget(&self) -> usize {
        if self.task == Goal::Factor {
            return squares::REPLAY;
        }
        self.space
            .as_ref()
            .map_or(DEFAULT_BUDGET, input::Space::replay_budget)
    }

    fn at(
        &self,
        depth: usize,
        left: &mut usize,
        trace: &mut Vec<Trial>,
        usage: &mut ResourceUsage,
    ) -> Result<Option<Answer>> {
        if let Some(domain) = self.finite {
            if depth != 0 {
                return Ok(None);
            }
            let answer = finite::solve(self, domain, left, trace, usage);
            // Squares and factors can bound what the signs alone cannot.
            if self.task == Goal::Count && matches!(&answer, Err(e) if e == finite::NO_BOUND) {
                return self.count(left).map(Some);
            }
            return answer.map(Some);
        }
        if self.space.is_none()
            && matches!(
                self.task,
                Goal::Solutions | Goal::Determine | Goal::Impossible
            )
        {
            return self.trial(depth, left, trace);
        }
        if depth != 0 {
            return Ok(None);
        }
        if let Some(periodic) = &self.periodic {
            return periodic.solve(left, trace).map(Some);
        }
        if let Some(space) = &self.space {
            return space.solve(self, left, trace, usage).map(Some);
        }
        if matches!(
            self.task,
            Goal::Minimum | Goal::Maximum | Goal::Infimum | Goal::Supremum
        ) {
            let found = if may(Rule::TurningPoint) {
                self.turning_point(left)?
            } else {
                None
            };
            return Ok(Some(found.ok_or("no certified attainable bound")?));
        }
        if self.task == Goal::Count {
            return self.count(left).map(Some);
        }
        if let Some(matrix) = &self.matrix {
            return matrix.discover(left, trace).map(Some);
        }
        if let Some(op) = &self.calculus {
            return op.discover(self, left, trace).map(Some);
        }
        if let Some(range) = &self.sum {
            return range.discover(self, left, trace).map(Some);
        }
        *left = left.checked_sub(1).ok_or("budget exhausted")?;
        Ok(Some(self.normalized()))
    }
}

/// A strict expression language. The caller supplies neither an encoding nor
/// an intermediate equation. Work counts matrix entries, index states,
/// addressed points, division attempts, or one normalization.
pub fn discover(problem: &str, budget: usize) -> Discovery {
    assumed(problem, budget, |text, work| {
        automatic(text, &mut ResourceUsage::new(Resources::with_work(work)))
    })
}

pub fn discover_with_resources(problem: &str, limits: Resources) -> Discovery {
    assumed(problem, limits.work, |text, work| {
        let mut usage = ResourceUsage::new(Resources { work, ..limits });
        let (mut result, rules) = rules::search(limits.without, || automatic(text, &mut usage));
        usage.rules = rules;
        result.resources = Some(usage);
        result
    })
}

const ONLY_ASSUMED: &str = "nothing satisfies the conditions together with the assumptions";

// Search with each assumption as an ordinary condition, then give the
// question back its own text and list what it assumed. An empty answer is
// sought once more without the assumptions, to say if they caused it.
fn assumed(problem: &str, budget: usize, run: impl Fn(&str, usize) -> Discovery) -> Discovery {
    let (plain, list) = match assume::split(problem) {
        Ok(split) => split,
        Err(e) => {
            return Discovery {
                reason: Some(e),
                ..Discovery::default()
            }
        }
    };
    if list.is_empty() {
        return run(problem, budget);
    }
    let mut result = run(&plain, budget);
    if let Some(c) = &mut result.certificate {
        c.problem = problem.into();
        c.assumptions = list.clone();
        if c.answer.is_empty() {
            let alone = (result.work < budget)
                .then(|| run(&assume::without(problem), budget - result.work));
            result.work += alone.as_ref().map_or(0, |d| d.work);
            if !alone
                .and_then(|d| d.certificate)
                .is_some_and(|c| c.answer.is_empty())
            {
                result.warning = Some(ONLY_ASSUMED.into());
            }
        }
    }
    if let Some(b) = &mut result.partial {
        b.problem = problem.into();
    }
    result.assumptions = list;
    result
}

/// Check a best value by its own proof.
fn check_bound(problem: &str, answer: &Answer, left: &mut usize) -> Result<Problem> {
    let Answer::Bound {
        value,
        example,
        points,
        proof,
    } = answer
    else {
        return Err("missing bound".into());
    };
    let inner = matches!(proof, BoundProof::Inner { .. });
    match proof {
        BoundProof::Squares(proof) => {
            let proof = std::slice::from_ref(&**proof);
            return squares::check(problem, value, example, points, proof, left);
        }
        BoundProof::Rank { cut } if points.is_empty() => {
            return squares::check_fit(problem, value, example, cut, left);
        }
        BoundProof::Levels { cases } if points.is_empty() => {
            return squares::check_levels(problem, value, example, cases, left);
        }
        BoundProof::Powers(balance) if points.is_empty() => {
            return squares::check_powers(problem, value, example, balance, left);
        }
        BoundProof::Rank { .. } | BoundProof::Levels { .. } | BoundProof::Powers(_) => {
            return Err("invalid bound".into())
        }
        BoundProof::Split { .. } | BoundProof::Inner { .. } => {}
    }
    let p = if inner {
        input::algebra(problem.trim())?
    } else {
        input::factored_model(problem.trim())?
    };
    let Some(input::Space::Factored(g)) = &p.space else {
        return Err("invalid bound".into());
    };
    if inner {
        g.check_inner(&p, problem, answer, left)?;
    } else {
        squares::metered(left, |left| g.check_multipliers(&p, answer, left))?;
    }
    Ok(p)
}

fn automatic(problem: &str, usage: &mut ResourceUsage) -> Discovery {
    let mut result = rounds(problem, usage);
    // Two points can show that the rows leave the asked value open.
    let left = usage.limits.work.saturating_sub(result.work);
    if result.certificate.is_none() && result.goal == Some(Goal::Determine) && left > 0 {
        if let Ok(p) = input::parse(problem) {
            let mut own = left;
            result.counterexample = projection::apart(&p, &mut own);
            result.work += left - own;
        }
    }
    result
}

fn rounds(problem: &str, usage: &mut ResourceUsage) -> Discovery {
    if let Some(result) = identities::discover(problem, usage.limits.work) {
        return result;
    }
    let budget = usage.limits.work;
    if let Some(goal) = squares::points::goal(problem) {
        let mut left = budget;
        let mut partial = None;
        let found = squares::discover(problem, &mut partial, &mut left);
        let missing = || "no certified attainable bound".to_string();
        let certificate = found.and_then(|c| c.ok_or_else(missing));
        return Discovery {
            goal: Some(goal),
            work: budget - left,
            reason: certificate.as_ref().err().cloned(),
            certificate: certificate.ok(),
            partial,
            ..Discovery::default()
        };
    }
    let mut left = budget;
    let inner = budget > 0 && input::inner::reads(problem);
    let (real, balanced) = match budget {
        0 => (None, None),
        _ => squares::reads(problem, &mut left),
    };
    let mut spent = budget - left;
    if let Some(c) = balanced {
        let mut result = Discovery {
            goal: input::algebra(problem.trim()).ok().map(|p| p.task),
            work: spent,
            ..Discovery::default()
        };
        result.settle(c);
        return result;
    }
    if real != Some(true) && !inner {
        usage.limits.work = left;
        let mut result = if real.is_some() {
            relaxed(problem, usage)
        } else {
            other_methods(problem, usage)
        };
        result.work += spent;
        usage.limits.work = budget;
        return result;
    }
    // A method that fails uses up its share. Growing rounds let a large
    // budget find what a small one does, and about as soon.
    let (mut round, mut last, mut partial) = (DEFAULT_BUDGET, 0, None);
    loop {
        left = budget - spent;
        let share = if left / 2 < round { left } else { round };
        usage.limits.work = share;
        let mut result = polynomial(problem, inner, usage);
        usage.limits.work = budget;
        spent += result.work;
        // The same work again means that nothing was cut short.
        let settled = share == left || result.work == last;
        last = result.work;
        result.work = spent;
        if result.certificate.is_some() {
            return result;
        }
        result.partial = result.partial.or(partial);
        if settled {
            return result;
        }
        partial = result.partial;
        round = round.saturating_mul(8);
    }
}

/// A question about whole numbers or fractions. A bound for all real numbers
/// holds for them too, but only a list may reach the best value. Both first
/// have a fixed share, so the work that they report finds the same answer again.
fn relaxed(problem: &str, usage: &mut ResourceUsage) -> Discovery {
    let budget = usage.limits.work;
    let quarter = DEFAULT_BUDGET / 4;
    let (mut spent, mut partial) = (0, None);
    let mut result = Discovery::default();
    let mut tried_milp = false;
    for share in [2 * quarter, budget] {
        let own = share.min(budget - spent);
        usage.limits.work = own;
        result = other_methods(problem, usage);
        spent += result.work;
        if result.certificate.is_some() {
            break;
        }
        // Nothing is left to list if the others did not use up their share.
        let done = result.work < own;
        let share = (budget - spent).min(if done { budget } else { quarter });
        let mut left = share;
        let found = squares::discover(problem, &mut partial, &mut left);
        spent += share - left;
        if let Ok(Some(c)) = found {
            result.settle(c);
            break;
        }
        // Before a second enumeration round consumes the rest of the budget,
        // try exact MILP for unbounded linear integer/mixed programs.
        if !tried_milp && budget > spent {
            tried_milp = true;
            let mut deferred = input::Deferred::default();
            if let Ok(p) = input::prepare(problem, &mut deferred) {
                let mut left = budget - spent;
                if let Ok(Some((answer, proof))) = milp::solve(&p, &mut left) {
                    result.settle(Certificate {
                        schema: SCHEMA.into(),
                        problem: problem.into(),
                        depth: 0,
                        answer,
                        projection: proof,
                        composition: None,
                        finite: None,
                        assumptions: vec![],
                    });
                    spent = budget - left;
                    break;
                }
                spent = budget - left;
            }
        }
        if done {
            break;
        }
    }
    let upgrade_sublevel = result.certificate.as_ref().is_some_and(|c| {
        matches!(
            c.answer,
            Answer::Extremum {
                identity: Some(BoundIdentity::Sublevel),
                ..
            }
        )
    });
    if (result.certificate.is_none() || upgrade_sublevel) && !tried_milp && budget > spent {
        let mut deferred = input::Deferred::default();
        if let Ok(p) = input::prepare(problem, &mut deferred) {
            let mut left = budget - spent;
            if let Ok(Some((answer, proof))) = milp::solve(&p, &mut left) {
                result.settle(Certificate {
                    schema: SCHEMA.into(),
                    problem: problem.into(),
                    depth: 0,
                    answer,
                    projection: proof,
                    composition: None,
                    finite: None,
                    assumptions: vec![],
                });
            }
            spent = budget - left;
        }
    }
    if result.certificate.is_none() {
        result.partial = result.partial.or(partial);
        if spent == budget {
            result.reason = Some(squares::SPENT.into());
        }
    }
    result.work = spent;
    usage.limits.work = budget;
    result
}

/// One round for a question about real polynomials.
fn polynomial(problem: &str, inner: bool, usage: &mut ResourceUsage) -> Discovery {
    let budget = usage.limits.work;
    // Sums of squares are the strongest method here and the slowest one. The
    // others go first, with a share that does not depend on a small budget, so
    // the work that they report finds the same answer again.
    let first = budget.min((DEFAULT_BUDGET - DEFAULT_BUDGET / 4).max(budget / 4));
    usage.limits.work = first;
    let mut result = other_methods(problem, usage);
    // A turning point with a rational value may have a plainer proof, one
    // that Lean can check.
    let plain = |c: &Certificate| match &c.answer {
        Answer::AlgebraicExtremum { value, .. } => value.polynomial.len() != 2,
        Answer::Extremum {
            identity: Some(BoundIdentity::Critical),
            ..
        } => c.lean_source().is_ok(),
        _ => true,
    };
    if !result.certificate.as_ref().is_some_and(plain) {
        let share = budget - result.work;
        let mut left = share;
        let mut partial = None;
        let found = real(problem, inner, &mut partial, &mut left);
        result.work += share - left;
        let short = found.as_ref().is_err_and(|e| e == squares::SPENT);
        if let Ok(Some(c)) = found {
            result.settle(c);
        } else if result.certificate.is_none() && budget - result.work > first {
            usage.limits.work = budget - result.work;
            let spent = result.work;
            result = other_methods(problem, usage);
            result.work += spent;
        }
        // Splitting only had a share of the others. It gets what they leave.
        if result.certificate.is_none() && budget - result.work > first {
            let mut left = budget - result.work;
            if let Some(c) = split(problem, &mut left) {
                result.settle(c);
            }
            result.work = budget - left;
        }
        // Smooth compact equality-constrained multivariate extrema that SOS did
        // not close may still be solved exactly by KKT + Gröbner RUR.
        if result.certificate.is_none() && budget > result.work {
            let mut deferred = input::Deferred::default();
            if let Ok(p) = input::prepare(problem, &mut deferred) {
                let mut left = budget - result.work;
                if let Ok(Some((answer, proof))) = grobner::kkt_extremum(&p, &mut left) {
                    result.settle(Certificate {
                        schema: SCHEMA.into(),
                        problem: problem.into(),
                        depth: 0,
                        answer,
                        projection: Some(proof),
                        composition: None,
                        finite: None,
                        assumptions: vec![],
                    });
                }
                result.work = budget - left;
            }
        }
        if result.certificate.is_none() {
            result.partial = result.partial.or(partial);
            // A method that lacks work uses up all that it has.
            if short || result.work == budget {
                result.reason = Some(squares::SPENT.into());
            }
        }
    }
    usage.limits.work = budget;
    result
}

/// The strong methods for real unknowns. A question about one inner expression
/// is asked about that expression first.
fn real(
    problem: &str,
    inner: bool,
    partial: &mut Option<PartialBound>,
    left: &mut usize,
) -> Result<Option<Certificate>> {
    if inner && may(Rule::Inner) {
        let all = squares::share(*left, 2);
        let mut own = all;
        let found = input::inner::discover(problem, &mut own);
        let spent = all - own;
        *left -= spent;
        if let Ok(Some(c)) = found {
            // Lean checks a direct proof, but not this one.
            if !squares::small(problem) {
                return Ok(Some(c));
            }
            let share = (4 * spent).min(*left);
            let mut own = share;
            let plain = squares::plain(problem, &mut own);
            *left -= share - own;
            return Ok(Some(plain.ok().flatten().unwrap_or(c)));
        }
    }
    squares::discover(problem, partial, left)
}

fn split(problem: &str, left: &mut usize) -> Option<Certificate> {
    let p = input::factored_model(problem.trim()).ok()?;
    let Some(input::Space::Factored(g)) = &p.space else {
        return None;
    };
    Some(Certificate::direct(
        problem,
        squares::metered(left, |left| g.multipliers(&p, None, left)).ok()??,
    ))
}

fn other_methods(problem: &str, usage: &mut ResourceUsage) -> Discovery {
    let mut result = search_all(problem, usage);
    if !matches!(result.goal, Some(Goal::Minimum | Goal::Maximum)) {
        return result;
    }
    // Keep existing dense proofs. An unresolved small model may have
    // lost its pair structure when the polynomial reader expanded it.
    if result.certificate.is_none()
        && result.factorization.is_none()
        && result.work < usage.limits.work
        && problem.trim_start().starts_with("Model ")
    {
        if let Ok(p) = input::factored_model(problem.trim()) {
            if p.space.is_some() {
                let mut next =
                    direct_search(problem, &mut Ok(p), usage.limits.work - result.work, usage);
                next.work += result.work;
                result.trials.append(&mut next.trials);
                if next.certificate.is_some() {
                    next.trials = result.trials;
                    return next;
                }
                result.work = next.work;
            }
        }
    }
    result
}

fn search_all(problem: &str, usage: &mut ResourceUsage) -> Discovery {
    let budget = usage.limits.work;
    let mut deferred = input::Deferred::default();
    let (mut parsed, reading) = prepare_observation(problem, &mut deferred);
    let mut result = search(problem, &mut parsed, reading, deferred, usage);
    // A dense relaxation can miss a bounded integer search. Keep the work
    // from both attempts.
    if result.certificate.is_none()
        && result.work < budget
        && problem.trim_start().starts_with("Model ")
    {
        // Whole numbers can be searched in both directions.
        let whole = |p: &&Problem| p.natural_domain() || !p.real_coordinates;
        let alternative = (parsed.as_ref().ok())
            .filter(|p| p.space.is_none() && p.objective.is_none())
            .filter(|p| p.task == Goal::Minimum || p.task == Goal::Maximum && whole(p))
            .and_then(|_| input::sublevel(problem).ok());
        if let Some(p) = alternative.filter(|_| may(Rule::Sublevel)) {
            let minimum = p.task == Goal::Minimum
                || matches!(&p.space, Some(input::Space::Factored(g)) if g.closed(p.task));
            let mut next = direct_search(problem, &mut Ok(p), budget - result.work, usage);
            next.work += result.work;
            result.trials.append(&mut next.trials);
            if minimum {
                next.trials = result.trials;
                return next;
            }
            result.work = next.work;
        }
    }
    result
}

fn search(
    problem: &str,
    parsed: &mut Result<Problem>,
    reading: Option<std::borrow::Cow<'_, str>>,
    deferred: input::Deferred,
    usage: &mut ResourceUsage,
) -> Discovery {
    let budget = usage.limits.work;
    let Some(reading) = reading else {
        return direct_search(problem, parsed, budget, usage);
    };
    if parsed.as_ref().is_ok_and(Problem::guarded_image) {
        return direct_search(problem, parsed, budget, usage);
    }
    // Reserve room for component projections on larger polynomial systems.
    // The integer index and single-equation searches retain the full budget.
    let wide = parsed.as_ref().is_ok_and(|p| {
        p.finite.is_none()
            && p.checks.is_empty()
            && match p.task {
                Goal::Image => p.original.len() >= 2,
                Goal::Determine => p.original.len() >= 3 && !p.affine(),
                _ => false,
            }
    });
    let first = if wide {
        budget.min(3 * (budget.max(DEFAULT_BUDGET) / 16))
    } else {
        budget
    };
    let mut result = direct_search(problem, parsed, first, usage);
    if result.certificate.is_some() || budget == 0 && result.goal.is_some() {
        return result;
    }
    let Ok(observation) = composition::read(&reading) else {
        return result;
    };
    result.goal = Some(observation.task);
    if let std::borrow::Cow::Owned(text) = reading {
        if result.interpretation.is_none() {
            result.interpretation = Some(text);
            result.clauses = deferred.clauses;
        }
    }
    if budget == 0 {
        result.reason = Some("budget exhausted".into());
        return result;
    }
    let spent = if result.reason.as_deref() == Some("budget exhausted") {
        first
    } else {
        result.work
    };
    let mut left = budget - spent;
    if left == 0 || !may(Rule::Composition) {
        return result;
    }
    match composition::discover(observation, &mut left) {
        Ok((answer, proof)) => {
            result.reason = None;
            result.certificate = Some(Certificate {
                schema: SCHEMA.into(),
                assumptions: vec![],
                problem: problem.into(),
                depth: 0,
                answer,
                projection: None,
                composition: Some(proof),
                finite: None,
            });
        }
        Err(reason) if left < budget - spent => result.reason = Some(reason),
        Err(_) => (),
    }
    result.work = budget - left;
    result
}

/// Run the original solver without searching for intermediate observations.
pub fn discover_direct(problem: &str, budget: usize) -> Discovery {
    assumed(problem, budget, |text, work| {
        let mut usage = ResourceUsage::new(Resources::with_work(work));
        if let Some(result) = identities::discover(text, work) {
            return result;
        }
        direct_search(text, &mut input::parse(text), work, &mut usage)
    })
}

pub fn discover_direct_with_resources(problem: &str, limits: Resources) -> Discovery {
    assumed(problem, limits.work, |text, work| {
        let mut usage = ResourceUsage::new(Resources { work, ..limits });
        let (mut result, rules) = rules::search(limits.without, || {
            identities::discover(text, work)
                .unwrap_or_else(|| direct_search(text, &mut input::parse(text), work, &mut usage))
        });
        usage.rules = rules;
        result.resources = Some(usage);
        result
    })
}

fn supports_finite_plan(space: Option<&input::Space>) -> bool {
    match space {
        Some(input::Space::Axes(_)) => true,
        Some(input::Space::Factored(g)) => g.finite_axes() && !g.is_long() && !g.has_weights(),
        _ => false,
    }
}

fn direct_search(
    problem: &str,
    parsed: &mut Result<Problem>,
    initial: usize,
    usage: &mut ResourceUsage,
) -> Discovery {
    let mut result = Discovery::default();
    usage.proved = None;
    let p = match parsed {
        Ok(p) => p,
        Err(e) => {
            result.reason = Some(std::mem::take(e));
            return result;
        }
    };
    result.goal = Some(p.task);
    if let Some(input::Space::Factored(g)) = &p.space {
        result.factorization = Some(g.summary());
    }
    result.interpretation = p.interpretation.take();
    result.unit = p.unit.take();
    result.clauses = std::mem::take(&mut p.clauses);
    let mut left = initial;
    if let Some(hs) = &p.hyper_sum {
        let attempt = hs.discover(&mut left);
        result.work = initial - left;
        match attempt {
            Ok(answer) => {
                result.certificate = Some(Certificate {
                    schema: SCHEMA.into(),
                    assumptions: vec![],
                    composition: None,
                    projection: None,
                    finite: None,
                    problem: problem.into(),
                    depth: 0,
                    answer,
                });
            }
            Err(reason) => result.reason = Some(reason),
        }
        return result;
    }
    if let Some(rec) = &p.recurrence {
        let attempt = rec.discover(&mut left);
        result.work = initial - left;
        match attempt {
            Ok(answer) => {
                result.certificate = Some(Certificate {
                    schema: SCHEMA.into(),
                    assumptions: vec![],
                    composition: None,
                    projection: None,
                    finite: None,
                    problem: problem.into(),
                    depth: 0,
                    answer,
                });
            }
            Err(reason) => result.reason = Some(reason),
        }
        return result;
    }
    if !p.quantified.is_empty() {
        let attempt = cad::solve(p, &mut left);
        result.work = initial - left;
        match attempt {
            Ok(Some((answer, proof))) => {
                result.certificate = Some(Certificate {
                    schema: SCHEMA.into(),
                    assumptions: vec![],
                    composition: None,
                    projection: Some(proof),
                    finite: None,
                    problem: problem.into(),
                    depth: 0,
                    answer,
                });
            }
            Ok(None) => result.reason = Some("quantified real problem unresolved".into()),
            Err(reason) => result.reason = Some(reason),
        }
        return result;
    }
    if matches!(p.task, Goal::Observables | Goal::Factor) || roots::applies(p) {
        let attempt = match p.task {
            Goal::Observables => p
                .observables(&mut left, &mut result.trials, false)
                .map(|(answer, _)| answer),
            Goal::Factor => factor::discover(p, &mut left),
            _ => roots::discover(p, &mut left, &mut result.root_search),
        };
        result.work = initial - left;
        match attempt {
            Ok(answer) => {
                result.certificate = Some(Certificate {
                    schema: SCHEMA.into(),
                    assumptions: vec![],
                    composition: (p.task == Goal::Observables).then_some(Composition {
                        plan: CompositionPlan::Observables,
                        steps: vec![],
                    }),
                    projection: None,
                    finite: None,
                    problem: problem.into(),
                    depth: 0,
                    answer,
                })
            }
            Err(reason) => result.reason = Some(reason),
        }
        return result;
    }
    // Lean checks sums of squares, but no other proof about real numbers in
    // this form. So a short search for one comes first. No other method is
    // better at a linear program, so that search gets all the work it takes.
    if let Some(input::Space::Factored(g)) = p.space.as_ref() {
        let mut found = Ok(None);
        if !g.finite_axes() {
            if g.linear() {
                found = squares::program(problem, &mut left);
            }
            if !matches!(found, Ok(Some(_))) {
                let share = SHORT.min(left);
                let mut own = share;
                found = squares::plain(problem, &mut own);
                left -= share - own;
            }
        }
        result.work = initial - left;
        if let Ok(Some(c)) = found {
            result.certificate = Some(c);
            return result;
        }
    }
    // A nonlinear observation may have a finite image even when no
    // hidden coordinate is fixed. Keep the unlifted fast path, then
    // eliminate for the observation before any dense expansion.
    let project = p.quotient.is_some()
        || p.task == Goal::Image
        || (p.task == Goal::Determine
            && p.finite.is_none()
            && (!p.guards.is_empty() || !p.affine()));
    let rounds = if p.quotient.is_some() || p.task == Goal::Image {
        0
    } else if project {
        1
    } else {
        DEPTH + 1
    };
    for depth in 0..rounds {
        let record_finite = depth == 0 && supports_finite_plan(p.space.as_ref());
        if record_finite {
            usage.record = Some(vec![]);
        }
        let attempt = p.at(depth, &mut left, &mut result.trials, usage);
        let recorded = usage.record.take();
        result.work = initial - left;
        match attempt {
            Ok(Some(answer)) => {
                let finite = recorded
                    .filter(|steps| !steps.is_empty())
                    .map(|steps| FinitePlan { steps });
                result.certificate = Some(Certificate {
                    schema: SCHEMA.to_string(),
                    composition: None,
                    assumptions: vec![],
                    projection: None,
                    finite,
                    problem: problem.to_string(),
                    depth,
                    answer,
                });
                return result;
            }
            Err(e) if (project || p.task == Goal::Impossible) && e == "coordinate limit" => {
                result.reason = Some(e);
                break;
            }
            Err(e) => {
                result.reason = Some(e);
                let proved = usage.proved.take().filter(|_| p.space.is_some());
                result.partial = proved.map(|b| PartialBound::new(problem, b));
                return result;
            }
            Ok(None) => {}
        }
        // Multiplying a consistent underdetermined affine system cannot
        // remove any of its actual solutions.
        if result.trials.last().is_some_and(|t| t.parameters.is_some())
            || (p.target.is_none() && p.affine())
        {
            break;
        }
    }

    if project {
        // A factor that is nonzero on the domain can be cancelled before
        // projection.
        let reduced = p.rows.len() >= 2
            && p.guards.iter().any(|g| g.cancellable().is_some())
            && !p.affine()
            && may(Rule::Relations);
        if let Some(Ok((answer, _))) =
            reduced.then(|| projection::relations::reduce(p, &mut left, false))
        {
            result.work = initial - left;
            result.certificate = Some(Certificate {
                schema: SCHEMA.into(),
                assumptions: vec![],
                problem: problem.into(),
                depth: 0,
                answer,
                projection: None,
                composition: Some(Composition {
                    plan: CompositionPlan::Relations,
                    steps: vec![],
                }),
                finite: None,
            });
            return result;
        }
        // Preserve the work budget of every existing projection. Give lex
        // elimination a fixed share first so grevlex Gröbner can close
        // nonlinear systems where lex blows up; if grevlex also leaves it
        // open, retry lex with the remainder.
        let lex_share =
            if p.vars.len() >= 2 && p.guards.is_empty() && p.quotient.is_none() && !p.affine() {
                left.min(left.max(DEFAULT_BUDGET) / 2)
            } else {
                left
            };
        let mut lex_left = lex_share;
        let lex = projection::discover(p, &mut lex_left);
        left -= lex_share - lex_left;
        let projected = match lex {
            Ok((answer, proof)) => Ok((answer, Some(proof))),
            Err(reason) if reason != "budget exhausted" || left > 0 => {
                let grobner_res = if reason != "budget exhausted" || lex_share < initial {
                    grobner::project(p, &mut left)
                } else {
                    Ok(None)
                };
                match grobner_res {
                    Ok(Some((answer, proof))) => Ok((answer, Some(proof))),
                    Err(e) => Err(e),
                    Ok(None) if reason == "budget exhausted" && left > 0 => {
                        projection::discover(p, &mut left).map(|(a, pr)| (a, Some(pr)))
                    }
                    Ok(None) if reason != "budget exhausted" && p.natural_domain() => {
                        finite::solve(
                            p,
                            finite::Domain::Inferred,
                            &mut left,
                            &mut result.trials,
                            usage,
                        )
                        .map(|answer| (answer, None))
                    }
                    Ok(None)
                        if p.task == Goal::Image
                            && reason == projection::UNKNOWN
                            && may(Rule::Cofinite) =>
                    {
                        projection::cofinite::image(p, &mut left).map(|answer| (answer, None))
                    }
                    Ok(None) if p.task == Goal::Determine => match milp::solve(p, &mut left) {
                        Ok(Some((answer, proof))) => Ok((answer, proof)),
                        Ok(None) => Err(reason),
                        Err(e) => Err(e),
                    },
                    Ok(None) => Err(reason),
                }
            }
            Err(reason) => Err(reason),
        };
        result.work = initial - left;
        match projected {
            Ok((answer, proof)) => {
                result.certificate = Some(Certificate {
                    schema: SCHEMA.into(),
                    problem: problem.to_string(),
                    depth: 0,
                    answer,
                    composition: None,
                    assumptions: vec![],
                    projection: proof,
                    finite: None,
                })
            }
            Err(e) => result.reason = Some(e),
        }
        return result;
    }
    // Integer coordinates allow a finite search where elimination fails.
    let settled = match p.task {
        Goal::Impossible => {
            // Give the native residue/range search a fast pass first so existing
            // small proofs stay unchanged, then try exact MILP and Diophantine
            // engines before spending the remainder on deeper shell search.
            let fast = left.min(DEFAULT_BUDGET / 8);
            let mut fast_left = fast;
            let first = p.settle(&mut fast_left);
            left -= fast - fast_left;
            match first {
                Ok(Some(hit)) => Ok(Some(hit)),
                Err(e) if e != "budget exhausted" => Err(e),
                _ => {
                    let exact = match milp::solve(p, &mut left) {
                        Ok(Some(hit)) => Ok(Some(hit)),
                        Ok(None) => diophantine::solve(p, &mut left),
                        Err(e) => Err(e),
                    };
                    match exact {
                        Ok(Some((answer, proof))) => {
                            result.work = initial - left;
                            result.reason = None;
                            result.certificate = Some(Certificate {
                                schema: SCHEMA.into(),
                                assumptions: vec![],
                                problem: problem.into(),
                                depth: 0,
                                answer,
                                projection: proof,
                                composition: None,
                                finite: None,
                            });
                            return result;
                        }
                        Err(e) => Err(e),
                        Ok(None) => {
                            if left > 0 && fast < initial {
                                p.settle(&mut left)
                            } else if matches!(first, Err(ref e) if e == "budget exhausted") {
                                Err("budget exhausted".into())
                            } else {
                                Ok(None)
                            }
                        }
                    }
                }
            }
        }
        // Several equations in one unknown have the real roots that they share.
        Goal::Solutions if p.vars.len() == 1 && p.real_coordinates => {
            input::equation::solve(p, &mut left).map(|answer| Some((answer, None)))
        }
        Goal::Solutions if p.vars.len() >= 2 => match grobner::solve_real(p, &mut left) {
            Ok(Some((answer, proof))) => {
                result.work = initial - left;
                result.reason = None;
                result.certificate = Some(Certificate {
                    schema: SCHEMA.into(),
                    assumptions: vec![],
                    problem: problem.into(),
                    depth: 0,
                    answer,
                    projection: Some(proof),
                    composition: None,
                    finite: None,
                });
                return result;
            }
            Ok(None) => Ok(None),
            Err(e) => Err(e),
        },
        _ => Ok(None),
    };
    result.work = initial - left;
    match settled {
        Ok(Some((answer, plan))) => {
            result.reason = None;
            result.certificate = Some(Certificate {
                schema: SCHEMA.into(),
                assumptions: vec![],
                problem: problem.into(),
                depth: 0,
                answer,
                projection: None,
                composition: plan.map(|plan| Composition {
                    plan,
                    steps: vec![],
                }),
                finite: None,
            })
        }
        Ok(None) => {
            (result.reason).get_or_insert_with(|| "coordinates not determined".into());
        }
        Err(e) => result.reason = Some(e),
    }
    result
}

fn explicit_observation(text: &str) -> bool {
    text.contains(" given ")
        && text
            .split_whitespace()
            .next()
            .is_some_and(|s| s.eq_ignore_ascii_case("determine") || s.eq_ignore_ascii_case("image"))
}

// Recovery may leave a fully specified target that is not polynomial.
// Prefer a successfully decoded model. Never weaken a domain to obtain
// a solvable alternative. Discovery and certificate replay use one rule.
fn prepare_observation<'a>(
    text: &'a str,
    deferred: &mut input::Deferred,
) -> (Result<Problem>, Option<std::borrow::Cow<'a, str>>) {
    let parsed = input::prepare(text, deferred);
    let reading = if parsed.is_err() && deferred.text.as_deref().is_some_and(|s| s != text) {
        deferred.text.take().map(std::borrow::Cow::Owned)
    } else if let Some(p) = parsed.as_ref().ok().filter(|p| p.filtered_domain()) {
        Some(
            p.interpretation
                .clone()
                .map_or(std::borrow::Cow::Borrowed(text), std::borrow::Cow::Owned),
        )
    } else if fits(text)
        && (explicit_observation(text) || parsed.is_err() && text.trim().starts_with("Model "))
    {
        Some(std::borrow::Cow::Borrowed(text))
    } else {
        None
    };
    (parsed, reading)
}

/// A polynomial in Lean, term by term.
fn lean_sum(terms: &[(Vec<usize>, String)]) -> String {
    let mut sum = vec!["(0 : K)".to_string()];
    for (powers, c) in terms {
        let mut term = format!("({c} : K)");
        for (i, power) in powers.iter().enumerate() {
            if *power != 0 {
                term += &format!(" * v{i} ^ {power}");
            }
        }
        sum.push(term);
    }
    sum.join(" + ")
}

// Supply the affine combination explicitly. Direct elimination inside
// the verifier can otherwise produce extremely deep proof terms.
fn affine_identity(p: &Problem, value: &str, example: &BTreeMap<String, String>) -> Option<String> {
    let (expr, ts, den) = p.target.as_ref()?;
    let row = |ts: &Terms, den: &Int| -> Option<Vec<Q>> {
        let mut a = vec![Q::zero(); p.vars.len() + 1];
        for (m, c) in ts {
            if m.iter().sum::<usize>() > 1 {
                return None;
            }
            a[m.iter().position(|&x| x == 1).unwrap_or(p.vars.len())] =
                Q::new(c.clone(), den.clone());
        }
        Some(a)
    };
    let rows = p
        .rows
        .iter()
        .map(|(ts, d)| row(ts, d))
        .collect::<Option<Vec<_>>>()?;
    let Some(mut q) = row(ts, den) else {
        // Keep polynomial evaluation separate from solving for the axes.
        // Each coordinate is a separate, small obligation in the kernel.
        let mut proof = "intro h\n".to_string();
        let mut facts = vec![];
        for (i, key) in p.vars.iter().enumerate() {
            if ts.iter().any(|(m, _)| m[i] != 0) {
                if !example.contains_key(key) || rows.is_empty() {
                    return None;
                }
                proof += &format!("    have axis{i} : v{i}=({}:K) := by grind\n", example[key]);
                facts.push(format!("axis{i}"));
            }
        }
        if facts.is_empty() || crate::linear::nullspace(&rows).ok()?.free.len() != 1 {
            return None;
        }
        return Some(format!(
            "{proof}    clear h\n    rw [{}]\n    grind",
            facts.join(",")
        ));
    };
    *q.last_mut()? -= projection::number(value).ok()?;
    // A constant identity needs no premises. Its rewrite would close
    // the equality before the linear combination is simplified.
    if q.iter().all(Zero::is_zero) {
        return None;
    }
    let f = linear::factor(&rows, &[q]).ok()?;
    let mut sum = "(0:K)".to_string();
    let mut steps = String::new();
    for (&i, w) in f.ports.iter().zip(f.queries[0].as_ref()?) {
        if w.is_zero() {
            continue;
        }
        sum += &format!(" + ({w}:K)*{}", p.original[i].lean());
        steps += &format!("    rw [h{i}]\n");
    }
    let names = (0..rows.len())
        .map(|i| format!("h{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let split = if rows.len() == 1 {
        "intro h0".into()
    } else {
        format!("rintro ⟨{names}⟩")
    };
    // Rewrite the goal first. Rewriting the identity itself can erase
    // its left side when the requested observation is one of the givens.
    Some(format!("have idn : {} - ({value}:K) = {sum} := by grind (ringSteps := 500000)\n    {split}\n    apply Lean.Grind.AddCommGroup.sub_eq_zero_iff.mp\n    rw [idn]\n    clear idn\n{steps}    clear {}\n    grind",expr.lean(),names.replace(", "," ")))
}

type Squared<'a> = (
    &'a str,
    &'a BTreeMap<String, String>,
    &'a [PointTable],
    &'a [squares::Squares],
);

impl Answer {
    /// The best value and a point that reaches it, whatever proves them.
    pub fn best(&self) -> Option<(&str, &BTreeMap<String, String>)> {
        match self {
            Answer::Extremum { value, example, .. } | Answer::Bound { value, example, .. } => {
                Some((value, example))
            }
            _ => None,
        }
    }

    /// Whether nothing satisfies the conditions.
    fn is_empty(&self) -> bool {
        match self {
            Answer::Empty => true,
            Answer::Count { count } => count == "0",
            Answer::Image { values, .. } | Answer::IntegerRoots { values, .. } => values.is_empty(),
            Answer::Points { points, .. } => points.is_empty(),
            Answer::RealRoots { roots, .. } => roots.is_empty(),
            Answer::RealPoints { points, .. } => points.is_empty(),
            _ => false,
        }
    }
}

impl Certificate {
    /// An answer to a question as it was asked.
    fn direct(problem: &str, answer: Answer) -> Self {
        Self {
            schema: SCHEMA.into(),
            problem: problem.into(),
            depth: 0,
            answer,
            projection: None,
            composition: None,
            finite: None,
            assumptions: vec![],
        }
    }

    // The list must be the one that the problem states. The proof itself is
    // about the problem with every statement as an ordinary condition.
    fn unassumed(&self) -> Result<Option<Self>> {
        let (plain, list) = assume::split(&self.problem)?;
        if list != self.assumptions {
            return Err("the assumptions differ from the problem".into());
        }
        Ok((!list.is_empty()).then(|| Self {
            problem: plain.into_owned(),
            assumptions: vec![],
            ..self.clone()
        }))
    }

    fn composed(&self, proof: &Composition, emit: bool, work: usize) -> Result<String> {
        if self.schema != SCHEMA || self.depth != 0 {
            return Err("invalid composition header".into());
        }
        if self.projection.is_some() || self.finite.is_some() {
            return Err("invalid composition header".into());
        }
        if matches!(
            proof.plan,
            CompositionPlan::IntegerRange | CompositionPlan::Residues { .. }
        ) {
            if self.answer != Answer::Empty || !proof.steps.is_empty() {
                return Err("invalid integer proof".into());
            }
            let p = input::parse(&self.problem)?;
            let mut left = work;
            p.check_empty(proof.plan, &mut left)?;
            if emit {
                return p.integer_lean(&self.answer, Some(proof.plan), &mut left);
            }
            return Ok(String::new());
        }
        if matches!(
            proof.plan,
            CompositionPlan::Relations | CompositionPlan::Observables
        ) {
            let mut p = input::parse(&self.problem)?;
            let mut left = work;
            let (answer, source) = if proof.plan == CompositionPlan::Observables {
                p.observables(&mut left, &mut vec![], emit)?
            } else {
                projection::relations::reduce(&p, &mut left, emit)?
            };
            if answer != self.answer || !proof.steps.is_empty() {
                return Err("invalid algebraic decomposition".into());
            }
            return Ok(source);
        }
        let reading = prepare_observation(&self.problem, &mut input::Deferred::default())
            .1
            .ok_or("missing conditional reading")?;
        proof.check(&reading, &self.answer, emit, work)
    }

    /// The value, an example and the identity of a proof by squares.
    fn squares(&self) -> Result<Option<Squared<'_>>> {
        Ok(match (&self.answer, &self.projection) {
            (
                Answer::Bound {
                    value,
                    example,
                    points,
                    proof: BoundProof::Squares(proof),
                },
                None,
            ) => Some((value, example, points, std::slice::from_ref(&**proof))),
            (Answer::Determined { value, example }, Some(proof)) if !proof.identity.is_empty() => {
                let proof = proof.sole().ok_or("invalid identity")?;
                Some((value, example, &[], proof))
            }
            _ => None,
        })
    }

    /// A Positivstellensatz refutation of an impossible real model.
    fn refutation(&self) -> Result<Option<&squares::Squares>> {
        Ok(match (&self.answer, &self.projection) {
            (Answer::Empty, Some(proof)) if !proof.identity.is_empty() => {
                let [proof] = proof.sole().ok_or("invalid identity")? else {
                    return Err("invalid identity".into());
                };
                Some(proof)
            }
            _ => None,
        })
    }

    /// A best value with a proof that the writer in `squares::lean` knows.
    fn claimed(&self) -> Result<Option<squares::lean::Claimed<'_>>> {
        use squares::lean::{By, Claimed};
        if let Some(proof) = self.refutation()? {
            static EMPTY: BTreeMap<String, String> = BTreeMap::new();
            return Ok(Some(Claimed {
                text: &self.problem,
                value: "1",
                example: &EMPTY,
                points: &[],
                proof: By::Refutation(proof),
            }));
        }
        let (value, example, points, proof) = match (self.squares()?, &self.answer) {
            (Some((value, example, points, all)), _) => (value, example, points, By::Squares(all)),
            (
                _,
                Answer::Bound {
                    value,
                    example,
                    points,
                    proof,
                },
            ) => {
                let proof = match proof {
                    BoundProof::Powers(balance) => By::Powers(balance),
                    BoundProof::Split { weights } => By::Split(weights),
                    BoundProof::Inner { weights, bounds } => By::Inner(weights, bounds),
                    BoundProof::Rank { cut } => By::Rank(cut),
                    BoundProof::Levels { cases } => By::Levels(cases),
                    _ => return Ok(None),
                };
                (&value[..], example, &points[..], proof)
            }
            _ => return Ok(None),
        };
        Ok(Some(Claimed {
            text: &self.problem,
            value,
            example,
            points,
            proof,
        }))
    }

    fn checked(&self, export: bool, limits: Option<Resources>) -> Result<Problem> {
        if self.schema != SCHEMA || self.depth > DEPTH {
            return Err("invalid goal witness".into());
        }
        if let Some(proof) = self.refutation()? {
            if self.depth != 0 || self.composition.is_some() || self.finite.is_some() {
                return Err("invalid bound depth".into());
            }
            let mut left = limits.map_or(squares::REPLAY, |l| l.work);
            return squares::check_refutation(&self.problem, proof, &mut left);
        }
        let squares = self.squares()?;
        let bound = matches!(self.answer, Answer::Bound { .. });
        if bound || squares.is_some() {
            let alone = !bound || self.projection.is_none();
            if self.depth != 0 || !alone || self.composition.is_some() || self.finite.is_some() {
                return Err("invalid bound depth".into());
            }
            let mut left = limits.map_or(squares::REPLAY, |l| l.work);
            let p = match squares {
                Some((value, example, points, proof)) => {
                    squares::check(&self.problem, value, example, points, proof, &mut left)?
                }
                None => check_bound(&self.problem, &self.answer, &mut left)?,
            };
            // The only value and the best one answer different questions.
            let fits = bound != (p.task == Goal::Determine);
            return fits.then_some(p).ok_or_else(|| "another question".into());
        }
        let mut p = if matches!(
            self.answer,
            Answer::Extremum {
                identity: Some(BoundIdentity::Sublevel),
                ..
            }
        ) {
            input::sublevel(&self.problem)?
        } else if let Some(p) = matches!(self.answer, Answer::Empty)
            .then(|| input::sublevel(&self.problem).ok())
            .flatten()
        {
            // Discovery reads a box without points the same way.
            p
        } else if matches!(self.answer, Answer::Witness { .. }) {
            match input::parse(&self.problem) {
                Ok(p) => p,
                Err(_) => {
                    let mut left = limits.map_or(squares::REPLAY, |l| l.work);
                    let Answer::Witness { values } = &self.answer else {
                        unreachable!()
                    };
                    if self.depth != 0
                        || self.projection.is_some()
                        || self.composition.is_some()
                        || self.finite.is_some()
                    {
                        return Err("invalid model witness".into());
                    }
                    return squares::check_witness(&self.problem, values, &mut left);
                }
            }
        } else {
            input::parse(&self.problem)?
        };
        let limits = limits.unwrap_or_else(|| Resources::with_work(p.replay_budget()));
        let mut limit = limits.work;
        if p.task == Goal::Observables {
            return Err("missing observable basis".into());
        }
        if let Some(hs) = &p.hyper_sum {
            if self.depth != 0
                || self.projection.is_some()
                || self.composition.is_some()
                || self.finite.is_some()
                || !hs.verify(&self.answer)?
            {
                return Err("invalid telescoping sum identity".into());
            }
            return Ok(p);
        }
        if let Some(rec) = &p.recurrence {
            if self.depth != 0
                || self.projection.is_some()
                || self.composition.is_some()
                || self.finite.is_some()
                || !rec.verify(&self.answer)?
            {
                return Err("invalid recurrence closed form".into());
            }
            return Ok(p);
        }
        if !p.quantified.is_empty() {
            let Some(proof) = &self.projection else {
                return Err("missing CAD proof".into());
            };
            if self.depth != 0 || proof.cad.is_none() {
                return Err("invalid CAD proof".into());
            }
            proof.check(&p, &self.answer, &mut limit)?;
            return Ok(p);
        }
        if let Some(proof) = &self.projection {
            if self.depth != 0 || p.space.is_some() || p.periodic.is_some() {
                return Err("invalid projection depth".into());
            }
            proof.check(&p, &self.answer, &mut limit)?;
            return Ok(p);
        }
        if matches!(self.answer, Answer::Cofinite { .. }) {
            if self.depth != 0 || projection::cofinite::image(&p, &mut limit)? != self.answer {
                return Err("invalid cofinite image".into());
            }
            return Ok(p);
        }
        if p.quotient.is_some() || p.task == Goal::Image {
            return Err("missing image identity".into());
        }
        if let Answer::Witness { values } = &self.answer {
            if p.task != Goal::Impossible || p.space.is_some() {
                return Err("invalid model witness".into());
            }
            if !p.witnessed(values, &mut limit)? {
                return Err("invalid model witness".into());
            }
            return Ok(p);
        }
        if p.space.is_none()
            && matches!(
                p.task,
                Goal::Minimum | Goal::Maximum | Goal::Infimum | Goal::Supremum
            )
        {
            if self.depth != 0 {
                return Err("invalid bound depth".into());
            }
            p.check_turning_point(&self.answer, &mut limit)?;
            return Ok(p);
        }
        if let Some(op) = &p.calculus {
            if self.depth != 0 || !op.verify(&p, &self.answer) {
                return Err("invalid calculus identity".into());
            }
            return Ok(p);
        }
        if let Some(range) = &p.sum {
            if self.depth != 0 || !range.verify(&p, &self.answer) {
                return Err("invalid sum identity".into());
            }
            return Ok(p);
        }
        if p.task == Goal::Factor {
            if self.depth != 0 || !factor::verify(&p, &self.answer, &mut limit)? {
                return Err("invalid product".into());
            }
            return Ok(p);
        }
        if roots::applies(&p) || matches!(self.answer, Answer::RealRoots { .. }) {
            if self.depth != 0 || !roots::verify(&p, &self.answer, limit)? {
                return Err("invalid product".into());
            }
            return Ok(p);
        }
        if self.finite.is_some() {
            let finite_space = supports_finite_plan(p.space.as_ref());
            let sublevel = matches!(
                self.answer,
                Answer::Extremum {
                    identity: Some(BoundIdentity::Sublevel),
                    ..
                }
            );
            if self.depth != 0
                || !finite_space
                || sublevel
                || self.projection.is_some()
                || self.composition.is_some()
            {
                return Err("unexpected finite replay plan".into());
            }
        }
        if let Some(space @ input::Space::Factored(g)) = &p.space {
            if export {
                // Give the reason for a refusal before a long replay.
                space.proof(&self.problem, &p, &self.answer, 0)?;
            }
            g.check_example(&p, &self.answer)?;
        }
        // Avoid replaying an expensive enumeration that cannot be exported.
        if let Some(s @ input::Space::Steps(_)) = p.space.as_ref().filter(|_| export) {
            s.proof(&self.problem, &p, &self.answer, 0)?;
        }
        let mut usage = ResourceUsage::new(limits);
        if let Some(plan) = &self.finite {
            usage.replay = Some(parts::FiniteReplay::new(plan, &self.answer)?);
        }
        let mut answer = p.at(self.depth, &mut limit, &mut vec![], &mut usage);
        // Projection certificates were handled above. A direct witness
        // takes precedence over the integer fallback here as in discovery.
        if self.depth == 0
            && self.finite.is_none()
            && !matches!(answer, Ok(Some(_)))
            && p.natural_domain()
        {
            p.finite = Some(finite::Domain::Inferred);
            answer = p.at(0, &mut limit, &mut vec![], &mut usage);
        }
        let answer = answer?;
        if let Some(replay) = &usage.replay {
            replay.finish()?;
        }
        if answer.as_ref() != Some(&self.answer) {
            return Err("answer does not follow".into());
        }
        Ok(p)
    }

    /// Rebuild just the certified representation, with no search over depths.
    pub fn verify(&self) -> bool {
        self.replay(None).is_ok()
    }

    fn replay(&self, limits: Option<Resources>) -> Result<()> {
        if let Some(plain) = self.unassumed()? {
            return plain.replay(limits);
        }
        if let Some(c) = self.polynomial_identity()? {
            return c.check_budget(limits.unwrap_or_default().work);
        }
        if let Some(proof) = &self.composition {
            return self
                .composed(proof, false, limits.unwrap_or_default().work)
                .map(drop);
        }
        self.checked(false, limits).map(drop)
    }

    /// An insufficient replay budget is inconclusive, not a refutation.
    pub fn verify_with_resources(&self, limits: Resources) -> Result<bool> {
        self.verify_native(Some(limits))
    }

    pub(crate) fn verify_native(&self, limits: Option<Resources>) -> Result<bool> {
        match self.replay(limits) {
            Ok(()) => Ok(true),
            Err(e) if matches!(e.as_str(), "budget exhausted" | "table budget exhausted") => Err(e),
            Err(_) => Ok(false),
        }
    }

    /// Re-prove the conclusion about the original expressions, independently
    /// of both the discovered feature space and the native elimination.
    pub fn lean_source(&self) -> Result<String> {
        self.export(None)
    }

    pub fn lean_source_with_resources(&self, limits: Resources) -> Result<String> {
        self.export(Some(limits))
    }

    fn export(&self, limits: Option<Resources>) -> Result<String> {
        // Each assumption is a hypothesis of the theorem. Name them too.
        if let Some(plain) = self.unassumed()? {
            let source = plain.export(limits)?;
            // A comment ends at the line, so keep each on one line.
            let line = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
            let named = self.assumptions.iter().map(|a| {
                let (name, statement) = (line(&a.name), line(&a.statement));
                format!("-- Assumed, not proved here: {name}: {statement}\n")
            });
            return Ok(named.collect::<String>() + &source);
        }
        let work = limits.unwrap_or_default().work;
        if let Some(c) = self.polynomial_identity()? {
            return c.lean_with_budget(work);
        }
        if let Some(proof) = &self.composition {
            return self.composed(proof, true, work);
        }
        let p = self.checked(true, limits)?;
        if let Some(claimed) = self.claimed()? {
            return squares::lean::lean(claimed, work);
        }
        if let Some(hs) = &p.hyper_sum {
            return hs.lean(&p, &self.answer);
        }
        if let Some(rec) = &p.recurrence {
            return rec.lean(&p, &self.answer);
        }
        if let Some(proof) = &self.projection {
            return proof.lean(&p, &self.answer, &mut { work });
        }
        if p.space.is_none()
            && matches!(
                p.task,
                Goal::Minimum | Goal::Maximum | Goal::Infimum | Goal::Supremum
            )
        {
            return p.turning_point_lean(&self.answer, &mut { work });
        }
        if let Some(periodic) = &p.periodic {
            return periodic.proof(&self.answer);
        }
        if let Some(space) = &p.space {
            return space.proof(&self.problem, &p, &self.answer, work);
        }
        if let Some(domain) = p.finite {
            return finite::proof(&p, domain, &self.answer).or_else(|e| {
                if e == finite::NO_BOUND {
                    p.integer_lean(&self.answer, None, &mut { work })
                } else {
                    Err(e)
                }
            });
        }
        if let Some(matrix) = &p.matrix {
            return matrix.proof(&p, &self.answer);
        }
        let n = p.vars.len();
        let params = if n == 0 {
            String::new()
        } else {
            format!(
                "({} : K)",
                (0..n)
                    .map(|i| format!("v{i}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        };
        let mut proof = "grind".to_string();
        let rhs = match &self.answer {
            Answer::PolynomialIdentity { .. } => {
                return Err("unexpected polynomial identity".into())
            }
            Answer::RealRoots { .. } => return input::equation::lean(&p, &mut { work }),
            Answer::RealPoints { .. } => return Err("missing RUR projection".into()),
            Answer::Extremum { .. }
            | Answer::Bound { .. }
            | Answer::AlgebraicExtremum { .. }
            | Answer::LimitBound { .. } => return Err("unexpected extremum".into()),
            Answer::ClosedSum { .. } | Answer::ClosedSequence { .. } => {
                return Err("missing telescoping problem".into())
            }
            Answer::Derivative { .. } | Answer::Antiderivative { .. } | Answer::Integral { .. } => {
                return calculus::proof(&p, &self.answer)
            }
            Answer::Sum {
                coefficients,
                value,
                ..
            } => return sum::proof(&p, coefficients, value.as_deref()),
            Answer::IntegerRoots {
                values,
                factors,
                rest,
                ..
            } => return roots::integer_proof(&p, values, factors, rest.is_some(), &mut { work }),
            Answer::Roots { roots, .. } | Answer::Eigenvalues { roots } => roots
                .iter()
                .map(|(r, _)| format!("v0 = ({r} : K)"))
                .collect::<Vec<_>>()
                .join(" ∨ "),
            Answer::Factors {
                scalar, factors, ..
            } => {
                // A factor of degree one cannot split. Lean has no proof
                // here that one of a higher degree does not.
                let linear = |f: &IrreducibleFactor| {
                    f.terms.iter().all(|(m, _)| m.iter().sum::<usize>() <= 1)
                };
                if !factors.iter().all(linear) {
                    return Err("a factor of a higher degree has no Lean export".into());
                }
                let mut product = format!("({scalar} : K)");
                for f in factors {
                    product += &format!(" * ({}) ^ {}", lean_sum(&f.terms), f.multiplicity);
                }
                product
            }
            Answer::Rank { .. }
            | Answer::Nullspace { .. }
            | Answer::Inverse { .. }
            | Answer::Singular { .. } => return Err("missing matrix".into()),
            Answer::Observables { .. } => return Err("missing observable basis".into()),
            Answer::Cofinite { .. } => return projection::cofinite::lean(&p, &mut { work }),
            Answer::Image { .. } => return Err("missing projection".into()),
            Answer::Count { .. } => return p.integer_lean(&self.answer, None, &mut { work }),
            Answer::Points { .. } => return Err("missing finite domain".into()),
            Answer::Determined { value, example } => {
                let witness = p
                    .vars
                    .iter()
                    .map(|k| format!("({} : K)", example[k]))
                    .collect::<Vec<_>>()
                    .join(", ");
                let argument =
                    affine_identity(&p, value, example).unwrap_or_else(|| "grind".into());
                proof = format!(
                    "\n  constructor\n  · {argument}\n  · refine ⟨{witness}, ?_⟩\n    grind"
                );
                format!("({value} : K)")
            }
            Answer::Value { value } => format!("({value} : K)"),
            Answer::Polynomial { terms, .. } => lean_sum(terms),
            Answer::Unique { values } => p
                .vars
                .iter()
                .enumerate()
                .map(|(i, k)| format!("v{i} = ({} : K)", values[k]))
                .collect::<Vec<_>>()
                .join(" ∧ "),
            Answer::Witness { .. } => {
                if p.space.is_some() {
                    return Err("algebraic lifting has no Lean export".into());
                }
                return p.integer_lean(&self.answer, None, &mut { work });
            }
            Answer::Empty if p.task == Goal::Impossible => {
                return p.integer_lean(&self.answer, None, &mut { work })
            }
            Answer::Empty => "False".into(),
            Answer::All => "True".into(),
        };
        let claim = if matches!(
            p.task,
            Goal::Solutions | Goal::Determine | Goal::Eigenvalues
        ) {
            let lhs = p
                .original
                .iter()
                .map(|e| format!("{} = 0", e.lean()))
                .collect::<Vec<_>>()
                .join(" ∧ ");
            if let Some((target, _, _)) = &p.target {
                let binders = (0..n)
                    .map(|i| format!("w{i}"))
                    .collect::<Vec<_>>()
                    .join(" ");
                let instance = lhs.replace('v', "w");
                format!(
                    "(({lhs}) → {} = {rhs}) ∧ (∃ {binders} : K, {instance})",
                    target.lean()
                )
            } else if let Answer::Roots { roots, .. } | Answer::Eigenvalues { roots } = &self.answer
            {
                // The equivalence alone would omit the multiplicities.
                let (terms, den) = &p.rows[0];
                let scale = Q::new(terms.last().unwrap().1.clone(), den.clone());
                let mut product = format!("({scale} : K)");
                for (root, multiplicity) in roots {
                    product += &format!(" * (v0 - ({root} : K)) ^ {multiplicity}");
                }
                proof = "\n  constructor\n  · grind\n  · grind".into();
                format!(
                    "({} = {product}) ∧ (({lhs}) ↔ ({rhs}))",
                    p.original[0].lean()
                )
            } else {
                format!("({lhs}) ↔ ({rhs})")
            }
        } else {
            format!("{} = {rhs}", p.original[0].lean())
        };
        let binders =
            format!(" {{K : Type}} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {params}");
        let theorem = p.guarded_theorem(&self.answer, &binders, &claim, &format!("by {proof}"))?;
        Ok(format!(
            "import Std\nset_option maxHeartbeats 2000000\n{theorem}\n#print axioms certified\n"
        ))
    }
}
