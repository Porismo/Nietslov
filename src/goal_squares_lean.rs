//! A certificate as Lean source: the question, the steps and the identities
//! as data for the checker in `lean/Squares.lean`, which Lean evaluates.
use super::{
    number::{rational, Field},
    polynomial::{Monomial, Poly, Ring, Terms, WIDTH},
    scalar::{Extension, Rationals, Scalars},
    steps::{Stage, Step},
    typical::symmetric,
    Kept, SquareBlock, Squares, Statement, BAD,
};
use crate::{
    goal::{
        input::{Divided, Tree},
        projection::{number, ORDERED},
        Goal, Problem,
    },
    Int, Rational as Q, Result,
};
use num_integer::Integer;
use num_traits::{One, Pow, Signed, Zero};
use std::{cmp::Ordering, collections::BTreeMap, iter::repeat_n};

#[path = "goal_squares_lean_answer.rs"]
mod answer;
pub(in crate::goal) use answer::{lean, By, Claimed};
#[path = "goal_squares_lean_determinant.rs"]
mod determinant;
#[path = "goal_squares_lean_inner.rs"]
mod inner;
#[path = "goal_squares_lean_levels.rs"]
mod levels;
#[path = "goal_squares_lean_moves.rs"]
mod moves;
use answer::Asked;
use moves::{turns, Solved, Turned, LIMIT};
#[path = "goal_squares_lean_pieces.rs"]
mod pieces;
#[path = "goal_squares_lean_points.rs"]
mod points;
#[path = "goal_squares_lean_quotients.rs"]
mod quotients;
#[path = "goal_squares_lean_rank.rs"]
mod rank;
#[path = "goal_squares_lean_signs.rs"]
mod signs;
use quotients::Factor;

const CHECKER: &str = include_str!("../lean/Squares.lean");
const OPTIONS: &str = "open Nietslov.Squares
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
";
/// Polynomials have a root where their values change sign.
pub(super) const ROOTS: &str = " (roots : ∀ (p : List K) (a b : K), a ≤ b → value p a ≤ 0 → 0 ≤ value p b → ∃ z : K, a ≤ z ∧ z ≤ b ∧ value p z = 0)";

pub(super) fn refused(what: &str) -> String {
    format!("{what} has no Lean export")
}

/// Pivots with their rows.
type Split<N> = Vec<(N, Vec<N>)>;

/// Multiples of squares of linear forms, with the same sum as a positive
/// semidefinite matrix.
fn split<S: Scalars>(by: &S, mut a: Vec<Vec<S::N>>, left: &mut usize) -> Result<Split<S::N>> {
    let (mut out, zero) = (vec![], by.number(&Q::zero()));
    for k in 0..a.len() {
        let Some(part) = by.inverse(&a[k][k], left)? else {
            continue;
        };
        let top = a[k].clone();
        let mut row = vec![zero.clone(); k];
        for x in &top[k..] {
            row.push(by.times(x, &part, left)?);
        }
        for i in k + 1..a.len() {
            let less = by.minus(&zero, &top[i]);
            for j in k + 1..a.len() {
                by.gather(&mut a[i][j], &less, &row[j], left)?;
            }
        }
        out.push((top[k].clone(), row));
    }
    Ok(out)
}

/// The least number that makes all of them whole.
pub(super) fn common<'a>(all: impl IntoIterator<Item = &'a Q>) -> Int {
    all.into_iter().fold(Int::one(), |n, q| n.lcm(q.denom()))
}

/// Whole coefficients without a common divisor, and the multiple taken out.
fn whole(p: &Poly) -> (Poly, Q) {
    let n = Q::from_integer(common(p.0.values()));
    let all =
        p.0.values()
            .fold(Int::zero(), |g, c| g.gcd(&(c * &n).to_integer()));
    if all.is_zero() {
        return (p.clone(), Q::one());
    }
    let by = Q::from_integer(all) / n;
    (p.scaled(&by.recip()), by)
}

/// A polynomial as a tree. Its first unknown has the number `from`.
pub(super) fn tree(p: &impl Terms, from: usize) -> Tree {
    let power = |(i, k)| match k {
        1 => Tree::Unknown(from + i),
        k => Tree::Power(Tree::Unknown(from + i).into(), k),
    };
    let times = |a: Tree, b: Tree| Tree::both('*', &a, &b);
    let terms = p
        .terms()
        .map(|(m, c)| m.map(power).fold(Tree::number(c), times));
    let all = terms.reduce(|a, b| Tree::both('+', &a, &b));
    all.unwrap_or(Tree::Number(Int::zero()))
}

fn series(p: &[Tree], x: &Tree) -> Tree {
    let end = Tree::Number(Int::zero());
    p.iter()
        .rfold(end, |s, c| Tree::both('+', c, &Tree::both('*', x, &s)))
}

/// The number that clears all divisors of a tree, and its degree, given both
/// for each unknown.
pub(super) fn measure(t: &Tree, of: &[(Int, u64)]) -> (Int, u64) {
    match t {
        Tree::Number(_) => (Int::one(), 0),
        Tree::Unknown(i) => of.get(*i).cloned().unwrap_or((Int::one(), 1)),
        Tree::Both(op, a, b) => {
            let (a, b) = (measure(a, of), measure(b, of));
            match op {
                '*' => (a.0 * b.0, a.1 + b.1),
                _ => (a.0.lcm(&b.0), a.1.max(b.1)),
            }
        }
        Tree::Over(a, n) => {
            let a = measure(a, of);
            (a.0 * n, a.1)
        }
        Tree::Power(a, k) => {
            let a = measure(a, of);
            (a.0.pow(*k), a.1 * u64::from(*k))
        }
        Tree::Quotient(_, _, own) => measure(own, of),
    }
}

/// The same after replacements in this order.
pub(super) fn after(t: &Tree, places: &[(usize, Tree)], unknowns: usize) -> (Int, u64) {
    let mut of = vec![(Int::one(), 1); unknowns];
    for (i, by) in places.iter().rev() {
        of[*i] = measure(by, &of);
    }
    measure(t, &of)
}

pub(super) fn value<P: Ring>(t: &Tree, x: &[P], left: &mut usize) -> Result<P> {
    Ok(match t {
        Tree::Number(n) => P::constant(Q::from_integer(n.clone())),
        Tree::Unknown(i) => x[*i].clone(),
        Tree::Both(op, a, b) => {
            let (mut a, b) = (value(a, x, left)?, value(b, x, left)?);
            super::spend(left, 1)?;
            match op {
                '+' => a.combine(&b, &Q::one()),
                '-' => a.combine(&b, &-Q::one()),
                _ => a = a.product(&b, left)?,
            }
            a
        }
        Tree::Over(a, n) => {
            let mut p = P::default();
            p.combine(&value(a, x, left)?, &Q::new(Int::one(), n.clone()));
            p
        }
        Tree::Power(a, k) => {
            let a = value(a, x, left)?;
            let mut p = P::constant(Q::one());
            for _ in 0..*k {
                p = p.product(&a, left)?;
            }
            p
        }
        Tree::Quotient(_, _, own) => value(own, x, left)?,
    })
}

/// The number k with p = k q, if there is one.
fn ratio(p: &Poly, q: &Poly) -> Option<Q> {
    let (m, c) = q.0.iter().next()?;
    let k = p.get(*m) / c;
    (!k.is_zero() && *p == q.scaled(&k)).then_some(k)
}

pub(super) fn definition(list: &[(usize, Tree)]) -> String {
    let all: Vec<_> = list
        .iter()
        .map(|(i, t)| format!("({i}, {})", t.data()))
        .collect();
    format!("[{}]", all.join(", "))
}

/// A row and its proof. Without divisors its tree is `by` times the
/// polynomial.
#[derive(Clone)]
struct Row {
    tree: String,
    proof: String,
    by: Q,
    degree: u64,
    poly: Poly,
}

/// A multiple of a square times rows.
#[derive(Clone)]
struct Square {
    by: Q,
    rows: Vec<usize>,
    form: Poly,
}

/// A multiple of a product of rows that are zero.
#[derive(Clone)]
struct Zeros {
    by: Poly,
    rows: Vec<usize>,
}

/// The values of these unknowns, for the checker.
pub(super) fn point(names: &[(usize, String)]) -> String {
    format!("(values {})", branches(names, "(0 : K)"))
}

/// These values, each by its number, or this one if there are none.
fn branches(values: &[(usize, String)], none: &str) -> String {
    match values {
        [] => format!("(.leaf {none})"),
        [(_, x)] => format!("(.leaf {x})"),
        _ => {
            let (a, b) = values.split_at(values.len() / 2);
            let [a, b] = [a, b].map(|v| branches(v, none));
            format!("(.branch {} {a} {b})", values[values.len() / 2].0)
        }
    }
}

/// What is known about some unknowns. The first one has the number `from`.
#[derive(Clone, Default)]
struct Known {
    names: Vec<(usize, String)>,
    from: usize,
    least: Vec<Option<Row>>,
    zero: Vec<Option<Row>>,
}

impl Known {
    /// The values of the unknowns.
    fn point(&self) -> String {
        point(&self.names)
    }

    /// The numbers and lists of an identity: without divisors a tree is `by`
    /// times the sum of these products. Rows count as they are used.
    fn data(
        &self,
        (by, degree): (&Q, u64),
        squares: &[Square],
        zeros: &[Zeros],
        used: &mut [BTreeMap<usize, usize>; 2],
    ) -> Result<Identity> {
        fn place<'a>(
            used: &mut BTreeMap<usize, usize>,
            rows: &'a [Option<Row>],
            i: usize,
        ) -> Result<(usize, &'a Row)> {
            let row = rows.get(i).ok_or(BAD)?.as_ref();
            let next = used.len();
            let at = *used.entry(i).or_insert(next);
            Ok((at, row.ok_or_else(|| refused("a row of another form"))?))
        }
        let [least, zero] = used;
        // The checker wants a number above one and above every degree.
        let mut most = degree.max(1);
        let mut first = vec![];
        for s in squares {
            let (form, unit) = whole(&s.form);
            let mut c = by * &s.by * &unit * &unit;
            let (mut at, mut d) = (vec![], 2 * u64::from(form.degree()));
            for r in &s.rows {
                let (i, row) = place(least, &self.least, *r)?;
                c /= &row.by;
                d += row.degree;
                at.push(i);
            }
            most = most.max(d);
            first.push((c, at, form));
        }
        let mut second = vec![];
        for z in zeros {
            let (mut c, mut at, mut d) = (by.clone(), vec![], u64::from(z.by.degree()));
            for r in &z.rows {
                let (i, row) = place(zero, &self.zero, *r)?;
                c /= &row.by;
                d += row.degree;
                at.push(i);
            }
            most = most.max(d);
            second.push((at, z.by.scaled(&c)));
        }
        let scale = common(
            first
                .iter()
                .map(|s| &s.0)
                .chain(second.iter().flat_map(|z| z.1 .0.values())),
        );
        let scale = Q::from_integer(scale);
        let terms = |p: &Poly| {
            let one = |(m, c): (&Monomial, &Q)| {
                let powers: Vec<_> = m
                    .powers()
                    .map(|(i, k)| format!("({}, {k})", i + self.from))
                    .collect();
                format!("({c}, [{}])", powers.join(", "))
            };
            p.0.iter().map(one).collect::<Vec<_>>().join(", ")
        };
        let squares: Vec<_> = first
            .iter()
            .map(|(c, at, form)| format!("({}, {at:?}, [{}])", c * &scale, terms(form)))
            .collect();
        let zeros: Vec<_> = second
            .iter()
            .map(|(at, p)| {
                format!(
                    "({}, {:?}, [{}])",
                    at[0],
                    &at[1..],
                    terms(&p.scaled(&scale))
                )
            })
            .collect();
        Ok(Identity {
            size: format!("{} {}", most + 1, scale.to_integer() - 1),
            squares: squares.join(", "),
            zeros: zeros.join(", "),
        })
    }

    /// The rows that an identity uses, and their proofs.
    fn rows(rows: &[Option<Row>], used: &BTreeMap<usize, usize>) -> (String, String) {
        let mut used: Vec<_> = used.iter().map(|(i, at)| (at, i)).collect();
        used.sort_unstable();
        let used: Vec<_> = used.iter().filter_map(|x| rows[*x.1].as_ref()).collect();
        let trees: Vec<_> = used.iter().map(|r| r.tree.as_str()).collect();
        let proofs = used.iter().rfold("no_rows".to_string(), |all, r| {
            format!("(row {} {all})", r.proof)
        });
        (trees.join(", "), proofs)
    }

    /// A proof that a tree is not negative, or that it is zero if `fixed`.
    fn show(
        &self,
        tree: &str,
        size: (&Q, u64),
        squares: &[Square],
        zeros: &[Zeros],
        fixed: bool,
    ) -> Result<String> {
        self.at(&self.point(), tree, size, (squares, zeros), fixed)
    }

    /// The same for other values of the unknowns.
    fn at(
        &self,
        point: &str,
        tree: &str,
        size: (&Q, u64),
        (squares, zeros): (&[Square], &[Zeros]),
        fixed: bool,
    ) -> Result<String> {
        let mut used = Default::default();
        let own = self.data(size, squares, zeros, &mut used)?;
        let (equal, second) = Self::rows(&self.zero, &used[1]);
        let (size, squares, zeros) = (own.size, own.squares, own.zeros);
        Ok(if fixed {
            format!(
                "(vanish {point} [{equal}] {tree} {size} [{zeros}] (by decide +kernel) {second})"
            )
        } else {
            let (least, first) = Self::rows(&self.least, &used[0]);
            format!("(bound {point} [{least}] [{equal}] {tree} {size} [{squares}] [{zeros}] (by decide +kernel) {first} {second})")
        })
    }
}

/// How an expression compares with zero, by these squares and equations. The
/// first number is the inverse of a gap that is left.
struct Compared {
    part: Int,
    size: (Q, u64),
    squares: Vec<Square>,
    zeros: Vec<Zeros>,
}

/// An identity as data for the checker.
struct Identity {
    size: String,
    squares: String,
    zeros: String,
}

/// A row of the question, as it stands there.
#[derive(Clone)]
pub(in crate::goal) struct Claim {
    text: String,
    /// The same with products for all quotients.
    flat: String,
    /// The second side less the first, or the other way round if they are
    /// equal.
    pub tree: Tree,
    pub kind: Kind,
    /// How many unknowns had another expression when the row was found.
    since: usize,
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(in crate::goal) enum Kind {
    Least(bool),
    Apart,
    Equal,
}

/// What a proof says about the target.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Side {
    Least,
    Most,
    Equal,
    Refute,
}

/// Where an equation comes from.
enum Source {
    Row(usize),
    /// Two opposite rows. The first is this multiple of the equation, the
    /// second this negative multiple.
    Opposite(usize, Q, usize, Q),
    /// It says what a root is.
    Root(usize),
    /// A velocity that vanishes at last. The checker itself puts it in.
    Velocity(usize),
}

/// The basis and the matrix of a block.
fn read(block: &SquareBlock, names: &[String]) -> Result<(Vec<Poly>, Vec<Vec<Poly>>)> {
    let basis = block.basis.iter().map(|b| Poly::read(b, names));
    let basis = basis.collect::<Result<Vec<_>>>()?;
    let gram = symmetric(&block.gram, basis.len(), names)?;
    Ok((basis, gram))
}

fn matrix<A, B>(a: &[Vec<A>], of: impl Fn(&A) -> Option<B>) -> Option<Vec<Vec<B>>> {
    a.iter().map(|r| r.iter().map(&of).collect()).collect()
}

/// The squares of a block. The row beside each one says how much of it goes
/// into each row of the matrix times the basis.
type Parts = Vec<(Square, Vec<Q>)>;

/// None if some number is irrational.
fn parts(block: &SquareBlock, names: &[String], left: &mut usize) -> Result<Option<Parts>> {
    let (basis, gram) = read(block, names)?;
    let Some(gram) = matrix(&gram, rational) else {
        return Ok(None);
    };
    let mut out = vec![];
    for (by, row) in split(&Rationals, gram, left)? {
        super::spend(left, basis.len())?;
        let mut form = Poly::default();
        row.iter().zip(&basis).for_each(|(c, b)| form.combine(b, c));
        let shares = row.iter().map(|c| c * &by).collect();
        let rows = block.rows.clone();
        out.push((Square { by, rows, form }, shares));
    }
    Ok(Some(out))
}

fn irrational() -> String {
    refused("a proof with irrational numbers")
}

struct Writer {
    stage: Stage,
    /// The rows of the question, and then the rows that were found.
    claims: Vec<Claim>,
    /// The proofs of the rows of the question.
    paths: Vec<String>,
    /// The row of which a power is the objective.
    squared: Option<usize>,
    /// The row of the question behind each row of the statement, and how many
    /// times larger it is.
    least: Vec<Option<(usize, Q)>>,
    equal: Vec<Option<(usize, Q)>>,
    apart: Vec<Option<(usize, Q)>>,
    sources: Vec<Source>,
    /// The present name of each unknown that is left.
    names: Vec<Option<String>>,
    places: Vec<(usize, Tree)>,
    turned: Option<Turned>,
    /// From where the last identity measures these unknowns after a turn.
    origin: Vec<(usize, Q)>,
    aim: Aim,
    numbers: Numbers,
    data: String,
    script: String,
}

/// What is to be shown: this expression is not negative, or it is zero.
struct Aim {
    name: String,
    tree: Tree,
    /// How many unknowns had another expression when it was stated.
    since: usize,
    fixed: bool,
    /// The lemma that gives the relation that the question asks for.
    how: &'static str,
    /// The best value of the objective of the statement, in the roots.
    worth: Poly,
}

impl Writer {
    fn path(&self, claim: usize) -> String {
        match self.paths.get(claim) {
            Some(path) => path.clone(),
            None => format!("h{claim}"),
        }
    }

    fn proof(&self, claim: usize) -> String {
        let how = match self.claims[claim].kind {
            Kind::Least(true) => "wide",
            Kind::Least(false) => "gap",
            _ => "level",
        };
        format!("({how} {})", self.path(claim))
    }

    /// An expression that was stated after `since` replacements, after all
    /// of the first `at`.
    fn present(name: &str, since: usize, at: usize) -> String {
        match since {
            0 => format!("(.after {name} at{at})"),
            n => format!("(.after {name} (at{at}.drop {n}))"),
        }
    }

    /// The rows after the steps so far.
    fn known(&self) -> Result<Known> {
        // The checker itself puts in what follows a change of coordinates.
        let at = self.turned.as_ref().map_or(self.places.len(), |t| t.at);
        let row = |(claim, k): &(usize, Q), more: &Q, poly: &Poly| {
            let own = &self.claims[*claim];
            let (by, degree) = after(&own.tree, &self.places[own.since..], self.names.len());
            Row {
                tree: Self::present(&format!("row{claim}"), own.since, at),
                proof: self.proof(*claim),
                by: k * more * by,
                degree,
                poly: poly.clone(),
            }
        };
        let s = &self.stage.s;
        let names = self.names.iter().enumerate();
        let names = names.filter_map(|(i, n)| Some((i, n.clone()?)));
        let mut known = Known {
            names: names.collect(),
            ..Known::default()
        };
        for (p, from) in s.least.iter().zip(&self.least) {
            known
                .least
                .push(from.as_ref().map(|f| row(f, &Q::one(), p)));
        }
        let [least, zero] = self.numbers.rows();
        for (p, from) in s.equal.iter().zip(&self.sources) {
            known.zero.push(match from {
                Source::Row(i) => self.equal[*i].as_ref().map(|f| row(f, &Q::one(), p)),
                Source::Root(r) => zero[*r].as_ref().and_then(|own| {
                    let by = &own.by * ratio(&own.poly, p)?;
                    let poly = p.clone();
                    Some(Row {
                        by,
                        poly,
                        ..own.clone()
                    })
                }),
                Source::Velocity(k) => {
                    let v = &self.turned.as_ref().ok_or(BAD)?.rest[*k];
                    let (by, degree) = after(v, &self.places[at..], self.names.len());
                    Some(Row {
                        tree: String::new(),
                        proof: String::new(),
                        by: by.into(),
                        degree,
                        poly: p.clone(),
                    })
                }
                Source::Opposite(a, u, b, v) => match &self.least[*a] {
                    None => None,
                    Some(f) => {
                        let mut out = row(f, u, p);
                        let tree = format!("(.sub (.num 0) {})", out.tree);
                        let square = Square {
                            by: v.recip(),
                            rows: vec![*b],
                            form: Poly::constant(Q::one()),
                        };
                        let other =
                            known.show(&tree, (&out.by, out.degree), &[square], &[], false)?;
                        out.proof = format!("(both {} {other})", out.proof);
                        Some(out)
                    }
                },
            });
        }
        known.least.extend(least);
        known.zero.extend(zero);
        Ok(known)
    }

    /// A multiple of the equation of a root. A row of the statement may be a
    /// multiple of it already.
    fn equation(&self, mut own: Zeros) -> Result<Zeros> {
        let root = own.rows[0];
        let named = |s: &Source| matches!(s, Source::Root(k) if *k == root);
        let equal = &self.stage.s.equal;
        own.rows = vec![match self.sources.iter().position(named) {
            None => equal.len() + root,
            Some(at) => {
                let row = self.numbers.known.zero[root].as_ref().ok_or(BAD)?;
                let more = ratio(&self.numbers.named(&row.poly), &equal[at]);
                own.by = own.by.scaled(&more.ok_or(BAD)?);
                at
            }
        }];
        Ok(own)
    }

    /// The squares and the multiples of equations in an identity.
    fn sums(
        &self,
        blocks: &[SquareBlock],
        equations: &[(usize, String)],
        left: &mut usize,
    ) -> Result<(Vec<Square>, Vec<Zeros>)> {
        let names = &self.stage.s.names;
        let (mut squares, mut zeros) = (vec![], vec![]);
        for (i, by) in equations {
            let (by, rows) = (Poly::read(by, names)?, vec![*i]);
            zeros.push(Zeros { by, rows });
        }
        for block in blocks {
            if let Some(own) = parts(block, names, left)? {
                squares.extend(own.into_iter().map(|x| x.0));
            } else {
                let own = self.irrational(block, left)?;
                squares.extend(own.0);
                zeros.extend(own.1);
            }
        }
        Ok((squares, zeros))
    }

    /// The squares of a block with irrational numbers. The bounds of the roots
    /// show that none is negative, and multiples of their equations make up
    /// the difference to the matrix.
    fn irrational(
        &self,
        block: &SquareBlock,
        left: &mut usize,
    ) -> Result<(Vec<Square>, Vec<Zeros>)> {
        let (basis, gram) = read(block, &self.stage.s.names)?;
        let gram = matrix(&gram, |p| self.stage.number(p)).ok_or_else(irrational)?;
        self.completed((&block.rows, &basis), gram, left)
    }

    /// The same for a matrix of numbers.
    fn completed(
        &self,
        (rows, basis): (&[usize], &[Poly]),
        gram: Vec<Vec<Poly>>,
        left: &mut usize,
    ) -> Result<(Vec<Square>, Vec<Zeros>)> {
        let least = &self.stage.s.least;
        let mut factor = Poly::constant(Q::one());
        for r in rows {
            factor = factor.product(least.get(*r).ok_or(BAD)?, left)?;
        }
        let (mut squares, zeros) = self.numbers.completed((&factor, basis), gram, left)?;
        for own in &mut squares {
            let bounds = own.rows.iter().map(|r| least.len() + r);
            own.rows = rows.iter().copied().chain(bounds).collect();
        }
        let zeros = zeros.into_iter().map(|own| self.equation(own));
        Ok((squares, zeros.collect::<Result<_>>()?))
    }

    fn replace(&mut self, i: usize, by: Tree) {
        self.places.push((i, by));
        self.data += &format!(
            "def at{} : List (Nat × Tree) := {}\n",
            self.places.len(),
            definition(&self.places)
        );
    }

    /// Texts of the unknowns that are left.
    fn texts(&self) -> Vec<String> {
        self.names
            .iter()
            .map(|n| n.clone().unwrap_or_default())
            .collect()
    }

    fn index(&self, name: &str) -> Result<usize> {
        let i = self.stage.s.names.iter().position(|n| n == name);
        i.ok_or_else(|| BAD.into())
    }

    /// Give an unknown as a new one plus this.
    fn shift(&mut self, i: usize, by: &Tree) -> Result<()> {
        let (k, text) = (self.places.len(), by.text(&self.texts())?);
        let old = self.names[i].replace(format!("w{i}")).ok_or(BAD)?;
        self.script += &format!("    obtain ⟨w{i}, s{k}⟩ := shift {old} {text}\n    subst s{k}\n");
        self.replace(i, Tree::both('+', &Tree::Unknown(i), by));
        Ok(())
    }

    /// A new row for later steps. These names stand for the unknowns.
    fn state(
        &mut self,
        (a, b, kind): (&Tree, &Tree, Kind),
        names: &[String],
        shown: &str,
    ) -> Result<()> {
        let (k, since) = (self.claims.len(), self.places.len());
        let (own, bound) = (a.text(names)?, b.text(names)?);
        let text = match kind {
            Kind::Least(false) => format!("{bound} ≤ {own}"),
            Kind::Least(true) => format!("{bound} < {own}"),
            Kind::Apart => format!("{own} ≠ {bound}"),
            Kind::Equal => format!("{own} = {bound}"),
        };
        self.script += &format!("    have h{k} : {text} := {shown}\n");
        let tree = Tree::both('-', a, b);
        self.data += &format!("def row{k} : Tree := {}\n", tree.data());
        self.claims.push(Claim {
            text,
            flat: String::new(),
            tree,
            kind,
            since,
        });
        Ok(())
    }

    /// A new row of the statement and its proof.
    fn add(&mut self, p: &Poly, kind: Kind, shown: &str) -> Result<()> {
        let k = self.claims.len();
        self.script += &format!("    have m{k} := {shown}\n");
        let (own, zero, names) = (tree(p, 0), Tree::Number(Int::zero()), self.texts());
        self.state((&own, &zero, kind), &names, &format!("m{k}"))
    }

    /// Every one of these squares is minus the others, so it is zero. The new
    /// equations are sums of their roots.
    fn vanish(
        &mut self,
        squares: &[SquareBlock],
        equations: &[(usize, String)],
        left: &mut usize,
    ) -> Result<Vec<(Poly, String)>> {
        let (known, s) = (self.known()?, &self.stage.s);
        let (mut all, mut sums) = (vec![], vec![]);
        for block in squares {
            let own = parts(block, &s.names, left)?.ok_or_else(irrational)?;
            for i in 0..block.basis.len() {
                let share = |(k, x): (usize, &(Square, Vec<Q>))| (all.len() + k, x.1[i].clone());
                let sum: Vec<_> = own.iter().enumerate().map(share).collect();
                sums.push(sum);
            }
            all.extend(own.into_iter().map(|x| x.0));
        }
        let mut roots = Known {
            names: known.names.clone(),
            ..Known::default()
        };
        for (k, own) in all.iter().enumerate() {
            let mut factor = Poly::constant(own.by.recip());
            for r in &own.rows {
                factor = factor.product(s.least.get(*r).ok_or(BAD)?, left)?;
            }
            let others = all.iter().enumerate().filter(|x| x.0 != k);
            let others: Vec<_> = others
                .map(|(_, o)| Square {
                    by: &o.by / &own.by,
                    rows: [&o.rows[..], &own.rows].concat(),
                    form: o.form.clone(),
                })
                .collect();
            let mut zeros = vec![];
            for (i, by) in equations {
                zeros.push(Zeros {
                    by: Poly::read(by, &s.names)?.product(&factor, left)?,
                    rows: vec![*i],
                });
            }
            let poly = own.form.product(&factor.scaled(&own.by), left)?;
            let root = tree(&poly, 0);
            let minus = Tree::both(
                '-',
                &Tree::Number(Int::zero()),
                &Tree::both('*', &root, &root),
            );
            let (by, degree) = measure(&minus, &[]);
            let shown = known.show(&minus.data(), (&by.into(), degree), &others, &zeros, false)?;
            let proof = format!("n{}_{k}", self.claims.len());
            self.script += &format!("    have {proof} := flat {shown}\n");
            let (by, degree) = measure(&root, &[]);
            roots.zero.push(Some(Row {
                tree: root.data(),
                proof,
                by: by.into(),
                degree,
                poly,
            }));
        }
        let mut out = vec![];
        for sum in sums {
            let mut p = Poly::default();
            let mut zeros = vec![];
            for (k, c) in sum.into_iter().filter(|x| !x.1.is_zero()) {
                p.combine(&roots.zero[k].as_ref().ok_or(BAD)?.poly, &c);
                zeros.push(Zeros {
                    by: Poly::constant(c),
                    rows: vec![k],
                });
            }
            if p.is_zero() {
                continue;
            }
            // The equation is kept as it is scaled there.
            let unit = ratio(&p.primitive(), &p).ok_or(BAD)?;
            zeros.iter_mut().for_each(|z| z.by = z.by.scaled(&unit));
            let p = p.primitive();
            let claim = Tree::both('-', &tree(&p, 0), &Tree::Number(Int::zero()));
            let (by, degree) = measure(&claim, &[]);
            let shown = roots.show(&claim.data(), (&by.into(), degree), &[], &zeros, true)?;
            out.push((p, shown));
        }
        Ok(out)
    }

    fn step(&mut self, step: &Step, left: &mut usize) -> Result<()> {
        let turned = self.turned.is_some();
        let goes = matches!(
            step,
            Step::Solve { .. } | Step::Root { .. } | Step::Express { .. } | Step::Shift { .. }
        );
        if turned && !goes {
            return Err(refused("this order of steps"));
        }
        match step {
            Step::Turn { weights, moves } => self.turn(weights, moves, left)?,
            Step::Scale { .. } | Step::Sort { .. } => self.renew(step, left)?,
            Step::Solve { equation, .. } if turned => {
                let known = self.known()?;
                let row = self.stage.s.equal.get(*equation).ok_or(BAD)?.clone();
                self.stage.apply(step.clone(), left)?;
                let (i, by) = self.stage.solved.last().ok_or(BAD)?.clone();
                let c = row.get(Monomial::power(i, 1));
                let by = tree(&by, 0);
                self.places.push((i, by.clone()));
                let solved = Solved {
                    known,
                    unknown: i,
                    by,
                    equation: Zeros {
                        by: Poly::constant(c.recip()),
                        rows: vec![*equation],
                    },
                };
                self.turned.as_mut().ok_or(BAD)?.solved.push(solved);
            }
            Step::Opposite { first, second } => {
                let unit = |i: &usize| {
                    let p = self.stage.s.least.get(*i)?;
                    ratio(p, &p.primitive())
                };
                let (u, v) = unit(first).zip(unit(second)).ok_or(BAD)?;
                self.sources.push(Source::Opposite(*first, u, *second, v));
                self.stage.apply(step.clone(), left)?;
            }
            Step::Solve { equation, .. } => {
                let known = self.known()?;
                let row = self.stage.s.equal.get(*equation).ok_or(BAD)?.clone();
                self.stage.apply(step.clone(), left)?;
                let (i, by) = self.stage.solved.last().ok_or(BAD)?.clone();
                let c = row.get(Monomial::power(i, 1));
                let by = tree(&by, 0);
                let claim = Tree::both('-', &Tree::Unknown(i), &by);
                let (unit, degree) = measure(&claim, &[]);
                let zeros = Zeros {
                    by: Poly::constant(c.recip()),
                    rows: vec![*equation],
                };
                let shown =
                    known.show(&claim.data(), (&unit.into(), degree), &[], &[zeros], true)?;
                let (name, text) = (self.names[i].take().ok_or(BAD)?, by.text(&self.texts())?);
                let k = self.places.len();
                self.script += &format!("    have e{k} := eq {shown}\n    have s{k} : {name} = {text} := e{k}\n    subst s{k}\n");
                self.replace(i, by);
            }
            Step::Express { .. } => self.stage.apply(step.clone(), left)?,
            Step::Shift { from } if turned => {
                // Only the last identity counts from here.
                for (n, c) in from {
                    self.origin.push((self.index(n)?, number(c)?));
                }
            }
            Step::Shift { from } => {
                for (n, c) in from {
                    self.shift(self.index(n)?, &Tree::number(&number(c)?))?;
                }
                self.stage.apply(step.clone(), left)?;
            }
            Step::Slide { unknown, direction } => {
                self.stage.apply(step.clone(), left)?;
                // No row depends on the unknown once the others move with it.
                let i = self.index(unknown)?;
                let along = number(&direction[unknown])?;
                for (n, c) in direction.iter().filter(|x| x.0 != unknown) {
                    let c = Tree::number(&(number(c)? / &along));
                    let by = Tree::both('*', &c, &Tree::Unknown(i));
                    self.shift(self.index(n)?, &by)?;
                }
            }
            Step::Square { row } | Step::Power { row, .. } => {
                self.squared = Some(*row);
                self.stage.apply(step.clone(), left)?;
            }
            Step::Vanish { squares, equations } => {
                let found = self.vanish(squares, equations, left)?;
                let before = self.stage.s.equal.len();
                self.stage.apply(step.clone(), left)?;
                let new = self.stage.s.equal[before..].to_vec();
                for p in new {
                    let shown = found.iter().find(|x| x.0 == p).ok_or(BAD)?;
                    self.sources.push(Source::Row(self.equal.len()));
                    self.equal.push(Some((self.claims.len(), Q::one())));
                    self.add(&p, Kind::Equal, &format!("eq {}", shown.1))?;
                }
            }
            Step::Floor {
                squares, equations, ..
            } => {
                let known = self.known()?;
                let (squares, zeros) = self.sums(squares, equations, left)?;
                self.stage.apply(step.clone(), left)?;
                let p = self.stage.s.least.last().ok_or(BAD)?.clone();
                let own = Tree::both('-', &tree(&p, 0), &Tree::Number(Int::zero()));
                let (by, degree) = measure(&own, &[]);
                let size = (&by.into(), degree);
                let shown = known.show(&own.data(), size, &squares, &zeros, false)?;
                self.least.push(Some((self.claims.len(), Q::one())));
                self.add(&p, Kind::Least(false), &format!("le {shown}"))?;
            }
            Step::Root { .. } => {
                self.stage.apply(step.clone(), left)?;
                let i = self.stage.s.names.len() - 1;
                let r = i - self.numbers.known.from;
                // The roots have their numbers in the order of the steps.
                if self.stage.named.get(&r) != Some(&i) {
                    return Err(refused("this order of steps"));
                }
                self.sources.push(Source::Root(r));
            }
            Step::Inverse { strict, row } => {
                let i = self.stage.s.names.len();
                if i != self.names.len() {
                    return Err(refused("this order of steps"));
                }
                let (claim, k) = if *strict {
                    let &(claim, ref k) = self
                        .least
                        .get(*row)
                        .and_then(Option::as_ref)
                        .ok_or_else(|| refused("a row of another form"))?;
                    if self.claims[claim].kind != Kind::Least(true) || !k.is_positive() {
                        return Err(refused("a row of another form"));
                    }
                    (claim, k.clone())
                } else {
                    let &(claim, ref k) = self
                        .apart
                        .get(*row)
                        .and_then(Option::as_ref)
                        .ok_or_else(|| refused("a row of another form"))?;
                    if self.claims[claim].kind != Kind::Apart || k.is_zero() {
                        return Err(refused("a row of another form"));
                    }
                    (claim, k.clone())
                };
                let p = if *strict {
                    self.stage.s.least.get(*row).ok_or(BAD)?.clone()
                } else {
                    self.stage.s.apart.get(*row).ok_or(BAD)?.clone()
                };
                let known = self.known()?;
                let own_claim = &self.claims[claim];
                let at = self.places.len();
                let r_data = Self::present(&format!("row{claim}"), own_claim.since, at);
                let (r_by, r_deg) = after(
                    &own_claim.tree,
                    &self.places[own_claim.since..],
                    self.names.len(),
                );
                let p_tree = tree(&p, 0);
                let (p_by, p_deg) = measure(&p_tree, &[]);
                let num = k.numer().clone();
                let den = k.denom().clone();
                let diff_by = (p_by * &den).lcm(&r_by);
                let diff_deg = p_deg.max(r_deg);
                let diff_data = if *strict {
                    format!(
                        "(.sub (.mul (.over (.num (({} + 1 : Nat) : Int)) {}) {}) {r_data})",
                        &num - Int::one(),
                        &den - Int::one(),
                        p_tree.data()
                    )
                } else {
                    format!(
                        "(.sub (.mul (.over (.num ({num})) {}) {}) {r_data})",
                        &den - Int::one(),
                        p_tree.data()
                    )
                };
                let he = known.show(&diff_data, (&diff_by.into(), diff_deg), &[], &[], true)?;
                let path = self.path(claim);
                let t_name = format!("t{i}");
                self.stage.apply(step.clone(), left)?;
                self.names.push(Some(t_name.clone()));
                let eq_idx = self.claims.len();
                let inv_eq = Tree::both('*', &Tree::Unknown(i), &p_tree);
                let one = Tree::Number(Int::one());
                let names = self.texts();
                if *strict {
                    let pos_idx = eq_idx + 1;
                    self.script += &format!(
                        "    obtain ⟨{t_name}, m{eq_idx}, m{pos_idx}⟩ := undone_pos_ratio {he} (rise {path})\n"
                    );
                    self.state((&inv_eq, &one, Kind::Equal), &names, &format!("m{eq_idx}"))?;
                    self.sources.push(Source::Row(self.equal.len()));
                    self.equal.push(Some((eq_idx, Q::one())));
                    let zero = Tree::Number(Int::zero());
                    self.state(
                        (&Tree::Unknown(i), &zero, Kind::Least(true)),
                        &names,
                        &format!("m{pos_idx}"),
                    )?;
                    self.least.push(Some((pos_idx, Q::one())));
                } else {
                    self.script += &format!(
                        "    obtain ⟨{t_name}, m{eq_idx}⟩ := undone_ratio {he} (apart {path})\n"
                    );
                    self.state((&inv_eq, &one, Kind::Equal), &names, &format!("m{eq_idx}"))?;
                    self.sources.push(Source::Row(self.equal.len()));
                    self.equal.push(Some((eq_idx, Q::one())));
                }
            }
            Step::Sign {
                equation,
                row,
                unknown,
            } => self.sign(step, (*equation, *row, unknown), left)?,
        }
        Ok(())
    }
}

impl Writer {
    /// The last identity, and the end of the proof.
    fn close(
        self,
        squares: Vec<Square>,
        mut zeros: Vec<Zeros>,
        limit: &str,
        left: &mut usize,
    ) -> Result<Part> {
        if zeros.iter().any(|z| z.rows.is_empty()) || self.aim.fixed && !squares.is_empty() {
            return Err(BAD.into());
        }
        let (count, fixed) = (self.numbers.known.from, self.aim.fixed);
        let mut least = self.aim.worth.clone();
        if let Some((c, d)) = &self.stage.squared {
            least = least.scaled(c);
            least.add(Monomial::ONE, d.clone());
            // The identity has the power of this number in lowest terms.
            let power =
                (1..self.stage.power).try_fold(least.clone(), |p, _| p.product(&least, left));
            let taken = self.numbers.reduce(power?, left)?.1;
            for own in taken {
                let by = self.numbers.named(&own.by).scaled(&-Q::one());
                zeros.push(self.equation(Zeros { by, ..own })?);
            }
        }
        let known = self.known()?;
        let (at, start) = match &self.turned {
            Some(t) => (t.at, &t.before),
            None => (self.places.len(), &known),
        };
        let aim = &self.aim;
        let own = if aim.how == "impossible" {
            aim.name.clone()
        } else {
            Writer::present(&aim.name, aim.since, at)
        };
        // The last identity, for a tree with the unknowns after so many places.
        let last = |own: &str, t: &Tree, since: usize| match &self.turned {
            Some(_) if fixed => Err(refused("this order of steps")),
            Some(turn) => self.rests(turn, (own, t, since), &squares, &zeros, limit),
            None => {
                let (by, degree) = after(t, &self.places[since..], count.max(self.names.len()));
                known.show(own, (&by.into(), degree), &squares, &zeros, fixed)
            }
        };
        let bounded = if let Some(row) = self.squared {
            // The row and its least value, by their powers.
            let (c, _) = self.stage.squared.clone().ok_or(BAD)?;
            let one = Poly::constant(Q::one());
            let row_of = start.least[row].as_ref();
            let row_of = row_of.ok_or_else(|| refused("a row of another form"))?;
            let (a, b) = (tree(&row_of.poly, 0), tree(&least, self.numbers.known.from));
            let power = |t: &Tree| Tree::Power(t.clone().into(), self.stage.power);
            let single = |by: Q, rows: Vec<usize>| Square {
                by,
                rows,
                form: one.clone(),
            };
            let (by, degree) = measure(&a, &[]);
            let itself = [single(Q::one(), vec![row])];
            let first = start.show(&a.data(), (&by.into(), degree), &itself, &[], false)?;
            let powers = Tree::both('-', &power(&a), &power(&b));
            let second = last(&powers.data(), &powers, at)?;
            let gap = Tree::both('-', &a, &b);
            let (unit, top) = measure(&gap, &[]);
            let above = Known {
                names: start.names.clone(),
                least: vec![Some(Row {
                    tree: gap.data(),
                    proof: format!("(above {first} {second})"),
                    by: unit.into(),
                    degree: top,
                    poly: Poly::default(),
                })],
                ..Known::default()
            };
            let all = [single(c.recip(), vec![0])];
            let (by, degree) = after(&aim.tree, &self.places[aim.since..at], count);
            above.show(&own, (&by.into(), degree), &all, &[], false)?
        } else {
            last(&own, &aim.tree, aim.since)?
        };
        let script = format!(
            "{}    have g := {} {bounded}\n    exact g\n",
            self.script, aim.how
        );
        Ok(Part {
            data: self.data,
            script,
        })
    }
}

/// Roots of polynomials, with bounds and equations. Their numbers follow those
/// of the unknowns of a question.
#[derive(Clone)]
pub(in crate::goal) struct Numbers {
    field: Field,
    bounds: Vec<Option<(Q, Q)>>,
    known: Known,
    names: Vec<String>,
    data: String,
    script: String,
    /// The roots as premises of another theorem, and as arguments for it.
    premises: String,
    given: String,
}

impl Numbers {
    fn new(field: &Field, unknowns: &[String]) -> Self {
        let count = field.len();
        let names = unknowns.iter().cloned();
        Self {
            field: field.clone(),
            bounds: vec![None; count],
            known: Known {
                from: unknowns.len(),
                least: vec![None; 2 * count],
                zero: vec![None; count],
                ..Known::default()
            },
            names: names.chain((0..count).map(|r| format!("z{r}"))).collect(),
            data: String::new(),
            script: String::new(),
            premises: String::new(),
            given: String::new(),
        }
    }

    /// The names of the unknowns and of the roots that are there.
    fn present(&self) -> Vec<(usize, String)> {
        let all = self.obtained().into_iter().enumerate();
        all.filter_map(|(i, n)| Some((i, n?))).collect()
    }

    /// The same roots, for a part of the proof that may need more.
    fn further(&self) -> Self {
        Self {
            data: String::new(),
            script: String::new(),
            ..self.clone()
        }
    }

    /// A number in terms of the unknowns that stand for the roots.
    fn named(&self, p: &Poly) -> Poly {
        let own = |m: &Monomial| {
            let power = |n: Monomial, (r, k)| n.times(Monomial::power(self.known.from + r, k));
            m.powers().fold(Monomial::ONE, power)
        };
        Poly(p.0.iter().map(|(m, c)| (own(m), c.clone())).collect())
    }

    /// The bounds and equations of the roots as rows about these unknowns.
    fn rows(&self) -> [Vec<Option<Row>>; 2] {
        let own = |row: &Row| Row {
            poly: self.named(&row.poly),
            ..row.clone()
        };
        let all = |rows: &[Option<Row>]| rows.iter().map(|r| r.as_ref().map(own)).collect();
        [all(&self.known.least), all(&self.known.zero)]
    }

    /// Obtain all roots that this number needs, earlier ones first.
    fn need(&mut self, p: &Poly, left: &mut usize) -> Result<()> {
        for r in (0..self.field.len()).filter(|r| p.uses(*r)) {
            if self.bounds[r].is_none() {
                for c in self.field.equation(r).to_vec() {
                    self.need(&c, left)?;
                }
                self.root(r, left)?;
            }
        }
        Ok(())
    }

    /// Roots of the best value as the theorem describes them, and the proofs.
    fn facts(&self, left: &mut usize) -> Result<(Vec<String>, Vec<String>)> {
        let stated = |proof: &str| format!("(by have g := {proof}; exact g)");
        let (mut texts, mut shown, roots) = (vec![], vec![], self.point(&[]));
        for r in (0..self.bounds.len()).filter(|r| self.bounds[*r].is_some()) {
            let (low, high) = self.field.between(r);
            let x = Tree::Unknown(self.known.from + r);
            let mut ends = vec![(Tree::number(low), x.clone())];
            ends.extend(high.map(|high| (x.clone(), Tree::number(high))));
            for (a, b) in ends {
                texts.push(format!(
                    "{} ≤ {}",
                    a.text(&self.names)?,
                    b.text(&self.names)?
                ));
                let gap = Tree::both('-', &b, &a);
                let own = (&gap.data()[..], &gap);
                let least = Kind::Least(false);
                shown.push(stated(&self.claim(own, least, &roots, left)?));
            }
            let d = self.field.equation(r).len() as u32 - 1;
            let mut rest = Poly::default();
            for (k, c) in self.field.equation(r)[..d as usize].iter().enumerate() {
                let power = Poly::term(Monomial::power(r, k as u32), -Q::one());
                rest.combine(&c.product(&power, left)?, &Q::one());
            }
            let (a, b) = (Tree::Power(x.into(), d), tree(&rest, self.known.from));
            texts.push(format!(
                "{} = {}",
                a.text(&self.names)?,
                b.text(&self.names)?
            ));
            let gap = Tree::both('-', &a, &b);
            let own = (&gap.data()[..], &gap);
            shown.push(stated(&self.claim(own, Kind::Equal, &roots, left)?));
        }
        Ok((texts, shown))
    }

    /// Products of distances from the bounds that have this sum, if the
    /// bounds show that it is not negative. A positive one also loses one
    /// part in the first number.
    fn positive(
        &self,
        p: &Poly,
        strict: bool,
        left: &mut usize,
    ) -> Result<Option<(Int, Vec<Square>)>> {
        let mut p = p.clone();
        for (r, bounds) in self.bounds.iter().enumerate() {
            let Some((low, _)) = bounds else { continue };
            let mut by = Poly::unknown(r);
            by.add(Monomial::ONE, low.clone());
            p = p.substitute(r, &by, left)?;
        }
        let one = Poly::constant(Q::one());
        let mut rest = p.get(Monomial::ONE);
        let mut out = vec![];
        for (m, c) in p.0.iter().filter(|t| t.0.degree() > 0) {
            let all: Vec<usize> = m
                .powers()
                .flat_map(|(r, k)| repeat_n(r, k as usize))
                .collect();
            let low = |all: &[usize]| all.iter().map(|r| 2 * r).collect::<Vec<_>>();
            if c.is_positive() {
                out.push(Square {
                    by: c.clone(),
                    rows: low(&all),
                    form: one.clone(),
                });
                continue;
            }
            // A product is at most the product of the widths, and falls
            // short of it by one distance after the other.
            let mut by = -c;
            for (j, r) in all.iter().enumerate().rev() {
                let mut rows = low(&all[..j]);
                rows.push(2 * r + 1);
                out.push(Square {
                    by: by.clone(),
                    rows,
                    form: one.clone(),
                });
                let (low, high) = self.bounds[*r].as_ref().ok_or(BAD)?;
                by *= high - low;
            }
            rest -= by;
        }
        if rest.is_negative() || strict && rest.is_zero() {
            return Ok(None);
        }
        let part = if strict {
            rest.recip().ceil().to_integer()
        } else {
            Int::one()
        };
        if strict {
            rest -= Q::new(Int::one(), part.clone());
        }
        if !rest.is_zero() {
            out.push(Square {
                by: rest,
                rows: vec![],
                form: one,
            });
        }
        Ok(Some((part, out)))
    }

    /// The value in terms of low powers of the roots, and the multiples of
    /// their equations that this takes away.
    fn reduce(&self, p: Poly, left: &mut usize) -> Result<(Poly, Vec<Zeros>)> {
        self.reduced(p, 0, left)
    }

    /// The same for a polynomial whose unknowns from this number on stand for
    /// the roots.
    fn reduced(&self, mut p: Poly, from: usize, left: &mut usize) -> Result<(Poly, Vec<Zeros>)> {
        let mut out = vec![];
        for r in (0..self.bounds.len()).rev() {
            let Some(row) = &self.known.zero[r] else {
                continue;
            };
            let named = (from > 0).then(|| self.named(&row.poly));
            let (row, i) = (named.as_ref().unwrap_or(&row.poly), from + r);
            let d = self.field.equation(r).len() as u32 - 1;
            let sign = row.get(Monomial::power(i, d));
            let mut all = Poly::default();
            while let Some(k) = p.0.keys().map(|m| m.get(i)).max().filter(|k| *k >= d) {
                let mut by = Poly::default();
                for (m, c) in p.0.iter().filter(|t| t.0.get(i) == k) {
                    by.add(m.over(Monomial::power(i, d)), c / &sign);
                }
                p = p.minus(&by.product(row, left)?);
                all.combine(&by, &Q::one());
            }
            if !all.is_zero() {
                out.push(Zeros {
                    by: all,
                    rows: vec![r],
                });
            }
        }
        Ok((p, out))
    }

    /// Squares with this matrix, in terms of the roots.
    fn split(&self, a: Vec<Vec<Poly>>, left: &mut usize) -> Result<Split<Poly>> {
        let Some(a) = matrix(&a, rational) else {
            let named = (0..self.field.len()).collect();
            let by = Extension::new(self.field.clone(), named).ok_or_else(irrational)?;
            return split(&by, a, left);
        };
        let own = |(by, row): (Q, Vec<Q>)| {
            let row = row.into_iter().map(Poly::constant).collect();
            (Poly::constant(by), row)
        };
        Ok(split(&Rationals, a, left)?.into_iter().map(own).collect())
    }

    /// The same as squares of these forms, times a factor. The bounds of the
    /// roots show that none is negative, and multiples of their equations make
    /// up the difference to the matrix.
    fn completed(
        &self,
        (factor, basis): (&Poly, &[Poly]),
        mut rest: Vec<Vec<Poly>>,
        left: &mut usize,
    ) -> Result<(Vec<Square>, Vec<Zeros>)> {
        let row = |r: &Vec<Poly>| r.iter().map(|x| self.field.reduce(x.clone())).collect();
        let mut squares = vec![];
        for (pivot, row) in self.split(rest.iter().map(row).collect(), left)? {
            let mut form = Poly::default();
            for (c, b) in row.iter().zip(basis) {
                form.combine(&self.named(c).product(b, left)?, &Q::one());
            }
            let (_, own) = self.positive(&pivot, false, left)?.ok_or_else(irrational)?;
            squares.extend(own.into_iter().map(|own| Square {
                form: form.clone(),
                ..own
            }));
            for (line, c) in rest.iter_mut().zip(&row) {
                let c = pivot.product(c, left)?;
                for (x, d) in line.iter_mut().zip(&row) {
                    x.combine(&c.product(d, left)?, &-Q::one());
                }
            }
        }
        let mut sums = vec![Poly::default(); self.field.len()];
        for (line, a) in rest.into_iter().zip(basis) {
            let a = a.product(factor, left)?;
            for (x, b) in line.into_iter().zip(basis) {
                for z in self.vanishing(x, left)? {
                    let by = self.named(&z.by).product(b, left)?;
                    sums[z.rows[0]].combine(&by.product(&a, left)?, &Q::one());
                }
            }
        }
        let zeros = sums.into_iter().enumerate().filter(|x| !x.1.is_zero());
        let zeros = zeros.map(|(r, by)| Zeros { by, rows: vec![r] });
        Ok((squares, zeros.collect()))
    }

    /// The multiples of equations that make up a number that is zero.
    fn vanishing(&self, p: Poly, left: &mut usize) -> Result<Vec<Zeros>> {
        let (none, zeros) = self.reduce(p, left)?;
        none.is_zero().then_some(zeros).ok_or_else(|| BAD.into())
    }

    fn root(&mut self, r: usize, left: &mut usize) -> Result<()> {
        let (from, count) = (self.known.from, self.field.len());
        // Bounds of a root have to be narrower than those of later ones.
        let (low, high) = self.field.bounds(r, 24 * (count - r) as u64);
        let mut row = Poly::default();
        for c in self.field.equation(r).iter().rev() {
            row = row.scaled(&low);
            row.combine(c, &Q::one());
        }
        let up = if self.field.sign(&row) == Some(Ordering::Greater) {
            -Q::one()
        } else {
            Q::one()
        };
        let equation: Vec<Poly> = self
            .field
            .equation(r)
            .iter()
            .map(|c| c.scaled(&up))
            .collect();
        let trees: Vec<Tree> = equation.iter().map(|c| tree(c, from)).collect();
        let texts = trees
            .iter()
            .map(|t| t.text(&self.names))
            .collect::<Result<Vec<_>>>()?;
        let list: Vec<_> = trees.iter().map(Tree::data).collect();
        self.data += &format!("def root{r} : List Tree := [{}]\n", list.join(", "));

        let zero = Tree::Number(Int::zero());
        let (a, b) = (Tree::number(&low), Tree::number(&high));
        let mut signs = vec![];
        for (at, sign) in [(&a, -Q::one()), (&b, Q::one())] {
            let mut p = Poly::default();
            for c in equation.iter().rev() {
                p = p.scaled(if sign.is_positive() { &high } else { &low });
                p.combine(c, &sign);
            }
            let squares = self.positive(&p, false, left)?;
            let (_, squares) = squares.ok_or_else(|| refused("this example"))?;
            let own = Tree::both('-', &zero, &series(&trees, at));
            let (by, degree) = measure(&own, &[]);
            let own = format!("(series root{r} {})", at.data());
            let own = if sign.is_positive() {
                format!("(.sub {own} (.num 0))")
            } else {
                format!("(.sub (.num 0) {own})")
            };
            signs.push(
                self.known
                    .show(&own, (&by.into(), degree), &squares, &[], false)?,
            );
        }
        let width = Tree::both('-', &b, &a);
        let square = Square {
            by: &high - &low,
            rows: vec![],
            form: Poly::constant(Q::one()),
        };
        let by = measure(&width, &[]).0.into();
        let ordered = self
            .known
            .show(&width.data(), (&by, 0), &[square], &[], false)?;
        signs.push(ordered);
        for (name, shown) in ["a", "b", "c"].iter().zip(&signs) {
            self.script += &format!("    have {name}{r} := le {shown}\n");
        }
        let (texts, start, end) = (texts.join(", "), a.text(&[])?, b.text(&[])?);
        self.script += &format!(
            "    obtain ⟨z{r}, low{r}, high{r}, zero{r}⟩ := roots [{texts}] {start} {end} c{r} a{r} b{r}\n"
        );
        self.premises += &format!(
            " (z{r} : K) (low{r} : {start} ≤ z{r}) (high{r} : z{r} ≤ {end}) (zero{r} : value [{texts}] z{r} = 0)"
        );
        self.given += &format!(" z{r} low{r} high{r} zero{r}");

        let x = Tree::Unknown(from + r);
        for (i, (a, b, name)) in [(&a, &x, "low"), (&x, &b, "high")].iter().enumerate() {
            let own = Tree::both('-', b, a);
            let (sign, end) = [(Q::one(), -&low), (-Q::one(), high.clone())][i].clone();
            let mut poly = Poly::unknown(r).scaled(&sign);
            poly.add(Monomial::ONE, end);
            self.known.least[2 * r + i] = Some(Row {
                tree: own.data(),
                // Lean completes the numbers of a list last, and only then
                // can it compare them.
                proof: format!("(by exact gap {name}{r})"),
                by: measure(&own, &[]).0.into(),
                degree: 1,
                poly,
            });
        }
        let mut poly = Poly::default();
        for (k, c) in equation.iter().enumerate() {
            poly.combine(
                &c.times(&Poly::term(Monomial::power(r, k as u32), Q::one())),
                &Q::one(),
            );
        }
        let (by, degree) = measure(&series(&trees, &x), &[]);
        self.known.zero[r] = Some(Row {
            tree: format!("(series root{r} {})", x.data()),
            proof: format!("zero{r}"),
            by: by.into(),
            degree,
            poly,
        });
        self.known.names.push((from + r, format!("z{r}")));
        self.known.names.sort_unstable();
        self.bounds[r] = Some((low, high));
        Ok(())
    }

    /// The names of the unknowns and of the roots that are there.
    fn obtained(&self) -> Vec<Option<String>> {
        let of = |(i, n): (usize, &String)| {
            let there = i < self.known.from || self.bounds[i - self.known.from].is_some();
            there.then(|| n.clone())
        };
        self.names.iter().enumerate().map(of).collect()
    }

    /// The values of the unknowns, and the roots.
    fn point(&self, x: &[Poly]) -> Vec<Poly> {
        let roots = (0..self.bounds.len()).map(Poly::unknown);
        let mut all = x.to_vec();
        all.resize(self.known.from, Poly::default());
        all.into_iter().chain(roots).collect()
    }

    /// The names of the unknowns and of the roots that are there.
    pub(super) fn all(&self) -> (Vec<String>, &[(usize, String)]) {
        (self.names.clone(), &self.known.names)
    }

    /// A number of the roots as a tree, and proofs that it is above zero and
    /// has this power. They call it `name`, among unknowns with these names.
    pub(super) fn power(
        &self,
        names: &[(usize, String)],
        (name, number): (&str, &Poly),
        (e, q): (u32, &Q),
        left: &mut usize,
    ) -> Result<[String; 3]> {
        let mut own = self.further();
        own.known.names = names.to_vec();
        let (number, roots) = (tree(number, self.known.from), own.point(&[]));
        let above = Tree::both('-', &number, &Tree::Number(Int::zero()));
        let text = format!("(.sub {name} (.num 0))");
        let above = own.claim((&text, &above), Kind::Least(true), &roots, left)?;
        let power = Tree::Power(number.clone().into(), e);
        let power = Tree::both('-', &power, &Tree::number(q));
        let text = format!("(.sub (.pow {name} {e}) (.num ({q} : Nat)))");
        let power = own.claim((&text, &power), Kind::Equal, &roots, left)?;
        Ok([number.data(), above, power])
    }

    /// How an expression compares with zero at such a point: a gap that a
    /// strict one leaves, squares and equations, and the measure of all.
    fn compared(
        &self,
        tree: &Tree,
        kind: Kind,
        x: &[Poly],
        point: &[(usize, Tree)],
        left: &mut usize,
    ) -> Result<Compared> {
        let (p, zeros) = self.reduce(value(tree, x, left)?, left)?;
        let (by, degree) = after(tree, point, point.len());
        let (mut part, mut squares) = (Int::one(), vec![]);
        if kind != Kind::Equal {
            let strict = kind != Kind::Least(false);
            let own = self.positive(&p, strict, left)?;
            (part, squares) = own.ok_or_else(|| refused("this example"))?;
        } else if !p.is_zero() {
            return Err(BAD.into());
        }
        Ok(Compared {
            size: (by.lcm(&part).into(), degree),
            part,
            squares,
            zeros,
        })
    }

    /// A proof that a number is not negative.
    fn above(&self, own: &str, tree: &Tree, left: &mut usize) -> Result<String> {
        let (least, roots) = (Kind::Least(false), self.point(&[]));
        let c = self.compared(tree, least, &roots, &[], left)?;
        let size = (&c.size.0, c.size.1);
        self.known.show(own, size, &c.squares, &c.zeros, false)
    }

    /// The same as a proof.
    fn claim(
        &self,
        (own, tree): (&str, &Tree),
        kind: Kind,
        x: &[Poly],
        left: &mut usize,
    ) -> Result<String> {
        let c = self.compared(tree, kind, x, &[], left)?;
        let size = (&c.size.0, c.size.1);
        let (how, own) = match kind {
            Kind::Equal => ("eq", own.to_string()),
            Kind::Least(false) => ("le", own.to_string()),
            _ => (
                "lt",
                format!("(.sub {own} (.over (.num 1) {}))", &c.part - 1),
            ),
        };
        let equal = kind == Kind::Equal;
        let shown = (self.known).show(&own, size, &c.squares, &c.zeros, equal)?;
        Ok(format!("{how} {shown}"))
    }
}

/// The question as the theorem states it.
pub(in crate::goal) struct Question {
    pub claims: Vec<Claim>,
    /// Equations between factors of divisors and their inverses.
    pub inverses: Vec<Claim>,
    quotients: Vec<Divided>,
    /// The last claims are about these, one for each.
    factors: Vec<Factor>,
    /// Helper namespaces proving divisors nonzero by Positivstellensatz refutation.
    pub divs: String,
    /// The names of all unknowns. Those of inverses follow the declared ones.
    pub names: Vec<String>,
    /// How many are declared.
    count: usize,
    pub target: Tree,
    /// The best value, a number made from the roots of a field.
    pub worth: Poly,
    /// The roots that it needs.
    pub numbers: Numbers,
    pub best: Tree,
    task: Goal,
    /// The unknowns that have to be whole numbers.
    whole: Vec<usize>,
    /// Whether the unknowns are numbers of the field `Rat`.
    exact: bool,
}

impl Question {
    /// The rows and the objective in the order in which the question lists
    /// them. `exact` names the unknowns that are whole numbers or fractions,
    /// and `kept` has proofs about divisors.
    fn new(
        p: &Problem,
        exact: &[(usize, bool)],
        (field, worth): (&Field, Poly),
        kept: &[Kept],
        left: &mut usize,
    ) -> Result<Self> {
        let count = p.vars.len();
        let exact = match (0..count)
            .filter(|i| exact.iter().any(|e| e.0 == *i))
            .count()
        {
            0 => false,
            k if k == count => true,
            _ => return Err(refused("a bound for unknowns of two kinds")),
        };
        let rows = p.lean_rows()?;
        let mut names: Vec<_> = (0..count).map(|i| format!("v{i}")).collect();
        names.extend((0..rows.factors.len()).map(|i| format!("u{i}")));
        let inverses = rows.factors.iter().enumerate().map(|(i, f)| Claim {
            text: String::new(),
            flat: String::new(),
            tree: Tree::both(
                '-',
                &Tree::both('*', &Tree::Unknown(count + i), f),
                &Tree::Number(Int::one()),
            ),
            kind: Kind::Equal,
            since: 0,
        });
        let inverses = inverses.collect();
        let least = rows.least.into_iter();
        let least = least.map(|(a, b, strict)| (a, b, Kind::Least(strict)));
        let apart = rows.apart.into_iter().map(|(a, b)| (a, b, Kind::Apart));
        let equal = rows.equal.into_iter().map(|(a, b)| (a, b, Kind::Equal));
        let zero = Tree::Number(Int::zero());
        let factors = rows.factors.iter().cloned();
        let factors = factors.map(|f| (f, zero.clone(), Kind::Apart));
        let claim = |(a, b, kind): (Tree, Tree, Kind)| {
            let sign = match kind {
                Kind::Least(false) => "≤",
                Kind::Least(true) => "<",
                Kind::Apart => "≠",
                Kind::Equal => "=",
            };
            Ok(Claim {
                text: format!("{} {sign} {}", a.text(&names)?, b.text(&names)?),
                flat: format!("{} {sign} {}", a.flat(&names)?, b.flat(&names)?),
                tree: if kind == Kind::Equal {
                    Tree::both('-', &a, &b)
                } else {
                    Tree::both('-', &b, &a)
                },
                kind,
                since: 0,
            })
        };
        let claims = least.chain(apart).chain(equal).chain(factors).map(claim);
        let mut numbers = Numbers::new(field, &names);
        numbers.need(&worth, left)?;
        let mut out = Self {
            claims: claims.collect::<Result<_>>()?,
            inverses,
            quotients: rows.quotients,
            factors: vec![],
            divs: String::new(),
            target: rows.target.ok_or(BAD)?,
            best: tree(&worth, names.len()),
            worth,
            numbers,
            task: p.task,
            whole: rows.whole,
            exact,
            names,
            count,
        };
        out.signs(rows.factors, kept, left)?;
        Ok(out)
    }

    /// The declared unknowns.
    fn all(&self) -> String {
        self.names[..self.count].join(" ")
    }

    /// The unknowns that are whole numbers.
    fn integral(&self) -> Option<String> {
        let whole = self.whole.iter();
        let whole: Vec<_> = whole
            .map(|i| format!("{}.den = 1", self.names[*i]))
            .collect();
        (!whole.is_empty()).then(|| whole.join(" ∧ "))
    }

    fn given(&self) -> String {
        let all = self.listed(true);
        if all.is_empty() {
            "True".into()
        } else {
            all.join(" ∧ ")
        }
    }

    fn says(&self, side: Side) -> Result<String> {
        let names = &self.numbers.names;
        let (own, number) = (self.target.text(names)?, self.best.text(names)?);
        Ok(match side {
            Side::Least => format!("{number} ≤ {own}"),
            Side::Most => format!("{own} ≤ {number}"),
            Side::Equal => format!("{own} = {number}"),
            Side::Refute => "False".into(),
        })
    }
}

/// The proof of one row of a question that has this many, given `h`.
fn hypothesis(claim: usize, count: usize) -> String {
    let last = if claim + 1 == count { "" } else { ".1" };
    format!("h{}{last}", ".2".repeat(claim))
}

impl Question {
    /// The objective and the best value, the smaller one first.
    fn sides(&self) -> [&Tree; 2] {
        match self.task {
            Goal::Maximum => [&self.target, &self.best],
            _ => [&self.best, &self.target],
        }
    }

    /// How much worse the objective is than the best value, and how much
    /// better, for the checker.
    fn gaps(&self) -> [&'static str; 2] {
        let gaps = ["(.sub objective best)", "(.sub best objective)"];
        match self.task {
            Goal::Maximum => [gaps[1], gaps[0]],
            _ => gaps,
        }
    }

    /// The last step: the gap to the best value is the sum of these facts with
    /// their factors, and of multiples of known equations.
    fn last(&self, facts: Vec<(Row, Q)>, (known, zeros): (&Known, &[Zeros])) -> Result<String> {
        let one = |(i, (_, by)): (usize, &(Row, Q))| Square {
            by: by.clone(),
            rows: vec![i],
            form: Poly::constant(Q::one()),
        };
        let squares: Vec<_> = facts.iter().enumerate().map(one).collect();
        let known = Known {
            least: facts.into_iter().map(|f| Some(f.0)).collect(),
            ..known.clone()
        };
        let [a, b] = self.sides();
        let (by, degree) = measure(&Tree::both('-', b, a), &[]);
        let gap = self.gaps()[0];
        let shown = known.show(gap, (&by.into(), degree), &squares, zeros, false)?;
        Ok(format!("    have g := le {shown}\n    exact g\n"))
    }
}

/// A fact that the checker states itself, for the last step.
fn found(tree: String, name: &str, (by, degree): (Int, u64)) -> Row {
    Row {
        tree,
        proof: name.into(),
        by: by.into(),
        degree,
        poly: Poly::default(),
    }
}

/// Definitions that stand before the theorem, and lines of its proof.
#[derive(Default)]
pub(in crate::goal) struct Part {
    pub data: String,
    pub script: String,
}

/// The first half of the theorem: with these values of the unknowns every row
/// holds, and the target has its best value.
pub(in crate::goal) fn example(question: &Question, x: &[Poly], left: &mut usize) -> Result<Part> {
    // The roots of the best value are there already.
    let mut e = question.numbers.further();
    for p in x {
        e.need(p, left)?;
    }
    let count = x.len();
    let place: Vec<_> = x.iter().map(|p| tree(p, count)).enumerate().collect();
    // Roots stand for themselves.
    let roots = (count..e.names.len()).map(|i| (i, Tree::Unknown(i)));
    let list: Vec<_> = (place.iter().cloned().chain(roots))
        .map(|(i, t)| (i, t.data()))
        .collect();
    let list = branches(&list, "(.num 0)");
    e.data += &format!("def point : Lean.RArray Tree := {list}\n");
    let texts = place
        .iter()
        .map(|t| t.1.text(&e.names))
        .collect::<Result<Vec<_>>>()?;
    let x = &e.point(x)[..];
    // All rows are checked at once: inverses, the rows as the question lists
    // them, and the best value.
    let own = |(k, c): (usize, &Claim)| (format!("row{k}"), c.tree.clone(), c.kind);
    let (claims, inverses) = (question.claims.iter(), question.inverses.iter());
    let mut rows: Vec<_> = (claims.len()..).zip(inverses).map(own).collect();
    rows.extend((0..).zip(claims).map(own));
    let last = Tree::both('-', &question.target, &question.best);
    rows.push(("(.sub objective best)".into(), last, Kind::Equal));
    let (mut facts, mut used) = (vec![], Default::default());
    for (name, tree, kind) in rows {
        let negative = kind == Kind::Apart && {
            let p = e.field.reduce(value(&tree, x, left)?);
            e.field.sign(&p) == Some(Ordering::Less)
        };
        let tree = match &tree {
            Tree::Both(_, a, b) if negative => Tree::both('-', b, a),
            _ => tree,
        };
        let own = e.compared(&tree, kind, x, &place, left)?;
        let gap = &own.part - 1;
        let says = match kind {
            Kind::Least(false) => ".le".to_string(),
            Kind::Equal => ".eq".to_string(),
            Kind::Least(true) => format!(".lt {gap}"),
            Kind::Apart if negative => format!(".down {gap}"),
            Kind::Apart => format!(".up {gap}"),
        };
        let size = (&own.size.0, own.size.1);
        let own = (e.known).data(size, &own.squares, &own.zeros, &mut used)?;
        let size = own.size.replace(' ', ", ");
        let (squares, zeros) = (own.squares, own.zeros);
        facts.push(format!("⟨{says}, {name}, {size}, [{squares}], [{zeros}]⟩"));
    }
    let (known, [least, equal]) = (&e.known, &used);
    let (least, first) = Known::rows(&known.least, least);
    let (equal, second) = Known::rows(&known.zero, equal);
    e.data += &format!("def facts : List Fact := [{}]\n", facts.join(",\n  "));
    e.script += &format!(
        "    have g := facts_hold {} point.get [{least}] [{equal}] facts (by decide +kernel) {first} {second}\n",
        known.point()
    );
    e.script += &question.closing(&texts)?;
    Ok(Part {
        data: e.data,
        script: e.script,
    })
}

/// A question for one or two proofs.
struct Bounded {
    question: Question,
    /// The row of the question behind each row of the statement.
    least: Vec<Option<(usize, Q)>>,
    equal: Vec<Option<(usize, Q)>>,
    apart: Vec<Option<(usize, Q)>>,
}

impl Bounded {
    fn stated(asked: &Asked, s: &Statement, field: &Field, left: &mut usize) -> Result<Self> {
        let count = s.names.len();
        if count + field.len() > WIDTH {
            return Err(refused("a bound with so many unknowns"));
        }
        let question = asked.question(field, left)?;
        if question.names.len() != count {
            return Err(refused("a bound with hidden unknowns"));
        }
        if question.task != Goal::Impossible {
            let plain: Vec<Poly> = (0..count).map(Poly::unknown).collect();
            let own = value(&question.target, &plain, left)?;
            if own.scaled(&super::sign(question.task)) != s.objective {
                return Err(refused("an objective of another form"));
            }
        }
        Self::new(question, s, left)
    }

    fn new(question: Question, s: &Statement, left: &mut usize) -> Result<Self> {
        let plain: Vec<Poly> = (0..question.names.len()).map(Poly::unknown).collect();
        let claims: Vec<&Claim> = question.claims.iter().chain(&question.inverses).collect();
        let values = claims.iter().map(|c| value(&c.tree, &plain, left));
        let values = values.collect::<Result<Vec<_>>>()?;
        let origin = |p: &Poly, equal: bool| {
            let mut all = claims.iter().zip(&values).enumerate();
            all.find_map(|(i, (c, v))| {
                let k = ratio(v, p).filter(|k| equal || k.is_positive())?;
                let same = if equal {
                    c.kind == Kind::Equal
                } else {
                    matches!(c.kind, Kind::Least(_))
                };
                same.then_some((i, k))
            })
        };
        let apart_origin = |p: &Poly| {
            let mut all = claims.iter().zip(&values).enumerate();
            all.find_map(|(i, (c, v))| {
                let k = ratio(v, p)?;
                (c.kind == Kind::Apart).then_some((i, k))
            })
        };
        Ok(Self {
            least: s.least.iter().map(|p| origin(p, false)).collect(),
            equal: s.equal.iter().map(|p| origin(p, true)).collect(),
            apart: s.apart.iter().map(apart_origin).collect(),
            question,
        })
    }

    /// Prove `False` from a Positivstellensatz refutation certificate.
    fn refute(&self, s: Statement, proof: &Squares, left: &mut usize) -> Result<Part> {
        let limit = if self.question.exact {
            "archimedean_rat"
        } else {
            "archimedean"
        };
        let first = self.question.opening("h")?;
        let own = self.prove(Side::Refute, s, proof, limit, left)?;
        Ok(Part {
            script: first + &own.script,
            ..own
        })
    }

    /// Prove `False` for an auxiliary divisor-refutation namespace where each
    /// premise is already a named hypothesis `h0, h1, ...`.
    pub(super) fn refute_divisor(
        claims: Vec<Claim>,
        names: Vec<String>,
        exact: bool,
        s: Statement,
        proof: &Squares,
        left: &mut usize,
    ) -> Result<Part> {
        let field = Field::default();
        let numbers = Numbers::new(&field, &names);
        let plain: Vec<Poly> = (0..names.len()).map(Poly::unknown).collect();
        let values = claims
            .iter()
            .map(|c| value(&c.tree, &plain, left))
            .collect::<Result<Vec<_>>>()?;
        let origin = |p: &Poly, equal: bool| {
            claims
                .iter()
                .zip(&values)
                .enumerate()
                .find_map(|(i, (c, v))| {
                    let k = ratio(v, p).filter(|k| equal || k.is_positive())?;
                    let same = if equal {
                        c.kind == Kind::Equal
                    } else {
                        matches!(c.kind, Kind::Least(_))
                    };
                    same.then_some((i, k))
                })
        };
        let apart_origin = |p: &Poly| {
            claims
                .iter()
                .zip(&values)
                .enumerate()
                .find_map(|(i, (c, v))| {
                    let k = ratio(v, p)?;
                    (c.kind == Kind::Apart).then_some((i, k))
                })
        };
        let least = s.least.iter().map(|p| origin(p, false)).collect();
        let equal = s.equal.iter().map(|p| origin(p, true)).collect();
        let apart = s.apart.iter().map(apart_origin).collect();
        let paths = (0..claims.len()).map(|k| format!("h{k}")).collect();
        let start = "def at0 : List (Nat × Tree) := []\n".to_string();
        let mut w = Writer {
            sources: (0..s.equal.len()).map(Source::Row).collect(),
            stage: Stage::new(s, field),
            paths,
            claims,
            squared: None,
            least,
            equal,
            apart,
            names: numbers.obtained(),
            places: vec![],
            turned: None,
            origin: vec![],
            aim: Aim {
                name: "(.sub (.num (0)) (.num (1)))".into(),
                tree: Tree::both('-', &Tree::Number(Int::zero()), &Tree::Number(Int::one())),
                since: 0,
                fixed: false,
                how: "impossible",
                worth: Poly::constant(Q::one()),
            },
            numbers,
            data: start,
            script: String::new(),
        };
        let mut zeros = vec![];
        let last = proof
            .steps
            .iter()
            .rposition(|s| !matches!(s, Step::Express { .. }));
        for (at, step) in proof.steps.iter().enumerate() {
            let Step::Express { terms } = step else {
                w.step(step, left)?;
                continue;
            };
            if Some(at) < last {
                return Err(refused("this order of steps"));
            }
            for (c, powers) in terms {
                let rows = powers.iter().flat_map(|(i, k)| repeat_n(*i, *k as usize));
                zeros.push(Zeros {
                    by: Poly::constant(number(c)?),
                    rows: rows.collect(),
                });
            }
            w.step(step, left)?;
        }
        let (mut squares, more) = w.sums(&proof.squares, &proof.equations, left)?;
        zeros.extend(more);
        for (i, c) in &w.origin {
            let from = Poly::unknown(*i).minus(&Poly::constant(c.clone()));
            let forms = squares.iter_mut().map(|s| &mut s.form);
            for p in forms.chain(zeros.iter_mut().map(|z| &mut z.by)) {
                *p = p.substitute(*i, &from, left)?;
            }
        }
        let limit = if exact {
            "archimedean_rat"
        } else {
            "archimedean"
        };
        w.close(squares, zeros, limit, left)
    }

    /// The proof of the bound. A value that is the least and the largest one
    /// may need two.
    fn part(&self, mut s: Statement, proofs: &[Squares], left: &mut usize) -> Result<Part> {
        let sides = match (self.question.task, proofs) {
            (Goal::Determine, [_]) => vec![Side::Equal],
            (Goal::Determine, [_, _]) => vec![Side::Least, Side::Most],
            (Goal::Maximum, [_]) => vec![Side::Most],
            (Goal::Minimum, [_]) => vec![Side::Least],
            _ => return Err(BAD.into()),
        };
        let own = &self.question.numbers;
        let limit = if self.question.exact {
            "archimedean_rat"
        } else {
            "archimedean"
        };
        let first = self.question.opening("h")?;
        if let ([side], [proof]) = (&sides[..], proofs) {
            let own = self.prove(*side, s, proof, limit, left)?;
            let script = first + &self.question.shown() + &own.script;
            return Ok(Part { script, ..own });
        }
        // Each proof has its own names.
        let (all, given) = (self.question.all(), self.question.given());
        let (mut premises, mut limits) = (String::new(), String::new());
        if own.field.len() > 0 {
            (premises, limits) = (ROOTS.into(), "roots ".into());
        }
        if turns(proofs) {
            premises += LIMIT;
            limits += &format!("{limit} ");
        }
        premises += &own.premises;
        let mut out = Part::default();
        for ((side, proof), name) in sides.into_iter().zip(proofs).zip(["Lower", "Upper"]) {
            let own = self.prove(side, s.clone(), proof, "archimedean", left)?;
            let says = self.question.says(side)?;
            out.data += &format!(
                "namespace {name}
{}theorem holds {ORDERED}{premises} : ∀ {all} : K, ({given}) → {says} := by
    intro {all} h
{first}{}end {name}
",
                own.data, own.script
            );
            s.objective = s.objective.scaled(&-Q::one());
        }
        let given = format!("{limits}{} {all} h", own.given);
        out.script = format!(
            "    have g := Std.le_antisymm (Upper.holds {given}) (Lower.holds {given})
{}{}    exact g\n",
            self.question.opening("h g")?,
            self.question.shown()
        );
        Ok(out)
    }

    /// The start of the proof of one side.
    fn open(&self, side: Side, s: Statement, numbers: Numbers) -> Writer {
        let (own, fixed) = (&self.question, side == Side::Equal);
        let start = "def at0 : List (Nat × Tree) := []\n".to_string();
        let (data, script) = (start + &numbers.data, numbers.script.clone());
        // The best value of the objective, which is minus the target if that
        // is to be as large as possible.
        let (worth, gain, aim_tree, how) = match side {
            Side::Refute => (
                Poly::constant(Q::one()),
                "(.sub (.num (0)) (.num (1)))",
                Tree::both('-', &Tree::Number(Int::zero()), &Tree::Number(Int::one())),
                "impossible",
            ),
            Side::Most => (
                own.worth.scaled(&-Q::one()),
                "(.sub best objective)",
                Tree::both('-', &own.target, &own.best),
                "le",
            ),
            Side::Equal => (
                own.worth.clone(),
                "(.sub objective best)",
                Tree::both('-', &own.target, &own.best),
                "eq",
            ),
            Side::Least => (
                own.worth.clone(),
                "(.sub objective best)",
                Tree::both('-', &own.target, &own.best),
                "le",
            ),
        };
        Writer {
            sources: (0..s.equal.len()).map(Source::Row).collect(),
            stage: Stage::new(s, numbers.field.clone()),
            paths: (0..own.claims.len() + own.inverses.len())
                .map(|k| own.path(k))
                .collect(),
            claims: own.claims.iter().chain(&own.inverses).cloned().collect(),
            squared: None,
            least: self.least.clone(),
            equal: self.equal.clone(),
            apart: self.apart.clone(),
            names: numbers.obtained(),
            places: vec![],
            turned: None,
            origin: vec![],
            aim: Aim {
                name: gain.into(),
                tree: aim_tree,
                since: 0,
                fixed,
                how,
                worth,
            },
            numbers,
            data,
            script,
        }
    }

    /// The data and the script that show one side.
    fn prove(
        &self,
        side: Side,
        s: Statement,
        proof: &Squares,
        limit: &str,
        left: &mut usize,
    ) -> Result<Part> {
        let mut numbers = self.question.numbers.further();
        for step in &proof.steps {
            if let Step::Root { number } = step {
                let root = numbers.field.clone().read(number)?;
                numbers.need(&root, left)?;
            }
        }
        let mut w = self.open(side, s, numbers);
        let mut zeros = vec![];
        let last = proof
            .steps
            .iter()
            .rposition(|s| !matches!(s, Step::Express { .. }));
        for (at, step) in proof.steps.iter().enumerate() {
            let Step::Express { terms } = step else {
                w.step(step, left)?;
                continue;
            };
            if Some(at) < last {
                return Err(refused("this order of steps"));
            }
            for (c, powers) in terms {
                let rows = powers.iter().flat_map(|(i, k)| repeat_n(*i, *k as usize));
                zeros.push(Zeros {
                    by: Poly::constant(number(c)?),
                    rows: rows.collect(),
                });
            }
            w.step(step, left)?;
        }
        let (mut squares, more) = w.sums(&proof.squares, &proof.equations, left)?;
        zeros.extend(more);
        for (i, c) in &w.origin {
            let from = Poly::unknown(*i).minus(&Poly::constant(c.clone()));
            let forms = squares.iter_mut().map(|s| &mut s.form);
            for p in forms.chain(zeros.iter_mut().map(|z| &mut z.by)) {
                *p = p.substitute(*i, &from, left)?;
            }
        }
        w.close(squares, zeros, limit, left)
    }
}
