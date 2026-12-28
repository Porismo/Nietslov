//! A bound on an objective that wraps one inner expression. The bounds on that
//! one are theorems of their own. The powers around it follow one after the
//! other, each for every value between two ends.
use super::{
    answer::{Asked, Claimed, How, Proof},
    determinant::{self, Reached},
    measure, points,
    quotients::uses,
    rational, refused, tree, value, Goal, Kind, Known, Numbers, Part, Poly, Question, Row, Square,
    Tree, BAD,
};
use crate::{
    goal::{
        input::{
            algebra,
            inner::{outward, Ends, Explained, Step},
            Space,
        },
        squares::number::Field,
        Certificate,
    },
    Int, Rational as Q, Result,
};
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;

const RANGE: &str = include_str!("../lean/Range.lean");

pub(super) struct Inner<'a> {
    how: Explained,
    bounds: Vec<Asked<'a>>,
    /// Only for a determinant.
    reached: Option<Reached>,
}

pub(super) fn read<'a>(
    claimed: Claimed<'a>,
    (weights, bounds): (&[Vec<String>], &'a [Certificate]),
    field: &mut Field,
    left: &mut usize,
) -> Result<Asked<'a>> {
    let problem = algebra(claimed.text.trim())?;
    let Some(Space::Factored(g)) = &problem.space else {
        return Err(BAD.into());
    };
    let how = g.explained_inner(&problem, claimed.text, (weights, bounds), left)?;
    let mut inner = vec![];
    for c in bounds {
        inner.push(c.claimed()?.ok_or(BAD)?.read(field, left)?);
    }
    let reached = match (&how.table, &inner[..]) {
        (None, _) => None,
        (Some(table), [sum]) => Some(Reached::new(table, &how.outer, &sum.best, field, left)?),
        _ => return Err(BAD.into()),
    };
    let names = &problem.vars;
    Ok(Asked {
        exact: inner.first().map_or(vec![], |b| b.exact.clone()),
        best: field.read(claimed.value)?,
        x: points::values(names, claimed.example, claimed.points, field, left)?,
        problem,
        how: How::Inner(Inner {
            how,
            bounds: inner,
            reached,
        }),
    })
}

/// The innermost power of an expression with an unknown: its base, its
/// exponent, and the expression with the unknown in the place of this power.
pub(super) fn peel(t: &Tree) -> Option<(Tree, u32, Tree)> {
    match t {
        Tree::Power(a, k) if uses(a, 0) => Some(match peel(a) {
            Some((y, j, rest)) => (y, j, Tree::Power(rest.into(), *k)),
            None => (Tree::clone(a), *k, unknown(a)?),
        }),
        Tree::Both(op, a, b) => {
            if let Some((y, k, rest)) = peel(a) {
                return Some((y, k, Tree::Both(*op, rest.into(), b.clone())));
            }
            let (y, k, rest) = peel(b)?;
            Some((y, k, Tree::Both(*op, a.clone(), rest.into())))
        }
        Tree::Over(a, n) => {
            let (y, k, rest) = peel(a)?;
            Some((y, k, Tree::Over(rest.into(), n.clone())))
        }
        _ => None,
    }
}

/// The only unknown of an expression.
fn unknown(t: &Tree) -> Option<Tree> {
    match t {
        Tree::Unknown(_) => Some(t.clone()),
        Tree::Both(_, a, b) => unknown(a).or_else(|| unknown(b)),
        Tree::Over(a, _) | Tree::Power(a, _) => unknown(a),
        Tree::Number(_) | Tree::Quotient(..) => None,
    }
}

/// The same with another unknown.
fn renamed(t: &Tree, to: usize) -> Tree {
    let own = |a: &Tree| renamed(a, to).into();
    match t {
        Tree::Unknown(_) => Tree::Unknown(to),
        Tree::Both(op, a, b) => Tree::Both(*op, own(a), own(b)),
        Tree::Over(a, n) => Tree::Over(own(a), n.clone()),
        Tree::Power(a, k) => Tree::Power(own(a), *k),
        Tree::Number(_) | Tree::Quotient(..) => t.clone(),
    }
}

/// The steps from the ends of one expression to those of the next power.
pub(super) struct Ladder<'a> {
    pub numbers: &'a Numbers,
    /// The unknown that stands for each power in turn, and all names.
    at: usize,
    pub names: Vec<String>,
    /// Whether the objective is at most the best value, and this value.
    most: bool,
    best: &'a Tree,
}

impl Ladder<'_> {
    pub fn number(&self, p: &Poly) -> Tree {
        tree(p, self.numbers.known.from)
    }

    fn says(&self, a: &Tree, b: &Tree) -> Result<String> {
        let names = &self.names;
        Ok(format!("{} ≤ {}", a.text(names)?, b.text(names)?))
    }

    /// The proof that one number is at most another one.
    pub fn least(&self, a: &Tree, b: &Tree, left: &mut usize) -> Result<String> {
        let gap = Tree::both('-', b, a);
        let own = (&gap.data()[..], &gap);
        let roots = self.numbers.point(&[]);
        let shown = self.numbers.claim(own, Kind::Least(false), &roots, left)?;
        Ok(format!("(by have g := {shown}; exact g)"))
    }

    /// The conditions on the unknown, and their names.
    fn given(&self, ends: &Ends) -> Result<(String, String)> {
        let x = Tree::Unknown(self.at);
        let (mut texts, mut names) = (String::new(), String::new());
        if let Some(a) = &ends[0] {
            texts += &format!("{} → ", self.says(&self.number(a), &x)?);
            names += " l";
        }
        if let Some(b) = &ends[1] {
            texts += &format!("{} → ", self.says(&x, &self.number(b))?);
            names += " h";
        }
        Ok((texts, names))
    }

    /// The ends of an expression of degree one, with their proofs from `l` and
    /// `h`.
    fn moved(
        &self,
        t: &Tree,
        ends: &Ends,
        left: &mut usize,
    ) -> Result<(Ends, [Option<String>; 2])> {
        let mut at = |w: Q| {
            let mut x = vec![Poly::default(); self.at + 1];
            x[self.at] = Poly::constant(w);
            rational(&value(t, &x, left)?).ok_or_else(|| BAD.to_string())
        };
        let zero = at(Q::zero())?;
        let slope = at(Q::one())? - &zero;
        let x = Tree::Unknown(self.at);
        let mut known = Known {
            names: self.numbers.known.names.clone(),
            ..Known::default()
        };
        known.names.push((self.at, self.names[self.at].clone()));
        for (end, name) in ends.iter().zip(["l", "h"]) {
            known.least.push(end.as_ref().map(|end| {
                let end = self.number(end);
                let gap = match name {
                    "l" => Tree::both('-', &x, &end),
                    _ => Tree::both('-', &end, &x),
                };
                let (by, degree) = measure(&gap, &[]);
                // Lean completes the numbers of a list last, and only then
                // can it compare them.
                Row {
                    tree: gap.data(),
                    proof: format!("(by exact gap {name})"),
                    by: by.into(),
                    degree,
                    poly: Poly::default(),
                }
            }));
        }
        let (mut out, mut shown) = ([None, None], [None, None]);
        for end in 0..2 {
            let from = if slope.is_negative() { 1 - end } else { end };
            let Some(v) = &ends[from] else { continue };
            let mut v = v.scaled(&slope);
            v.combine(&Poly::constant(Q::one()), &zero);
            let own = self.number(&v);
            let gap = match end {
                0 => Tree::both('-', t, &own),
                _ => Tree::both('-', &own, t),
            };
            let square = Square {
                by: slope.abs(),
                rows: vec![from],
                form: Poly::constant(Q::one()),
            };
            let (by, degree) = measure(&gap, &[]);
            let text = known.show(&gap.data(), (&by.into(), degree), &[square], &[], false)?;
            shown[end] = Some(format!("by have g := le {text}; exact g"));
            out[end] = Some(v);
        }
        Ok((out, shown))
    }

    /// The ends of a power, with their proofs from `a` and `b`.
    fn power(
        &self,
        ends: &Ends,
        k: u32,
        field: &Field,
        left: &mut usize,
    ) -> Result<(Ends, [Option<String>; 2])> {
        let out = outward(field, &[Step::Power(k)], ends.clone(), left)?;
        let power = |p: &Poly| Tree::Power(self.number(p).into(), k);
        let sign = |e: &Option<Poly>| field.sign(e.as_ref()?);
        let (above, below) = (
            sign(&ends[0]).is_some_and(Ordering::is_ge),
            sign(&ends[1]).is_some_and(Ordering::is_le),
        );
        let (zero, half) = (Tree::Number(Int::zero()), k / 2);
        let mut shown = [None, None];
        if let Some(v) = &out[0] {
            let v = self.number(v);
            shown[0] = Some(match ends {
                [Some(a), _] if k % 2 == 1 => {
                    let g = self.least(&v, &power(a), left)?;
                    format!("odd_low {half} a {g}")
                }
                [Some(a), _] if above => {
                    let own = self.least(&zero, &self.number(a), left)?;
                    let g = self.least(&v, &power(a), left)?;
                    format!("even_low {half} a {own} {g}")
                }
                [_, Some(b)] if below => {
                    let own = self.least(&self.number(b), &zero, left)?;
                    let g = self.least(&v, &power(b), left)?;
                    format!("even_low_neg {half} b {own} {g}")
                }
                _ => format!("even_nonneg {half}"),
            });
        }
        if let Some(v) = &out[1] {
            let v = self.number(v);
            shown[1] = Some(match ends {
                [_, Some(b)] if k % 2 == 1 => {
                    let g = self.least(&power(b), &v, left)?;
                    format!("odd_high {half} b {g}")
                }
                [Some(a), Some(b)] => {
                    let own = self.least(&power(a), &v, left)?;
                    let g = self.least(&power(b), &v, left)?;
                    format!("even_high {half} a b {own} {g}")
                }
                _ => return Err(BAD.into()),
            });
        }
        let named = |s: String| format!("Nietslov.Range.{s}");
        Ok((out, shown.map(|s| s.map(named))))
    }

    /// The bound for every value of the unknown between these ends: one step
    /// for each power, the last one first. Without an end that it needs there
    /// is none.
    pub fn steps(
        &self,
        t: &Tree,
        ends: &Ends,
        field: &Field,
        left: &mut usize,
    ) -> Result<Option<String>> {
        let (mut t, mut ends, mut out) = (t.clone(), ends.clone(), vec![]);
        for step in 0.. {
            let (given, names) = self.given(&ends)?;
            let goal = if self.most {
                self.says(&t, self.best)?
            } else {
                self.says(self.best, &t)?
            };
            let w = &self.names[self.at];
            let mut own = format!(
                "    have g{step} : ∀ {w} : K, {given}{goal} := by\n      intro {w}{names}\n"
            );
            let Some((y, k, rest)) = peel(&t) else {
                let (last, shown) = self.moved(&t, &ends, left)?;
                let end = usize::from(self.most);
                let (Some(v), Some(shown)) = (&last[end], &shown[end]) else {
                    return Ok(None);
                };
                if self.number(v).data() != self.best.data() {
                    return Err(BAD.into());
                }
                own += &format!("      exact ({shown})\n");
                out.push(own);
                out.reverse();
                return Ok(Some(out.concat()));
            };
            let (at_base, shown) = self.moved(&y, &ends, left)?;
            for (i, name) in ["a", "b"].iter().enumerate() {
                if let (Some(v), Some(shown)) = (&at_base[i], &shown[i]) {
                    let v = self.number(v);
                    let says = [(&v, &y), (&y, &v)][i];
                    own += &format!(
                        "      have {name} : {} := {shown}\n",
                        self.says(says.0, says.1)?
                    );
                }
            }
            let (next, shown) = self.power(&at_base, k, field, left)?;
            let (power, mut uses) = (Tree::Power(y.into(), k), String::new());
            for (i, name) in ["l", "h"].iter().enumerate() {
                if let (Some(v), Some(shown)) = (&next[i], &shown[i]) {
                    let v = self.number(v);
                    let says = [(&v, &power), (&power, &v)][i];
                    let says = self.says(says.0, says.1)?;
                    own += &format!("      have {name}{name} : {says} := {shown}\n");
                    uses += &format!(" {name}{name}");
                }
            }
            own += &format!("      exact g{} _{uses}\n", step + 1);
            out.push(own);
            (t, ends) = (rest, next);
        }
        Err(BAD.into())
    }
}

/// The ends of the inner expression, with the namespaces of the theorems about
/// them and the names of what these say.
const ENDS: [(&str, &str); 2] = [("Lower", "low"), ("Upper", "high")];

impl Inner<'_> {
    /// The inner bounds as theorems of their own, and what they say here.
    fn bounds(
        &self,
        out: &mut Proof,
        numbers: &mut Numbers,
        field: &Field,
        left: &mut usize,
    ) -> Result<(String, Option<Question>)> {
        let bounds: Vec<_> = if self.reached.is_some() {
            vec![(0, ("Sum", "sum"))]
        } else {
            let all = self.how.ends.iter().zip(ENDS);
            all.filter_map(|(k, name)| Some(((*k)?, name))).collect()
        };
        let (mut facts, mut places, mut last) = (String::new(), "h".to_string(), None);
        for (k, (space, name)) in bounds {
            let own = self.bounds.get(k).ok_or(BAD)?.proof(field, left)?;
            let rows = |q: &Question| (q.names.clone(), q.given(), q.integral(), q.exact);
            if rows(&own.question) != rows(&out.question) {
                return Err(refused("an inner bound with rows of another form"));
            }
            let there = &own.question.numbers.bounds;
            for r in (0..there.len()).filter(|r| there[*r].is_some()) {
                numbers.need(&Poly::unknown(r), left)?;
            }
            let (text, shown) = own.held(space)?;
            out.bound.data += &text;
            facts += &format!("    have {name} := {shown}\n");
            places += &format!(" {name}");
            out.checkers.extend(own.checkers);
            out.limit |= own.limit;
            last = Some(own.question);
        }
        // What they say has the quotients of the question.
        facts += &out.question.opening(&places)?;
        facts += &out.question.shown();
        Ok((facts, last))
    }

    pub(super) fn proof(&self, asked: &Asked, field: &Field, left: &mut usize) -> Result<Proof> {
        let most = match asked.problem.task {
            Goal::Maximum => true,
            Goal::Minimum => false,
            _ => return Err(BAD.into()),
        };
        let mut out = Proof {
            question: asked.question(field, left)?,
            bound: Part::default(),
            checkers: vec![],
            roots: field.len() > 0,
            limit: false,
        };
        let mut numbers = out.question.numbers.further();
        let (mut facts, sum) = self.bounds(&mut out, &mut numbers, field, left)?;
        let own = self.bounds.iter().map(|b| &b.best);
        for p in own.chain(self.reached.iter().flat_map(Reached::numbers)) {
            numbers.need(p, left)?;
        }
        out.bound.data += &numbers.data;

        let at = numbers.names.len();
        let ladder = Ladder {
            numbers: &numbers,
            at,
            names: numbers.names.iter().cloned().chain(["w".into()]).collect(),
            most,
            best: &out.question.best,
        };
        let outer = renamed(&self.how.outer, at);
        let inner = self.how.inner.flat(&ladder.names)?;
        out.checkers.push(RANGE);
        let steps = if let (Some(table), Some(reached)) = (&self.how.table, &self.reached) {
            out.checkers.push(determinant::CHECKER);
            let sum = sum.ok_or(BAD)?;
            let (data, line) = reached.found(table, &inner, &sum, &ladder, left)?;
            out.bound.data += &data;
            facts += &line;
            reached.after(&inner, &outer, &ladder, field, left)?
        } else {
            let mut ends = self
                .how
                .ends
                .map(|k| Some(self.bounds.get(k?)?.best.clone()));
            let mut steps = ladder.steps(&outer, &ends, field, left)?;
            if steps.is_none() && ends[0].is_none() && self.how.plus {
                // Its terms have one sign only.
                if let Some(shown) = out.question.not_below(&self.how.inner, left)? {
                    let own = format!("by have g := {shown}; exact g");
                    facts += &format!("    have low : (0 : K) ≤ {inner} := {own}\n");
                    ends[0] = Some(Poly::default());
                    steps = ladder.steps(&outer, &ends, field, left)?;
                }
            }
            let uses = ends.iter().zip(ENDS).filter(|e| e.0.is_some());
            let uses: String = uses.map(|e| format!(" {}", e.1 .1)).collect();
            steps.map(|s| s + &format!("    exact g0 _{uses}\n"))
        };
        let steps = steps.ok_or_else(|| refused("the sign of an inner expression"))?;
        out.bound.script = numbers.script.clone() + &facts + &steps;
        Ok(out)
    }
}
