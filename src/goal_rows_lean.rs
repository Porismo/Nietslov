//! The rows and the objective of a question as trees, in the order in which
//! its statement lists them. One tree gives both the Lean statement and the
//! data for the checker, so the two always have the same shape.
use super::{minors, Domain, Graph, Node, Problem};
use crate::{goal::input::Expr, Int, Rational as Q, Result};
use num_traits::{One, Signed, Zero};
use std::rc::Rc;

/// Longer or deeper source would only keep Lean busy.
const LENGTH: usize = 1 << 17;
const SIZE: usize = 1 << 15;
const DEPTH: usize = 1000;

fn long() -> String {
    "an expression of this length has no Lean export".into()
}

#[derive(Clone, Debug)]
pub(in crate::goal) enum Tree {
    Number(Int),
    Unknown(usize),
    Both(char, Rc<Tree>, Rc<Tree>),
    Over(Rc<Tree>, Int),
    Power(Rc<Tree>, u32),
}

impl Tree {
    pub fn number(q: &Q) -> Self {
        let top = Self::Number(q.numer().clone());
        if q.is_integer() {
            top
        } else {
            Self::Over(Rc::new(top), q.denom().clone())
        }
    }

    pub fn both(op: char, a: &Self, b: &Self) -> Self {
        Self::Both(op, Rc::new(a.clone()), Rc::new(b.clone()))
    }

    fn sum(all: impl IntoIterator<Item = Self>) -> Self {
        let add = |a: Self, b: Self| Self::both('+', &a, &b);
        all.into_iter()
            .reduce(add)
            .unwrap_or(Self::Number(Int::zero()))
    }

    /// The value without unknowns.
    fn constant(&self) -> Option<Q> {
        Some(match self {
            Self::Number(n) => Q::from_integer(n.clone()),
            Self::Unknown(_) => return None,
            Self::Both(op, a, b) => {
                let (a, b) = (a.constant()?, b.constant()?);
                match op {
                    '+' => a + b,
                    '-' => a - b,
                    _ => a * b,
                }
            }
            Self::Over(a, n) => a.constant()? / n,
            Self::Power(a, k) => num_traits::Pow::pow(a.constant()?, *k),
        })
    }

    /// Only a number can be a divisor.
    fn over(&self, by: &Self) -> Option<Self> {
        let q = by.constant().filter(|q| !q.is_zero())?;
        let whole = q.is_integer() && q.is_positive();
        Some(if whole {
            Self::Over(Rc::new(self.clone()), q.to_integer())
        } else {
            Self::both('*', self, &Self::number(&q.recip()))
        })
    }

    pub fn text(&self, names: &[String]) -> Result<String> {
        let mut out = String::new();
        self.print(names, &mut out)?;
        Ok(out)
    }

    fn print(&self, names: &[String], out: &mut String) -> Result<()> {
        if out.len() > LENGTH {
            return Err(long());
        }
        match self {
            Self::Number(n) => *out += &format!("({n} : K)"),
            Self::Unknown(i) => *out += &names[*i],
            Self::Both(op, a, b) => {
                out.push('(');
                a.print(names, out)?;
                *out += &format!(" {op} ");
                b.print(names, out)?;
                out.push(')');
            }
            Self::Over(a, n) => match &**a {
                Self::Number(m) => *out += &format!("({m}/{n} : K)"),
                a => {
                    out.push('(');
                    a.print(names, out)?;
                    *out += &format!(" / ({n} : K))");
                }
            },
            Self::Power(a, k) => {
                out.push('(');
                a.print(names, out)?;
                // Lean is slow to guess the type of an exponent.
                *out += &format!(" ^ ({k} : Nat))");
            }
        }
        Ok(())
    }

    /// The same tree as data for the checker.
    pub fn data(&self) -> String {
        match self {
            Self::Number(n) => format!("(.num ({n}))"),
            Self::Unknown(i) => format!("(.var {i})"),
            Self::Both(op, a, b) => {
                let name = match op {
                    '+' => "add",
                    '-' => "sub",
                    _ => "mul",
                };
                format!("(.{name} {} {})", a.data(), b.data())
            }
            Self::Over(a, n) => format!("(.over {} {})", a.data(), n - 1),
            Self::Power(a, k) => format!("(.pow {} {k})", a.data()),
        }
    }
}

#[derive(Default)]
pub(in crate::goal) struct Rows {
    /// The first side is at most the second, or less if strict.
    pub least: Vec<(Tree, Tree, bool)>,
    pub apart: Vec<(Tree, Tree)>,
    pub equal: Vec<(Tree, Tree)>,
    /// Unknowns that have to be whole numbers.
    pub whole: Vec<usize>,
    pub target: Option<Tree>,
}

/// A tree with its size and depth.
type Sized = (Tree, usize, usize);

impl Graph {
    fn trees(&self) -> Vec<Option<Sized>> {
        let mut out: Vec<Option<Sized>> = vec![];
        for node in &self.nodes {
            let get = |i: usize| out[i].as_ref();
            let of = |tree, a: &Sized, b: &Sized| (tree, 1 + a.1 + b.1, 1 + a.2.max(b.2));
            let next = match node {
                Node::Var(i) => Some((Tree::Unknown(*i), 1, 1)),
                Node::Num(n) => Some((Tree::Number(Int::from(*n)), 1, 1)),
                Node::Binary(op, a, b) => get(*a).zip(get(*b)).and_then(|(a, b)| {
                    let tree = match op {
                        '+' | '-' | '*' => Tree::both(*op, &a.0, &b.0),
                        '/' => a.0.over(&b.0)?,
                        _ => return None,
                    };
                    Some(of(tree, a, b))
                }),
                Node::Power(a, k) => {
                    get(*a).map(|a| (Tree::Power(Rc::new(a.0.clone()), *k), a.1 + 1, a.2 + 1))
                }
                Node::Det(ids) => {
                    let one = Some((Tree::Number(Int::one()), 1, 1));
                    minors(ids, one, |sum: &mut Option<Sized>, i, minor, plus| {
                        let (a, m) = (get(i)?, minor.as_ref()?);
                        let term = of(Tree::both('*', &a.0, &m.0), a, m);
                        let zero = (Tree::Number(Int::zero()), 1, 1);
                        let old = sum.take().unwrap_or(zero);
                        let new = Tree::both(if plus { '+' } else { '-' }, &old.0, &term.0);
                        *sum = Some(of(new, &old, &term)).filter(|s| s.1 <= SIZE);
                        sum.as_ref().map(|_| ())
                    })
                    .flatten()
                }
                Node::Call(..) => None,
            };
            out.push(next.filter(|t| t.1 <= SIZE && t.2 <= DEPTH));
        }
        out
    }

    fn lean_rows(&self) -> Result<Rows> {
        let trees = self.trees();
        let get = |i: usize| trees[i].as_ref().map(|t| t.0.clone()).ok_or_else(long);
        let mut rows = Rows {
            target: Some(get(self.target)?),
            ..Rows::default()
        };
        let zero = Tree::Number(Int::zero());
        for (i, d) in self.domains.iter().enumerate() {
            let x = Tree::Unknown(i);
            if matches!(d, Domain::Natural | Domain::Integer) {
                rows.whole.push(i);
            }
            match d {
                Domain::Nonnegative | Domain::Natural => {
                    rows.least.push((zero.clone(), x, false));
                }
                Domain::Positive => rows.least.push((zero.clone(), x, true)),
                Domain::Finite(values) => {
                    let factor = |v: &i64| Tree::both('-', &x, &Tree::Number(Int::from(*v)));
                    let all = values
                        .iter()
                        .map(factor)
                        .reduce(|a, b| Tree::both('*', &a, &b));
                    rows.equal.push((all.ok_or_else(long)?, zero.clone()));
                }
                Domain::Long(..) => return Err(long()),
                Domain::Integer | Domain::Real => {}
            }
        }
        for &(a, op, b) in &self.rows {
            let (a, b) = (get(a)?, get(b)?);
            match op {
                "=" => rows.equal.push((a, b)),
                "!=" => rows.apart.push((a, b)),
                "<=" | "<" => rows.least.push((a, b, op == "<")),
                _ => rows.least.push((b, a, op == ">")),
            }
        }
        Ok(rows)
    }
}

fn tree(e: &Expr) -> Option<Tree> {
    Some(match e {
        Expr::Number(q) => Tree::number(q),
        Expr::Variable(i) => Tree::Unknown(*i),
        Expr::Apply('/', a, b) => tree(a)?.over(&tree(b)?)?,
        Expr::Apply(op, a, b) => Tree::both(*op, &tree(a)?, &tree(b)?),
        Expr::Power(a, k) => Tree::Power(Rc::new(tree(a)?), u32::try_from(*k).ok()?),
        Expr::Variance { values, sample } => {
            let x = values.iter().map(tree).collect::<Option<Vec<_>>>()?;
            let mean = Tree::Over(Rc::new(Tree::sum(x.clone())), x.len().into());
            let away = |x: &Tree| Tree::Power(Rc::new(Tree::both('-', x, &mean)), 2);
            let count = x.len() - usize::from(*sample);
            Tree::sum(x.iter().map(away)).over(&Tree::Number(count.into()))?
        }
        Expr::Scalar(..) => return None,
    })
}

impl Problem {
    /// The question over an ordered field.
    pub(in crate::goal) fn lean_rows(&self) -> Result<Rows> {
        match &self.space {
            Some(super::super::Space::Factored(g)) => g.lean_rows(),
            Some(_) => Err(long()),
            None => {
                let read = |e: &Expr| tree(e).ok_or_else(long);
                let zero = Tree::Number(Int::zero());
                let target = &self.target.as_ref().ok_or_else(long)?.0;
                let mut rows = Rows {
                    target: Some(read(target)?),
                    ..Rows::default()
                };
                for e in &self.original {
                    rows.equal.push((read(e)?, zero.clone()));
                }
                for g in &self.guards {
                    match g.row() {
                        Some((e, Some(strict))) => {
                            rows.least.push((zero.clone(), read(e)?, strict));
                        }
                        Some((e, None)) => rows.apart.push((read(e)?, zero.clone())),
                        None => rows.whole.push(g.whole().ok_or_else(long)?),
                    }
                }
                Ok(rows)
            }
        }
    }
}
