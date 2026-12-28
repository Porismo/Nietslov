//! No product of two thin tables comes closer to a given one, by the theorem
//! in `lean/Rank.lean`.
use super::{found, measure, refused, tree, Known, Part, Poly, Question, Tree, WIDTH};
use crate::{
    goal::squares::{rank::Fit, sign},
    Int, Rational as Q, Result,
};
use num_traits::{One, Zero};

pub(super) const CHECKER: &str = include_str!("../lean/Rank.lean");

/// A question with a cut and a matrix that show its best value.
pub(super) fn bound(
    question: &Question,
    fit: &Fit,
    (cut, kept): (Poly, Vec<Vec<Poly>>),
    left: &mut usize,
) -> Result<Part> {
    let (m, from) = (fit.table.len(), question.names.len());
    let mut numbers = question.numbers.further();
    for p in kept.iter().flatten().chain([&cut]) {
        numbers.need(p, left)?;
    }
    numbers.known.names = numbers.present();
    let mut used = numbers.known.names.iter().map(|n| n.0);
    if used.any(|i| i >= WIDTH && (i < m || i >= from)) {
        return Err(refused("a bound with so many unknowns"));
    }
    let split = numbers.split(kept, left)?;
    let shown = |p: &Poly| tree(p, from);
    let own = Lengths {
        rows: &fit.rows,
        columns: &fit.columns,
        table: (0..fit.columns.len())
            .map(|j| fit.table.iter().map(|r| r[j].clone()).collect())
            .collect(),
        cut: shown(&cut),
        shares: split.iter().map(|(by, _)| shown(by)).collect(),
        wide: (split.iter())
            .map(|(_, y)| y.iter().map(shown).collect())
            .collect(),
    };

    // What the weights leave of the squares of the columns.
    let mut rest = vec![vec![Poly::default(); m]; m];
    for (i, line) in rest.iter_mut().enumerate() {
        line[i] = cut.clone();
        for (by, y) in &split {
            let by = by.product(&y[i], left)?;
            for (x, y) in line.iter_mut().zip(y) {
                x.combine(&by.product(y, left)?, &Q::one());
            }
        }
        for a in &own.table {
            for (x, b) in line.iter_mut().zip(a) {
                x.add(Default::default(), -(&a[i] * b));
            }
        }
    }
    // The best value less the smallest distance that they allow.
    let mut last = Poly::constant(fit.rest.clone());
    last.combine(&question.worth, &-sign(question.task));
    for (i, line) in rest.iter().enumerate() {
        last.combine(&line[i], &-&fit.scale);
    }
    let lost = Int::from(m) - Int::from(fit.rows[0].len());
    last.combine(&cut, &(Q::from_integer(lost) * &fit.scale));
    let last = numbers.vanishing(last, left)?;

    let mut line = format!(
        "    have near := fit.nearest {} (by decide) {}",
        numbers.known.point(),
        numbers.above("fit.cut", &own.cut, left)?
    );
    let mut shares = "no_rows".to_string();
    for by in own.shares.iter().rev() {
        shares = format!("(row {} {shares})", numbers.above(&by.data(), by, left)?);
    }
    let any: Vec<_> = (0..m).map(Poly::unknown).collect();
    let (squares, zeros) = numbers.completed((&Poly::constant(Q::one()), &any), rest, left)?;
    let [least, zero] = numbers.rows();
    let known = Known {
        least,
        zero,
        ..Known::default()
    };
    let point = format!(
        "(Nietslov.Rank.before fit.size w {})",
        numbers.known.point()
    );
    let (by, degree) = measure(&own.widths(), &[]);
    let widths = known.at(
        &point,
        "fit.widths",
        (&by.into(), degree),
        (&squares, &zeros),
        false,
    )?;
    line += &format!(" {shares} fun w => {widths}\n");
    let near = found("fit.gap".into(), "near", measure(&own.gap(), &[]));
    let last = question.last(vec![(near, fit.scale.clone())], (&numbers.known, &last))?;
    Ok(Part {
        data: numbers.data.clone() + &own.data(),
        script: question.opening("h")? + &question.shown() + &numbers.script + &line + &last,
    })
}

/// The expressions of the theorem, with the shape that they have there.
struct Lengths<'a> {
    /// The unknowns of each row and of each column.
    rows: &'a [Vec<usize>],
    columns: &'a [Vec<usize>],
    /// The given table by its columns.
    table: Vec<Vec<Q>>,
    cut: Tree,
    shares: Vec<Tree>,
    wide: Vec<Vec<Tree>>,
}

fn sum(all: impl Iterator<Item = Tree>) -> Tree {
    all.fold(Tree::Number(Int::zero()), |sum, t| {
        Tree::both('+', &sum, &t)
    })
}

fn square(t: &Tree) -> Tree {
    Tree::both('*', t, t)
}

fn list<T>(all: &[T], show: impl Fn(&T) -> String) -> String {
    let all: Vec<_> = all.iter().map(show).collect();
    format!("[{}]", all.join(", "))
}

impl Lengths<'_> {
    fn data(&self) -> String {
        let rows = |k: usize| self.rows.iter().map(|r| r[k]).collect();
        let rows: Vec<Vec<usize>> = (0..self.rows[0].len()).map(rows).collect();
        format!(
            "def fit : Nietslov.Rank.Fit where
  size := {}
  table := {}
  rows := {rows:?}
  columns := {:?}
  cut := {}
  shares := {}
  wide := {}
",
            self.rows.len(),
            list(&self.table, |a| {
                list(a, |q| format!("({}, {})", q.numer(), q.denom() - 1))
            }),
            self.columns,
            self.cut.data(),
            list(&self.shares, Tree::data),
            list(&self.wide, |y| list(y, Tree::data)),
        )
    }

    /// The part of the weights with shares.
    fn shared(&self, of: impl Fn(&[Tree]) -> Tree) -> Tree {
        let all = self.shares.iter().zip(&self.wide);
        sum(all.map(|(by, y)| Tree::both('*', by, &of(y))))
    }

    /// The same for the given table.
    fn given(&self, of: impl Fn(&[Tree]) -> Tree) -> Tree {
        let column = |a: &Vec<Q>| of(&a.iter().map(Tree::number).collect::<Vec<_>>());
        sum(self.table.iter().map(column))
    }

    /// What the weights leave of the squared length of a vector.
    fn widths(&self) -> Tree {
        let along = |y: &[Tree]| {
            let one = |(i, y)| Tree::both('*', &Tree::Unknown(i), y);
            square(&sum(y.iter().enumerate().map(one)))
        };
        let length = sum((0..self.rows.len()).map(|i| square(&Tree::Unknown(i))));
        let kept = Tree::both('*', &self.cut, &length);
        let kept = Tree::both('+', &kept, &self.shared(along));
        Tree::both('-', &kept, &self.given(along))
    }

    /// The squared distance less what it has to be.
    fn gap(&self) -> Tree {
        let missed = |(a, w): (&Vec<Q>, &Vec<usize>)| {
            let one = |(a, v): (&Q, &Vec<usize>)| {
                let own = v.iter().zip(w).fold(Tree::number(a), |t, (v, w)| {
                    let product = Tree::both('*', &Tree::Unknown(*w), &Tree::Unknown(*v));
                    Tree::both('-', &t, &product)
                });
                square(&own)
            };
            sum(a.iter().zip(self.rows).map(one))
        };
        let squared = |y: &[Tree]| sum(y.iter().map(square));
        let distance = sum(self.table.iter().zip(self.columns).map(missed));
        let cuts = sum(self.rows[0].iter().map(|_| self.cut.clone()));
        let all = Tree::both('+', &distance, &cuts);
        let all = Tree::both('+', &all, &self.shared(squared));
        Tree::both('-', &all, &self.given(squared))
    }
}
