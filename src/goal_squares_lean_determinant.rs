//! What a bound on a weighted sum says about a determinant, as data for the
//! theorems in `lean/Determinant.lean`.
use super::{
    found,
    inner::{peel, Ladder},
    measure, split, tree, Kind, Known, Poly, Question, Square, Tree, BAD,
};
use crate::{
    goal::{
        input::inner::{outward, Group, Step, Table},
        squares::{number::Field, scalar::Rationals},
    },
    Int, Rational as Q, Result,
};
use num_traits::{One, Signed, Zero};

pub(super) const CHECKER: &str = include_str!("../lean/Determinant.lean");

pub(super) struct Reached {
    /// The weights as squares of rows, with their shares.
    weights: Vec<(Q, Vec<Q>)>,
    mean: Poly,
    /// The most that the determinant can be. If the table is not positive by
    /// its form, the most that its square can be.
    top: Poly,
    by: By,
}

/// How the objective uses this.
enum By {
    /// The table is positive, so its determinant is above zero.
    Itself,
    /// An even power comes first, and only needs the square.
    Square,
    /// The root of the bound for the square.
    Root(Poly),
}

/// The trees that the theorems speak about.
struct Rows {
    /// Every row of the table in terms of forms, and the shares of these. In a
    /// square table the entries of a row are its forms.
    lines: Vec<Vec<Tree>>,
    shares: Vec<Tree>,
    scales: Vec<Tree>,
    /// What each row of the weights has after its first entry, a one.
    mixes: Vec<Vec<Tree>>,
}

fn none() -> Tree {
    Tree::Number(Int::zero())
}

fn one() -> Tree {
    Tree::Number(Int::one())
}

impl Reached {
    pub fn new(
        table: &Table,
        outer: &Tree,
        sum: &Poly,
        field: &mut Field,
        left: &mut usize,
    ) -> Result<Self> {
        let m = table.weights.len();
        let weights = split(&Rationals, table.weights.clone(), left)?;
        if weights.len() != m || weights.iter().any(|w| !w.0.is_positive()) {
            return Err(BAD.into());
        }
        let mean = sum.scaled(&Q::new(Int::one(), m.into()));
        // The mean is not negative, whatever power follows.
        let ends = [Some(Poly::default()), Some(mean.clone())];
        let [_, top] = outward(field, &[Step::Power(m as u32)], ends, left)?;
        let det: Q = weights.iter().map(|w| &w.0).product();
        let top = top.ok_or(BAD)?.scaled(&det.recip());
        let even = |outer| matches!(peel(outer), Some((Tree::Unknown(_), k, _)) if k % 2 == 0);
        let by = if table.groups.is_some() {
            By::Itself
        } else if even(outer) {
            By::Square
        } else {
            By::Root(field.sqrt(&top).ok_or(BAD)?)
        };
        Ok(Self {
            weights,
            mean,
            top,
            by,
        })
    }

    pub fn numbers(&self) -> impl Iterator<Item = &Poly> {
        let root = match &self.by {
            By::Root(root) => Some(root),
            _ => None,
        };
        [&self.mean, &self.top].into_iter().chain(root)
    }

    fn rows(&self, table: &Table, left: &mut usize) -> Result<Rows> {
        let m = self.weights.len();
        let (shares, lines) = match &table.groups {
            Some(groups) => forms(groups, m, left)?,
            None => {
                let rows = table.entries.chunks(m).map(<[Tree]>::to_vec);
                (vec![one(); m], rows.collect())
            }
        };
        let weights = self.weights.iter().enumerate();
        Ok(Rows {
            lines,
            shares,
            scales: self.weights.iter().map(|w| Tree::number(&w.0)).collect(),
            mixes: weights
                .map(|(k, w)| w.1[k + 1..].iter().map(Tree::number).collect())
                .collect(),
        })
    }

    /// The table as data, and the line that proves `found` from the bound
    /// `sum` on the weighted sum: the determinant is between zero and its
    /// bound, or its square is below its own.
    pub fn found(
        &self,
        table: &Table,
        inner: &str,
        sum: &Question,
        ladder: &Ladder,
        left: &mut usize,
    ) -> Result<(String, String)> {
        let (m, from) = (self.weights.len(), ladder.numbers.known.from);
        let rows = self.rows(table, left)?;
        let square = table.groups.is_none();
        let mut entries = table.entries.clone();
        let (mut stated, mut base) = (rows.lines.clone(), from);
        if square {
            // Unknowns stand for the entries. The roots follow them.
            let roots = ladder.numbers.bounds.len();
            entries.extend((0..roots).map(|r| Tree::Unknown(from + r)));
            let own = |i: usize| (0..m).map(|j| Tree::Unknown(i * m + j)).collect();
            (stated, base) = ((0..m).map(own).collect(), m * m);
        }
        let mut data = format!(
            "def entries : List Tree := {}
def table : Nietslov.Minors.Table where
  lines := {}
  mixes := {}
  scales := {}
  whole := {}
  mean := {}
  top := {}
",
            list(&entries, Tree::data),
            list(&stated, |l| list(l, Tree::data)),
            list(&rows.mixes, |l| list(l, Tree::data)),
            list(&rows.scales, Tree::data),
            table.whole.data(),
            tree(&self.mean, base).data(),
            tree(&self.top, base).data(),
        );

        // What the sum leaves below its bound is `rest`.
        let gap = Tree::both('-', &sum.best, &sum.target);
        let gap = found(
            "(.sub Sum.best Sum.objective)".into(),
            "(gap sum)",
            measure(&gap, &[]),
        );
        // The theorem wants its premises for all unknowns, not for roots only.
        let mut numbers = ladder.numbers.further();
        numbers.known.names = numbers.present();
        let known = Known {
            names: numbers.known.names.clone(),
            least: vec![Some(gap)],
            ..Known::default()
        };
        let mean = ladder.number(&self.mean);
        let rest = Tree::both('*', &Tree::Number(m.into()), &mean);
        let rest = Tree::both('-', &rest, &rows.total());
        let (by, degree) = measure(&rest, &[]);
        let once = Square {
            by: Q::one(),
            rows: vec![0],
            form: Poly::constant(Q::one()),
        };
        let top = ladder.number(&self.top);
        let product = |a, x: &Tree| Tree::both('*', x, &a);
        let room = Tree::both('*', &rows.scales.iter().rfold(one(), product), &top);
        let room = Tree::both('-', &room, &Tree::Power(mean.into(), m as u32));

        let top = top.text(&ladder.names)?;
        let (says, name, own, spare);
        if square {
            let at = |t: &str| format!("({t}.at (Nietslov.Minors.among entries))");
            says = format!("({inner} * {inner}) ≤ {top}");
            name = "square";
            own = at("(table.rest (fun _ => .num 1) table.size)");
            spare = at("table.room");
        } else {
            data += &format!(
                "def shares : List Tree := {}\n",
                list(&rows.shares, Tree::data)
            );
            says = format!("(0 : K) ≤ {inner} ∧ {inner} ≤ {top}");
            name = "products";
            own = "(table.rest (Nietslov.Minors.entry shares) shares.length)".into();
            spare = "table.room".into();
        }
        let rest = known.show(&own, (&by.into(), degree), &[once], &[], false)?;
        let roots = numbers.point(&[]);
        let room = numbers.claim((&spare, &room), Kind::Least(false), &roots, left)?;
        let room = room.strip_prefix("le ").ok_or(BAD)?;
        let mut checks = format!("(B := {}) (by decide)", m + 1);
        if !square {
            // Each entry is a sum of products of forms.
            let most = table.entries.iter().map(|t| measure(t, &[]).1).max();
            let most = most.unwrap_or(0).max(2) + 1;
            checks += &format!(" shares (M := {most}) (by decide +kernel)");
        }
        let line = format!(
            "    have found : {says} := by
      have g := table.{name} {} entries {checks} (by decide +kernel) {rest} {room}
      exact g\n",
            known.point(),
        );
        Ok((data, line))
    }

    /// The bound on the objective from there.
    pub fn after(
        &self,
        inner: &str,
        outer: &Tree,
        ladder: &Ladder,
        field: &Field,
        left: &mut usize,
    ) -> Result<Option<String>> {
        let ends = [Some(Poly::default()), Some(self.top.clone())];
        let top = ladder.number(&self.top);
        let (steps, last) = match &self.by {
            By::Itself => (
                ladder.steps(outer, &ends, field, left)?,
                "    exact g0 _ found.1 found.2\n".to_string(),
            ),
            By::Square => {
                let (_, k, rest) = peel(outer).ok_or(BAD)?;
                let half = k / 2;
                let ends = outward(field, &[Step::Power(half)], ends, left)?;
                let high = ladder.number(ends[1].as_ref().ok_or(BAD)?);
                let own = ladder.least(&Tree::Power(top.into(), half), &high, left)?;
                let (power, high) = (
                    format!("({inner} ^ ({k} : Nat))"),
                    high.text(&ladder.names)?,
                );
                let last = format!(
                    "    have low : (0 : K) ≤ {power} := Nietslov.Range.even_nonneg {half}
    have high : {power} ≤ {high} := Nietslov.Range.square_high {half} found {own}
    exact g0 _ low high\n"
                );
                (ladder.steps(&rest, &ends, field, left)?, last)
            }
            By::Root(root) => {
                let (low, high) = (root.scaled(&-Q::one()), ladder.number(root));
                let own = Tree::both('-', &none(), &high);
                let checks = [
                    ladder.least(&none(), &high, left)?,
                    ladder.least(&top, &Tree::both('*', &high, &high), left)?,
                    ladder.least(&ladder.number(&low), &own, left)?,
                ];
                let last = format!(
                    "    have ends := Nietslov.Range.within (x := {inner}) found {}
    exact g0 _ ends.1 ends.2\n",
                    checks.join(" ")
                );
                let ends = [Some(low), Some(root.clone())];
                (ladder.steps(outer, &ends, field, left)?, last)
            }
        };
        Ok(steps.map(|s| s + &last))
    }
}

fn list<T>(all: &[T], show: impl Fn(&T) -> String) -> String {
    let all: Vec<_> = all.iter().map(show).collect();
    format!("[{}]", all.join(", "))
}

/// Rows of forms, and their shares. Each group of a table that is positive by
/// its form gives one for each square in its numbers.
fn forms(groups: &[Group], m: usize, left: &mut usize) -> Result<(Vec<Tree>, Vec<Vec<Tree>>)> {
    let (mut shares, mut lines) = (vec![], vec![vec![]; m]);
    for g in groups {
        for (by, row) in split(&Rationals, g.numbers.clone(), left)? {
            shares.push(Tree::number(&by));
            for ((line, form), c) in lines.iter_mut().zip(&g.lines).zip(&row) {
                let mut own = Poly::default();
                for (v, by) in form {
                    own.combine(&Poly::unknown(*v), &(by * c));
                }
                line.push(tree(&own, 0));
            }
        }
    }
    Ok((shares, lines))
}

impl Rows {
    /// The weighted sum, with the shape that it has in Lean.
    fn total(&self) -> Tree {
        let plus = |a: &Tree, b: &Tree| Tree::both('+', a, b);
        let times = |a: &Tree, b: &Tree| Tree::both('*', a, b);
        let once = |t: &Tree| times(&one(), t);
        // A row of the weights times the table: its own row comes first.
        let mixed = |k: usize, i: usize| {
            let rest = self.mixes[k].iter().zip(&self.lines[k + 1..]);
            let rest = rest.rfold(none(), |sum, (u, r)| plus(&times(u, &r[i]), &once(&sum)));
            plus(&once(&self.lines[k][i]), &once(&rest))
        };
        let squares = |k: usize| {
            let all = self.shares.iter().enumerate();
            all.rfold(none(), |sum, (i, by)| {
                let own = mixed(k, i);
                plus(&times(by, &times(&own, &own)), &sum)
            })
        };
        let all = self.scales.iter().enumerate();
        all.rfold(none(), |sum, (k, by)| plus(&times(by, &squares(k)), &sum))
    }
}
