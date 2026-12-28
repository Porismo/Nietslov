//! Steps of a proof that go on with another point: linear motions, a common
//! factor, and unknowns that change places.
use super::{
    after, common, definition, measure, ratio, refused, tree, Aim, Kind, Known, Row, Source,
    Square, Squares, Step, Writer, Zeros, BAD,
};
use crate::{
    goal::{
        input::Tree,
        projection::number,
        squares::{
            polynomial::{Monomial, Poly},
            steps::Move,
            symmetry::permuted,
        },
    },
    Int, Rational as Q, Result,
};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

const TURN: &str = include_str!("../lean/Turn.lean");
pub(super) const SCALE: &str = include_str!("../lean/Scale.lean");
const SORT: &str = include_str!("../lean/Sort.lean");
/// Small steps reach every distance.
pub(super) const LIMIT: &str = " (archimedean : Archimedean K)";

/// The library files that these proofs need beside the common one.
pub(super) fn checkers(proofs: &[Squares]) -> Vec<&'static str> {
    let of = |step: &Step| match step {
        Step::Turn { .. } => Some(TURN),
        Step::Scale { .. } => Some(SCALE),
        Step::Sort { .. } => Some(SORT),
        _ => None,
    };
    let steps = proofs.iter().flat_map(|p| &p.steps);
    let used: Vec<_> = steps.filter_map(of).collect();
    let all = [TURN, SCALE, SORT].into_iter();
    all.filter(|c| used.contains(c)).collect()
}

/// Whether some proof changes the coordinates by linear motions.
pub(super) fn turns(proofs: &[Squares]) -> bool {
    checkers(proofs).contains(&TURN)
}

/// Linear motions, and the equations that were solved after them.
pub(super) struct Turned {
    /// How many unknowns had another expression before.
    pub at: usize,
    /// What was known there.
    pub before: Known,
    /// How many equations there were. The velocities follow them.
    pub rows: usize,
    pub rest: Vec<Tree>,
    pub solved: Vec<Solved>,
}

/// An unknown, its value and the factor of the equation that shows it.
pub(super) struct Solved {
    pub known: Known,
    pub unknown: usize,
    pub by: Tree,
    pub equation: Zeros,
}

impl Solved {
    fn claim(&self) -> Tree {
        Tree::both('-', &Tree::Unknown(self.unknown), &self.by)
    }
}

/// Rows that are not negative, positive ones and equations.
type Lists = [Vec<Listed>; 3];

/// A row in terms of the unknowns that are left.
struct Listed {
    /// Its place in the statement.
    row: usize,
    tree: Tree,
    /// How many times larger it is.
    by: Q,
    proof: String,
}

/// A theorem on another point, and the rows that hold there besides: two
/// sides, how they compare, and where the theorem says so.
struct Renewed {
    theorem: String,
    rows: Vec<(Tree, Tree, Kind, String)>,
}

/// A row this many times.
fn part(row: usize, by: Q) -> Square {
    Square {
        by,
        rows: vec![row],
        form: Poly::constant(Q::one()),
    }
}

impl Writer {
    /// Linear motions as data, and the velocities that vanish at last.
    pub(super) fn turn(
        &mut self,
        weights: &BTreeMap<String, String>,
        moves: &[Move],
        left: &mut usize,
    ) -> Result<()> {
        let (before, rows) = (self.known()?, self.stage.s.equal.len());
        let step = Step::Turn {
            weights: weights.clone(),
            moves: moves.to_vec(),
        };
        self.stage.apply(step, left)?;
        let mut moved = BTreeSet::new();
        let mut all = vec![];
        for m in moves {
            let mut motions = vec![];
            for motion in &m.motions {
                let mut own = vec![];
                for (n, by) in motion {
                    let mut p = Poly::default();
                    for (k, c) in by {
                        p.add(Monomial::power(self.index(k)?, 1), number(c)?);
                    }
                    moved.insert(self.index(n)?);
                    own.push((self.index(n)?, tree(&p, 0)));
                }
                motions.push(definition(&own));
            }
            all.push(format!(
                "({}, [{}])",
                self.index(&m.unknown)?,
                motions.join(", ")
            ));
        }
        let mut sizes = vec![];
        for i in moved {
            let name = &self.stage.s.names[i];
            sizes.push((i, weights.get(name).map_or(Ok(Q::one()), |w| number(w))?));
        }
        let unit = Q::from_integer(common(sizes.iter().map(|x| &x.1)));
        let sizes: Vec<_> = sizes
            .iter()
            .map(|(i, w)| format!("({i}, {})", (w * &unit).to_integer() - 1))
            .collect();
        self.data += &format!(
            "def weights : List (Nat × Nat) := [{}]\ndef motions : Moves := [{}]\n",
            sizes.join(", "),
            all.join(", ")
        );
        let rest = self.stage.s.equal[rows..].iter().map(|p| tree(p, 0));
        let rest: Vec<_> = rest.collect();
        self.sources.extend((0..rest.len()).map(Source::Velocity));
        self.turned = Some(Turned {
            at: self.places.len(),
            before,
            rows,
            rest,
            solved: vec![],
        });
        Ok(())
    }

    /// A proof that a tree is not negative, where the motions end.
    pub(super) fn rests(
        &self,
        t: &Turned,
        (own, tree, since): (&str, &Tree, usize),
        squares: &[Square],
        zeros: &[Zeros],
        limit: &str,
    ) -> Result<String> {
        // Equations that some step uses come first, then the velocities. Those
        // of the roots hold before the motions as well.
        let old = |i: &usize| match self.sources.get(*i) {
            Some(Source::Velocity(_)) => None,
            Some(Source::Root(r)) => Some(t.rows + r),
            Some(_) => Some(*i),
            None => Some(t.rows + i - self.sources.len()),
        };
        let solved = t.solved.iter().map(|s| &s.equation);
        let rows: BTreeSet<_> = solved.chain(zeros).flat_map(|z| &z.rows).collect();
        let rows: Vec<_> = rows.into_iter().filter(|i| old(i).is_some()).collect();
        let mut all: BTreeMap<_, _> = rows.iter().enumerate().map(|(at, i)| (**i, at)).collect();
        all.extend((0..t.rest.len()).map(|v| (t.rows + v, rows.len() + v)));
        let first = rows.iter().enumerate();
        let first = first.filter_map(|(at, i)| Some((old(i)?, at)));
        let first: BTreeMap<_, _> = first.collect();
        let mut used = [BTreeMap::new(), all];
        let mut solved = vec![];
        for s in &t.solved {
            let (by, degree) = measure(&s.claim(), &[]);
            let equation = std::slice::from_ref(&s.equation);
            let own = s
                .known
                .data((&by.into(), degree), &[], equation, &mut used)?;
            let by = s.by.data();
            solved.push(format!(
                "({}, {by}, {}, [{}])",
                s.unknown,
                own.size.replace(' ', ", "),
                own.zeros
            ));
        }
        let (by, degree) = after(tree, &self.places[since..], self.names.len());
        let end = self.known()?;
        let last = end.data((&by.into(), degree), squares, zeros, &mut used)?;
        used[1] = first;
        let start = after(tree, &self.places[since..t.at], self.names.len()).1;
        let degree = |rows: &[Option<Row>], used: &BTreeMap<usize, usize>| {
            let rows = used.keys().filter_map(|i| rows[*i].as_ref());
            rows.map(|r| r.degree).max().unwrap_or(0)
        };
        let least = degree(&t.before.least, &used[0]);
        let most = least
            .max(degree(&t.before.zero, &used[1]))
            .max(start)
            .max(2);
        let (least, first) = Known::rows(&t.before.least, &used[0]);
        let (zero, second) = Known::rows(&t.before.zero, &used[1]);
        let shown = "(by decide +kernel)";
        Ok(format!(
            "(turned {limit} {} weights motions [{least}] [{zero}] {own} [{}] {} {} [{}] [{}] {shown} {shown} {shown} {first} {second})",
            t.before.point(),
            solved.join(", "),
            most + 1,
            last.size,
            last.squares,
            last.zeros
        ))
    }

    /// A proof that a sum is positive. This share of a positive row is a part
    /// of it, and so are some rows that are not negative.
    fn positive(
        &self,
        known: &Known,
        sum: &Tree,
        (row, share): (usize, &Q),
        others: &[usize],
    ) -> Result<String> {
        let (claim, k) = self.least[row].as_ref().ok_or(BAD)?;
        let own = &self.claims[*claim];
        if own.kind != Kind::Least(true) {
            return Err(refused("a sum without a positive part"));
        }
        // The sum this many times is at least the row as it was stated.
        let n = (k / share).ceil();
        let mut all: Vec<_> = others.iter().map(|i| part(*i, n.clone())).collect();
        let rest = &n * share - k;
        if !rest.is_zero() {
            all.push(part(row, rest));
        }
        let first = known.least[row].as_ref().ok_or(BAD)?;
        let tree = format!("(.sub (.mul (.num {n}) {}) {})", sum.data(), first.tree);
        let (by, degree) = after(&own.tree, &self.places[own.since..], self.names.len());
        let (unit, top) = measure(sum, &[]);
        let size = (&by.lcm(&unit).into(), degree.max(top));
        let shown = known.show(&tree, size, &all, &[], false)?;
        Ok(format!("(more {shown} (rise {}))", self.path(*claim)))
    }

    /// Every row that has a proof.
    fn lists(&self, known: &Known) -> Result<Lists> {
        let mut lists = Lists::default();
        let s = &self.stage.s;
        for (row, (p, from)) in s.least.iter().zip(&self.least).enumerate() {
            let Some((claim, _)) = from else { continue };
            let (own, strict) = (p.primitive(), self.claims[*claim].kind == Kind::Least(true));
            let (tree, by) = (tree(&own, 0), ratio(&own, p).ok_or(BAD)?);
            let proof = if strict {
                self.positive(known, &tree, (row, &by), &[])?
            } else {
                let (unit, degree) = measure(&tree, &[]);
                let all = [part(row, by.clone())];
                known.show(&tree.data(), (&unit.into(), degree), &all, &[], false)?
            };
            lists[usize::from(strict)].push(Listed {
                row,
                tree,
                by,
                proof,
            });
        }
        for (row, (p, from)) in s.equal.iter().zip(&known.zero).enumerate() {
            // An equation that a step solved says nothing more, and one of a
            // root is not about the point.
            let root = matches!(self.sources[row], Source::Root(_));
            if from.is_none() || p.is_zero() || root {
                continue;
            }
            let own = p.primitive();
            let (tree, by) = (tree(&own, 0), ratio(&own, p).ok_or(BAD)?);
            let (unit, degree) = measure(&tree, &[]);
            let all = [Zeros {
                by: Poly::constant(by.clone()),
                rows: vec![row],
            }];
            let proof = known.show(&tree.data(), (&unit.into(), degree), &[], &all, true)?;
            lists[2].push(Listed {
                row,
                tree,
                by,
                proof,
            });
        }
        Ok(lists)
    }

    /// Go on with another point. Every row holds there too, and the objective
    /// has the same value.
    pub(super) fn renew(&mut self, step: &Step, left: &mut usize) -> Result<()> {
        if self.squared.is_some() {
            return Err(refused("this order of steps"));
        }
        let (k, known) = (self.claims.len(), self.known()?);
        let lists = self.lists(&known)?;
        let trees = lists.each_ref().map(|l| {
            let trees: Vec<_> = l.iter().map(|x| x.tree.data()).collect();
            format!("[{}]", trees.join(", "))
        });
        let trees = trees.join(" ");
        let proofs = lists.each_ref().map(|l| {
            let add = |all, x: &Listed| format!("(row {} {all})", x.proof);
            l.iter().rfold("no_rows".to_string(), add)
        });
        let proofs = proofs.join(" ");
        let point = known.point();
        let new = match step {
            Step::Scale { powers, sum } => {
                self.scaled(&known, (powers, sum), (&point, &trees, &proofs))?
            }
            Step::Sort { unknowns } => self.sorted(&lists, unknowns, (&point, &trees, &proofs))?,
            _ => return Err(BAD.into()),
        };
        self.script += &format!("    obtain ⟨y{k}, q{k}⟩ := {}\n", new.theorem);
        // The roots stay what they are.
        let count = self.numbers.known.from;
        let mut names = self.texts();
        for (i, name) in names[..count].iter_mut().enumerate() {
            *name = format!("(y{k} {i})");
        }
        self.restate(&known, &names)?;
        // Every row becomes a claim about the new point.
        let mut least = vec![None; self.stage.s.least.len()];
        let mut equal = vec![None; self.stage.s.equal.len()];
        let zero = Tree::Number(Int::zero());
        let kinds = [Kind::Least(false), Kind::Least(true), Kind::Equal];
        for (l, (rows, kind)) in lists.iter().zip(kinds).enumerate() {
            for (j, own) in rows.iter().enumerate() {
                let of = if l == 2 { &mut equal } else { &mut least };
                of[own.row] = Some((self.claims.len(), own.by.clone()));
                let path = format!("q{k}{}.1{}.1", ".2".repeat(l), ".2".repeat(j));
                self.state((&own.tree, &zero, kind), &names, &path)?;
            }
        }
        for (a, b, kind, path) in new.rows {
            let of = if kind == Kind::Equal {
                &mut equal
            } else {
                &mut least
            };
            of.push(Some((self.claims.len(), Q::one())));
            self.state((&a, &b, kind), &names, &format!("q{k}.2.2.2.1{path}"))?;
        }
        let all: Vec<_> = (k..self.claims.len()).map(|c| format!("h{c}")).collect();
        let all = all.join(" ");
        for (i, name) in self.names[..count].iter_mut().enumerate() {
            if let Some(name) = name {
                *name = format!("x{k}_{i}");
                self.script += &format!("    generalize y{k} {i} = {name} at {all} ⊢\n");
            }
        }
        let mut sources: Vec<_> = (0..equal.len()).map(Source::Row).collect();
        for (new, old) in sources.iter_mut().zip(&self.sources) {
            if let Source::Root(r) = old {
                *new = Source::Root(*r);
            }
        }
        self.sources = sources;
        (self.least, self.equal) = (least, equal);
        self.stage.apply(step.clone(), left)
    }

    /// From now on the bound is to be shown at the point with these names. The
    /// objective has the same value there.
    fn restate(&mut self, known: &Known, names: &[String]) -> Result<()> {
        let (k, at, fixed) = (self.claims.len(), self.places.len(), self.aim.fixed);
        let mut poly = self.stage.s.objective.clone();
        let (objective, worth) = (tree(&poly, 0), self.numbers.named(&self.aim.worth));
        poly.combine(&worth, &-Q::one());
        let aim = Tree::both('-', &objective, &tree(&worth, 0));
        let (by, degree) = measure(&aim, &[]);
        let how = if fixed { "still" } else { "back" };
        let row = vec![Some(Row {
            tree: format!("gain{k}"),
            proof: format!("r{k}"),
            by: by.into(),
            degree,
            poly,
        })];
        let mut from = Known {
            names: known.names.clone(),
            ..Known::default()
        };
        let (mut squares, mut zeros) = (vec![], vec![]);
        let says = |own: &str| match fixed {
            true => format!("{own} = (0 : K)"),
            false => format!("(0 : K) ≤ {own}"),
        };
        if fixed {
            from.zero = row;
            zeros.push(Zeros {
                by: Poly::constant(Q::one()),
                rows: vec![0],
            });
        } else {
            from.least = row;
            squares.push(part(0, Q::one()));
        }
        let Aim { tree, since, .. } = &self.aim;
        let (by, degree) = after(tree, &self.places[*since..], self.names.len());
        let old = Self::present(&self.aim.name, *since, at);
        let shown = from.show(&old, (&by.into(), degree), &squares, &zeros, fixed)?;
        self.script += &format!(
            "    suffices g{k} : {} by
      have r{k} : {} := {how} q{k}.2.2.2.2 g{k}
      have g := {} {shown}
      exact g
",
            says(&aim.text(names)?),
            says(&format!("gain{k}.val {}", from.point())),
            self.aim.how
        );
        self.data += &format!("def gain{k} : Tree := {}\n", aim.data());
        self.aim = Aim {
            name: format!("gain{k}"),
            tree: aim,
            since: at,
            fixed,
            how: "",
            worth: self.aim.worth.clone(),
        };
        Ok(())
    }

    /// The unknowns divided by powers of a positive sum, which becomes one.
    fn scaled(
        &self,
        known: &Known,
        (powers, sum): (&BTreeMap<String, i32>, &[String]),
        (point, trees, proofs): (&str, &str, &str),
    ) -> Result<Renewed> {
        let all = sum.iter().map(|n| self.index(n));
        let all = all.collect::<Result<Vec<_>>>()?;
        let unit = sum.first().and_then(|n| powers.get(n));
        let unit = unit.filter(|k| **k != 0).ok_or(BAD)?;
        let mut weights = vec![];
        for (n, by) in powers {
            if by % unit != 0 {
                return Err(refused("a common factor under a root"));
            }
            weights.push(format!("({}, {})", self.index(n)?, -(by / unit)));
        }
        let mut p = Poly::default();
        all.iter()
            .for_each(|i| p.combine(&Poly::unknown(*i), &Q::one()));
        let total = tree(&p, 0);
        // Each unknown is a row, and one of them is positive.
        let least = &self.stage.s.least;
        let row = |i: &usize| least.iter().position(|p| *p == Poly::unknown(*i));
        let rows = all.iter().map(row).collect::<Option<Vec<_>>>();
        let mut rows = rows.ok_or(BAD)?;
        let strict = |i: &usize| {
            let from = self.least[*i].as_ref();
            from.is_some_and(|f| self.claims[f.0].kind == Kind::Least(true))
        };
        let first = rows.remove(rows.iter().position(strict).unwrap_or(0));
        let above = self.positive(known, &total, (first, &Q::one()), &rows)?;
        let one = Tree::Number(Int::one());
        Ok(Renewed {
            theorem: format!(
                "scaled {point} [{}] {trees} {} {} (by decide +kernel) {above} {proofs}",
                weights.join(", "),
                total.data(),
                tree(&self.stage.s.objective, 0).data()
            ),
            rows: vec![(total, one, Kind::Equal, String::new())],
        })
    }

    /// The unknowns in ascending order. Neighbours in the list can change
    /// places, which takes every row to a row.
    fn sorted(
        &self,
        lists: &Lists,
        unknowns: &[String],
        (point, trees, proofs): (&str, &str, &str),
    ) -> Result<Renewed> {
        let s = &self.stage.s;
        let all = unknowns.iter().map(|n| self.index(n));
        let all = all.collect::<Result<Vec<_>>>()?;
        let (mut moves, mut rows) = (vec![], vec![]);
        let mut most = s.objective.degree().max(1);
        for (j, pair) in all.windows(2).enumerate() {
            let mut g: Vec<_> = (0..self.names.len()).collect();
            g.swap(pair[0], pair[1]);
            let mut to = vec![];
            for (l, rows) in lists.iter().enumerate() {
                let of = if l == 2 { &s.equal } else { &s.least };
                let mut places = vec![];
                for x in rows {
                    most = most.max(of[x.row].degree());
                    let p = permuted(&of[x.row], &g);
                    let same = |y: &Listed| {
                        ratio(&p, &of[y.row]).is_some_and(|k| l == 2 || k.is_positive())
                    };
                    let place = rows.iter().position(same);
                    places.push(place.ok_or_else(|| refused("a row of another form"))?);
                }
                to.push(format!("{places:?}"));
            }
            moves.push(format!("({})", to.join(", ")));
            let gap = Tree::both('-', &Tree::Unknown(pair[1]), &Tree::Unknown(pair[0]));
            let path = format!("{}.1", ".2".repeat(j));
            rows.push((gap, Tree::Number(Int::zero()), Kind::Least(false), path));
        }
        Ok(Renewed {
            theorem: format!(
                "sorted {point} {} {all:?} {trees} {} [{}] (by decide +kernel) {proofs}",
                most + 1,
                tree(&s.objective, 0).data(),
                moves.join(", ")
            ),
            rows,
        })
    }
}
