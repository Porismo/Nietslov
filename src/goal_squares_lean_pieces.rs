//! A bound that falls apart into pieces without common unknowns. A piece that
//! needs a divisor gets a row of its own. The last identity adds all of them
//! to multiples of the rows.
use super::{
    matrix, measure, moves, points, quotients::Signs, ratio, refused, split, theorem, tree, value,
    Bounded, Kind, Known, Monomial, Part, Poly, Side, Square, Tree, Writer, Zeros, BAD, ROOTS,
};
use crate::{
    goal::{
        input::{Above, Parts, Shown, Sum, SurdPoly},
        squares::{
            draft,
            number::{rational, Field},
            scalar::Rationals,
            steps::Step,
            Statement, GRAIN,
        },
        Goal, PointTable,
    },
    Int, Rational as Q, Result,
};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// The numbers and rows of such a proof in terms of the statement.
struct Reader {
    /// Each unknown. Those after the ones of the question are sums.
    of: Vec<Poly>,
    /// The square root that all numbers share, in the roots of the field.
    root: Poly,
    /// The same among the unknowns.
    named: Poly,
    /// The rows of the statement, and how many times larger they are there. An
    /// equation that only names a sum has none.
    equal: Vec<Option<(usize, Q)>>,
    least: Vec<(usize, Q)>,
    signs: BTreeMap<usize, (usize, Q)>,
}

impl Reader {
    fn poly(&self, p: &SurdPoly, left: &mut usize) -> Result<Poly> {
        let mut out = Poly::default();
        for (m, c) in p {
            let (a, b, _) = c.parts();
            let mut own = self.named.scaled(b);
            own.add(Monomial::ONE, a.clone());
            for &(v, k) in m {
                for _ in 0..k {
                    own = own.product(&self.of[v], left)?;
                }
            }
            out.combine(&own, &Q::one());
        }
        Ok(out)
    }
}

/// The unknowns whose signs such a piece needs.
fn signed(shown: &Shown) -> impl Iterator<Item = usize> + '_ {
    let rows = shown.sum.squares.iter().flat_map(|s| &s.1);
    let rows = rows.filter_map(|a| match a {
        Above::Unknown(v) => Some(*v),
        Above::Row(_) => None,
    });
    let by = shown.by.iter().flat_map(|p| p.0.keys().flatten());
    rows.chain(by.map(|x| x.0))
}

impl Writer {
    /// What these rows say about signs.
    pub(super) fn above(&self, all: &Known, rows: impl IntoIterator<Item = usize>) -> Signs {
        let mut out = Signs {
            known: Known {
                names: all.names.clone(),
                ..Known::default()
            },
            above: vec![],
            plain: (0..self.names.len()).map(Poly::unknown).collect(),
        };
        for i in rows {
            let Some(row) = &all.least[i] else { continue };
            let claim = self.least.get(i).and_then(|f| Some(f.as_ref()?.0));
            let claim = claim.filter(|c| self.claims[*c].kind == Kind::Least(true));
            let proof = claim.map(|c| format!("(rise {})", self.path(c)));
            out.known.least.push(Some(row.clone()));
            out.above.push(proof);
        }
        out
    }

    /// One more inequality for later steps, and where it stands.
    fn more(&mut self, p: Poly, strict: bool, shown: &str) -> Result<usize> {
        self.least.push(Some((self.claims.len(), Q::one())));
        self.add(&p, Kind::Least(strict), shown)?;
        self.stage.s.least.push(p);
        self.stage.s.strict.push(strict);
        Ok(self.stage.s.least.len() - 1)
    }

    fn reader(&mut self, parts: &Parts, root: Poly, left: &mut usize) -> Result<Reader> {
        let mut out = Reader {
            of: (0..parts.given).map(Poly::unknown).collect(),
            named: self.numbers.named(&root),
            root,
            equal: vec![],
            least: vec![],
            signs: BTreeMap::new(),
        };
        for p in &parts.names {
            let own = out.poly(p, left)?;
            out.of.push(own);
        }
        let s = &self.stage.s;
        let find = |rows: &[Poly], p: &Poly, equal: bool| {
            let mut all = rows.iter().enumerate();
            let own = all.find_map(|(i, row)| {
                let k = ratio(row, p).filter(|k| equal || k.is_positive())?;
                Some((i, k))
            });
            own.ok_or_else(|| refused("a row of another form"))
        };
        for p in &parts.equal {
            let p = out.poly(p, left)?;
            let own = (!p.is_zero()).then(|| find(&s.equal, &p, true));
            out.equal.push(own.transpose()?);
        }
        for p in &parts.least {
            let p = out.poly(p, left)?;
            out.least.push(find(&s.least, &p, false)?);
        }
        let shown = || parts.pieces.iter().filter_map(|p| p.1.as_ref());
        let all: BTreeSet<usize> = shown().flat_map(signed).collect();
        let sign = |v: usize| find(&s.least, &Poly::unknown(v), false).ok();
        let mut inside = all.clone();
        for v in &all {
            if let Some(p) = v.checked_sub(parts.given) {
                inside.extend(parts.names[p].keys().flatten().map(|x| x.0));
            }
        }
        let own = inside.iter().filter(|v| **v < parts.given);
        out.signs = own.filter_map(|v| Some((*v, sign(*v)?))).collect();
        // The sign of a sum is one more row.
        for v in all.into_iter().filter(|v| *v >= parts.given) {
            let (p, rows) = (out.of[v].clone(), out.signs.values().map(|x| x.0));
            let of = &parts.names[v - parts.given];
            let own = |i: &usize| {
                of.keys()
                    .flatten()
                    .any(|x| out.signs.get(&x.0).is_some_and(|s| s.0 == *i))
            };
            let signs = self.above(&self.known()?, rows.filter(own));
            let (strict, none) = (parts.positive[v], Poly::default());
            let shown = signs.prove(&tree(&p, 0), &none, strict, left)?;
            let shown = shown.ok_or_else(|| refused("the sign of a sum"))?;
            let row = self.more(p, strict, &shown)?;
            out.signs.insert(v, (row, Q::one()));
        }
        Ok(out)
    }

    /// The squares and the multiples of equations of such a sum.
    fn gathered(
        &self,
        r: &Reader,
        sum: &Sum,
        left: &mut usize,
    ) -> Result<(Vec<Square>, Vec<Zeros>)> {
        let (mut squares, mut zeros) = (vec![], vec![]);
        for (c, all, form) in &sum.squares {
            let (mut by, mut rows) = (Q::one(), vec![]);
            for a in all {
                let (i, k) = match a {
                    Above::Row(j) => &r.least[*j],
                    Above::Unknown(v) => r.signs.get(v).ok_or(BAD)?,
                };
                by /= k;
                rows.push(*i);
            }
            let (a, b, _) = c.parts();
            let mut own = r.root.scaled(b);
            own.add(Monomial::ONE, a.clone());
            let own = self.numbers.positive(&own.scaled(&by), false, left)?;
            let (_, own) = own.ok_or_else(super::irrational)?;
            let form = r.poly(form, left)?;
            let count = self.stage.s.least.len();
            squares.extend(own.into_iter().map(|own| {
                Square {
                    by: own.by,
                    rows: [
                        &rows[..],
                        &own.rows.iter().map(|r| count + r).collect::<Vec<_>>(),
                    ]
                    .concat(),
                    form: form.clone(),
                }
            }));
        }
        for (i, m) in &sum.zeros {
            if let Some((i, k)) = &r.equal[*i] {
                let (by, rows) = (r.poly(m, left)?.scaled(&k.recip()), vec![*i]);
                zeros.push(Zeros { by, rows });
            }
        }
        Ok((squares, zeros))
    }

    /// The multiples of the equations of roots that this identity needs too.
    fn settled(
        &self,
        known: &Known,
        p: Poly,
        (squares, zeros): (&[Square], &[Zeros]),
        left: &mut usize,
    ) -> Result<Vec<Zeros>> {
        let mut rest = p;
        let mut take = |mut own: Poly, rows: &[Option<super::Row>], all: &[usize]| -> Result<()> {
            for r in all {
                own = own.product(&rows[*r].as_ref().ok_or(BAD)?.poly, left)?;
            }
            rest.combine(&own, &-Q::one());
            Ok(())
        };
        for s in squares {
            let own = s.form.times(&s.form).scaled(&s.by);
            take(own, &known.least, &s.rows)?;
        }
        for z in zeros {
            take(z.by.clone(), &known.zero, &z.rows)?;
        }
        let (rest, more) = self.numbers.reduced(rest, self.numbers.known.from, left)?;
        if !rest.is_zero() {
            return Err(BAD.into());
        }
        let of = |z: Zeros| Zeros {
            rows: z.rows.iter().map(|r| self.equation(*r)).collect(),
            ..z
        };
        Ok(more.into_iter().map(of).collect())
    }

    /// A new row that says that a piece is not negative.
    fn piece(
        &mut self,
        r: &Reader,
        (p, shown): (&SurdPoly, &Shown),
        left: &mut usize,
    ) -> Result<usize> {
        let p = r.poly(p, left)?;
        let own = tree(&p, 0);
        let known = self.known()?;
        let (squares, mut zeros) = self.gathered(r, &shown.sum, left)?;
        let mut by = shown.by.iter().map(|(d, k)| {
            let own = tree(&r.poly(d, left)?, 0);
            Ok(if *k == 1 {
                own
            } else {
                Tree::Power(own.into(), *k)
            })
        });
        let first = by.next().transpose()?;
        let by = by.try_fold(first, |a, b: Result<Tree>| {
            Ok::<_, String>(Some(Tree::both('*', &a.ok_or(BAD)?, &b?)))
        })?;
        let whole = match &by {
            Some(by) => Tree::both('*', by, &Tree::Power(own.into(), 1)),
            None => Tree::both('-', &own, &Tree::Number(Int::zero())),
        };
        let plain: Vec<Poly> = (0..self.names.len()).map(Poly::unknown).collect();
        let poly = value(&whole, &plain, left)?;
        zeros.extend(self.settled(&known, poly, (&squares, &zeros), left)?);
        let (unit, degree) = measure(&whole, &[]);
        let size = (&unit.into(), degree);
        let mut text = known.show(&whole.data(), size, &squares, &zeros, false)?;
        if let Some(by) = by {
            let rows: BTreeSet<_> = signed(shown)
                .filter_map(|v| Some(r.signs.get(&v)?.0))
                .collect();
            let above = self
                .above(&known, rows)
                .prove(&by, &Poly::default(), true, left)?;
            let above = above.ok_or_else(|| refused("the sign of a divisor"))?;
            text = format!("factor (k := 0) {above} {text}");
        } else {
            text = format!("le {text}");
        }
        self.more(p, false, &text)
    }

    /// The squares of a quadratic piece.
    fn quadratic(
        &self,
        r: &Reader,
        p: &SurdPoly,
        left: &mut usize,
    ) -> Result<(Vec<Square>, Vec<Zeros>)> {
        let all: BTreeSet<usize> = p.keys().flatten().map(|x| x.0).collect();
        let place = |v: usize| 1 + all.range(..v).count();
        let mut basis = vec![Poly::constant(Q::one())];
        basis.extend(all.iter().map(|v| r.of[*v].clone()));
        let mut gram = vec![vec![Poly::default(); basis.len()]; basis.len()];
        let half = Q::new(Int::one(), 2.into());
        for (m, c) in p {
            let (i, j) = match m[..] {
                [] => (0, 0),
                [(v, 1)] => (0, place(v)),
                [(v, 2)] => (place(v), place(v)),
                [(v, 1), (w, 1)] => (place(v), place(w)),
                _ => return Err(BAD.into()),
            };
            let (a, b, _) = c.parts();
            let mut own = r.root.scaled(b);
            own.add(Monomial::ONE, a.clone());
            for (i, j) in [(i, j), (j, i)] {
                gram[i][j].combine(&own, &half);
            }
        }
        let Some(plain) = matrix(&gram, rational) else {
            return self.completed((&[], &basis), gram, left);
        };
        let mut squares = vec![];
        for (by, row) in split(&Rationals, plain, left)? {
            let mut form = Poly::default();
            row.iter().zip(&basis).for_each(|(c, b)| form.combine(b, c));
            squares.push(Square {
                by,
                rows: vec![],
                form,
            });
        }
        Ok((squares, vec![]))
    }
}

impl Bounded {
    fn pieces(&self, s: Statement, parts: &Parts, root: Poly, left: &mut usize) -> Result<Part> {
        let side = match self.question.task {
            Goal::Maximum => Side::Most,
            Goal::Minimum => Side::Least,
            _ => return Err(BAD.into()),
        };
        let mut numbers = self.question.numbers.further();
        numbers.need(&root, left)?;
        let mut w = self.open(side, s, numbers);
        if let Some(k) = parts.scale {
            let row = parts.equal[k].keys().flatten();
            let sum: Vec<_> = row.map(|x| w.stage.s.names[x.0].clone()).collect();
            let powers = sum.iter().map(|n| (n.clone(), 1)).collect();
            w.step(&Step::Scale { powers, sum }, left)?;
        }
        let r = w.reader(parts, root, left)?;
        let mut rows = vec![];
        for (p, shown) in &parts.pieces {
            if let Some(shown) = shown {
                rows.push(w.piece(&r, (p, shown), left)?);
            }
        }
        let (mut squares, mut zeros) = w.gathered(&r, &parts.linear, left)?;
        squares.extend(rows.into_iter().map(|row| Square {
            by: Q::one(),
            rows: vec![row],
            form: Poly::constant(Q::one()),
        }));
        for (p, _) in parts.pieces.iter().filter(|p| p.1.is_none()) {
            let own = w.quadratic(&r, p, left)?;
            squares.extend(own.0);
            zeros.extend(own.1);
        }
        let mut poly = w.stage.s.objective.clone();
        poly.combine(&w.numbers.named(&w.aim.worth), &-Q::one());
        zeros.extend(w.settled(&w.known()?, poly, (&squares, &zeros), left)?);
        let own = w.close(squares, zeros, "", left)?;
        let script = self.question.opening("h")? + &self.question.shown() + &own.script;
        Ok(Part { script, ..own })
    }
}

/// The source for a proof by pieces. `parts` explains it in terms of the rows.
pub(in crate::goal) fn lean(
    text: &str,
    (best, example, tables): (&str, &BTreeMap<String, String>, &[PointTable]),
    parts: impl FnOnce(&mut usize) -> Result<Option<Parts>>,
    work: usize,
) -> Result<String> {
    let left = &mut work.saturating_mul(GRAIN);
    let Ok(Some((p, s))) = draft(text, left) else {
        return Err(refused("a bound with so many unknowns"));
    };
    let parts = parts(left)?.ok_or_else(|| refused("a piece of another form"))?;
    let mut field = Field::default();
    let value = field.read(best)?;
    let root = match parts.root {
        0 => Poly::default(),
        d => field.read(&format!("sqrt({d})"))?,
    };
    let x = points::values(&s.names, example, tables, &mut field, left)?;
    let (bound, shown) = Bounded::stated((&p, &s), (&field, value), &x, left)?;
    let part = bound.pieces(s, &parts, root, left)?;
    let premises = if field.len() > 0 { ROOTS } else { "" };
    let checkers = parts.scale.map(|_| moves::SCALE);
    let checkers: Vec<_> = checkers.into_iter().collect();
    theorem(&bound.question, &shown, &part, &checkers, premises, left)
}
