//! Quotients in Lean source. A proof first shows that no divisor is zero. Then
//! each quotient becomes a product with the inverses of the divisor's factors.
use super::{
    hypothesis, measure, parts, ratio, rational, tree, value, Bounded, Claim, Kind, Known,
    Monomial, Poly, Question, Row, Square, Tree, Zeros, ORDERED,
};
use crate::{
    goal::{input::cheapest, squares::Kept},
    Int, Rational as Q, Result,
};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::{collections::BTreeSet, iter::repeat_n};

/// A product of more rows than this has no use here.
const MOST: u32 = 16;

/// How a divisor factor is proved nonzero.
enum Nonzero {
    /// Its sign is known (`0 < ±d`), proved as `a{i}`.
    Sign(bool, String),
    /// `d = 0` leads to `False` via a Positivstellensatz refutation, proved as `n{i}`.
    Refuted(String),
}

/// A factor of a divisor. Its claim says that it is not zero.
pub(super) struct Factor {
    pub tree: Tree,
    /// Without a proof here the claim is one more premise.
    sign: Option<Nonzero>,
}

/// Something that is never below zero.
struct Part {
    poly: Poly,
    from: From,
    /// The tree of the same value and a proof that it is more than zero.
    above: Option<(String, String)>,
}

enum From {
    Product(Square),
    Equation(usize, Q),
}

pub(super) fn minus(t: &Tree) -> Tree {
    Tree::both('-', &tree(&Poly::default(), 0), t)
}

/// What the rows say about signs.
pub(super) struct Signs {
    pub known: Known,
    /// The proof that a row is more than zero.
    pub above: Vec<Option<String>>,
    pub plain: Vec<Poly>,
}

impl Signs {
    fn row(&self, t: &Tree, name: String, proof: String, left: &mut usize) -> Result<Row> {
        let (by, degree) = measure(t, &[]);
        Ok(Row {
            tree: name,
            proof,
            by: Q::from_integer(by),
            degree,
            poly: value(t, &self.plain, left)?,
        })
    }

    /// An unknown, or minus an unknown, that is more than zero.
    pub fn unknown(
        &mut self,
        i: usize,
        below: bool,
        proof: String,
        left: &mut usize,
    ) -> Result<()> {
        let x = Tree::Unknown(i);
        let x = if below { minus(&x) } else { x };
        let row = self.row(&x, x.data(), format!("(Std.le_of_lt {proof})"), left)?;
        self.known.least.push(Some(row));
        self.above.push(Some(proof));
        Ok(())
    }

    /// The row that is a multiple of this value, if possible one that is more
    /// than zero.
    pub fn position(&self, p: &Poly) -> Option<usize> {
        let own = |r: &Option<Row>| r.as_ref().is_some_and(|r| ratio(p, &r.poly).is_some());
        let rows = self.known.least.iter().enumerate().filter(|r| own(r.1));
        rows.map(|r| r.0).max_by_key(|i| self.above[*i].is_some())
    }

    /// The product of these powers, if rows know the sign of each odd one.
    fn product(&self, factors: &[(Poly, u32)], left: &mut usize) -> Result<Option<Part>> {
        let rows: Vec<_> = factors.iter().map(|(p, _)| self.position(p)).collect();
        let odd = |(i, (_, k)): (&Option<usize>, &(Poly, u32))| i.is_none() && k % 2 == 1;
        let count: u32 = factors.iter().map(|f| f.1).sum();
        if count > MOST || rows.iter().zip(factors).any(odd) {
            return Ok(None);
        }
        let above = |i: &Option<usize>| i.is_some_and(|i| self.above[i].is_some());
        let strict = rows.iter().all(above);
        let (mut used, mut form) = (vec![], Poly::constant(Q::one()));
        for (i, (p, k)) in rows.into_iter().zip(factors) {
            let odd = if strict { *k } else { k % 2 };
            used.extend(i.into_iter().flat_map(|i| repeat_n(i, odd as usize)));
            for _ in 0..(k - odd) / 2 {
                form = form.product(p, left)?;
            }
        }
        let mut poly = form.product(&form, left)?;
        let mut above: Option<(String, String)> = None;
        for i in &used {
            let row = self.known.least[*i].as_ref().ok_or(super::BAD)?;
            poly = poly.product(&row.poly, left)?;
            if let (true, Some(g)) = (strict, &self.above[*i]) {
                above = Some(match above {
                    None => (row.tree.clone(), g.clone()),
                    Some((t, h)) => (
                        format!("(.mul {t} {})", row.tree),
                        format!("(mul_pos {h} {g})"),
                    ),
                });
            }
        }
        let (by, rows) = (Q::one(), used);
        Ok(Some(Part {
            poly,
            from: From::Product(Square { by, rows, form }),
            above,
        }))
    }

    /// The products in the terms of a sum.
    fn products(&self, t: &Tree, out: &mut Vec<Part>, left: &mut usize) -> Result<()> {
        if let Tree::Both('+' | '-', a, b) = t {
            self.products(a, out, left)?;
            return self.products(b, out, left);
        }
        let (mut open, mut all) = (vec![(t, 1)], vec![]);
        while let Some((t, k)) = open.pop() {
            match t {
                Tree::Both('*', a, b) => open.extend([(&**a, k), (&**b, k)]),
                Tree::Power(a, j) => open.push((a, k * j)),
                Tree::Quotient(_, _, own) => open.push((own, k)),
                Tree::Over(a, _) => open.push((a, k)),
                _ => all.push((value(t, &self.plain, left)?, k)),
            }
        }
        all.retain(|(p, _)| p.degree() > 0);
        if !all.is_empty() {
            out.extend(self.product(&all, left)?);
        }
        Ok(())
    }

    /// What a tree with these terms can be a sum of.
    fn parts(&self, t: &Tree, terms: &[&Poly], left: &mut usize) -> Result<Vec<Part>> {
        let one = Poly::constant(Q::one());
        let product = |rows| {
            let (by, form) = (Q::one(), one.clone());
            From::Product(Square { by, rows, form })
        };
        let mut out = vec![Part {
            poly: one.clone(),
            from: product(vec![]),
            above: Some(("(.num 1)".into(), "one_pos".into())),
        }];
        for (i, (row, above)) in self.known.least.iter().zip(&self.above).enumerate() {
            let row = row.as_ref().ok_or(super::BAD)?;
            out.push(Part {
                poly: row.poly.clone(),
                from: product(vec![i]),
                above: above.clone().map(|g| (row.tree.clone(), g)),
            });
        }
        for (i, row) in self.known.zero.iter().enumerate() {
            for by in [Q::one(), -Q::one()] {
                out.push(Part {
                    poly: row.as_ref().ok_or(super::BAD)?.poly.scaled(&by),
                    from: From::Equation(i, by),
                    above: None,
                });
            }
        }
        for m in terms.iter().flat_map(|p| p.0.keys()) {
            let powers: Vec<_> = m.powers().map(|(i, k)| (Poly::unknown(i), k)).collect();
            if powers.iter().map(|x| x.1).sum::<u32>() > 1 {
                out.extend(self.product(&powers, left)?);
            }
        }
        self.products(t, &mut out, left)?;
        Ok(out)
    }

    /// Whether a value is below zero wherever the rows hold, or above it, and
    /// a proof.
    fn find(&self, t: &Tree, left: &mut usize) -> Result<Option<(bool, String)>> {
        for below in [false, true] {
            let own = if below { minus(t) } else { t.clone() };
            if let Some(proof) = self.prove(&own, &Poly::default(), true, left)? {
                return Ok(Some((below, proof)));
            }
        }
        Ok(None)
    }

    /// The same by a proof of the certificate, if that needs no more than
    /// squares with rational numbers.
    fn proved<'a>(
        &self,
        t: &Tree,
        kept: &'a [Kept],
        left: &mut usize,
    ) -> Result<Option<(bool, String)>> {
        let p = value(t, &self.plain, left)?;
        let own = |k: &'a Kept| {
            (!k.refuted)
                .then(|| ratio(&p, &k.s.objective).map(|r| (k, r)))
                .flatten()
        };
        let Some((own, k)) = kept.iter().find_map(own) else {
            return Ok(None);
        };
        let (s, proof) = (&own.s, own.proof);
        let plain = proof.steps.is_empty() && proof.power == 0;
        let Some(least) = rational(&own.value).filter(|_| plain) else {
            return Ok(None);
        };
        // A multiple of it is one more than something that is not negative.
        let below = k.is_negative();
        let times = (k.abs() * &least).recip().ceil();
        let k = k.abs() * &times;
        let mut squares = vec![Square {
            by: &k * least - Q::one(),
            rows: vec![],
            form: Poly::constant(Q::one()),
        }];
        for block in &proof.squares {
            let Some(own) = parts(block, &s.names, left)? else {
                return Ok(None);
            };
            squares.extend(own.into_iter().map(|(own, _)| Square {
                by: own.by * &k,
                ..own
            }));
        }
        let mut zeros = vec![];
        for (i, by) in &proof.equations {
            let (by, rows) = (Poly::read(by, &s.names)?.scaled(&k), vec![*i]);
            zeros.push(Zeros { by, rows });
        }
        let named = |rows: &[Option<Row>], p: &Poly, equal: bool| {
            rows.iter().flatten().find_map(|row| {
                let more = ratio(&row.poly, p).filter(|k| equal || k.is_positive())?;
                Some(Row {
                    by: &row.by * more,
                    poly: p.clone(),
                    ..row.clone()
                })
            })
        };
        let rows = |own: &[Poly], rows: &[Option<Row>], equal| {
            let own = own.iter().map(|p| named(rows, p, equal));
            own.collect()
        };
        let known = Known {
            least: rows(&s.least, &self.known.least, false),
            zero: rows(&s.equal, &self.known.zero, true),
            ..self.known.clone()
        };
        let own = if below { minus(t) } else { t.clone() };
        let (by, degree) = measure(&own, &[]);
        let tree = format!("(.sub (.mul (.num {times}) {}) (.num 1))", own.data());
        // Some row may have another form in the question.
        let shown = known.show(&tree, (&by.into(), degree), &squares, &zeros, false);
        let proof = |shown| (below, format!("(more (n := {times}) {shown} one_pos)"));
        Ok(shown.ok().map(proof))
    }

    /// The proof that a tree is more than zero, or that it is not below: a
    /// multiple of it is a sum of parts, one of them more than zero. These
    /// terms can also occur in them.
    pub fn prove(
        &self,
        t: &Tree,
        terms: &Poly,
        strict: bool,
        left: &mut usize,
    ) -> Result<Option<String>> {
        let p = value(t, &self.plain, left)?;
        let parts = self.parts(t, &[&p, terms], left)?;
        let side = p.scaled(&-Q::one());
        let all = || parts.iter().map(|x| &x.poly).chain([&side]);
        let keys: BTreeSet<_> = all().flat_map(|p| p.0.keys().copied()).collect();
        let row = |m: &Monomial| all().map(|p| p.get(*m)).chain([Q::zero()]).collect();
        let mut rows: Vec<Vec<Q>> = keys.iter().map(row).collect();
        let one = |b: bool| Q::from_integer(u8::from(b).into());
        let above = parts.iter().map(|x| one(strict && x.above.is_some()));
        rows.push(above.chain([one(!strict), Q::one()]).collect());
        let mut cost = vec![Q::one(); parts.len()];
        cost.extend([Q::zero(), Q::zero()]);
        let Some([x, _]) = cheapest(rows, cost, left)? else {
            return Ok(None);
        };
        let (x, share) = x.split_at(parts.len());
        if !share[0].is_positive() {
            return Ok(None);
        }
        let x: Vec<_> = x.iter().map(|x| x / &share[0]).collect();
        let mut above = parts.iter().zip(&x);
        let first = above.position(|(p, x)| strict && p.above.is_some() && x.is_positive());
        self.shown(t, &parts, &x, first).map(Some)
    }

    /// The proof that the sum of these multiples of parts is not below zero. It
    /// is above if the first one is: some multiple of the sum is at least that
    /// part.
    fn shown(&self, own: &Tree, parts: &[Part], x: &[Q], first: Option<usize>) -> Result<String> {
        let times = first.map_or(Q::one(), |i| x[i].recip().ceil());
        let (mut squares, mut zeros) = (vec![], vec![]);
        for (k, (part, x)) in parts.iter().zip(x).enumerate() {
            let by = x * &times - Q::from_integer(u8::from(Some(k) == first).into());
            match &part.from {
                _ if by.is_zero() => {}
                From::Product(s) => squares.push(Square {
                    by,
                    rows: s.rows.clone(),
                    form: s.form.clone(),
                }),
                From::Equation(i, sign) => zeros.push(Zeros {
                    by: Poly::constant(by * sign),
                    rows: vec![*i],
                }),
            }
        }
        let (mut by, mut degree) = measure(own, &[]);
        let Some(first) = first else {
            let size = (&by.into(), degree);
            return (self.known).show(&own.data(), size, &squares, &zeros, false);
        };
        if let From::Product(s) = &parts[first].from {
            let rows = s.rows.iter().filter_map(|i| self.known.least[*i].as_ref());
            let part = rows.fold((crate::Int::one(), 0), |(b, d), r| {
                (b * r.by.numer(), d + r.degree)
            });
            (by, degree) = (by.lcm(&part.0), degree.max(part.1));
        }
        let (above, proof) = parts[first].above.as_ref().ok_or(super::BAD)?;
        let tree = format!("(.sub (.mul (.num {times}) {}) {above})", own.data());
        let size = (&by.into(), degree);
        let shown = self.known.show(&tree, size, &squares, &zeros, false)?;
        Ok(format!("(more (n := {times}) {shown} {proof})"))
    }
}

/// Whether a tree has an unknown from here on.
pub(super) fn uses(t: &Tree, from: usize) -> bool {
    match t {
        Tree::Number(_) => false,
        Tree::Unknown(i) => *i >= from,
        Tree::Both(_, a, b) => uses(a, from) || uses(b, from),
        Tree::Over(a, _) | Tree::Power(a, _) | Tree::Quotient(_, _, a) => uses(a, from),
    }
}

/// The unknown that a row compares with zero.
fn alone(t: &Tree) -> Option<usize> {
    match t {
        Tree::Both('-', a, b) => match (&**a, &**b) {
            (Tree::Unknown(i), Tree::Number(n)) if n.is_zero() => Some(*i),
            _ => None,
        },
        _ => None,
    }
}

impl Question {
    /// Look for the signs of the divisors. Those without one stay premises.
    /// The certificate may have proofs for some.
    pub(super) fn signs(
        &mut self,
        factors: Vec<Tree>,
        kept: &[Kept],
        left: &mut usize,
    ) -> Result<()> {
        let sign = || Some(Nonzero::Sign(false, String::new()));
        let new = |tree| Factor { tree, sign: sign() };
        self.factors = factors.into_iter().map(new).collect();
        loop {
            let mut again = false;
            self.divs.clear();
            for i in 0..self.factors.len() {
                if self.factors[i].sign.is_some() {
                    let sign = self.sign(i, kept, left)?;
                    again |= sign.is_none();
                    self.factors[i].sign = sign;
                }
            }
            // One more premise changes how the others are found.
            if !again {
                return Ok(());
            }
        }
    }

    /// What the rows say about signs, with the inverses of the first divisors.
    pub(super) fn known(&self, i: usize, left: &mut usize) -> Result<Signs> {
        let count = self.count + i;
        let mut s = Signs {
            known: Known::default(),
            above: vec![],
            plain: (0..self.names.len()).map(Poly::unknown).collect(),
        };
        s.known.names = self.names[..count].iter().cloned().enumerate().collect();
        let rows = self.claims.len() - self.factors.len();
        for (k, c) in self.claims[..rows].iter().enumerate() {
            if uses(&c.tree, count) {
                continue;
            }
            let (name, path) = (format!("row{k}"), self.path(k));
            let how = match c.kind {
                Kind::Least(true) => "wide",
                Kind::Least(false) => "gap",
                Kind::Equal => "level",
                Kind::Apart => continue,
            };
            let row = s.row(&c.tree, name, format!("({how} {path})"), left)?;
            if c.kind == Kind::Equal {
                s.known.zero.push(Some(row));
                continue;
            }
            let strict = c.kind == Kind::Least(true);
            if let (true, Some(v)) = (strict, alone(&c.tree)) {
                s.unknown(v, false, path, left)?;
                continue;
            }
            s.known.least.push(Some(row));
            s.above.push(strict.then(|| format!("(rise {path})")));
        }
        for (j, f) in self.factors[..i].iter().enumerate() {
            let k = self.claims.len() + j;
            let (name, proof) = (format!("row{k}"), format!("(level h{k})"));
            let row = s.row(&self.inverses[j].tree, name, proof, left)?;
            s.known.zero.push(Some(row));
            if let Some(Nonzero::Sign(below, _)) = f.sign {
                let how = if below { "undone_neg" } else { "undone_pos" };
                let proof = format!("({how} h{k} a{j})");
                s.unknown(self.count + j, below, proof, left)?;
            }
        }
        Ok(s)
    }

    /// The proof that an expression is never below zero, by the signs in it.
    pub(super) fn not_below(&self, t: &Tree, left: &mut usize) -> Result<Option<String>> {
        let s = self.known(self.factors.len(), left)?;
        s.prove(t, &Poly::default(), false, left)
    }

    /// The divisors whose inverses would have these numbers or later ones.
    pub(super) fn divisors(&self, from: usize) -> Vec<Tree> {
        let all = self.factors.iter().skip(from.saturating_sub(self.count));
        all.map(|f| f.tree.clone()).collect()
    }

    fn sign(&mut self, i: usize, kept: &[Kept], left: &mut usize) -> Result<Option<Nonzero>> {
        let count = self.count + i;
        let mut s = self.known(i, left)?;
        let t = self.factors[i].tree.clone();
        let zero = |t: &Tree, below| {
            let t = if below { minus(t) } else { t.clone() };
            t.flat(&self.names)
        };
        // The signs of the unknowns give those of their products.
        let mut lines = String::new();
        let p = value(&t, &s.plain, left)?;
        for v in (0..count).filter(|v| p.uses(*v)) {
            if s.position(&Poly::unknown(v)).is_some() {
                continue;
            }
            let x = Tree::Unknown(v);
            if let Some((below, proof)) = s.find(&x, left)? {
                let text = zero(&x, below)?;
                lines +=
                    &format!("    have b{v} : (0 : K) < {text} := by have g := {proof}; exact g\n");
                s.unknown(v, below, format!("b{v}"), left)?;
            }
        }
        let found = match s.find(&t, left)? {
            None => s.proved(&t, kept, left)?,
            own => own,
        };
        if let Some((below, proof)) = found {
            let text = zero(&t, below)?;
            lines +=
                &format!("    have a{i} : (0 : K) < {text} := by have g := {proof}; exact g\n");
            return Ok(Some(Nonzero::Sign(below, lines)));
        }
        // Check whether a Positivstellensatz refutation proves `t ≠ 0`.
        let matched = kept
            .iter()
            .find(|k| k.refuted && k.s.equal.last().is_some_and(|d| ratio(&p, d).is_some()));
        let Some(own) = matched else {
            return Ok(None);
        };
        if own.proof.power > 0 || own.s.names.len() > self.count {
            return Ok(None);
        }
        let rows = self.claims.len() - self.factors.len();
        let mut sub_claims = vec![];
        let mut arg_paths = vec![];
        for k in 0..rows {
            let c = &self.claims[k];
            if uses(&c.tree, self.count) {
                continue;
            }
            sub_claims.push(Claim {
                since: 0,
                ..c.clone()
            });
            arg_paths.push(self.path(k));
        }
        let t_flat = t.flat(&self.names)?;
        let hd_idx = sub_claims.len();
        sub_claims.push(Claim {
            text: format!("{t_flat} = (0 : K)"),
            flat: format!("{t_flat} = (0 : K)"),
            tree: Tree::both('-', &t, &Tree::Number(Int::zero())),
            kind: Kind::Equal,
            since: 0,
        });
        let sub_names = self.names[..self.count].to_vec();
        let Ok(part) = Bounded::refute_divisor(
            sub_claims.clone(),
            sub_names.clone(),
            self.exact,
            own.s.clone(),
            own.proof,
            left,
        ) else {
            return Ok(None);
        };
        let mut row_defs = String::new();
        for (k, c) in sub_claims.iter().enumerate() {
            row_defs += &format!("def row{k} : Tree := {}\n", c.tree.data());
        }
        let any = if self.exact { "" } else { ORDERED };
        let params: String = sub_claims[..hd_idx]
            .iter()
            .enumerate()
            .map(|(k, c)| format!(" (h{k} : {})", c.flat))
            .collect();
        let vars_decl = sub_names.join(" ");
        self.divs += &format!(
            "namespace Div{i}
{row_defs}{}theorem holds{any} ({vars_decl} : K){params} : {t_flat} ≠ (0 : K) := by
    intro h{hd_idx}
{}end Div{i}
",
            part.data, part.script
        );
        let call_args = sub_names
            .into_iter()
            .chain(arg_paths)
            .collect::<Vec<_>>()
            .join(" ");
        let line = format!("    have n{i} : {t_flat} ≠ (0 : K) := Div{i}.holds {call_args}\n");
        Ok(Some(Nonzero::Refuted(line)))
    }

    /// The proof of a row, or of the equation of an inverse.
    pub fn path(&self, claim: usize) -> String {
        let rows = self.claims.len() - self.factors.len();
        let Some(i) = claim.checked_sub(rows) else {
            return hypothesis(claim, rows + self.premises().count());
        };
        match self.factors.get(i).map(|f| &f.sign) {
            None => format!("h{claim}"),
            Some(Some(Nonzero::Sign(below, _))) => {
                format!("({} a{i})", if *below { "low" } else { "high" })
            }
            Some(Some(Nonzero::Refuted(_))) => format!("n{i}"),
            Some(None) => {
                let at = self.premises().take_while(|k| *k < i).count();
                hypothesis(rows + at, rows + self.premises().count())
            }
        }
    }

    /// The factors that are not zero by assumption.
    fn premises(&self) -> impl Iterator<Item = usize> + '_ {
        let all = self.factors.iter().enumerate();
        all.filter(|f| f.1.sign.is_none()).map(|f| f.0)
    }

    /// The claims that a proof may use, or those that it has to show.
    pub(super) fn listed(&self, given: bool) -> Vec<&str> {
        let rows = self.claims.len() - self.factors.len();
        let all = self.claims.iter().enumerate().filter(|(k, _)| {
            let open = k.checked_sub(rows).map(|i| self.factors[i].sign.is_none());
            open.unwrap_or(true) == given
        });
        all.map(|c| c.1.text.as_str()).collect()
    }

    /// The equation that writes a quotient as a product.
    fn rule(&self, k: usize) -> Result<String> {
        let d = &self.quotients[k];
        let (by, top) = (self.undo(&d.by, &d.inverse)?, d.top.flat(&self.names)?);
        Ok(format!("inverse {by} {top}"))
    }

    /// The proof that the product of a divisor and its inverse is one.
    fn undo(&self, by: &Tree, inverse: &Tree) -> Result<String> {
        Ok(match (by, inverse) {
            (_, Tree::Unknown(i)) => format!("h{}", self.claims.len() + i - self.count),
            (Tree::Both(_, a, b), Tree::Both(_, u, v)) => {
                format!("(inverses {} {})", self.undo(a, u)?, self.undo(b, v)?)
            }
            (Tree::Power(a, k), Tree::Power(u, _)) => format!("(powered {} {k})", self.undo(a, u)?),
            _ => {
                // Two numbers.
                let all = Tree::both('*', inverse, by);
                let text = all.flat(&self.names)?;
                let all = Tree::both('-', &all, &Tree::Number(crate::Int::one()));
                let size = (&measure(&all, &[]).0.into(), 0);
                let shown = Known::default().show(&all.data(), size, &[], &[], true)?;
                format!("(show {text} = (1 : K) by have g := eq {shown}; exact g)")
            }
        })
    }

    /// Show that no divisor is zero, name the inverses, and write each quotient
    /// here and in the goal as a product.
    pub fn opening(&self, places: &str) -> Result<String> {
        let (mut out, mut done) = (String::new(), 0);
        let given = self.claims.len();
        for (k, d) in self.quotients.iter().enumerate() {
            for i in done..d.factors {
                let (h, path) = (given + i, self.path(given - self.factors.len() + i));
                match &self.factors[i].sign {
                    Some(Nonzero::Sign(_, lines) | Nonzero::Refuted(lines)) => out += lines,
                    None => {}
                }
                out += &format!("    obtain ⟨u{i}, h{h}⟩ := undone {path}\n");
            }
            done = d.factors;
            out += &format!("    {REWRITE} [{}] at {places} ⊢\n", self.rule(k)?);
        }
        Ok(out)
    }

    /// Show the claims that are not premises.
    pub fn shown(&self) -> String {
        let rows = self.claims.len() - self.factors.len();
        let all = (0..self.factors.len()).filter(|i| self.factors[*i].sign.is_some());
        let all: Vec<_> = all.map(|i| self.path(rows + i)).collect();
        if all.is_empty() {
            return String::new();
        }
        format!("    refine ⟨{}, ?_⟩\n", all.join(", "))
    }

    /// The example once its values and proofs are there. The quotients of the
    /// question come from the products that were computed.
    pub(super) fn closing(&self, point: &[String]) -> Result<String> {
        let (mut all, count) = (point.to_vec(), self.inverses.len());
        if self.whole.is_empty() {
            all.push("g".into());
        } else {
            // That unknowns are whole numbers follows after the inverses.
            all.extend((0..count).map(|i| format!("g{}.1", ".2".repeat(i))));
            let one = vec!["by decide"; self.whole.len()].join(", ");
            let several = self.whole.len() > 1;
            all.push(if several { format!("⟨{one}⟩") } else { one });
            all.push(format!("g{}", ".2".repeat(count)));
        }
        let all = all.join(", ");
        if self.quotients.is_empty() {
            return Ok(format!("    exact ⟨{all}⟩\n"));
        }
        let mut says = vec![];
        for (i, f) in self.factors.iter().enumerate() {
            let u = &self.names[self.count + i];
            says.push(format!("({u} * {}) = (1 : K)", f.tree.flat(&self.names)?));
        }
        says.extend(self.integral().map(|x| format!("({x})")));
        says.extend(self.claims.iter().map(|c| c.flat.clone()));
        let names = &self.numbers.names;
        let (target, best) = (self.target.flat(names)?, self.best.text(names)?);
        says.push(format!("{target} = {best}"));
        let given = self.claims.len();
        let hs = (0..count).map(|i| format!("h{}", given + i));
        let mut out = format!(
            "    obtain ⟨{}, f⟩ : ∃ {} : K, {} :=
      ⟨{}⟩
    refine ⟨{}, ?_⟩\n",
            Vec::from_iter(self.names.iter().cloned().chain(hs)).join(", "),
            self.names.join(" "),
            says.join(" ∧ "),
            all,
            self.names[..self.count].join(", "),
        );
        for k in 0..self.quotients.len() {
            out += &format!("    {REWRITE} [{}]\n", self.rule(k)?);
        }
        Ok(out + "    exact f\n")
    }
}

const REWRITE: &str = "set_option simprocs false in simp only";
