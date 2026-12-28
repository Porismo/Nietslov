//! What a proof by pieces says about the rows as the question states them.
//! Each piece times something positive is a sum of squares, times signs and
//! rows, plus multiples of equations. Only an export needs this.
use super::{
    add, combine, constant, degree,
    pieces::{along, apart, at, divide, factors, product, quadratic, read, Fraction, Line},
    support, times, Poly, Surd, System,
};
use crate::Result;
use std::collections::BTreeMap;

/// Something that is not negative. Rows are the inequalities.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::goal) enum Above {
    Unknown(usize),
    Row(usize),
}

/// A polynomial as such a sum.
#[derive(Clone, Default)]
pub(in crate::goal) struct Sum {
    pub poly: Poly,
    /// Positive multiples of these factors times a square.
    pub squares: Vec<(Surd, Vec<Above>, Poly)>,
    /// Multiples of equations.
    pub zeros: BTreeMap<usize, Poly>,
}

/// A piece times these powers.
pub(in crate::goal) struct Shown {
    pub by: Vec<(Poly, u32)>,
    pub sum: Sum,
}

/// The objective less its value is `linear` plus the pieces.
pub(in crate::goal) struct Parts {
    /// The number under the square root that all numbers share, or zero.
    pub root: u64,
    pub given: usize,
    /// The sums behind the unknowns after those of the question.
    pub names: Vec<Poly>,
    /// Which unknowns are positive.
    pub positive: Vec<bool>,
    /// Which of the equations sets a sum of unknowns to one.
    pub scale: Option<usize>,
    pub equal: Vec<Poly>,
    pub least: Vec<Poly>,
    pub linear: Sum,
    /// A piece without a proof of its own is a sum of squares.
    pub pieces: Vec<(Poly, Option<Shown>)>,
}

/// More factors than this have no use here.
const MOST: usize = 24;

impl Sum {
    fn zero(&mut self, i: usize, by: Poly) {
        let own = self.zeros.entry(i).or_default();
        combine(own, &by, &Surd::one());
        if own.is_empty() {
            self.zeros.remove(&i);
        }
    }

    fn plus(&mut self, other: Self, by: &Surd) {
        combine(&mut self.poly, &other.poly, by);
        let squares = other.squares.into_iter();
        self.squares.extend(squares.map(|(c, r, p)| (c * by, r, p)));
        for (i, m) in other.zeros {
            let mut own = Poly::new();
            combine(&mut own, &m, by);
            self.zero(i, own);
        }
    }

    fn scaled(self, by: &Surd) -> Self {
        let mut out = Self::default();
        out.plus(self, by);
        out
    }

    fn square(root: Poly, left: &mut usize) -> Result<Self> {
        Ok(Self {
            poly: times(&root, &root, left)?,
            squares: vec![(Surd::one(), vec![], root)],
            zeros: BTreeMap::new(),
        })
    }

    fn sign(v: usize) -> Self {
        Self {
            poly: Poly::from([(vec![(v, 1)], Surd::one())]),
            squares: vec![(Surd::one(), vec![Above::Unknown(v)], constant(Surd::one()))],
            zeros: BTreeMap::new(),
        }
    }
}

/// The rows of a piece, each as the sum that it is.
#[derive(Clone)]
struct Piece {
    poly: Poly,
    equal: Vec<Sum>,
    least: Vec<Sum>,
}

struct Prover<'a> {
    s: &'a System,
    equal: Vec<Poly>,
    least: Vec<Poly>,
}

impl System {
    /// The rows as the question states them, and what each one is by now.
    fn origins(&self) -> (Vec<Poly>, Vec<Sum>) {
        let mut rows: Vec<Poly> = self.equal.iter().chain(&self.least).cloned().collect();
        let count = self.equal.len();
        let own = |(j, p): (usize, &Poly)| {
            let mut sum = Sum {
                poly: p.clone(),
                ..Sum::default()
            };
            match j.checked_sub(count) {
                None => sum.zero(j, constant(Surd::one())),
                Some(k) => {
                    let rows = vec![Above::Row(k)];
                    let one = Surd::one();
                    sum.squares.push((one.clone(), rows, constant(one)));
                }
            }
            sum
        };
        let mut now: Vec<Sum> = rows.iter().enumerate().map(own).collect();
        for (j, by, i) in &self.taken {
            for (k, m) in now[*i].zeros.clone() {
                let mut less = Poly::new();
                combine(&mut less, &m, &-by);
                now[*j].zero(k, less);
            }
        }
        for (j, by, i) in self.taken.iter().rev() {
            let own = rows[*i].clone();
            combine(&mut rows[*j], &own, by);
        }
        (rows, now)
    }

    /// The same proof as `proves` checks, in terms of the rows of the
    /// question. None if some piece has no such sum here.
    pub(super) fn explained(
        self,
        value: &Surd,
        weights: &[(usize, Surd)],
        left: &mut usize,
    ) -> Result<Option<Parts>> {
        let (mut rows, now) = self.origins();
        let count = self.equal.len();
        let (mut linear, mut shares) = (Sum::default(), vec![]);
        for (i, w) in weights {
            match now.get(*i) {
                Some(own) => linear.plus(own.clone(), w),
                None => shares.push((*i - now.len(), w.clone())),
            }
        }
        let mut rest = self.objective.clone();
        add(&mut rest, vec![], -value);
        combine(&mut rest, &linear.poly, &-Surd::one());
        let parts = self.parts();
        let (spare, own) = apart(&parts, rest, &shares);
        if !spare.is_zero() {
            linear.plus(Sum::square(constant(Surd::one()), left)?, &spare);
        }
        let least = rows.split_off(count);
        let prover = Prover {
            s: &self,
            equal: rows,
            least,
        };
        let mut pieces = vec![];
        for (part, p) in own {
            if quadratic(&p, left)? {
                pieces.push((p, None));
                continue;
            }
            let inside = |own: &&Sum| {
                let v = support(&own.poly);
                !v.is_empty() && v.iter().all(|&v| parts[v] == part)
            };
            let (equal, least) = now.split_at(count);
            let piece = Piece {
                poly: p.clone(),
                equal: equal.iter().filter(inside).cloned().collect(),
                least: least.iter().filter(inside).cloned().collect(),
            };
            let Some(shown) = prover.shown(&piece, 0, left)? else {
                return Ok(None);
            };
            pieces.push((p, Some(shown)));
        }
        let Prover { equal, least, .. } = prover;
        let roots = weights.iter().map(|w| w.1.root()).chain([value.root()]);
        Ok(Some(Parts {
            root: roots.max().unwrap_or(0),
            given: self.given,
            positive: self.positive.clone(),
            scale: self.scale,
            names: self.names,
            equal,
            least,
            linear,
            pieces,
        }))
    }
}

impl Prover<'_> {
    fn value(&self, a: Above) -> Poly {
        match a {
            Above::Unknown(v) => Poly::from([(vec![(v, 1)], Surd::one())]),
            Above::Row(j) => self.least[j].clone(),
        }
    }

    fn product(&self, a: &Sum, b: &Sum, left: &mut usize) -> Result<Sum> {
        let mut out = Sum {
            poly: times(&a.poly, &b.poly, left)?,
            ..Sum::default()
        };
        for (c, r, p) in &a.squares {
            for (d, s, q) in &b.squares {
                // A factor that occurs twice goes into the square.
                let mut all = [&r[..], s].concat();
                all.sort_unstable();
                let (mut rows, mut form) = (vec![], times(p, q, left)?);
                for x in all {
                    if rows.last() == Some(&x) {
                        rows.pop();
                        form = times(&form, &self.value(x), left)?;
                    } else {
                        rows.push(x);
                    }
                }
                out.squares.push((c * d, rows, form));
            }
        }
        for (i, m) in &a.zeros {
            out.zero(*i, times(m, &b.poly, left)?);
        }
        if !b.zeros.is_empty() {
            let mut own = a.poly.clone();
            for (i, m) in &a.zeros {
                combine(&mut own, &times(m, &self.equal[*i], left)?, &-Surd::one());
            }
            for (i, m) in &b.zeros {
                out.zero(*i, times(m, &own, left)?);
            }
        }
        Ok(out)
    }

    fn power(&self, a: &Sum, k: usize, left: &mut usize) -> Result<Sum> {
        let mut out = Sum::square(constant(Surd::one()), left)?;
        for _ in 0..k {
            out = self.product(&out, a, left)?;
        }
        Ok(out)
    }

    /// A polynomial whose terms are all positive.
    fn positive(&self, p: &Poly) -> Sum {
        let term = |(m, c): (&Vec<(usize, u32)>, &Surd)| {
            let odd = m.iter().filter(|x| x.1 % 2 == 1);
            let half = m.iter().filter(|x| x.1 > 1).map(|&(v, k)| (v, k / 2));
            let root = Poly::from([(half.collect(), Surd::one())]);
            let rows = odd.map(|x| Above::Unknown(x.0)).collect();
            (c.clone(), rows, root)
        };
        Sum {
            poly: p.clone(),
            squares: p.iter().map(term).collect(),
            zeros: BTreeMap::new(),
        }
    }

    fn shown(&self, piece: &Piece, depth: usize, left: &mut usize) -> Result<Option<Shown>> {
        super::spend(left, piece.poly.len() + 1)?;
        let vars = support(&piece.poly);
        if vars.is_empty() {
            let c = piece.poly.values().next().cloned();
            let c = c.unwrap_or_else(Surd::zero);
            let own = Sum::square(constant(Surd::one()), left)?.scaled(&c);
            let sum = if c.is_zero() { Sum::default() } else { own };
            return Ok((!c.is_negative()).then_some(Shown { by: vec![], sum }));
        }
        if depth > 8 {
            return Ok(None);
        }
        // An equation that gives one unknown removes it.
        for (i, row) in piece.equal.iter().enumerate() {
            for v in support(&row.poly) {
                let Some(by) = Fraction::new(self.s, &row.poly, v) else {
                    continue;
                };
                if let Some(shown) = self.without(piece, (i, by), depth, left)? {
                    return Ok(Some(shown));
                }
            }
        }
        // An unknown of degree one with only a sign: check both ends.
        for &v in &vars {
            let c = along(&piece.poly, v);
            let mut rows = piece.equal.iter().chain(&piece.least);
            let free = rows.all(|r| !support(&r.poly).contains(&v));
            if c.len() != 2 || !free || !self.s.nonnegative[v] {
                continue;
            }
            let mut ends = vec![];
            for poly in c {
                let part = Piece {
                    poly,
                    ..piece.clone()
                };
                let Some(own) = self.shown(&part, depth + 1, left)? else {
                    return Ok(None);
                };
                ends.push(own);
            }
            let (b, a) = (ends.remove(1), ends.remove(0));
            let first = self.multiple(&a.sum, &b.by, left)?;
            let second = self.multiple(&b.sum, &a.by, left)?;
            let mut sum = self.product(&second, &Sum::sign(v), left)?;
            sum.plus(first, &Surd::one());
            let by = [a.by, b.by].concat();
            return Ok(Some(Shown { by, sum }));
        }
        match vars.len() {
            1 => self.line(vars.into_iter().next().unwrap_or(0), piece, left),
            _ => Ok(None),
        }
    }

    /// A sum times powers of positive polynomials.
    fn multiple(&self, a: &Sum, by: &[(Poly, u32)], left: &mut usize) -> Result<Sum> {
        let mut out = a.clone();
        for (p, k) in by {
            let own = self.power(&self.positive(p), *k as usize, left)?;
            out = self.product(&out, &own, left)?;
        }
        Ok(out)
    }

    /// The proof for a piece without the unknown that this equation gives.
    fn without(
        &self,
        piece: &Piece,
        (i, mut by): (usize, Fraction),
        depth: usize,
        left: &mut usize,
    ) -> Result<Option<Shown>> {
        // The divisor times the unknown less the numerator is `turn` rows.
        let mut turn = if by.plus { Surd::one() } else { -Surd::one() };
        if degree(&by.den) == 0 {
            let c = by.den.values().next().cloned().unwrap_or_else(Surd::one);
            let part = &Surd::one() / &c;
            turn = turn * &part;
            for p in [&mut by.num, &mut by.den] {
                p.values_mut().for_each(|x| *x = &*x * &part);
            }
        }
        let row = &piece.equal[i];
        let den = self.positive(&by.den);
        // A power of the divisor times p is what is put there, plus this
        // multiple of the row.
        let taken = |p: &Poly, left: &mut usize| -> Result<Poly> {
            let parts = along(p, by.unknown);
            let (top, x) = (
                parts.len().saturating_sub(1),
                self.value(Above::Unknown(by.unknown)),
            );
            let w = times(&by.den, &x, left)?;
            let mut out = Poly::new();
            for (k, part) in parts.iter().enumerate() {
                let mut own = part.clone();
                for _ in k..top {
                    own = times(&own, &by.den, left)?;
                }
                for a in 0..k {
                    let mut t = own.clone();
                    for b in 1..k {
                        t = times(&t, if b <= a { &w } else { &by.num }, left)?;
                    }
                    combine(&mut out, &t, &turn);
                }
            }
            Ok(out)
        };
        let put = |r: &Sum, left: &mut usize| -> Result<Sum> {
            let (top, poly) = by.put(&r.poly, left)?;
            let mut out = self.product(&self.power(&den, top, left)?, r, left)?;
            let less = taken(&r.poly, left)?;
            for (j, m) in &row.zeros {
                let mut own = Poly::new();
                combine(&mut own, &times(&less, m, left)?, &-Surd::one());
                out.zero(*j, own);
            }
            out.poly = poly;
            Ok(out)
        };
        let (top, poly) = by.put(&piece.poly, left)?;
        let mut next = Piece {
            poly,
            equal: vec![],
            least: vec![],
        };
        for (j, r) in piece.equal.iter().enumerate() {
            if j != i {
                next.equal.push(put(r, left)?);
            }
        }
        for r in &piece.least {
            next.least.push(put(r, left)?);
        }
        // Its own sign is a condition on the others.
        if self.s.nonnegative[by.unknown] {
            next.least.push(put(&Sum::sign(by.unknown), left)?);
        }
        let Some(mut shown) = self.shown(&next, depth + 1, left)? else {
            return Ok(None);
        };
        let mut less = taken(&piece.poly, left)?;
        for (p, k) in &shown.by {
            for _ in 0..*k {
                less = times(&less, p, left)?;
            }
        }
        let more = times(&less, &row.poly, left)?;
        combine(&mut shown.sum.poly, &more, &Surd::one());
        for (j, m) in &row.zeros {
            shown.sum.zero(*j, times(&less, m, left)?);
        }
        if top > 0 && degree(&by.den) > 0 {
            shown.by.push((by.den, top as u32));
        }
        Ok(Some(shown))
    }

    /// A polynomial in one unknown on the interval that the rows leave. After
    /// its multiple roots, which are squares, and its roots at the ends it is
    /// positive. So it has only positive terms in high enough powers of the
    /// distances from the ends.
    fn line(&self, v: usize, piece: &Piece, left: &mut usize) -> Result<Option<Shown>> {
        let (zero, one) = (Surd::zero(), Surd::one());
        let mut low = self.s.nonnegative[v].then(|| (zero.clone(), Sum::sign(v)));
        let mut high: Option<(Surd, Sum)> = None;
        for r in &piece.least {
            if support(&r.poly).into_iter().ne([v]) || degree(&r.poly) != 1 {
                continue;
            }
            let own = read(&r.poly, v);
            let end = -&own[0] / &own[1];
            if own[1].is_positive() {
                if low.as_ref().is_none_or(|l| l.0 < end) {
                    low = Some((end, r.clone().scaled(&(&one / &own[1]))));
                }
            } else if high.as_ref().is_none_or(|h| h.0 > end) {
                high = Some((end, r.clone().scaled(&-(&one / &own[1]))));
            }
        }
        let mut p = read(&piece.poly, v);
        super::spend(left, p.len().pow(3) * 8 + 1)?;
        if low
            .as_ref()
            .zip(high.as_ref())
            .is_some_and(|(l, h)| l.0 >= h.0)
        {
            return Ok(None);
        }
        // Roots at the ends, and squares.
        let mut ends = [0, 0];
        for (at_end, (end, upper)) in ends.iter_mut().zip([(&low, false), (&high, true)]) {
            let Some((e, _)) = end else { continue };
            while p.len() > 1 && at(&p, e).is_zero() {
                p = divide(&p, &vec![-e, one.clone()]).0;
                if upper {
                    p.iter_mut().for_each(|x| *x = -&*x);
                }
                *at_end += 1;
            }
        }
        let (mut root, mut rest) = (vec![one.clone()], vec![one.clone()]);
        for (k, f) in factors(p).iter().enumerate() {
            for _ in 0..k.div_ceil(2) {
                root = product(&root, f);
            }
            if k % 2 == 0 {
                rest = product(&rest, f);
            }
        }
        let Some((rest, more)) = spread(&rest, &low, &high) else {
            return match ends {
                [0, 0] => whole(v, &root, &rest, left),
                _ => Ok(None),
            };
        };
        let count = rest.len() - 1;
        let unit = Sum::square(constant(one.clone()), left)?;
        let end = |e: &Option<(Surd, Sum)>| e.as_ref().map_or(unit.clone(), |e| e.1.clone());
        let (first, second) = (end(&low), end(&high));
        let mut sum = Sum::default();
        for (k, c) in rest.iter().enumerate().filter(|x| !x.1.is_zero()) {
            // Without two ends the powers count from the only one.
            let (a, b) = match (&low, &high) {
                (Some(_), Some(_)) => (k, count - k),
                (None, Some(_)) => (0, k),
                _ => (k, 0),
            };
            let one = self.power(&first, a + ends[0], left)?;
            let two = self.power(&second, b + ends[1], left)?;
            sum.plus(self.product(&one, &two, left)?, c);
        }
        let sum = self.product(&sum, &Sum::square(along_one(&root, v), left)?, left)?;
        let mut by = vec![];
        if more > 0 {
            // One more than the distance from the only end.
            let end = if low.is_some() { first } else { second };
            let mut p = end.poly;
            add(&mut p, vec![], one);
            by.push((p, more as u32));
        }
        Ok(Some(Shown { by, sum }))
    }
}

/// The same for all numbers, where only squares can do it.
fn whole(v: usize, root: &Line, rest: &Line, left: &mut usize) -> Result<Option<Shown>> {
    let [c, b, a] = &rest[..] else {
        return Ok(None);
    };
    // a (x + half)^2 and what is left.
    let half = b / &(a * &Surd::int(2));
    let spare = c - &(&(&half * &half) * a);
    if !a.is_positive() || spare.is_negative() {
        return Ok(None);
    }
    let one = product(root, &vec![half, Surd::one()]);
    let mut sum = Sum::square(along_one(&one, v), left)?.scaled(a);
    if !spare.is_zero() {
        sum.plus(Sum::square(along_one(root, v), left)?, &spare);
    }
    Ok(Some(Shown { by: vec![], sum }))
}

/// A polynomial in one unknown from its coefficients.
fn along_one(p: &Line, v: usize) -> Poly {
    let terms = p.iter().enumerate().filter(|x| !x.1.is_zero());
    let power = |k| if k == 0 { vec![] } else { vec![(v, k as u32)] };
    terms.map(|(k, c)| (power(k), c.clone())).collect()
}

/// Coefficients without a sign change for a positive polynomial: with two
/// ends in the products of powers of both distances, all of one degree, and
/// with one end in the powers of the distance, after this many factors of one
/// more than it.
fn spread(
    p: &Line,
    low: &Option<(Surd, Sum)>,
    high: &Option<(Surd, Sum)>,
) -> Option<(Line, usize)> {
    let (from, sign) = match (low, high) {
        (Some(l), _) => (&l.0, Surd::one()),
        (None, Some(h)) => (&h.0, -Surd::one()),
        _ => return (p.len() == 1 && !p[0].is_negative()).then(|| (p.clone(), 0)),
    };
    // The powers of the distance from the end.
    let mut own: Line = vec![];
    for c in p.iter().rev() {
        own = product(&own, &vec![from.clone(), sign.clone()]);
        own[0] += c;
    }
    let width = low.as_ref().zip(high.as_ref()).map(|(l, h)| &h.0 - &l.0);
    // One is the sum of both distances over their width.
    let step = match &width {
        Some(w) => vec![&Surd::one() / w, &Surd::one() / w],
        None => vec![Surd::one(), Surd::one()],
    };
    if width.is_some() {
        let mut out: Line = vec![];
        for (k, c) in own.iter().enumerate() {
            let mut t = vec![Surd::zero(); k];
            t.push(c.clone());
            for _ in k + 1..own.len() {
                t = product(&t, &step);
            }
            out.resize(own.len(), Surd::zero());
            out.iter_mut().zip(t).for_each(|(x, y)| *x += y);
        }
        own = out;
    }
    for more in 0..=MOST {
        if !own.iter().any(Surd::is_negative) {
            return Some((own, if width.is_some() { 0 } else { more }));
        }
        own = product(&own, &step);
    }
    None
}
