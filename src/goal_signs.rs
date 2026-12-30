//! The signs that a question forces on its values directly. A divisor counts
//! only if it is nowhere zero, even where it would cancel.
use super::{cheapest, Domain, Graph, Id, Node};
use crate::{
    goal::squares::{Ring, Statement, Terms},
    Rational as Q, Result,
};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Which signs a value may have.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Sign {
    below: bool,
    zero: bool,
    above: bool,
}

const ANY: Sign = Sign {
    below: true,
    zero: true,
    above: true,
};

impl Sign {
    fn of(q: &Q) -> Self {
        Self {
            below: q.is_negative(),
            zero: q.is_zero(),
            above: q.is_positive(),
        }
    }
    /// At least zero, or more than zero.
    fn least(strict: bool) -> Self {
        Self {
            below: false,
            zero: !strict,
            above: true,
        }
    }
    fn negative(self) -> Self {
        Self {
            below: self.above,
            above: self.below,
            ..self
        }
    }
    fn both(self, o: Self) -> Self {
        Self {
            below: self.below && o.below,
            zero: self.zero && o.zero,
            above: self.above && o.above,
        }
    }
    fn plus(self, o: Self) -> Self {
        Self {
            below: self.below || o.below,
            zero: self.zero && o.zero || self.above && o.below || self.below && o.above,
            above: self.above || o.above,
        }
    }
    fn times(self, o: Self) -> Self {
        Self {
            below: self.below && o.above || self.above && o.below,
            zero: self.zero || o.zero,
            above: self.above && o.above || self.below && o.below,
        }
    }
    fn power(self, k: u32) -> Self {
        match k {
            0 => Self::of(&Q::one()),
            k if k % 2 == 1 => self,
            _ => self.times(self).both(Self::least(false)),
        }
    }
    /// The larger of two values.
    fn larger(self, o: Self) -> Self {
        Self {
            below: self.below && o.below,
            zero: self.zero && (o.zero || o.below) || o.zero && self.below,
            above: self.above || o.above,
        }
    }
}

/// Rows by their polynomial without its constant, scaled to start with one.
/// Each holds the factor, the constant and the sign of the row.
type Rows<P> = BTreeMap<P, Vec<(Q, Q, Sign)>>;

fn rows<P: Ring>(s: &Statement<P>) -> Rows<P> {
    let zero = Sign::of(&Q::zero());
    let apart = Sign { zero: false, ..ANY };
    let least = s
        .least
        .iter()
        .zip(&s.strict)
        .map(|(p, strict)| (p, Sign::least(*strict)));
    let all = least
        .chain(s.equal.iter().map(|p| (p, zero)))
        .chain(s.apart.iter().map(|p| (p, apart)));
    let mut out = Rows::new();
    for (p, sign) in all {
        if let Some((key, by, more)) = p.shape() {
            out.entry(key).or_default().push((by, more, sign));
        }
    }
    out
}

/// The constant and the coefficients of a linear value in the first n unknowns.
fn line(p: &impl Terms, n: usize) -> Option<BTreeMap<usize, Q>> {
    let one = |(m, c): (_, &Q)| match Vec::from_iter(m)[..] {
        [] => Some((0, c.clone())),
        [(i, 1)] if i < n => Some((i + 1, c.clone())),
        _ => None,
    };
    p.terms().map(one).collect()
}

/// Whether linear rows keep a linear value on one side of zero: a multiple of
/// it is a sum of multiples of rows, of which one is more than zero. Rows about
/// a quotient do not count, they need its divisor first.
fn aside<P: Ring>(p: &P, s: &Statement<P>, n: usize, left: &mut usize) -> Result<bool> {
    let Some(p) = line(p, n) else {
        return Ok(false);
    };
    let turned = |p: &BTreeMap<usize, Q>| p.iter().map(|(k, c)| (*k, -c)).collect();
    let mut parts = vec![(BTreeMap::from([(0, Q::one())]), true)];
    for (q, strict) in s.least.iter().zip(&s.strict) {
        parts.extend(line(q, n).map(|q| (q, *strict)));
    }
    for q in s.equal.iter().filter_map(|q| line(q, n)) {
        parts.extend([(turned(&q), false), (q, false)]);
    }
    let keys: BTreeSet<usize> = parts.iter().flat_map(|x| x.0.keys().copied()).collect();
    if p.keys().any(|k| !keys.contains(k)) {
        return Ok(false);
    }
    for side in [turned(&p), p] {
        let at = |m: &BTreeMap<usize, Q>, k: usize| m.get(&k).cloned().unwrap_or_else(Q::zero);
        let row = |k: &usize| {
            let all = parts.iter().map(|x| &x.0).chain([&side]);
            all.map(|m| at(m, *k)).chain([Q::zero()]).collect()
        };
        let mut rows: Vec<Vec<Q>> = keys.iter().map(row).collect();
        let more = parts.iter().map(|x| Q::from_integer(u8::from(x.1).into()));
        rows.push(more.chain([Q::zero(), Q::one()]).collect());
        if cheapest(rows, vec![Q::zero(); parts.len() + 2], left)?.is_some() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether linear rows force a linear polynomial to be nonnegative.
fn nonneg_aside<P: Ring>(p: &P, s: &Statement<P>, n: usize, left: &mut usize) -> Result<bool> {
    let Some(p) = line(p, n) else {
        return Ok(false);
    };
    let turned = |p: &BTreeMap<usize, Q>| p.iter().map(|(k, c)| (*k, -c)).collect();
    let mut parts = vec![BTreeMap::from([(0, Q::one())])];
    for q in &s.least {
        parts.extend(line(q, n));
    }
    for q in s.equal.iter().filter_map(|q| line(q, n)) {
        parts.extend([turned(&q), q]);
    }
    let keys: BTreeSet<usize> = parts.iter().flat_map(|x| x.keys().copied()).collect();
    if p.keys().any(|k| !keys.contains(k)) {
        return Ok(false);
    }
    let at = |m: &BTreeMap<usize, Q>, k: usize| m.get(&k).cloned().unwrap_or_else(Q::zero);
    let rows: Vec<Vec<Q>> = keys
        .iter()
        .map(|k| {
            parts
                .iter()
                .map(|m| at(m, *k))
                .chain([at(&p, *k)])
                .collect()
        })
        .collect();
    Ok(cheapest(rows, vec![Q::zero(); parts.len() + 1], left)?.is_some())
}

impl Graph {
    /// Whether `id` (with polynomial `p`) is provably nonnegative on the allowed domain.
    pub(super) fn nonnegative<P: Ring + Terms>(
        &self,
        id: Id,
        p: &P,
        values: &[Option<P>],
        s: &Statement<P>,
        left: &mut usize,
    ) -> Result<bool> {
        if crate::goal::squares::rows::nonnegative(p, false) {
            return Ok(true);
        }
        let rows = rows(s);
        let mut known = HashMap::new();
        if !self.sign(id, values, &rows, &mut known).below {
            return Ok(true);
        }
        nonneg_aside(p, s, s.names.len(), left)
    }

    /// The factors of these values that may be zero. None if one of them needs
    /// a quotient itself. `values` holds the polynomials of all parts.
    pub(super) fn uncertain<P: Ring>(
        &self,
        ids: &[Id],
        values: &[Option<P>],
        s: &Statement<P>,
        left: &mut usize,
    ) -> Result<Option<Vec<P>>> {
        let rows = rows(s);
        let mut known = HashMap::new();
        let mut open = ids.to_vec();
        let mut out: Vec<P> = vec![];
        let count = self.domains.len();
        while let Some(i) = open.pop() {
            if !self.sign(i, values, &rows, &mut known).zero {
                continue;
            }
            match &self.nodes[i] {
                Node::Binary('*', a, b) => open.extend([*a, *b]),
                Node::Power(a, _) => open.push(*a),
                _ => {
                    let plain = |p: &&P| p.terms().all(|(m, _)| m.into_iter().all(|x| x.0 < count));
                    let Some(p) = values[i].as_ref().filter(plain) else {
                        return Ok(None);
                    };
                    if !aside(p, s, count, left)? && !out.contains(p) {
                        out.push(p.clone());
                    }
                }
            }
        }
        Ok(Some(out))
    }

    fn sign<P: Ring>(
        &self,
        id: Id,
        values: &[Option<P>],
        rows: &Rows<P>,
        known: &mut HashMap<Id, Sign>,
    ) -> Sign {
        if let Some(s) = known.get(&id) {
            return *s;
        }
        let mut of = |i: Id| self.sign(i, values, rows, known);
        let mut out = match &self.nodes[id] {
            Node::Var(i) => match self.domains[*i] {
                Domain::Positive => Sign::least(true),
                Domain::Nonnegative => Sign::least(false),
                _ => ANY,
            },
            Node::Num(n) => Sign::of(&Q::from_integer((*n).into())),
            Node::Power(a, k) => of(*a).power(*k),
            Node::Binary(op, a, b) => {
                let (a, b) = (of(*a), of(*b));
                match op {
                    '+' => a.plus(b),
                    '-' => a.plus(b.negative()),
                    // A quotient has the sign of the product.
                    '*' | '/' => a.times(b),
                    '>' => a.larger(b),
                    '<' => a.negative().larger(b.negative()).negative(),
                    _ => ANY,
                }
            }
            Node::Det(_) => ANY,
            Node::Call(name, _) if name == "sqrt" => Sign::least(false),
            Node::Call(name, _) if name == "exp" => Sign::least(true),
            Node::Call(..) => ANY,
        };
        // Compare with rows that differ by a factor and a constant.
        if let Some((key, by, more)) = values.get(id).and_then(Option::as_ref).and_then(P::shape) {
            for (c, k, sign) in rows.get(&key).into_iter().flatten() {
                let factor = &by / c;
                let rest = &more - &factor * k;
                out = out.both(sign.times(Sign::of(&factor)).plus(Sign::of(&rest)));
            }
        }
        known.insert(id, out);
        out
    }
}

#[cfg(test)]
mod tests {
    use crate::goal::squares;

    #[test]
    fn a_divisor_must_be_nowhere_zero() {
        for (rows, target, yes) in [
            ("real x", "1/x", false),
            ("real x; x!=0", "1/x^2", true),
            ("positive x", "x+3/x", true),
            ("nonnegative x", "x+3/x", false),
            ("nonnegative x", "x+3/(x+1)", true),
            ("real x", "(x^2-1)*(x+3)/(x-1)", false),
            ("real x; x>2", "1/(x-1)", true),
            ("real x; x>=1", "1/(x-1)", false),
            ("real x; 3-2*x>0", "1/(6*x-10)", true),
            ("real x,y", "1/((x-y)^2+1)", true),
            ("real x,y; (x-y)^2>0", "1/((y-x)^2*5)", true),
            ("real x,y; (x-y)^2>=0", "1/(x-y)^2", false),
            ("positive x,y", "x/(x+y)+y/(x*y)", true),
            ("positive x,y", "x/(x-y)", false),
            ("real x; x=3", "1/(x-3)", false),
            ("real x; x=3", "1/(x-4)", true),
            ("positive a,b,c; a+b+c=1", "a/(1-a)", true),
            ("positive a,b,c; a+b+c=1", "a/((1-a)*(b-1)^2)", true),
            ("nonnegative a,b; a+b=1", "a/(1-a)", false),
            ("nonnegative a,b; a+b=1", "a/(2-a)", true),
            ("real x,y; x+y=3; x-y=1", "1/(x-2)", false),
            ("real x,y; x+y=3; x-y=1", "1/(x-3)", true),
            ("real x,y; x>=y+1; y>=2", "1/(x-2)", true),
            ("real x,y; x>=y+1; y>=2", "1/(x-3)", false),
            // The conditions need the quotient themselves.
            ("real x; 1/x+x>=1; 1/x<=0", "x", false),
        ] {
            let q = format!("Model {rows}; minimum {target}");
            let p = crate::goal::input::algebra(&q).unwrap();
            let Some(crate::goal::input::Space::Factored(g)) = &p.space else {
                panic!("{q}")
            };
            let s = g.statement::<squares::Poly>(&p, &mut 1_000_000).unwrap();
            assert_eq!(s.is_some(), yes, "{q}");
        }
    }
}
