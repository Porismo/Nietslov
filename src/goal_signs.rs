//! The signs that a question forces on its values directly. A divisor counts
//! only if it is nowhere zero, even where it would cancel.
use super::{Domain, Graph, Id, Node};
use crate::{
    goal::squares::{Ring, Statement},
    Rational as Q,
};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, HashMap};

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

impl Graph {
    /// Whether no value among these is ever zero. `values` holds their
    /// polynomials and those of all parts.
    pub(super) fn nowhere_zero<P: Ring>(
        &self,
        ids: &[Id],
        values: &[Option<P>],
        s: &Statement<P>,
    ) -> bool {
        let rows = rows(s);
        let mut known = HashMap::new();
        ids.iter()
            .all(|i| !self.sign(*i, values, &rows, &mut known).zero)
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
            Node::Det(_) | Node::Call(..) => ANY,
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
