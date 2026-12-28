//! The sign of a factor: a power of an unknown times a factor is at least a sum
//! that is not negative, and one of the two has a sign. The other one has it as
//! well.
use super::{
    quotients::{minus, Signs},
    ratio, refused, tree, Kind, Known, Monomial, Poly, Step, Writer, BAD,
};
use crate::{goal::input::Tree, Rational as Q, Result};
use num_traits::One;

impl Writer {
    /// What the rows say about signs, and lines for those of the unknowns.
    fn signs(&self, left: &mut usize) -> Result<(Signs, String)> {
        let all = self.known()?;
        let known = Known {
            names: all.names,
            zero: all.zero.into_iter().filter(Option::is_some).collect(),
            ..Known::default()
        };
        let mut out = Signs {
            known,
            above: vec![],
            plain: (0..self.names.len()).map(Poly::unknown).collect(),
        };
        for (i, row) in all.least.into_iter().enumerate().filter(|r| r.1.is_some()) {
            let claim = self.least.get(i).and_then(|f| Some(f.as_ref()?.0));
            let claim = claim.filter(|c| self.claims[*c].kind == Kind::Least(true));
            let proof = claim.map(|c| format!("(rise {})", self.path(c)));
            out.known.least.push(row);
            out.above.push(proof);
        }
        let (k, mut lines) = (self.claims.len(), String::new());
        for (v, sign) in self.stage.s.signs().into_iter().enumerate() {
            let row = out.position(&Poly::unknown(v));
            let Some((below, true)) = sign.filter(|_| row.is_none_or(|i| out.above[i].is_none()))
            else {
                continue;
            };
            let x = Tree::Unknown(v);
            let x = if below { minus(&x) } else { x };
            if let Some(proof) = out.prove(&x, &Poly::default(), true, left)? {
                let (name, text) = (format!("c{k}_{v}"), x.text(&self.texts())?);
                lines += &format!("    have {name} : (0 : K) < {text} := {proof}\n");
                out.unknown(v, below, name, left)?;
            }
        }
        Ok((out, lines))
    }

    /// A new row that says what sign the unknown or the factor has.
    pub(super) fn sign(
        &mut self,
        step: &Step,
        (equation, row, unknown): (bool, usize, &str),
        left: &mut usize,
    ) -> Result<()> {
        let i = self.index(unknown)?;
        let s = &self.stage.s;
        let rows = if equation { &s.equal } else { &s.least };
        let p = rows.get(row).ok_or(BAD)?.clone();
        let (signs, lines) = self.signs(left)?;
        self.stage.apply(step.clone(), left)?;
        let s = &self.stage.s;
        let (open, strict) = s.least.last().zip(s.strict.last()).ok_or(BAD)?;
        let (open, strict) = (open.clone(), *strict);
        let powers = p.0.keys().map(|m| m.get(i));
        let k = powers.filter(|k| *k > 0).min().ok_or(BAD)?;
        let power = Monomial::power(i, k);
        let (mut factor, mut rest) = (Poly::default(), Poly::default());
        for (m, c) in &p.0 {
            if m.get(i) == 0 {
                rest.add(*m, c.clone());
            } else {
                factor.add(m.over(power), c.clone());
            }
        }
        // The product is the other one times a power of this one.
        let (other, by, k) = match ratio(&open, &Poly::unknown(i)) {
            Some(by) => (factor, by, k),
            None => (
                Poly::term(power, Q::one()),
                ratio(&open, &factor).ok_or(BAD)?,
                1,
            ),
        };
        let own = tree(&open, 0);
        for by in [by.clone(), -by] {
            let first = tree(&other.scaled(&by), 0);
            let both = Tree::both('*', &first, &Tree::Power(own.clone().into(), k));
            let one = signs.prove(&first, &rest, !strict, left)?;
            let two = signs.prove(&both, &rest, strict, left)?;
            if let Some((one, two)) = one.zip(two) {
                let how = if strict { "factor_more" } else { "factor" };
                let shown = format!("{how} (k := {}) {one} {two}", k / 2);
                self.script += &lines;
                self.least.push(Some((self.claims.len(), Q::one())));
                return self.add(&open, Kind::Least(strict), &shown);
            }
        }
        Err(refused("a bound from the sign of a factor"))
    }
}
