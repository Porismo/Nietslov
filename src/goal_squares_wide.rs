//! Polynomials in any number of unknowns, and the points among the unknowns:
//! coordinates that matter only through dot products.
use super::{
    polynomial::{bounded, price, Ring, Term, Terms},
    spend, Statement,
};
use crate::{Rational as Q, Result};
use num_traits::{One, Pow, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(in crate::goal) struct Wide(pub BTreeMap<Term, Q>);

pub(super) fn join(a: &Term, b: &Term) -> Term {
    let mut out: BTreeMap<usize, u32> = a.iter().copied().collect();
    b.iter().for_each(|(i, k)| *out.entry(*i).or_default() += k);
    out.into_iter().collect()
}

impl Wide {
    pub fn add(&mut self, m: Term, c: Q) {
        let to = self.0.entry(m.clone()).or_insert_with(Q::zero);
        *to += c;
        if to.is_zero() {
            self.0.remove(&m);
        }
    }
    pub fn uses(&self) -> BTreeSet<usize> {
        self.0.keys().flatten().map(|x| x.0).collect()
    }
    /// The same polynomial with other unknowns.
    pub fn renamed(&self, to: impl Fn(usize) -> usize) -> Self {
        let mut out = Self::default();
        for (m, c) in &self.0 {
            let mut m: Term = m.iter().map(|&(i, k)| (to(i), k)).collect();
            m.sort_unstable();
            out.add(m, c.clone());
        }
        out
    }
    /// The same row up to a positive factor, or any factor for an equation.
    pub fn primitive(&self, equation: bool) -> Self {
        let Some(c) = self.0.values().next() else {
            return Self::default();
        };
        let c = if equation || *c > Q::zero() {
            c.recip()
        } else {
            -c.recip()
        };
        Self(self.0.iter().map(|(m, v)| (m.clone(), v * &c)).collect())
    }
}

impl Terms for Wide {
    fn terms(&self) -> impl Iterator<Item = (impl Iterator<Item = (usize, u32)>, &Q)> {
        self.0.iter().map(|(m, c)| (m.iter().copied(), c))
    }
}

impl Ring for Wide {
    const WIDTH: usize = 4096;
    fn unknown(i: usize) -> Self {
        Self([(vec![(i, 1)], Q::one())].into())
    }
    fn constant(q: Q) -> Self {
        let mut p = Self::default();
        p.add(vec![], q);
        p
    }
    fn combine(&mut self, o: &Self, c: &Q) {
        o.0.iter().for_each(|(m, v)| self.add(m.clone(), v * c));
    }
    fn product(&self, o: &Self, left: &mut usize) -> Result<Self> {
        spend(left, 4 * price(self.0.values(), o.0.values()))?;
        let mut p = Self::default();
        for (a, x) in &self.0 {
            o.0.iter().for_each(|(b, y)| p.add(join(a, b), x * y));
            bounded(p.0.len())?;
        }
        Ok(p)
    }
    fn rational(&self) -> Option<Q> {
        match self.0.len() {
            0 => Some(Q::zero()),
            1 => self.0.get(&vec![]).cloned(),
            _ => None,
        }
    }
    fn shape(&self) -> Option<(Self, Q, Q)> {
        let mut rest = self.clone();
        let more = rest.0.remove(&vec![]).unwrap_or_else(Q::zero);
        let by = rest.0.values().next()?.clone();
        rest.0.values_mut().for_each(|v| *v = &*v / &by);
        Some((rest, by, more))
    }
}

/// The unknowns that hold coordinate k of point i.
#[derive(Debug)]
pub(super) struct Points(pub Vec<Vec<usize>>);

/// The place of an unordered pair, with the pairs (i, i).
pub(super) fn pair(i: usize, j: usize) -> usize {
    let (i, j) = (i.min(j), i.max(j));
    j * (j + 1) / 2 + i
}

impl Statement<Wide> {
    pub(super) fn all(&self) -> impl Iterator<Item = &Wide> {
        let rows = self.equal.iter().chain(&self.least).chain(&self.apart);
        rows.chain([&self.objective])
    }

    /// The objective at a point of numbers. None if a row fails there.
    pub(super) fn at(&self, x: &[Q]) -> Option<Q> {
        let term = |(m, c): (&Term, &Q)| m.iter().fold(c.clone(), |v, (i, k)| v * Pow::pow(&x[*i], *k));
        let value = |p: &Wide| p.0.iter().map(term).sum::<Q>();
        let least = |(p, strict): (&Wide, &bool)| {
            let v = value(p);
            v.is_positive() || !strict && v.is_zero()
        };
        let holds = self.equal.iter().all(|p| value(p).is_zero())
            && self.least.iter().zip(&self.strict).all(least)
            && self.apart.iter().all(|p| !value(p).is_zero());
        holds.then(|| value(&self.objective))
    }

    /// Unknowns whose sign some symmetry of the question changes.
    fn flips(&self, left: &mut usize) -> Result<Vec<bool>> {
        let words = self.names.len().div_ceil(64);
        let odd = |m: &Term| {
            let mut v = vec![0u64; words];
            m.iter()
                .filter(|x| x.1 % 2 == 1)
                .for_each(|x| v[x.0 / 64] |= 1 << (x.0 % 64));
            v
        };
        let mut rows: BTreeSet<Vec<u64>> = BTreeSet::new();
        for p in self.least.iter().chain([&self.objective]) {
            rows.extend(p.0.keys().map(odd));
        }
        // An equation may change sign as a whole.
        for p in self.equal.iter().chain(&self.apart) {
            if let Some(first) = p.0.keys().next().map(odd) {
                rows.extend(
                    p.0.keys()
                        .map(|m| odd(m).iter().zip(&first).map(|(a, b)| a ^ b).collect()),
                );
            }
        }
        let mut pivots: BTreeMap<usize, Vec<u64>> = BTreeMap::new();
        for mut r in rows {
            spend(left, words * (pivots.len() + 1))?;
            for (b, q) in &pivots {
                if r[b / 64] >> (b % 64) & 1 == 1 {
                    r.iter_mut().zip(q).for_each(|(x, y)| *x ^= y);
                }
            }
            let Some(w) = r.iter().position(|x| *x != 0) else {
                continue;
            };
            let b = 64 * w + r[w].trailing_zeros() as usize;
            for q in pivots
                .values_mut()
                .filter(|q| q[b / 64] >> (b % 64) & 1 == 1)
            {
                q.iter_mut().zip(&r).for_each(|(x, y)| *x ^= y);
            }
            pivots.insert(b, r);
        }
        // A pivot follows the free unknowns in its row.
        let free = |i: &usize| {
            pivots
                .get(i)
                .is_none_or(|q| q.iter().map(|w| w.count_ones()).sum::<u32>() > 1)
        };
        Ok((0..self.names.len()).map(|i| free(&i)).collect())
    }

    /// Unknowns that look like coordinates of points. `dots` checks them.
    pub(super) fn points(&self, left: &mut usize) -> Result<Option<Points>> {
        let flips = self.flips(left)?;
        let n = self.names.len();
        // Products x[i,k] * x[j,k] join the unknowns of one coordinate.
        let mut class: Vec<usize> = (0..n).collect();
        fn root(class: &[usize], mut i: usize) -> usize {
            while class[i] != i {
                i = class[i];
            }
            i
        }
        let own = |m: &Term| m.iter().copied().filter(|x| flips[x.0]).collect::<Term>();
        for m in self.all().flat_map(|p| p.0.keys()) {
            if let [(a, 1), (b, 1)] = own(m)[..] {
                let (a, b) = (root(&class, a), root(&class, b));
                class[a.max(b)] = a.min(b);
            }
        }
        let mut classes: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for i in (0..n).filter(|i| flips[*i]) {
            classes.entry(root(&class, i)).or_default().push(i);
        }
        classes.retain(|_, c| c.len() > 1);
        if classes.is_empty() {
            return Ok(self.lines(&own));
        }
        // The coordinates of a point occur in the same rows.
        let rows = self.equal.iter().chain(&self.least).map(Wide::uses);
        let mut seen: Vec<Vec<usize>> = vec![vec![]; n];
        for (r, u) in rows.enumerate() {
            u.into_iter().for_each(|i| seen[i].push(r));
        }
        let mut points: Vec<Vec<usize>> = vec![];
        for c in classes.values() {
            let mut c = c.clone();
            c.sort_by_key(|i| (&seen[*i], *i));
            if points.is_empty() {
                points = vec![vec![]; c.len()];
            }
            if points.len() != c.len() {
                return Ok(None);
            }
            for (p, i) in points.iter_mut().zip(c) {
                if p.first().is_some_and(|f| seen[*f] != seen[i]) {
                    return Ok(None);
                }
                p.push(i);
            }
        }
        Ok((classes.len() > 1).then_some(Points(points)))
    }

    /// Points whose sign does not matter: their lengths name them and their
    /// squares tell which coordinates belong together.
    fn lines(&self, own: &dyn Fn(&Term) -> Term) -> Option<Points> {
        let mut points: Vec<Vec<usize>> = vec![];
        for p in self.equal.iter().chain(&self.least) {
            let square = |m: &Term| matches!(own(m)[..], [(_, 2)]).then(|| own(m)[0].0);
            let list: Option<Vec<usize>> =
                p.0.keys().filter(|m| !m.is_empty()).map(square).collect();
            let list = list.filter(|l| l.len() > 1);
            points.extend(list.filter(|l| !points.iter().any(|p| p.iter().any(|i| l.contains(i)))));
        }
        let d = points.first()?.len();
        if points.iter().any(|p| p.len() != d) {
            return None;
        }
        let mut weight: HashMap<(usize, usize), Q> = HashMap::new();
        for (m, c) in self.all().flat_map(|p| &p.0) {
            if let [(a, 2), (b, 2)] = own(m)[..] {
                *weight.entry((a, b)).or_insert_with(Q::zero) += c;
            }
        }
        let zero = Q::zero();
        let (first, rest) = points.split_first_mut()?;
        for p in rest {
            let at = |a: usize, b: usize| weight.get(&(a.min(b), a.max(b))).unwrap_or(&zero);
            let mut next = vec![];
            for a in first.iter() {
                // The odd one out, or the only one that occurs.
                let odd = |b: &&usize| p.iter().filter(|c| at(*a, **c) == at(*a, **b)).count();
                let b = p.iter().filter(|b| !next.contains(*b));
                next.push(*b.min_by_key(|b| (odd(b), at(*a, **b).is_zero()))?);
            }
            *p = next;
        }
        Some(Points(points))
    }

    /// Write a polynomial in dot products: `base + pair(i, j)` stands for the
    /// product of points i and j. None if other functions of the coordinates
    /// occur.
    pub(super) fn dots(&self, p: &Wide, points: &Points, left: &mut usize) -> Result<Option<Wide>> {
        let base = self.names.len();
        let mut place: HashMap<usize, (usize, usize)> = HashMap::new();
        for (i, p) in points.0.iter().enumerate() {
            place.extend(p.iter().enumerate().map(|(k, x)| (*x, (i, k))));
        }
        let d = points.0[0].len();
        // Parts with the same other factors and the same power of each point.
        type Part = Vec<(Vec<(usize, usize, u32)>, Q)>;
        let mut parts: BTreeMap<(Term, Term), Part> = BTreeMap::new();
        let mut out = Wide::default();
        for (m, c) in &p.0 {
            let (own, other): (Term, Term) = m.iter().partition(|x| place.contains_key(&x.0));
            if own.is_empty() {
                out.add(other, c.clone());
                continue;
            }
            let mut degree: BTreeMap<usize, u32> = BTreeMap::new();
            let mut at = vec![];
            for (x, k) in own {
                let (i, c) = place[&x];
                *degree.entry(i).or_default() += k;
                at.push((c, i, k));
            }
            at.sort_unstable();
            parts
                .entry((other, degree.into_iter().collect()))
                .or_default()
                .push((at, c.clone()));
        }
        for ((other, degree), part) in parts {
            spend(left, part.len())?;
            let total: u32 = degree.iter().map(|x| x.1).sum();
            if total % 2 == 1 {
                return Ok(None);
            }
            let mut put = |pairs: Vec<(usize, usize, u32)>, c: Q| {
                let mut m = Wide([(other.clone(), Q::one())].into());
                for (i, j, k) in pairs.into_iter().filter(|x| x.2 > 0) {
                    let own = Wide([(vec![(base + pair(i, j), k)], Q::one())].into());
                    m = Wide(
                        m.0.iter()
                            .map(|(a, c)| (join(a, own.0.keys().next().unwrap()), c.clone()))
                            .collect(),
                    );
                }
                out.combine(&m, &c);
            };
            match degree[..] {
                [(i, a)] => {
                    let c = part.iter().find(|x| x.0 == [(0, i, a)]);
                    put(vec![(i, i, a / 2)], c.map_or_else(Q::zero, |x| x.1.clone()));
                }
                [(i, a), (j, b)] => {
                    // Point i on the first axis, point j in the plane.
                    let read = |e: u32, f: u32| {
                        let mut want = vec![(0, i, a), (0, j, e), (1, j, f)];
                        want.retain(|x| x.2 > 0);
                        part.iter()
                            .find(|x| x.0 == want)
                            .map_or_else(Q::zero, |x| x.1.clone())
                    };
                    let mut above: Vec<(u32, Q)> = vec![];
                    for f in (0..=b / 2).rev() {
                        let e = b - 2 * f;
                        let mut c = read(e, 2 * f);
                        for (g, v) in &above {
                            c -= v * Q::from_integer(num_integer::binomial(*g, f).into());
                        }
                        if c.is_zero() {
                            continue;
                        }
                        if e > a {
                            return Ok(None);
                        }
                        put(vec![(i, j, e), (i, i, (a - e) / 2), (j, j, f)], c.clone());
                        above.push((f, c));
                    }
                }
                _ if total as usize / 2 <= d => {
                    // Every product takes a coordinate of its own, in order.
                    for (at, c) in &part {
                        let mut pairs: Vec<(usize, usize, u32)> = vec![];
                        let mut one = at
                            .iter()
                            .flat_map(|x| std::iter::repeat_n((x.0, x.1), x.2 as usize));
                        let mut by = Q::one();
                        let fits = (0..total as usize / 2).all(|k| {
                            let (Some((a, i)), Some((b, j))) = (one.next(), one.next()) else {
                                return false;
                            };
                            match pairs.last_mut() {
                                Some(l) if (l.0, l.1) == (i, j) => {
                                    l.2 += 1;
                                    by *= Q::from_integer(l.2.into());
                                }
                                Some(l) if (l.0, l.1) > (i, j) => return false,
                                _ => pairs.push((i, j, 1)),
                            }
                            (a, b) == (k, k)
                        });
                        if fits {
                            put(pairs, c / by);
                        }
                    }
                }
                _ => return Ok(None),
            }
        }
        Ok((self.undo(&out, points, left)? == *p).then_some(out))
    }

    fn undo(&self, p: &Wide, points: &Points, left: &mut usize) -> Result<Wide> {
        let base = self.names.len();
        let mut products = HashMap::new();
        let mut out = Wide::default();
        for (m, c) in &p.0 {
            let mut q = Wide::constant(c.clone());
            for &(x, k) in m {
                if x >= base && !products.contains_key(&x) {
                    let j = (0..).find(|j| pair(0, j + 1) > x - base).unwrap();
                    let (a, b) = (&points.0[x - base - pair(0, j)], &points.0[j]);
                    let mut sum = Wide::default();
                    a.iter().zip(b).for_each(|(a, b)| {
                        sum.add(
                            if a == b {
                                vec![(*a, 2)]
                            } else {
                                vec![(*a.min(b), 1), (*a.max(b), 1)]
                            },
                            Q::one(),
                        );
                    });
                    products.insert(x, sum);
                }
                let one = products
                    .get(&x)
                    .cloned()
                    .unwrap_or_else(|| Wide::unknown(x));
                for _ in 0..k {
                    q = q.product(&one, left)?;
                }
            }
            out.combine(&q, &Q::one());
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::goal::input;

    fn rows(text: &str) -> Vec<String> {
        let p = input::algebra(text).unwrap();
        let Some(input::Space::Factored(g)) = &p.space else {
            panic!()
        };
        let left = &mut 1_000_000;
        let s: Statement<Wide> = g.statement(&p, left).unwrap().unwrap();
        let points = s.points(left).unwrap().unwrap();
        let base = s.names.len();
        let name = |i: usize| {
            if i < base {
                s.names[i].clone()
            } else {
                format!("g{}", i - base)
            }
        };
        let write = |p: &Wide| {
            let term = |(m, c): (&Term, &Q)| {
                m.iter()
                    .fold(c.to_string(), |s, (i, k)| format!("{s} {}^{k}", name(*i)))
            };
            p.0.iter().map(term).collect::<Vec<_>>().join(" + ")
        };
        let mut show = |p: &Wide| write(&s.dots(p, &points, left).unwrap().unwrap());
        s.all().map(&mut show).collect()
    }

    #[test]
    fn distances_and_powers_become_dot_products() {
        let text = "Model real c,a,q,b,p,d; positive t; a^2+b^2=1; (a-c)^2+(d-b)^2<=t; (c-q)^2+(p-d)^2<=t; \
            (a-q)^2+(b-p)^2<=t; minimum t+(a*c+b*d)^4+(q^2+p^2)*(c*q+p*d)^2";
        // Points in the order of their rows: (a, b), (c, d), (q, p).
        let all = rows(text);
        assert_eq!(all[0], "-1 + 1 g0^1");
        assert_eq!(all[2], "1 t^1 + -1 g0^1 + 2 g1^1 + -1 g2^1");
        assert_eq!(all.last().unwrap(), "1 t^1 + 1 g1^4 + 1 g4^2 g5^1");
    }

    #[test]
    fn lines_and_volumes_become_dot_products() {
        let text = "Model real a,b,c,d,e,f,x,y,z; a^2+b^2+c^2=1; f^2+d^2+e^2=1; y^2+x^2+z^2=1; \
            minimum (a*d+b*e+c*f)^2+(a*x+b*y+c*z)^2+(d*x+e*y+f*z)^2+det([[a,b,c],[d,e,f],[x,y,z]])^2";
        let all = rows(text);
        assert_eq!(all[1], "-1 + 1 g2^1");
        let last = "1 g0^1 g2^1 g5^1 + -1 g0^1 g4^2 + 1 g1^2 + 2 g1^1 g3^1 g4^1 + -1 g1^2 g5^1 + -1 g2^1 g3^2";
        let sorted = |s: &str| s.split(" + ").map(str::to_string).collect::<BTreeSet<_>>();
        let squares = ["1 g3^2".to_string(), "1 g4^2".to_string()];
        assert_eq!(
            sorted(all.last().unwrap()),
            sorted(last).into_iter().chain(squares).collect()
        );
    }
}
