//! Bounds on averages as Lean source. Rows, squares and tables of a typical
//! pair make up the objective, and `lean/Points.lean` adds up all pairs.
use super::{
    super::{
        crowd::{zonal, Crowd, Whole},
        many, sign,
        wide::{pair, Wide},
        Many,
    },
    common, example, irrational, matrix, measure, named, parts, point, rational, refused, split,
    symmetric, theorem, tree, value, Field, Kind, Known, Monomial, Part, Poly, Question, Rationals,
    Ring, Row, Square, Squares, Tree, Zeros, BAD, ROOTS,
};
use crate::{
    goal::{Goal, PointTable},
    Int, Rational as Q, Result,
};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const CHECKER: &str = include_str!("../lean/Points.lean");

/// Products of facts and multiples of equations with this sum.
#[derive(Default)]
struct Sum {
    squares: Vec<Square>,
    zeros: Vec<Zeros>,
}

/// Something that is never below zero for a pair.
struct Fact {
    poly: Poly,
    from: From,
}

enum From {
    /// A row of the question.
    Row,
    /// The product of the lengths less the square of the dot product.
    Lengths,
    /// The squared length of such a combination.
    Mixed(Int, Int),
    /// A number of all that no dot product exceeds.
    Apart(Sum),
}

/// A row that the theorem has as a premise.
struct Given {
    tree: Tree,
    name: String,
    proof: String,
    equal: bool,
}

/// A row of a typical pair with its places in the question.
type Places = BTreeMap<Poly, (usize, Q)>;

/// The elements of the question. The checker counts the unknowns of a pair as
/// 4a for number a of all, 4a + 1 and 4a + 2 for number a of the first and the
/// second element, and 4a + 3 for number a of the pair.
struct Elements<'a> {
    whole: &'a Whole,
    points: &'a [Vec<usize>],
    all: Vec<usize>,
}

impl Elements<'_> {
    fn count(&self) -> usize {
        self.points.len()
    }

    /// The number of each unknown of two elements.
    fn numbers(&self, i: usize, j: usize) -> HashMap<usize, usize> {
        let (w, base) = (self.whole, self.whole.s.names.len());
        let all = self.all.iter().enumerate().map(|(a, x)| (*x, 4 * a));
        let mut out: HashMap<_, _> = all.collect();
        for (e, side) in [(i, 1), (j, 2)] {
            out.insert(base + pair(e, e), side);
            let own = w.numbers[e].iter().enumerate();
            out.extend(own.map(|(a, x)| (*x, 4 * (a + 1) + side)));
        }
        out.insert(base + pair(i, j), 3);
        out.extend((self.between(i, j).iter().enumerate()).map(|(a, x)| (*x, 4 * (a + 1) + 3)));
        out
    }

    fn between(&self, i: usize, j: usize) -> &[usize] {
        let own = self.whole.shared.get(&(i.min(j), i.max(j)));
        own.map_or(&[], |x| x)
    }

    /// The pairs in the order of the checker.
    fn pairs(&self) -> impl Iterator<Item = (usize, usize)> {
        (0..self.count()).flat_map(|i| (0..i).map(move |j| (i, j)))
    }

    /// Where the unknowns stand, as data for the checker.
    fn data(&self) -> String {
        let between: Vec<_> = self.pairs().map(|(i, j)| self.between(i, j)).collect();
        format!(
            "⟨{:?}, {:?}, {:?}, {between:?}⟩",
            self.all, self.points, self.whole.numbers
        )
    }

    /// The same polynomial for a typical pair, if it has no other unknowns.
    fn typical(p: &Wide, to: &HashMap<usize, usize>) -> Option<Poly> {
        let mut out = Poly::default();
        for (m, c) in &p.0 {
            let power = |n: Monomial, (i, k): &(usize, u32)| {
                Some(n.times(Monomial::power(*to.get(i)?, *k)))
            };
            out.add(m.iter().try_fold(Monomial::ONE, power)?, c.clone());
        }
        Some(out)
    }
}

/// The other order of the two elements.
fn swapped(p: &Poly) -> Poly {
    let to = |i: usize| match i % 4 {
        1 => i + 1,
        2 => i - 1,
        _ => i,
    };
    let own = |m: &Monomial| {
        let power = |n: Monomial, (i, k)| n.times(Monomial::power(to(i), k));
        m.powers().fold(Monomial::ONE, power)
    };
    Poly(p.0.iter().map(|(m, c)| (own(m), c.clone())).collect())
}

/// How often x - c goes into a polynomial, and what is left.
fn divided(p: &Poly, x: usize, c: &Q) -> (Poly, Poly) {
    let mut by_power: BTreeMap<u32, Poly> = BTreeMap::new();
    for (m, v) in &p.0 {
        let k = m.get(x);
        let own = by_power.entry(k).or_default();
        own.add(m.over(Monomial::power(x, k)), v.clone());
    }
    let (mut times, mut last) = (Poly::default(), Poly::default());
    let top = by_power.keys().next_back().copied().unwrap_or(0);
    for k in (0..=top).rev() {
        last = last.scaled(c);
        if let Some(own) = by_power.get(&k) {
            last.combine(own, &Q::one());
        }
        if k > 0 {
            times.combine(
                &last.times(&Poly::term(Monomial::power(x, k - 1), Q::one())),
                &Q::one(),
            );
        }
    }
    (times, last)
}

/// A typical pair with all that is known about it.
struct Typical<'a> {
    crowd: &'a Crowd,
    /// The checker's number of each unknown of the crowd.
    place: Vec<usize>,
    /// The squared lengths of both elements, if they are known.
    fixed: [Option<Q>; 2],
    facts: Vec<Fact>,
    equal: Vec<Poly>,
}

impl<'a> Typical<'a> {
    fn new(crowd: &'a Crowd, rows: &Places, equal: Vec<Poly>) -> Result<Self> {
        let ([kind], Some((Some(dot), between))) = (&crowd.kinds[..], crowd.dots.get(&(0, 0)))
        else {
            return Err(refused("a bound on averages of several kinds"));
        };
        let count = crowd.s.names.len();
        let mut place = vec![None; count];
        let lists = [&crowd.globals, &kind.own[0], &kind.own[1], between];
        for (side, list) in lists.into_iter().enumerate() {
            for (a, x) in list.iter().enumerate() {
                place[*x] = Some(4 * (a + usize::from(side > 0)) + side);
            }
        }
        place[*dot] = Some(3);
        // The two unknowns that are left are the squared lengths.
        let mut side = 0;
        for p in place.iter_mut().filter(|p| p.is_none()) {
            side += 1;
            *p = Some(side);
        }
        let place: Vec<usize> = place.into_iter().flatten().collect();
        if side != 2 || place.iter().any(|p| *p >= super::WIDTH) {
            return Err(refused("a bound with so many unknowns"));
        }
        let fixed = |half: usize| kind.norm[half].as_ref().and_then(rational);
        let row = |p: &Poly| Fact {
            poly: p.clone(),
            from: From::Row,
        };
        let mut facts: Vec<_> = rows.keys().map(row).collect();
        let [r, s, t] = [1, 2, 3].map(Poly::unknown);
        facts.push(Fact {
            poly: r.times(&s).minus(&t.times(&t)),
            from: From::Lengths,
        });
        let mut out = Self {
            crowd,
            place,
            fixed: [fixed(0), fixed(1)],
            facts,
            equal,
        };
        for (a, b) in [(1, 0), (0, 1), (1, -1), (1, 1)] {
            out.mixed(a.into(), b.into());
        }
        Ok(out)
    }

    /// The fact that the squared length of a x + b y is not negative.
    fn mixed(&mut self, a: Int, b: Int) -> usize {
        let same = |f: &Fact| matches!(&f.from, From::Mixed(c, d) if *c == a && *d == b);
        if let Some(i) = self.facts.iter().position(same) {
            return i;
        }
        let mut poly = Poly::default();
        let two = Int::from(2);
        for (i, c) in [(1, &a * &a), (2, &b * &b), (3, two * &a * &b)] {
            poly.add(Monomial::power(i, 1), c.into());
        }
        let from = From::Mixed(a, b);
        self.facts.push(Fact { poly, from });
        self.facts.len() - 1
    }

    /// A polynomial of the crowd in the numbers of the checker.
    fn placed(&self, p: &Poly) -> Poly {
        let own = |m: &Monomial| {
            let power = |n: Monomial, (i, k)| n.times(Monomial::power(self.place[i], k));
            m.powers().fold(Monomial::ONE, power)
        };
        Poly(p.0.iter().map(|(m, c)| (own(m), c.clone())).collect())
    }

    /// The value where the lengths are as the rows fix them.
    fn level(&self, p: &Poly) -> Poly {
        let side = |p: Poly, (h, c): (usize, &Option<Q>)| match c {
            Some(c) => divided(&p, h + 1, c).1,
            None => p,
        };
        self.fixed.iter().enumerate().fold(p.clone(), side)
    }

    /// The fact that is this multiple of a polynomial.
    fn fact(&self, p: &Poly) -> Option<(usize, Q)> {
        let p = self.level(p);
        let own = |f: &Fact| super::ratio(&self.level(&f.poly), &p).filter(Q::is_positive);
        let mut all = self.facts.iter().enumerate();
        all.find_map(|(i, f)| Some((i, own(f)?)))
    }

    /// The equation that is this multiple of a polynomial.
    fn equation(&self, p: &Poly) -> Option<(usize, Q)> {
        let p = self.level(p);
        let mut all = self.equal.iter().enumerate();
        all.find_map(|(i, e)| Some((i, super::ratio(&self.level(e), &p)?)))
    }

    /// Facts and equations that make up a row of the crowd, but for multiples
    /// of the equations of the lengths.
    fn row(&mut self, i: usize) -> Result<Sum> {
        let p = self.placed(self.crowd.s.least.get(i).ok_or(BAD)?);
        let one = Poly::constant(Q::one());
        if let Some((fact, k)) = self.fact(&p) {
            let square = Square {
                by: k.recip(),
                rows: vec![fact],
                form: one,
            };
            return Ok(Sum {
                squares: vec![square],
                zeros: vec![],
            });
        }
        if let Some(own) = self.inverse(&p) {
            return Ok(own);
        }
        // Radon's theorem: the row comes from one with a dot product.
        let dot = Monomial::power(3, 1);
        for k in 0..i {
            let q = self.placed(&self.crowd.s.least[k]);
            let a = -q.get(dot);
            let mut rest = q.clone();
            rest.add(dot, a.clone());
            if !a.is_positive() || rest != p {
                continue;
            }
            let mut sum = self.row(k)?;
            sum.squares.iter_mut().for_each(|s| s.by /= &a);
            sum.zeros
                .iter_mut()
                .for_each(|z| z.by = z.by.scaled(&a.recip()));
            let poly = p.scaled(&a.recip());
            self.complete(poly.minus(&Poly::unknown(3)), &mut sum)?;
            let from = From::Apart(sum);
            self.facts.push(Fact { poly, from });
            let square = Square {
                by: a,
                rows: vec![self.facts.len() - 1],
                form: one,
            };
            return Ok(Sum {
                squares: vec![square],
                zeros: vec![],
            });
        }
        Err(refused("a row of another form"))
    }

    /// An unknown x whose product with a squared length is one. It is the
    /// square of x times this length.
    fn inverse(&mut self, p: &Poly) -> Option<Sum> {
        let (m, k) = p.0.iter().next().filter(|_| p.0.len() == 1)?;
        let x = m.powers().next().filter(|_| m.degree() == 1)?.0;
        let [r, s, t] = [1, 2, 3].map(|i| Monomial::power(i, 1));
        let unit = Monomial::power(x, 1);
        let own = |e: &Poly| {
            let one = -e.get(Monomial::ONE);
            let mut rest = e.clone();
            rest.add(Monomial::ONE, one.clone());
            let sides = [r, s, t].map(|m| e.get(m.times(unit)) / &one);
            let known = sides.iter().filter(|c| !c.is_zero()).count();
            (!one.is_zero() && known == rest.0.len()).then_some((one, sides))
        };
        let mut all = self.equal.iter().enumerate();
        let (at, (one, [a, b, c])) = all.find_map(|(i, e)| Some((i, own(e)?)))?;
        let form = Poly::unknown(x);
        let mut squares = vec![];
        let mut rest = b;
        if a.is_positive() {
            // a |x|^2 + c <x, y> is part of the square of 2 a x + c y.
            let (u, v) = (&a * Q::from_integer(2.into()), c);
            let unit = Q::from_integer(common([&u, &v]));
            let by = (&unit * &unit * &a * Q::from_integer(4.into())).recip();
            rest -= &v * &v / (&a * Q::from_integer(4.into()));
            let fact = self.mixed((&u * &unit).to_integer(), (&v * &unit).to_integer());
            squares.push((by, fact));
        }
        if rest.is_negative() {
            return None;
        }
        if rest.is_positive() {
            squares.push((rest, self.mixed(Int::zero(), Int::one())));
        }
        let square = |(by, fact): (Q, usize)| Square {
            by: by * k,
            rows: vec![fact],
            form: form.clone(),
        };
        let by = form.scaled(&-(k / one));
        Some(Sum {
            squares: squares.into_iter().map(square).collect(),
            zeros: vec![Zeros { by, rows: vec![at] }],
        })
    }

    fn product(&self, s: &Square) -> Poly {
        let own = |p: Poly, i: &usize| p.times(&self.facts[*i].poly);
        s.rows.iter().fold(s.form.times(&s.form).scaled(&s.by), own)
    }

    /// What a sum leaves of a polynomial is a multiple of the equations of the
    /// lengths. They complete the sum.
    fn complete(&self, mut rest: Poly, sum: &mut Sum) -> Result<()> {
        for s in &sum.squares {
            rest.combine(&self.product(s), &-Q::one());
        }
        for z in &sum.zeros {
            rest.combine(&z.by.times(&self.equal[z.rows[0]]), &-Q::one());
        }
        for (h, c) in self.fixed.iter().enumerate() {
            let Some(c) = c else { continue };
            let (by, more) = divided(&rest, h + 1, c);
            rest = more;
            if by.is_zero() {
                continue;
            }
            let mut own = Poly::unknown(h + 1);
            own.add(Monomial::ONE, -c);
            let mut all = self.equal.iter().enumerate();
            let at = all.find_map(|(i, e)| Some((i, super::ratio(e, &own)?)));
            let (i, k) = at.ok_or_else(|| refused("a length of another form"))?;
            let by = by.scaled(&k.recip());
            sum.zeros.push(Zeros { by, rows: vec![i] });
        }
        rest.is_zero().then_some(()).ok_or_else(|| BAD.into())
    }

    /// The products of two sums.
    fn times(&self, a: &Sum, b: &Sum) -> Sum {
        let mut out = Sum::default();
        let mut full = Poly::default();
        for s in &a.squares {
            full.combine(&self.product(s), &Q::one());
            out.squares.extend(b.squares.iter().map(|t| Square {
                by: &s.by * &t.by,
                rows: [&s.rows[..], &t.rows].concat(),
                form: s.form.times(&t.form),
            }));
        }
        // a b = (A + U)(B + V) = A B + A V + U (B + V)
        let mut other = Poly::default();
        for s in &b.squares {
            other.combine(&self.product(s), &Q::one());
        }
        for z in &b.zeros {
            other.combine(&z.by.times(&self.equal[z.rows[0]]), &Q::one());
            out.zeros.push(Zeros {
                by: z.by.times(&full),
                rows: z.rows.clone(),
            });
        }
        out.zeros.extend(a.zeros.iter().map(|z| Zeros {
            by: z.by.times(&other),
            rows: z.rows.clone(),
        }));
        out
    }

    /// The mean of a sum and the same for the other order.
    fn even(&mut self, sum: Sum) -> Result<Sum> {
        let half = Q::new(1.into(), 2.into());
        let mut out = Sum::default();
        for s in sum.squares {
            let mut other = Square {
                by: s.by.clone(),
                rows: vec![],
                form: swapped(&s.form),
            };
            for r in &s.rows {
                if let From::Mixed(a, b) = &self.facts[*r].from {
                    let (a, b) = (a.clone(), b.clone());
                    self.mixed(b, a);
                }
                let p = swapped(&self.facts[*r].poly);
                let (i, k) = self.fact(&p).ok_or(BAD)?;
                other.rows.push(i);
                other.by /= k;
            }
            let same = |a: &[usize], b: &[usize]| {
                let sorted = |l: &[usize]| BTreeSet::from_iter(l.iter().copied());
                a.len() == b.len() && sorted(a) == sorted(b)
            };
            let form = other.form == s.form || other.form == s.form.scaled(&-Q::one());
            if form && same(&s.rows, &other.rows) && s.by == other.by {
                out.squares.push(s);
                continue;
            }
            out.squares.extend([s, other].map(|s| Square {
                by: s.by * &half,
                ..s
            }));
        }
        for z in sum.zeros {
            let (i, k) = self.equation(&swapped(&self.equal[z.rows[0]])).ok_or(BAD)?;
            out.zeros.push(Zeros {
                by: swapped(&z.by).scaled(&(&half / k)),
                rows: vec![i],
            });
            out.zeros.push(Zeros {
                by: z.by.scaled(&half),
                ..z
            });
        }
        Ok(out)
    }
}

/// A multiple of a zonal polynomial of all pairs, with a factor for each
/// element. The factor counts the numbers of all as 2a and those of the
/// element as 2a + 1.
struct Table {
    by: Q,
    zone: u32,
    /// For the first element of a pair.
    factor: Poly,
}

impl Table {
    fn factor(&self) -> Tree {
        let own = |m: &Monomial| {
            let to = |i: usize| i / 4 * 2 + i % 4;
            let power = |n: Monomial, (i, k)| n.times(Monomial::power(to(i), k));
            m.powers().fold(Monomial::ONE, power)
        };
        let p = self.factor.0.iter();
        tree(&Poly(p.map(|(m, c)| (own(m), c.clone())).collect()), 0)
    }

    fn data(&self) -> String {
        let (a, m) = (self.by.numer(), self.by.denom() - 1);
        format!("({a}, {m}, {}, {})", self.zone, self.factor().data())
    }

    /// What the checker takes from a pair for it.
    fn share(&self, dimension: usize, others: usize) -> Poly {
        let [r, s, t] = [1, 2, 3].map(Poly::unknown);
        let zone = |r, s, t| zonal(self.zone, dimension, r, s, t);
        let (p, q) = (self.factor.clone(), swapped(&self.factor));
        let two = Q::from_integer((2 * others).into());
        let mut out = p.times(&q).times(&zone(&r, &s, &t)).scaled(&two);
        out.combine(&p.times(&p).times(&zone(&r, &r, &r)), &Q::one());
        out.combine(&q.times(&q).times(&zone(&s, &s, &s)), &Q::one());
        out.scaled(&self.by)
    }

    /// The same as the tree that the checker makes of it.
    fn tree(&self, dimension: usize, others: usize) -> Tree {
        let times = |a: &Tree, b: &Tree| Tree::both('*', a, b);
        let [r, s, t] = [1, 2, 3].map(Tree::Unknown);
        let zone = |r: &Tree, s: &Tree, t: &Tree| {
            let mut last = [Tree::Number(Int::zero()), Tree::Number(Int::one())];
            for k in 0..self.zone as usize {
                let [a, b] = last;
                let next = if k == 0 {
                    t.clone()
                } else {
                    let n = |n: usize| Tree::Number(n.into());
                    let first = times(&times(&n(2 * k + dimension - 2), t), &b);
                    let second = times(&times(&n(k), &times(r, s)), &a);
                    let both = Tree::both('-', &first, &second);
                    Tree::Over(both.into(), (k + dimension - 2).into())
                };
                last = [b, next];
            }
            let [_, last] = last;
            last
        };
        let (p, q) = (tree(&self.factor, 0), tree(&swapped(&self.factor), 0));
        let square = |p: &Tree| Tree::Power(p.clone().into(), 2);
        let add = |a: &Tree, b: &Tree| Tree::both('+', a, b);
        let single = add(
            &times(&square(&p), &zone(&r, &r, &r)),
            &times(&square(&q), &zone(&s, &s, &s)),
        );
        let double = times(
            &Tree::Number((2 * others).into()),
            &times(&times(&p, &q), &zone(&r, &s, &t)),
        );
        let top = Tree::Number(self.by.numer().clone());
        let by = Tree::Over(top.into(), self.by.denom().clone());
        times(&by, &add(&double, &single))
    }
}

/// The reading of a question for which a proof about averages holds.
fn reading(
    text: &str,
    best: &str,
    point: &BTreeMap<String, String>,
    points: &[PointTable],
    proof: &Squares,
    left: &mut usize,
) -> Result<Many> {
    let chosen = proof.averages.as_ref().is_some_and(|a| a.chosen.is_some());
    for apart in [true, false] {
        if let Some(q) = many(text, chosen, apart, left)? {
            if let Ok(true) = q.replays(best, point, points, proof, &[], left) {
                return Ok(q);
            }
        }
    }
    Err(BAD.into())
}

/// Points with these dot products, by a triangle and the roots of its pivots.
fn coordinates(
    field: &mut Field,
    mut a: Vec<Vec<Poly>>,
    dimension: usize,
    left: &mut usize,
) -> Result<Vec<Vec<Poly>>> {
    let n = a.len();
    let mut out = vec![vec![Poly::default(); dimension]; n];
    let mut axis = 0;
    for k in 0..n {
        let Some(by) = field.inverted(&a[k][k], left)? else {
            continue;
        };
        let root = field.sqrt(&a[k][k]).filter(|_| axis < dimension);
        let root = root.ok_or_else(|| refused("this example"))?;
        let mut line = vec![Poly::default(); n];
        for i in k..n {
            line[i] = field.product(&a[k][i], &by, left)?;
            out[i][axis] = field.product(&line[i], &root, left)?;
        }
        for i in k + 1..n {
            for j in k + 1..n {
                let less = field.product(&a[k][j], &line[i], left)?;
                a[i][j].combine(&less, &-Q::one());
            }
        }
        axis += 1;
    }
    Ok(out)
}

/// The example as values of all unknowns.
fn placed(
    q: &Many,
    whole: &Whole,
    point: &BTreeMap<String, String>,
    tables: &[PointTable],
    hidden: &[String],
    field: &mut Field,
    left: &mut usize,
) -> Result<Vec<Poly>> {
    let (names, [table]) = (&whole.s.names, tables) else {
        return Err(refused("a bound on averages without points"));
    };
    if !q.pins.is_empty() {
        return Err(refused("a bound with a fixed coordinate"));
    }
    let read = |r: &Vec<String>, field: &mut Field| -> Result<Vec<Poly>> {
        r.iter().map(|v| field.read(v)).collect()
    };
    let products = table.products.iter().map(|r| read(r, field));
    let products = products.collect::<Result<Vec<_>>>()?;
    let mut hidden = hidden.iter();
    let mut out = vec![Poly::default(); names.len()];
    for (x, name) in out.iter_mut().zip(names) {
        let own = if name.starts_with('~') {
            hidden.next()
        } else {
            point.get(name)
        };
        if let Some(v) = own {
            *x = field.read(v)?;
        }
    }
    let points = &whole.points.as_ref().ok_or(BAD)?.0;
    let found = coordinates(field, products, q.crowd.dimension, left)?;
    for (at, x) in points.iter().zip(found) {
        at.iter().zip(x).for_each(|(i, x)| out[*i] = x);
    }
    Ok(out)
}

pub(super) fn lean(
    text: &str,
    best: &str,
    point: &BTreeMap<String, String>,
    tables: &[PointTable],
    proof: &Squares,
    left: &mut usize,
) -> Result<String> {
    let q = reading(text, best, point, tables, proof, left)?;
    let averages = proof.averages.as_ref().ok_or(BAD)?;
    if averages.weights.is_some() || !averages.sums.is_empty() || !averages.rows.is_empty() {
        return Err(refused("a bound with sums over all elements"));
    }
    if averages.chosen.is_some() {
        return Err(refused("a bound on chosen elements"));
    }
    let Some(w) = &q.crowd.whole else {
        return Err(refused("a question about points as a whole"));
    };
    let mut field = named([proof])?;
    let best = field.read(best)?;
    let x = placed(&q, w, point, tables, &proof.hidden, &mut field, left)?;
    let Some(worth) = rational(&best) else {
        return Err(refused("a bound on averages with an irrational value"));
    };
    let question = Question::new(&q.problem, &[], (&field, best), left)?;
    if question.names.len() != x.len() {
        return Err(refused("a bound with hidden unknowns"));
    }
    let shown = example(&question, &x, left)?;
    let part = averaged(&q, w, &question, &worth, proof, left)?;
    let premises = if field.len() > 0 { ROOTS } else { "" };
    theorem(&question, &shown, &part, &[CHECKER], premises, left)
}

/// The proof of the bound from the sum over all pairs.
fn averaged(
    q: &Many,
    whole: &Whole,
    question: &Question,
    worth: &Q,
    proof: &Squares,
    left: &mut usize,
) -> Result<Part> {
    let task = q.problem.task;
    let points = &whole.points.as_ref().ok_or(BAD)?.0;
    let known = |g: &usize| whole.s.names.iter().position(|n| *n == q.crowd.s.names[*g]);
    let all = q.crowd.globals.iter().map(known).collect::<Option<_>>();
    let elements = Elements {
        whole,
        points,
        all: all.ok_or(BAD)?,
    };
    let n = elements.count();
    let pairs = Q::from_integer((n * (n - 1) / 2).into());
    let level = worth * sign(task);
    let aimed = q.crowd.aimed(&level);

    // The rows of the question, and that its objective is no better, for a
    // contradiction.
    let mut given: Vec<Given> = vec![];
    for (k, c) in question.claims.iter().chain(&question.inverses).enumerate() {
        let how = match c.kind {
            Kind::Least(true) => "wide",
            Kind::Least(false) => "gap",
            Kind::Equal => "level",
            Kind::Apart => continue,
        };
        given.push(Given {
            tree: c.tree.clone(),
            name: format!("row{k}"),
            proof: format!("({how} {})", question.path(k)),
            equal: c.kind == Kind::Equal,
        });
    }
    let sides = |a: &Tree, b: &Tree| Tree::both('-', a, b);
    let (better, gap) = match task {
        Goal::Maximum => ("(.sub best objective)", "(.sub objective best)"),
        _ => ("(.sub objective best)", "(.sub best objective)"),
    };
    let absurd = aimed.s.least.len() > q.crowd.s.least.len();
    if absurd {
        given.push(Given {
            tree: match task {
                Goal::Maximum => sides(&question.target, &question.best),
                _ => sides(&question.best, &question.target),
            },
            name: gap.into(),
            proof: "(gap aimed)".into(),
            equal: false,
        });
    }
    let plain: Vec<Wide> = (0..question.names.len()).map(Wide::unknown).collect();
    let mut rows: Vec<Option<Wide>> = vec![];
    for g in &given {
        let p = value(&g.tree, &plain, left)?;
        rows.push(whole.s.dots(&p, whole.points.as_ref().ok_or(BAD)?, left)?);
    }
    // The rows of each pair as rows of a typical one.
    let mut places: [Vec<Places>; 2] = [vec![], vec![]];
    for (i, j) in elements.pairs() {
        let to = elements.numbers(i, j);
        let mut own = [Places::new(), Places::new()];
        for (k, (row, g)) in rows.iter().zip(&given).enumerate() {
            super::super::spend(left, 1)?;
            let p = row.as_ref().and_then(|p| Elements::typical(p, &to));
            let Some(p) = p.filter(|p| p.degree() > 0) else {
                continue;
            };
            let (form, by) = super::whole(&p);
            let minus = |p: &Poly| p.scaled(&-Q::one());
            if g.equal {
                own[1].entry(minus(&form)).or_insert((k, -by.clone()));
            }
            own[usize::from(g.equal)].entry(form).or_insert((k, by));
        }
        let [least, equal] = own;
        places[0].push(least);
        places[1].push(equal);
    }
    let equal = places[1][0].iter();
    // One of the two signs is enough.
    let equal = equal.filter(|(_, (_, by))| by.is_positive());
    let equal = equal.map(|(p, _)| p.clone()).collect();
    let mut typical = Typical::new(&aimed, &places[0][0], equal)?;

    // The objective for a typical pair, as an average of both orders.
    let p = value(&question.target, &plain, left)?;
    let p = whole.s.dots(&p, whole.points.as_ref().ok_or(BAD)?, left)?;
    let to = elements.numbers(1, 0);
    let mut own = Poly::constant(-worth);
    for (m, c) in &p.ok_or(BAD)?.0 {
        let term = Wide([(m.clone(), c.clone())].into());
        let Some(p) = Elements::typical(&term, &to) else {
            continue;
        };
        let has = |side: usize| (0..super::WIDTH).any(|i| i % 4 == side && p.uses(i));
        let by = match (has(1), has(2), has(3)) {
            (false, false, false) => Q::one(),
            (true, false, false) | (false, true, false) => Q::new(n.into(), 2.into()),
            _ => pairs.clone(),
        };
        own.combine(&p, &by);
    }
    let mut f = own.clone();
    f.combine(&swapped(&own), &Q::one());
    let mut f = f.scaled(&(sign(task) / Q::from_integer(2.into())));

    let mut sum = Sum::default();
    for (i, by) in &proof.equations {
        let e = typical.placed(typical.crowd.s.equal.get(*i).ok_or(BAD)?);
        let (at, k) = typical.equation(&e).ok_or(BAD)?;
        let by = Poly::read(by, &typical.crowd.s.names)?;
        sum.zeros.push(Zeros {
            by: typical.placed(&by).scaled(&k.recip()),
            rows: vec![at],
        });
    }
    for block in &proof.squares {
        let own = parts(block, &typical.crowd.s.names, left)?.ok_or_else(irrational)?;
        let mut rows = Sum {
            squares: vec![Square {
                by: Q::one(),
                rows: vec![],
                form: Poly::constant(Q::one()),
            }],
            zeros: vec![],
        };
        for r in &block.rows {
            let own = typical.row(*r)?;
            rows = typical.times(&rows, &own);
        }
        for (s, _) in own {
            let form = typical.placed(&s.form);
            sum.squares.extend(rows.squares.iter().map(|r| Square {
                by: &r.by * &s.by,
                rows: r.rows.clone(),
                form: r.form.times(&form),
            }));
            let form = form.times(&form).scaled(&s.by);
            sum.zeros.extend(rows.zeros.iter().map(|z| Zeros {
                by: z.by.times(&form),
                rows: z.rows.clone(),
            }));
        }
    }
    let mut lists: Vec<Table> = vec![];
    let mut times = Q::one();
    for t in &proof.averages.as_ref().ok_or(BAD)?.tables {
        let names = &typical.crowd.s.names;
        let read = |b: &Vec<(usize, String)>| match &b[..] {
            [(0, p)] => Poly::read(p, names),
            _ => Err(refused("a bound on averages of several kinds")),
        };
        let basis = t.basis.iter().map(read).collect::<Result<Vec<_>>>()?;
        let gram = symmetric(&t.gram, basis.len(), names)?;
        let gram = matrix(&gram, rational).ok_or_else(irrational)?;
        if let Some(k) = t.row {
            // The row says that the objective is no better than the value.
            let constant = basis.iter().map(rational).collect::<Option<Vec<_>>>();
            let own = k == q.crowd.means.len() && !absurd;
            let constant = constant.filter(|_| own);
            let constant =
                constant.ok_or_else(|| refused("a bound with sums over all elements"))?;
            for (line, a) in gram.iter().zip(&constant) {
                let own = line.iter().zip(&constant).map(|(g, b)| g * a * b);
                times = own.fold(times, |s, x| s + x);
            }
            continue;
        }
        for (by, row) in split(&Rationals, gram, left)? {
            let mut factor = Poly::default();
            row.iter()
                .zip(&basis)
                .for_each(|(c, b)| factor.combine(b, c));
            let mut factor = typical.placed(&factor);
            if t.zone == 0 {
                // There a number stands for itself, not for a sum.
                let one = factor.get(Monomial::ONE);
                let share = &one / Q::from_integer(n.into());
                factor.add(Monomial::ONE, share - one);
            }
            lists.push(Table {
                by: by * Q::new(n.into(), 2.into()),
                zone: t.zone,
                factor,
            });
        }
    }
    f = f.scaled(&times);
    let mut sum = typical.even(sum)?;

    let d = q.crowd.dimension;
    let mut rest = f.clone();
    for t in &lists {
        rest.combine(&t.share(d, n - 1), &-Q::one());
    }
    typical.complete(rest, &mut sum)?;
    written(&elements, &typical, &given, &places, (f, lists, sum), {
        let by = (times * &pairs).recip();
        Last {
            question,
            better,
            by,
            absurd,
            dimension: d,
        }
    })
}

/// The last step, from the sum over all pairs to the best value.
struct Last<'a> {
    question: &'a Question,
    better: &'a str,
    /// The gap is this multiple of the sum.
    by: Q,
    absurd: bool,
    dimension: usize,
}

/// The proof about a typical pair and where each pair has its rows, as text.
fn written(
    elements: &Elements,
    typical: &Typical,
    given: &[Given],
    places: &[Vec<Places>; 2],
    (f, lists, mut sum): (Poly, Vec<Table>, Sum),
    last: Last,
) -> Result<Part> {
    let n = elements.count();
    // Keep the facts that count, rows first, in the order of the checker.
    let mut used: BTreeSet<usize> = sum.squares.iter().flat_map(|s| s.rows.clone()).collect();
    let mut open: Vec<usize> = used.iter().copied().collect();
    while let Some(i) = open.pop() {
        if let From::Apart(own) = &typical.facts[i].from {
            let more = own.squares.iter().flat_map(|s| s.rows.clone());
            open.extend(more.filter(|r| used.insert(*r)));
        }
    }
    used.extend(
        (0..typical.facts.len()).filter(|i| matches!(typical.facts[*i].from, From::Lengths)),
    );
    let class = |i: &usize| match typical.facts[*i].from {
        From::Row => 0,
        From::Lengths => 1,
        From::Mixed(..) => 2,
        From::Apart(_) => 3,
    };
    let mut order: Vec<usize> = used.into_iter().collect();
    order.sort_by_key(|i| (class(i), *i));
    let at: HashMap<usize, usize> = order.iter().enumerate().map(|(k, i)| (*i, k)).collect();
    let apart = |s: &Sum| s.zeros.iter().map(|z| z.rows[0]).collect::<Vec<_>>();
    let mut equal: BTreeSet<usize> = apart(&sum).into_iter().collect();
    for i in &order {
        if let From::Apart(own) = &typical.facts[*i].from {
            equal.extend(apart(own));
        }
    }
    let equal: Vec<usize> = equal.into_iter().collect();
    let row = |p: &Poly| {
        let (by, degree) = measure(&tree(p, 0), &[]);
        Some(Row {
            tree: String::new(),
            proof: String::new(),
            by: by.into(),
            degree,
            poly: Poly::default(),
        })
    };
    let known = Known {
        least: order.iter().map(|i| row(&typical.facts[*i].poly)).collect(),
        zero: equal.iter().map(|i| row(&typical.equal[*i])).collect(),
        ..Known::default()
    };
    let fixed = |count: usize| (0..count).map(|i| (i, i)).collect::<BTreeMap<_, _>>();
    let mut every = [fixed(order.len()), fixed(equal.len())];
    let renumbered = |sum: &mut Sum| {
        let own = |r: &usize| equal.iter().position(|e| e == r).unwrap_or(0);
        sum.squares
            .iter_mut()
            .for_each(|s| s.rows = s.rows.iter().map(|r| at[r]).collect());
        sum.zeros
            .iter_mut()
            .for_each(|z| z.rows = z.rows.iter().map(own).collect());
    };
    let split = |size: &str| -> Result<(u64, String)> {
        let (most, scale) = size.split_once(' ').ok_or(BAD)?;
        Ok((most.parse().map_err(|_| BAD)?, scale.into()))
    };

    let mut shares = tree(&Poly::default(), 0);
    for t in lists.iter().rev() {
        shares = Tree::both('+', &t.tree(last.dimension, n - 1), &shares);
    }
    let average = tree(&f, 0);
    let (by, degree) = measure(&Tree::both('-', &average, &shares), &[]);
    renumbered(&mut sum);
    let main = known.data((&by.into(), degree), &sum.squares, &sum.zeros, &mut every)?;
    let (mut most, scale) = split(&main.size)?;
    let mut apart = vec![];
    for i in &order {
        let fact = &typical.facts[*i];
        let From::Apart(own) = &fact.from else {
            continue;
        };
        let mut own = Sum {
            squares: own
                .squares
                .iter()
                .map(|s| Square {
                    by: s.by.clone(),
                    rows: s.rows.clone(),
                    form: s.form.clone(),
                })
                .collect(),
            zeros: own
                .zeros
                .iter()
                .map(|z| Zeros {
                    by: z.by.clone(),
                    rows: z.rows.clone(),
                })
                .collect(),
        };
        renumbered(&mut own);
        let top = tree(&fact.poly, 0);
        let (by, degree) = measure(&Tree::both('-', &top, &Tree::Unknown(3)), &[]);
        let own = known.data((&by.into(), degree), &own.squares, &own.zeros, &mut every)?;
        let (more, scale) = split(&own.size)?;
        most = most.max(more);
        apart.push(format!(
            "({}, {scale}, [{}], [{}])",
            top.data(),
            own.squares,
            own.zeros
        ));
    }
    let trees = |list: Vec<&Poly>| {
        let all: Vec<_> = list.into_iter().map(|p| tree(p, 0).data()).collect();
        all.join(", ")
    };
    let rows: Vec<&Poly> = (order.iter().map(|i| &typical.facts[*i]))
        .filter(|f| matches!(f.from, From::Row))
        .map(|f| &f.poly)
        .collect();
    let flat: Vec<&Poly> = equal.iter().map(|i| &typical.equal[*i]).collect();
    let mixed = order.iter().filter_map(|i| match &typical.facts[*i].from {
        From::Mixed(a, b) => Some(format!("({a}, {b})")),
        _ => None,
    });
    let mixed = mixed.collect::<Vec<_>>().join(", ");
    let tables: Vec<_> = lists.iter().map(Table::data).collect();
    let top = lists.iter().map(|t| t.zone).max().unwrap_or(0);
    let data = format!(
        "def places : Places := {}\ndef average : Tree := {}
def typical : Pair := ⟨[{}], [{}], [{mixed}], [{}], [{}], {top}, {most}, {scale}, [{}], [{}]⟩\n",
        elements.data(),
        average.data(),
        trees(rows.clone()),
        trees(flat.clone()),
        apart.join(", "),
        tables.join(", "),
        main.squares,
        main.zeros,
    );

    // Where each pair has these rows, and by which factor.
    let mut size = 1;
    let mut lines = String::new();
    let mut found = vec![];
    for (rows, places) in [(rows, &places[0]), (flat, &places[1])] {
        let mut seen: Vec<usize> = vec![];
        let mut all = vec![];
        for p in rows {
            let mut own = vec![];
            for list in places {
                let (k, by) = list.get(p).ok_or(BAD)?;
                let at = seen.iter().position(|s| s == k).unwrap_or(seen.len());
                if at == seen.len() {
                    seen.push(*k);
                }
                let (unit, degree) = measure(&given[*k].tree, &[]);
                size = size.max(degree);
                let by = (by * Q::from_integer(unit)).recip();
                own.push(format!("({at}, {}, {})", by.numer(), by.denom() - 1));
            }
            let of = |i: usize| (Int::one(), if (1..4).contains(&i) { 2 } else { 1 });
            let of: Vec<_> = (0..super::WIDTH).map(of).collect();
            size = size.max(measure(&tree(p, 0), &of).1);
            all.push(format!("[{}]", own.join(", ")));
        }
        found.push((seen, format!("[{}]", all.join(", "))));
    }
    let context = point(&question_names(last.question));
    for (name, says, (seen, _)) in [
        ("low", "0 ≤ t.val", &found[0]),
        ("flat", "t.val", &found[1]),
    ] {
        let names: Vec<_> = seen.iter().map(|k| given[*k].name.as_str()).collect();
        let end = if name == "flat" { " = 0" } else { "" };
        let shown = seen.iter().rfold("no_rows".to_string(), |all, k| {
            format!("(row {} {all})", given[*k].proof)
        });
        lines += &format!(
            "    have {name} : All (fun t : Tree => {says} {context}{end}) [{}] := {shown}\n",
            names.join(", ")
        );
    }
    let (d, others) = (last.dimension, n - 2);
    lines += &format!(
        "    have total := places.sum_nonneg (d := {d}) (n := {others}) (f := average) (p := typical) (by decide +kernel)
      (B := {}) (a := {}) (b := {}) (by decide +kernel) low flat\n",
        size + 1,
        found[0].1,
        found[1].1
    );
    let of = |i: usize| (Int::one(), if (1..4).contains(&i) { 2 } else { 1 });
    let of: Vec<_> = (0..super::WIDTH).map(of).collect();
    let (by, degree) = measure(&average, &of);
    let own = Known {
        names: question_names(last.question),
        least: vec![Some(Row {
            tree: format!("(places.total {d} {n} average)"),
            proof: "total".into(),
            by: by.into(),
            degree,
            poly: Poly::default(),
        })],
        ..Known::default()
    };
    let square = Square {
        by: last.by,
        rows: vec![0],
        form: Poly::constant(Q::one()),
    };
    let gap = Tree::both('-', &last.question.target, &last.question.best);
    let (by, degree) = measure(&gap, &[]);
    let shown = own.show(last.better, (&by.into(), degree), &[square], &[], false)?;
    lines += &format!("    have g := le {shown}\n    exact g\n");
    let script = last.question.opening("h")? + &last.question.shown();
    let script = if last.absurd {
        let names = &last.question.numbers.names;
        let sides = [&last.question.target, &last.question.best];
        let [a, b] = [sides[0].flat(names)?, sides[1].text(names)?];
        let (a, b) = if last.better.starts_with("(.sub best") {
            (a, b)
        } else {
            (b, a)
        };
        format!("{script}    rcases Std.le_total (a := {a}) (b := {b}) with g | aimed\n    · exact g\n{lines}")
    } else {
        script + &lines
    };
    Ok(Part { data, script })
}

/// The names of all unknowns of the question.
fn question_names(question: &Question) -> Vec<(usize, String)> {
    question.names.iter().cloned().enumerate().collect()
}
