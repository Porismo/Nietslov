//! Bounds on averages as Lean source. Rows, squares and tables of a typical
//! pair make up the objective, and `lean/Points.lean` adds up all pairs. The
//! same shows how many elements can be chosen, if only those count.
use super::{
    super::{
        crowd::{zonal, Crowd, Whole},
        many, sign, spend,
        wide::{pair, Wide},
        Many,
    },
    common, example, irrational, matrix, measure, named, parts, point, rational, refused, split,
    symmetric, theorem, tree, value, Field, Kind, Known, Monomial, Part, Poly, Question, Rationals,
    Ring, Row, Square, Squares, Tree, Zeros, BAD, ROOTS, WIDTH,
};
use crate::{
    goal::{Goal, PointTable},
    Int, Rational as Q, Result,
};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const CHECKER: &str = include_str!("../lean/Points.lean");

/// The elements of the question. The checker counts the unknowns of a pair as
/// 4a for number a of all, 4a + 1 and 4a + 2 for number a of the first and the
/// second element, and 4a + 3 for number a of the pair. The first numbers of
/// elements and pairs are squared lengths and dot products.
struct Elements<'a> {
    whole: &'a Whole,
    points: &'a [Vec<usize>],
    all: Vec<usize>,
}

impl Elements<'_> {
    fn between(&self, i: usize, j: usize) -> &[usize] {
        let own = self.whole.shared.get(&(i.min(j), i.max(j)));
        own.map_or(&[], |x| x)
    }

    /// The pairs in the order of the checker.
    fn pairs(&self) -> impl Iterator<Item = (usize, usize)> {
        (0..self.points.len()).flat_map(|i| (0..i).map(move |j| (i, j)))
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
        let between = self.between(i, j).iter().enumerate();
        out.extend(between.map(|(a, x)| (*x, 4 * (a + 1) + 3)));
        out
    }

    /// Where the unknowns stand, as data for the checker.
    fn data(&self) -> String {
        let between: Vec<_> = self.pairs().map(|(i, j)| self.between(i, j)).collect();
        let (all, points, own) = (&self.all, self.points, &self.whole.numbers);
        format!("def places : Places := ⟨{all:?}, {points:?}, {own:?}, {between:?}⟩\n")
    }
}

/// The same polynomial for a typical pair, if it has no other unknowns.
fn typical(p: &Wide, to: &HashMap<usize, usize>) -> Option<Poly> {
    let mut out = Poly::default();
    for (m, c) in &p.0 {
        let power =
            |n: Monomial, (i, k): &(usize, u32)| Some(n.times(Monomial::power(*to.get(i)?, *k)));
        out.add(m.iter().try_fold(Monomial::ONE, power)?, c.clone());
    }
    Some(out)
}

/// The same polynomial with other numbers for its unknowns.
fn renamed(p: &Poly, to: impl Fn(usize) -> usize) -> Poly {
    let power = |n: Monomial, (i, k)| n.times(Monomial::power(to(i), k));
    let own = |m: &Monomial| m.powers().fold(Monomial::ONE, power);
    Poly(p.0.iter().map(|(m, c)| (own(m), c.clone())).collect())
}

/// The other order of the two elements.
fn swapped(p: &Poly) -> Poly {
    renamed(p, |i| match i % 4 {
        1 => i + 1,
        2 => i - 1,
        _ => i,
    })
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
            let power = Poly::term(Monomial::power(x, k - 1), Q::one());
            times.combine(&last.times(&power), &Q::one());
        }
    }
    (times, last)
}

/// x - c.
fn less(x: usize, c: &Q) -> Poly {
    Poly::unknown(x).minus(&Poly::constant(c.clone()))
}

fn half() -> Q {
    Q::new(1.into(), 2.into())
}

/// A row that the theorem has as a premise.
struct Given {
    tree: Tree,
    name: String,
    proof: String,
    equal: bool,
}

/// The rows of one pair as those of a typical pair: the row of the question
/// that is a multiple of each, and the factor.
type Places = BTreeMap<Poly, (usize, Q)>;

/// The question as rows of the pairs of its elements.
struct Pairs<'a> {
    question: &'a Question,
    elements: Elements<'a>,
    dimension: usize,
    /// The rows, and the same in dot products and numbers.
    given: Vec<Given>,
    rows: Vec<Option<Wide>>,
    /// Rows and equations of every pair.
    places: [Vec<Places>; 2],
}

impl<'a> Pairs<'a> {
    /// `aimed` says that the objective is no better than the best value.
    fn new(
        q: &Many,
        whole: &'a Whole,
        question: &'a Question,
        aimed: bool,
        left: &mut usize,
    ) -> Result<Self> {
        let known = |g: &usize| whole.s.names.iter().position(|n| *n == q.crowd.s.names[*g]);
        let all = q.crowd.globals.iter().map(known).collect::<Option<_>>();
        let elements = Elements {
            whole,
            points: &whole.points.as_ref().ok_or(BAD)?.0,
            all: all.ok_or(BAD)?,
        };
        let mut given = vec![];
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
        let mut out = Self {
            question,
            elements,
            dimension: q.crowd.dimension,
            given,
            rows: vec![],
            places: [vec![], vec![]],
        };
        if aimed {
            let ([_, name], [a, b]) = (out.gaps(), out.sides());
            out.given.push(Given {
                tree: Tree::both('-', a, b),
                name: name.into(),
                proof: "(gap aimed)".into(),
                equal: false,
            });
        }
        for g in &out.given {
            out.rows.push(out.dots(&g.tree, left)?);
        }
        for (i, j) in out.elements.pairs() {
            let to = out.elements.numbers(i, j);
            let mut own = [Places::new(), Places::new()];
            for (k, (row, g)) in out.rows.iter().zip(&out.given).enumerate() {
                spend(left, 1)?;
                let p = row.as_ref().and_then(|p| typical(p, &to));
                let Some(p) = p.filter(|p| p.degree() > 0) else {
                    continue;
                };
                let (form, by) = super::whole(&p);
                if g.equal {
                    let other = form.scaled(&-Q::one());
                    own[1].entry(other).or_insert((k, -by.clone()));
                }
                own[usize::from(g.equal)].entry(form).or_insert((k, by));
            }
            let [least, equal] = own;
            out.places[0].push(least);
            out.places[1].push(equal);
        }
        Ok(out)
    }

    /// The objective and the best value, the smaller one first.
    fn sides(&self) -> [&Tree; 2] {
        let q = self.question;
        match q.task {
            Goal::Maximum => [&q.target, &q.best],
            _ => [&q.best, &q.target],
        }
    }

    /// How much worse the objective is than the best value, and how much
    /// better, for the checker.
    fn gaps(&self) -> [&'static str; 2] {
        let gaps = ["(.sub objective best)", "(.sub best objective)"];
        match self.question.task {
            Goal::Maximum => [gaps[1], gaps[0]],
            _ => gaps,
        }
    }

    fn names(&self) -> Vec<(usize, String)> {
        self.question.names.iter().cloned().enumerate().collect()
    }

    fn polynomial(&self, t: &Tree, left: &mut usize) -> Result<Wide> {
        let all: Vec<_> = (0..self.question.names.len()).map(Wide::unknown).collect();
        value(t, &all, left)
    }

    /// An expression of the question in dot products and numbers.
    fn dots(&self, t: &Tree, left: &mut usize) -> Result<Option<Wide>> {
        let p = self.polynomial(t, left)?;
        let w = self.elements.whole;
        w.s.dots(&p, w.points.as_ref().ok_or(BAD)?, left)
    }

    /// The rows that every pair has, or the equations with one of their signs.
    fn shared(&self, side: usize) -> Vec<Poly> {
        let all = &self.places[side];
        let every = |p: &Poly| all.iter().all(|own| own.contains_key(p));
        let first = all[0].iter();
        let first = first.filter(|(p, (_, by))| by.is_positive() && every(p));
        first.map(|x| x.0.clone()).collect()
    }

    /// The objective of a typical pair, as the mean of both orders. The mean
    /// over all pairs is the objective of the question.
    fn objective(&self, left: &mut usize) -> Result<Poly> {
        let n = self.elements.points.len();
        let to = self.elements.numbers(1, 0);
        let p = self.dots(&self.question.target, left)?.ok_or(BAD)?;
        let mut own = Poly::default();
        for (m, c) in p.0 {
            let Some(p) = typical(&Wide([(m, c)].into()), &to) else {
                continue;
            };
            let has = |side: usize| (0..WIDTH).any(|i| i % 4 == side && p.uses(i));
            let by = match (has(1), has(2), has(3)) {
                (false, false, false) => Q::one(),
                (true, false, false) | (false, true, false) => Q::new(n.into(), 2.into()),
                _ => Q::from_integer((n * (n - 1) / 2).into()),
            };
            own.combine(&p, &by);
        }
        let mut both = own.clone();
        both.combine(&swapped(&own), &Q::one());
        Ok(both.scaled(&half()))
    }

    /// The last step: the gap to the best value is the sum of these facts with
    /// their factors.
    fn last(&self, facts: Vec<(Row, Q)>) -> Result<String> {
        let one = |(i, (_, by)): (usize, &(Row, Q))| Square {
            by: by.clone(),
            rows: vec![i],
            form: Poly::constant(Q::one()),
        };
        let squares: Vec<_> = facts.iter().enumerate().map(one).collect();
        let known = Known {
            names: self.names(),
            least: facts.into_iter().map(|f| Some(f.0)).collect(),
            ..Known::default()
        };
        let [a, b] = self.sides();
        let (by, degree) = measure(&Tree::both('-', b, a), &[]);
        let gap = self.gaps()[0];
        let shown = known.show(gap, (&by.into(), degree), &squares, &[], false)?;
        Ok(format!("    have g := le {shown}\n    exact g\n"))
    }
}

/// A fact that the checker states itself, for the last step.
fn found(tree: String, name: &str, (by, degree): (Int, u64)) -> Row {
    Row {
        tree,
        proof: name.into(),
        by: by.into(),
        degree,
        poly: Poly::default(),
    }
}

/// Products of facts and multiples of equations with this sum.
#[derive(Clone, Default)]
struct Sum {
    squares: Vec<Square>,
    zeros: Vec<Zeros>,
}

impl Sum {
    fn scale(&mut self, by: &Q) {
        self.squares.iter_mut().for_each(|s| s.by *= by);
        (self.zeros.iter_mut()).for_each(|z| z.by = z.by.scaled(by));
    }

    fn of(square: Square) -> Self {
        Self {
            squares: vec![square],
            zeros: vec![],
        }
    }
}

/// A multiple of one fact, or a number.
fn single(by: Q, fact: Option<usize>) -> Square {
    Square {
        by,
        rows: fact.into_iter().collect(),
        form: Poly::constant(Q::one()),
    }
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

/// The unknowns of a pair that mark the two elements.
const MARKS: [usize; 2] = [5, 6];

/// A typical pair with all that is known about it.
struct Typical<'a> {
    /// The names in a certificate, and the checker's number of each.
    names: &'a [String],
    place: Vec<usize>,
    /// The rows and equations that a certificate counts.
    least: Vec<Poly>,
    zero: Vec<Poly>,
    /// What equations fix: lengths, and the marks of chosen elements.
    fixed: Vec<(usize, Q)>,
    facts: Vec<Fact>,
    equal: Vec<Poly>,
}

impl<'a> Typical<'a> {
    fn new(crowd: &'a Crowd, pairs: &Pairs, chosen: bool) -> Result<Self> {
        let ([kind], Some((Some(dot), between))) = (&crowd.kinds[..], crowd.dots.get(&(0, 0)))
        else {
            return Err(refused("a bound on averages of several kinds"));
        };
        let mut place = vec![None; crowd.s.names.len()];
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
        if side != 2 || place.iter().any(|p| *p >= WIDTH) {
            return Err(refused("a bound with so many unknowns"));
        }
        let marks = MARKS.iter().filter(|_| chosen);
        let marks: Vec<_> = marks.map(|x| (*x, Q::one())).collect();
        let own = |p: &Poly| {
            let p = renamed(p, |i| place[i]);
            marks.iter().fold(p, |p, (x, c)| divided(&p, *x, c).1)
        };
        let least = crowd.s.least.iter().map(own).collect();
        // An equation of a mark says nothing about elements that are chosen.
        let zero = crowd.s.equal.iter().map(own);
        let zero = zero.filter(|p| !(chosen && p.is_zero())).collect();
        let row = |poly| Fact {
            poly,
            from: From::Row,
        };
        let mut facts: Vec<_> = pairs.shared(0).into_iter().map(row).collect();
        let [r, s, t] = [1, 2, 3].map(Poly::unknown);
        facts.push(Fact {
            poly: r.times(&s).minus(&t.times(&t)),
            from: From::Lengths,
        });
        let mut equal = pairs.shared(1);
        equal.extend(marks.iter().map(|(x, c)| less(*x, c)));
        let lengths = kind.norm.iter().zip([1, 2]);
        let lengths = lengths.filter_map(|(c, x)| Some((x, rational(c.as_ref()?)?)));
        let mut out = Self {
            names: &crowd.s.names,
            least,
            zero,
            fixed: lengths.chain(marks).collect(),
            facts,
            equal,
            place,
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

    /// A polynomial of the certificate.
    fn read(&self, p: &str) -> Result<Poly> {
        Ok(renamed(&Poly::read(p, self.names)?, |i| self.place[i]))
    }

    /// The value where the fixed unknowns have their numbers.
    fn level(&self, p: &Poly) -> Poly {
        let own = |p: Poly, (x, c): &(usize, Q)| divided(&p, *x, c).1;
        self.fixed.iter().fold(p.clone(), own)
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

    /// Facts and equations that make up a row, but for multiples of the
    /// equations that fix unknowns.
    fn row(&mut self, i: usize) -> Result<Sum> {
        let p = self.least.get(i).ok_or(BAD)?.clone();
        if let Some((fact, k)) = self.fact(&p) {
            return Ok(Sum::of(single(k.recip(), Some(fact))));
        }
        if let Some(own) = self.inverse(&p) {
            return Ok(own);
        }
        // Radon's theorem: the row comes from one with a dot product.
        let dot = Monomial::power(3, 1);
        for k in 0..i {
            let mut rest = self.least[k].clone();
            let a = -rest.get(dot);
            rest.add(dot, a.clone());
            if !a.is_positive() || rest != p {
                continue;
            }
            let mut sum = self.row(k)?;
            sum.scale(&a.recip());
            let poly = p.scaled(&a.recip());
            self.complete(poly.minus(&Poly::unknown(3)), &mut sum)?;
            let from = From::Apart(sum);
            self.facts.push(Fact { poly, from });
            return Ok(Sum::of(single(a, Some(self.facts.len() - 1))));
        }
        Err(refused("a row of another form"))
    }

    /// An unknown x whose product with a squared length is one. It is the
    /// square of x times this length.
    fn inverse(&mut self, p: &Poly) -> Option<Sum> {
        let (m, k) = p.0.iter().next().filter(|_| p.0.len() == 1)?;
        let x = m.powers().next().filter(|_| m.degree() == 1)?.0;
        let own = |e: &Poly| {
            let one = -e.get(Monomial::ONE);
            let side = |i| e.get(Monomial::power(x, 1).times(Monomial::power(i, 1)));
            let sides = [1, 2, 3].map(side);
            let known = sides.iter().filter(|c| !c.is_zero()).count();
            (!one.is_zero() && known + 1 == e.0.len()).then(|| sides.map(|c| c / &one))
        };
        let mut all = self.equal.iter().enumerate();
        let (at, [a, b, c]) = all.find_map(|(i, e)| Some((i, own(e)?)))?;
        let form = Poly::unknown(x);
        let mut squares = vec![];
        let mut rest = b;
        if a.is_positive() {
            // a |x|^2 + c <x, y> is part of the square of 2 a x + c y.
            let (u, four) = (&a + &a, Q::from_integer(4.into()) * &a);
            let unit = Q::from_integer(common([&u, &c]));
            rest -= &c * &c / &four;
            let fact = self.mixed((&u * &unit).to_integer(), (&c * &unit).to_integer());
            squares.push(((&unit * &unit * four).recip(), fact));
        }
        if rest.is_negative() {
            return None;
        }
        if rest.is_positive() {
            squares.push((rest, self.mixed(Int::zero(), Int::one())));
        }
        let square = |(by, fact): (Q, usize)| Square {
            form: form.clone(),
            ..single(by * k, Some(fact))
        };
        let by = form.scaled(&(k / self.equal[at].get(Monomial::ONE)));
        Some(Sum {
            squares: squares.into_iter().map(square).collect(),
            zeros: vec![Zeros { by, rows: vec![at] }],
        })
    }

    fn product(&self, s: &Square) -> Poly {
        let own = |p: Poly, i: &usize| p.times(&self.facts[*i].poly);
        s.rows.iter().fold(s.form.times(&s.form).scaled(&s.by), own)
    }

    /// What a sum leaves of a polynomial is a multiple of the equations that
    /// fix unknowns. They complete the sum.
    fn complete(&self, mut rest: Poly, sum: &mut Sum) -> Result<()> {
        for s in &sum.squares {
            rest.combine(&self.product(s), &-Q::one());
        }
        for z in &sum.zeros {
            rest.combine(&z.by.times(&self.equal[z.rows[0]]), &-Q::one());
        }
        for (x, c) in &self.fixed {
            let (by, more) = divided(&rest, *x, c);
            rest = more;
            if by.is_zero() {
                continue;
            }
            let mut all = self.equal.iter().enumerate();
            let at = all.find_map(|(i, e)| Some((i, super::ratio(e, &less(*x, c))?)));
            let (i, k) = at.ok_or_else(|| refused("a length of another form"))?;
            let by = by.scaled(&k.recip());
            sum.zeros.push(Zeros { by, rows: vec![i] });
        }
        rest.is_zero().then_some(()).ok_or_else(|| BAD.into())
    }

    /// The products of two sums.
    fn times(&self, a: &Sum, b: &Sum) -> Sum {
        let mut out = Sum::default();
        // a b = (A + U)(B + V) = A B + A V + U (B + V)
        let (mut full, mut other) = (Poly::default(), Poly::default());
        for s in &a.squares {
            full.combine(&self.product(s), &Q::one());
            out.squares.extend(b.squares.iter().map(|t| Square {
                by: &s.by * &t.by,
                rows: [&s.rows[..], &t.rows].concat(),
                form: s.form.times(&t.form),
            }));
        }
        for s in &b.squares {
            other.combine(&self.product(s), &Q::one());
        }
        let times = |z: &Zeros, by: &Poly| Zeros {
            by: z.by.times(by),
            rows: z.rows.clone(),
        };
        for z in &b.zeros {
            other.combine(&z.by.times(&self.equal[z.rows[0]]), &Q::one());
            out.zeros.push(times(z, &full));
        }
        out.zeros.extend(a.zeros.iter().map(|z| times(z, &other)));
        out
    }

    /// The mean of a sum and the same for the other order.
    fn even(&mut self, sum: Sum) -> Result<Sum> {
        let mut out = Sum::default();
        for s in sum.squares {
            let mut other = Square {
                form: swapped(&s.form),
                ..single(s.by.clone(), None)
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
            let sorted = |l: &[usize]| l.iter().copied().collect::<BTreeSet<_>>();
            let form = other.form == s.form || other.form == s.form.scaled(&-Q::one());
            if form && s.by == other.by && sorted(&s.rows) == sorted(&other.rows) {
                out.squares.push(s);
                continue;
            }
            for s in [s, other] {
                let by = s.by * half();
                out.squares.push(Square { by, ..s });
            }
        }
        for z in sum.zeros {
            let other = swapped(&self.equal[z.rows[0]]);
            let (i, k) = self.equation(&other).ok_or(BAD)?;
            let by = swapped(&z.by).scaled(&(half() / k));
            out.zeros.push(Zeros { by, rows: vec![i] });
            let by = z.by.scaled(&half());
            out.zeros.push(Zeros { by, ..z });
        }
        Ok(out)
    }

    /// The proof of a certificate about `n` elements that this is not negative
    /// on average. If it also uses the row over all pairs with the number
    /// `aimed`, that holds for a multiple.
    fn proof(
        &mut self,
        proof: &Squares,
        f: Poly,
        (n, dimension): (usize, usize),
        aimed: Option<usize>,
        left: &mut usize,
    ) -> Result<Proof> {
        let mut sum = Sum::default();
        for (i, by) in &proof.equations {
            let e = self.zero.get(*i).ok_or(BAD)?;
            let (at, k) = self.equation(e).ok_or(BAD)?;
            let by = self.read(by)?.scaled(&k.recip());
            sum.zeros.push(Zeros { by, rows: vec![at] });
        }
        for block in &proof.squares {
            let own = parts(block, self.names, left)?.ok_or_else(irrational)?;
            let mut rows = Sum::of(single(Q::one(), None));
            for r in &block.rows {
                let own = self.row(*r)?;
                rows = self.times(&rows, &own);
            }
            for (s, _) in own {
                let form = renamed(&s.form, |i| self.place[i]);
                let rows = self.times(
                    &Sum::of(Square {
                        form,
                        ..single(s.by, None)
                    }),
                    &rows,
                );
                sum.squares.extend(rows.squares);
                sum.zeros.extend(rows.zeros);
            }
        }
        let mut tables: Vec<Table> = vec![];
        let mut times = Q::one();
        for t in &proof.averages.as_ref().ok_or(BAD)?.tables {
            let read = |b: &Vec<(usize, String)>| match &b[..] {
                [(0, p)] => self.read(p),
                _ => Err(refused("a bound on averages of several kinds")),
            };
            let basis = t.basis.iter().map(read).collect::<Result<Vec<_>>>()?;
            let gram = symmetric(&t.gram, basis.len(), self.names)?;
            let gram = matrix(&gram, rational).ok_or_else(irrational)?;
            if t.row.is_some() {
                // The row says that the objective is no better than the value.
                let one = basis.iter().map(rational).collect::<Option<Vec<_>>>();
                let one = one.filter(|_| t.row == aimed);
                let one = one.ok_or_else(|| refused("a bound with sums over all elements"))?;
                for (line, a) in gram.iter().zip(&one) {
                    let own = line.iter().zip(&one).map(|(g, b)| g * a * b);
                    times = own.fold(times, |s, x| s + x);
                }
                continue;
            }
            for (by, row) in split(&Rationals, gram, left)? {
                let mut factor = Poly::default();
                row.iter()
                    .zip(&basis)
                    .for_each(|(c, b)| factor.combine(b, c));
                if t.zone == 0 {
                    // There a number stands for itself, not for a sum.
                    let one = factor.get(Monomial::ONE);
                    let share = &one / Q::from_integer(n.into());
                    factor.add(Monomial::ONE, share - one);
                }
                tables.push(Table {
                    by: by * Q::new(n.into(), 2.into()),
                    zone: t.zone,
                    factor,
                });
            }
        }
        let f = f.scaled(&times);
        let mut sum = self.even(sum)?;
        let mut rest = f.clone();
        for t in &tables {
            rest.combine(&t.share(dimension, n - 1), &-Q::one());
        }
        self.complete(rest, &mut sum)?;
        Ok(Proof {
            f,
            times,
            tables,
            sum,
        })
    }
}

/// A multiple of a zonal polynomial of all pairs, with a factor for each
/// element.
struct Table {
    by: Q,
    zone: u32,
    /// For the first element of a pair.
    factor: Poly,
}

impl Table {
    fn data(&self) -> String {
        // Here number a of all is 2a, and that of the element 2a + 1.
        let factor = renamed(&self.factor, |i| i / 4 * 2 + i % 4);
        let (a, m) = (self.by.numer(), self.by.denom() - 1);
        format!("({a}, {m}, {}, {})", self.zone, tree(&factor, 0).data())
    }

    /// What it adds to a pair.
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

    /// The measure of the tree that the checker makes of it.
    fn measure(&self, dimension: usize) -> (Int, u64) {
        let mut zone = [Int::one(), Int::one()];
        for k in 1..self.zone as usize {
            let [a, b] = zone;
            let next = a.lcm(&b) * Int::from(k + dimension - 2);
            zone = [b, next];
        }
        let (by, degree) = measure(&tree(&self.factor, 0), &[]);
        let by = self.by.denom() * &by * &by * &zone[1];
        (by, 2 * degree + u64::from(self.zone))
    }
}

/// The identity of a typical pair: f is the sum of the tables, the squares and
/// the multiples of equations.
struct Proof {
    f: Poly,
    /// The factor that the row over all pairs brings.
    times: Q,
    tables: Vec<Table>,
    sum: Sum,
}

impl Proof {
    fn scale(&mut self, by: &Q) {
        self.f = self.f.scaled(by);
        self.tables.iter_mut().for_each(|t| t.by *= by);
        self.sum.scale(by);
    }

    /// The proof as data for the checker, and the rows and equations of the
    /// question that it uses.
    fn data(
        &self,
        typical: &Typical,
        dimension: usize,
        chosen: bool,
    ) -> Result<(String, [Vec<Poly>; 2])> {
        let facts = &typical.facts;
        let class = |i: &usize| match facts[*i].from {
            From::Row => 0,
            From::Lengths => 1,
            From::Mixed(..) => 2,
            From::Apart(_) => 3,
        };
        // Only the facts that count, in the order of the checker.
        let always = (0..facts.len()).filter(|i| class(i) == 1);
        let mut order: BTreeSet<_> = always.map(|i| (1, i)).collect();
        let mut equal = BTreeSet::new();
        let mut open = vec![&self.sum];
        while let Some(sum) = open.pop() {
            equal.extend(sum.zeros.iter().map(|z| z.rows[0]));
            for i in sum.squares.iter().flat_map(|s| &s.rows) {
                if order.insert((class(i), *i)) {
                    if let From::Apart(more) = &facts[*i].from {
                        open.push(more);
                    }
                }
            }
        }
        // The checker itself adds the equations of the marks.
        let marks = if chosen { MARKS.len() } else { 0 };
        let count = typical.equal.len();
        equal.extend(count - marks..count);
        let order: Vec<usize> = order.into_iter().map(|x| x.1).collect();
        let equal: Vec<usize> = equal.into_iter().collect();
        let row = |p: &Poly| Some(found(String::new(), "", measure(&tree(p, 0), &[])));
        let known = Known {
            least: order.iter().map(|i| row(&facts[*i].poly)).collect(),
            zero: equal.iter().map(|i| row(&typical.equal[*i])).collect(),
            ..Known::default()
        };
        let mut every = [order.len(), equal.len()].map(|n| (0..n).map(|i| (i, i)).collect());
        let mut shown = |(by, degree): (Int, u64), sum: &Sum| -> Result<_> {
            let at = |all: &[usize], i: &usize| all.iter().position(|x| x == i).unwrap_or(0);
            let mut sum = sum.clone();
            for s in &mut sum.squares {
                s.rows.iter_mut().for_each(|r| *r = at(&order, r));
            }
            for z in &mut sum.zeros {
                z.rows.iter_mut().for_each(|r| *r = at(&equal, r));
            }
            let own = known.data((&by.into(), degree), &sum.squares, &sum.zeros, &mut every)?;
            let (top, scale) = own.size.split_once(' ').ok_or(BAD)?;
            let top: u64 = top.parse().map_err(|_| BAD)?;
            let lists = format!("[{}], [{}]", own.squares, own.zeros);
            Ok((top, scale.to_string(), lists))
        };
        let all = self.tables.iter().map(|t| t.measure(dimension));
        let all = all.fold(measure(&tree(&self.f, 0), &[]), |a, b| {
            (a.0.lcm(&b.0), a.1.max(b.1))
        });
        let (mut size, scale, main) = shown(all, &self.sum)?;
        let (mut mixed, mut apart) = (vec![], vec![]);
        for i in &order {
            let Fact { poly, from } = &facts[*i];
            match from {
                From::Mixed(a, b) => mixed.push(format!("({a}, {b})")),
                From::Apart(sum) => {
                    let top = tree(poly, 0);
                    let (by, degree) = measure(&top, &[]);
                    let (most, scale, lists) = shown((by, degree.max(1)), sum)?;
                    size = size.max(most);
                    apart.push(format!("({}, {scale}, {lists})", top.data()));
                }
                From::Row | From::Lengths => {}
            }
        }
        let least = order.iter().filter(|i| class(i) == 0);
        let least: Vec<_> = least.map(|i| facts[*i].poly.clone()).collect();
        let zero = equal[..equal.len() - marks].iter();
        let zero: Vec<_> = zero.map(|i| typical.equal[*i].clone()).collect();
        let trees = |all: &[Poly]| all.iter().map(|p| tree(p, 0).data()).collect::<Vec<_>>();
        let tables = self.tables.iter().map(Table::data).collect();
        let lists = [trees(&least), trees(&zero), mixed, apart, tables];
        let lists = lists.map(|l| format!("[{}], ", l.join(", "))).concat();
        let top = self.tables.iter().map(|t| t.zone).max().unwrap_or(0);
        let data = format!("def typical : Pair := ⟨{lists}{top}, {size}, {scale}, {main}⟩\n");
        Ok((data, [least, zero]))
    }
}

/// The rows of the question that a proof uses, in this order, and a number
/// above their degrees.
struct Used<'a> {
    pairs: &'a Pairs<'a>,
    rows: [Vec<usize>; 2],
    size: u64,
}

impl Used<'_> {
    /// The place of a row that is `by` times something, and the inverse.
    fn place(&mut self, side: usize, k: usize, by: &Q) -> String {
        let rows = &mut self.rows[side];
        let at = rows.iter().position(|x| *x == k).unwrap_or(rows.len());
        if at == rows.len() {
            rows.push(k);
        }
        let (unit, degree) = measure(&self.pairs.given[k].tree, &[]);
        self.size = self.size.max(degree + 1);
        let by = (by * Q::from_integer(unit)).recip();
        format!("({at}, {}, {})", by.numer(), by.denom() - 1)
    }

    /// Where every pair has these rows or equations.
    fn places(&mut self, side: usize, rows: &[Poly]) -> Result<String> {
        // Lengths and dot products are of degree two.
        let of = |i: usize| (Int::one(), if (1..4).contains(&i) { 2 } else { 1 });
        let of: Vec<_> = (0..WIDTH).map(of).collect();
        let mut all = vec![];
        for p in rows {
            self.size = self.size.max(measure(&tree(p, 0), &of).1 + 1);
            let mut own = vec![];
            for list in &self.pairs.places[side] {
                let (k, by) = list.get(p).ok_or(BAD)?;
                own.push(self.place(side, *k, by));
            }
            all.push(format!("[{}]", own.join(", ")));
        }
        Ok(format!("[{}]", all.join(", ")))
    }

    fn names(&self, side: usize) -> String {
        let all = self.rows[side].iter();
        let all: Vec<_> = all.map(|k| self.pairs.given[*k].name.as_str()).collect();
        format!("[{}]", all.join(", "))
    }

    /// The rows as facts of the theorem.
    fn text(&self) -> String {
        let context = point(&self.pairs.names());
        let line = |side: usize, name: &str, says: String| {
            let shown = (self.rows[side].iter()).rfold("no_rows".to_string(), |all, k| {
                format!("(row {} {all})", self.pairs.given[*k].proof)
            });
            let names = self.names(side);
            format!("    have {name} : All (fun t : Tree => {says}) {names} := {shown}\n")
        };
        line(0, "low", format!("0 ≤ t.val {context}"))
            + &line(1, "flat", format!("t.val {context} = 0"))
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
/// The points come in this order, so the first one lies on the first axis.
fn coordinates(
    field: &mut Field,
    mut a: Vec<Vec<Poly>>,
    order: &[usize],
    dimension: usize,
    left: &mut usize,
) -> Result<Vec<Vec<Poly>>> {
    let mut out = vec![vec![Poly::default(); dimension]; a.len()];
    let mut axis = 0;
    for (at, &k) in order.iter().enumerate() {
        let Some(by) = field.inverted(&a[k][k], left)? else {
            continue;
        };
        let root = field.any_sqrt(&a[k][k]).filter(|_| axis < dimension);
        let root = root.ok_or_else(|| refused("this example"))?;
        let mut line = vec![Poly::default(); a.len()];
        for &i in &order[at..] {
            line[i] = field.product(&a[k][i], &by, left)?;
            out[i][axis] = field.product(&line[i], &root, left)?;
        }
        for &i in &order[at + 1..] {
            for &j in &order[at + 1..] {
                let less = field.product(&a[k][j], &line[i], left)?;
                a[i][j].combine(&less, &-Q::one());
            }
        }
        axis += 1;
    }
    Ok(out)
}

/// Turn all points so that the one on the first axis, with this squared
/// length, has this value there.
fn turn(
    field: &mut Field,
    points: &mut [Vec<Poly>],
    (length, value): (&Poly, &Q),
    left: &mut usize,
) -> Result<()> {
    let Some(by) = field.inverted(length, left)? else {
        return Ok(());
    };
    let rest = length.minus(&Poly::constant(value * value));
    let roots = [length, &rest].map(|p| field.any_sqrt(p));
    let [Some(root), Some(other)] = roots else {
        return Err(refused("this example"));
    };
    let unit = field.product(&root, &by, left)?;
    let (cos, sin) = (unit.scaled(value), field.product(&unit, &other, left)?);
    for x in points {
        let (a, b) = (x[0].clone(), x[1].clone());
        let mut times = |p: &Poly, q: &Poly| field.product(p, q, left);
        x[0] = times(&cos, &a)?.minus(&times(&sin, &b)?);
        x[1] = times(&sin, &a)?;
        x[1].combine(&times(&cos, &b)?, &Q::one());
    }
    Ok(())
}

/// The dot products of a table.
fn products(table: &PointTable, field: &mut Field) -> Result<Vec<Vec<Poly>>> {
    let mut read = |r: &Vec<String>| r.iter().map(|v| field.read(v)).collect();
    table.products.iter().map(&mut read).collect()
}

/// The values of these unknowns. A table names the coordinates of its points.
pub(super) fn values(
    names: &[String],
    example: &BTreeMap<String, String>,
    tables: &[PointTable],
    field: &mut Field,
    left: &mut usize,
) -> Result<Vec<Poly>> {
    let mut all = BTreeMap::new();
    for (name, v) in example {
        all.insert(name, field.read(v)?);
    }
    for table in tables {
        let order: Vec<usize> = (0..table.products.len()).collect();
        let own = products(table, field)?;
        let found = coordinates(field, own, &order, table.coordinates.len(), left)?;
        for (axis, names) in table.coordinates.iter().enumerate() {
            let own = found.iter().map(|x| x[axis].clone());
            all.extend(names.iter().zip(own));
        }
    }
    let own = |n: &String| all.get(n).cloned().ok_or_else(|| BAD.to_string());
    names.iter().map(own).collect()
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
    let products = products(table, field)?;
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
    // A row may fix one coordinate of one point.
    let fixed = q.pins.iter().find_map(|(name, value)| {
        let at = |x: &usize| names[*x] == *name;
        let place = |p: &Vec<usize>| p.iter().position(at);
        let mut all = points.iter().enumerate();
        all.find_map(|(i, p)| Some((i, place(p)?, value)))
    });
    let first = fixed.map_or(0, |f| f.0);
    let order = Vec::from_iter(
        [first]
            .into_iter()
            .chain((0..points.len()).filter(|i| *i != first)),
    );
    let length = products[first][first].clone();
    let mut found = coordinates(field, products, &order, q.crowd.dimension, left)?;
    if let Some((_, axis, value)) = fixed {
        turn(field, &mut found, (&length, value), left)?;
        found.iter_mut().for_each(|x| x.swap(0, axis));
    }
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
    let Some(whole) = &q.crowd.whole else {
        return Err(refused("a question about points as a whole"));
    };
    let mut field = named([proof])?;
    let best = field.read(best)?;
    let x = placed(&q, whole, point, tables, &proof.hidden, &mut field, left)?;
    let Some(worth) = rational(&best) else {
        return Err(refused("a bound on averages with an irrational value"));
    };
    let question = Question::new(&q.problem, &[], (&field, best), left)?;
    if question.names.len() != x.len() {
        return Err(refused("a bound with hidden unknowns"));
    }
    let shown = example(&question, &x, left)?;
    let part = match &averages.chosen {
        Some(choose) => {
            let margin = choose.margin.as_deref();
            chosen(&q, whole, &question, proof, (choose.count, margin), left)?
        }
        None => averaged(&q, whole, &question, &worth, proof, left)?,
    };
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
    let sign = sign(question.task);
    let crowd = q.crowd.aimed(&(worth * &sign));
    let absurd = crowd.s.least.len() > q.crowd.s.least.len();
    let pairs = Pairs::new(q, whole, question, absurd, left)?;
    let (n, d) = (pairs.elements.points.len(), pairs.dimension);
    let mut f = pairs.objective(left)?;
    f.add(Monomial::ONE, -worth);
    let mut typical = Typical::new(&crowd, &pairs, false)?;
    let aimed = (!absurd).then_some(q.crowd.means.len());
    let shown = typical.proof(proof, f.scaled(&sign), (n, d), aimed, left)?;
    let (data, [least, zero]) = shown.data(&typical, d, false)?;
    let mut used = Used {
        pairs: &pairs,
        rows: Default::default(),
        size: 2,
    };
    let [a, b] = [used.places(0, &least)?, used.places(1, &zero)?];
    let average = tree(&shown.f, 0);
    let data = format!(
        "{}def average : Tree := {}\n{data}",
        pairs.elements.data(),
        average.data()
    );
    let mut lines = used.text();
    lines += &format!(
        "    have total := places.sum_nonneg (d := {d}) (n := {}) (f := average) (p := typical) (by decide +kernel)
      (B := {}) (a := {a}) (b := {b}) (by decide +kernel) low flat\n",
        n - 2,
        used.size
    );
    let of = |i: usize| (Int::one(), if (1..4).contains(&i) { 2 } else { 1 });
    let of: Vec<_> = (0..WIDTH).map(of).collect();
    let total = format!("(places.total {d} {n} average)");
    let total = found(total, "total", measure(&average, &of));
    let by = (shown.times * Q::from_integer((n * (n - 1) / 2).into())).recip();
    lines += &pairs.last(vec![(total, by)])?;
    let script = question.opening("h")? + &question.shown();
    let script = if absurd {
        // Suppose that the objective is no better than the best value.
        let names = &question.numbers.names;
        let [a, b] = pairs.sides();
        let [a, b] = [a.flat(names)?, b.flat(names)?];
        format!("{script}    rcases Std.le_total (a := {a}) (b := {b}) with g | aimed\n    · exact g\n{lines}")
    } else {
        script + &lines
    };
    Ok(Part { data, script })
}

/// The proof that no choice of elements has a better sum of weights: at most
/// `count` can be chosen together, and these have the best weights.
fn chosen(
    q: &Many,
    whole: &Whole,
    question: &Question,
    proof: &Squares,
    (count, margin): (usize, Option<&str>),
    left: &mut usize,
) -> Result<Part> {
    let pairs = Pairs::new(q, whole, question, false, left)?;
    let (n, d) = (pairs.elements.points.len(), pairs.dimension);
    let marks = whole.numbers.iter().map(|own| own.first().copied());
    let marks: Vec<usize> = marks.collect::<Option<_>>().ok_or(BAD)?;
    let mut used = Used {
        pairs: &pairs,
        rows: Default::default(),
        size: 3,
    };
    let mut ones = vec![];
    for z in &marks {
        let (one, two) = (vec![(*z, 1)], vec![(*z, 2)]);
        let own = |p: &Wide| {
            let by = p.0.get(&two)?;
            (p.0.len() == 2 && p.0.get(&one) == Some(&-by)).then(|| by.clone())
        };
        let mut rows = pairs.rows.iter().zip(&pairs.given).enumerate();
        let at = rows.find_map(|(k, (p, g))| Some((k, own(p.as_ref().filter(|_| g.equal)?)?)));
        let (k, by) = at.ok_or(BAD)?;
        ones.push(used.place(1, k, &by));
    }
    let mut data = pairs.elements.data();
    data += &format!(
        "def marks : List (Nat × Int × Nat) := [{}]\n",
        ones.join(", ")
    );

    // Those with the best weights are better than a level, others are not.
    let target = pairs.polynomial(&question.target, left)?;
    let gain = |z: &usize| -> Q {
        let own = target.0.get(&vec![(*z, 1)]).cloned();
        -own.unwrap_or_default() * sign(question.task)
    };
    let gains: Vec<Q> = marks.iter().map(gain).collect();
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|a, b| gains[*b].cmp(&gains[*a]));
    let level = order.get(count).map(|i| gains[*i].clone());
    let level = level.filter(Q::is_positive).unwrap_or_default();
    let unit = Q::from_integer(common(gains.iter()));
    let mut weights = vec![String::new(); n];
    for (k, i) in order.iter().enumerate() {
        let more = (&gains[*i] - &level) * &unit;
        weights[*i] = if k < count {
            format!("(0, {more})")
        } else {
            format!("({}, 0)", -more)
        };
    }
    data += &format!(
        "def weights : List (Nat × Nat) := [{}]\n",
        weights.join(", ")
    );

    let mut few = String::new();
    if !level.is_zero() {
        let k = count.checked_sub(1).ok_or(BAD);
        if let Some(margin) = margin {
            let v = rational(&Field::default().read(margin)?).ok_or(BAD)?;
            let mut typical = Typical::new(&q.crowd, &pairs, true)?;
            let f = Poly::constant(-v.clone());
            let mut shown = typical.proof(proof, f, (count + 1, d), None, left)?;
            shown.scale(&v.recip());
            let (more, [least, zero]) = shown.data(&typical, d, true)?;
            data += &more;
            let [a, b] = [used.places(0, &least)?, used.places(1, &zero)?];
            few = format!(
                "    have few := places.count (d := {d}) (k := {}) (p := typical) (by decide +kernel)
      (a := {a}) (b := {b}) (by decide +kernel) ones low flat\n",
                k?
            );
        } else {
            few = limited(&pairs, &marks, count)?;
        }
    }
    let mut lines = used.text();
    lines += &format!(
        "    have ones : places.marks {} {} marks {n} = true := by decide +kernel\n{few}    have gains := places.gains_nonneg ones flat weights\n",
        used.names(1),
        used.size
    );
    let own = found(
        format!("(places.gains {n} weights)"),
        "gains",
        (Int::one(), 1),
    );
    let mut facts = vec![(own, unit.recip())];
    if !few.is_empty() {
        let own = found(format!("(places.rest {n} {count})"), "few", (Int::one(), 1));
        facts.push((own, level));
    }
    let script = question.opening("h")? + &question.shown() + &lines + &pairs.last(facts)?;
    Ok(Part { data, script })
}

/// A row over all marks says that no more than `count` of them are one.
fn limited(pairs: &Pairs, marks: &[usize], count: usize) -> Result<String> {
    let top = Q::from_integer((count + 1).into());
    for (row, g) in pairs.rows.iter().zip(&pairs.given) {
        let Some(row) = row else { continue };
        let by = |z: &usize| row.0.get(&vec![(*z, 1)]).cloned().unwrap_or_default();
        let a = -by(&marks[0]);
        let one = row.0.get(&vec![]).cloned().unwrap_or_default();
        let same = marks.iter().all(|z| by(z) == -&a);
        let known = marks.len() + usize::from(!one.is_zero()) == row.0.len();
        if a.is_zero() || !same || !known || !(g.equal || a.is_positive()) {
            continue;
        }
        let room = &top - &one / &a;
        if !room.is_positive() {
            continue;
        }
        let m: Int = room.recip().ceil().to_integer() - 1;
        let step = Q::new(Int::one(), &m + 1);
        let own = Some(found(g.name.clone(), &g.proof, measure(&g.tree, &[])));
        let (mut squares, mut zeros) = (vec![single(room - &step, None)], vec![]);
        let mut known = Known {
            names: pairs.names(),
            ..Known::default()
        };
        if g.equal {
            known.zero.push(own);
            let by = Poly::constant(a.recip());
            zeros.push(Zeros { by, rows: vec![0] });
        } else {
            known.least.push(own);
            squares.push(single(a.recip(), Some(0)));
        }
        let n = marks.len();
        let sum = format!("(sumTree {n} fun i => .var (pick places.other i 0))");
        let tree = format!(
            "(.sub (.sub (.num ({} : Nat)) {sum}) (.over (.num 1) {m}))",
            count + 1
        );
        let shown = known.show(&tree, (&Q::from_integer(m + 1), 1), &squares, &zeros, false)?;
        return Ok(format!(
            "    have few := places.limit (k := {count}) ones flat (lt {shown})\n"
        ));
    }
    Err(refused("a bound with sums over all elements"))
}
