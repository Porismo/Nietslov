//! Turn a numerical solution into an exact one: find the directions in which
//! every solution vanishes, round inside what remains and solve the rows.
use super::{
    long::Long,
    number::Field,
    numeric::{spectrum, Aim, Entry, Matrix, Outcome, Program, Real},
    polynomial::{Monomial, Poly},
    scalar::{invert, multiply, Scalars},
    search::{index, Block, Cell, Numeric, Relaxation},
    spend,
};
use crate::{Int, Rational as Q, Result};
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Combination of the monomials of one block.
type Row<N> = Vec<(usize, N)>;
type Table<N> = BTreeMap<Monomial, Vec<(Cell, N)>>;
/// An equation with its right hand side.
type Line<N> = (BTreeMap<usize, N>, N);

/// Squares of one block: the rows, the polynomials and their matrix. A table
/// has a polynomial for each kind of element, its zone and the row behind it.
pub(super) struct Piece {
    pub rows: Vec<usize>,
    pub table: Option<(u32, Option<usize>)>,
    pub basis: Vec<BTreeMap<usize, Poly>>,
    pub gram: Vec<Vec<Poly>>,
}

pub(super) type Certificate = Vec<Piece>;

/// Vectors in reduced echelon form, by the place of their leading one.
pub(super) struct Face<N> {
    rows: BTreeMap<usize, Vec<N>>,
}

/// Directions of one block in which every solution is zero: the pivot
/// coordinates, and every other coordinate in terms of them.
#[derive(Debug)]
struct Kernel<N> {
    pivots: Vec<usize>,
    others: Vec<(usize, Vec<N>)>,
}

/// Sparse linear equations.
struct System<'a, S: Scalars> {
    scalars: &'a S,
    rows: Vec<Vec<(usize, S::N)>>,
    right: Vec<S::N>,
}

/// One unknown for every independent row. The rest may take any value.
struct Order {
    /// Rows whose unknown occurs in no row that is listed later or in `core`.
    peeled: Vec<(usize, usize)>,
    core: Vec<usize>,
    inner: BTreeSet<usize>,
    pivots: BTreeSet<usize>,
    /// All independent rows.
    rows: Vec<usize>,
}

/// A certificate as unknown numbers: polynomials whose products fill the
/// blocks, and the equations that the entries have to meet.
struct Frame<'a, S: Scalars> {
    bases: Vec<Vec<Row<S::N>>>,
    table: Table<S::N>,
    cells: BTreeMap<Cell, usize>,
    system: System<'a, S>,
    order: Order,
    scale: Vec<Vec<f64>>,
}

impl Relaxation {
    /// Room for the vectors that every certificate has to kill.
    pub fn faces<N>(&self) -> Vec<Face<N>> {
        let one = |_| Face {
            rows: BTreeMap::new(),
        };
        self.blocks.iter().map(one).collect()
    }

    /// Where the objective meets the bound, every square vanishes unless one
    /// of its rows does. It also vanishes if that is a single row that the
    /// objective does not lean on: `tight` gives the rows that are zero here
    /// and whether they are such. Returns whether this point says anything new.
    pub fn touch<S: Scalars>(
        &self,
        scalars: &S,
        faces: &mut [Face<S::N>],
        (field, x): (&Field, &[Poly]),
        tight: &BTreeMap<usize, bool>,
        left: &mut usize,
    ) -> Result<bool> {
        let mut values: HashMap<Monomial, BTreeMap<Monomial, S::N>> = HashMap::new();
        let mut new = false;
        for (b, face) in self.blocks.iter().zip(faces) {
            if b.table.is_some() || face.rows.len() == b.basis.len() {
                continue;
            }
            let mut own = b.rows.iter().filter_map(|r| tight.get(r));
            let lone = own.next() == Some(&true) && own.next().is_none();
            if !lone && field.value(&b.factor, x, left)?.is_zero() {
                continue;
            }
            let mut parts: BTreeMap<Monomial, Vec<S::N>> = BTreeMap::new();
            for (i, m) in b.basis.iter().enumerate() {
                if !values.contains_key(m) {
                    let v = field.value(&Poly::term(*m, Q::one()), x, left)?;
                    let Some(v) = scalars.split(field, &v) else {
                        return Ok(false);
                    };
                    values.insert(*m, v);
                }
                for (k, c) in &values[m] {
                    let zero = || vec![scalars.number(&Q::zero()); b.basis.len()];
                    parts.entry(*k).or_insert_with(zero)[i] = c.clone();
                }
            }
            for row in parts.into_values() {
                spend(left, face.rows.len() * row.len())?;
                new |= face.insert(scalars, row);
            }
        }
        Ok(new)
    }

    /// The same for the tables, which only vanish over all elements together.
    /// `average` gives the average of a monomial.
    pub fn touch_tables<S: Scalars>(
        &self,
        scalars: &S,
        faces: &mut [Face<S::N>],
        field: &Field,
        average: &mut dyn FnMut(Monomial, &mut usize) -> Result<Poly>,
        left: &mut usize,
    ) -> Result<bool> {
        let mut new = false;
        for (b, face) in self
            .blocks
            .iter()
            .zip(faces)
            .filter(|x| x.0.table.is_some())
        {
            for j in 0..b.basis.len() {
                let mut parts: BTreeMap<Monomial, Vec<S::N>> = BTreeMap::new();
                for i in 0..b.basis.len() {
                    let mut sum = Poly::default();
                    for (m, c) in &b.products[index(i, j)].0 {
                        sum.combine(&average(*m, left)?, c);
                    }
                    let Some(v) = scalars.split(field, &sum) else {
                        return Ok(false);
                    };
                    for (k, c) in v {
                        let zero = || vec![scalars.number(&Q::zero()); b.basis.len()];
                        parts.entry(k).or_insert_with(zero)[i] = c;
                    }
                }
                for row in parts.into_values() {
                    new |= face.insert(scalars, row);
                }
            }
        }
        Ok(new)
    }

    /// An exact certificate that vanishes on these faces.
    pub fn within<S: Scalars>(
        &self,
        scalars: &S,
        value: &S::N,
        faces: &[Face<S::N>],
        n: &Numeric,
        size: &[f64],
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let kernels: Vec<_> = faces
            .iter()
            .zip(&self.blocks)
            .map(|(f, b)| f.kernel(b.basis.len()))
            .collect();
        self.apart(scalars, value, &kernels, n, size, false, left)
    }

    /// Start from the numerical solution outside these kernels.
    #[allow(clippy::too_many_arguments)]
    fn apart<S: Scalars>(
        &self,
        scalars: &S,
        value: &S::N,
        kernels: &[Kernel<S::N>],
        n: &Numeric,
        size: &[f64],
        quick: bool,
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let whole = self.whole(scalars);
        let bases = whole
            .iter()
            .zip(kernels)
            .map(|(b, k)| k.apply(scalars, b))
            .collect();
        let part = |(k, own): (usize, &Kernel<S::N>)| -> Matrix {
            let (width, scale, x) = (whole[k].len(), &n.scale[k], &n.outcome.x[k]);
            let at = |i: usize, j: usize| x[i * width + j] / scale[i] / scale[j];
            let row = |i: usize| own.others.iter().map(move |j| at(i, j.0));
            own.others.iter().flat_map(|i| row(i.0)).collect()
        };
        let guess = kernels.iter().enumerate().map(part).collect();
        self.round(scalars, value, bases, Some((guess, quick)), size, 0, left)
    }

    /// An exact certificate that lacks the directions that the numerical
    /// solution lacks. A quick look takes its numbers as they are.
    pub fn exact<S: Scalars>(
        &self,
        scalars: &S,
        value: &S::N,
        n: &Numeric,
        size: &[f64],
        quick: bool,
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let spread = n.outcome.ratios(&self.sizes());
        let mut tried = BTreeSet::new();
        for cut in cuts(&spread, true) {
            let own = below(&spread, cut);
            let ranks: Vec<usize> = own.iter().map(Vec::len).collect();
            let sharp =
                n.program
                    .sharpen(&n.outcome.y, &ranks, n.start - scalars.float(value), left)?;
            let (kernels, true) = kernels(scalars, sharp.as_ref().unwrap_or(&own), &n.scale) else {
                continue;
            };
            if tried.insert(format!("{kernels:?}")) {
                if let Some(c) = self.apart(scalars, value, &kernels, n, size, quick, left)? {
                    return Ok(Some(c));
                }
            }
        }
        Ok(None)
    }

    fn whole<S: Scalars>(&self, scalars: &S) -> Vec<Vec<Row<S::N>>> {
        let one = |i| vec![(i, scalars.number(&Q::one()))];
        let all = |b: &Block| (0..b.basis.len()).map(one).collect();
        self.blocks.iter().map(all).collect()
    }

    // Normal forms of all products of two basis polynomials, by monomial.
    fn table<S: Scalars>(
        &self,
        scalars: &S,
        bases: &[Vec<Row<S::N>>],
        left: &mut usize,
    ) -> Result<Table<S::N>> {
        let mut out = Table::new();
        let zero = || scalars.number(&Q::zero());
        for (k, (b, basis)) in self.blocks.iter().zip(bases).enumerate() {
            for (j, second) in basis.iter().enumerate() {
                let mut half: HashMap<usize, BTreeMap<Monomial, S::N>> = HashMap::new();
                for (i, first) in basis[..=j].iter().enumerate() {
                    let mut p: BTreeMap<Monomial, S::N> = BTreeMap::new();
                    for (s, c) in first {
                        if !half.contains_key(s) {
                            let mut h = BTreeMap::new();
                            for (t, d) in second {
                                let q = &b.products[index(*s, *t)];
                                spend(left, q.0.len())?;
                                for (m, v) in &q.0 {
                                    let to = h.entry(*m).or_insert_with(zero);
                                    scalars.gather(to, &scalars.number(v), d);
                                }
                            }
                            half.insert(*s, h);
                        }
                        spend(left, half[s].len())?;
                        for (m, v) in &half[s] {
                            scalars.gather(p.entry(*m).or_insert_with(zero), v, c);
                        }
                    }
                    for (m, c) in p.into_iter().filter(|x| !scalars.vanishes(&x.1)) {
                        out.entry(m).or_default().push(((k, i, j), c));
                    }
                }
            }
        }
        Ok(out)
    }

    /// None if the equations contradict each other.
    fn frame<'a, S: Scalars>(
        &self,
        scalars: &'a S,
        value: &S::N,
        bases: Vec<Vec<Row<S::N>>>,
        size: &[f64],
        left: &mut usize,
    ) -> Result<Option<Frame<'a, S>>> {
        let number = |q: &Q| scalars.number(q);
        let target = |m: Monomial| {
            let mut c = number(&self.claim.get(m));
            scalars.gather(&mut c, &number(&-self.unit.get(m)), value);
            c
        };
        let table = self.table(scalars, &bases, left)?;
        let mut needed = self.claim.0.keys().chain(self.unit.0.keys());
        if needed.any(|m| !table.contains_key(m) && !scalars.vanishes(&target(*m))) {
            return Ok(None);
        }
        let mut cells: BTreeMap<Cell, usize> = BTreeMap::new();
        for row in table.values() {
            for (c, _) in row {
                let next = cells.len();
                cells.entry(*c).or_insert(next);
            }
        }
        // Off the diagonal an entry counts twice.
        let twice = |c: &Cell| number(&Q::from_integer(if c.1 == c.2 { 1 } else { 2 }.into()));
        let weigh = |(c, v): &(Cell, S::N)| (cells[c], scalars.times(v, &twice(c)));
        let system = System {
            scalars,
            rows: table
                .values()
                .map(|row| row.iter().map(weigh).collect())
                .collect(),
            right: table.keys().map(|m| target(*m)).collect(),
        };
        let Some(order) = system.order(left)? else {
            return Ok(None);
        };
        let scale = (self.blocks.iter().zip(&bases))
            .map(|(b, basis)| {
                let own = b.scale(size);
                let one = |row: &Row<S::N>| {
                    let part = |(i, c): &(usize, S::N)| (scalars.float(c) * own[*i]).powi(2);
                    row.iter().map(part).sum::<f64>().sqrt().max(1e-9)
                };
                basis.iter().map(one).collect()
            })
            .collect();
        Ok(Some(Frame {
            bases,
            table,
            cells,
            system,
            order,
            scale,
        }))
    }

    /// The nearest exact solution of the rows, if it is positive.
    fn settle<S: Scalars>(
        &self,
        f: &Frame<S>,
        x: &[Matrix],
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let scalars = f.system.scalars;
        for bits in [6, 12, 20, 30, 44] {
            let unit: Int = Int::one() << bits;
            let mut exact: BTreeMap<usize, S::N> = BTreeMap::new();
            for (&(k, i, j), c) in f.cells.iter().filter(|x| !f.order.pivots.contains(x.1)) {
                let v = (x[k][i * f.bases[k].len() + j] * f64::from(bits).exp2()).round();
                let Some(v) = num_traits::FromPrimitive::from_f64(v) else {
                    return Ok(None);
                };
                exact.insert(*c, scalars.number(&Q::new(v, unit.clone())));
            }
            f.system.fill(&f.order, &mut exact, left)?;
            let zero = scalars.number(&Q::zero());
            let gram = |(k, basis): (usize, &Vec<Row<S::N>>)| -> Vec<Vec<S::N>> {
                let at = |i: usize, j: usize| {
                    let c = f.cells.get(&(k, i.min(j), i.max(j)));
                    c.and_then(|c| exact.get(c)).unwrap_or(&zero).clone()
                };
                (0..basis.len())
                    .map(|i| (0..basis.len()).map(|j| at(i, j)).collect())
                    .collect()
            };
            let gram: Vec<_> = f.bases.iter().enumerate().map(gram).collect();
            let mut positive = true;
            for g in &gram {
                positive = positive && scalars.positive(g, left)?;
            }
            if !positive {
                continue;
            }
            let polynomial = |b: &Block, row: &Row<S::N>| {
                let mut out: BTreeMap<usize, Poly> = BTreeMap::new();
                for (i, c) in row {
                    let kind = b.table.as_ref().map_or(0, |t| t.kinds[*i]);
                    out.entry(kind)
                        .or_default()
                        .shifted(&scalars.level(c), b.basis[*i], &Q::one());
                }
                out
            };
            let write = |b: &Block, basis: &[Row<S::N>], g: Vec<Vec<S::N>>| {
                let line = |r: Vec<S::N>| r.iter().map(|c| scalars.level(c)).collect();
                Piece {
                    rows: b.rows.clone(),
                    table: b.table.as_ref().map(|t| (t.zone, t.mean)),
                    basis: basis.iter().map(|r| polynomial(b, r)).collect(),
                    gram: g.into_iter().map(line).collect(),
                }
            };
            let parts = self.blocks.iter().zip(&f.bases).zip(gram);
            let parts = parts.filter(|x| !x.1.is_empty());
            return Ok(Some(parts.map(|((b, r), g)| write(b, r, g)).collect()));
        }
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    fn round<S: Scalars>(
        &self,
        scalars: &S,
        value: &S::N,
        bases: Vec<Vec<Row<S::N>>>,
        guess: Option<(Vec<Matrix>, bool)>,
        size: &[f64],
        depth: usize,
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let Some(f) = self.frame(scalars, value, bases, size, left)? else {
            return Ok(None);
        };
        if f.bases.iter().all(Vec::is_empty) {
            return Ok(f.solved().then(Vec::new));
        }
        if let Some((x, quick)) = &guess {
            let c = self.settle(&f, x, left)?;
            if c.is_some() || *quick {
                return Ok(c);
            }
        }
        let mut program: Program = f.program();
        let mut o = program.solve(Aim::Centre, 1e-10, 80, left)?;
        if o.miss > 1e-6 {
            // Without a cost the certificates may run off to infinity.
            let trace = |(k, n): (usize, &usize)| (k, (0..*n).map(|i| (i, i, 1.0)).collect());
            program.cost = program.sizes.iter().enumerate().map(trace).collect();
            let other = program.solve(Aim::Centre, 1e-10, 80, left)?;
            if other.miss < o.miss {
                o = other;
            }
        }
        if o.miss > 1e-4 {
            return Ok(None);
        }
        let spread = o.sizes(&program.sizes);
        let lowest = spread
            .iter()
            .flatten()
            .map(|x| x.0)
            .fold(f64::INFINITY, f64::min);
        if o.miss < 1e-6 && lowest > 1e-9 {
            if let Some(c) = self.settle(&f, &f.plain(&o.x), left)? {
                return Ok(Some(c));
            }
        }
        if depth >= 4 || lowest > 1e-3 {
            return Ok(None);
        }
        // What is left has no interior either. Reduce once more.
        let ratios = o.ratios(&program.sizes);
        let list = (cuts(&ratios, true).into_iter().map(|c| (&ratios, c)))
            .chain(cuts(&spread, false).into_iter().map(|c| (&spread, c)));
        let mut tried = BTreeSet::new();
        let mut parts = vec![];
        for (spread, cut) in list {
            let (kernels, all) = kernels(scalars, &below(spread, cut), &f.scale);
            if kernels.iter().all(|k| k.pivots.is_empty()) || !tried.insert(format!("{kernels:?}"))
            {
                continue;
            }
            if !all {
                parts.push(kernels);
                continue;
            }
            let next = f.without(&kernels);
            if let Some(c) = self.round(scalars, value, next, None, size, depth + 1, left)? {
                return Ok(Some(c));
            }
        }
        // Directions of some blocks can show those of the others.
        for kernels in parts.into_iter().take(2) {
            let next = f.without(&kernels);
            if let Some(c) = self.round(scalars, value, next, None, size, depth + 1, left)? {
                return Ok(Some(c));
            }
        }
        Ok(None)
    }

    /// The last way, for certificates that lack room in several steps: cut
    /// what has to vanish and look again, with more and more digits.
    pub fn narrow<S: Scalars>(
        &self,
        scalars: &S,
        value: &S::N,
        faces: &[Face<S::N>],
        size: &[f64],
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let mut bases: Vec<_> = (self.whole(scalars).iter().zip(faces))
            .map(|(b, f)| f.kernel(b.len()).apply(scalars, b))
            .collect();
        let mut wide = false;
        for _ in 0..12 {
            let Some(f) = self.frame(scalars, value, bases, size, left)? else {
                return Ok(None);
            };
            if f.bases.iter().all(Vec::is_empty) {
                return Ok(f.solved().then(Vec::new));
            }
            let mut next = if wide {
                f.look::<Long<8>>(left)?
            } else {
                f.look::<Long<4>>(left)?
            };
            if matches!(next, Look::Unclear) && !wide {
                wide = true;
                next = f.look::<Long<8>>(left)?;
            }
            match next {
                Look::Room(x) => return self.settle(&f, &f.plain(&x), left),
                Look::Vanish(kernels) => bases = f.without(&kernels),
                Look::Nothing | Look::Unclear => return Ok(None),
            }
        }
        Ok(None)
    }
}

/// What a program shows.
enum Look<N> {
    /// A solution away from the boundary.
    Room(Vec<Matrix>),
    /// No solution.
    Nothing,
    /// All solutions vanish here.
    Vanish(Vec<Kernel<N>>),
    /// More digits may help.
    Unclear,
}

impl<S: Scalars> Frame<'_, S> {
    /// Whether nothing is left to be done.
    fn solved(&self) -> bool {
        let right = &self.system.right;
        right.iter().all(|r| self.system.scalars.vanishes(r))
    }

    /// The equations with every polynomial brought to size one.
    fn program<T: Real>(&self) -> Program<T> {
        let mut program = Program {
            sizes: self.bases.iter().map(Vec::len).collect(),
            rows: vec![],
            right: vec![],
            cost: vec![],
        };
        let lists: Vec<_> = self.table.values().collect();
        let (scalars, scale) = (self.system.scalars, &self.scale);
        for &r in &self.order.rows {
            let mut row: Vec<(usize, Vec<Entry<T>>)> = vec![];
            for ((k, i, j), v) in lists[r] {
                let v = T::number(scalars, v) / (T::of(scale[*k][*i]) * T::of(scale[*k][*j]));
                match row.iter_mut().find(|b| b.0 == *k) {
                    Some((_, list)) => list.push((*i, *j, v)),
                    None => row.push((*k, vec![(*i, *j, v)])),
                }
            }
            let sizes = row.iter().flat_map(|r| &r.1).map(|e| e.2.float().abs());
            let by = T::of(1.0) / T::of(sizes.fold(0.0, f64::max));
            row.iter_mut()
                .flat_map(|r| &mut r.1)
                .for_each(|e| e.2 = e.2 * by);
            program.rows.push(row);
            program
                .right
                .push(T::number(scalars, &self.system.right[r]) * by);
        }
        program
    }

    fn look<T: Real>(&self, left: &mut usize) -> Result<Look<S::N>> {
        let program: Program<T> = self.program();
        let sizes = program.sizes.clone();
        let (o, room) = program.apart(left)?;
        if room > 1e-9 {
            let float = |x: &Matrix<T>| x.iter().map(|v| v.float()).collect();
            return Ok(Look::Room(o.x.iter().map(float).collect()));
        }
        if room < -1e-9 {
            return Ok(Look::Nothing);
        }
        let (kernels, all) = kernels(self.system.scalars, &o.vanishing(&sizes), &self.scale);
        let some = kernels.iter().any(|k| !k.pivots.is_empty());
        Ok(if all && some {
            Look::Vanish(kernels)
        } else {
            Look::Unclear
        })
    }

    /// A solution of the program in terms of the polynomials as they are.
    fn plain(&self, x: &[Matrix]) -> Vec<Matrix> {
        let one = |(x, s): (&Matrix, &Vec<f64>)| {
            let n = s.len();
            (0..n * n).map(|at| x[at] / s[at / n] / s[at % n]).collect()
        };
        x.iter().zip(&self.scale).map(one).collect()
    }

    fn without(&self, kernels: &[Kernel<S::N>]) -> Vec<Vec<Row<S::N>>> {
        let parts = self.bases.iter().zip(kernels);
        parts
            .map(|(b, k)| k.apply(self.system.scalars, b))
            .collect()
    }
}

impl<N: Clone + PartialEq> Face<N> {
    fn insert<S: Scalars<N = N>>(&mut self, scalars: &S, mut v: Vec<N>) -> bool {
        let minus = |c: &N| scalars.times(c, &scalars.number(&-Q::one()));
        let gather = |v: &mut [N], c: &N, row: &[N]| {
            for (x, y) in v.iter_mut().zip(row).filter(|x| !scalars.vanishes(x.1)) {
                scalars.gather(x, c, y);
            }
        };
        for (p, row) in &self.rows {
            if !scalars.vanishes(&v[*p]) {
                let c = minus(&v[*p]);
                gather(&mut v, &c, row);
            }
        }
        let Some(p) = v.iter().position(|x| !scalars.vanishes(x)) else {
            return false;
        };
        let Some(by) = scalars.inverse(&v[p]) else {
            return false;
        };
        v.iter_mut().for_each(|x| *x = scalars.times(x, &by));
        for row in self.rows.values_mut().filter(|r| !scalars.vanishes(&r[p])) {
            let c = minus(&row[p]);
            gather(row, &c, &v);
        }
        self.rows.insert(p, v);
        true
    }

    fn kernel(&self, n: usize) -> Kernel<N> {
        let rest = (0..n).filter(|i| !self.rows.contains_key(i));
        Kernel {
            pivots: self.rows.keys().copied().collect(),
            others: rest
                .map(|i| (i, self.rows.values().map(|r| r[i].clone()).collect()))
                .collect(),
        }
    }
}

impl<N: Clone> Kernel<N> {
    /// The combinations of a basis that vanish on the kernel.
    fn apply<S: Scalars<N = N>>(&self, scalars: &S, basis: &[Row<N>]) -> Vec<Row<N>> {
        if self.pivots.is_empty() {
            return basis.to_vec();
        }
        let minus = scalars.number(&-Q::one());
        let mut out = vec![];
        for (i, by) in &self.others {
            let mut row: BTreeMap<usize, N> = basis[*i].iter().cloned().collect();
            for (p, c) in self
                .pivots
                .iter()
                .zip(by)
                .filter(|x| !scalars.vanishes(x.1))
            {
                let c = scalars.times(c, &minus);
                for (k, v) in &basis[*p] {
                    let to = row.entry(*k).or_insert_with(|| scalars.number(&Q::zero()));
                    scalars.gather(to, &c, v);
                }
            }
            out.push(
                row.into_iter()
                    .filter(|x| !scalars.vanishes(&x.1))
                    .collect(),
            );
        }
        out
    }
}

type Spread = Vec<Vec<(f64, Vec<f64>)>>;

impl<T: Real> Outcome<T> {
    /// Directions of every block in which Z leaves nothing to X. Where both
    /// tend to zero the next look decides.
    fn vanishing(&self, sizes: &[usize]) -> Vec<Vec<Vec<T>>> {
        let one = |((x, z), &n): ((&Matrix<T>, &Matrix<T>), &usize)| {
            let small = |(w, v): &(T, Vec<T>)| {
                let on = (0..n).map(|i| v[i] * T::dot(&x[i * n..i * n + n], v));
                let size = on.fold(T::of(0.0), |a, b| a + b).float().abs();
                w.float() > 1e12 * size
            };
            let list = spectrum(z, n).into_iter().filter(small);
            list.map(|x| x.1).collect()
        };
        self.x.iter().zip(&self.z).zip(sizes).map(one).collect()
    }
}

impl Outcome {
    /// Size of X against Z in every eigendirection of X. The two trade
    /// places at the boundary, so their ratio separates best.
    fn ratios(&self, sizes: &[usize]) -> Spread {
        let one = |((x, z), &n): ((&Vec<f64>, &Vec<f64>), &usize)| {
            let ratio = |(w, v): (f64, Vec<f64>)| {
                let q: f64 = (0..n)
                    .map(|i| {
                        v[i] * z[i * n..i * n + n]
                            .iter()
                            .zip(&v)
                            .map(|(a, b)| a * b)
                            .sum::<f64>()
                    })
                    .sum();
                (w.max(1e-30) / q.max(1e-30), v)
            };
            spectrum(x, n).into_iter().map(ratio).collect()
        };
        self.x.iter().zip(&self.z).zip(sizes).map(one).collect()
    }

    fn sizes(&self, sizes: &[usize]) -> Spread {
        let mut all: Spread = self
            .x
            .iter()
            .zip(sizes)
            .map(|(x, n)| spectrum(x, *n))
            .collect();
        let top = all.iter().flatten().map(|x| x.0).fold(1e-300, f64::max);
        for x in all.iter_mut().flatten() {
            x.0 = (x.0 / top).max(1e-30);
        }
        all
    }
}

/// Where to cut between small and large, widest gaps first.
fn cuts(spread: &Spread, ratio: bool) -> Vec<f64> {
    let mut all: Vec<f64> = spread.iter().flatten().map(|x| x.0).collect();
    all.sort_by(f64::total_cmp);
    let mut gaps: Vec<(f64, f64)> = vec![];
    for w in all.windows(2) {
        let near = if ratio {
            w[1] > 1e-7 && w[0] < 1e9
        } else {
            w[1] > 1e-9 && w[0] < 1e-1
        };
        if near {
            gaps.push(((w[1] / w[0]).log10(), (w[0] * w[1]).sqrt()));
        }
    }
    gaps.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut cut: Vec<f64> = gaps
        .iter()
        .take(4)
        .filter(|g| g.0 > 0.8)
        .map(|g| g.1)
        .collect();
    if !ratio || cut.is_empty() {
        cut.extend([1e-4, 1e-5, 1e-3, 1e-6, 1e-2]);
    }
    cut
}

fn below(spread: &Spread, cut: f64) -> Vec<Vec<Vec<f64>>> {
    let own = |b: &Vec<(f64, Vec<f64>)>| {
        b.iter()
            .filter(|x| x.0 < cut)
            .map(|x| x.1.clone())
            .collect()
    };
    spread.iter().map(own).collect()
}

/// Exact spans of these vectors, and whether every block shows short numbers.
/// A block that does not is left whole.
fn kernels<S: Scalars, T: Real>(
    scalars: &S,
    spans: &[Vec<Vec<T>>],
    scale: &[Vec<f64>],
) -> (Vec<Kernel<S::N>>, bool) {
    let mut all = true;
    let one = |(own, scale): (&Vec<Vec<T>>, &Vec<f64>)| {
        let own = own
            .iter()
            .map(|v| v.iter().zip(scale).map(|(a, b)| *a * T::of(*b)).collect());
        kernel(scalars, own.collect(), scale.len()).unwrap_or_else(|| {
            all = false;
            Kernel {
                pivots: vec![],
                others: (0..scale.len()).map(|i| (i, vec![])).collect(),
            }
        })
    };
    (spans.iter().zip(scale).map(one).collect(), all)
}

// Bring the vectors to echelon form and read every entry as a short number.
fn kernel<S: Scalars, T: Real>(scalars: &S, mut v: Vec<Vec<T>>, n: usize) -> Option<Kernel<S::N>> {
    let size = |x: &T| x.float().abs();
    let mut pivots = vec![];
    for i in 0..n {
        let k = pivots.len();
        if k == v.len() {
            break;
        }
        let top = v[k..]
            .iter()
            .flat_map(|r| &r[i..])
            .fold(0.0f64, |a, x| a.max(size(x)));
        let t = (k..v.len()).max_by(|a, b| size(&v[*a][i]).total_cmp(&size(&v[*b][i])))?;
        if size(&v[t][i]) == 0.0 || size(&v[t][i]) < 0.02 * top {
            continue;
        }
        v.swap(k, t);
        let by = T::of(1.0) / v[k][i];
        v[k].iter_mut().for_each(|x| *x = *x * by);
        let row = v[k].clone();
        for (t, other) in v.iter_mut().enumerate() {
            let c = other[i];
            if t != k && size(&c) != 0.0 {
                let pairs = other.iter_mut().zip(&row);
                pairs.for_each(|(x, y)| *x = *x - c * *y);
            }
        }
        pivots.push(i);
    }
    if pivots.len() < v.len() {
        return None;
    }
    let rest: Vec<usize> = (0..n).filter(|i| !pivots.contains(i)).collect();
    // The finest reading of each vector in which no number looks like chance.
    let read = |r: &Vec<T>| -> Option<Vec<S::N>> {
        (5..=T::READ).rev().find_map(|k| {
            let tolerance = 10f64.powf(-0.5 * f64::from(k));
            rest.iter()
                .map(|i| r[*i].near(scalars, tolerance))
                .collect()
        })
    };
    let rows: Vec<_> = v.iter().map(read).collect::<Option<_>>()?;
    let column = |(k, i): (usize, &usize)| (*i, rows.iter().map(|r| r[k].clone()).collect());
    let others = rest.iter().enumerate().map(column).collect();
    Some(Kernel { pivots, others })
}

impl<S: Scalars> System<'_, S> {
    /// None if the rows contradict each other.
    fn order(&self, left: &mut usize) -> Result<Option<Order>> {
        let width = 1 + self.rows.iter().flatten().map(|x| x.0).max().unwrap_or(0);
        let mut users = vec![vec![]; width];
        for (r, row) in self.rows.iter().enumerate() {
            row.iter().for_each(|x| users[x.0].push(r));
        }
        let mut count: Vec<_> = users.iter().map(Vec::len).collect();
        let mut open = vec![true; self.rows.len()];
        let mut queue: Vec<usize> = (0..width).filter(|&c| count[c] == 1).collect();
        let mut peeled = vec![];
        while let Some(c) = queue.pop() {
            let Some(&r) = users[c].iter().find(|r| open[**r]) else {
                continue;
            };
            open[r] = false;
            peeled.push((r, c));
            for (d, _) in &self.rows[r] {
                count[*d] -= 1;
                if count[*d] == 1 {
                    queue.push(*d);
                }
            }
        }
        // The rest needs elimination. Modulo a large prime it stays small.
        let side = usize::MAX;
        let p = self.scalars.prime();
        let mut found: BTreeMap<usize, BTreeMap<usize, u64>> = BTreeMap::new();
        let mut core = vec![];
        for r in (0..self.rows.len()).filter(|r| open[*r]) {
            let mut row: BTreeMap<usize, u64> = BTreeMap::new();
            let right = (side, self.right[r].clone());
            for (c, v) in self.rows[r].iter().chain([&right]) {
                let Some(v) = self.scalars.image(v) else {
                    return Ok(None);
                };
                if v != 0 {
                    row.insert(*c, v);
                }
            }
            let subtract =
                |row: &mut BTreeMap<usize, u64>, by: u64, other: &BTreeMap<usize, u64>| {
                    for (c, v) in other {
                        let x = row.entry(*c).or_default();
                        *x = (*x + p - multiply(by, *v, p)) % p;
                        if *x == 0 {
                            row.remove(c);
                        }
                    }
                };
            let hits: Vec<_> = row
                .keys()
                .filter(|c| found.contains_key(c))
                .copied()
                .collect();
            for c in hits {
                if let Some(v) = row.get(&c).copied() {
                    spend(left, found[&c].len())?;
                    subtract(&mut row, v, &found[&c]);
                }
            }
            let Some(c) = row
                .keys()
                .copied()
                .filter(|c| *c != side)
                .min_by_key(|c| users[*c].len())
            else {
                if row.is_empty() {
                    continue;
                }
                return Ok(None);
            };
            let by = invert(row[&c], p);
            row.values_mut().for_each(|v| *v = multiply(*v, by, p));
            for other in found.values_mut() {
                if let Some(v) = other.get(&c).copied() {
                    spend(left, row.len())?;
                    subtract(other, v, &row);
                }
            }
            found.insert(c, row);
            core.push(r);
        }
        let inner: BTreeSet<usize> = found.into_keys().collect();
        let mut rows: Vec<usize> = peeled
            .iter()
            .map(|x| x.0)
            .chain(core.iter().copied())
            .collect();
        rows.sort_unstable();
        Ok(Some(Order {
            pivots: peeled
                .iter()
                .map(|x| x.1)
                .chain(inner.iter().copied())
                .collect(),
            peeled,
            core,
            inner,
            rows,
        }))
    }

    fn open(&self, r: usize, x: &BTreeMap<usize, S::N>, left: &mut usize) -> Result<S::N> {
        spend(left, self.rows[r].len())?;
        let mut sum = self.scalars.number(&Q::zero());
        for (c, v) in &self.rows[r] {
            if let Some(x) = x.get(c) {
                self.scalars.gather(&mut sum, v, x);
            }
        }
        Ok(self.minus(&self.right[r], &sum))
    }

    fn minus(&self, a: &S::N, b: &S::N) -> S::N {
        let mut a = a.clone();
        self.scalars
            .gather(&mut a, b, &self.scalars.number(&-Q::one()));
        a
    }

    /// Give every chosen unknown the value that its row asks for.
    fn fill(&self, order: &Order, x: &mut BTreeMap<usize, S::N>, left: &mut usize) -> Result<()> {
        let mut rows = vec![];
        for &r in &order.core {
            let own = self.rows[r].iter().filter(|y| order.inner.contains(&y.0));
            rows.push((own.cloned().collect(), self.open(r, x, left)?));
        }
        for (c, v) in self.solve(rows, left)? {
            x.insert(c, v);
        }
        for &(r, c) in order.peeled.iter().rev() {
            let v = self.rows[r].iter().find(|y| y.0 == c).unwrap();
            let by = self.scalars.inverse(&v.1).ok_or("singular system")?;
            let value = self.scalars.times(&self.open(r, x, left)?, &by);
            x.insert(c, value);
        }
        Ok(())
    }

    // Sparse elimination that starts with the shortest rows.
    fn solve(&self, mut rows: Vec<Line<S::N>>, left: &mut usize) -> Result<BTreeMap<usize, S::N>> {
        let scalars = self.scalars;
        let zero = || scalars.number(&Q::zero());
        let mut open: BTreeSet<usize> = (0..rows.len()).collect();
        let mut steps: Vec<(usize, usize, S::N)> = vec![];
        while let Some(&r) = open.iter().min_by_key(|r| rows[**r].0.len()) {
            open.remove(&r);
            let mut count: BTreeMap<usize, usize> = rows[r].0.keys().map(|c| (*c, 0)).collect();
            for k in &open {
                for c in rows[*k].0.keys() {
                    if let Some(n) = count.get_mut(c) {
                        *n += 1;
                    }
                }
            }
            let c = count
                .into_iter()
                .min_by_key(|x| x.1)
                .ok_or("singular system")?
                .0;
            let (row, right) = rows[r].clone();
            let by = scalars.inverse(&row[&c]).ok_or("singular system")?;
            for &k in &open {
                let Some(v) = rows[k].0.get(&c) else { continue };
                let by = self.minus(&zero(), &scalars.times(v, &by));
                spend(left, row.len())?;
                for (d, w) in &row {
                    let x = rows[k].0.entry(*d).or_insert_with(zero);
                    scalars.gather(x, &by, w);
                    if scalars.vanishes(x) {
                        rows[k].0.remove(d);
                    }
                }
                scalars.gather(&mut rows[k].1, &by, &right);
            }
            steps.push((r, c, by));
        }
        let mut out: BTreeMap<usize, S::N> = BTreeMap::new();
        for (r, c, by) in steps.into_iter().rev() {
            let (row, right) = &rows[r];
            let mut sum = zero();
            for (d, w) in row.iter().filter(|x| *x.0 != c) {
                scalars.gather(&mut sum, w, &out[d]);
            }
            out.insert(c, scalars.times(&self.minus(right, &sum), &by));
        }
        Ok(out)
    }
}
