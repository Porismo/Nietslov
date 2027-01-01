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
#[derive(Debug, PartialEq, Eq)]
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

/// The core with one unknown fewer in every step.
struct Triangle<N> {
    rows: Vec<BTreeMap<usize, N>>,
    steps: Vec<Reduced<N>>,
}

/// A row, its unknown, one over the number there and how often the row goes
/// into the later ones.
type Reduced<N> = (usize, usize, N, Vec<(usize, N)>);

/// A certificate as unknown numbers: polynomials whose products fill the
/// blocks, and the equations that the entries have to meet.
struct Frame<'a, S: Scalars> {
    bases: Vec<Vec<Row<S::N>>>,
    table: Table<S::N>,
    cells: BTreeMap<Cell, usize>,
    system: System<'a, S>,
    order: Order,
    // Only once it is needed.
    core: Option<Triangle<S::N>>,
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
                new |= face.insert(scalars, row, left)?;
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
                    new |= face.insert(scalars, row, left)?;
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
        let bases = (whole.iter().zip(kernels))
            .map(|(b, k)| k.apply(scalars, b, left))
            .collect::<Result<_>>()?;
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
        let mut tried: Vec<Vec<Kernel<S::N>>> = Vec::new();
        for cut in cuts(&spread, true) {
            let own = below(&spread, cut);
            let ranks: Vec<usize> = own.iter().map(Vec::len).collect();
            let sharp =
                n.program
                    .sharpen(&n.outcome.y, &ranks, n.start - scalars.float(value), left)?;
            let own = sharp.as_ref().unwrap_or(&own);
            let (kernels, true) = kernels(scalars, own, &n.scale, left)? else {
                continue;
            };
            if !tried.contains(&kernels) {
                if let Some(c) = self.apart(scalars, value, &kernels, n, size, quick, left)? {
                    return Ok(Some(c));
                }
                tried.push(kernels);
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
                                    scalars.gather(to, &scalars.number(v), d, left)?;
                                }
                            }
                            half.insert(*s, h);
                        }
                        spend(left, half[s].len())?;
                        for (m, v) in &half[s] {
                            scalars.gather(p.entry(*m).or_insert_with(zero), v, c, left)?;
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
        let target = |m: Monomial, left: &mut usize| -> Result<S::N> {
            let own = scalars.times(&number(&self.unit.get(m)), value, left)?;
            Ok(scalars.minus(&number(&self.claim.get(m)), &own))
        };
        let table = self.table(scalars, &bases, left)?;
        for m in self.claim.0.keys().chain(self.unit.0.keys()) {
            if !table.contains_key(m) && !scalars.vanishes(&target(*m, left)?) {
                return Ok(None);
            }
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
        let mut system = System {
            scalars,
            rows: vec![],
            right: vec![],
        };
        for (m, row) in &table {
            let weigh = |(c, v): &(Cell, S::N)| Ok((cells[c], scalars.times(v, &twice(c), left)?));
            let row: Result<_> = row.iter().map(weigh).collect();
            system.rows.push(row?);
            system.right.push(target(*m, left)?);
        }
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
            core: None,
            scale,
        }))
    }

    /// The nearest exact solution of the rows, if it is positive.
    fn settle<S: Scalars>(
        &self,
        f: &mut Frame<S>,
        x: &[Matrix],
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let scalars = f.system.scalars;
        if f.core.is_none() {
            f.core = Some(f.system.triangle(&f.order, left)?);
        }
        let core = f.core.as_ref().unwrap();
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
            f.system.fill(&f.order, core, &mut exact, left)?;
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
        let Some(mut f) = self.frame(scalars, value, bases, size, left)? else {
            return Ok(None);
        };
        if f.solved() {
            return Ok(Some(Vec::new()));
        }
        if f.bases.iter().all(Vec::is_empty) {
            return Ok(None);
        }
        if let Some((x, quick)) = &guess {
            let c = self.settle(&mut f, x, left)?;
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
            let x = f.plain(&o.x);
            if let Some(c) = self.settle(&mut f, &x, left)? {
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
        let mut tried: Vec<Vec<Kernel<S::N>>> = Vec::new();
        for (spread, cut) in list {
            let (kernels, true) = kernels(scalars, &below(spread, cut), &f.scale, left)? else {
                continue;
            };
            if kernels.iter().all(|k| k.pivots.is_empty()) || tried.contains(&kernels) {
                continue;
            }
            let next = f.without(&kernels, left)?;
            tried.push(kernels);
            if let Some(c) = self.round(scalars, value, next, None, size, depth + 1, left)? {
                return Ok(Some(c));
            }
        }
        Ok(None)
    }

    /// Look for an exact certificate at a fixed target value without a prior
    /// numerical optimization. Short-circuits software-float `narrow()` when
    /// `f64` already shows large infeasibility residual (`miss > 1e-2`),
    /// avoiding expensive 256-bit/512-bit SDPs on infeasible lower degrees.
    pub fn feasible<S: Scalars>(
        &self,
        scalars: &S,
        value: &S::N,
        size: &[f64],
        left: &mut usize,
    ) -> Result<Option<Certificate>> {
        let Some(mut f) = self.frame(scalars, value, self.whole(scalars), size, left)? else {
            return Ok(None);
        };
        if f.solved() {
            return Ok(Some(Vec::new()));
        }
        if f.bases.iter().all(Vec::is_empty) {
            return Ok(None);
        }
        let mut program: Program = f.program();
        let mut o = program.solve(Aim::Centre, 1e-10, 80, left)?;
        if o.miss > 1e-6 {
            let trace = |(k, n): (usize, &usize)| (k, (0..*n).map(|i| (i, i, 1.0)).collect());
            program.cost = program.sizes.iter().enumerate().map(trace).collect();
            let other = program.solve(Aim::Centre, 1e-10, 80, left)?;
            if other.miss < o.miss {
                o = other;
            }
        }
        if o.miss > 1e-2 {
            // Clearly infeasible at this relaxation degree; do not spend Long<4>/Long<8> SDPs.
            return Ok(None);
        }
        if o.miss <= 1e-4 {
            let spread = o.sizes(&program.sizes);
            let lowest = spread
                .iter()
                .flatten()
                .map(|x| x.0)
                .fold(f64::INFINITY, f64::min);
            if o.miss < 1e-6 && lowest > 1e-9 {
                let x = f.plain(&o.x);
                if let Some(c) = self.settle(&mut f, &x, left)? {
                    return Ok(Some(c));
                }
            }
            if lowest <= 1e-3 {
                let ratios = o.ratios(&program.sizes);
                let list = (cuts(&ratios, true).into_iter().map(|c| (&ratios, c)))
                    .chain(cuts(&spread, false).into_iter().map(|c| (&spread, c)));
                let mut tried: Vec<Vec<Kernel<S::N>>> = Vec::new();
                for (spread, cut) in list {
                    let (kernels, true) = kernels(scalars, &below(spread, cut), &f.scale, left)?
                    else {
                        continue;
                    };
                    if kernels.iter().all(|k| k.pivots.is_empty()) || tried.contains(&kernels) {
                        continue;
                    }
                    let next = f.without(&kernels, left)?;
                    if let Some(c) = self.round(scalars, value, next, None, size, 1, left)? {
                        return Ok(Some(c));
                    }
                    tried.push(kernels);
                }
            }
        }
        self.narrow(scalars, value, &self.faces(), size, left)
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
            .map(|(b, f)| f.kernel(b.len()).apply(scalars, b, left))
            .collect::<Result<_>>()?;
        let mut wide = false;
        for _ in 0..12 {
            let Some(mut f) = self.frame(scalars, value, bases, size, left)? else {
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
                Look::Room(x) => {
                    let x = f.plain(&x);
                    return self.settle(&mut f, &x, left);
                }
                Look::Vanish(kernels) => bases = f.without(&kernels, left)?,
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
        let own = o.vanishing(&sizes);
        let (kernels, all) = kernels(self.system.scalars, &own, &self.scale, left)?;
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

    fn without(&self, kernels: &[Kernel<S::N>], left: &mut usize) -> Result<Vec<Vec<Row<S::N>>>> {
        let parts = self.bases.iter().zip(kernels);
        parts
            .map(|(b, k)| k.apply(self.system.scalars, b, left))
            .collect()
    }
}

impl<N: Clone + PartialEq> Face<N> {
    fn insert<S: Scalars<N = N>>(
        &mut self,
        scalars: &S,
        mut v: Vec<N>,
        left: &mut usize,
    ) -> Result<bool> {
        spend(left, self.rows.len() * v.len())?;
        let minus = |c: &N| scalars.minus(&scalars.number(&Q::zero()), c);
        let gather = |v: &mut [N], c: &N, row: &[N], left: &mut usize| -> Result<()> {
            for (x, y) in v.iter_mut().zip(row).filter(|x| !scalars.vanishes(x.1)) {
                scalars.gather(x, c, y, left)?;
            }
            Ok(())
        };
        for (p, row) in &self.rows {
            if !scalars.vanishes(&v[*p]) {
                let c = minus(&v[*p]);
                gather(&mut v, &c, row, left)?;
            }
        }
        let Some(p) = v.iter().position(|x| !scalars.vanishes(x)) else {
            return Ok(false);
        };
        let Some(by) = scalars.inverse(&v[p], left)? else {
            return Ok(false);
        };
        for x in &mut v {
            *x = scalars.times(x, &by, left)?;
        }
        for row in self.rows.values_mut().filter(|r| !scalars.vanishes(&r[p])) {
            let c = minus(&row[p]);
            gather(row, &c, &v, left)?;
        }
        self.rows.insert(p, v);
        Ok(true)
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
    fn apply<S: Scalars<N = N>>(
        &self,
        scalars: &S,
        basis: &[Row<N>],
        left: &mut usize,
    ) -> Result<Vec<Row<N>>> {
        if self.pivots.is_empty() {
            return Ok(basis.to_vec());
        }
        let zero = || scalars.number(&Q::zero());
        let mut out = vec![];
        for (i, by) in &self.others {
            let mut row: BTreeMap<usize, N> = basis[*i].iter().cloned().collect();
            for (p, c) in self
                .pivots
                .iter()
                .zip(by)
                .filter(|x| !scalars.vanishes(x.1))
            {
                let c = scalars.minus(&zero(), c);
                for (k, v) in &basis[*p] {
                    scalars.gather(row.entry(*k).or_insert_with(zero), &c, v, left)?;
                }
            }
            out.push(
                row.into_iter()
                    .filter(|x| !scalars.vanishes(&x.1))
                    .collect(),
            );
        }
        Ok(out)
    }
}

type Spread = Vec<Vec<(f64, Vec<f64>)>>;
const SINGULAR: &str = "singular system";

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
    left: &mut usize,
) -> Result<(Vec<Kernel<S::N>>, bool)> {
    let mut all = true;
    let mut out = vec![];
    for (own, scale) in spans.iter().zip(scale) {
        let own = own
            .iter()
            .map(|v| v.iter().zip(scale).map(|(a, b)| *a * T::of(*b)).collect());
        let own = kernel(scalars, own.collect(), scale.len(), left)?;
        out.push(own.unwrap_or_else(|| {
            all = false;
            Kernel {
                pivots: vec![],
                others: (0..scale.len()).map(|i| (i, vec![])).collect(),
            }
        }));
    }
    Ok((out, all))
}

// Bring the vectors to echelon form and read every entry as a short number.
fn kernel<S: Scalars, T: Real>(
    scalars: &S,
    mut v: Vec<Vec<T>>,
    n: usize,
    left: &mut usize,
) -> Result<Option<Kernel<S::N>>> {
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
        let largest = (k..v.len()).max_by(|a, b| size(&v[*a][i]).total_cmp(&size(&v[*b][i])));
        let Some(t) = largest else {
            break;
        };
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
        return Ok(None);
    }
    let rest: Vec<usize> = (0..n).filter(|i| !pivots.contains(i)).collect();
    // The finest reading of each vector in which no number looks like chance.
    let mut read = |r: &Vec<T>| -> Result<Option<Vec<S::N>>> {
        for k in (5..=T::READ).rev() {
            let tolerance = 10f64.powf(-0.5 * f64::from(k));
            let own = rest.iter().map(|i| r[*i].near(scalars, tolerance, left));
            let own: Option<_> = own.collect::<Result<_>>()?;
            if own.is_some() {
                return Ok(own);
            }
        }
        Ok(None)
    };
    let rows: Option<Vec<Vec<_>>> = v.iter().map(&mut read).collect::<Result<_>>()?;
    let kernel = |rows: Vec<Vec<S::N>>| {
        let column = |(k, i): (usize, &usize)| (*i, rows.iter().map(|r| r[k].clone()).collect());
        let others = rest.iter().enumerate().map(column).collect();
        Kernel { pivots, others }
    };
    Ok(rows.map(kernel))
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
                self.scalars.gather(&mut sum, v, x, left)?;
            }
        }
        Ok(self.scalars.minus(&self.right[r], &sum))
    }

    /// Give every chosen unknown the value that its row asks for.
    fn fill(
        &self,
        order: &Order,
        core: &Triangle<S::N>,
        x: &mut BTreeMap<usize, S::N>,
        left: &mut usize,
    ) -> Result<()> {
        let scalars = self.scalars;
        let right = order.core.iter().map(|r| self.open(*r, x, left));
        let mut right: Vec<S::N> = right.collect::<Result<_>>()?;
        for (r, _, _, others) in &core.steps {
            let own = right[*r].clone();
            for (k, by) in others {
                scalars.gather(&mut right[*k], by, &own, left)?;
            }
        }
        for (r, c, by, _) in core.steps.iter().rev() {
            let mut sum = scalars.number(&Q::zero());
            for (d, w) in core.rows[*r].iter().filter(|y| y.0 != c) {
                scalars.gather(&mut sum, w, &x[d], left)?;
            }
            let v = scalars.times(&scalars.minus(&right[*r], &sum), by, left)?;
            x.insert(*c, v);
        }
        for &(r, c) in order.peeled.iter().rev() {
            let v = self.rows[r].iter().find(|y| y.0 == c).unwrap();
            let by = self.scalars.inverse(&v.1, left)?;
            let own = self.open(r, x, left)?;
            let own = self.scalars.times(&own, &by.ok_or(SINGULAR)?, left)?;
            x.insert(c, own);
        }
        Ok(())
    }

    // Sparse elimination that starts with the shortest rows, maintaining
    // column-to-row incidence incrementally across pivots in flat vectors.
    fn triangle(&self, order: &Order, left: &mut usize) -> Result<Triangle<S::N>> {
        let scalars = self.scalars;
        let zero = || scalars.number(&Q::zero());
        let own = |r: &usize| {
            let own = self.rows[*r].iter().filter(|y| order.inner.contains(&y.0));
            own.cloned().collect()
        };
        let mut rows: Vec<BTreeMap<usize, S::N>> = order.core.iter().map(own).collect();
        let m = rows.len();
        let mut alive = vec![true; m];
        let mut col_rows: HashMap<usize, Vec<usize>> = HashMap::new();
        for (r, row) in rows.iter().enumerate() {
            for &d in row.keys() {
                col_rows.entry(d).or_default().push(r);
            }
        }
        let mut steps = Vec::with_capacity(m);
        for _ in 0..m {
            let Some(r) = (0..m).filter(|&i| alive[i]).min_by_key(|&i| rows[i].len()) else {
                break;
            };
            alive[r] = false;
            let row = std::mem::take(&mut rows[r]);
            for &d in row.keys() {
                if let Some(list) = col_rows.get_mut(&d) {
                    if let Some(pos) = list.iter().position(|&x| x == r) {
                        list.swap_remove(pos);
                    }
                }
            }
            let c = row
                .keys()
                .copied()
                .min_by_key(|d| col_rows.get(d).map_or(0, Vec::len))
                .ok_or(SINGULAR)?;
            let one = scalars.inverse(&row[&c], left)?.ok_or(SINGULAR)?;
            let mut affected = col_rows.remove(&c).unwrap_or_default();
            affected.sort_unstable();
            let mut others = Vec::with_capacity(affected.len());
            for k in affected {
                let Some(v) = rows[k].get(&c) else { continue };
                let by = scalars.minus(&zero(), &scalars.times(v, &one, left)?);
                spend(left, row.len())?;
                for (&d, w) in &row {
                    let was_present = rows[k].contains_key(&d);
                    let x = rows[k].entry(d).or_insert_with(zero);
                    scalars.gather(x, &by, w, left)?;
                    if scalars.vanishes(x) {
                        rows[k].remove(&d);
                        if was_present && d != c {
                            if let Some(list) = col_rows.get_mut(&d) {
                                if let Some(pos) = list.iter().position(|&x| x == k) {
                                    list.swap_remove(pos);
                                }
                            }
                        }
                    } else if !was_present && d != c {
                        col_rows.entry(d).or_default().push(k);
                    }
                }
                others.push((k, by));
            }
            rows[r] = row;
            steps.push((r, c, one, others));
        }
        Ok(Triangle { rows, steps })
    }
}
