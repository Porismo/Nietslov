//! Determinants. Each row multiplies the size of a determinant by its
//! distance from what the rows before it span. That bounds the size, and
//! among rows that are still free one must do at least the average share.
use super::{bits, name::put, Con, Op, Result, Solver, State, Step, Weight};
use crate::Nat;
use num_integer::{Integer, Roots};
use num_traits::{One, ToPrimitive};

/// The least and the greatest value of a cell.
pub(crate) type Cell = (i64, i64);
/// A line with more ways to take extreme values is bounded by its length.
const WAYS: usize = 1 << 13;

pub(crate) fn value(n: usize, at: Vec<i128>) -> i64 {
    large(n, at) as i64
}
/// The value of a square of numbers, row by row and without fractions.
fn large(n: usize, mut at: Vec<i128>) -> i128 {
    let (mut sign, mut last) = (1, 1);
    for k in 0..n {
        let Some(p) = (k..n).find(|&i| at[i * n + k] != 0) else {
            return 0;
        };
        if p != k {
            (0..n).for_each(|j| at.swap(p * n + j, k * n + j));
            sign = -sign;
        }
        let top = at[k * n + k];
        for i in k + 1..n {
            let f = at[i * n + k];
            for j in k + 1..n {
                at[i * n + j] = (at[i * n + j] * top - f * at[k * n + j]) / last;
            }
        }
        last = top;
    }
    sign * last
}

/// What each cell of one row is multiplied by.
pub(super) fn cofactors(n: usize, row: usize, at: impl Fn(usize, usize) -> i64) -> Vec<i64> {
    let minor = |j: usize| {
        let cells = (0..n).filter(|&i| i != row).flat_map(|i| {
            let at = &at;
            (0..n)
                .filter(move |&k| k != j)
                .map(move |k| i128::from(at(i, k)))
        });
        let sign = if (row + j) % 2 == 0 { 1 } else { -1 };
        sign * value(n - 1, cells.collect())
    };
    (0..n).map(minor).collect()
}

/// What some rows span: `d` is the square of their volume, and r * q * r the
/// square of the volume that they have together with one more row r.
#[derive(Clone)]
struct Span {
    d: i128,
    q: Vec<i128>,
}
impl Span {
    fn new(n: usize) -> Self {
        let q = (0..n * n).map(|i| i128::from(i % (n + 1) == 0)).collect();
        Self { d: 1, q }
    }
    /// None: a number is too large.
    fn with(&self, r: &[i64]) -> Option<Self> {
        let n = r.len();
        let dot = |i: usize| {
            (r.iter().zip(&self.q[i * n..]))
                .try_fold(0i128, |s, (&x, q)| s.checked_add(q.checked_mul(x.into())?))
        };
        let v = (0..n).map(dot).collect::<Option<Vec<_>>>()?;
        let d = (r.iter().zip(&v))
            .try_fold(0i128, |s, (&x, v)| s.checked_add(v.checked_mul(x.into())?))?;
        let q = (0..n * n).map(|k| {
            let square = v[k / n].checked_mul(v[k % n])?;
            Some(d.checked_mul(self.q[k])?.checked_sub(square)? / self.d)
        });
        Some(Self {
            d,
            q: q.collect::<Option<_>>()?,
        })
    }
    /// No row between these ends reaches further.
    fn most(&self, row: &[Cell]) -> Option<i128> {
        let far = |&(lo, hi): &Cell| i128::from(lo.abs().max(hi.abs())).pow(2);
        self.d.checked_mul(row.iter().map(far).sum())
    }
}

/// Rows of which some are settled. The others take one of the two ends in
/// each cell.
#[derive(Clone)]
struct Rows {
    n: usize,
    done: Vec<Vec<i64>>,
    /// Free rows, and how many there are of each kind.
    free: Vec<(Vec<Cell>, u32)>,
    /// Only the size of the determinant matters, so neither the order of
    /// lines nor their signs do. Otherwise the sign must be plus, and this is
    /// where the settled and the free rows belong.
    seats: Option<(Vec<usize>, Vec<usize>)>,
}

fn turned(&(lo, hi): &Cell) -> Cell {
    (-hi, -lo)
}
/// One of a line and its negative, and which.
fn normal(line: Vec<Cell>) -> (Vec<Cell>, i64) {
    let back: Vec<Cell> = line.iter().map(turned).collect();
    if back > line {
        (back, -1)
    } else {
        (line, 1)
    }
}
fn even(line: &[Cell]) -> bool {
    line.iter().all(|&(lo, hi)| lo == -hi)
}

/// Columns that look the same in every row can change places.
struct Class {
    columns: Vec<(usize, i64)>,
    line: Vec<Cell>,
}

/// A square whose cells lie around zero, and what its determinant is
/// divided by.
struct Whole {
    rows: Rows,
    scale: i128,
    /// It divides every determinant.
    grain: i128,
}

/// Turn the sign of the determinant if `back`. None: a number is too large.
fn whole(n: usize, cells: &[Cell], back: bool) -> Option<Whole> {
    let turn: Vec<Cell> = (0..n * n).map(|k| cells[k % n * n + k / n]).collect();
    let open = |c: &Cell| c.0 < c.1;
    // The middle that most open cells of a column have, and how many do not.
    let middle = |cells: &[Cell]| -> (Vec<i64>, usize) {
        let mut off = 0;
        let of = |j: usize| {
            let mut all: Vec<i64> = (0..n)
                .map(|i| cells[i * n + j])
                .filter(open)
                .map(|c| c.0 + c.1)
                .collect();
            all.sort_unstable();
            let best = all.chunk_by(|a, b| a == b).max_by_key(|c| c.len());
            let (x, k) = best.map_or((0, 0), |c| (c[0], c.len()));
            off += all.len() - k;
            x
        };
        let middle = (0..n).map(of).collect();
        (middle, off)
    };
    let lines = |cells: &[Cell]| cells.chunks(n).filter(|r| r.iter().any(open)).count();
    let (a, b) = (middle(cells), middle(&turn));
    let ((middle, _), cells) = if (b.1, lines(&turn)) < (a.1, lines(cells)) {
        (b, &turn[..])
    } else {
        (a, cells)
    };
    let mut rows: Vec<Vec<Cell>> = cells.chunks(n).map(<[_]>::to_vec).collect();
    let mut scale = 1;
    if middle.iter().any(|&m| m != 0) {
        // One more row and column hold the middle.
        let twice = middle.iter().any(|m| m % 2 != 0);
        let (f, half) = if twice { (2, 1) } else { (1, 2) };
        let shift: Vec<i64> = middle.iter().map(|m| m / half).collect();
        for row in &mut rows {
            (row.iter_mut().zip(&shift)).for_each(|(c, s)| *c = (f * c.0 - s, f * c.1 - s));
            row.insert(0, (1, 1));
        }
        let head = shift.iter().map(|&s| (-s, -s));
        rows.insert(0, [(1, 1)].into_iter().chain(head).collect());
        scale = i128::from(f).checked_pow(n as u32)?;
    }
    let n = rows.len();
    // Cells that all lie apart by multiples of a step: rows that their lower
    // ends do not tell apart are multiples of it.
    let step = (rows.iter().flatten()).fold(0, |g, c| super::gcd(g, c.1 - c.0));
    let low = rows.iter().flatten().map(|c| i128::from(c.0)).collect();
    let grain = i128::from(step.max(1)).checked_pow((n - rank(n, low)?) as u32)?;
    if back {
        rows[0].iter_mut().for_each(|c| *c = turned(c));
    }
    let mut seats = (vec![], vec![]);
    let (mut done, mut free) = (vec![], vec![]);
    for (i, row) in rows.into_iter().enumerate() {
        if row.iter().any(open) {
            seats.1.push(i);
            free.push((row, 1));
        } else {
            seats.0.push(i);
            done.push(row.iter().map(|c| c.0).collect());
        }
    }
    let seats = Some(seats);
    let mut rows = Rows {
        n,
        done,
        free,
        seats,
    };
    rows.relax();
    Some(Whole { rows, scale, grain })
}

fn rank(n: usize, mut at: Vec<i128>) -> Option<usize> {
    let (mut row, mut last) = (0, 1);
    for k in 0..n {
        let Some(p) = (row..n).find(|&i| at[i * n + k] != 0) else {
            continue;
        };
        (0..n).for_each(|j| at.swap(p * n + j, row * n + j));
        let top = at[row * n + k];
        for i in row + 1..n {
            let f = at[i * n + k];
            for j in k..n {
                let x = top.checked_mul(at[i * n + j])?;
                at[i * n + j] = x.checked_sub(f.checked_mul(at[row * n + j])?)? / last;
            }
        }
        last = top;
        row += 1;
    }
    Some(row)
}

impl Rows {
    fn classes(&self) -> Vec<Class> {
        let mut out: Vec<Class> = vec![];
        for j in 0..self.n {
            let done = self.done.iter().map(|r| (r[j], r[j]));
            let (line, sign) = normal(done.chain(self.free.iter().map(|f| f.0[j])).collect());
            match out.iter_mut().find(|c| c.line == line) {
                Some(c) => c.columns.push((j, sign)),
                None => out.push(Class {
                    columns: vec![(j, sign)],
                    line,
                }),
            }
        }
        out
    }

    /// If some change of places or signs keeps the choices but turns the sign
    /// of the determinant, only its size matters from here on.
    fn relax(&mut self) {
        if self.seats.is_none() {
            return;
        }
        let kinds: Vec<Vec<Cell>> = self.free.iter().map(|f| normal(f.0.clone()).0).collect();
        let twin = |i: usize| kinds[..i].contains(&kinds[i]) || even(&kinds[i]);
        let column = |c: &Class| c.columns.len() > 1 || even(&c.line);
        if !(0..kinds.len()).any(twin) && !self.classes().iter().any(column) {
            return;
        }
        self.seats = None;
        self.free.clear();
        for mut row in kinds {
            // The sign of a row is free. So is that of its only fixed cell.
            let mut fixed = row.iter_mut().filter(|c| c.0 != -c.1);
            if let (Some(c), None) = (fixed.next(), fixed.next()) {
                if c.0 == c.1 {
                    *c = (-c.0.abs(), c.0.abs());
                }
            }
            let row = normal(row).0;
            match self.free.iter_mut().find(|f| f.0 == row) {
                Some(f) => f.1 += 1,
                None => self.free.push((row, 1)),
            }
        }
    }

    /// The same with one more row settled.
    fn with(&self, kind: usize, row: Vec<i64>) -> Self {
        let mut new = self.clone();
        new.done.push(row);
        if new.free[kind].1 == 1 {
            new.free.remove(kind);
            if let Some((done, free)) = &mut new.seats {
                done.push(free.remove(kind));
            }
        } else {
            new.free[kind].1 -= 1;
        }
        new.relax();
        new
    }

    /// Is the determinant with this last row one that counts?
    fn counts(&self, row: &[i64]) -> bool {
        let Some((done, free)) = &self.seats else {
            return true;
        };
        let mut all = vec![0; self.n * self.n];
        let rows = self.done.iter().map(|r| &r[..]).chain([row]);
        for (r, &i) in rows.zip(done.iter().chain(free)) {
            (r.iter().zip(&mut all[i * self.n..])).for_each(|(x, a)| *a = i128::from(*x));
        }
        large(self.n, all) > 0
    }

    /// Visit the extreme rows of a kind with the squared volumes that they
    /// lead to, one of each lot that columns of a class or signs relate.
    /// None: there are too many or a number is too large.
    fn ends(
        &self,
        span: &Span,
        kind: usize,
        classes: &[Class],
        see: &mut dyn FnMut(&[i64], i128),
    ) -> Option<usize> {
        let n = self.n;
        let row = &self.free[kind].0;
        span.most(row)?.checked_mul(4)?;
        // Columns in order, with the greater value of the class first.
        let mut order: Vec<(usize, i64, i64, bool)> = vec![];
        let mut ways = 1usize;
        for c in classes {
            let (lo, hi) = c.line[self.done.len() + kind];
            for (k, &(j, sign)) in c.columns.iter().enumerate() {
                order.push((j, hi * sign, lo * sign, k > 0));
            }
            if lo < hi {
                ways = ways.saturating_mul(c.columns.len() + 1);
            }
        }
        if ways > WAYS {
            return None;
        }
        struct Walk<'a> {
            order: &'a [(usize, i64, i64, bool)],
            q: &'a [i128],
            n: usize,
            /// What each depth adds to the later columns.
            dots: Vec<i128>,
            row: Vec<i64>,
            see: &'a mut dyn FnMut(&[i64], i128),
            /// Only one of a row and its negative is needed.
            half: bool,
        }
        impl Walk<'_> {
            fn go(&mut self, k: usize, sum: i128, low: bool) {
                let Some(&(j, hi, lo, same)) = self.order.get(k) else {
                    (self.see)(&self.row, sum);
                    return;
                };
                for (x, down) in [(hi, false), (lo, true)] {
                    if (down && (hi == lo || self.half && k == 0))
                        || (same && low && !down && hi != lo)
                    {
                        continue;
                    }
                    let q = &self.q[j * self.n..];
                    let x128 = i128::from(x);
                    let sum = sum + x128 * (2 * self.dots[k * self.n + j] + x128 * q[j]);
                    for &(i, ..) in &self.order[k + 1..] {
                        self.dots[(k + 1) * self.n + i] = self.dots[k * self.n + i] + x128 * q[i];
                    }
                    self.row[j] = x;
                    self.go(k + 1, sum, down);
                }
            }
        }
        let mut walk = Walk {
            order: &order,
            q: &span.q,
            n,
            dots: vec![0; (n + 1) * n],
            row: vec![0; n],
            see,
            half: even(row),
        };
        walk.go(0, 0, false);
        Some(ways)
    }

    /// The whole square in an order that depends on what it is alone, as far
    /// as its symmetry allows. Equal names mean equal sizes.
    fn name(&self, classes: &[Class]) -> Box<[u8]> {
        let done = self.done.len();
        let (r, c) = (done + self.free.len(), classes.len());
        fn mix(a: u64, b: u64) -> u64 {
            super::name::mix(a, b)
        }
        let label = |c: Cell| mix(c.0 as u64, c.1 as u64);
        // The cell as it is, and with its sign turned.
        let labels: Vec<[u64; 2]> = (0..r * c)
            .map(|k| {
                let cell = classes[k % c].line[k / c];
                [label(cell), label(turned(&cell))]
            })
            .collect();
        // Settled rows count as none.
        let many = |i: usize| i.checked_sub(done).map_or(0, |i| self.free[i].1);
        // Each line has two points, one for each sign.
        let mut rows: Vec<u64> = (0..2 * r).map(|i| mix(1, many(i / 2).into())).collect();
        let size = |j: usize| classes[j].columns.len() as u64;
        let mut columns: Vec<u64> = (0..2 * c).map(|j| mix(2, size(j / 2))).collect();
        let mut known = 0;
        let mut sorted: Vec<u64> = vec![];
        loop {
            let look = |own: &[u64], other: &[u64], at: &dyn Fn(usize, usize) -> [u64; 2]| {
                let sum = |k: usize| {
                    let s = k % 2;
                    let near = (other.chunks(2).enumerate()).fold(0u64, |h, (j, o)| {
                        let l = at(k / 2, j);
                        h.wrapping_add(mix(o[0], l[s]))
                            .wrapping_add(mix(o[1], l[1 - s]))
                    });
                    mix(mix(own[k], near), own[k ^ 1])
                };
                (0..own.len()).map(sum).collect::<Vec<u64>>()
            };
            rows = look(&rows, &columns, &|i, j| labels[i * c + j]);
            columns = look(&columns, &rows, &|j, i| labels[i * c + j]);
            sorted.clear();
            sorted.extend(rows.iter().chain(&columns));
            sorted.sort_unstable();
            let count = 1 + sorted.windows(2).filter(|w| w[0] != w[1]).count();
            if count == sorted.len() {
                break;
            }
            if count <= known {
                let lots = sorted.chunk_by(|a, b| a == b).filter(|c| c.len() > 1);
                let tie = lots.min_by_key(|c| c.len()).unwrap()[0];
                let mut all = rows.iter_mut().chain(&mut columns);
                let one = all.find(|x| **x == tie).unwrap();
                *one = mix(*one, 99);
            }
            known = count;
        }
        let order = |color: &[u64]| {
            let mut at: Vec<usize> = (0..color.len()).collect();
            at.sort_unstable_by_key(|&k| color[k]);
            // The first of the two points of a line says which sign counts.
            at.retain(|&k| color[k] < color[k ^ 1]);
            at
        };
        let (rows, columns) = (order(&rows), order(&columns));
        // No other name starts with a zero.
        let mut key = vec![0];
        put(&mut key, r as u64);
        put(&mut key, c as u64);
        rows.iter().for_each(|&i| put(&mut key, many(i / 2).into()));
        columns.iter().for_each(|&j| put(&mut key, size(j / 2)));
        let mut number = |x: i64| put(&mut key, (x << 1 ^ x >> 63) as u64);
        for i in &rows {
            for j in &columns {
                let cell = classes[j / 2].line[i / 2];
                let (lo, hi) = if (i ^ j) & 1 == 0 {
                    cell
                } else {
                    turned(&cell)
                };
                number(lo);
                if i / 2 >= done {
                    number(hi - lo);
                }
            }
        }
        key.into_boxed_slice()
    }
}

/// The least x whose power is at least `t`.
fn root_up(t: Nat, k: u32) -> Option<i128> {
    let r = t.nth_root(k);
    let up = r.pow(k) < t;
    (r + u32::from(up)).to_i128()
}

/// The least and the greatest value of a determinant, or wider.
pub(crate) fn reach(cells: &[Cell]) -> Cell {
    let n = cells.len().isqrt();
    let length = |r: &[Cell]| r.iter().map(|c| c.0.abs().max(c.1.abs())).sum::<i64>();
    let plain = (cells.chunks(n)).fold(1i64, |p, r| p.saturating_mul(length(r)));
    let most = size(n, cells).map_or(plain, |s| s.min(plain));
    (-most, most)
}

/// The size of the determinant is at most this. None: too large to tell.
fn size(n: usize, cells: &[Cell]) -> Option<i64> {
    let w = whole(n, cells, false)?;
    let mut span = Span::new(w.rows.n);
    for r in &w.rows.done {
        span = span.with(r)?;
        if span.d == 0 {
            return Some(0);
        }
    }
    let classes = w.rows.classes();
    let (mut all, mut left) = (Nat::one(), 0);
    for kind in 0..w.rows.free.len() {
        let mut most = 0;
        let seen = (w.rows).ends(&span, kind, &classes, &mut |_, d| most = most.max(d));
        if seen.is_none() {
            most = span.most(&w.rows.free[kind].0)?;
        }
        let count = w.rows.free[kind].1;
        all *= Nat::from(most as u128).pow(count);
        left += count;
    }
    let size = if left == 0 {
        Nat::from(span.d as u128)
    } else {
        all / Nat::from(span.d as u128).pow(left - 1)
    };
    let size = size.sqrt().to_i128()?;
    ((size - size % w.grain) / w.scale).to_i64()
}

impl<W: Weight> Solver<'_, W> {
    /// The greatest size of a determinant, if it is at least `least`.
    fn widest(
        &mut self,
        grain: i128,
        rows: &Rows,
        span: &Span,
        least: i128,
    ) -> Result<Option<i128>> {
        let least = Integer::div_ceil(&least, &grain) * grain;
        let left: u32 = rows.free.iter().map(|f| f.1).sum();
        if left == 0 {
            let size = span.d.sqrt();
            return Ok((size >= least).then_some(size));
        }
        let classes = rows.classes();
        let before = self.steps;
        let mut key = None;
        self.spend(1)?;
        if left > 1 && rows.seats.is_none() {
            let name = rows.name(&classes);
            if let Some(k) = self.memo.get(&name) {
                let size = -i128::from(k.value.cost().unwrap_or(0));
                if k.exact || size < least {
                    self.hits += 1;
                    return Ok((k.exact && size >= least).then_some(size));
                }
            }
            key = Some(name);
        }
        // The free rows together must still do this much.
        let need = Nat::from(least as u128).pow(2) * Nat::from(span.d as u128).pow(left - 1);
        let mut most = vec![0i128; rows.free.len()];
        let mut seen = 0;
        for (kind, most) in most.iter_mut().enumerate() {
            let ways = rows.ends(span, kind, &classes, &mut |_, d| *most = d.max(*most));
            seen += ways.ok_or(TOO_MANY)?;
        }
        let all = (rows.free.iter().zip(&most))
            .fold(Nat::one(), |n, (f, &m)| n * Nat::from(m as u128).pow(f.1));
        // Take one kind. Even if the other rows do their utmost, one of the
        // rows of this kind does as much as they must on average.
        let mut next: Option<(usize, Vec<(i128, Vec<i64>)>)> = None;
        for (kind, &most) in most.iter().enumerate().filter(|_| all >= need) {
            let count = rows.free[kind].1;
            let share = (&need * Nat::from(most as u128).pow(count)).div_ceil(&all);
            let Some(from) = root_up(share, count) else {
                continue;
            };
            let from = from.max(1);
            let mut list = vec![];
            let ways = rows.ends(span, kind, &classes, &mut |r, d| {
                if d >= from {
                    list.push((d, r.to_vec()));
                }
            });
            seen += ways.ok_or(TOO_MANY)?;
            if next.as_ref().is_none_or(|n| list.len() < n.1.len()) {
                next = Some((kind, list));
            }
        }
        self.spend(seen >> 9)?;
        let (kind, mut next) = next.unwrap_or_default();
        next.sort_by(|a, b| b.0.cmp(&a.0));
        let (mut best, mut goal) = (None, least);
        for (d, row) in next {
            if left == 1 {
                if !rows.counts(&row) {
                    continue;
                }
                best = Some(d.sqrt()).filter(|s| *s >= goal);
                break;
            }
            let span = span.with(&row).ok_or(TOO_MANY)?;
            if let Some(size) = self.widest(grain, &rows.with(kind, row), &span, goal)? {
                best = Some(size);
                goal = size + 1;
            }
        }
        if let Some(key) = key {
            // What is stored for a miss: nothing is as large as this.
            let size = best.unwrap_or(least - 1) as i64;
            self.store(key, W::worth(-size), best.is_some(), self.steps - before);
        }
        Ok(best)
    }

    /// A part that asks for nothing but the most extreme determinant of
    /// cells that are free of each other. None: it is something else.
    pub(super) fn spread(&mut self, st: &State<W>, cap: Option<i64>) -> Result<Option<W>> {
        let Some(ask) = Ask::new(st, |v| self.place[v as usize] as usize, cap) else {
            return Ok(None);
        };
        let Some(w) = whole(ask.n, &ask.cells, ask.back) else {
            return Ok(None);
        };
        let mut span = Span::new(w.rows.n);
        for r in &w.rows.done {
            let Some(s) = span.with(r) else {
                return Ok(None);
            };
            span = s;
        }
        let found = if span.d == 0 {
            None
        } else {
            match self.widest(w.grain, &w.rows, &span, ask.least.max(1) * w.scale) {
                Err(e) if e == TOO_MANY => return Ok(None),
                found => found?,
            }
        };
        Ok(match found {
            Some(size) => ask.worth(size / w.scale),
            None if ask.least > 0 => Some(W::none()),
            // Only the size is known to be zero, or no sign is plus.
            None if w.rows.seats.is_some() && span.d > 0 => None,
            None => ask.worth(0),
        })
    }
}
const TOO_MANY: &str = "too many rows";

/// What a part asks of a determinant: its cost is an affine function of it.
struct Ask {
    n: usize,
    cells: Vec<Cell>,
    /// The determinant must be negative.
    back: bool,
    /// Smaller sizes cost too much.
    least: i128,
    /// What the other terms add up to at size 0, and per unit of size.
    base: i128,
    slope: i128,
    /// Their values with their costs, one list for each unknown.
    terms: Vec<Vec<(i64, i64)>>,
}
impl Ask {
    fn new<W: Weight>(st: &State<W>, at: impl Fn(u32) -> usize, cap: Option<i64>) -> Option<Self> {
        let [Con::Form(f)] = &st.cons[..] else {
            return None;
        };
        if f.op != Op::Equal || !st.pairs.is_empty() {
            return None;
        }
        let last = f.steps.len() - 1;
        let one = [(1, last as u32)];
        let (c, sum) = match &f.steps[last] {
            Step::Sum(c, ts) => (*c, &ts[..]),
            Step::Det(_) => (0, &one[..]),
            _ => return None,
        };
        let (mut det, mut terms) = (None, vec![]);
        let mut used = vec![0; st.vars.len()];
        for (k, j) in sum {
            match &f.steps[*j as usize] {
                Step::Det(ids) if det.is_none() => det = Some((*k, ids)),
                Step::Read(v, xs) => {
                    let i = at(*v);
                    used[i] += 1;
                    let cost = |p: usize| match &st.gain[i] {
                        Some(g) => g[p].cost(),
                        None => Some(0),
                    };
                    let list = bits(st.dom[i]).map(|p| Some((k * xs[p], cost(p)?)));
                    terms.push(list.collect::<Option<Vec<_>>>()?);
                }
                _ => return None,
            }
        }
        let (k, ids) = det?;
        let mut cells = Vec::with_capacity(ids.len());
        for &id in ids {
            cells.push(match &f.steps[id as usize] {
                Step::Sum(c, ts) if ts.is_empty() => (*c, *c),
                Step::Read(v, xs) => {
                    let i = at(*v);
                    used[i] += 1;
                    if st.gain[i].is_some() {
                        return None;
                    }
                    super::ends(xs, st.dom[i])
                }
                _ => return None,
            });
        }
        // Every unknown is read in one place only.
        if used.iter().any(|&u| u != 1) || f.steps.len() > st.vars.len() + ids.len() + 2 {
            return None;
        }
        // Each unit of the other terms costs the same.
        let mut price: Option<(i64, i64)> = None;
        for t in &terms {
            for x in t {
                let (dx, dc) = (x.0 - t[0].0, x.1 - t[0].1);
                if dx == 0 && dc != 0 {
                    return None;
                }
                let (a, b) = *price.get_or_insert((dx, dc));
                if a == 0 {
                    price = Some((dx, dc));
                }
                if i128::from(a) * i128::from(dc) != i128::from(b) * i128::from(dx) {
                    return None;
                }
            }
        }
        let (dx, dc) = price.filter(|p| p.0 != 0).unwrap_or((1, 0));
        // The coarse terms first leave little to choose for the others.
        let wide = |t: &Vec<(i64, i64)>| {
            let xs = t.iter().map(|x| x.0);
            xs.clone().max().unwrap_or(0) - xs.min().unwrap_or(0)
        };
        terms.sort_by_key(|t| -wide(t));
        let rhs = i128::from(f.rhs - c);
        let slope = i128::from(k.abs());
        let mut ask = Self {
            n: ids.len().isqrt(),
            cells,
            back: false,
            least: 0,
            base: rhs,
            slope,
            terms,
        };
        let flat: i128 = ask.terms.iter().map(|t| i128::from(t[0].0)).sum();
        if dc == 0 {
            // The others are settled, so the determinant is given.
            if ask.terms.iter().any(|t| t.iter().any(|x| x.0 != t[0].0)) {
                return None;
            }
            ask.least = Integer::div_ceil(&(rhs - flat).abs(), &slope);
            let up = rhs > flat;
            ask.slope = if up { -slope } else { slope };
            ask.back = up != (k > 0);
            return Some(ask);
        }
        // terms = rhs - k * det, cost = first costs + (terms - flat) * dc / dx
        let up = (dc > 0) == (dx > 0);
        // The sign that makes larger sizes cheaper.
        ask.slope = if up { -slope } else { slope };
        ask.back = up != (k > 0);
        let first: i128 = ask.terms.iter().map(|t| i128::from(t[0].1)).sum();
        if let Some(cap) = cap {
            // first + (rhs + slope * size - flat) * dc / dx < cap
            let (dx, dc) = (i128::from(dx.abs()), i128::from(dc.abs()));
            let sign = if up { 1 } else { -1 };
            // sign * (rhs - flat) * dc - slope * size * dc < (cap - first) * dx
            let over = sign * (rhs - flat) * dc - (i128::from(cap) - first) * dx;
            ask.least = Integer::div_floor(&over, &(slope * dc)) + 1;
        }
        Some(ask)
    }

    /// What it costs to have this size. None: the other terms cannot say it.
    fn worth<W: Weight>(&self, size: i128) -> Option<W> {
        let want = self.base + self.slope * size;
        fn find(terms: &[Vec<(i64, i64)>], want: i128) -> Option<i64> {
            let Some((t, rest)) = terms.split_first() else {
                return (want == 0).then_some(0);
            };
            let span = |f: fn(i64, i64) -> i64| -> i128 {
                let end = |t: &Vec<(i64, i64)>| t.iter().map(|x| x.0).reduce(f).unwrap_or(0);
                rest.iter().map(|t| i128::from(end(t))).sum()
            };
            let (lo, hi) = (span(i64::min), span(i64::max));
            t.iter().find_map(|&(x, c)| {
                let left = want - i128::from(x);
                if left < lo || left > hi {
                    return None;
                }
                Some(find(rest, left)? + c)
            })
        }
        find(&self.terms, want).map(W::worth)
    }
}
