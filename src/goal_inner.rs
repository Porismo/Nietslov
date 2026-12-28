//! Objectives that depend on the unknowns through one inner expression, such
//! as a power of a sum or a multiple of a determinant. The best values of the
//! inner expression are questions of their own, each with its certificate.
//! Steps that keep or turn the order lead from there to the objective.
//!
//! For a determinant the inner question is a weighted sum. A table E of m rows
//! that is positive at every point obeys, for each positive table W of numbers,
//!   det(W) * det(E) <= (sum of W * E / m)^m,
//! since the eigenvalues of W * E have a geometric mean of at most their
//! arithmetic mean. For any square table M, E = M * M^T has det(M)^2.
use super::{
    algebra, minors, rows_lean::plain_determinant, space, Domain, Graph, Id, Node, Problem, Tree,
};
use crate::{
    goal::{
        self,
        squares::{self, rational, Field, Poly},
        Answer, BoundProof, Certificate, Goal, PointTable, Resources, SCHEMA,
    },
    Int, Rational as Q, Result,
};
use num_integer::Integer;
use num_traits::{One, Pow, Signed, Zero};
use std::{cmp::Ordering, collections::BTreeMap};

#[path = "goal_inner_climb.rs"]
mod climb;

const BAD: &str = "invalid inner bound";
/// The longest printed expression.
const TEXT: usize = 1 << 18;

pub(in crate::goal) enum Step {
    Plus(Q),
    Times(Q),
    Power(u32),
}

/// Least and greatest value, as far as they are known.
pub(in crate::goal) type Ends = [Option<Poly>; 2];
type Rows = Vec<Vec<Q>>;
/// An expression of degree two at most. A term lists its unknowns.
type Form = BTreeMap<Vec<usize>, Q>;

/// Unknowns that meet in products. Each entry of a table is the sum over such
/// groups of a number times the linear forms of its two rows.
pub(in crate::goal) struct Group {
    pub lines: Vec<BTreeMap<usize, Q>>,
    pub numbers: Rows,
}

/// The table whose determinant is the inner expression.
pub(in crate::goal) struct Table {
    pub entries: Vec<Tree>,
    /// The determinant with an unknown for each entry.
    pub whole: Tree,
    pub weights: Rows,
    /// Only a table that is positive by its form has these.
    pub groups: Option<Vec<Group>>,
}

/// What an inner bound rests on, for a proof in another form.
pub(in crate::goal) struct Explained {
    /// The objective with the unknown after all others in the place of the
    /// inner expression.
    pub outer: Tree,
    pub inner: Tree,
    /// Whether the signs of the unknowns keep the inner one from being negative.
    pub plus: bool,
    /// Which certificates show its least and its greatest value.
    pub ends: [Option<usize>; 2],
    pub table: Option<Table>,
}

fn spend(left: &mut usize, n: usize) -> Result<()> {
    *left = left.checked_sub(n).ok_or("budget exhausted")?;
    Ok(())
}

fn power(field: &Field, a: &Poly, k: u32, left: &mut usize) -> Result<Poly> {
    let one = Poly::constant(Q::one());
    (0..k).try_fold(one, |p, _| field.product(&p, a, left))
}

/// The objective where the inner expression has this value.
fn along(field: &Field, steps: &[Step], v: Poly, left: &mut usize) -> Result<Poly> {
    let [low, _] = outward(field, steps, [Some(v.clone()), Some(v)], left)?;
    low.ok_or_else(|| BAD.into())
}

/// Which ends of the inner range decide one end of the objective. An even
/// power of something that is never negative keeps the order.
fn needed(steps: &[Step], end: usize, mut plus: bool) -> [bool; 2] {
    let mut turns = vec![];
    for step in steps {
        turns.push(matches!(step, Step::Power(k) if k % 2 == 0) && !plus);
        plus = match step {
            Step::Plus(q) => plus && !q.is_negative(),
            Step::Times(q) => plus && q.is_positive(),
            Step::Power(k) => plus || k % 2 == 0,
        };
    }
    let mut need = [end == 0, end == 1];
    for (step, both) in steps.iter().zip(turns).rev() {
        match step {
            Step::Times(q) if q.is_negative() => need.reverse(),
            _ if both => need = [true, true],
            _ => {}
        }
    }
    need
}

pub(in crate::goal) fn outward(
    field: &Field,
    steps: &[Step],
    mut ends: Ends,
    left: &mut usize,
) -> Result<Ends> {
    for step in steps {
        ends = match step {
            Step::Plus(q) => ends.map(|e| {
                let mut e = e?;
                e.combine(&Poly::constant(Q::one()), q);
                Some(e)
            }),
            Step::Times(q) => {
                let mut ends = ends.map(|e| Some(e?.scaled(q)));
                if q.is_negative() {
                    ends.reverse();
                }
                ends
            }
            Step::Power(k) => {
                let sign = |e: &Option<Poly>| field.sign(e.as_ref()?);
                let (low, high) = (sign(&ends[0]), sign(&ends[1]));
                let [low_end, high_end] =
                    ends.map(|e| e.map(|e| power(field, &e, *k, left)).transpose());
                let mut ends = [low_end?, high_end?];
                if k % 2 == 1 || low.is_some_and(Ordering::is_ge) {
                    ends
                } else if high.is_some_and(Ordering::is_le) {
                    ends.reverse();
                    ends
                } else {
                    // Zero may lie in between.
                    let top = match &ends {
                        [Some(a), Some(b)] => field
                            .sign(&a.minus(b))
                            .map(|s| if s.is_ge() { a } else { b })
                            .cloned(),
                        _ => None,
                    };
                    [Some(Poly::default()), top]
                }
            }
        };
    }
    Ok(ends)
}

/// The determinant of a table of numbers, or None if the table is not positive.
fn positive_determinant(rows: &Rows) -> Option<Q> {
    let mut a = rows.clone();
    let n = a.len();
    let mut out = Q::one();
    for k in 0..n {
        if !a[k][k].is_positive() {
            return None;
        }
        out *= &a[k][k];
        let top = a[k].clone();
        for row in &mut a[k + 1..] {
            let t = &row[k] / &top[k];
            row.iter_mut().zip(&top).for_each(|(x, y)| *x -= &t * y);
        }
    }
    let same = |i: usize, j: usize| rows[i][j] == rows[j][i];
    (0..n)
        .all(|i| rows[i].len() == n && (0..i).all(|j| same(i, j)))
        .then_some(out)
}

/// The declarations and rows of a question, without what it asks for.
fn facts(text: &str) -> Option<&str> {
    text.trim().rsplit_once(';').map(|x| x.0)
}

/// Whether a question has an inner expression, before any search.
pub(in crate::goal) fn reads(text: &str) -> bool {
    text.trim_start().starts_with("Model ")
        && algebra(text.trim()).is_ok_and(|p| match &p.space {
            Some(space::Plan::Factored(g)) if matches!(p.task, Goal::Minimum | Goal::Maximum) => {
                let (inner, steps) = g.wrapped();
                matches!(g.nodes[inner], Node::Det(_))
                    || steps.iter().any(|s| matches!(s, Step::Power(_)))
            }
            _ => false,
        })
}

pub(in crate::goal) fn discover(text: &str, left: &mut usize) -> Result<Option<Certificate>> {
    squares::metered(left, |left| find(text, left))
}

fn find(text: &str, left: &mut usize) -> Result<Option<Certificate>> {
    let p = algebra(text.trim())?;
    let Some(space::Plan::Factored(g)) = &p.space else {
        return Ok(None);
    };
    let (inner, steps) = g.wrapped();
    let end = usize::from(p.task == Goal::Maximum);
    let need = needed(&steps, end, g.plus(inner));
    let found = if let Node::Det(ids) = &g.nodes[inner] {
        g.determinant(&p, text, ids, left)?
    } else {
        g.range(&p, text, inner, need, left)?
    };
    let Some(((example, points), weights, bounds)) = found else {
        return Ok(None);
    };
    let mut field = Field::default();
    let Some(best) = g.outer(&mut field, &p, text, &weights, &bounds, left)? else {
        return Ok(None);
    };
    let value = field.write(&best);
    let holds = g.carried(&p, &example, &points, &bounds, &value, left)?;
    let proof = BoundProof::Inner { weights, bounds };
    let answer = Answer::Bound {
        value,
        example,
        points,
        proof,
    };
    Ok(holds.then(|| Certificate::direct(text, answer)))
}

/// The declared unknowns, or a table of dot products in their place.
type Point = (BTreeMap<String, String>, Vec<PointTable>);
type Found = (Point, Vec<Vec<String>>, Vec<Certificate>);

/// Answer an inner question by a bound with a proof. A best point may be known.
fn solve(
    text: &str,
    known: Option<&BTreeMap<String, String>>,
    left: &mut usize,
) -> Result<Option<Certificate>> {
    // Each way may use half of what is left.
    let half = |left: &mut usize, run: &dyn Fn(&mut usize) -> Result<Option<Certificate>>| {
        squares::coarse(left, |left| {
            let all = squares::share(*left, 2);
            let mut own = all;
            let found = run(&mut own);
            *left -= all - own;
            found.ok().flatten()
        })
    };
    if let Some(x) = known {
        let split = |left: &mut usize| {
            let p = algebra(text.trim())?;
            let Some(space::Plan::Factored(g)) = &p.space else {
                return Ok(None);
            };
            let found = squares::metered(left, |left| g.multipliers(&p, known, left))?;
            Ok(found.map(|answer| Certificate::direct(text, answer)))
        };
        if let Some(c) =
            half(left, &split).or_else(|| half(left, &|left| squares::meets(text, x, left)))
        {
            return Ok(Some(c));
        }
    }
    let general = |left: &mut usize| {
        let found = goal::discover_with_resources(text, Resources::with_work(*left));
        *left -= found.work.min(*left);
        Ok(found
            .certificate
            .filter(|c| matches!(c.answer, Answer::Bound { .. })))
    };
    Ok(half(left, &general))
}

impl Graph {
    fn constants(&self) -> Vec<Option<Q>> {
        let mut out: Vec<Option<Q>> = vec![];
        for node in &self.nodes {
            let get = |i: &Id| out[*i].clone();
            out.push(match node {
                Node::Num(n) => Some(Q::from_integer((*n).into())),
                Node::Binary(op, a, b) => get(a).zip(get(b)).and_then(|(a, b)| match op {
                    '+' => Some(a + b),
                    '-' => Some(a - b),
                    '*' => Some(a * b),
                    '/' if !b.is_zero() => Some(a / b),
                    _ => None,
                }),
                Node::Power(a, k) if *k <= 64 => get(a).map(|a| Pow::pow(a, *k)),
                _ => None,
            });
        }
        out
    }

    /// Whether the signs of the unknowns keep an expression from being negative.
    fn plus(&self, id: Id) -> bool {
        let mut out: Vec<bool> = vec![];
        for node in &self.nodes[..=id] {
            let sign = match node {
                Node::Num(n) => *n >= 0,
                Node::Var(v) => matches!(self.domains[*v], Domain::Positive | Domain::Nonnegative),
                Node::Power(a, k) => k % 2 == 0 || out[*a],
                Node::Binary('+' | '*' | '/', a, b) => out[*a] && out[*b],
                _ => false,
            };
            out.push(sign);
        }
        out[id]
    }

    /// The innermost expression that the objective wraps, and the steps from
    /// there outwards.
    fn wrapped(&self) -> (Id, Vec<Step>) {
        let c = self.constants();
        let (mut inner, mut steps) = (self.target, vec![]);
        loop {
            inner = match &self.nodes[inner] {
                Node::Power(a, k) if (1..=64).contains(k) => {
                    steps.push(Step::Power(*k));
                    *a
                }
                Node::Binary(op, a, b) => match (op, &c[*a], &c[*b]) {
                    ('+', _, Some(q)) => {
                        steps.push(Step::Plus(q.clone()));
                        *a
                    }
                    ('+', Some(q), _) => {
                        steps.push(Step::Plus(q.clone()));
                        *b
                    }
                    ('-', _, Some(q)) => {
                        steps.push(Step::Plus(-q));
                        *a
                    }
                    ('-', Some(q), _) => {
                        steps.extend([Step::Plus(q.clone()), Step::Times(-Q::one())]);
                        *b
                    }
                    ('*', _, Some(q)) if !q.is_zero() => {
                        steps.push(Step::Times(q.clone()));
                        *a
                    }
                    ('*', Some(q), _) if !q.is_zero() => {
                        steps.push(Step::Times(q.clone()));
                        *b
                    }
                    ('/', _, Some(q)) if !q.is_zero() => {
                        steps.push(Step::Times(q.recip()));
                        *a
                    }
                    _ => break,
                },
                _ => break,
            };
        }
        steps.reverse();
        (inner, steps)
    }

    /// Write an expression in the language of the question. `level` is one
    /// inside a sum, two in a product, three before a slash's right side and
    /// four under a power.
    fn print(&self, id: Id, names: &[String], level: u8, out: &mut String) -> Option<()> {
        if out.len() > TEXT {
            return None;
        }
        let own = match &self.nodes[id] {
            Node::Binary('+' | '-', ..) => 1,
            Node::Binary('*' | '/', ..) => 2,
            Node::Power(..) => 3,
            Node::Num(n) if *n < 0 => 0,
            _ => 4,
        };
        if own < level {
            out.push('(');
        }
        match &self.nodes[id] {
            Node::Var(i) => out.push_str(names.get(*i)?),
            Node::Num(n) => out.push_str(&n.to_string()),
            Node::Binary(op @ ('+' | '-' | '*' | '/'), a, b) => {
                self.print(*a, names, own, out)?;
                out.push(*op);
                self.print(*b, names, own + 1, out)?;
            }
            Node::Binary(op @ ('>' | '<'), a, b) => {
                out.push_str(if *op == '>' { "max(" } else { "min(" });
                self.print(*a, names, 1, out)?;
                out.push(',');
                self.print(*b, names, 1, out)?;
                out.push(')');
            }
            Node::Binary(..) => return None,
            Node::Power(a, k) => {
                self.print(*a, names, 4, out)?;
                out.push_str(&format!("^{k}"));
            }
            Node::Det(ids) => {
                let n = ids.len().isqrt();
                out.push_str("det([");
                for (i, id) in ids.iter().enumerate() {
                    out.push_str(if i % n > 0 {
                        ","
                    } else if i > 0 {
                        "],["
                    } else {
                        "["
                    });
                    self.print(*id, names, 1, out)?;
                }
                out.push_str("]])");
            }
            Node::Call(name, ids) => {
                out.push_str(name);
                for (i, id) in ids.iter().enumerate() {
                    out.push(if i > 0 { ',' } else { '(' });
                    self.print(*id, names, 1, out)?;
                }
                out.push(')');
            }
        }
        if own < level {
            out.push(')');
        }
        Some(())
    }

    fn range_text(&self, p: &Problem, text: &str, inner: Id, end: usize) -> Option<String> {
        let mut out = format!("{}; {} ", facts(text)?, ["minimum", "maximum"][end]);
        self.print(inner, &p.vars, 1, &mut out)?;
        Some(out)
    }

    fn range(
        &self,
        p: &Problem,
        text: &str,
        inner: Id,
        need: [bool; 2],
        left: &mut usize,
    ) -> Result<Option<Found>> {
        let mut bounds = vec![];
        for end in (0..2).filter(|&end| need[end]) {
            let Some(own) = self.range_text(p, text, inner, end) else {
                return Ok(None);
            };
            let Some(c) = solve(&own, None, left)? else {
                return Ok(None);
            };
            bounds.push(c);
        }
        // The objective is best where one of the inner questions is.
        let (end, steps) = (usize::from(p.task == Goal::Maximum), self.wrapped().1);
        let mut best: Option<(Poly, Point)> = None;
        let mut field = Field::default();
        for c in &bounds {
            let Answer::Bound {
                value,
                example,
                points,
                ..
            } = &c.answer
            else {
                return Ok(None);
            };
            let value = field.read(value)?;
            let v = along(&field, &steps, value, left)?;
            let better = |b: &Poly| {
                field.sign(&v.minus(b)) == Some([Ordering::Less, Ordering::Greater][end])
            };
            if best.as_ref().is_none_or(|b| better(&b.0)) {
                best = Some((v, (example.clone(), points.clone())));
            }
        }
        Ok(best.map(|(_, point)| (point, vec![], bounds)))
    }

    /// The question about a weighted sum of the entries of E. Without
    /// `positive`, E is the table times itself turned over.
    fn weighted_text(
        &self,
        p: &Problem,
        text: &str,
        ids: &[Id],
        positive: bool,
        weights: &Rows,
    ) -> Option<String> {
        let (facts, m) = (facts(text)?, weights.len());
        let mut name = String::from("part");
        while facts.contains(&name) {
            name.push('t');
        }
        let mut out = facts.to_owned();
        let mut entries = vec![];
        for id in ids {
            let mut own = String::new();
            self.print(*id, &p.vars, 1, &mut own)?;
            entries.push(own);
        }
        let used = |i: usize, j: usize| !weights[i][j].is_zero();
        if !positive {
            // Name the entries of the table itself first.
            for (k, e) in entries.iter_mut().enumerate() {
                if !matches!(self.nodes[ids[k]], Node::Var(_)) {
                    let own = format!("{name}{k}");
                    out += &format!("; let {own}={e}");
                    *e = own;
                }
            }
        }
        let mut sum = vec![];
        for i in 0..m {
            for j in (i..m).filter(|&j| used(i, j)) {
                let own = if positive {
                    entries[i * m + j].clone()
                } else {
                    let product =
                        |k: usize| format!("{}*{}", entries[i * m + k], entries[j * m + k]);
                    (0..m).map(product).collect::<Vec<_>>().join("+")
                };
                out += &format!("; let {name}{i}_{j}={own}");
                let by = if i == j {
                    weights[i][j].clone()
                } else {
                    &weights[i][j] + &weights[j][i]
                };
                sum.push(format!("({by})*{name}{i}_{j}"));
            }
            if out.len() > TEXT {
                return None;
            }
        }
        Some(format!("{out}; maximum {}", sum.join("+")))
    }

    fn determinant(
        &self,
        p: &Problem,
        text: &str,
        ids: &[Id],
        left: &mut usize,
    ) -> Result<Option<Found>> {
        let m = ids.len().isqrt();
        let positive = self.positive_table(ids, left)?.is_some();
        let mut tried: Vec<Rows> = vec![];
        for start in 0..8 {
            let climbed = self.climb(ids, start, left);
            let Some((x, near)) = climbed? else { continue };
            // The best weights are the inverse of the best table.
            let product = |i: usize, j: usize| {
                (0..m)
                    .map(|k| near[i * m + k] * near[j * m + k])
                    .sum::<f64>()
            };
            let entry = |i: usize, j: usize| {
                if positive {
                    near[i * m + j]
                } else {
                    product(i, j)
                }
            };
            let mut field = Field::default();
            let table: Option<Vec<Vec<Poly>>> = (0..m)
                .map(|i| {
                    (0..m)
                        .map(|j| squares::recognise(&mut field, entry(i.min(j), i.max(j))))
                        .collect()
                })
                .collect();
            let Some(table) = table else { continue };
            let Some(inverse) = squares::inverse(&field, &table, left)? else {
                continue;
            };
            let Some(weights) = inverse
                .iter()
                .map(|r| r.iter().map(rational).collect())
                .collect::<Option<Rows>>()
            else {
                continue;
            };
            let by = weights
                .iter()
                .flatten()
                .fold(Int::one(), |l, q| l.lcm(q.denom()));
            let common = weights
                .iter()
                .flatten()
                .fold(Int::zero(), |g, q| g.gcd(&(q.numer() * (&by / q.denom()))));
            let by = Q::new(by, common.max(Int::one()));
            let weights: Rows = weights
                .iter()
                .map(|r| r.iter().map(|q| q * &by).collect())
                .collect();
            if tried.contains(&weights) || positive_determinant(&weights).is_none() {
                continue;
            }
            tried.push(weights.clone());
            // Every entry takes part here, so that all points show themselves.
            let all: Rows = (0..m)
                .map(|i| {
                    (0..m)
                        .map(|j| Q::from_integer((1 + i.min(j) * m + i.max(j)).into()))
                        .collect()
                })
                .collect();
            let Some(probe) = self.weighted_text(p, text, ids, positive, &all) else {
                return Ok(None);
            };
            let settled = squares::settle(&probe, &x, left);
            let Some((field, exact)) = settled? else {
                continue;
            };
            let holds = self.settled(&field, &exact, left);
            if holds?.is_none() {
                continue;
            }
            let Some(own) = self.weighted_text(p, text, ids, positive, &weights) else {
                return Ok(None);
            };
            let example = p
                .vars
                .iter()
                .zip(&exact)
                .map(|(n, x)| (n.clone(), field.write(x)))
                .collect();
            let Some(c) = solve(&own, Some(&example), left)? else {
                continue;
            };
            let weights = weights
                .iter()
                .map(|r| r.iter().map(Q::to_string).collect())
                .collect();
            return Ok(Some(((example, vec![]), weights, vec![c])));
        }
        Ok(None)
    }

    /// The end of the objective that the inner certificates prove.
    fn outer(
        &self,
        field: &mut Field,
        p: &Problem,
        text: &str,
        weights: &[Vec<String>],
        bounds: &[Certificate],
        left: &mut usize,
    ) -> Result<Option<Poly>> {
        let (inner, steps) = self.wrapped();
        let mut values = vec![];
        for c in bounds {
            let Answer::Bound { value, .. } = &c.answer else {
                return Ok(None);
            };
            if c.schema != SCHEMA
                || c.depth != 0
                || c.projection.is_some()
                || c.composition.is_some()
            {
                return Ok(None);
            }
            squares::coarse(left, |left| goal::check_bound(&c.problem, &c.answer, left))?;
            values.push(field.read(value)?);
        }
        let end = usize::from(p.task == Goal::Maximum);
        let mut ends: Ends = [self.plus(inner).then(Poly::default), None];
        if weights.is_empty() {
            for (c, value) in bounds.iter().zip(values) {
                let place = (0..2)
                    .find(|&e| self.range_text(p, text, inner, e).as_ref() == Some(&c.problem));
                ends[place.ok_or(BAD)?] = Some(value);
            }
            return Ok(outward(field, &steps, ends, left)?[end].take());
        }
        let (Node::Det(ids), [c], [sum]) = (&self.nodes[inner], bounds, &values[..]) else {
            return Ok(None);
        };
        let number = |t: &String| goal::projection::number(t);
        let weights = weights
            .iter()
            .map(|r| r.iter().map(number).collect::<Result<Vec<_>>>())
            .collect::<Result<Rows>>()?;
        let m = weights.len();
        let positive = self.positive_table(ids, left)?.is_some();
        let Some(det) = positive_determinant(&weights).filter(|_| m * m == ids.len()) else {
            return Ok(None);
        };
        if self
            .weighted_text(p, text, ids, positive, &weights)
            .as_ref()
            != Some(&c.problem)
        {
            return Ok(None);
        }
        let mean = sum.scaled(&Q::new(Int::one(), m.into()));
        let top = power(field, &mean, m as u32, left)?.scaled(&det.recip());
        // The bound is on the square of a table that is not positive itself.
        let ends = match &steps[..] {
            _ if positive => outward(field, &steps, [Some(Poly::default()), Some(top)], left)?,
            [Step::Power(k), rest @ ..] if k % 2 == 0 => {
                let own = outward(
                    field,
                    &[Step::Power(k / 2)],
                    [Some(Poly::default()), Some(top)],
                    left,
                )?;
                outward(field, rest, own, left)?
            }
            _ => {
                let Some(root) = field.sqrt(&top) else {
                    return Ok(None);
                };
                outward(
                    field,
                    &steps,
                    [Some(root.scaled(&-Q::one())), Some(root)],
                    left,
                )?
            }
        };
        let [low, high] = ends;
        Ok(if end == 0 { low } else { high })
    }

    /// The parts of an inner bound that holds.
    pub(in crate::goal) fn explained_inner(
        &self,
        p: &Problem,
        text: &str,
        (weights, bounds): (&[Vec<String>], &[Certificate]),
        left: &mut usize,
    ) -> Result<Explained> {
        let (inner, _) = self.wrapped();
        let ids = match &self.nodes[inner] {
            Node::Det(ids) if !weights.is_empty() => &ids[..],
            _ => &[],
        };
        let entries = self.expressions(ids, None)?;
        let place = |end: usize| {
            let own = self.range_text(p, text, inner, end)?;
            bounds.iter().position(|c| c.problem == own)
        };
        let one = |id: Id, named| self.expressions(&[id], named).map(|mut t| t.remove(0));
        let mut out = Explained {
            outer: one(self.target, Some(inner))?,
            inner: one(inner, None)?,
            plus: self.plus(inner),
            ends: [0, 1].map(place),
            table: None,
        };
        if !weights.is_empty() {
            let number = |t: &String| goal::projection::number(t);
            let rows = weights.iter().map(|r| r.iter().map(number).collect());
            out.table = Some(Table {
                entries,
                whole: plain_determinant(ids.len().isqrt())?,
                weights: rows.collect::<Result<_>>()?,
                groups: self.positive_table(ids, left)?,
            });
        }
        Ok(out)
    }

    pub(in crate::goal) fn check_inner(
        &self,
        p: &Problem,
        text: &str,
        answer: &Answer,
        left: &mut usize,
    ) -> Result<()> {
        let Answer::Bound {
            value,
            example,
            points,
            proof: BoundProof::Inner { weights, bounds },
        } = answer
        else {
            return Err(BAD.into());
        };
        squares::metered(left, |left| {
            let mut field = Field::default();
            let best = self
                .outer(&mut field, p, text, weights, bounds, left)?
                .ok_or(BAD)?;
            let best = best.minus(&field.read(value)?);
            let same = field.reduce(best).is_zero();
            let valid = same && self.carried(p, example, points, bounds, value, left)?;
            valid.then_some(()).ok_or_else(|| BAD.into())
        })
    }

    /// The same for a point that dot products may give. Then it has to be the
    /// one of an inner certificate, which checks it, and the objective follows
    /// from the inner value there.
    fn carried(
        &self,
        p: &Problem,
        example: &BTreeMap<String, String>,
        points: &[PointTable],
        bounds: &[Certificate],
        value: &str,
        left: &mut usize,
    ) -> Result<bool> {
        if points.is_empty() {
            return self.reaches(p, example, value, left);
        }
        let (inner, steps) = self.wrapped();
        if matches!(self.nodes[inner], Node::Det(_)) {
            return Ok(false);
        }
        let mut field = Field::default();
        let asked = field.read(value)?;
        for c in bounds {
            let Answer::Bound {
                value,
                example: x,
                points: t,
                ..
            } = &c.answer
            else {
                continue;
            };
            if x == example && t == points {
                let own = field.read(value)?;
                let own = along(&field, &steps, own, left)?;
                return Ok(field.reduce(own.minus(&asked)).is_zero());
            }
        }
        Ok(false)
    }

    /// Whether a point of exact numbers meets every row and has this value.
    pub(in crate::goal) fn reaches(
        &self,
        p: &Problem,
        example: &BTreeMap<String, String>,
        value: &str,
        left: &mut usize,
    ) -> Result<bool> {
        let mut field = Field::default();
        let x = p
            .vars
            .iter()
            .map(|n| field.read(example.get(n).ok_or(BAD)?))
            .collect::<Result<Vec<_>>>()?;
        let value = field.read(value)?;
        let found = self.settled(&field, &x, left)?;
        Ok(example.len() == x.len()
            && found.is_some_and(|v| field.reduce(v.minus(&value)).is_zero()))
    }

    /// Expand expressions of degree two at most.
    fn quadratic(&self, ids: &[Id], left: &mut usize) -> Result<Option<Vec<Form>>> {
        let mut need = vec![false; self.nodes.len()];
        ids.iter().for_each(|&i| need[i] = true);
        self.reach(&mut need);
        let mut done: Vec<Option<Form>> = vec![None; self.nodes.len()];
        let product = |a: &Form, b: &Form, left: &mut usize| -> Result<Option<Form>> {
            spend(left, a.len() * b.len())?;
            let mut out = Form::new();
            for ((m, x), (n, y)) in a.iter().flat_map(|a| b.iter().map(move |b| (a, b))) {
                let mut m = [&m[..], &n[..]].concat();
                m.sort_unstable();
                if m.len() > 2 {
                    return Ok(None);
                }
                *out.entry(m).or_insert_with(Q::zero) += x * y;
            }
            out.retain(|_, c| !c.is_zero());
            Ok(Some(out))
        };
        for (i, node) in self.nodes.iter().enumerate().filter(|(i, _)| need[*i]) {
            let get = |i: &Id| done[*i].as_ref();
            let next = match node {
                Node::Var(v) => Some([(vec![*v], Q::one())].into()),
                Node::Num(n) => Some(if *n == 0 {
                    Form::new()
                } else {
                    [(vec![], Q::from_integer((*n).into()))].into()
                }),
                Node::Binary(op @ ('+' | '-'), a, b) => get(a).zip(get(b)).map(|(a, b)| {
                    let mut out = a.clone();
                    for (m, c) in b {
                        let to = out.entry(m.clone()).or_insert_with(Q::zero);
                        if *op == '+' {
                            *to += c
                        } else {
                            *to -= c
                        }
                    }
                    out.retain(|_, c| !c.is_zero());
                    out
                }),
                Node::Binary('*', a, b) => match get(a).zip(get(b)) {
                    Some((a, b)) => product(a, b, left)?,
                    None => None,
                },
                Node::Power(a, 1) => get(a).cloned(),
                Node::Power(a, 2) => match get(a) {
                    Some(a) => product(a, a, left)?,
                    None => None,
                },
                _ => None,
            };
            done[i] = next;
        }
        Ok(ids.iter().map(|&i| done[i].clone()).collect())
    }

    /// Mark everything that the marked expressions need.
    fn reach(&self, need: &mut [bool]) {
        for (i, node) in self.nodes.iter().enumerate().rev() {
            if need[i] {
                match node {
                    Node::Var(_) | Node::Num(_) => {}
                    Node::Binary(_, a, b) => (need[*a], need[*b]) = (true, true),
                    Node::Power(a, _) => need[*a] = true,
                    Node::Det(ids) | Node::Call(_, ids) => ids.iter().for_each(|&i| need[i] = true),
                }
            }
        }
    }

    /// The groups of a table that is positive at every point because of its
    /// form. Unknowns that meet in a product belong to one group. In each
    /// group every row has one linear form, and entry (i, j) is a number times
    /// the forms of rows i and j. The numbers have to make a positive table.
    fn positive_table(&self, ids: &[Id], left: &mut usize) -> Result<Option<Vec<Group>>> {
        let m = ids.len().isqrt();
        let Some(forms) = self.quadratic(ids, left)? else {
            return Ok(None);
        };
        if (0..m).any(|i| (0..i).any(|j| forms[i * m + j] != forms[j * m + i]))
            || forms.iter().flat_map(BTreeMap::keys).any(|t| t.len() != 2)
        {
            return Ok(None);
        }
        let mut group: Vec<usize> = (0..self.domains.len()).collect();
        fn root(group: &[usize], mut i: usize) -> usize {
            while group[i] != i {
                i = group[i];
            }
            i
        }
        for t in forms.iter().flat_map(BTreeMap::keys) {
            let (a, b) = (root(&group, t[0]), root(&group, t[1]));
            group[a.max(b)] = a.min(b);
        }
        let mut names: Vec<usize> = forms
            .iter()
            .flat_map(BTreeMap::keys)
            .map(|t| root(&group, t[0]))
            .collect();
        names.sort_unstable();
        names.dedup();
        let mut out = vec![];
        for g in names {
            spend(left, 4 * forms.iter().map(BTreeMap::len).sum::<usize>())?;
            let own = |i: usize, j: usize| {
                let part = forms[i * m + j]
                    .iter()
                    .filter(|(t, _)| root(&group, t[0]) == g);
                part.map(|(t, c)| (t.clone(), c.clone()))
                    .collect::<BTreeMap<_, _>>()
            };
            let product = |a: &BTreeMap<usize, Q>, b: &BTreeMap<usize, Q>, c: &Q| {
                let mut out: BTreeMap<Vec<usize>, Q> = BTreeMap::new();
                for ((i, x), (j, y)) in a.iter().flat_map(|a| b.iter().map(move |b| (a, b))) {
                    *out.entry(vec![*i.min(j), *i.max(j)])
                        .or_insert_with(Q::zero) += x * y * c;
                }
                out.retain(|_, c| !c.is_zero());
                out
            };
            let mut lines: Vec<BTreeMap<usize, Q>> = vec![];
            let mut table = vec![vec![Q::zero(); m]; m];
            for (i, entries) in table.iter_mut().enumerate() {
                let square = own(i, i);
                let Some((t, c)) = square.iter().find(|(t, _)| t[0] == t[1]) else {
                    if !square.is_empty() {
                        return Ok(None);
                    }
                    lines.push(BTreeMap::new());
                    continue;
                };
                let (a, half) = (t[0], (c * Q::from_integer(2.into())).recip());
                let mut line: BTreeMap<usize, Q> = [(a, Q::one())].into();
                for (t, c) in square
                    .iter()
                    .filter(|(t, _)| t[0] != t[1] && t.contains(&a))
                {
                    line.insert(t[0] + t[1] - a, c * &half);
                }
                if product(&line, &line, c) != square {
                    return Ok(None);
                }
                entries[i] = c.clone();
                lines.push(line);
            }
            for (i, j) in (0..m).flat_map(|i| (0..i).map(move |j| (i, j))) {
                let entry = own(i, j);
                let Some((t, c)) = entry.iter().next() else {
                    continue;
                };
                let all = product(&lines[i], &lines[j], &Q::one());
                let Some(by) = all.get(t).map(|a| c / a) else {
                    return Ok(None);
                };
                if product(&lines[i], &lines[j], &by) != entry {
                    return Ok(None);
                }
                table[i][j] = by.clone();
                table[j][i] = by;
            }
            if !squares::semidefinite(&table, left)? {
                return Ok(None);
            }
            out.push(Group {
                lines,
                numbers: table,
            });
        }
        Ok(Some(out))
    }

    /// The objective at an exact point, or None if the point misses a row.
    fn settled(&self, field: &Field, x: &[Poly], left: &mut usize) -> Result<Option<Poly>> {
        if !self.distinct.is_empty() {
            return Ok(None);
        }
        let mut need = vec![false; self.nodes.len()];
        need[self.target] = true;
        self.rows
            .iter()
            .for_each(|&(a, _, b)| (need[a], need[b]) = (true, true));
        self.reach(&mut need);
        let one = Poly::constant(Q::one());
        let mut out = vec![Poly::default(); self.nodes.len()];
        for (i, node) in self.nodes.iter().enumerate().filter(|(i, _)| need[*i]) {
            spend(left, 1)?;
            let next = match node {
                Node::Var(v) => Some(x[*v].clone()),
                Node::Num(n) => Some(Poly::constant(Q::from_integer((*n).into()))),
                Node::Binary('+', a, b) => {
                    let mut sum = out[*a].clone();
                    sum.combine(&out[*b], &Q::one());
                    Some(sum)
                }
                Node::Binary('-', a, b) => Some(out[*a].minus(&out[*b])),
                Node::Binary('*', a, b) => Some(field.product(&out[*a], &out[*b], left)?),
                Node::Binary('/', a, b) => {
                    field.inverse(&out[*b]).map(|b| field.times(&out[*a], &b))
                }
                Node::Binary(op @ ('>' | '<'), a, b) => {
                    let sign = field.sign(&out[*a].minus(&out[*b]));
                    sign.map(|s| out[if s.is_ge() == (*op == '>') { *a } else { *b }].clone())
                }
                Node::Binary(..) | Node::Call(..) => None,
                Node::Power(a, k) => Some(power(field, &out[*a], *k, left)?),
                Node::Det(ids) => {
                    spend(left, 1 << ids.len().isqrt())?;
                    minors(ids, one.clone(), |sum: &mut Poly, i, minor, plus| {
                        let part = field.times(&out[i], minor);
                        sum.combine(&part, &if plus { Q::one() } else { -Q::one() });
                        Some(())
                    })
                }
            };
            let Some(next) = next else { return Ok(None) };
            out[i] = next;
        }
        let holds = self.rows.iter().all(|&(a, op, b)| {
            field
                .sign(&out[a].minus(&out[b]))
                .is_some_and(|s| match op {
                    "=" => s.is_eq(),
                    "!=" => s.is_ne(),
                    ">" => s.is_gt(),
                    ">=" => s.is_ge(),
                    "<" => s.is_lt(),
                    "<=" => s.is_le(),
                    _ => false,
                })
        }) && self.domains.iter().zip(x).all(|(d, x)| match d {
            Domain::Real => true,
            Domain::Nonnegative => field.sign(x).is_some_and(Ordering::is_ge),
            Domain::Positive => field.sign(x).is_some_and(Ordering::is_gt),
            Domain::Integer => rational(x).is_some_and(|q| q.is_integer()),
            Domain::Natural => rational(x).is_some_and(|q| q.is_integer() && !q.is_negative()),
            Domain::Finite(v) => {
                rational(x).is_some_and(|q| v.iter().any(|v| q == Q::from_integer((*v).into())))
            }
            Domain::Long(a, b) => rational(x).is_some_and(|q| {
                let whole = |n: &i64| Q::from_integer((*n).into());
                q.is_integer() && whole(a) <= q && q <= whole(b)
            }),
        });
        Ok(holds.then(|| std::mem::take(&mut out[self.target])))
    }
}
