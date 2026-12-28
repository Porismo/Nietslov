//! A balance of powers as Lean source. Every row that is used becomes one term
//! and others that add up to at most this term. Where the slopes balance, the
//! quotients of all such terms by their values at the best point have the
//! product one, so they add up to at least their number. `lean/Powers.lean`
//! proves this and checks the data.
use super::{sided, Balance, Side, Turn};
use crate::{
    goal::{
        input::Tree,
        squares::{
            example_point,
            lean::{
                after, common, definition, example, point as at, refused, theorem, tree, value,
                Kind, Part, Question, ROOTS,
            },
            long,
            number::{rational, Field},
            polynomial::{Monomial, Poly, Ring, Term},
            sign,
            wide::Wide,
            Statement, BAD, GRAIN,
        },
    },
    Rational as Q, Result,
};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

const CHECKER: &str = include_str!("../lean/Powers.lean");
/// Longer numbers would only keep Lean busy.
const BITS: u64 = 1 << 25;

/// A row of the question times a whole number, and the proofs that it is not
/// negative or even above zero.
struct Row {
    tree: String,
    form: Wide,
    degree: u64,
    proof: String,
    strict: Option<String>,
}

struct Writer {
    names: Vec<String>,
    context: String,
    rows: Vec<Row>,
    /// Proofs that unknowns are above zero, or not below.
    above: BTreeMap<usize, String>,
    plus: BTreeMap<usize, String>,
    script: String,
}

fn powers(m: &Term, of: &[usize]) -> String {
    let power = |i: &usize| m.iter().find(|x| x.0 == *i).map_or(0, |x| x.1);
    format!("{:?}", of.iter().map(power).collect::<Vec<_>>())
}

fn degree(m: &Term) -> u64 {
    m.iter().map(|x| u64::from(x.1)).sum()
}

/// Terms with a whole number for each one and one in front of it.
fn side<'a>(all: impl Iterator<Item = (Q, Q, &'a Term)>, of: &[usize]) -> String {
    let one = |(n, m, t): (Q, Q, &Term)| format!("({n}, {m}, {})", powers(t, of));
    format!("[{}]", all.map(one).collect::<Vec<_>>().join(", "))
}

/// The proof for a list of unknowns, given one for each.
fn proofs(of: &[usize], from: &BTreeMap<usize, String>) -> String {
    let all = of.iter().rev().map(|i| &from[i]);
    all.fold("no_rows".into(), |rest, p| format!("(row {p} {rest})"))
}

impl Writer {
    /// Find unknowns that the rows keep above zero.
    fn signs(&mut self) {
        let rows = std::mem::take(&mut self.rows);
        loop {
            let before = (self.above.len(), self.plus.len());
            for row in &rows {
                if let Some(side) = sided(&row.form, false) {
                    self.sign(row, &side);
                }
            }
            if before == (self.above.len(), self.plus.len()) {
                break;
            }
        }
        self.rows = rows;
    }

    fn sign(&mut self, row: &Row, side: &Side) {
        let known = |m: &Term| m.iter().all(|x| self.plus.contains_key(&x.0));
        if !side.rest.iter().all(|t| known(t.0)) {
            return;
        }
        let firm = |m: &Term| m.iter().all(|x| self.above.contains_key(&x.0));
        let (first, second): (Vec<_>, Vec<_>) = side.rest.iter().partition(|t| firm(t.0));
        let over = row.strict.is_some() || !first.is_empty();
        let open = |x: &&(usize, u32)| !self.above.contains_key(&x.0);
        let open: Vec<(usize, u32)> = side.one.0.iter().filter(open).copied().collect();
        let all = over && known(side.one.0);
        for &(i, k) in &open {
            let how = match open.len() {
                _ if all => "leaves",
                1 if over && k % 2 == 1 => "gains",
                1 if k == 1 && !self.plus.contains_key(&i) => "floor",
                _ => return,
            };
            let others: Term = side.one.0.iter().filter(|x| x.0 != i).copied().collect();
            let uses = |rows: &[&(&Term, &Q)], more: bool| -> Vec<usize> {
                let own = rows.iter().flat_map(|t| t.0);
                let own = own.chain(others.iter().filter(|_| more)).map(|x| x.0);
                Vec::from_iter(own.collect::<BTreeSet<_>>())
            };
            let (vs, us) = (uses(&first, !all), uses(&second, all));
            let part =
                |rows: &[&(&Term, &Q)], of: &[usize]| side_of(rows.iter().map(|t| (t.0, t.1)), of);
            let by = side.one.1;
            let (front, power) = match how {
                "leaves" => (by.clone(), (k - 1).to_string()),
                "gains" => (by.clone(), (k / 2).to_string()),
                _ => (by - Q::one(), String::new()),
            };
            let most = side.rest.iter().map(|t| degree(t.0)).max().unwrap_or(0);
            let size = most.max(row.degree).max(degree(side.one.0)).max(1) + 1;
            let mut line = format!(
                "{how} {} {vs:?} {us:?} {} {size} {front} {i} {power} {} {} {} (by decide +kernel) {} {}",
                self.context,
                row.tree,
                powers(&others, if all { &us } else { &vs }),
                part(&first, &vs),
                part(&second, &us),
                proofs(&vs, &self.above),
                proofs(&us, &self.plus),
            );
            line += &match &row.strict {
                _ if how == "floor" => format!(" {}", row.proof),
                Some(strict) => format!(" (.inl {strict})"),
                None => format!(" (.inr ⟨{}, by decide⟩)", row.proof),
            };
            if all {
                line += &format!(" {}", self.plus[&i]);
            }
            let name = &self.names[i];
            if how == "floor" {
                self.script += &format!("    have q{i} : (0 : K) ≤ {name} := {line}\n");
                self.plus.insert(i, format!("q{i}"));
            } else {
                self.script += &format!("    have p{i} : (0 : K) < {name} := {line}\n");
                self.plus.insert(i, format!("(Std.le_of_lt p{i})"));
                self.above.insert(i, format!("p{i}"));
            }
        }
    }
}

fn side_of<'a>(all: impl Iterator<Item = (&'a Term, &'a Q)>, of: &[usize]) -> String {
    side(all.map(|(m, c)| (Q::zero(), c.abs(), m)), of)
}

/// A row that is used: its number, and what its terms are worth at the best
/// point, times its weight, as parts of the best value.
struct Used {
    row: usize,
    whole: Q,
    parts: Vec<Q>,
}

/// The unknowns that rows of degree one take the place of.
struct Turned {
    by: Turn,
    places: Vec<(usize, Tree)>,
    back: Vec<(usize, Tree)>,
}

impl Turned {
    /// The proof that both changes of the unknowns undo each other, and what
    /// the unknowns are from there on.
    fn script(&self, names: &[String], count: usize) -> Result<Part> {
        let Self { places, back, .. } = self;
        if places.is_empty() {
            return Ok(Part::default());
        }
        let old: Vec<_> = (0..count).map(|i| (i, names[i].clone())).collect();
        let context = at(&old);
        let mut script = String::new();
        for (i, _) in places {
            let own = Tree::Unknown(*i);
            let all: Vec<_> = places.iter().chain(back).cloned().collect();
            let degree = after(&own, &all, names.len()).1.max(1);
            let own = own.data();
            script += &format!("    have e{i} := eq (vanish {context} [] (.sub {own} (.after (.after {own} turn) back)) {} 0 [] (by decide +kernel) no_rows)\n", degree + 1);
        }
        let list = |all: Vec<String>, by: &str| all.join(by);
        let new: Vec<_> = back.iter().map(|x| names[x.0].clone()).collect();
        let says = |(i, t): &(usize, Tree)| Ok(format!("{} = {}", names[*i], t.text(names)?));
        let says = places.iter().map(says).collect::<Result<Vec<_>>>()?;
        let texts = back.iter().map(|x| x.1.text(names));
        let texts = texts.collect::<Result<Vec<_>>>()?;
        let ids =
            |c: char| -> Vec<String> { places.iter().map(|x| format!("{c}{}", x.0)).collect() };
        script += &format!(
            "    obtain ⟨{}, {}⟩ : ∃ {} : K, {} := ⟨{}, {}⟩\n    subst {}\n",
            list(new.clone(), ", "),
            list(ids('s'), ", "),
            list(new, " "),
            list(says, " ∧ "),
            list(texts, ", "),
            list(ids('e'), ", "),
            list(ids('s'), " ")
        );
        let kind = "List (Nat × Tree)";
        let data = format!(
            "def turn : {kind} := {}\ndef back : {kind} := {}\n",
            definition(places),
            definition(back)
        );
        Ok(Part { data, script })
    }
}

fn whole(form: &Wide, by: &Q) -> Wide {
    let mut out = Wide::default();
    out.combine(form, by);
    out
}

/// The number k with p = k q, if there is one.
fn ratio(p: &Wide, q: &Wide) -> Option<Q> {
    let (m, c) = q.0.iter().next()?;
    let k = p.0.get(m)? / c;
    (*p == whole(q, &k)).then_some(k)
}

pub(in crate::goal) fn lean(
    question: &str,
    best: &str,
    point: &BTreeMap<String, String>,
    proof: &Balance,
    work: usize,
) -> Result<String> {
    let left = &mut work.saturating_mul(GRAIN);
    let (p, s) = long(question, left)?.ok_or(BAD)?;
    let mut field = Field::default();
    let x = example_point(&p, point, &proof.hidden, &mut field)?;
    let best = field.read(best)?;
    let question = Question::new(&p, &s.exact, (&field, best), left)?;
    if x.len() != question.names.len() || x.len() != s.names.len() {
        return Err(refused("a bound with hidden unknowns"));
    }
    let shown = example(&question, &x, left)?;
    let large = sign(p.task).is_negative();
    let part = bound(&question, large, s, &mut field, x, proof, left)?;
    let roots = if field.len() == 0 { "" } else { ROOTS };
    theorem(&question, &shown, &part, &[CHECKER], roots, left)
}

fn bound(
    question: &Question,
    large: bool,
    s: Statement<Wide>,
    field: &mut Field,
    mut x: Vec<Poly>,
    proof: &Balance,
    left: &mut usize,
) -> Result<Part> {
    let n = x.len();
    let (mut names, roots) = question.numbers.all();
    let base = names.len();
    names.extend((0..n).map(|i| format!("w{i}")));

    // Rows of degree one that take the place of unknowns.
    let (s, turned) = if proof.turned.is_empty() {
        let none = Turned {
            by: Turn::new(),
            places: vec![],
            back: vec![],
        };
        (s, none)
    } else {
        let (new, by) = s.turned(&proof.turned, left)?.ok_or(BAD)?;
        let rows = || by.keys().zip(proof.turned.iter().map(|k| &s.least[*k]));
        let mut at = x.clone();
        for (i, p) in rows() {
            at[*i] = field.value(p, &x, left)?;
        }
        x.extend((0..base - n).map(Poly::unknown));
        x.extend(at);
        let back = rows().map(|(i, p)| (base + i, tree(p, 0))).collect();
        let by: Turn = by
            .iter()
            .map(|(i, p)| {
                (
                    *i,
                    p.renamed(|j| if by.contains_key(&j) { base + j } else { j }),
                )
            })
            .collect();
        let places = by.iter().map(|(i, p)| (*i, tree(p, 0))).collect();
        (new, Turned { by, places, back })
    };
    let Turned { by, places, .. } = &turned;
    let to = |i: usize| if by.contains_key(&i) { base + i } else { i };
    let own = (0..base).map(|i| by.get(&i).cloned().unwrap_or_else(|| Wide::unknown(i)));
    let own: Vec<Wide> = own.collect();
    let after_turn = |name: &str| {
        if places.is_empty() {
            name.to_string()
        } else {
            format!("(.after {name} turn)")
        }
    };
    let used = (0..n).map(|i| (to(i), names[to(i)].clone()));
    let mut used: Vec<_> = used.chain(roots.iter().cloned()).collect();
    used.sort();

    let start = turned.script(&names, n)?;
    let mut w = Writer {
        context: at(&used),
        names,
        rows: vec![],
        above: BTreeMap::new(),
        plus: BTreeMap::new(),
        script: question.opening("h")? + &question.shown() + &start.script,
    };
    let zero = |t: &Tree| matches!(t, Tree::Number(n) if n.is_zero());
    let claims = question.claims.iter().chain(&question.inverses);
    for (k, c) in claims.enumerate() {
        let (by, degree) = after(&c.tree, places, base + n);
        let by = Q::from_integer(by);
        let form = whole(&value(&c.tree, &own, left)?, &by);
        let (tree, h) = (after_turn(&format!("row{k}")), question.path(k));
        match (c.kind, &c.tree) {
            (Kind::Least(strict), Tree::Both(_, a, b)) => {
                if let (Tree::Unknown(i), true, true) = (&**a, zero(b), places.is_empty()) {
                    // The row is the sign of an unknown.
                    if strict {
                        w.above.insert(*i, h.clone());
                    }
                    let plus = if strict {
                        format!("(Std.le_of_lt {h})")
                    } else {
                        h.clone()
                    };
                    w.plus.entry(*i).or_insert(plus);
                }
                let how = if strict { "wide" } else { "gap" };
                w.rows.push(Row {
                    tree,
                    form,
                    degree,
                    proof: format!("({how} {h})"),
                    strict: strict.then(|| format!("(rise {h})")),
                });
            }
            (Kind::Equal, _) => {
                let back = whole(&form, &-Q::one());
                let turned = format!("(.sub (.num 0) {tree})");
                for (tree, form, how) in [(tree, form, "keep"), (turned, back, "flip")] {
                    w.rows.push(Row {
                        tree,
                        form,
                        degree,
                        proof: format!("({how} (level {h}))"),
                        strict: None,
                    });
                }
            }
            _ => {}
        }
    }
    w.signs();

    // The terms of the objective and the number that they reach.
    let gain = if large {
        "(.sub best objective)"
    } else {
        "(.sub objective best)"
    };
    let whole_target = Tree::both('-', &question.target, &question.best);
    let (unit, degree_target) = after(&whole_target, places, base + n);
    let unit = Q::from_integer(unit);
    let up = if large { -&unit } else { unit.clone() };
    let (mut aim, mut height) = (Wide::default(), Poly::default());
    for (m, c) in value(&whole_target, &own, left)?.0 {
        if m.iter().all(|x| (n..base).contains(&x.0)) {
            let own = m.iter().map(|(r, k)| Monomial::power(r - n, *k));
            height.add(own.fold(Monomial::ONE, |m, n| m.times(n)), c * &up);
        } else {
            aim.0.insert(m, c * &up);
        }
    }
    let aims = super::aims(&aim).ok_or(BAD)?;
    let largest = aims[0].1.is_negative();
    if !largest {
        height = height.scaled(&-Q::one());
    }
    let over = field.inverse(&height).ok_or(BAD)?;
    let mut most = degree_target.max(1);
    let shares = parts(field, &aims, &x, &over, left)?;
    let mut numbers = shares.clone();

    // The rows that press there, as one term and the others.
    let mut all = vec![];
    for (k, text) in &proof.weights {
        let weight = field.read(text)?;
        let Some(sign) = field.sign(&weight).filter(|_| !weight.is_zero()) else {
            continue;
        };
        let row = s.row(*k).ok_or(BAD)?.renamed(to);
        let found = w.rows.iter().enumerate().find_map(|(i, r)| {
            let by = ratio(&r.form, &row)?;
            (by.is_positive() == sign.is_gt()).then_some((i, by))
        });
        let (i, by) = found.ok_or_else(|| refused("a row of another form"))?;
        let own = sided(&w.rows[i].form, false).ok_or(BAD)?;
        let by = field.product(&weight.scaled(&(&unit / by)), &over, left)?;
        let whole = parts(field, &[own.one], &x, &by, left)?.remove(0) / own.one.1;
        let parts = parts(field, &own.rest, &x, &by, left)?;
        numbers.push(whole.clone());
        numbers.extend(parts.iter().cloned());
        let degrees = own.rest.iter().map(|t| degree(t.0));
        most = degrees.fold(most.max(degree(own.one.0)), u64::max);
        all.push(Used {
            row: i,
            whole,
            parts,
        });
    }
    let times = Q::from_integer(common(&numbers));

    // Its first rational power, without a divisor after scaling.
    let (mut e, mut power) = (1, height.clone());
    let power = loop {
        if let Some(q) = rational(&power) {
            break q;
        }
        if times <= Q::from_integer(e.into()) {
            return Err(refused("a bound between irrational terms"));
        }
        power = field.product(&power, &height, left)?;
        e += 1;
    };
    let scale = Q::from_integer(power.denom().clone());
    let power = power * num_traits::pow(scale.clone(), e as usize);

    // The unknowns that take part have to be above zero.
    let mut vs: BTreeSet<usize> = aim.uses();
    all.iter()
        .for_each(|u| vs.extend(w.rows[u.row].form.uses()));
    let vs = Vec::from_iter(vs);
    if vs.iter().any(|i| !w.above.contains_key(i)) {
        return Err(refused("the sign of an unknown"));
    }
    let [number, above, equal] =
        question
            .numbers
            .power(&used, ("height", &height.scaled(&scale)), (e, &power), left)?;
    let mut data = format!(
        "open Nietslov.Powers\ndef own : List Nat := {vs:?}\ndef height : Tree := {number}\n"
    );
    // Digits of the products that Lean multiplies out.
    let bits = |q: &Q| q.numer().bits();
    let mut size = Q::from_integer((bits(&times) + bits(&power)).into()) * &times;
    let (mut lines, mut holds) = (vec![], "no_rows".to_string());
    for u in all.iter().rev() {
        let row = &w.rows[u.row];
        let own = sided(&row.form, false).ok_or(BAD)?;
        let (c, o, big) = (&u.whole * &times, own.one.1, powers(own.one.0, &vs));
        for (n, t) in u.parts.iter().zip(&own.rest) {
            size += n * &times * Q::from_integer((bits(&(n * &times)) + bits(&(t.1 * &c))).into());
        }
        let parts = u.parts.iter().zip(&own.rest);
        let parts = side(parts.map(|(n, t)| (n * &times, t.1.abs(), t.0)), &vs);
        let size = (most.max(row.degree)) + 1;
        holds = format!(
            "(row (side {} own {} {size} {c} {o} {big} {parts} (by decide +kernel) {}) {holds})",
            w.context, row.tree, row.proof
        );
        lines.push(format!("({c}, {o}, {big}, {parts})"));
    }
    lines.reverse();
    data += &format!("def used : Rows := [{}]\n", lines.join(", "));
    for (n, t) in shares.iter().zip(&aims) {
        size += n * &times * Q::from_integer((bits(&(n * &times)) + bits(&(t.1 * &scale))).into());
    }
    if size > Q::from_integer(BITS.into()) {
        return Err(refused("a bound with numbers of this length"));
    }
    let own = format!(
        "{} own {} height {} {} {e} {power}",
        w.context,
        after_turn(gain),
        most + 1,
        &scale - Q::one()
    );
    let checks = ["(by decide +kernel)"; 4].join(" ");
    let checks = format!("{checks} ({above}) ({equal}) {}", proofs(&vs, &w.above));
    let shown = if largest {
        let (by, big) = (aims[0].1.abs() * &scale - Q::one(), powers(aims[0].0, &vs));
        format!("greatest {own} {by} {times} {big} used {checks} {holds}")
    } else {
        let parts = aims.iter().zip(&shares);
        let parts = parts.map(|((m, c), n)| (n * &times, *c * &scale, *m));
        data += &format!("def aim : Side := {}\n", side(parts, &vs));
        format!("fewest {own} aim used {checks} {holds}")
    };
    Ok(Part {
        data: start.data + &data,
        script: format!("{}    have g := le ({shown})\n    exact g\n", w.script),
    })
}

/// What these terms are worth at the best point, times a number.
fn parts(
    field: &Field,
    all: &[(&Term, &Q)],
    x: &[Poly],
    by: &Poly,
    left: &mut usize,
) -> Result<Vec<Q>> {
    let one = |(m, c): &(&Term, &Q)| {
        let v = field.value(&Wide([((*m).clone(), c.abs())].into()), x, left)?;
        let part = field.product(&v, by, left)?;
        rational(&part).ok_or_else(|| refused("a bound between irrational terms"))
    };
    all.iter().map(one).collect()
}
