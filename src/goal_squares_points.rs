//! Many points as a whole. Their pairs are not written out:
//!   Model points v[240] in 8; all i: norm2(v(i))=1;
//!   all i<j: distance2(v(i),v(j))>0;
//!   minimum sum(i<j: 1/distance2(v(i),v(j)))
//! A model of one typical pair carries the whole question.
use super::{
    crowd::Crowd,
    input,
    polynomial::{Monomial, Poly},
    spend, Goal, Many, Statement,
};
use crate::{goal::parts, Rational as Q, Result};
use num_traits::{One, Signed, Zero};

const SYNTAX: &str = "invalid question about points";
const POLE: &str = "no row keeps a divisor from zero";
const COUNT: usize = 1024;
const DIMENSION: usize = 64;

/// The text inside the parentheses that open here, and the rest.
fn call(s: &str) -> Result<(&str, &str)> {
    let mut depth = 0;
    for (i, c) in s.char_indices() {
        depth += i32::from(c == '(') - i32::from(c == ')');
        if depth == 0 {
            return Ok((s.get(1..i).ok_or(SYNTAX)?, &s[i + 1..]));
        }
    }
    Err(SYNTAX.into())
}

/// A model of one pair under construction.
struct Pair<'a> {
    name: &'a str,
    count: usize,
    unknowns: Vec<String>,
    rows: Vec<String>,
    /// Unknowns that are one where an equation holds and zero elsewhere.
    marks: Vec<String>,
    /// An unknown bound on a term of every pair.
    shared: bool,
}

impl Pair<'_> {
    /// Lengths and dot products become unknowns. Nothing else may occur.
    fn terms(&mut self, s: &str) -> Result<String> {
        let mut out = String::new();
        let mut rest = s;
        while let Some(c) = rest.chars().next() {
            if !c.is_ascii_alphabetic() {
                out.push(c);
                rest = &rest[c.len_utf8()..];
                continue;
            }
            let (id, _) = rest.split_once('(').ok_or(SYNTAX)?;
            let (body, tail) = call(&rest[id.len()..])?;
            rest = tail;
            if id == "indicator" {
                let mark = format!("m{}", self.marks.len());
                let (a, b) = body.split_once('=').ok_or(SYNTAX)?;
                let (a, b) = (self.terms(a)?, self.terms(b)?);
                self.rows.push(format!("{mark}^2={mark}"));
                self.rows.push(format!("{mark}*(({a})-({b}))=0"));
                out.push_str(&mark);
                self.marks.push(mark);
                continue;
            }
            let point = |s: &str| -> Result<usize> {
                let index = s.strip_prefix(self.name).ok_or(SYNTAX)?;
                ["(i)", "(j)"]
                    .iter()
                    .position(|k| *k == index)
                    .ok_or_else(|| SYNTAX.into())
            };
            let list = body.split(',').map(point).collect::<Result<Vec<_>>>()?;
            out.push_str(match (id, &list[..]) {
                ("norm2", [0]) | ("dot", [0, 0]) => "a",
                ("norm2", [1]) | ("dot", [1, 1]) => "b",
                ("dot", [_, _]) => "t",
                ("distance2", [0, 1] | [1, 0]) => "(a+b-2*t)",
                ("distance2", [_, _]) => "0",
                _ => return Err(SYNTAX.into()),
            });
        }
        Ok(out)
    }

    /// Sums and largest values over all points or pairs. A pair stands for
    /// their average, so the objective must be linear in them.
    fn objective(&mut self, s: &str, maximum: bool) -> Result<String> {
        let (mut out, mut outline) = (String::new(), String::new());
        let mut names: Vec<String> = vec![];
        let mut rest = s;
        while let Some(c) = rest.chars().next() {
            if !c.is_ascii_alphabetic() {
                out.push(c);
                outline.push(c);
                rest = &rest[c.len_utf8()..];
                continue;
            }
            names.push(format!("s{}", names.len()));
            outline += &names[names.len() - 1];
            let (id, _) = rest.split_once('(').ok_or(SYNTAX)?;
            let (body, tail) = call(&rest[id.len()..])?;
            rest = tail;
            let (range, term) = body.split_once(':').ok_or(SYNTAX)?;
            let term = self.terms(term)?;
            let pairs = self.count * (self.count - 1) / 2;
            match (id, range) {
                ("sum", "i") if !term.contains(['b', 't']) => {
                    let other = term.replace('a', "b");
                    out.push_str(&format!("({}/2*(({term})+({other})))", self.count));
                }
                ("sum", "i<j") => out.push_str(&format!("({pairs}*({term}))")),
                ("max", "i<j") if !maximum && !self.shared => {
                    self.rows.push(format!("{term}<=g"));
                    (self.shared, out) = (true, out + "g");
                }
                ("min", "i<j") if maximum && !self.shared => {
                    self.rows.push(format!("{term}>=g"));
                    (self.shared, out) = (true, out + "g");
                }
                _ => return Err(SYNTAX.into()),
            }
        }
        let all = names.join(",");
        let p = input::algebra(&format!("Model real {all}; minimum {outline}"))?;
        let linear = match &p.space {
            Some(input::Space::Factored(g)) => g.statement::<Poly>(&p, &mut { 1 << 20 })?,
            _ => None,
        };
        let linear = linear.is_some_and(|s| s.names == names && s.objective.degree() == 1);
        linear.then_some(out).ok_or_else(|| SYNTAX.into())
    }
}

const HEAD: &str = "Model points ";

/// The task of a question about points. None if it is another question.
pub(in crate::goal) fn goal(text: &str) -> Option<Goal> {
    let (_, goal) = text
        .trim()
        .strip_prefix(HEAD)?
        .rsplit_once(';')
        .unwrap_or_default();
    Some(if goal.trim_start().starts_with("maximum") {
        Goal::Maximum
    } else {
        Goal::Minimum
    })
}

/// Read a question about points. None if it is another question.
pub(super) fn read(text: &str, left: &mut usize) -> Result<Option<Many>> {
    let Some(body) = text.trim().strip_prefix(HEAD) else {
        return Ok(None);
    };
    if text.len() > 65536 {
        return Err(SYNTAX.into());
    }
    spend(left, text.len())?;
    let (head, body) = body.split_once(';').ok_or(SYNTAX)?;
    let (rows, goal) = body.rsplit_once(';').ok_or(SYNTAX)?;
    let (name, rest) = head.split_once('[').ok_or(SYNTAX)?;
    let (count, dimension) = rest.split_once("] in ").ok_or(SYNTAX)?;
    let number = |s: &str, top: usize| s.parse::<usize>().ok().filter(|n| *n <= top).ok_or(SYNTAX);
    let (count, dimension) = (number(count, COUNT)?, number(dimension.trim(), DIMENSION)?);
    let plain = name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if count < 3 || dimension < 2 || !plain || !name.starts_with(|c: char| c.is_ascii_alphabetic())
    {
        return Err(SYNTAX.into());
    }
    let mut pair = Pair {
        name,
        count,
        unknowns: ["a", "b", "t"].map(String::from).to_vec(),
        rows: vec![],
        marks: vec![],
        shared: false,
    };
    for row in rows
        .split(';')
        .map(|r| r.replace(' ', ""))
        .filter(|r| !r.is_empty())
    {
        if let Some(row) = row.strip_prefix("alli:") {
            if row.contains("(j)") {
                return Err(SYNTAX.into());
            }
            for row in [row.to_string(), row.replace("(i)", "(j)")] {
                let row = pair.terms(&row)?;
                pair.rows.push(row);
            }
        } else {
            let row = pair.terms(row.strip_prefix("alli<j:").ok_or(SYNTAX)?)?;
            pair.rows.push(row);
        }
    }
    if !pair.marks.is_empty() {
        return Err(SYNTAX.into());
    }
    let (op, goal) = goal.trim().split_once(' ').ok_or(SYNTAX)?;
    let task = match op {
        "minimum" => Goal::Minimum,
        "maximum" => Goal::Maximum,
        _ => return Err(SYNTAX.into()),
    };
    let goal = goal.replace(' ', "");
    let mut product = None;
    let objective = match goal.split_once("product(") {
        Some((by, body)) if task == Goal::Maximum => {
            let by = by
                .strip_suffix('*')
                .unwrap_or(if by.is_empty() { "1" } else { by });
            let by = crate::goal::projection::number(by)?;
            let body = body
                .strip_prefix("i<j:")
                .and_then(|b| b.strip_suffix(')'))
                .ok_or(SYNTAX)?;
            // The end is the end of the product.
            parts(body, ',')?;
            if !by.is_positive() {
                return Err(SYNTAX.into());
            }
            product = Some(by);
            pair.terms(body)?
        }
        _ => pair.objective(&goal, task == Goal::Maximum)?,
    };
    let shared = pair.shared.then(|| "g".to_string());
    pair.unknowns
        .extend(shared.into_iter().chain(pair.marks.iter().cloned()));
    let model = format!(
        "Model real {}; {}; {op} {objective}",
        pair.unknowns.join(","),
        pair.rows.join("; ")
    );
    let problem = input::algebra(&model)?;
    let Some(input::Space::Factored(g)) = &problem.space else {
        return Err(SYNTAX.into());
    };
    let s = g.statement::<Poly>(&problem, left)?;
    let Some(mut s) = s.filter(|s| s.open.is_empty()) else {
        return Err(if model.contains('/') { POLE } else { SYNTAX }.into());
    };
    let marks: Vec<usize> = (0..pair.marks.len())
        .map(|k| 3 + usize::from(pair.shared) + k)
        .collect();
    if !alike(&s) || !marks.iter().all(|m| rewarded(&s.objective, *m)) {
        return Ok(None);
    }
    s.names[0] = format!("norm2({name}(i))");
    s.names[1] = format!("norm2({name}(j))");
    s.names[2] = format!("dot({name}(i),{name}(j))");
    if pair.shared {
        s.names[3] = "bound".into();
    }
    if product.is_some() && !Crowd::nonnegative(&s, &s.objective.scaled(&-Q::one())) {
        return Ok(None);
    }
    let crowd = Crowd::one_kind(count, dimension, s, usize::from(pair.shared), left)?;
    Ok(Some(Many {
        problem,
        crowd,
        product,
        chosen: None,
    }))
}

/// Whether the points of a pair can change places.
fn alike(s: &Statement) -> bool {
    let other = |p: &Poly| {
        let mut out = Poly::default();
        for (m, c) in &p.0 {
            let (a, b) = (m.get(0), m.get(1));
            let rest = m.over(Monomial::power(0, a)).over(Monomial::power(1, b));
            out.add(
                rest.times(Monomial::power(0, b))
                    .times(Monomial::power(1, a)),
                c.clone(),
            );
        }
        out
    };
    let same = |list: &[Poly], signed: bool| {
        let form = |p: &Poly| p.primitive();
        list.iter().map(|p| form(&other(p))).all(|q| {
            list.iter()
                .any(|p| form(p) == q || !signed && form(p).scaled(&-Q::one()) == q)
        })
    };
    same(&s.equal, false)
        && same(&s.least, true)
        && same(&s.apart, false)
        && other(&s.objective) == s.objective
}

/// Whether the objective only falls when this unknown grows.
fn rewarded(p: &Poly, i: usize) -> bool {
    let c = p.get(Monomial::power(i, 1));
    !c.is_zero() && c.is_negative() && p.0.keys().filter(|m| m.get(i) > 0).count() == 1
}
