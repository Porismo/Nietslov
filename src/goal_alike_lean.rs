//! Lean proofs for counts up to declared changes. `lean/Kinds.lean` holds
//! every allowed choice in a search tree, with its kind and its distance from
//! the choice that stands for the kind. The kernel checks that the table finds
//! exactly these choices, that no change leaves a kind and that from every
//! choice some change leads closer.
use super::{
    finish, table, Answer, Graph, Problem, Question, Rc, Result, Term, Total, KINDS, LIMIT, WORK,
};
use std::{
    collections::{HashMap, VecDeque},
    fmt::Write,
};

/// The question lists the choices themselves.
pub(super) fn reads(digits: &[(i64, i128)], plain: bool) -> String {
    let (keep, pass) = match plain {
        true => ("", "passes groups tests"),
        false => (
            " nets",
            "by
  obtain ⟨q, h⟩ := passes groups tests
  refine ⟨fun x => links.Holds x (nets.map Net.start) && q x, fun β x l => ?_⟩
  show tied x _ nets = _
  rw [tied_eq, show parted x (kept x l tests) groups = _ from h β x l]
  show _ = cond (links.Holds x (nets.map Net.start) && q x) l []
  cases links.Holds x (nets.map Net.start) <;> rfl",
        ),
    };
    let tied = if plain { "" } else { "tied x " };
    format!(
        "def digits : Digits := {digits:?}
noncomputable abbrev keep (β : Type) (x : Point) (l : List β) : List β :=
  {tied}(parted x (kept x l tests) groups){keep}
theorem pass : Passes keep := {pass}
theorem reads : output = points box fun x => keep _ x [row box x] := by kernel_rfl
"
    )
}

/// The first and the number of values from the least to the greatest one.
fn digits(q: &Question) -> Result<Vec<(i64, i128)>> {
    let digit = |xs: &[i64]| {
        let (low, high) = (*xs.iter().min()?, *xs.iter().max()?);
        Some((low, i128::from(high) - i128::from(low) + 1))
    };
    let all = q.domains.iter().map(|d| digit(&d.of));
    // A choice of places does not say which values are chosen.
    match q.values.iter().all(Option::is_none) {
        true => all
            .collect::<Option<_>>()
            .ok_or_else(|| "an empty list has no Lean export".into()),
        false => Err("a count up to changes of a list with equal values has no Lean export".into()),
    }
}

/// `Nietslov.Table.coded`
fn coded(digits: &[(i64, i128)]) -> Term {
    let bin = |op, a: Term, b: Term| Term::Binary(op, Rc::new(a), Rc::new(b));
    let start = Term::Num(0);
    digits.iter().enumerate().rev().fold(start, |rest, (j, d)| {
        let own = bin('-', Term::Var(j), Term::Num(d.0.into()));
        bin('+', own, bin('*', Term::Num(d.1), rest))
    })
}

/// A search tree of these entries: number, kind and distance.
fn tree(all: &[(i128, usize, usize)], out: &mut String) {
    if all.is_empty() {
        out.push_str(".leaf");
        return;
    }
    let (left, right) = all.split_at(all.len() / 2);
    out.push_str("(.node ");
    tree(left, out);
    write!(out, " {} {} {} ", right[0].0, right[0].1, right[0].2).unwrap();
    tree(&right[1..], out);
    out.push(')');
}

pub(super) fn proof(graph: &Graph, p: &Problem, answer: &Answer) -> Result<String> {
    let mut q = graph.stated(p, None, false)?;
    let digits = digits(&q)?;
    q.target = coded(&digits);
    q.digits = Some(digits.clone());
    let (program, _) = q.plan::<Total>()?;
    let (spent, all) = q.run::<Vec<i128>>(&program, WORK).ok_or(LIMIT)?;
    let mut all = all.unwrap_or_default();
    all.sort();
    let moves = graph.alike.moves();
    let n = digits.len();
    // Each choice under each change takes about 1.5 units for a step through
    // all pairs of unknowns.
    let steps = [1 + moves.len(), n * n + 16, 3].into_iter();
    let cost = steps.fold(all.len(), usize::saturating_mul) / 2;
    if spent.saturating_add(cost) > WORK {
        return Err(LIMIT.into());
    }
    // What each digit becomes under each change.
    let mut power = vec![1i128];
    for d in &digits {
        power.push(power[power.len() - 1].checked_mul(d.1).ok_or(LIMIT)?);
    }
    let place = |v: usize, x: i64| (i128::from(x) - i128::from(digits[v].0)) as usize;
    let after = |c: &Vec<(usize, Vec<usize>)>| {
        let new = c.iter().enumerate().map(|(v, (u, at))| {
            let mut out = vec![0; digits[v].1 as usize];
            for (&x, &p) in q.domains[v].of.iter().zip(at) {
                out[place(v, x)] = place(*u, q.domains[*u].of[p]) as i128 * power[*u];
            }
            out
        });
        new.collect::<Vec<_>>()
    };
    let at = (all.iter().copied().zip(0..)).collect::<HashMap<i128, usize>>();
    let mut before = vec![vec![]; all.len()];
    for new in moves.iter().map(after) {
        for (i, &code) in all.iter().enumerate() {
            let digit = |v: usize| (code / power[v] % digits[v].1) as usize;
            let to = (0..n).map(|v| new[v][digit(v)]).sum::<i128>();
            before[*at.get(&to).ok_or("a change breaks a condition")?].push(i);
        }
    }
    // The first choice of a kind stands for it. Go back along the changes.
    let mut found = vec![None; all.len()];
    let mut each = vec![];
    for i in 0..all.len() {
        if found[i].is_some() {
            continue;
        }
        found[i] = Some((each.len(), 0));
        let mut open = VecDeque::from([(i, 0)]);
        while let Some((i, far)) = open.pop_front() {
            for &j in &before[i] {
                if found[j].is_none() {
                    found[j] = Some((each.len(), far + 1));
                    open.push_back((j, far + 1));
                }
            }
        }
        each.push(all[i]);
    }
    let entries = all.iter().zip(&found).map(|(&code, f)| {
        let (kind, far) = f.unwrap_or_default();
        (code, kind, far)
    });
    let entries = entries.collect::<Vec<_>>();
    let mut source = graph.theory(&[KINDS]);
    source += &q.tabulate(&program);
    // For each unknown the old one that it takes over, and what is renamed.
    let change = |c: &Vec<(usize, Vec<usize>)>| {
        let mut out = vec![String::new(); n];
        for (v, (u, to)) in c.iter().enumerate() {
            let pairs = q.domains[v].of.iter().zip(to);
            let pairs = pairs.map(|(&a, &p)| (a, q.domains[*u].of[p]));
            let pairs = pairs.filter(|(a, b)| a != b).collect::<Vec<_>>();
            out[*u] = format!("({v}, {pairs:?})");
        }
        format!("[{}]", out.join(", "))
    };
    let changes = moves.iter().map(change).collect::<Vec<_>>().join(",\n  ");
    let (count, size) = (each.len(), all.len());
    writeln!(
        source,
        "-- For each unknown the one whose value it takes over, and the values renamed.
def changes : List Change := [{changes}]
def each : List Nat := {each:?}"
    )
    .unwrap();
    source.push_str("noncomputable def tree : Tree := ");
    tree(&entries, &mut source);
    source.push('\n');
    let expected = Answer::Count {
        count: count.to_string(),
    };
    finish(
        source,
        &format!("Kinds changes output {count}"),
        &format!(
            "kinds (t := tree) (each := each) pass reads
    ((count (n := {size}) {}).trans (by decide +kernel))
    ((congrFun (steps (every tree.has)) 0).trans (by decide +kernel))
    (by decide +kernel) (by decide +kernel)",
            table("", "counting")
        ),
        (expected == *answer)
            .then_some(())
            .ok_or_else(|| "answer does not follow".into()),
    )
}
