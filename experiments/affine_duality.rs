//! Extremal second moments on an integer grid with a prescribed mean, and
//! larger linear programs whose value is known from an independent count or
//! by construction.
use crate::{
    goal::{discover, Answer, Resources, DEFAULT_BUDGET},
    Rational, Result,
};
use serde_json::{json, Value};
use std::str::FromStr;

/// One question, asked at the default allowance and replayed within the work
/// that the answer took.
fn case(problem: String, expected: String) -> Result<Value> {
    let result = discover(&problem, DEFAULT_BUDGET);
    let proof = result
        .certificate
        .as_ref()
        .ok_or_else(|| format!("inconclusive: {problem}"))?;
    if !matches!(&proof.answer,Answer::Extremum{value,..}|Answer::Bound{value,..}|Answer::Determined{value,..} if *value==expected)
        || proof.problem != problem
        || !proof.verify_with_resources(Resources::with_work(result.work))?
    {
        return Err(format!("unverified: {problem}"));
    }
    let mut wrong = proof.clone();
    if let Answer::Extremum { value, .. }
    | Answer::Bound { value, .. }
    | Answer::Determined { value, .. } = &mut wrong.answer
    {
        *value = (Rational::from_str(value).map_err(|e| e.to_string())?
            + Rational::from_integer(1.into()))
        .to_string();
    }
    if wrong
        .verify_with_resources(Resources::default())
        .is_ok_and(|valid| valid)
    {
        return Err(format!("accepted another value: {problem}"));
    }
    Ok(json!({"problem":problem,"expected":expected,"result":result}))
}

/// Give n people n tasks. The control tries every set of tasks for the first
/// people.
fn assignment(n: usize) -> (String, String) {
    let price = |i: usize, j: usize| (i * i + 3 * j * j + 5 * i * j) % 17 + 1;
    let all = || (0..n).flat_map(|i| (0..n).map(move |j| (i, j)));
    let join = |xs: Vec<String>, by: &str| xs.join(by);
    let names = all().map(|(i, j)| format!("x{i}_{j}")).collect();
    let mut rows = vec![];
    for i in 0..n {
        rows.push(join((0..n).map(|j| format!("x{i}_{j}")).collect(), "+") + "=1");
        rows.push(join((0..n).map(|j| format!("x{j}_{i}")).collect(), "+") + "=1");
    }
    let cost = all().map(|(i, j)| format!("{}*x{i}_{j}", price(i, j)));
    let mut best = vec![usize::MAX; 1 << n];
    best[0] = 0;
    for set in 1..1usize << n {
        let i = set.count_ones() as usize - 1;
        let last = (0..n).filter(|j| set >> j & 1 == 1);
        best[set] = last
            .map(|j| best[set ^ 1 << j] + price(i, j))
            .min()
            .unwrap();
    }
    (
        format!(
            "Model nonnegative {}; {}; minimum {}",
            join(names, ","),
            join(rows, "; "),
            join(cost.collect(), "+")
        ),
        best[(1 << n) - 1].to_string(),
    )
}

/// The earliest end of a plan in which some steps wait for others. The
/// control walks through the steps in order.
fn plan(n: usize) -> (String, String) {
    let wait = |i: usize, j: usize| (7 * i + 4 * j) % 9 + 1;
    let mut rows = vec!["t0=0".to_string()];
    let mut first = vec![0; n];
    for j in 1..n {
        for i in j.saturating_sub(3)..j {
            rows.push(format!("t{j}>=t{i}+{}", wait(i, j)));
            first[j] = first[j].max(first[i] + wait(i, j));
        }
    }
    let names: Vec<_> = (0..n).map(|i| format!("t{i}")).collect();
    let (names, rows) = (names.join(","), rows.join("; "));
    (
        format!("Model real {names}; {rows}; minimum t{}", n - 1),
        first[n - 1].to_string(),
    )
}

/// A game that gives one side what it takes from the other, with the same
/// moves for both. Neither can expect to win, so its value is zero.
fn game(n: usize) -> (String, String) {
    let gain = |i: usize, j: usize| {
        let (a, b) = (i.min(j), i.max(j));
        let v = ((3 * a + b * b) % 7) as i64 - 3;
        v * (i as i64 - j as i64).signum()
    };
    let names: Vec<_> = (0..n).map(|i| format!("p{i}")).collect();
    let rows = (0..n).map(|j| {
        let sum = (0..n).map(|i| format!("({})*p{i}", gain(i, j)));
        format!("v<={}", sum.collect::<Vec<_>>().join("+"))
    });
    let rows = rows.collect::<Vec<_>>().join("; ");
    (
        format!(
            "Model real v; nonnegative {}; {}=1; {rows}; maximum v",
            names.join(","),
            names.join("+")
        ),
        "0".into(),
    )
}

/// A program with `n` unknowns and `m` rows whose best value is known. Every
/// row touches a chosen point or leaves room there. The objective is a sum of
/// touching rows, so nothing can beat the point.
fn around(kind: &str, n: usize, m: usize) -> (String, String) {
    let mut state = (n * m) as u64;
    let mut dice = |k: u64| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((state >> 33) % k) as i64
    };
    let line = |row: &[i64]| {
        let terms = row.iter().enumerate().filter(|x| *x.1 != 0);
        let terms: Vec<_> = terms.map(|(i, a)| format!("({a})*x{i}")).collect();
        terms.join("+")
    };
    let dot = |a: &[i64], b: &[i64]| -> i64 { a.iter().zip(b).map(|(a, b)| a * b).sum() };
    let point: Vec<i64> = (0..n).map(|_| dice(4)).collect();
    let mut cost = vec![0; n];
    let mut rows = vec![];
    for _ in 0..m {
        let row: Vec<i64> = (0..n)
            .map(|_| [0, 0, 1, 1, 2, -1][dice(6) as usize])
            .collect();
        let price = (dice(5) - 1).max(0);
        let room = if price == 0 { 1 + dice(4) } else { 0 };
        cost.iter_mut().zip(&row).for_each(|(c, a)| *c += price * a);
        rows.push(format!("{}<={}", line(&row), dot(&row, &point) + room));
    }
    let names: Vec<_> = (0..n).map(|i| format!("x{i}")).collect();
    let (names, rows) = (names.join(","), rows.join("; "));
    let problem = format!("Model {kind} {names}; {rows}; maximum {}", line(&cost));
    (problem, dot(&cost, &point).to_string())
}

pub fn study() -> Result<Value> {
    let mut cases = Vec::new();
    for n in [12, 16, 20, 24] {
        let vars = (0..n).map(|i| format!("x{i}")).collect::<Vec<_>>();
        let sum = |power| {
            (1..n)
                .map(|i: i32| format!("{}*x{i}", i.pow(power)))
                .collect::<Vec<_>>()
                .join("+")
        };
        for k in [1, n / 2, n - 2] {
            let mean = 2 * k + 1;
            let model = format!(
                "Model nonnegative {}; {}=1; let u={}; 2*u={mean}; ",
                vars.join(","),
                vars.join("+"),
                sum(1)
            );
            // i² lies above the line through k and k+1 on integer sites
            // and below the chord through 0 and n-1. Both mixtures exist.
            for (query, twice) in [
                (format!("minimum {}", sum(2)), k * k + (k + 1) * (k + 1)),
                (format!("maximum {}", sum(2)), mean * (n - 1)),
                ("find 5*u-3".into(), 5 * mean - 6),
            ] {
                let problem = format!("{model}{query}");
                let expected = Rational::new(twice.into(), 2.into()).to_string();
                cases.push(case(problem, expected)?);
            }
        }
    }
    let larger = [6, 8, 10].map(assignment).into_iter();
    let larger = larger.chain([12, 25, 40].map(plan));
    let larger = larger.chain([7, 11, 15].map(game));
    let sizes = [(30, 25), (60, 50), (120, 100)];
    let dense = ["nonnegative", "real"].map(|kind| sizes.map(|(n, m)| around(kind, n, m)));
    for (problem, expected) in larger.chain(dense.into_iter().flatten()) {
        cases.push(case(problem, expected)?);
    }
    Ok(json!({"budget":DEFAULT_BUDGET,"cases":cases}))
}
