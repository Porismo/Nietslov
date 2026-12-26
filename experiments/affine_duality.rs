//! Extremal second moments on an integer grid with a prescribed mean, and
//! large linear programs made around a known best point.
use crate::{
    goal::{discover, Answer, Resources, DEFAULT_BUDGET},
    Rational, Result,
};
use serde_json::{json, Value};

/// A program with `n` unknowns and `m` rows whose best value is known. Every
/// row touches a chosen point or leaves room there. The objective is a sum of
/// touching rows, so nothing can beat the point.
fn around(kind: &str, n: usize, m: usize) -> (String, i64) {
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
    (problem, dot(&cost, &point))
}

pub fn study() -> Result<Value> {
    let mut cases = Vec::new();
    for kind in ["nonnegative", "real"] {
        for (n, m) in [(30, 25), (60, 50), (120, 100)] {
            let (problem, best) = around(kind, n, m);
            let result = discover(&problem, DEFAULT_BUDGET);
            let missing = || format!("inconclusive program with {n} unknowns and {m} rows");
            let proof = result.certificate.as_ref().ok_or_else(missing)?;
            let expected = best.to_string();
            if !matches!(&proof.answer,Answer::Bound{value,..} if *value==expected)
                || proof.problem != problem
                || !proof.verify_with_resources(Resources::with_work(result.work))?
            {
                return Err("unverified linear program".into());
            }
            let mut wrong = proof.clone();
            if let Answer::Bound { value, .. } = &mut wrong.answer {
                *value = (best + 1).to_string();
            }
            if wrong
                .verify_with_resources(Resources::default())
                .is_ok_and(|valid| valid)
            {
                return Err("accepted another best value".into());
            }
            cases.push(json!({"problem":problem,"expected":expected,"result":result}));
        }
    }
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
                let result = discover(&problem, DEFAULT_BUDGET);
                let proof = result
                    .certificate
                    .as_ref()
                    .ok_or_else(|| format!("inconclusive grid size {n} for {query}"))?;
                if !matches!(&proof.answer,Answer::Extremum{value,..}|Answer::Bound{value,..}|Answer::Determined{value,..} if *value==expected)
                    || proof.problem != problem
                    || !proof.verify_with_resources(Resources::with_work(result.work))?
                {
                    return Err("unverified moment control".into());
                }
                cases.push(json!({"problem":problem,"expected":expected,"result":result}));
            }
        }
    }
    Ok(json!({"budget":DEFAULT_BUDGET,"cases":cases}))
}
