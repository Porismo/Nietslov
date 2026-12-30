//! Release-mode verification and timing study for the PR-P1 core exact algebra
//! upgrades (Mersenne-61/Wang/Dixon linear algebra, binary-tree quadratic
//! Hensel factoring, HEUGCD/CRT polynomial GCD, Brown-Traub subresultant PRS,
//! binary matrix powering, and irreducible Real + Collins-Akritas Descartes
//! root isolation).
use super::sample;
use crate::{
    goal::{discover, Answer, DEFAULT_BUDGET},
    linear, Int, Rational as Q, Result,
};
use num_traits::{One, Zero};
use serde_json::{json, Value};

fn check_work_boundary(problem: &str, max_work: usize) -> Result<Value> {
    let d = discover(problem, DEFAULT_BUDGET);
    let c = d
        .certificate
        .as_ref()
        .ok_or_else(|| format!("unsolved: {problem} ({:?})", d.reason))?;
    if !c.verify() {
        return Err(format!("replay failed: {problem}"));
    }
    if d.work == 0 || d.work > max_work {
        return Err(format!(
            "unexpected work {} (limit {max_work}) for {problem}",
            d.work
        ));
    }
    let tight = discover(problem, d.work);
    if tight.certificate.as_ref().map(|x| &x.answer) != Some(&c.answer) {
        return Err(format!("reported work did not reproduce: {problem}"));
    }
    if discover(problem, d.work - 1).certificate.is_some() {
        return Err(format!("work - 1 unexpectedly succeeded: {problem}"));
    }
    let timing = sample(3, || Ok(discover(problem, DEFAULT_BUDGET).work))?;
    Ok(json!({
        "problem": problem,
        "work": d.work,
        "answer": c.answer,
        "timing": timing,
    }))
}

pub fn study() -> Result<Value> {
    let mut cases = Vec::new();
    // 1. Direct univariate factoring + quadratic Hensel + tight Mignotte bound.
    for (problem, max_work) in [
        ("Factor x^24-1", 400),
        ("Factor (x^4-10*x^2+1)*(x^4-14*x^2+9)*(x^4-22*x^2+25)", 250),
    ] {
        cases.push(check_work_boundary(problem, max_work)?);
    }

    // 2. Irreducible Real + Collins-Akritas (1976) Descartes real-root isolation.
    // Pre-elevation baselines were work=2540, 10945, 964, 4254 respectively.
    for (problem, max_work) in [
        (
            "Solve (x^2-2)*(x^2-3)*(x^2-5)*(x^2-7)*(x-11)=0 over the reals",
            600,
        ),
        (
            "Solve x^10-15*x^8+75*x^6-145*x^4+90*x^2-12=0 over the reals",
            1200,
        ),
        ("Model real x; minimum (x^6-6*x^4+11*x^2-6)/(x^2+1)", 600),
        (
            "Model real x; minimum (x^8-20*x^6+110*x^4-180*x^2+45)/(x^2+2)",
            2000,
        ),
    ] {
        cases.push(check_work_boundary(problem, max_work)?);
    }

    // 3. Binary matrix exponentiation O(n^3 log k) — previously hit expression limit at k=6.
    // Eigenvalues of [[1,1,0],[0,1,1],[1,0,1]] are 2 and e^(±i*pi/3), so tr(A^k) = 2^k + 2*cos(k*pi/3).
    for (problem, expected) in [
        ("Evaluate trace([[1,1,0],[0,1,1],[1,0,1]]^6)", "66"),
        ("Evaluate trace([[1,1,0],[0,1,1],[1,0,1]]^8)", "255"),
        ("Evaluate trace([[1,1,0],[0,1,1],[1,0,1]]^16)", "65535"),
    ] {
        let entry = check_work_boundary(problem, 16)?;
        let val = entry["answer"]["value"].as_str().unwrap_or("");
        if val != expected {
            return Err(format!("{problem}: expected {expected}, got {val}"));
        }
        cases.push(entry);
    }

    // 4. Exact Mersenne-61 + Wang + Dixon p-adic linear::factor (small + huge denominators).
    // Hilbert 10x10 forces multi-step Dixon p-adic lifting (entries > 10^12).
    let n = 10usize;
    let hilbert: Vec<Vec<Q>> = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| Q::new(Int::one(), Int::from((i + j + 1) as i64)))
                .collect()
        })
        .collect();
    let queries: Vec<Vec<Q>> = (0..n)
        .map(|i| {
            let mut row = vec![Q::zero(); n];
            row[i] = Q::one();
            row
        })
        .collect();
    let h_factor = linear::factor(&hilbert, &queries)?;
    if h_factor.ports.len() != n {
        return Err("Hilbert 10x10 should have full rank".into());
    }
    for (qi, q_opt) in h_factor.queries.iter().enumerate() {
        let w = q_opt.as_ref().ok_or("missing Hilbert inverse row")?;
        for col in 0..n {
            let sum: Q = w.iter().zip(&hilbert).map(|(c, row)| c * &row[col]).sum();
            let expected = if col == qi { Q::one() } else { Q::zero() };
            if sum != expected {
                return Err("Hilbert inverse verification failed".into());
            }
        }
    }
    let hilbert_timing = sample(3, || linear::factor(&hilbert, &queries))?;

    // Dense 24x24 exact linear factorization with dependent rows and queries.
    let m = 24usize;
    let mut dense: Vec<Vec<Q>> = (0..m)
        .map(|i| {
            (0..m)
                .map(|j| {
                    let v = if i == j {
                        (i as i64) + 7
                    } else {
                        ((i * 7 + j * 13) % 11) as i64 - 5
                    };
                    Q::from_integer(Int::from(v))
                })
                .collect()
        })
        .collect();
    // Append 4 exact linear combinations to exercise dependent-row reconstruction.
    for t in 0..4 {
        let row: Vec<Q> = (0..m)
            .map(|j| &dense[t][j] * Q::from_integer(Int::from(3)) - &dense[t + 5][j])
            .collect();
        dense.push(row);
    }
    let d_factor = linear::factor(&dense, &[])?;
    if d_factor.ports != (0..m).collect::<Vec<_>>() {
        return Err("dense 24x24 ports mismatch".into());
    }
    let dense_timing = sample(5, || linear::factor(&dense, &[]))?;

    // Confirm real roots count on the degree-10 irreducible-factor check.
    let d10 = discover(
        "Solve (x^2-2)*(x^2-3)*(x^2-5)*(x^2-7)*(x-11)=0 over the reals",
        DEFAULT_BUDGET,
    );
    let root_count = match &d10.certificate.as_ref().unwrap().answer {
        Answer::RealRoots { roots, .. } => roots.len(),
        _ => 0,
    };
    if root_count != 9 {
        return Err(format!("expected 9 real roots, got {root_count}"));
    }

    Ok(json!({
        "cases": cases,
        "hilbert_10x10_inverse": hilbert_timing,
        "dense_28x24_factor": dense_timing,
        "verified_cases": cases.len(),
    }))
}
