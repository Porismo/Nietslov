//! Reproducible study for Wave 3-B: resumable `Cases`/`Share` turns across
//! `slice *= 2` rounds, arbitrary-precision `BigCost` finite optimization
//! beyond the `2^52` `BOUND` cap, and pre-indexed `Web` grid percolation /
//! directed bridge forcing.
use crate::{
    execute,
    goal::{discover, Answer, DEFAULT_BUDGET},
    Result,
};
use serde_json::{json, Value};

fn check_construct(
    name: &str,
    problem: &str,
    budget: usize,
    expect_lean: bool,
    check: impl FnOnce(&Answer) -> bool,
) -> Result<(Value, bool)> {
    let d = discover(problem, budget);
    let cert = d
        .certificate
        .ok_or_else(|| format!("{name}: expected certificate, got {:?}", d.reason))?;
    if !check(&cert.answer) {
        return Err(format!("{name}: unexpected answer {:?}", cert.answer));
    }
    if !cert.verify() {
        return Err(format!("{name}: certificate failed replay"));
    }
    let has_plan = cert.finite.is_some();
    let lean_ok = match cert.lean_source() {
        Ok(src) => !src.is_empty(),
        Err(msg) => {
            if expect_lean {
                return Err(format!("{name}: expected Lean export, got {msg}"));
            }
            if !msg.contains("no Lean export") && !msg.contains("Lean table limit") {
                return Err(format!("{name}: unexpected Lean refusal '{msg}'"));
            }
            false
        }
    };
    Ok((
        json!({
            "name": name,
            "work": d.work,
            "finite_plan": has_plan,
            "verified": true,
            "lean_source": lean_ok,
        }),
        lean_ok,
    ))
}

fn check_manifest(
    name: &str,
    manifest: Value,
    budget: usize,
    expected_value: &str,
) -> Result<Value> {
    let found = execute(&json!({
        "operation": "manifest",
        "manifest": manifest,
        "budget": { "work": budget },
    }))?;
    let cert = &found["certificate"];
    if cert.is_null() {
        return Err(format!("{name}: open with reason {}", found["reason"]));
    }
    let got = found["answer"]["value"]
        .as_str()
        .or_else(|| found["answer"]["count"].as_str())
        .ok_or_else(|| format!("{name}: missing scalar answer {}", found["answer"]))?;
    if got != expected_value {
        return Err(format!("{name}: got {got}, expected {expected_value}"));
    }
    let replay = execute(&json!({ "operation": "verify", "certificate": cert }))?;
    if replay["valid"] != true {
        return Err(format!("{name}: manifest certificate failed replay"));
    }
    Ok(json!({
        "name": name,
        "work": found["work"],
        "verified": true,
    }))
}

pub fn study() -> Result<Value> {
    let mut cases = Vec::new();
    let mut lean_sources = 0usize;

    let vars24 = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let sum24 = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join("+");
    let rest24 = (1..24)
        .map(|i| format!("{}*x{i}", i + 1))
        .collect::<Vec<_>>()
        .join("+");

    type Spec<'a> = (&'a str, String, bool, fn(&Answer) -> bool);
    let big_specs: Vec<Spec<'_>> = vec![
        (
            "bigcost-24var-min-1e18",
            format!("Space {vars24} in 0..1; where {sum24}=12; minimum 1000000000000000000*x0+{rest24}"),
            true,
            |a| matches!(a, Answer::Value { value } if value == "90"),
        ),
        (
            "bigcost-24var-max-1e18",
            format!("Space {vars24} in 0..1; where {sum24}=12; maximum 1000000000000000000*x0+{rest24}"),
            true,
            |a| matches!(a, Answer::Value { value } if value == "1000000000000000209"),
        ),
        (
            "bigcost-24var-minimizer-1e18",
            format!("Space {vars24} in 0..1; where {sum24}=12; minimizer 1000000000000000000*x0+{rest24}"),
            true,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "90"),
        ),
        (
            "bigcost-24var-maximizer-1e18",
            format!("Space {vars24} in 0..1; where {sum24}=12; maximizer 1000000000000000000*x0+{rest24}"),
            true,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "1000000000000000209"),
        ),
        (
            "bigcost-24var-quadratic-1e18",
            format!("Space {vars24} in 0..1; where {sum24}=12; maximum 1000000000000000000*x0*x1+x2"),
            true,
            |a| matches!(a, Answer::Value { value } if value == "1000000000000000001"),
        ),
        (
            "bigcost-24var-find-1e18",
            format!("Space {vars24} in 0..1; where {sum24}=12; find 1000000000000000000*({sum24})"),
            true,
            |a| matches!(a, Answer::Value { value } if value == "12000000000000000000"),
        ),
        (
            "bigcost-24var-fractional-1e18",
            format!("Space {vars24} in 0..1; where {sum24}=12; minimum 1000000000000000000/3*x0+x1"),
            false,
            |a| matches!(a, Answer::Value { value } if value == "0"),
        ),
        (
            "directed-bridge-joined-5v",
            "Space a,b,c,d,e,f,g,h in 0..1; where joined([1,5], 1->2 if a=1, 2->3 if b=1, 3->4 if c=1, 4->5 if d=1, 5->1 if e=1, 2->4 if f=1, 4->2 if g=1, 3->5 if h=1); count".into(),
            true,
            |a| matches!(a, Answer::Count { count } if count == "30"),
        ),
    ];

    for (name, prob, expect_lean, check) in big_specs {
        let (row, has_lean) = check_construct(name, &prob, DEFAULT_BUDGET, expect_lean, check)?;
        if has_lean {
            lean_sources += 1;
        }
        cases.push(row);
    }

    // Resumable Cases crossing SLICE=4096: 11-queens count (2680)
    cases.push(check_manifest(
        "resumable-cases-11-queens",
        json!({
            "version": 1,
            "given": { "n": 11, "R": "1..n" },
            "unknowns": { "q": { "type": "function", "from": "R", "to": "1..n" } },
            "constraints": [
                "all_different(i in R: q(i))",
                "all_different(i in R: q(i)+i)",
                "all_different(i in R: q(i)-i)"
            ],
            "goal": { "count": "all" }
        }),
        65_536,
        "2680",
    )?);

    // Pre-indexed Web frontier DP on grid percolation: 4x4, 5x5, 6x6
    for (m, expected) in [
        (4, "22193/65536"),
        (5, "10056959/33554432"),
        (6, "18287614751/68719476736"),
    ] {
        cases.push(check_manifest(
            &format!("grid-percolation-{m}x{m}"),
            json!({
                "version": 1,
                "given": { "m": m, "n": m, "R": "1..m", "C": "1..n" },
                "unknowns": { "open": { "type": "function", "from": ["R", "C"], "to": "0..1" } },
                "goal": {
                    "probability": "joined([0,m*n+1], (c in C: 0-c if open(1,c)=1), (c in C: ((m-1)*n+c)-(m*n+1) if open(m,c)=1), (r in R, c in C where c<n: ((r-1)*n+c)-((r-1)*n+c+1) if open(r,c)=1&open(r,c+1)=1), (r in R, c in C where r<m: ((r-1)*n+c)-(r*n+c) if open(r,c)=1&open(r+1,c)=1))"
                }
            }),
            100_000,
            expected,
        )?);
    }

    // Tamper checks on BigCost and resumable Cases certificates
    let mut tamper_rejected = 0usize;
    {
        let prob = format!(
            "Space {vars24} in 0..1; where {sum24}=12; minimum 1000000000000000000*x0+{rest24}"
        );
        let mut c = discover(&prob, DEFAULT_BUDGET)
            .certificate
            .ok_or("missing BigCost certificate for tamper test")?;
        c.answer = Answer::Value { value: "89".into() };
        if c.verify() {
            return Err("tampered BigCost minimum accepted".into());
        }
        tamper_rejected += 1;
    }
    {
        let prob = format!(
            "Space {vars24} in 0..1; where {sum24}=12; minimizer 1000000000000000000*x0+{rest24}"
        );
        let mut c = discover(&prob, DEFAULT_BUDGET)
            .certificate
            .ok_or("missing BigCost minimizer certificate for tamper test")?;
        if let Answer::Extremum { example, .. } = &mut c.answer {
            example.insert("x0".into(), "1".into());
        }
        if c.verify() {
            return Err("tampered BigCost witness accepted".into());
        }
        tamper_rejected += 1;
    }

    Ok(json!({
        "cases": cases,
        "total": cases.len(),
        "lean_sources": lean_sources,
        "tamper_rejected": tamper_rejected,
    }))
}
