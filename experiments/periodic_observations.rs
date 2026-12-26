//! How much of a domain must be examined to certify an observation?
use super::sample;
use crate::{
    goal::{discover, Answer, Discovery, DEFAULT_BUDGET},
    lean, Result,
};
use serde_json::{json, Value};

const CASES: &[(&str, Option<&str>)] = &[
    ("Space k in 12..1000000011; where (mod(k,13)=1 & mod(k,15)!=0) | (mod(k,13)!=1 & mod(k,15)=0); count",Some("133333334")),
    ("Model natural t; t>30; mod(t,8)=2; mod(t,6)=4; minimum t",Some("34")),
    ("Model natural t; t>=5; t<100; mod(t,8)=2; mod(t,6)=4; maximum t",Some("82")),
    ("Space k in 17..100016; where mod(k^2+2*k+1,12)=4 | mod(k,9)>7; count",Some("44445")),
    ("Evaluate mod((41^511+3)*5^1234,119)",Some("81")),
    ("Space x in 7..11; where mod(x,53)=0; count",Some("0")),
    ("Model natural x; mod(x,4)=0; mod(x,2)=1; minimum x",None),
    ("Model natural x; mod(x,7)=3; maximum x",None),
    ("Model natural x; mod(x,7)=3; count",None),
    ("Space j in 3..60; where mod(j,0)=0; count",None),
    ("Model natural b; mod(b,7)=1; b!=1; minimum b",None),
    ("Evaluate mod(6^2+5,9)",Some("5")),
    ("Space t in 1..13; where t>8; count",Some("5")),
    ("Model natural u; u>=7; mod(u^2+1,5)=0; minimum u",Some("7")),
    ("Model natural u; u>4; u<40; mod(u^2+1,5)=0; count",Some("14")),
    ("Space t in 0..100; where mod(t,4)!=3 & mod(t,8)=7; count",Some("0")),
];

fn check(problem: &str, expected: Option<&str>, prove: bool) -> Result<Discovery> {
    let d = discover(problem, DEFAULT_BUDGET);
    match (&d.certificate, expected) {
        (None, None) => (),
        (Some(c), Some(want))
            if c.problem == problem
                && matches!(&c.answer,Answer::Value{value}|Answer::Count{count:value} if value==want)
                && c.verify()
                && (!prove || lean::verify_goal(c)?) => {}
        _ => return Err(format!("control failed for {problem}: {d:?}")),
    }
    Ok(d)
}

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    let mut answered = 0;
    for &(problem, expected) in CASES {
        let d = check(problem, expected, true)?;
        answered += usize::from(d.certificate.is_some());
        cases.push(json!({"problem":problem,"expected":expected,"certificate":d.certificate,"work":d.work,"reason":d.reason}));
    }

    // Independent exhaustive controls. Include short windows, shared factors,
    // a shifted start and an incomplete final block.
    let mut generated = 0;
    for a in 2..=10 {
        for b in 3..=10 {
            for (lo, hi) in [(0, 2), (4, 84), (117, 1501)] {
                let count = (lo..=hi)
                    .filter(|&x| (x * x + 1) % a < 2 && x % b != 1)
                    .count();
                let q =
                    format!("Space x in {lo}..{hi}; where mod(x^2+1,{a})<2 & mod(x,{b})!=1; count");
                check(&q, Some(&count.to_string()), false)?;
                generated += 1;
            }
        }
    }
    let ranges = long_ranges()?;
    let timing = sample(10, || {
        Ok(CASES
            .iter()
            .map(|(q, _)| discover(q, DEFAULT_BUDGET).work)
            .sum::<usize>())
    })?;
    Ok(
        json!({"cases":cases,"answered":answered,"generated":generated,"ranges":ranges,
            "search":timing}),
    )
}

type Test = fn(i64) -> bool;

/// Conditions that change inside the range, always hold or need more than a
/// remainder of the unknown itself.
const CONDITIONS: &[(&str, Test)] = &[
    ("mod(k^2,7)=2 & k<=40000", |k| k * k % 7 == 2),
    ("mod(k,5)=1 & 0<1", |k| k % 5 == 1),
    ("mod(k,3)=0 | mod(k,5)=0", |k| k % 3 == 0 || k % 5 == 0),
    ("gcd(k,30)=1 & k^2>=100000000", |k| {
        [2, 3, 5].iter().all(|p| k % p != 0) && k * k >= 100_000_000
    }),
    ("mod(floor(k/10),10)=3 & mod(k,10)<5", |k| {
        k / 10 % 10 == 3 && k % 10 < 5
    }),
    ("k<12000 & mod(k*(k+1),8)=2 | k>=12000 & mod(k,9)=4", |k| {
        if k < 12000 {
            k * (k + 1) % 8 == 2
        } else {
            k % 9 == 4
        }
    }),
    ("abs(k-15000)>3000 & mod(k,4)!=1", |k| {
        (k - 15000).abs() > 3000 && k % 4 != 1
    }),
    ("max(mod(k,12),mod(k,7))=6", |k| (k % 12).max(k % 7) == 6),
];

/// Ranges that no list holds, against a plain loop over every integer.
fn long_ranges() -> Result<usize> {
    let mut asked = 0;
    for (lo, hi) in [(1, 20_000), (8_999, 31_337)] {
        for (condition, holds) in CONDITIONS {
            let of: Vec<i64> = (lo..=hi).filter(|&k| holds(k)).collect();
            let curve = |k: &i64| k * k - 30_000 * k;
            for (goal, expected) in [
                ("count", Some(of.len() as i64)),
                ("sum k^2-k", Some(of.iter().map(|k| k * k - k).sum())),
                ("maximum k", of.last().copied()),
                ("minimum k^2-30000*k", of.iter().map(curve).min()),
            ] {
                let expected = expected.ok_or("no integer meets the condition")?;
                let q = format!("Space k in {lo}..{hi}; where {condition}; {goal}");
                check(&q, Some(&expected.to_string()), false)?;
                asked += 1;
            }
        }
    }
    Ok(asked)
}
