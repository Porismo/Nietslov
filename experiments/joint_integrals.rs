//! Walks that return to their starts, and averages over unitary matrices.
//! The controls list every walk and every permutation. Neither uses a
//! determinant, a reflection or a constant term.
use crate::{
    goal::{Answer, Resources},
    manifest::Manifest,
    Rational, Result,
};
use serde_json::{json, Value};

fn literal(t: usize, starts: &[i32], wall: bool) -> Rational {
    let mut ends = 0u32;
    let mut hits = 0u32;
    for bits in 0..1usize << (t * starts.len()) {
        let mut x = starts.to_vec();
        let mut ok = true;
        for s in 0..t {
            for (i, p) in x.iter_mut().enumerate() {
                *p += if bits >> (i * t + s) & 1 == 1 { 1 } else { -1 };
            }
            ok &= (!wall || x[0] > 0) && x.windows(2).all(|p| p[0] < p[1]);
        }
        if x == starts {
            ends += 1;
            hits += u32::from(ok);
        }
    }
    Rational::new(hits.into(), ends.into())
}
/// Walk `i` stands at `X(i,s)` after `s` steps. The average is over the
/// walks that end where they began.
fn bridges(t: usize, start: &[i32], wall: bool) -> Result<Manifest> {
    let n = start.len();
    let mut event = format!("min(i in 1..{},s in 1..{t}: X(i+1,s)-X(i,s))>0", n - 1);
    if wall {
        event += &format!("&min(i in 1..{n},s in 1..{t}: X(i,s))>0");
    }
    Manifest::from_value(&json!({"version":1,"given":{"start":{"entries":[start]}},
        "unknowns":{"step":{"type":"function","from":[format!("1..{n}"),format!("1..{t}")],"to":[-1,1]}},
        "definitions":{"X":{"indices":{"i":format!("1..{n}"),"s":format!("1..{t}")},"value":"start(1,i)+sum(u in 1..s: step(i,u))"}},
        "constraints":[{"forall":{"i":format!("1..{n}")},"require":format!("X(i,{t})=start(1,i)")}],
        "goal":{"probability":event}}))
}

/// The average of |trace|^(2k) over unitary matrices of order `n`. The
/// eigenvalues have the product of their squared distances as density, and
/// every factor is multiplied by its variables to make it a polynomial.
fn trace_power(n: usize, k: usize) -> Result<Manifest> {
    let x: Vec<_> = ('x'..='z').take(n).map(String::from).collect();
    let without = |i: usize| match n {
        1 => "1".into(),
        _ => [&x[..i], &x[i + 1..]].concat().join("*"),
    };
    // The sum of the inverses times all variables.
    let inverse = (0..n).map(without).collect::<Vec<_>>().join("+");
    let mut f = format!("({})^{k}*({inverse})^{k}", x.join("+"));
    for i in 0..n {
        for j in 0..n {
            if i != j {
                f += &format!("*({}-{})", x[i], x[j]);
            }
        }
    }
    for v in &x {
        f = format!("coefficient({f},{v},{})", k + n - 1);
    }
    let all: usize = (1..=n).product();
    Manifest::from_value(&json!({"version":1,"goal":{"evaluate":format!("{f}/{all}")}}))
}

/// The same average is the number of permutations of `k` without a rise
/// longer than `n`. List them.
fn short_rises(k: usize, n: usize, order: &mut Vec<usize>) -> u64 {
    if order.len() == k {
        let mut best = vec![0; k];
        for i in 0..k {
            let before = (0..i).filter(|&j| order[j] < order[i]);
            best[i] = 1 + before.map(|j| best[j]).max().unwrap_or(0);
        }
        return u64::from(best.iter().all(|&b| b <= n));
    }
    let mut count = 0;
    for x in 0..k {
        if !order.contains(&x) {
            order.push(x);
            count += short_rises(k, n, order);
            order.pop();
        }
    }
    count
}

fn check(input: &Manifest, expected: Rational, cases: &mut Vec<Value>) -> Result<()> {
    let budget = Resources::default();
    let reply = input.discover_with_resources(budget)?;
    let mut proof = reply.certificate().ok_or("missing joint probability")?;
    if !matches!(&proof.proof.answer,Answer::Value{value} if value==&expected.to_string())
        || !proof.verify_against(input, Some(budget))?
    {
        return Err("direct enumeration disagrees".into());
    }
    let work = reply.result.work;
    cases.push(json!({"proof":proof,"direct":expected.to_string(),"work":work}));
    proof.proof.answer = Answer::Value {
        value: (expected + Rational::from_integer(1.into())).to_string(),
    };
    if proof.verify_against(input, Some(budget))? {
        return Err("invalid mass accepted".into());
    }
    Ok(())
}

pub fn study() -> Result<Value> {
    let mut cases = Vec::new();
    for (t, start) in [(2, vec![1, 3, 7]), (4, vec![2, 6, 8]), (6, vec![1, 5])] {
        for wall in [false, true] {
            check(
                &bridges(t, &start, wall)?,
                literal(t, &start, wall),
                &mut cases,
            )?;
        }
    }
    for n in 1..=3 {
        for k in 1..=5 {
            let count = short_rises(k, n, &mut vec![]);
            let expected = Rational::from_integer(count.into());
            check(&trace_power(n, k)?, expected, &mut cases)?;
        }
    }
    Ok(json!({"cases":cases}))
}
