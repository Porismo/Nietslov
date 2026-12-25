//! A question can bring its own rules, laws and generating polynomials.
//! Every case has a direct control that lists the objects. Counts are also
//! asked as a plain search over the same objects, which is the baseline.
use crate::{
    goal::{Answer, Resources},
    manifest::Manifest,
    Rational, Result,
};
use serde_json::{json, Value};

fn value(answer: &Answer) -> Option<&str> {
    match answer {
        Answer::Value { value } => Some(value),
        Answer::Count { count } => Some(count),
        _ => None,
    }
}
/// The work of a proved answer that replays and cannot be changed.
fn prove(mut body: Value, expected: &str) -> Result<(usize, Value)> {
    body["version"] = json!(1);
    let input = Manifest::from_value(&body)?;
    let found = input.discover(20_000_000)?;
    let work = found.result.work;
    let mut proof = found.certificate().ok_or("no proof")?;
    if value(&proof.proof.answer) != Some(expected) {
        return Err(format!("{:?} is not {expected}", proof.proof.answer));
    }
    let limits = Some(Resources::with_work(work));
    if !proof.verify_against(&input, limits)? {
        return Err("valid proof rejected".into());
    }
    if input.discover(work - 1)?.certificate().is_some() {
        return Err("interrupted search certified".into());
    }
    let kept = json!(proof);
    // Another rule leads to other numbers, so the old answer must not pass.
    for table in proof.manifest.tables.values_mut() {
        table.rules.reverse();
    }
    let changed = !proof.manifest.tables.is_empty();
    if changed && proof.verify_against(&input, None)? {
        return Err("changed rule accepted".into());
    }
    proof.manifest = input.clone();
    let right: Rational = expected.parse().map_err(|_| "expected a number")?;
    let value = (right + Rational::from_integer(1.into())).to_string();
    proof.proof.answer = Answer::Value { value };
    if proof.verify_against(&input, None)? {
        return Err("changed answer accepted".into());
    }
    Ok((work, kept))
}

/// Falling lists of k numbers with sum n.
fn partitions(n: usize, k: usize, most: usize) -> u64 {
    match k {
        0 => u64::from(n == 0),
        _ => (0..=n.min(most)).map(|a| partitions(n - a, k - 1, a)).sum(),
    }
}
/// Lists of n values from 1 to k in which every value occurs.
fn onto(n: usize, k: usize) -> u64 {
    let lists = (k as u64).pow(n as u32);
    let hit = |mut code: u64| {
        let mut seen = 0u64;
        for _ in 0..n {
            seen |= 1 << (code % k as u64);
            code /= k as u64;
        }
        seen.count_ones() as usize == k
    };
    (0..lists).filter(|&code| hit(code)).count() as u64
}
fn counts(cases: &mut Vec<Value>) -> Result<()> {
    let table = |name: &str, rules: Value, goal: String| json!({"tables":{name:{"indices":["n","k"],"rules":rules}},"goal":{"evaluate":goal}});
    let parts = json!([{"where":"n<0","value":0},{"where":"k=0&n!=0","value":0},
        {"where":"k=0|n=0","value":1},{"value":"P(n,k-1)+P(n-k,k)"}]);
    let all = json!([{"where":"n=0&k=0","value":1},{"where":"n=0|k=0","value":0},
        {"value":"k*(S(n-1,k)+S(n-1,k-1))"}]);
    for (n, k) in [(4, 2), (6, 3), (9, 3), (10, 4)] {
        let direct = partitions(n, k, n);
        let search = json!({"unknowns":{"a":{"type":"function","from":format!("1..{k}"),"to":format!("0..{n}")}},
            "constraints":[{"forall":{"i":format!("1..{}", k - 1)},"require":"a(i)>=a(i+1)"},format!("sum(i in 1..{k}: a(i))={n}")],
            "goal":{"count":"a"}});
        let rules = table("P", parts.clone(), format!("P({n},{k})"));
        pair(
            cases,
            "falling lists with a given sum",
            rules,
            search,
            direct,
        )?;
    }
    for (n, k) in [(3, 2), (4, 3), (6, 3), (7, 4)] {
        let search = json!({"unknowns":{"f":{"type":"function","from":format!("1..{n}"),"to":format!("1..{k}")}},
            "constraints":[format!("contains_all(f,{})", (1..=k).map(|v| v.to_string()).collect::<Vec<_>>().join(","))],
            "goal":{"count":"f"}});
        let rules = table("S", all.clone(), format!("S({n},{k})"));
        pair(
            cases,
            "lists that use every value",
            rules,
            search,
            onto(n, k),
        )?;
    }
    Ok(())
}
fn pair(cases: &mut Vec<Value>, kind: &str, rules: Value, search: Value, n: u64) -> Result<()> {
    let direct = n.to_string();
    let (work, proof) = prove(rules, &direct)?;
    let (baseline, _) = prove(search, &direct)?;
    cases.push(
        json!({"question":kind,"direct":direct,"work":work,"search_work":baseline,"proof":proof}),
    );
    Ok(())
}

/// Every way to pair up factors gives a product of their covariances.
fn pairings(factors: &[usize], covariance: &[Vec<i64>]) -> i64 {
    let Some((&first, rest)) = factors.split_first() else {
        return 1;
    };
    let total = |i: usize| {
        let mut left = rest.to_vec();
        let other = left.remove(i);
        covariance[first][other] * pairings(&left, covariance)
    };
    (0..rest.len()).map(total).sum()
}
/// The share of orders of k+1 numbers in which the first is the largest.
/// This is the average of the k-th power of an evenly spread number.
fn largest(k: usize) -> Rational {
    fn orders(left: &mut Vec<usize>, first: Option<usize>, top: usize, hits: &mut [u64; 2]) {
        if left.is_empty() {
            hits[0] += 1;
            hits[1] += u64::from(first == Some(top));
        }
        for i in 0..left.len() {
            let x = left.remove(i);
            orders(left, first.or(Some(x)), top, hits);
            left.insert(i, x);
        }
    }
    let mut hits = [0; 2];
    orders(&mut (0..=k).collect(), None, k, &mut hits);
    Rational::new(hits[1].into(), hits[0].into())
}
fn averages(cases: &mut Vec<Value>) -> Result<()> {
    // Two independent numbers give three dependent sums.
    let normal =
        json!({"x":{"normal":{"mean":0,"variance":1}},"y":{"normal":{"mean":0,"variance":2}}});
    let sums = ["(x+y)", "(x-y)", "(2*x+y)"];
    let covariance = [vec![3, -1, 4], vec![-1, 3, 0], vec![4, 0, 6]];
    for factors in [
        vec![0, 1],
        vec![0, 0, 1, 1],
        vec![0, 1, 2, 2, 2, 0],
        vec![2; 8],
    ] {
        let f = factors
            .iter()
            .map(|&i| sums[i])
            .collect::<Vec<_>>()
            .join("*");
        let direct = pairings(&factors, &covariance).to_string();
        let ask = json!({"unknowns":normal,"goal":{"expectation":f}});
        let (work, proof) = prove(ask, &direct)?;
        cases.push(json!({"question":"normal numbers","direct":direct,"work":work,"proof":proof}));
    }
    for k in 1..=6 {
        let direct = largest(k).to_string();
        let ask =
            json!({"unknowns":{"u":{"uniform":[0,1]}},"goal":{"expectation":format!("u^{k}")}});
        let (work, proof) = prove(ask, &direct)?;
        cases.push(
            json!({"question":"evenly spread numbers","direct":direct,"work":work,"proof":proof}),
        );
    }
    // A law can be a table. Fair signs can also be listed.
    let signs = json!({"m":{"indices":["k"],"rules":[{"where":"k%2=0","value":1},{"value":0}]}});
    for (n, k) in [(3, 2), (4, 4), (6, 4), (8, 6)] {
        let total: i64 = (0..1u32 << n)
            .map(|s| (2 * i64::from(s.count_ones()) - n).pow(k))
            .sum();
        let direct = Rational::new(total.into(), (1i64 << n).into()).to_string();
        let f = format!("sum(i in 1..{n}: s(i))^{k}");
        let law = json!({"tables":signs,"unknowns":{"s":{"type":"function","from":format!("1..{n}"),"to":{"moments":"m"}}},"goal":{"expectation":f}});
        let list = json!({"unknowns":{"s":{"type":"function","from":format!("1..{n}"),"to":[-1,1]}},"goal":{"expectation":f}});
        let (work, proof) = prove(law, &direct)?;
        let (baseline, _) = prove(list, &direct)?;
        cases.push(json!({"question":"sums of fair signs","direct":direct,"work":work,"search_work":baseline,"proof":proof}));
    }
    Ok(())
}

/// Walks of a king on the infinite board that return after n moves.
fn returns(x: i32, y: i32, n: u32) -> u64 {
    if n == 0 {
        return u64::from(x == 0 && y == 0);
    }
    let mut total = 0;
    for a in -1..=1 {
        for b in -1..=1 {
            if (a, b) != (0, 0) {
                total += returns(x + a, y + b, n - 1);
            }
        }
    }
    total
}
fn constant_terms(cases: &mut Vec<Value>) -> Result<()> {
    for n in 2..=6 {
        let direct = returns(0, 0, n).to_string();
        // One factor xy per move keeps every power positive.
        let f = format!("coefficient(coefficient(((1+x+x^2)*(1+y+y^2)-x*y)^{n},x,{n}),y,{n})");
        let (work, proof) = prove(json!({"goal":{"evaluate":f}}), &direct)?;
        cases.push(
            json!({"question":"closed walks of a king","direct":direct,"work":work,"proof":proof}),
        );
    }
    Ok(())
}

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    counts(&mut cases)?;
    averages(&mut cases)?;
    constant_terms(&mut cases)?;
    // Far beyond any list: the number of partitions of 200.
    let rules = json!({"tables":{"P":{"indices":["n","k"],"rules":[{"where":"n<0","value":0},{"where":"n=0","value":1},
        {"where":"k=0","value":0},{"value":"P(n,k-1)+P(n-k,k)"}]}},"goal":{"evaluate":"P(200,200)"}});
    let (work, _) = prove(rules, "3972999029388")?;
    Ok(json!({"cases":cases,"partitions_of_200":{"value":"3972999029388","work":work}}))
}
