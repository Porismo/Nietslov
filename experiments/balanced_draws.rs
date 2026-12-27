//! Do equal totals suffice when positions may only be used once? The total,
//! the sets that have it and the arrangements that are turned copies of each
//! other are questions of their own. Together they give the count.
use crate::{
    goal::{discover_with_resources, Answer, Resources},
    linear,
    manifest::Manifest,
    Rational, Result,
};
use serde_json::{json, Value};

/// Lines of a square: rows, columns and both diagonals.
fn lines(n: usize) -> Vec<Vec<usize>> {
    let line = |start: usize, step: usize| (0..n).map(|i| start + i * step).collect();
    (0..n)
        .map(|i| line(i * n, 1))
        .chain((0..n).map(|i| line(i, n)))
        .chain([line(0, n + 1), line(n - 1, n - 1)])
        .collect()
}

/// Numbers drawn into a square so that all its lines have one total.
fn square(n: usize, numbers: &str, goal: &str) -> String {
    let name = |i: usize| format!("x{}{}", i / n, i % n);
    let sum = |l: &Vec<usize>| l.iter().map(|&i| name(i)).collect::<Vec<_>>().join("+");
    let lines = lines(n);
    let equal: Vec<_> = lines[1..].iter().map(|l| sum(l) + "=w").collect();
    let names: Vec<_> = (0..n * n).map(name).collect();
    format!(
        "Space draw {} from {numbers}; let w={}; where {}; {goal}",
        names.join(","),
        sum(&lines[0]),
        equal.join(" & ")
    )
}

// Generate a signed control from the kernel of the line-sum matrix.
// Sorting discards the labels before the draw is given to the solver.
fn sparse(n: usize) -> Result<String> {
    let matrix: Vec<_> = (lines(n).iter())
        .map(|l| {
            let mut row = vec![Rational::default(); n * n];
            l.iter()
                .for_each(|&i| row[i] = Rational::from_integer(1.into()));
            row
        })
        .collect();
    let mut weights = vec![Rational::default(); n * n];
    let mut coefficient = 1;
    for vector in linear::nullspace(&matrix)?.basis {
        coefficient = coefficient * 37 % 10007;
        for (x, y) in weights.iter_mut().zip(vector) {
            *x += y * Rational::from_integer((60 * coefficient).into());
        }
    }
    weights.sort();
    let list: Vec<_> = weights.iter().map(ToString::to_string).collect();
    Ok(format!("[{}]", list.join(",")))
}

/// Sets of `size` numbers up to `top` with this total, one number at a time.
fn sets(top: usize, size: usize, total: usize) -> usize {
    let mut ways = vec![vec![0; total + 1]; size + 1];
    ways[0][0] = 1;
    for x in 1..=top {
        for k in (1..=size).rev() {
            for t in (x..=total).rev() {
                ways[k][t] += ways[k - 1][t - x];
            }
        }
    }
    ways[size][total]
}

fn ask(problem: &str, expected: &str) -> Result<Value> {
    let limits = Resources::with_work(10_000_000);
    let d = discover_with_resources(problem, limits);
    let c = d
        .certificate
        .ok_or_else(|| format!("no answer: {problem}"))?;
    let found = match &c.answer {
        Answer::Count { count } => count,
        Answer::Value { value } | Answer::Extremum { value, .. } => value,
        _ => return Err("unexpected answer".into()),
    };
    if found != expected || !c.verify_with_resources(limits)? {
        return Err(format!("expected {expected}: {problem}"));
    }
    Ok(json!({"problem":problem,"answer":expected,"work":d.work}))
}

pub fn study() -> Result<Value> {
    let inputs = [
        // Two unordered partitions into triples, six orders of the
        // triples and six orders inside each of them.
        ("Space draw a,b,c,d,e,f,g,h,j from 1..9; let t=a+b+c; where d+e+f=t & g+h+j=t; count", Some("2592")),
        // Each group needs one of each value. The three copies of
        // each value are distinct draw positions, giving (3!)^6.
        ("Space draw a,b,c,d,e,f,g,h,j from [-1,-1,-1,0,0,0,1,1,1]; let t=a+b+c; where t=d+e+f & t=g+h+j; count", Some("46656")),
        // Two assignments of covers, with 3! possible orders on each axis.
        ("Space draw a,b,c,d,e,f,g,h,j from -4..4; let t=a+b+c; where d+e+f=t & g+h+j=t & a+d+g=t & b+e+h=t & c+f+j=t; count", Some("72")),
        ("Space draw a,b,c,d,e,f,g,h,j from 1..9; let t=a+b+c; where d+e+f=t & g+h+j=t & a+d+g=t & b+e+h=t & c+f+j=t & a+e+j=t; count", Some("24")),
        ("Space draw a,b,c,d,e,f,g,h,j from 1..9; let t=a+b+c; where d+e+f=t & g+h+j=t & a+d+g=t & b+e+h=t & c+f+j=t & a+e+j=t & c+e+g=t; count", Some("8")),
        // The entire draw cannot split into three equal integer totals.
        ("Space draw a,b,c,d,e,f,g,h,j from [1,2,3,4,5,6,7,8,10]; let t=a+b+c; where d+e+f=t & g+h+j=t; count", Some("0")),
        // Both pairs hold one number of each sign.
        ("Space draw a,b,c,d from [-1,-1,1,1]; let t=a+b; where c+d=t; count", Some("16")),
    ];
    let mut checked = super::certified_reductions::check(&inputs)?;
    let mut parts = vec![];
    // All numbers together fix the total of a line. Few sets have it.
    for n in 3..=5 {
        let numbers = format!("1..{}", n * n);
        let total = n * (n * n + 1) / 2;
        for goal in ["minimum w", "maximum w"] {
            parts.push(ask(&square(n, &numbers, goal), &total.to_string())?);
        }
        let names = &["a", "b", "c", "d", "e"][..n];
        parts.push(ask(
            &format!(
                "Space pick {} from {numbers}; where {}={total}; count",
                names.join(","),
                names.join("+")
            ),
            &sets(n * n, n, total).to_string(),
        )?);
    }
    parts.push(ask(
        "Space pick a,b,c from [-1,-1,-1,0,0,0,1,1,1]; where a+b+c=0; count",
        "28",
    )?);
    parts.push(ask(&square(4, "1..16", "count"), "7040")?);
    parts.push(ask(&square(5, &sparse(5)?, "count"), "32")?);
    // Turned and mirrored squares are alike. There are eight of each.
    for (n, count) in [(3, "1"), (4, "880")] {
        let total = n * (n * n + 1) / 2;
        let last = n + 1;
        let input = Manifest::from_value(&json!({"version":1,"given":{"I":format!("1..{n}")},
            "unknowns":{"x":{"type":"function","from":["I","I"],"to":format!("1..{}",n*n),"sampling":"draw"}},
            "constraints":[
                {"forall":{"i":"I"},"require":format!("sum(j in I: x(i,j))={total}")},
                {"forall":{"j":"I"},"require":format!("sum(i in I: x(i,j))={total}")},
                format!("sum(i in I: x(i,i))={total}"),
                format!("sum(i in I: x(i,{last}-i))={total}")],
            "alike":[{"map":{"x(i,j)":"x(j,i)"}},{"map":{"x(i,j)":format!("x({last}-i,j)")}}],
            "goal":{"count":"x"}}))?;
        let limits = Resources::with_work(10_000_000);
        let r = input.discover_with_resources(limits)?;
        let c = r.certificate().ok_or("no count of alike squares")?;
        if !matches!(&c.proof.answer, Answer::Count { count: n } if n == count)
            || !c.verify_against(&input, Some(limits))?
        {
            return Err("unexpected number of alike squares".into());
        }
        parts.push(json!({"alike":n,"answer":count,"work":r.result.work}));
    }
    checked["parts"] = json!(parts);
    Ok(checked)
}
