//! Compare the search by the other root with direct enumeration of every tuple.
use crate::{
    goal::{discover, Answer, DEFAULT_BUDGET},
    Result,
};
use num_integer::Roots;
use serde_json::{json, Value};

/// The solutions up to `top` of x^2+y^2+z^2+c=k*x*y*z. If x<=y<=z then k*x*y
/// is z+(x^2+y^2+c)/z and so at most 3*top+|c|. Each such pair has two values
/// of z.
fn pairs(k: i64, c: i64, top: i64) -> usize {
    let most = 3 * top + c.abs();
    let mut count = 0;
    for x in (1..).take_while(|x| k * x * x <= most) {
        for y in x..=top.min(most / (k * x)) {
            let sum = k * x * y;
            let gap = sum * sum - 4 * (x * x + y * y + c);
            let root = gap.max(0).sqrt();
            if root * root != gap {
                continue;
            }
            let mut twice = vec![sum - root, sum + root];
            twice.dedup();
            for z in twice.into_iter().filter(|z| z % 2 == 0).map(|z| z / 2) {
                if y <= z && z <= top {
                    count += match (x == y, y == z) {
                        (true, true) => 1,
                        (false, false) => 6,
                        _ => 3,
                    };
                }
            }
        }
    }
    count
}

/// Ranges far too long to list, against all pairs that can have a solution.
fn long_ranges() -> Result<Vec<Value>> {
    let shifts = (1..=3).flat_map(|k| (0..=8).map(move |c| (k, c)));
    // Here the values of z for one x have a distance whose square is not one.
    let shifts = shifts.chain([(1, -6), (1, -7), (2, -3), (2, -4)]);
    let mut cases = vec![];
    for (k, c) in shifts {
        let equation = format!("x^2+y^2+z^2+{c}={k}*x*y*z").replace("+-", "-");
        let problem = format!("Space x,y,z in 1..100000; where {equation}; count");
        let expected = pairs(k, c, 100_000);
        let r = discover(&problem, DEFAULT_BUDGET);
        let c = r.certificate.ok_or("missing count in a long range")?;
        if !matches!(&c.answer, Answer::Count { count } if count == &expected.to_string())
            || !c.verify()
        {
            return Err(format!("{problem} has {expected} solutions"));
        }
        cases.push(json!({"problem": problem, "expected": expected, "work": r.work}));
    }
    Ok(cases)
}

pub fn study() -> Result<Value> {
    let mut cases = Vec::new();
    for n in 3..=7 {
        let v: Vec<_> = (0..n).map(|i| format!("a{i}")).collect();
        let sum = v
            .iter()
            .map(|x| format!("{x}^2"))
            .collect::<Vec<_>>()
            .join("+");
        for k in 1..=n + 1 {
            let mut expected = [0; 3];
            for x in 1..=69 {
                for mut bits in 0..4u64.pow(n - 1) {
                    let mut a = vec![x];
                    for _ in 1..n {
                        a.push(1 + bits % 4);
                        bits /= 4;
                    }
                    if a.iter().map(|v| v * v).sum::<u64>()
                        == u64::from(k) * a.iter().product::<u64>()
                    {
                        expected[0] += 1;
                        expected[1] += usize::from(x > a[1]);
                        expected[2] += usize::from(a[1] != a[2]);
                    }
                }
            }
            let prefix = format!(
                "Space a0 in 1..69; {} in 1..4; where {sum}={k}*{}",
                v[1..].join(","),
                v.join("*")
            );
            for (extra, control) in ["", " & a0>a1", " & a1!=a2"].into_iter().zip(expected) {
                let problem = format!("{prefix}{extra}; count");
                let r = discover(&problem, DEFAULT_BUDGET);
                let c = r.certificate.as_ref().ok_or("missing count")?;
                if !matches!(&c.answer,Answer::Count{count} if count==&control.to_string())
                    || c.problem != problem
                    || !c.verify()
                    || discover(&problem, r.work - 1).certificate.is_some()
                {
                    return Err("unverified count".into());
                }
                cases.push(
                    json!({"problem":problem,"expected":control,"certificate":c,"work":r.work}),
                );
            }
        }
    }
    Ok(json!({"answered":cases.len(),"cases":cases,"long_ranges":long_ranges()?}))
}
