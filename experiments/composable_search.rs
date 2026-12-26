//! Original controls for symmetric elimination, bounds and their replay.
use crate::{
    goal::{discover, Answer, Resources},
    Result,
};
use serde_json::{json, Value};

const FIXED: &str = "Model real x,y; x^2+y^2=41; x*y=20; x>0; minimum x^3+y^3";
const VARIABLE: &str = "Model real a,b,c,d,e; a>0; b>0; c>0; d>0; a+b+c+d+e>0; find a+b+c+d+e";
const WIDE:&str="Model real a,b,c,d,e,f,g,h,j; a>0; b>0; c>0; d>0; a+b+c+d+e+f+g+h+j>=0; find a+b+c+d+e+f+g+h+j";
const SIGNS: &str = "Space a,b,c,d,e,f,g,h,j in [-1,1]; minimum (a*b+c*d+e*f)^2+(g*h+j)^2";
const DET:&str="Space a,b,c,d,e,f,g,h,j,k,l,m,n,o,p,q in 0..1; maximum det([[a,b,c,d],[e,f,g,h],[j,k,l,m],[n,o,p,q]])";
const FACE: &str = "Space a,b,c,d,e,f,g,h,j in 1..6; where max(a,b,c,d,e,f,g,h,j)=6; count";

// A direct control enumerates the final coordinate by divisibility and
// counts permutations explicitly. It uses no divisor join.
fn enumerate(k: usize, m: u128, n: u128, chosen: &mut Vec<u128>) -> u128 {
    let first = chosen.last().copied().unwrap_or(1);
    if k == 1 {
        if n % m != 0 || n / m < first {
            return 0;
        }
        chosen.push(n / m);
        let mut ways = 1;
        for (i, &x) in chosen.iter().enumerate() {
            ways =
                ways * (i + 1) as u128 / chosen[..=i].iter().filter(|&&y| x == y).count() as u128;
        }
        chosen.pop();
        return ways;
    }
    let mut total = 0;
    for x in first.max(n / m + 1)..=k as u128 * n / m {
        chosen.push(x);
        total += enumerate(k - 1, m * x - n, n * x, chosen);
        chosen.pop();
    }
    total
}

fn rectangular(n: usize) -> String {
    let sum = |xs: Vec<String>| xs.join("+");
    let column = |c| sum((0..n).map(|i| format!("{c}{i}")).collect());
    let mut facts = vec![format!(
        "Model nonnegative {}",
        (0..n)
            .map(|i| format!("a{i},b{i}"))
            .collect::<Vec<_>>()
            .join(",")
    )];
    for i in 0..n {
        facts.push(format!("a{i}+b{i}=2"));
    }
    facts.push(format!("{}=2", column('a')));
    facts.push(format!("{}={}", column('b'), 2 * (n - 1)));
    let terms = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| format!("{}{j}", if i == j { 'a' } else { 'b' }))
                .collect::<Vec<_>>()
                .join("*")
        })
        .collect();
    facts.push(format!("minimum {}", sum(terms)));
    facts.join("; ")
}

// Only the diagonal output coordinates are requested. The discarded
// squares vanish at a pair of opposed elementary matrices.
fn diagonal(n: usize) -> String {
    let ids = |c| {
        (0..n)
            .flat_map(move |i| (0..n).map(move |j| format!("{c}{i}{j}")))
            .collect::<Vec<_>>()
    };
    let norm = |c| {
        ids(c)
            .iter()
            .map(|x| format!("{x}^2"))
            .collect::<Vec<_>>()
            .join("+")
    };
    let coords = (0..n)
        .map(|i| {
            let dot = |a, b| {
                (0..n)
                    .map(|j| format!("{a}{i}{j}*{b}{j}{i}"))
                    .collect::<Vec<_>>()
                    .join("+")
            };
            format!("({}-({}))^2", dot('u', 'v'), dot('v', 'u'))
        })
        .collect::<Vec<_>>()
        .join("+");
    format!(
        "Model real {},{}; {}=4; {}=9; maximum {coords}",
        ids('u').join(","),
        ids('v').join(","),
        norm('u'),
        norm('v')
    )
}

/// The shortest ruler with this many marks on which no two pairs of marks
/// are equally far apart.
fn marks(n: usize) -> String {
    let at = |i: usize| if i == 0 { "0".into() } else { format!("m{i}") };
    let mut apart = vec![];
    for i in 0..n {
        for j in i + 1..n {
            apart.push(format!("({}-{})", at(j), at(i)));
        }
    }
    let mut parts: Vec<_> = vec![format!(
        "Model natural {}",
        (1..n).map(at).collect::<Vec<_>>().join(",")
    )];
    parts.extend((1..n).map(|i| format!("{}>{}", at(i), at(i - 1))));
    for (k, a) in apart.iter().enumerate() {
        parts.extend(apart[..k].iter().map(|b| format!("{a}!={b}")));
    }
    parts.push(format!("minimum {}", at(n - 1)));
    parts.join("; ")
}

pub fn study() -> Result<Value> {
    let budget = 200_000;
    let mut cases = vec![];
    let mut exact = |problem: String, control: String| -> Result<()> {
        let d = discover(&problem, budget);
        let c = d
            .certificate
            .as_ref()
            .ok_or_else(|| format!("missing result for {problem}"))?;
        let actual = match &c.answer {
            Answer::Count { count } => count,
            Answer::Extremum { value, .. } | Answer::Bound { value, .. } => value,
            _ => return Err("unexpected answer type".into()),
        };
        if actual != &control || !c.verify_with_resources(Resources::with_work(budget))? {
            return Err("control or replay failed".into());
        }
        cases.push(json!({"problem":problem,"budget":budget,"expected":control,"result":d}));
        Ok(())
    };
    for k in [2, 4, 5] {
        let sum = (b'a'..)
            .take(k)
            .map(|i| format!("1/{}", i as char))
            .collect::<Vec<_>>()
            .join("+");
        for (m, n) in [(1, 1), (3, 2), (2, 1)] {
            exact(
                format!("Count {sum}={m}/{n} over positive integers"),
                enumerate(k, m, n, &mut vec![]).to_string(),
            )?;
        }
    }
    exact(FIXED.into(), (4_i32.pow(3) + 5_i32.pow(3)).to_string())?;
    for n in [5, 6] {
        // Substitute a_i=2/n and b_i=2(n-1)/n in the original coefficient.
        let x = crate::Rational::new(2.into(), n.into());
        let y = &x * crate::Int::from(n - 1);
        let control = x * y.pow(n as i32 - 1) * crate::Int::from(n);
        exact(rectangular(n), control.to_string())?;
    }
    // The first product counts twice, so its first factor vanishes and the
    // other four numbers share the sum: 2*4*(1/2)*(3/2)^3.
    exact(rectangular(5) + "+a0*b1*b2*b3*b4", "27/2".into())?;
    for n in [4, 5] {
        exact(diagonal(n), (2 * 4 * 9).to_string())?;
    }
    exact(
        diagonal(4).replace("maximum ", "maximum 1+"),
        (1 + 2 * 4 * 9).to_string(),
    )?;
    // A stopped search reports what it has ruled out. Such a bound is never
    // on the wrong side of the control, and one unit of work less than the
    // exact answer needs leaves at most a bound.
    let mut deductions = vec![];
    let ruler = marks(7);
    for (problem, lower, expected) in [
        (SIGNS, true, 1),
        (DET, false, 3),
        (&ruler, true, 25),
        (FACE, true, 6i64.pow(9) - 5i64.pow(9)),
    ] {
        let d = discover(problem, budget);
        let c = d.certificate.as_ref().ok_or("missing exact answer")?;
        let value = match &c.answer {
            Answer::Count { count } => count,
            Answer::Extremum { value, .. } | Answer::Value { value } => value,
            _ => return Err("unexpected answer type".into()),
        };
        if *value != expected.to_string()
            || !c.verify_with_resources(Resources::with_work(d.work))?
        {
            return Err("control or replay failed".into());
        }
        let mut stopped = vec![];
        for work in [d.work / 8, d.work / 2, d.work - 1] {
            let s = discover(problem, work);
            if s.certificate.is_some() {
                return Err("stopped search answered".into());
            }
            if let Some(b) = &s.partial {
                let value: i64 = b.value.parse().map_err(|_| "fractional bound")?;
                let mut changed = b.clone();
                changed.value = (expected + if lower { 1 } else { -1 }).to_string();
                if (if lower {
                    value > expected
                } else {
                    value < expected
                }) || !b.verify(work)?
                    || changed.verify(d.work)?
                {
                    return Err("invalid or overstated bound".into());
                }
            }
            stopped.push(json!({"work":work,"partial":s.partial}));
        }
        deductions.push(json!({"problem":problem,"exact":d,"stopped":stopped}));
    }
    if !json!(deductions).to_string().contains("nietslov/bound") {
        return Err("no stopped search left a bound".into());
    }
    let mut open = vec![];
    for problem in [WIDE, VARIABLE] {
        let d = discover(problem, budget);
        if d.certificate.is_some() {
            return Err("inconclusive control answered".into());
        }
        open.push(json!({"problem":problem,"budget":budget,"result":d}));
    }
    Ok(json!({"exact":cases,"partial":deductions,"open":open}))
}
