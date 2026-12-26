//! Independent finite controls. The engine receives no proposed ceiling,
//! table, coordinate order, witness or expected value.
use crate::{
    goal::{discover, Answer, DEFAULT_BUDGET},
    Result,
};
use serde_json::{json, Value};

const CYCLE:&str="Model natural a,b,c,d,p,q,r,s,t; a>0; b>0; c>0; d>0; a^2+b^2=p^2; b^2+c^2=q^2; c^2+d^2=r^2; d^2+a^2=s^2; a<=t; b<=t; c<=t; d<=t; minimum t";
const SUM: &str = "Model natural u,v,w,t; u>0; v>0; w>0; u^2+2*v^2+3*w^2=t^2; minimum t";
const BITS: &str = "Space a,b,c,d,e,f,g,h,j in 0..1; where a+b!=c+d & a+b!=e+f & c+d!=e+f; count";
const MATRIX: &str = "Space a,b,c,d,e,f,g,h,j in 0..1; maximum det([[a,b,c],[d,e,f],[g,h,j]])";
const TWO: &str = "Model natural a,b,c,d,n; a>0; a<=b; a<c; c<=d; a^3+b^3=n; c^3+d^3=n; minimum b";
const THREE: &str = "Model natural a,b,c,d,e,f,n; a>0; a<=b; a<c; c<=d; c<e; e<=f; a^3+b^3=n; c^3+d^3=n; e^3+f^3=n; minimum b";

/// The least greatest part of a number that is a sum of two like powers in
/// so many ways, from every sum with parts up to `top`.
fn least_part(power: u32, ways: usize, top: u64) -> u64 {
    let mut sums = std::collections::BTreeMap::<u64, Vec<u64>>::new();
    for a in 1..=top {
        for b in a..=top {
            sums.entry(a.pow(power) + b.pow(power)).or_default().push(b);
        }
    }
    // The ways with the least greatest parts, listed from the least.
    let least = sums.values().filter_map(|b| b.iter().rev().nth(ways - 1));
    least.min().copied().unwrap_or(0)
}

pub fn study() -> Result<Value> {
    let square = |x: usize, y: usize| (0..=x + y).any(|s| s * s == x * x + y * y);
    let mut cycle = usize::MAX;
    let mut weighted = usize::MAX;
    for a in 1..=8 {
        for b in 1..=8 {
            for c in 1..=8 {
                for d in 1..=8 {
                    if square(a, b) && square(b, c) && square(c, d) && square(d, a) {
                        cycle = cycle.min(a.max(b).max(c).max(d));
                    }
                    if a * a + 2 * b * b + 3 * c * c == d * d {
                        weighted = weighted.min(d);
                    }
                }
            }
        }
    }
    let mut count = 0;
    let mut det = 0;
    for k in 0..512 {
        let [a, b, c, d, e, f, g, h, j] = std::array::from_fn(|i| (k >> i) & 1i32);
        if a + b != c + d && a + b != e + f && c + d != e + f {
            count += 1;
        }
        det = det.max(a * e * j + b * f * g + c * d * h - c * e * g - b * d * j - a * f * h);
    }
    let mut cases = vec![];
    for (problem, control) in [
        (CYCLE, cycle),
        (SUM, weighted),
        (BITS, count),
        (MATRIX, det as usize),
    ] {
        let d = discover(problem, DEFAULT_BUDGET);
        let c = d.certificate.as_ref().ok_or("missing factored result")?;
        let value = match &c.answer {
            Answer::Count { count } => count,
            Answer::Extremum { value, .. } | Answer::Value { value } => value,
            _ => return Err("unexpected result".into()),
        };
        if *value != control.to_string() || !c.verify() {
            return Err("independent control disagrees".into());
        }
        cases.push(json!({"control":control,"result":d}));
    }
    let incomplete = discover(CYCLE, 1);
    if incomplete.certificate.is_some() || incomplete.reason.as_deref() != Some("budget exhausted")
    {
        return Err("incomplete search accepted".into());
    }
    // Numbers that nothing reads never have to be listed. The target reads
    // one of k decimal numbers, so ten choices settle 10^k of them. Its
    // values are too large for the search and are compared as fractions.
    let mut wide = vec![];
    let top = crate::Int::from(110).pow(32).to_string();
    for k in 7..=11 {
        let names = (0..k)
            .map(|i| format!("x{i}"))
            .collect::<Vec<_>>()
            .join(",");
        let problem = format!("Space {names} in 1..10; y,z in [1]; maximum (100+x0)^32");
        let d = discover(&problem, DEFAULT_BUDGET);
        let c = d.certificate.as_ref().ok_or("wide product was listed")?;
        if !matches!(&c.answer, Answer::Value { value } if *value == top) || !c.verify() {
            return Err(format!("wrong maximum over {k} numbers"));
        }
        let short = discover(&problem, d.work - 1);
        if short.certificate.is_some() || short.reason.as_deref() != Some("budget exhausted") {
            return Err("incomplete listing accepted".into());
        }
        wide.push(json!({"problem":problem,"result":d,"one_less":short}));
    }
    // Each sum equation gives the number from its parts, so only parts are
    // listed, and the equations join on the number. The greatest part bounds
    // the others, so listing parts up to a bound covers every smaller answer.
    let mut joined = vec![];
    for (problem, control) in [
        (TWO.to_string(), least_part(3, 2, 40)),
        (TWO.replace('3', "4"), least_part(4, 2, 200)),
        (THREE.to_string(), least_part(3, 3, 500)),
    ] {
        let d = discover(&problem, 1 << 26);
        let c = d.certificate.as_ref().ok_or("missing joined result")?;
        if !matches!(&c.answer, Answer::Extremum { value, .. } if *value == control.to_string())
            || !c.verify()
        {
            return Err("independent control disagrees".into());
        }
        let short = discover(&problem, d.work - 1);
        if short.certificate.is_some() || short.reason.as_deref() != Some("budget exhausted") {
            return Err("incomplete join accepted".into());
        }
        joined.push(json!({"control":control,"result":d,"one_less":short}));
    }
    Ok(json!({"cases":cases,"incomplete":incomplete,"wide":wide,"joined":joined}))
}
