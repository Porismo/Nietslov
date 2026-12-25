//! Orders without a long rise or a long fall, by direct permutation
//! enumeration. The engine is asked twice: with conditions on the order
//! itself, and with diagrams that fit into the two bounds.
use crate::{goal::Answer, library::Library, manifest::Manifest, Rational, Result};
use serde_json::{json, Value};

fn enumerate(remaining: u32, order: &mut Vec<u32>, bounds: [usize; 2], total: &mut [u64; 2]) {
    if remaining == 0 {
        total[0] += 1;
        // Test subsequences themselves, independently of any tableau.
        for mask in 1usize..1 << order.len() {
            let mut last = None;
            let (mut up, mut down) = (true, true);
            for (i, &x) in order.iter().enumerate() {
                if mask >> i & 1 != 0 {
                    if let Some(y) = last {
                        up &= y < x;
                        down &= y > x;
                    }
                    last = Some(x);
                }
            }
            let len = mask.count_ones() as usize;
            if (up && len > bounds[0]) || (down && len > bounds[1]) {
                return;
            }
        }
        total[1] += 1;
    } else {
        let mut choices = remaining;
        while choices != 0 {
            let x = choices.trailing_zeros();
            choices &= choices - 1;
            order.push(x);
            enumerate(remaining ^ (1 << x), order, bounds, total);
            order.pop();
        }
    }
}

/// Every choice of `k` places in order has a step that goes the other way.
fn none(n: usize, k: usize, rising: bool) -> String {
    let at: Vec<_> = (1..=k).map(|i| format!("i{i}")).collect();
    let step = |x: &[String]| match rising {
        true => format!("p({})-p({})", x[0], x[1]),
        false => format!("p({})-p({})", x[1], x[0]),
    };
    let ranges: Vec<_> = at.iter().map(|x| format!("{x} in 1..{n}")).collect();
    let order: Vec<_> = at
        .windows(2)
        .map(|x| format!("{}<{}", x[0], x[1]))
        .collect();
    let steps: Vec<_> = at.windows(2).map(step).collect();
    let steps = match steps.len() {
        1 => steps[0].clone(),
        _ => format!("max({})", steps.join(",")),
    };
    format!(
        "min({} where {}: {steps})>0",
        ranges.join(","),
        order.join("&")
    )
}
fn orders(n: usize, [w, h]: [usize; 2]) -> Result<Manifest> {
    let mut event = vec![];
    if w < n {
        event.push(none(n, w + 1, true));
    }
    if h < n {
        event.push(none(n, h + 1, false));
    }
    Manifest::from_value(&json!({"version":1,
        "unknowns":{"p":{"type":"function","from":format!("1..{n}"),"to":format!("1..{n}")}},
        "constraints":["all_different(p)"],"goal":{"probability":event.join("&")}}))
}
/// Each order is a pair of fillings of one diagram, whose width and height
/// are the longest rise and fall. The file counts the fillings.
fn shapes(n: usize, [w, h]: [usize; 2]) -> Result<Manifest> {
    let rows: Vec<_> = (0..4)
        .map(|i| if i < h { format!("r{i}") } else { "0".into() })
        .collect();
    let free = &rows[..h];
    let ranges: Vec<_> = free.iter().map(|r| format!("{r} in 0..{w}")).collect();
    let falling: String = free
        .windows(2)
        .map(|r| format!("&{}>={}", r[0], r[1]))
        .collect();
    let mut input = Manifest::from_value(&json!({"version":1,"goal":{"evaluate":format!(
        "sum({} where {}={n}{falling}: fillings({})^2)/{}",
        ranges.join(","),
        free.join("+"),
        rows.join(","),
        (1..=n).product::<usize>()
    )}}))?;
    input.include(&[Library::shipped("diagrams")?])?;
    Ok(input)
}

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    for n in 4..=7 {
        for bounds in [[2, 2], [3, 2], [2, 4]] {
            let mut total = [0; 2];
            enumerate((1 << n) - 1, &mut vec![], bounds, &mut total);
            let direct = Rational::new(total[1].into(), total[0].into()).to_string();
            for (kind, input) in [
                ("order", orders(n, bounds)?),
                ("shapes", shapes(n, bounds)?),
            ] {
                let reply = input.discover(20_000_000)?;
                let mut proof = reply.certificate().ok_or("missing probability")?;
                if !matches!(&proof.proof.answer,Answer::Value{value} if value==&direct)
                    || !proof.verify_against(&input, None)?
                {
                    return Err("permutation enumeration disagrees".into());
                }
                let work = reply.result.work;
                cases.push(json!({"question":kind,"proof":proof,"direct":direct,"work":work}));
                proof.proof.answer = Answer::Value { value: "-1".into() };
                if proof.verify_against(&input, None)? {
                    return Err("altered mass accepted".into());
                }
            }
        }
    }
    Ok(json!({"cases":cases}))
}
