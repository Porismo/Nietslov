//! Which points on a sphere are chosen if chosen ones keep a distance and each
//! has its own weight? The controls are known numbers of points that fit. Where
//! only a published theorem gives the number, it is assumed.
use crate::{
    goal::{discover, Answer, Resources, DEFAULT_BUDGET},
    lean, Result,
};
use serde_json::{json, Value};

/// `most` is a published limit on how many points fit, with its source.
fn model(d: usize, n: usize, r: usize, c: usize, most: Option<(&str, usize)>) -> String {
    let names = (0..(d + 1) * n)
        .map(|i| format!("z{i}"))
        .collect::<Vec<_>>();
    let b = &names[d * n..];
    let mut rows = names[..d * n]
        .chunks(d)
        .map(|point| {
            let norm = point
                .iter()
                .map(|x| format!("{x}^2"))
                .collect::<Vec<_>>()
                .join("+");
            format!("{norm}={r}")
        })
        .collect::<Vec<_>>();
    rows.extend(b.iter().map(|x| format!("{x}^2={x}")));
    for i in 0..n {
        for j in i + 1..n {
            let dist = (0..d)
                .map(|k| format!("(z{}-z{})^2", i * d + k, j * d + k))
                .collect::<Vec<_>>()
                .join("+");
            let factor = if c == 1 {
                String::new()
            } else {
                format!("*{c}")
            };
            rows.push(format!("{dist}>={}*{}{factor}", b[i], b[j]));
        }
    }
    let goal = b
        .iter()
        .enumerate()
        .map(|(i, x)| format!("{}*{x}", i + 1))
        .collect::<Vec<_>>()
        .join("+");
    if let Some((source, most)) = most {
        rows.push(format!("assume {source}: {}<={most}", b.join("+")));
    }
    format!(
        "Model real {}; {}; maximum {goal}",
        names.join(","),
        rows.join("; ")
    )
}

pub fn study() -> Result<Value> {
    let three = Some(("Musin 2006", 12));
    let four = Some(("Musin 2008", 24));
    let mut cases = vec![];
    for (d, n, r, c, k, most) in [
        // Directions 60 degrees apart in two, three and four dimensions.
        (2, 8, 2, 2, 6, None),
        (3, 14, 3, 3, 12, three),
        (4, 25, 5, 5, 24, four),
        // All points, then three orthoplexes.
        (5, 12, 4, 4, 12, None),
        (3, 8, 1, 2, 6, None),
        (4, 11, 1, 2, 8, None),
        (5, 12, 3, 6, 10, None),
        // Negative inner products, antipodes, and beyond the diameter.
        (6, 15, 2, 5, 5, None),
        (4, 10, 3, 7, 5, None),
        (3, 5, 1, 3, 3, None),
        (4, 7, 1, 4, 2, None),
        (4, 7, 1, 5, 1, None),
    ] {
        let problem = model(d, n, r, c, most);
        let expected = (n - k + 1..=n).sum::<usize>();
        let found = discover(&problem, DEFAULT_BUDGET);
        let mut certificate = found.certificate.ok_or("missing selection")?;
        let sources: Vec<_> = certificate.assumptions.iter().map(|a| &a.name).collect();
        if certificate.problem != problem
            || !matches!(&certificate.answer, Answer::Bound { value, .. } if *value == expected.to_string())
            || !certificate.verify_with_resources(Resources::with_work(found.work))?
            || sources != most.iter().map(|m| m.0).collect::<Vec<_>>()
            || !lean::verify_goal(&certificate)?
        {
            return Err(format!("incorrect weighted selection {:?}", (d, n, r, c)));
        }
        // Without the theorem the question stays open.
        if most.is_some()
            && discover(&model(d, n, r, c, None), DEFAULT_BUDGET)
                .certificate
                .is_some()
        {
            return Err("a contact theorem that is not needed".into());
        }
        let short = Resources::with_work(1);
        if certificate.verify_with_resources(short).is_ok()
            || discover(&problem, 1).certificate.is_some()
        {
            return Err("accepted interrupted selection".into());
        }
        cases.push(
            json!({"problem":problem,"expected":expected,"certificate":certificate,
            "work":found.work}),
        );
        if let Answer::Bound { value, .. } = &mut certificate.answer {
            *value = (expected + 1).to_string();
        }
        if certificate
            .verify_with_resources(Resources::default())
            .unwrap_or(false)
        {
            return Err("accepted altered selection".into());
        }
    }
    Ok(json!({"answered":cases.len(),"cases":cases}))
}
