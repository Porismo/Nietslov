//! Can one method prove three different geometric bounds?
use crate::{
    goal::{discover, Answer, Resources, DEFAULT_BUDGET},
    Result,
};
use serde_json::{json, Value};

fn point(i: usize, k: usize) -> String {
    format!("p{i}a{k}")
}
fn dot(i: usize, j: usize, d: usize) -> String {
    let terms: Vec<_> = (0..d)
        .map(|k| format!("{}*{}", point(i, k), point(j, k)))
        .collect();
    format!("({})", terms.join("+"))
}
/// `ball` states Jung's theorem. Points with all distances at most 1 lie in a
/// ball around some c with squared radius d / (2d + 2).
fn problem(n: usize, d: usize, family: &str, ball: bool) -> String {
    let mut names: Vec<_> = (0..n)
        .flat_map(|i| (0..d).map(move |k| point(i, k)))
        .collect();
    let mut given = vec![];
    if ball {
        names.extend((0..d).map(|k| format!("c{k}")));
        given.extend((0..n).map(|i| {
            let far: Vec<_> = (0..d)
                .map(|k| format!("({}-c{k})^2", point(i, k)))
                .collect();
            format!("assume Jung 1901: {}<={d}/{}", far.join("+"), 2 * d + 2)
        }));
    }
    let mut rows = vec![format!("Model real {}", names.join(","))];
    rows.append(&mut given);
    if family == "diameter" {
        let mut terms = vec![];
        for i in 0..n {
            for j in 0..i {
                let edge: Vec<_> = (0..d)
                    .map(|k| format!("({}-{})^2", point(i, k), point(j, k)))
                    .collect();
                rows.push(format!("{}<=1", edge.join("+")));
                terms.extend(edge);
            }
        }
        rows.push(format!("maximum {}", terms.join("+")));
    } else {
        for i in 0..n {
            let norm: Vec<_> = (0..d).map(|k| format!("{}^2", point(i, k))).collect();
            rows.push(format!("{}=1", norm.join("+")));
        }
        if family == "frame" {
            let mut terms = vec![];
            for i in 0..n {
                for j in 0..n {
                    terms.push(format!("{}^2", dot(i, j, d)));
                }
            }
            rows.push(format!("minimum {}", terms.join("+")));
        } else {
            // Each new unit vector measures one oriented edge.
            let mut edge = d + 1;
            let mut terms = vec![];
            for i in 0..=d {
                for j in 0..i {
                    terms.push(format!("{}-{}", dot(i, edge, d), dot(j, edge, d)));
                    edge += 1;
                }
            }
            rows.push(format!("maximum ({})^2", terms.join("+")));
        }
    }
    rows.join("; ")
}

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    // For diameter, repeat a regular simplex twice. For correlations,
    // align each measuring vector with the edge of a regular simplex.
    // The frame controls have d equal nonzero eigenvalues n/d.
    for (family, n, d, expected, ball) in [
        ("diameter", 4, 1, "4", false),
        ("diameter", 6, 2, "12", false),
        ("diameter", 8, 3, "24", true),
        ("diameter", 10, 4, "40", true),
        ("frame", 3, 3, "3", false),
        ("frame", 5, 3, "25/3", false),
        ("frame", 8, 3, "64/3", false),
        ("edges", 3, 1, "4", false),
        ("edges", 6, 2, "27", false),
        ("edges", 10, 3, "96", false),
    ] {
        let question = problem(n, d, family, ball);
        let result = discover(&question, DEFAULT_BUDGET);
        let c = result
            .certificate
            .ok_or_else(|| format!("missing projection for {question}"))?;
        if c.problem != question
            || !matches!(&c.answer,Answer::Bound { value, .. } if value == expected)
            || c.verify_with_resources(Resources::with_work(result.work))
                .is_err()
        {
            return Err("unverified projection".into());
        }
        cases.push(json!({"problem":question,"family":family,"expected":expected,"certificate":c,"work":result.work}));
    }
    Ok(json!({"answered":cases.len(),"cases":cases}))
}
