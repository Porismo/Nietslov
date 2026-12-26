//! How far apart can points on a sphere be? The controls are arrangements
//! whose chord lengths are known.
use crate::{
    goal::{discover, Answer, DEFAULT_BUDGET},
    Rational, Result,
};
use serde_json::{json, Value};

fn model(n: usize, d: usize, r: usize) -> String {
    let v = |i, j| format!("u{i}v{j}");
    let names = (0..n)
        .flat_map(|i| (0..d).map(move |j| v(i, j)))
        .collect::<Vec<_>>()
        .join(",");
    let sum = |f: &dyn Fn(usize) -> String| (0..d).map(f).collect::<Vec<_>>().join("+");
    let mut p = format!("Model real t,{names}");
    for i in 0..n {
        p += &format!("; {}={r}", sum(&|j| format!("{}^2", v(i, j))));
        for k in 0..i {
            p += &format!("; t<={}", sum(&|j| format!("({}-{})^2", v(i, j), v(k, j))));
        }
    }
    format!("{p}; maximum t")
}

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    let (mut answered, mut open) = (0, 0);
    for d in 2..=6 {
        let r = d + 1;
        // Center the coordinate vectors in the sum-zero hyperplane,
        // then take signed axes as a second independent control.
        let simplex = Rational::new((2 * r * (d + 1)).into(), d.into());
        let mut trials = vec![
            (d + 1, Some(simplex.to_string())),
            (2 * d, Some((2 * r).to_string())),
        ];
        // Chord lengths of a regular hexagon and an icosahedron.
        if d == 2 {
            trials.push((6, Some(r.to_string())));
        }
        if d == 3 {
            trials.push((12, Some(format!("{} + -{}/5*sqrt(5)", 2 * r, 2 * r))));
        }
        for (n, value) in trials {
            let p = model(n, d, r);
            // One strict row. All pairs of a simplex have the least distance,
            // so none can be farther apart and there is no greatest value.
            // Every other arrangement here has a pair that is. The search may
            // miss it, but must not give another value.
            let strict = value.clone().filter(|_| n > d + 1);
            let clipped = p.replacen("t<=", "t<", 1);
            for (p, expected, sure) in [(p, value, true), (clipped, strict, false)] {
                let found = discover(&p, DEFAULT_BUDGET);
                if let Some(c) = &found.certificate {
                    if c.problem != p
                        || !c.verify()
                        || !matches!(&c.answer,Answer::Bound { value, .. } if Some(value) == expected.as_ref())
                    {
                        return Err(format!("invalid distance certificate for {p}"));
                    }
                    answered += 1;
                } else if sure {
                    return Err(format!("missing distance certificate for {p}"));
                } else {
                    open += 1;
                }
                cases.push(
                    json!({"dimension":d,"points":n,"problem":p,"expected":expected,
                    "work":found.work,"reason":found.reason,"certificate":found.certificate}),
                );
            }
        }
    }
    Ok(json!({"answered":answered,"open":open,"cases":cases}))
}
