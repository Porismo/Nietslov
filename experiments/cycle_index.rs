//! Compare action on colorings with literal orbits of full assignments.
//! Swap axes, flip either input and permute the colors independently.
use crate::{
    goal::{Answer, Resources},
    manifest::Manifest,
    Result,
};
use serde_json::{json, Value};
use std::collections::BTreeSet;

fn literal(axes: bool, flips: bool, values: bool) -> usize {
    let mut reps = BTreeSet::new();
    for id in 0..81 {
        let f = (0..4).map(|p| id / 3usize.pow(p) % 3).collect::<Vec<_>>();
        let mut best = id;
        for transpose in 0..=usize::from(axes) {
            for mask in 0..if flips { 4 } else { 1 } {
                // The affine permutations of three residues exhaust S3.
                for scale in 1..=if values { 2 } else { 1 } {
                    for shift in 0..if values { 3 } else { 1 } {
                        let mut image = 0;
                        for i in (0..4).rev() {
                            let j = if transpose == 1 {
                                (i % 2) * 2 + i / 2
                            } else {
                                i
                            };
                            image = image * 3 + (scale * f[j ^ mask] + shift) % 3;
                        }
                        best = best.min(image);
                    }
                }
            }
        }
        reps.insert(best);
    }
    reps.len()
}

pub fn study() -> Result<Value> {
    let mut cases = Vec::new();
    let limits = Resources::default();
    // The two inputs change places, each is renamed, the colors are renamed.
    let changes = [
        vec![json!({"map":{"f(i,j)":"f(j,i)"}})],
        vec![
            json!({"permute":{"p":"0..1"},"map":{"f(i,j)":"f(p(i),j)"}}),
            json!({"permute":{"p":"0..1"},"map":{"f(i,j)":"f(i,p(j))"}}),
        ],
        vec![json!({"permute":{"p":"0..2"},"map":{"f(i,j)":"p(f(i,j))"}})],
    ];
    for bits in 0..8 {
        let alike = (changes.iter().enumerate())
            .filter(|(i, _)| bits & (1 << i) != 0)
            .flat_map(|(_, c)| c.clone())
            .collect::<Vec<_>>();
        let decl = Manifest::from_value(&json!({"version":1,
            "unknowns":{"f":{"type":"function","from":["0..1","0..1"],"to":"0..2"}},
            "alike":alike,"goal":{"count":"f"}}))?;
        let expected = literal(bits & 1 != 0, bits & 2 != 0, bits & 4 != 0);
        let result = decl.discover_with_resources(limits)?;
        let cert = result.certificate().ok_or("missing count")?;
        if !matches!(&cert.proof.answer,Answer::Count{count} if count==&expected.to_string())
            || !cert.verify_against(&decl, Some(limits))?
        {
            return Err("direct enumeration disagrees".into());
        }
        // Without changes the answer is a product and takes no work.
        if result.result.work == 0 {
            cases.push(json!({"literal":expected,"proof":cert,"work":0}));
            continue;
        }
        let short = Resources::with_work(result.result.work - 1);
        let mut legacy = cert.clone();
        legacy.proof.finite = None;
        if decl.discover_with_resources(short)?.certificate().is_some()
            || cert
                .verify_against(&decl, Some(Resources::with_work(0)))
                .is_ok()
            || legacy.verify_against(&decl, Some(short)).is_ok()
        {
            return Err("work exhaustion did not stop".into());
        }
        cases.push(json!({"literal":expected,"proof":cert,"work":result.result.work}));
    }
    Ok(json!({"cases":cases}))
}
