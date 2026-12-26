//! Can squares times inequalities certify a best point on a boundary?
use crate::{
    goal::{discover, Answer, BoundProof, Resources, DEFAULT_BUDGET},
    lean, Result,
};
use serde_json::{json, Value};

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    for (problem, expected) in [
        ("Model real u,v; u+2*v>=8; u<=1; minimum u^2+v^2", "53/4"),
        ("Model real x,y; 2*x-y>=6; maximum -(x+1)^2-(y-2)^2", "-20"),
        (
            "Model real x,y,z; x+y=4; y<=1; z>=3; minimum x^2+y^2+(z-x)^2",
            "10",
        ),
        (
            "Model nonnegative u,v,w; u+v+w=5; maximum -(u-5)^2-(v-4)^2-(w+1)^2",
            "-9",
        ),
        ("Model real x,y; 3*x+4*y>=5; minimum x^2+y^2", "1"),
        (
            "Model real x,y; 2*x+y>=4; y>=3; minimum (x+y-2)^2+(y-1)^2",
            "25/4",
        ),
    ] {
        let d = discover(problem, DEFAULT_BUDGET);
        let mut c = d.certificate.ok_or("no bound on a face")?;
        if c.problem != problem
            || !matches!(&c.answer, Answer::Bound { value, .. } if value == expected)
            || c.verify_with_resources(Resources::with_work(d.work))
                .is_err()
            || !lean::verify_goal(&c)?
        {
            return Err(format!("invalid face proof for {problem}"));
        }
        cases.push(json!({"problem":problem,"expected":expected,"certificate":c,"work":d.work}));
        // The best point lies on a face, so some inequality is used. No
        // multiple of one may be negative.
        let Answer::Bound {
            proof: BoundProof::Squares(p),
            ..
        } = &mut c.answer
        else {
            return Err("missing squares".into());
        };
        let face = p.squares.iter_mut().find(|b| !b.rows.is_empty());
        let entry = &mut face.ok_or("no inequality used")?.gram[0][0];
        *entry = format!("-{entry}");
        if c.verify() {
            return Err("accepted a negative inequality multiplier".into());
        }
    }
    Ok(json!({"verified":cases.len(),"cases":cases}))
}
