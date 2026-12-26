//! Where is a quadratic greatest on a simplex: on an edge or inside?
use crate::{
    goal::{discover, Answer, DEFAULT_BUDGET},
    Result,
};
use serde_json::{json, Value};

pub fn study() -> Result<Value> {
    let mut report = super::certified_reductions::check(&[
        (
            "Model nonnegative x,y,z; x+y+z=1; maximum 4*x*y+2*x*z",
            Some("1"),
        ),
        (
            "Model nonnegative a,b,c; 2*a+3*b+5*c=6; minimum 7-6*a*b-5*a*c",
            Some("-2"),
        ),
        (
            "Model nonnegative x,y,z; x+y+z=1; maximum 4*x*y+x+3",
            Some("73/16"),
        ),
        (
            "Model nonnegative a,b,c,d,e; a+b+c+d+e=2; minimum 1-3*(a*b+b*c+c*d+d*e+e*a)",
            Some("-2"),
        ),
        (
            "Model nonnegative a,b,c,d; 12=2*a+3*b+4*c+d; maximum a*b+c*d",
            Some("9"),
        ),
        (
            "Model nonnegative a,b,c,d; a+b+c+d=1; maximum 4*a*b+4*c*d-6*a*c",
            Some("1"),
        ),
        (
            "Model nonnegative a,b,c,d,e,f; 3*a+b+c+d+e+f=5; maximum 3*a*b+b*c+c*d+d*e+e*f+3*f*a",
            Some("25/4"),
        ),
        // A better interior point and an excluded maximizer.
        (
            "Model nonnegative x,y,z; x+y+z=1; maximum x*y+y*z+z*x",
            Some("1/3"),
        ),
        (
            "Model nonnegative x,y,z; x+y+z=1; x<=1/3; maximum 4*x*y+2*x*z",
            Some("8/9"),
        ),
        // Missing sign.
        (
            "Model real x,y,z; x+y+z=1; x>=0; y>=0; maximum 4*x*y+2*x*z",
            None,
        ),
    ])?;
    // Over whole numbers the face candidate does not apply. The only points
    // are the unit vectors, and the general search finds the best of them.
    let problem = "Model natural x,y,z; x+y+z=1; maximum 4*x*y+2*x*z";
    let best = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        .map(|[x, y, z]| 4 * x * y + 2 * x * z)
        .into_iter()
        .max();
    let d = discover(problem, DEFAULT_BUDGET);
    let c = d.certificate.as_ref().ok_or("missing whole maximum")?;
    if c.problem != problem
        || !matches!(&c.answer, Answer::Extremum {value, ..} if Some(value) == best.map(|b| b.to_string()).as_ref())
        || !c.verify()
    {
        return Err("unverified whole maximum".into());
    }
    report["whole"] = json!({"problem":problem,"certificate":c,"work":d.work});
    Ok(report)
}
