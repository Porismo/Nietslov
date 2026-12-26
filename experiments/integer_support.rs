//! Bounds in an intermediate coordinate and exclusions of positive supports,
//! with the published statements about the equations as assumptions.
use crate::{
    goal::{discover, Answer, Assumption, Certificate, DEFAULT_BUDGET},
    Result,
};
use serde_json::{json, Value};

const WATSON: &str = "Watson 1918";
const FERMAT: &str = "Fermat descent, Conrad Theorem 3.1";

pub fn study() -> Result<Value> {
    let mut cases = Vec::new();
    for k in 2u64..=13 {
        let mut controls = vec![];
        for h in 1u64..=3 {
            // Bounded scan for comparison only. The sum of the first t
            // squares is a square only for t = 0, 1 or 24.
            let expected = (0..=48)
                .filter_map(|x| {
                    let t = h * x;
                    let square = k * k * t * (t + 1) * (2 * t + 1) / 6;
                    let y = square.isqrt();
                    (y * y == square).then_some(x + y)
                })
                .max()
                .unwrap();
            let t = if h == 1 { "x".into() } else { format!("{h}*x") };
            controls.push((
                format!(
                    "Model natural x,y; {}*({h}*x)*({h}*x+1)*({}*x+1)=6*y^2; maximum x+y",
                    k * k,
                    2 * h
                ),
                Some((WATSON, format!("{t}<=24"))),
                expected,
            ));
        }
        // The last two controls follow directly from the zero product.
        // In the first two, Fermat's descent excludes simultaneous
        // positivity. The boundary assignments attain the constants.
        controls.extend([
            (
                format!(
                    "Model natural a,b,c; a>=1; a^4+{}*b^4=c^2; maximum {k}*b+2",
                    k.pow(4)
                ),
                Some((FERMAT, "a*b=0".into())),
                2,
            ),
            (
                format!("Model natural a,b,c; a^4+b^4=c^2; minimum 7-{k}*a*b"),
                Some((FERMAT, "a*b=0".into())),
                7,
            ),
            (
                format!("Model natural a,b,c; a*b+c^2=0; maximum {k}*a*b+3*c"),
                None,
                0,
            ),
            (
                format!("Model natural a,b,c; a*b=0; maximum {k}+a*b*c"),
                None,
                k,
            ),
        ]);
        for (plain, assumption, expected) in controls {
            let problem = match &assumption {
                Some((name, statement)) => {
                    let (head, goal) = plain.rsplit_once(';').ok_or("no goal")?;
                    format!("{head}; assume {name}: {statement};{goal}")
                }
                None => plain.clone(),
            };
            let r = discover(&problem, DEFAULT_BUDGET);
            let c = r.certificate.as_ref().ok_or("integer optimum missing")?;
            let listed: Vec<_> = assumption
                .iter()
                .map(|(name, statement)| Assumption {
                    name: name.to_string(),
                    statement: statement.clone(),
                })
                .collect();
            if !matches!(&c.answer,Answer::Extremum{value,..} if value==&expected.to_string())
                || c.problem != problem
                || c.assumptions != listed
                || !c.verify()
                || discover(&problem, r.work - 1).certificate.is_some()
            {
                return Err("unverified integer optimum".into());
            }
            // The replay demands the same list, and the search alone has
            // no bound to stop at.
            let alone = discover(&plain, DEFAULT_BUDGET);
            if !listed.is_empty() && (unlisted(c) || alone.certificate.is_some()) {
                return Err("the statement was not needed".into());
            }
            cases.push(json!({"problem":problem,"expected":expected,"certificate":c,"work":r.work,"without":alone.reason}));
        }
    }
    Ok(json!({"answered":cases.len(),"cases":cases}))
}

fn unlisted(c: &Certificate) -> bool {
    let mut c = c.clone();
    c.assumptions.clear();
    c.verify()
}
