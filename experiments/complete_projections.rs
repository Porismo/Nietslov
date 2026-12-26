//! Does a published statement about an equation, given as an assumption,
//! let the general search prove a best value?
use crate::{
    goal::{discover, Answer, Assumption, Certificate, Resources, DEFAULT_BUDGET},
    Result,
};
use serde_json::{json, Value};

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    for k in 3u64..=14 {
        let (a, b) = (k.pow(3), (k + 2).pow(3));
        let m = k * (k + 1);
        // Each statement is the published result about the equation, never
        // the answer. The second family has the positive pairs x = 1 and
        // 2k+1. The third is Dujella's quadruple after division by k. In
        // the last two x = 1 is the only positive solution.
        let controls = [
            (
                format!("Model natural x,y; (x^3-{a})*(x^3-{b})=0; y=x^2+2; maximum 3*y-x"),
                None,
                3 * ((k + 2).pow(2) + 2) - (k + 2),
            ),
            (
                format!("Model natural y,x; {}*x^4={m}*y^2+1; maximum y-x", m + 1),
                Some(("Akhtari 2009, Theorem 1.1", format!("x<={}", 2 * k + 1))),
                (2 * k + 1).pow(2) + 2 - (2 * k + 1),
            ),
            (
                format!(
                    "Model natural d,s,u,v; s^2=1+{}*d; {}*d+1=u^2; {m}*d+1=v^2; maximum d+s",
                    4 * k * k,
                    k * (k - 1)
                ),
                Some((
                    "Dujella 1997, Theorem 1",
                    format!("d*({k}*d-{})=0", 16 * k.pow(3) - 4 * k),
                )),
                24 * k * k - 5,
            ),
            (
                format!("Model natural x,y; {}*x^4-y^2=1; maximum x+y", k * k + 1),
                Some(("Togbé and Yuan 2011, Lemmas 2.1–2.3", "x<=1".into())),
                k + 1,
            ),
            (
                format!(
                    "Model natural x,y; {}*x^4-{}*y^2=2; maximum x+y",
                    2 * k + 3,
                    2 * k + 1
                ),
                Some(("Togbé and Yuan 2011, Lemmas 2.1–2.3", "x<=1".into())),
                2,
            ),
        ];
        for (plain, assumption, expected) in controls {
            let problem = match &assumption {
                Some((name, statement)) => {
                    let (head, goal) = plain.rsplit_once(';').ok_or("no goal")?;
                    format!("{head}; assume {name}: {statement};{goal}")
                }
                None => plain.clone(),
            };
            let result = discover(&problem, DEFAULT_BUDGET);
            let c = result.certificate.as_ref().ok_or("missing best value")?;
            let listed: Vec<_> = assumption
                .iter()
                .map(|(name, statement)| Assumption {
                    name: name.to_string(),
                    statement: statement.clone(),
                })
                .collect();
            if c.problem != problem
                || c.assumptions != listed
                || !matches!(&c.answer, Answer::Extremum {value, ..} if value == &expected.to_string())
                || !c.verify_with_resources(Resources::with_work(result.work))?
                || c.verify_with_resources(Resources::with_work(0))
                    .unwrap_or(false)
            {
                return Err("unverified best value".into());
            }
            // The replay demands the same list of assumptions.
            if !listed.is_empty() && (altered(c, vec![]) || altered(c, renamed(&listed))) {
                return Err("an altered list of assumptions verified".into());
            }
            let short = discover(&problem, result.work - 1);
            if short.certificate.is_some() {
                return Err("incomplete search certified a best value".into());
            }
            // Without the statement the search has no bound to stop at.
            let alone = discover(&plain, DEFAULT_BUDGET);
            if !listed.is_empty() && alone.certificate.is_some() {
                return Err("the statement was not needed".into());
            }
            cases.push(json!({"problem":problem,"expected":expected,"certificate":c,"work":result.work,"interrupted":short.reason,"without":alone.reason}));
        }
    }
    Ok(json!({"answered":cases.len(),"cases":cases}))
}

fn renamed(list: &[Assumption]) -> Vec<Assumption> {
    let mut list = list.to_vec();
    list[0].name.push('*');
    list
}

fn altered(c: &Certificate, assumptions: Vec<Assumption>) -> bool {
    let mut c = c.clone();
    c.assumptions = assumptions;
    c.verify()
}
