//! Which certificates can Lean check? Ask for a proof of every worked
//! example. A refusal must say that no export exists or that the table is
//! too large for Lean. The verifier must repeat it with or without Lean.
//! Best values over real unknowns with other kinds of proof must have one.
use crate::{api, execute, Result};
use serde_json::{json, Value};
use std::collections::BTreeMap;

/// What proves the best value, a question and the value.
const BOUNDS: [(&str, &str, &str); 11] = [
    (
        "another point that is as good",
        "Model real a,b,c,d; a^2+b^2=1; c^2+d^2=1; maximum (a*c+b*d)*(a*d-b*c)",
        "1/2",
    ),
    (
        "another scale",
        "Model positive a,b,c; minimum a/(b+c)+b/(a+c)+(9/4)*c/(a+b)",
        "15/8",
    ),
    (
        "sorted unknowns",
        "Model real a,b,c; (a-b)^2<=2; (b-c)^2<=2; (c-a)^2<=2; maximum (a-b)^2+(b-c)^2+(c-a)^2",
        "4",
    ),
    (
        "the sign of a factor",
        "Model real x,y; x>0; x*(y+1)>=1; x<=2; minimum y",
        "-1/2",
    ),
    (
        "a bound for the divisor",
        "Model real x,y; x^2+y^2=1; maximum 1/(x*y-3)",
        "-2/7",
    ),
    (
        "irrational squares",
        "Model real x,y; x^2+4*y^2=1; maximum x*y-2*y+x^2",
        "0 + -1*root([-1879/1280, -13/5, 11/40, 12/5, 1], -379/256, -189/128)",
    ),
    (
        "averages over the best choice",
        "Model real a,b,c,d,e,f,m,n,p; a^2+b^2=1; c^2+d^2=1; e^2+f^2=1; m^2=m; n^2=n; p^2=p; (a-c)^2+(b-d)^2>=7/2*m*n; (a-e)^2+(b-f)^2>=7/2*m*p; (c-e)^2+(d-f)^2>=7/2*n*p; maximum m+2*n+3*p",
        "5",
    ),
    (
        "pieces",
        "Model positive p,q,r; real a,b,c,d,e,f; a^2+b^2=1; c^2+d^2=1; e^2+f^2=1; ((a-c)^2+(b-d)^2)*p^2=1; ((a-e)^2+(b-f)^2)*q^2=1; ((c-e)^2+(d-f)^2)*r^2=1; minimum p+q+r",
        "0 + 1*sqrt(3)",
    ),
    (
        "an inner expression",
        "Model positive a,b,c; minimum (a/(b+c)+b/(c+a)+c/(a+b))^4",
        "81/16",
    ),
    (
        "the widths of a table",
        "Model real a,b,c,d,e,f,p,q,r,s,t,u; minimum (a*p+b*q-2)^2+(a*r+b*s-1)^2+(a*t+b*u)^2+(c*p+d*q-1)^2+(c*r+d*s-2)^2+(c*t+d*u-1)^2+(e*p+f*q)^2+(e*r+f*s-1)^2+(e*t+f*u-2)^2",
        "6 + -4*sqrt(2)",
    ),
    (
        "alike unknowns",
        "Model nonnegative a,b,c,d,e,f,g; a+b+c+d+e+f+g=3; maximum 5+2*a*b*c*d*e*f*g",
        "4122089/823543",
    ),
];

/// Every bound has a Lean source, and after a change of its value it has none.
fn bounds() -> Result<Vec<Value>> {
    let ask = |operation: &str, certificate: &Value| {
        execute(&json!({"operation":operation,"certificate":certificate}))
    };
    let mut out = vec![];
    for (proof, problem, value) in BOUNDS {
        let found = execute(&json!({"operation":"construct","problem":problem}))?;
        let mut certificate = found["certificate"].clone();
        if certificate["answer"]["value"] != value || ask("verify", &certificate)?["valid"] != true
        {
            return Err(format!("{problem} gives {}", found["answer"]));
        }
        ask("lean_source", &certificate).map_err(|e| format!("{problem} gives {e}"))?;
        certificate["answer"]["value"] = json!("7");
        if ask("lean_source", &certificate).is_ok() {
            return Err(format!("{problem} has a Lean source for another value"));
        }
        out.push(json!({"proof":proof,"problem":problem,"value":value}));
    }
    Ok(out)
}

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    let mut refusals = BTreeMap::<String, usize>::new();
    for operation in ["construct", "manifest"] {
        let examples = api::specification(operation)?
            .as_object()
            .ok_or("missing examples")?
            .iter()
            .filter(|(name, _)| name.ends_with("example"));
        for (name, request) in examples {
            let certificate = &execute(request)?["certificate"];
            // Some examples show a search that stops without an answer.
            if certificate.is_null() {
                continue;
            }
            // Allow each check the budget that found the answer.
            let ask = |mut check: Value| {
                check["certificate"] = certificate.clone();
                if let Some(budget) = request.get("budget") {
                    check["budget"] = budget.clone();
                }
                execute(&check)
            };
            if ask(json!({"operation":"verify"}))?["valid"] != true {
                return Err(format!("{operation} {name} does not replay"));
            }
            let refusal = ask(json!({"operation":"lean_source"})).err();
            if let Some(reason) = &refusal {
                let verdict = ask(json!({"operation":"verify","verifier":"lean"}));
                let known = reason.contains("no Lean export") || reason == "Lean table limit";
                if !known || verdict.as_ref() != Err(reason) {
                    return Err(format!(
                        "{operation} {name} gives {reason:?} and then {verdict:?}"
                    ));
                }
                *refusals.entry(reason.clone()).or_default() += 1;
            }
            cases.push(json!({"operation":operation,"example":name,"refusal":refusal}));
        }
    }
    let native = refusals.values().sum::<usize>();
    Ok(
        json!({"certificates":cases.len(),"exported":cases.len()-native,
        "native_only":native,"refusals":refusals,"cases":cases,"bounds":bounds()?}),
    )
}
