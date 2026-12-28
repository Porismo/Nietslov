//! Whether a proof can be exported is a property of the certificate.
//! The answer cannot depend on the Lean installed on this machine.
use nietslov::{execute, lean};
use serde_json::{json, Value};
use std::{
    io::Write,
    process::{Command, Stdio},
};

#[path = "common/worked.rs"]
mod worked;

fn solved(request: &Value) -> Value {
    let found = execute(request).unwrap();
    assert_eq!(found["status"], "found", "{request}");
    found["certificate"].clone()
}

// Ask for a Lean check on a machine that has no Lean.
fn refusal(certificate: &Value) -> String {
    let request = json!({"operation":"verify","verifier":"lean","certificate":certificate});
    let mut child = Command::new(env!("CARGO_BIN_EXE_nietslov"))
        .arg("agent")
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(request.to_string().as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    let reply: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(reply["ok"], false, "{reply}");
    reply["error"].as_str().unwrap().into()
}

#[test]
fn a_bound_on_averages_says_it_has_no_export() {
    let request = json!({"operation":"manifest","budget":1000000,"manifest":{"version":1,
        "given":{"J":"1..13"},"unknowns":{"w":{"type":"vectors","count":13,"dimension":12}},
        "constraints":[{"forall":{"a":"J"},"require":"norm2(w(a))=3"},
            {"forall":{"a":"J","b":"J"},"where":"b>a","require":"distance2(w(a),w(b))>0"}],
        "goal":{"minimum":"sum(a in J,b in J where b>a: 1/distance2(w(a),w(b)))"}}});
    let c = solved(&request);
    assert_eq!(c["proof"]["answer"]["value"], "12");
    let native = json!({"operation":"verify","certificate":c,"budget":1000000});
    assert_eq!(execute(&native).unwrap()["valid"], true);
    let expected = "a question about points as a whole has no Lean export";
    let source = json!({"operation":"lean_source","certificate":c});
    assert_eq!(execute(&source).unwrap_err(), expected);
    assert_eq!(refusal(&c), expected);
}

/// The places of all leaves below this one.
fn leaves(v: &Value, at: String, all: &mut Vec<String>) {
    match v {
        Value::Array(l) => (0..l.len()).for_each(|i| leaves(&l[i], format!("{at}/{i}"), all)),
        Value::Object(m) => m
            .iter()
            .for_each(|(k, v)| leaves(v, format!("{at}/{k}"), all)),
        _ => all.push(at),
    }
}

// A proof becomes data for Lean. None that was altered may get that far.
#[test]
fn an_altered_proof_is_refused_before_lean() {
    for q in [
        "Model real a,b,c,d; a^2+b^2=1; c^2+d^2=1; maximum (a*c+b*d)*(a*d-b*c)",
        "Model positive a,b,c,p,q,r; p*(b+c)=a; q*(c+a)=b; r*(a+b)=c; minimum p+q+r",
        "Model real a,b,c; (a-b)^2<=1; (b-c)^2<=1; (a-c)^2<=1; maximum (a-b)^2+(b-c)^2+(a-c)^2",
        "Model real x,y,z; x>0; x*(y-z)>=1; z>=0; x<=1; minimum y",
        "Model real x,y; x^2+y^2=1; maximum x*y+x",
        "Model real a,b; a>b; b>1; minimum a+1/((a-b)*(b-1))",
        "Model real a,b,c,d,e,f,g,h; a^2+b^2=1; c^2+d^2=1; e^2+f^2=1; g^2+h^2=1; minimum \
            (a*c+b*d)^2+(a*e+b*f)^2+(a*g+b*h)^2+(c*e+d*f)^2+(c*g+d*h)^2+(e*g+f*h)^2",
        "Model real a,b,c,d,e,f,m,n,p; a^2+b^2=1; c^2+d^2=1; e^2+f^2=1; m^2=m; n^2=n; p^2=p; \
            m*n*(a*c+b*d+3/4)<=0; m*p*(a*e+b*f+3/4)<=0; n*p*(c*e+d*f+3/4)<=0; maximum m+2*n+3*p",
        "Model positive a,b,c,d,e,p,q,r,s,t; 2*a=(b+c+d+e)*p; 2*b=(a+c+d+e)*q; 2*c=(a+b+d+e)*r; \
            2*d=(a+b+c+e)*s; 2*e=(a+b+c+d)*t; minimum p+q+r+s+t",
    ] {
        let c = solved(&json!({"operation":"construct","problem":q}));
        let proof = "/answer/proof";
        let mut all = vec![];
        leaves(c.pointer(proof).unwrap(), proof.into(), &mut all);
        let mut refused = 0;
        for at in &all {
            let mut bad = c.clone();
            let leaf = bad.pointer_mut(at).unwrap();
            *leaf = match leaf.as_i64() {
                Some(n) => json!(n + 1),
                None => json!(format!("{}1", leaf.as_str().unwrap())),
            };
            let native = execute(&json!({"operation":"verify","certificate":bad}));
            let holds = native.is_ok_and(|r| r["valid"] == true);
            let source = execute(&json!({"operation":"lean_source","certificate":bad}));
            assert_eq!(source.is_ok(), holds, "{q} {at}");
            refused += usize::from(!holds);
        }
        assert!(2 * refused > all.len(), "{q}: {refused} of {}", all.len());
    }
}

#[test]
fn a_missing_lean_is_reported_only_where_lean_could_help() {
    let c = solved(&json!({"operation":"construct",
        "problem":"Model integer x,y; x^2+y^2=20001; impossible"}));
    assert_eq!(refusal(&c), "Lean table limit");
    // The proof of this one is a plain identity.
    let c = solved(&worked::request("products-with-a-given-sum"));
    assert!(refusal(&c).contains(lean::TOOLCHAIN.trim()));
    // Native replay never stands in for the pinned Lean.
    let mut c =
        solved(&json!({"operation":"construct","problem":"Determine (r+s)^2 given r+s=13"}));
    assert!(refusal(&c).contains(lean::TOOLCHAIN.trim()));
    c["answer"]["value"] = json!("170");
    assert_eq!(refusal(&c), "answer does not follow");
}

#[test]
fn a_refusal_does_not_wait_for_a_replay() {
    let names: Vec<_> = (1..=24i64).map(|i| (i.pow(5), format!("x{i}"))).collect();
    let half = names.iter().map(|(p, _)| p).sum::<i64>() / 2;
    let sum: Vec<_> = names.iter().map(|(p, x)| format!("{p}*{x}")).collect();
    let names: Vec<_> = names.into_iter().map(|(_, x)| x).collect();
    let split = json!({"operation":"construct","problem":format!(
        "Space {} in 0..1; where {}={half}; count", names.join(","), sum.join("+"))});
    for (request, reason) in [
        (
            worked::request("markov-triples"),
            "several long ranges have no Lean export",
        ),
        (
            worked::request("largest-determinant-of-bits"),
            "factored search has no Lean export",
        ),
        (split, "Lean table limit"),
        // This table has a proof, so its replay comes first.
        (worked::request("trees-on-five-points"), "budget exhausted"),
    ] {
        let c = solved(&request);
        // One unit of work is too little to replay any of these answers.
        let mut request = json!({"operation":"verify","certificate":c,"budget":1});
        assert_eq!(execute(&request).unwrap_err(), "budget exhausted");
        request["operation"] = json!("lean_source");
        assert_eq!(execute(&request).unwrap_err(), reason);
    }
}
