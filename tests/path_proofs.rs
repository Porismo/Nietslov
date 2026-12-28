//! Lean proofs for joined points and loops. A table keeps which points the
//! chosen pairs join, and a point leaves once no open pair touches it.
use nietslov::{execute, lean};
use serde_json::{json, Value};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn space(problem: &str) -> Value {
    json!({"operation":"construct","problem":problem})
}

fn solved(request: &Value) -> Value {
    let found = execute(request).unwrap();
    assert_eq!(found["status"], "found", "{request}: {}", found["reason"]);
    found["certificate"].clone()
}

fn source(certificate: &Value) -> Result<String, String> {
    let reply = execute(&json!({"operation":"lean_source","certificate":certificate}))?;
    Ok(reply.as_str().unwrap().into())
}

// The answer sits deeper in the certificate of a manifest.
fn answer(certificate: &mut Value) -> &mut Value {
    match certificate.get("proof").is_some() {
        true => &mut certificate["proof"]["answer"],
        false => &mut certificate["answer"],
    }
}

/// Networks whose lines are kept or given a direction at random or by choice.
fn questions() -> Vec<(Value, &'static str)> {
    let network = |points: Value, unknowns: Value, constraints: Value, goal: Value| {
        solved(
            &json!({"operation":"manifest","manifest":{"version":1,"given":{"P":points},
            "unknowns":unknowns,"constraints":constraints,"goal":goal}}),
        )
    };
    let kept = json!({"x":{"type":"function","from":"subsets(P,2)","to":"0..1"}});
    let trees = json!([
        "loop_free((i in P, j in P where i<j: i-j if x(i,j)=1))",
        "joined(P, (i in P, j in P where i<j: i-j if x(i,j)=1))"
    ]);
    let joined = json!([trees[1]]);
    let few = json!([trees[1], "sum(i in P, j in P where i<j: x(i,j))=2"]);
    let length =
        json!({"minimizer":"sum(i in P, j in P where i<j: x(i,j)*(1+mod(7*i+3*j+i*j,11)))"});
    vec![
        (
            network(json!("1..5"), kept.clone(), trees, json!({"count":"x"})),
            "output.length = 125",
        ),
        (
            network(json!([3, 40, 900, 7]), kept.clone(), joined, length.clone()),
            "gives ",
        ),
        (
            solved(&space(
                "Space a,b,c,d,e in 0..1; where loop_free(1->2 if a=1,2->1 if a=0,2->3 if b=1,\
                 3->2 if b=0,3->4 if c=1,4->3 if c=0,4->1 if d=1,1->4 if d=0,1->3 if e=1,3->1 if e=0); count",
            )),
            "output.length = 18",
        ),
        (
            solved(&space(
                "Space a,b,c in 0..2; d in 0..3; probability joined([1,4],1->2 if a>0,2->3 if b!=c,\
                 3->4 if c<2&d=3|b=0,2->4,4->1 if d<=1,3->1)",
            )),
            "Given.output ≠ [] ∧ (output.length : Rat) / Given.output.length = ",
        ),
        (network(json!("1..4"), kept, few, length), "output = []"),
    ]
}

#[test]
fn the_proof_states_the_original_question() {
    let c = solved(&space(
        "Space a,b in 0..2; c in 0..1; where joined([1,3],1-2 if a>=b,2-3 if b!=1&c=1|a=2,1-3 if c=0) \
         & loop_free(100->7 if a=1,7->50 if b=1|c=1,50->100 if a<=b); sum a*b+c",
    ));
    let source = source(&c).unwrap();
    for part in [
        "  only (Joined false [1, 3] (chosen [(1, 2, v1 ≤ v0), (2, 3, v1 ≠ 1 && v2 = 1 || v0 = 2), (1, 3, v2 = 0)])) <|\n",
        "  -- The points 0, 1, … are [100, 7, 50].\n  \
           only (LoopFree true (chosen [(0, 1, v0 = 1), (1, 2, v1 = 1 || v2 = 1), (2, 0, v0 ≤ v1)])) <|\n",
        "  [v0 * v1 + v2]\n",
        "inductive Way",
    ] {
        assert!(source.contains(part), "{part}{source}");
    }
}

#[test]
fn every_kind_of_answer_has_its_own_claim() {
    for (mut c, claim) in questions() {
        let theorem = source(&c).unwrap();
        let theorem = theorem.split("theorem certified : ").nth(1).unwrap();
        assert!(theorem.starts_with(claim), "{claim}: {theorem}");
        // The exporter fills the table itself and rejects any other answer.
        let right = answer(&mut c).clone();
        for field in ["count", "value"] {
            if right[field].is_string() {
                answer(&mut c)[field] = json!("3");
                assert!(source(&c).is_err(), "{claim}");
            }
        }
        *answer(&mut c) = json!({"kind":"value","value":"1/7"});
        assert!(source(&c).is_err(), "{claim}");
    }
}

#[test]
fn the_steps_give_the_answers_of_the_search() {
    // A fixed linear congruential sequence picks the questions.
    let mut state = 11u64;
    let mut pick = |n: u64| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        (state >> 33) % n
    };
    let names = ["a", "b", "c", "d", "e"];
    for _ in 0..150 {
        let (line, kinds) = (["-", "->"][pick(2) as usize], pick(3));
        let mut pairs = |n: u64| {
            let mut test = || {
                let (name, other) = (names[pick(5) as usize], names[pick(5) as usize]);
                let op = ["=", "!=", "<", "<=", ">", ">="][pick(6) as usize];
                match pick(4) {
                    0 => format!("{name}{op}{other}"),
                    _ => format!("{name}{op}{}", pick(3)),
                }
            };
            let first = [test(), test(), test()];
            let when = match pick(6) {
                0 => String::new(),
                1 => format!(" if {}&{}", first[0], first[1]),
                2 => format!(" if {}|{}&{}", first[0], first[1], first[2]),
                _ => format!(" if {}", first[0]),
            };
            let from = pick(n);
            let to = (from + 1 + pick(n - 1)) % n;
            format!("{from}{line}{to}{when}")
        };
        let mut wheres = vec![];
        if kinds != 1 {
            let pairs = (0..7).map(|_| pairs(5)).collect::<Vec<_>>().join(",");
            wheres.push(format!("joined([0,3,1],{pairs})"));
        }
        if kinds != 0 {
            let pairs = (0..5).map(|_| pairs(5)).collect::<Vec<_>>().join(",");
            wheres.push(format!("loop_free({pairs})"));
        }
        let goal = ["count", "sum a*b-c", "maximum a+2*b-d*e", "expectation c+d"];
        let question = format!(
            "Space a,b,c,d,e in 0..2; where {}; {}",
            wheres.join(" & "),
            goal[pick(4) as usize]
        );
        let found = execute(&space(&question)).unwrap();
        // The export fails unless its own table gives this answer.
        if !found["certificate"].is_null() {
            source(&found["certificate"]).unwrap_or_else(|e| panic!("{question}: {e}"));
        }
    }
}

fn accepts(source: &str) -> bool {
    let mut child = Command::new("lean")
        .env("ELAN_TOOLCHAIN", lean::TOOLCHAIN.trim())
        .args(["-DwarningAsError=true", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    let sent = child.stdin.take().unwrap().write_all(source.as_bytes());
    let status = child.wait().unwrap();
    sent.is_ok() && status.success()
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_accepts_every_kind_and_rejects_an_altered_condition() {
    for (c, claim) in questions() {
        let request = json!({"operation":"verify","verifier":"lean","certificate":c});
        assert_eq!(execute(&request).unwrap()["valid"], true, "{claim}");
    }
    let c = solved(&space(
        "Space a,b,c in 0..1; where joined([1,3],1-2 if a=1,2-3 if b=1,1-3 if c=1) \
         & loop_free(1-2 if a=1,2-3 if b=1,1-3 if c=1); count",
    ));
    let source = source(&c).unwrap();
    assert!(accepts(&source));
    for (part, change) in [
        // The claim and the question as a reader sees it. Lean takes long
        // to refuse a wrong step, so none is altered here.
        ("output.length = 4", "output.length = 5"),
        ("Joined false [1, 3]", "Joined false [1, 2, 3]"),
        (
            "LoopFree false (chosen [(1, 2, v0 = 1)",
            "LoopFree false (chosen [(1, 1, v0 = 1)",
        ),
    ] {
        assert!(source.contains(part), "{part}: {source}");
        assert!(!accepts(&source.replace(part, change)), "{change}");
    }
}
