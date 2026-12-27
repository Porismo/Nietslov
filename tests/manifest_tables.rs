//! Tables given by rules. Direct counts in this file check the answers.
use nietslov::{
    execute,
    goal::{Answer, Resources},
    library::Library,
    manifest::Manifest,
};
use serde_json::{json, Value};

fn read(mut body: Value) -> Manifest {
    body["version"] = json!(1);
    Manifest::from_value(&body).unwrap()
}
fn value(answer: &Answer) -> String {
    match answer {
        Answer::Value { value } => value.clone(),
        Answer::Count { count } => count.clone(),
        other => panic!("{other:?}"),
    }
}
/// Ask, replay within exactly the used work, and refuse any change.
fn ask(body: Value) -> String {
    let m = read(body);
    let found = m.discover(20_000_000).unwrap();
    let proof = found
        .certificate()
        .unwrap_or_else(|| panic!("{m:?} {:?}", found.result.reason));
    let used = Resources::with_work(found.result.work);
    let short = Resources::with_work(used.work - 1);
    assert!(proof.verify_against(&m, Some(used)).unwrap());
    assert!(proof.verify_against(&m, Some(short)).is_err());
    let stopped = m.discover_with_resources(short).unwrap();
    assert!(stopped.certificate().is_none());
    assert!(stopped.result.work <= short.work);
    let mut changed = proof.clone();
    changed.proof.answer = Answer::Value { value: "-7".into() };
    assert!(!changed.verify_against(&m, None).unwrap());
    value(&proof.proof.answer)
}
fn fails(tables: Value, goal: &str) -> String {
    read(json!({"tables":tables,"goal":{"evaluate":goal}}))
        .compile()
        .unwrap_err()
}
fn strip() -> Value {
    json!({"T":{"indices":["n"],"rules":[{"where":"n<0","value":0},{"where":"n=0","value":1},{"value":"T(n-1)+T(n-3)"}]}})
}
fn tilings(n: i64) -> u64 {
    match n {
        ..0 => 0,
        0 => 1,
        _ => tilings(n - 1) + tilings(n - 3),
    }
}

#[test]
fn answers_agree_with_direct_counts() {
    for n in 0..=15 {
        let goal = json!({"evaluate":format!("T({n})")});
        let found = ask(json!({"tables":strip(),"goal":goal}));
        assert_eq!(found, tilings(n).to_string());
    }
    // Ways to write n as a sum of parts of at most k.
    fn parts(n: i64, k: i64) -> u64 {
        match (n, k) {
            (0, _) => 1,
            (..0, _) | (_, 0) => 0,
            _ => parts(n - k, k) + parts(n, k - 1),
        }
    }
    let table = json!({"P":{"indices":["n","k"],"rules":[{"where":"n=0","value":1},
        {"where":"n<0|k=0","value":0},{"value":"P(n-k,k)+P(n,k-1)"}]}});
    for (n, k) in [(1, 1), (7, 3), (12, 12), (20, 5)] {
        let goal = json!({"evaluate":format!("P({n},{k})")});
        let found = ask(json!({"tables":table,"goal":goal}));
        assert_eq!(found, parts(n, k).to_string());
    }
    // Two tables, a remainder, a filter and a divisor.
    let table = json!({"phi":{"indices":["n"],"rules":[{"value":"sum(k in 1..n where gcd(k,n)=1: 1)"}]},
        "back":{"indices":["n"],"rules":[{"value":"sum(d in 1..n where n%d=0: phi(d))/n"}]}});
    for n in [1, 12, 30] {
        let goal = json!({"evaluate":format!("back({n})")});
        assert_eq!(ask(json!({"tables":table,"goal":goal})), "1");
    }
    let table =
        json!({"H":{"indices":["n"],"rules":[{"where":"n=0","value":0},{"value":"H(n-1)+1/n"}]}});
    assert_eq!(
        ask(json!({"tables":table,"goal":{"evaluate":"H(10)-7381/2520"}})),
        "0"
    );
}

#[test]
fn entries_stand_wherever_a_number_does() {
    let t = strip();
    // T(4)=3, T(5)=4, T(7)=9
    for (body, answer) in [
        (
            json!({"unknowns":{"x":"0..50"},"constraints":["x>T(7)"],"goal":{"minimum":"x"}}),
            "10",
        ),
        (
            json!({"unknowns":{"x":"0..T(7)"},"goal":{"count":"x"}}),
            "10",
        ),
        (
            json!({"unknowns":{"x":"1..12"},"goal":{"probability":"x<=T(4)"}}),
            "1/4",
        ),
        (
            json!({"given":{"I":"1..T(4)"},"unknowns":{"f":{"type":"function","from":"I","to":"0..1"}},"goal":{"count":"f"}}),
            "8",
        ),
        (
            json!({"unknowns":{"x":{"type":"function","from":"1..6","to":"0..1"}},
            "constraints":[{"forall":{"i":"1..6"},"where":"T(i)>2","require":"x(i)=0"}],"goal":{"count":"x"}}),
            "8",
        ),
        (
            json!({"unknowns":{"x":{"type":"function","from":"1..3","to":"0..2"}},
            "definitions":{"c":{"indices":{"j":"1..3"},"value":"T(j+2)*x(j)"}},"goal":{"maximum":"sum(j in 1..3: c(j))"}}),
            "18",
        ),
        (
            json!({"goal":{"evaluate":"sum(k in 1..T(5): k*T(k))"}}),
            "21",
        ),
        (
            json!({"unknowns":{"x":"0..9"},"goal":{"maximum":"T(x)-x"}}),
            "10",
        ),
    ] {
        let mut body = body;
        body["tables"] = t.clone();
        assert_eq!(ask(body.clone()), answer, "{body}");
    }
    // An unknown without a finite domain has no place in a table.
    let open = read(json!({"tables":t,"unknowns":{"x":"natural"},"goal":{"maximum":"T(x)"}}));
    assert!(open.compile().unwrap_err().contains("index"));
}

#[test]
fn renaming_reordering_and_true_conditions_change_nothing() {
    let plain = json!({"tables":strip(),"goal":{"evaluate":"T(12)"}});
    let renamed = json!({"tables":{"ways":{"indices":["left"],"rules":[
        {"where":"left<0&left!=0","value":"0*left"},{"where":"left=0|left=0","value":"3-2"},
        {"value":"ways(left-3)+ways(left-1)"}]}},"goal":{"evaluate":"ways(3*4)"}});
    let split = json!({"tables":{"A":{"indices":["n"],"rules":[{"where":"n<0","value":0},{"where":"n=0","value":1},{"value":"B(n)"}]},
        "B":{"indices":["n"],"rules":[{"value":"sum(p in 1..3 where p!=2: A(n-p))"}]}},"goal":{"evaluate":"A(12)"}});
    let answers = [plain, renamed, split].map(ask);
    assert_eq!(answers, [(); 3].map(|()| tilings(12).to_string()));
}

#[test]
fn nothing_missing_or_undefined_counts_as_zero() {
    let rules = |r: Value| json!({"F":{"indices":["n"],"rules":r}});
    let part = rules(json!([{"where":"n>0","value":"n"}]));
    for (tables, goal, text) in [
        (part.clone(), "F(0)", "no rule"),
        (part.clone(), "0*F(0)", "no rule"),
        (part.clone(), "F(2)*0*(1/0)", "division by zero"),
        (part.clone(), "(F(3)-3)*(1/(F(3)-3))", "division by zero"),
        (part.clone(), "(F(3)-3)/(F(3)-3)", "division by zero"),
        (part.clone(), "F(1/2)", "whole number"),
        (part.clone(), "F(1,2)", "takes 1"),
        (part.clone(), "G(1)", "G"),
        (
            rules(json!([{"value":"F(n)"}])),
            "F(1)",
            "circular rule, F(1) needs F(1)",
        ),
        (
            rules(json!([{"where":"n%2=0","value":"F(n+1)"},{"value":"F(n-1)"}])),
            "F(4)",
            "circular rule, F(4) needs F(5) needs F(4)",
        ),
        (
            rules(json!([{"value":"min(k in 1..n: k)"}])),
            "F(0)",
            "F(0)",
        ),
        (rules(json!([{"value":"factorial(n)"}])), "F(-1)", "F(-1)"),
        (rules(json!([{"value":"n%0"}])), "F(1)", "F(1)"),
        (rules(json!([{"where":"n","value":1}])), "F(1)", "condition"),
        (rules(json!([{"value":"n>1"}])), "F(1)", "number"),
        (
            rules(json!([{"value":"sum(n in 1..2: n)"}])),
            "F(1)",
            "shadow",
        ),
        (rules(json!([{"value":"m+1"}])), "F(1)", "unknown name m"),
        (rules(json!([{"value":"n+"}])), "F(1)", "at the end"),
        (rules(json!([{"value":"2^3^n"}])), "F(1)", "parentheses"),
        (rules(json!([])), "F(1)", "rule"),
    ] {
        let e = fails(tables, goal);
        assert!(e.contains(text), "{goal}: {e}");
    }
    let shadow = json!({"version":1,"given":{"F":3},"tables":part,"goal":{"evaluate":"F(1)"}});
    assert!(Manifest::from_value(&shadow).unwrap().compile().is_err());
}

#[test]
fn hostile_rules_stop_at_the_limits() {
    let one = |value: &str, goal: &str| {
        read(
            json!({"tables":{"F":{"indices":["n"],"rules":[{"where":"n=0","value":1},{"value":value}]}},"goal":{"evaluate":goal}}),
        )
    };
    let limits = |work, table_bytes| Resources {
        work,
        table_bytes,
        ..Resources::default()
    };
    for m in [
        one("F(n+1)", "F(1)"),
        one("sum(a in 1..999999999999: F(0))", "F(1)"),
        one("F(n-1)+F(n-1)*3^999", "F(99999999)"),
        one("sum(a in 0..n-1: F(a)*F(n-1-a))", "F(9999)"),
    ] {
        for work in [0, 200_000] {
            let found = m.discover_with_resources(limits(work, 1 << 30)).unwrap();
            assert!(found.certificate().is_none());
            assert_eq!(found.result.reason.as_deref(), Some("budget exhausted"));
        }
    }
    // Entries that are kept fill the memory.
    let endless = one("F(n+1)", "F(1)");
    let found = endless
        .discover_with_resources(limits(1 << 40, 1 << 20))
        .unwrap();
    assert!(found.certificate().is_none());
    assert_eq!(
        found.result.reason.as_deref(),
        Some("table budget exhausted")
    );
    // A long number is refused, not written.
    assert!(one("2^(10^9)", "F(1)").compile().is_err());
    // A long chain uses the heap. The stack of a thread would not hold it.
    let chain = one("F(n-1)+1", "F(200000)");
    let found = chain.discover(20_000_000).unwrap();
    assert_eq!(value(&found.certificate().unwrap().proof.answer), "200001");
    let nested = format!("{}n{}", "(".repeat(5000), ")".repeat(5000));
    assert!(one(&nested, "F(1)").compile().is_err());
    // So do long numbers that wait for a chain of short entries.
    let long = "7".repeat(4000);
    let chain = one(&format!("({long}+F(n-1))%1000"), "F(1000)");
    let ask = |bytes| chain.discover_with_resources(limits(1 << 24, bytes));
    let found = ask(1 << 20).unwrap();
    assert_eq!(
        found.result.reason.as_deref(),
        Some("table budget exhausted")
    );
    let found = ask(1 << 24).unwrap();
    assert_eq!(value(&found.certificate().unwrap().proof.answer), "1");
    assert!(found.result.resources.unwrap().peak_table_bytes > 1 << 20);
}

#[test]
fn a_certificate_holds_the_rules() {
    let m = read(json!({"tables":strip(),"goal":{"evaluate":"T(9)"}}));
    let proof = m.discover(100_000).unwrap().certificate().unwrap();
    // Another rule is another question, also inside the certificate.
    let mut other = proof.clone();
    other.manifest.tables["T"].rules[2].value =
        serde_json::from_value(json!("T(n-1)+T(n-2)")).unwrap();
    assert!(!other.verify_against(&m, None).unwrap());
    assert!(!other.verify_against(&other.manifest, None).unwrap());
    let ask = |op: &str, c: &nietslov::manifest::Certificate, verifier: &str| {
        let mut args = json!({"operation":op,"certificate":c});
        if op == "verify" {
            args["verifier"] = json!(verifier);
        }
        execute(&args)
    };
    assert_eq!(ask("verify", &proof, "native").unwrap()["valid"], true);
    assert_eq!(ask("verify", &other, "native").unwrap()["valid"], false);
    // Lean would see the numbers and none of the rules.
    for (op, verifier) in [("verify", "lean"), ("lean_source", "")] {
        let e = ask(op, &proof, verifier).unwrap_err();
        assert!(e.contains("no Lean export"), "{e}");
    }
}

#[test]
fn shared_rules_become_part_of_the_question() {
    let file: Library = serde_json::from_value(json!({"title":"Strips","tables":{
        "T":strip()["T"],"twice":{"indices":["n"],"rules":[{"value":"2*T(n)"}]},"unused":{"indices":["n"],"rules":[{"value":"unused(n)"}]}}}))
    .unwrap();
    let mut m = read(json!({"goal":{"evaluate":"twice(12)"}}));
    assert!(m.compile().is_err());
    m.include(&[file]).unwrap();
    assert_eq!(m.tables.keys().collect::<Vec<_>>(), ["T", "twice"]);
    let proof = m.discover(100_000).unwrap().certificate().unwrap();
    assert_eq!(value(&proof.proof.answer), (2 * tilings(12)).to_string());
    let alone: nietslov::manifest::Certificate =
        serde_json::from_value(serde_json::to_value(&proof).unwrap()).unwrap();
    assert!(alone.verify_against(&alone.manifest, None).unwrap());
}
