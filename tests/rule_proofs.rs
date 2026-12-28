//! Lean proofs for tables given by rules. The theorem speaks about every
//! table that follows the rules, not only about the numbers worked out here.
use nietslov::{execute, lean};
use serde_json::{json, Value};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn solved(manifest: Value) -> Value {
    let request = json!({"operation":"manifest","manifest":manifest,"budget":1000000});
    let found = execute(&request).unwrap();
    assert_eq!(found["status"], "found", "{request}: {}", found["reason"]);
    found["certificate"].clone()
}

fn source(certificate: &Value) -> Result<String, String> {
    let reply = execute(&json!({"operation":"lean_source","certificate":certificate}))?;
    Ok(reply.as_str().unwrap().into())
}

fn recursion() -> Value {
    json!({"version":1,
        "tables":{"T":{"indices":["n"],"rules":[{"where":"n<0","value":0},{"where":"n=0","value":1},
            {"value":"T(n-1)+T(n-3)"}]}},
        "goal":{"evaluate":"T(30)-T(10)/4"}})
}

// Best of all pairings, with weights below zero that follow from each other.
fn pairing() -> Value {
    json!({"version":1,
        "tables":{"w":{"indices":["i","j"],"rules":[{"where":"i=j","value":-9},
            {"where":"i>j","value":"w(j,i)-1"},{"value":"(i*i+3*j)%7-3"}]}},
        "unknowns":{"x":{"type":"function","from":"1..5","to":"1..5"}},
        "constraints":["all_different(i in 1..5: x(i))"],
        "goal":{"minimum":"sum(i in 1..5: w(i,x(i)))"}})
}

// Every operation of the rules, names that Lean keeps for itself, and
// a sum that is worked out only if its divisor is not zero.
fn mixture() -> Value {
    json!({"version":1,
        "given":{"M":{"entries":[[1,2],[-3,5]]},"q":"7/3","def":[3,-1,8]},
        "tables":{
            "end":{"indices":["i","j"],"rules":[{"where":"i=j&i<=1","value":"M(i,j)*q"},
                {"value":"min(i,j)-max(i,-j)/q+abs(j-i)"}]},
            "fun":{"indices":["n"],"rules":[{"where":"n<=1|n=2","value":"n^2-1/2"},
                {"value":"sum(k in 1..n-1 where gcd(k,n)=1: fun(k)*(-1)^k)+choose(n,2)/factorial(n-1)"}]},
            "a":{"indices":["n"],"rules":[{"where":"n%5=0","value":7},{"value":"1/(n%5)"}]}},
        "goal":{"evaluate":"sum(i in 1..2, j in 1..2: end(i,j))+max(k in def: fun(abs(k)))\
            +product(n in 0..6: a(n))+floor(q)-ceil(q)+lcm(4,6)"}})
}

#[test]
fn the_proof_states_the_rules() {
    let text = source(&solved(recursion())).unwrap();
    for part in [
        "def rule_T (table : Name → List Rat → Rat) (n : Rat) : Rat :=\n  \
         if n < 0 then 0\n  else if n = 0 then 1\n  else table .T [n - 1] + table .T [n - 3]\n",
        "def goal (table : Name → List Rat → Rat) : Rat :=\n  \
         table .T [30] - table .T [10] / 4\n",
        "theorem certified : (∃ table, Follows rule known table) ∧\n    \
         ∀ table, Follows rule known table → goal table = ",
    ] {
        assert!(text.contains(part), "{part}{text}");
    }
    // The question about the choices follows with the numbers it uses.
    let text = source(&solved(pairing())).unwrap();
    for part in [
        "∀ table, Follows rule known table → Uses used table :=\n",
        "\ntheorem question : (-45) ∈ output ∧ ∀ a ∈ output, a ≥ (-45) :=\n",
        "\ntheorem certified : type_of% @entries ∧ type_of% @question := ⟨entries, question⟩\n",
    ] {
        assert!(text.contains(part), "{part}{text}");
    }
}

#[test]
fn an_altered_certificate_has_no_proof() {
    for (manifest, rule) in [(recursion(), "T"), (pairing(), "w")] {
        let c = solved(manifest);
        let mut other = c.clone();
        other["proof"]["answer"]["value"] = json!("5");
        assert_eq!(source(&other).unwrap_err(), "answer does not follow");
        let mut other = c.clone();
        other["manifest"]["tables"][rule]["rules"][0]["value"] = json!(3);
        assert_eq!(source(&other).unwrap_err(), "manifest proof mismatch");
    }
}

#[test]
fn a_proof_too_long_for_lean_is_refused() {
    let c = solved(json!({"version":1,
        "tables":{"s":{"indices":["n"],"rules":[{"where":"n=0","value":0},{"value":"s(n-1)+n"}]}},
        "goal":{"evaluate":"s(9000)"}}));
    assert_eq!(source(&c).unwrap_err(), "Lean table limit");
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
fn lean_accepts_rules_and_rejects_altered_ones() {
    for manifest in [recursion(), pairing(), mixture()] {
        let request =
            json!({"operation":"verify","verifier":"lean","certificate":solved(manifest)});
        assert_eq!(execute(&request).unwrap()["valid"], true, "{request}");
    }
    let source = source(&solved(recursion())).unwrap();
    assert!(accepts(&source));
    for (part, change) in [
        // The claim, a rule as a reader sees it, a rule as Lean runs it,
        // an entry, and the order in which the entries follow.
        ("[30] - table", "[29] - table"),
        ("else if n = 0 then 1", "else if n = 0 then 2"),
        (
            "(iff (eq (.int n) (.int 0)) (.int 1)",
            "(iff (eq (.int n) (.int 0)) (.int 2)",
        ),
        ("(.entry 0 (.int 1))", "(.entry 0 (.int 2))"),
        ("(.entry 0 (.int 1))", "(.entry 9 (.int 1))"),
    ] {
        assert!(source.contains(part), "{part}: {source}");
        assert!(!accepts(&source.replace(part, change)), "{change}");
    }
}
