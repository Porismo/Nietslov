//! Volumes of the nonnegative tables with given row and column sums. The
//! whole tables in the multiples of such a body grow as a polynomial, and its
//! last difference is the volume in units of the smallest lattice simplex.
use nietslov::{
    goal::{Answer, Resources},
    manifest::Manifest,
};
use serde_json::{json, Value};

/// `A(j,i,s...)` counts `i` rows of sum `r*j` whose columns sum to `s`.
fn section(h: usize, w: usize, r: usize, c: usize) -> Value {
    let free: Vec<_> = (1..w).collect();
    let join = |f: &dyn Fn(usize) -> String, by: &str| {
        free.iter().map(|&k| f(k)).collect::<Vec<_>>().join(by)
    };
    let indices: Vec<_> = ["j".into(), "i".into()]
        .into_iter()
        .chain(free.iter().map(|k| format!("s{k}")))
        .collect();
    let empty = join(&|k| format!("s{k}=0"), "&");
    let ranges = join(&|k| format!("x{k} in 0..min(s{k},{r}*j)"), ",");
    let used = join(&|k| format!("x{k}"), "+");
    let left = join(&|k| format!("s{k}-x{k}"), ",");
    let whole = join(&|_| format!("{c}*j"), ",");
    let d = (h - 1) * (w - 1);
    json!({"version":1,"tables":{"A":{"indices":indices,"rules":[
        {"where":format!("i=0&{empty}"),"value":1},{"where":"i=0","value":0},
        {"value":format!("sum({ranges} where {used}<={r}*j: A(j,i-1,{left}))")}]}},
        "goal":{"evaluate":format!("sum(j in 0..{d}: (-1)^({d}-j)*choose({d},j)*A(j,{h},{whole}))")}})
}
fn answer(m: &Manifest) -> String {
    let d = m.discover(20_000_000).unwrap();
    let cert = d
        .certificate()
        .unwrap_or_else(|| panic!("{m:?} {:?}", d.result.reason));
    assert!(cert
        .verify_against(m, Some(Resources::with_work(d.result.work)))
        .unwrap());
    let mut short = Resources::with_work(d.result.work - 1);
    assert!(m
        .discover_with_resources(short)
        .unwrap()
        .certificate()
        .is_none());
    assert!(cert
        .verify_against(m, Some(Resources::with_work(0)))
        .is_err());
    let mut legacy = cert.clone();
    legacy.proof.finite = None;
    assert!(legacy.verify_against(m, Some(short)).is_err());
    // Memory only saves work. Without it the answer is the same or missing.
    short = Resources::with_work(20_000_000);
    short.table_bytes = 1;
    let bare = m.discover_with_resources(short).unwrap();
    assert!(bare
        .certificate()
        .is_none_or(|c| c.proof.answer == cert.proof.answer));
    match &cert.proof.answer {
        Answer::Value { value } => value.clone(),
        Answer::Count { count } => count.clone(),
        _ => panic!(),
    }
}

#[test]
fn scaled_and_transposed_sections() {
    for (h, w, r, c, v) in [
        (2, 3, 3, 2, "6"),
        (3, 2, 2, 3, "6"),
        (2, 3, 6, 4, "24"),
        (3, 3, 2, 2, "48"),
    ] {
        let m = Manifest::from_value(&section(h, w, r, c)).unwrap();
        assert_eq!(answer(&m), v);
    }
}

// The rules stand for exactly one body: its whole points are those of the
// conditions, asked without any table.
#[test]
fn rules_count_the_same_whole_tables() {
    for (h, w, r, c, j) in [(2, 3, 3, 2, 1), (3, 3, 1, 1, 2), (3, 2, 2, 3, 2)] {
        let mut rules = section(h, w, r, c);
        let whole = vec![format!("{}", c * j); w - 1].join(",");
        rules["goal"] = json!({"evaluate":format!("A({j},{h},{whole})")});
        let direct = json!({"version":1,"given":{"I":format!("1..{h}"),"J":format!("1..{w}")},
            "unknowns":{"b":{"type":"function","from":["I","J"],"to":format!("0..{}", r * j)}},
            "constraints":[{"forall":{"i":"I"},"require":format!("sum(j in J: b(i,j))={}", r * j)},
            {"forall":{"j":"J"},"require":format!("sum(i in I: b(i,j))={}", c * j)}],
            "goal":{"count":"b"}});
        let [a, b] = [rules, direct].map(|v| answer(&Manifest::from_value(&v).unwrap()));
        assert_eq!(a, b, "{h} {w} {r} {c} {j}");
    }
}

#[test]
fn removed_goal_and_broken_rules_fail_closed() {
    let old = json!({"version":1,"unknowns":{"b":{"type":"matrix","rows":2,"columns":2,"domain":"nonnegative"}},
        "constraints":["b(1,1)+b(1,2)=1"],"goal":{"volume":"normalized_lattice"}});
    assert!(Manifest::from_value(&old).is_err());
    let good = section(3, 3, 1, 1);
    for (rule, value) in [
        (2, json!({"value":"A(j,i,s1,s2)"})),
        (2, json!({"value":"A(j,i-1)"})),
        (2, json!({"value":"sum(x1 in 0..s1: A(j,i-1,s1-x1,1/2))"})),
        (2, json!({"where":"i>9","value":1})),
        (0, json!({"where":"i=0","value":"later(1)"})),
    ] {
        let mut data = good.clone();
        data["tables"]["A"]["rules"][rule] = value;
        assert!(Manifest::from_value(&data).unwrap().compile().is_err());
    }
}
