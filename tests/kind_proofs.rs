//! Lean proofs for counts up to declared changes. The theorem says that no
//! change breaks a condition and that so many choices stand for one kind each.
use nietslov::execute;
use serde_json::{json, Value};

#[path = "common/proofs.rs"]
mod proofs;
use proofs::{accepts, answer, certified, manifest, rejects, solved, source, space};

fn questions() -> Vec<(Value, &'static str)> {
    let ask = |unknowns: Value, constraints: Value, alike: Value, goal: &str| {
        solved(&manifest(
            json!({"version":1,"given":{"P":"1..4"},"unknowns":unknowns,
            "constraints":constraints,"alike":alike,"goal":{"count":goal}}),
        ))
    };
    vec![
        // Tables up to the order of the arguments and the names of the values.
        (
            ask(
                json!({"f":{"type":"function","from":["1..2","1..2"],"to":"1..3"}}),
                json!([]),
                json!([{"map":{"f(i,j)":"f(j,i)"}},
                    {"permute":{"p":"1..3"},"map":{"f(i,j)":"p(f(i,j))"}}]),
                "f",
            ),
            "10",
        ),
        // Joined networks up to the names of the points.
        (
            ask(
                json!({"x":{"type":"function","from":"subsets(P,2)","to":"0..1"}}),
                json!(["joined(P, (i in P, j in P where i<j: i-j if x(i,j)=1))"]),
                json!([{"permute":{"p":"P"},"map":{"x(a,b)":"x(p(a),p(b))"}}]),
                "x",
            ),
            "6",
        ),
        // Seatings around a table with two sides.
        (
            solved(&space(
                "Space draw a,b,c,d,e from [3,5,8,9,12]; alike (a,b,c,d,e),(a,e)(b,d); count",
            )),
            "12",
        ),
    ]
}

#[test]
fn the_proof_states_the_changes() {
    let c = solved(&space(
        "Space a,b,c in 0..2; where a+b+c=3; alike (a,b,c),(a=0,a=2)(b=0,b=2)(c=0,c=2); count",
    ));
    let source = source(&c).unwrap();
    for part in [
        "  only (v0 + v1 + v2 = 3) <|\n  [[v0, v1, v2]]\n",
        "def changes : List Change := [[(2, []), (0, []), (1, [])],\n  \
         [(0, [(0, 2), (2, 0)]), (1, [(0, 2), (2, 0)]), (2, [(0, 2), (2, 0)])]]\n",
        "theorem certified : Kinds changes output 2 :=",
    ] {
        assert!(source.contains(part), "{part}{source}");
    }
}

#[test]
fn an_altered_certificate_has_no_proof() {
    for (mut c, count) in questions() {
        let claim = format!("theorem certified : Kinds changes output {count} :=");
        assert!(source(&c).unwrap().contains(&claim), "{claim}");
        let right = answer(&mut c).clone();
        answer(&mut c)["count"] = json!("9");
        assert_eq!(source(&c).unwrap_err(), "answer does not follow");
        *answer(&mut c) = right;
        // The changes are part of the question.
        match c["manifest"].is_null() {
            true => c["problem"] = json!(c["problem"].as_str().unwrap().replace(",(a,e)(b,d)", "")),
            false => c["manifest"]["alike"] = json!([]),
        }
        assert!(source(&c).is_err(), "{count}");
    }
}

#[test]
fn both_ways_to_count_agree() {
    let mut state = 23u64;
    let mut pick = |n: u64| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        (state >> 33) % n
    };
    for _ in 0..60 {
        let size = pick(2) + 2;
        let top = size - 1;
        // Every condition stays true when unknowns trade places.
        let condition = [
            format!("a+b+c+d<={}", pick(3 * size)),
            format!("a*b*c*d<={}", pick(9)),
            format!("max(max(a,b),max(c,d))>={}", pick(size)),
            "a+b+c+d>=0".into(),
        ][pick(4) as usize]
            .clone();
        let turns = ["(a,b,c,d)", "(a,b)(c,d)", "(a,b)", "(a,b,c)", "(b,d)"];
        let first = turns[pick(5) as usize];
        let second = turns[pick(5) as usize];
        let question =
            format!("Space a,b,c,d in 0..{top}; where {condition}; alike {first},{second}; count");
        let found = execute(&space(&question)).unwrap();
        // The solver counts what each change leaves as it is, and the export
        // joins the choices. It fails unless both give the same number.
        source(&found["certificate"]).unwrap_or_else(|e| panic!("{question}: {e}"));
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_accepts_every_kind_and_rejects_altered_ones() {
    for (c, _) in questions() {
        certified(&c);
    }
    let c = solved(&space(
        "Space a,b,c in 0..1; where a+b+c<3; alike (a,b,c); count",
    ));
    let source = source(&c).unwrap();
    assert!(accepts(&source));
    for (part, change) in [
        // The claim, the question and a change as a reader sees them.
        ("Kinds changes output 3", "Kinds changes output 4"),
        ("only (v0 + v1 + v2 < 3)", "only (v0 + v1 + v2 < 2)"),
        ("[(2, []), (0, []), (1, [])]", "[(1, []), (0, []), (2, [])]"),
    ] {
        rejects(&source, part, change);
    }
}
