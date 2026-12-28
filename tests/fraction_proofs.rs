//! Lean proofs of counts of sums of fractions. The solver goes by the terms
//! above the average and the proof by the smallest value. An export fails
//! unless both ways give the same count.
use nietslov::{
    goal::{discover, Answer, Certificate, Resources},
    lean,
};
use std::{
    io::Write,
    process::{Command, Stdio},
};

const WORK: usize = 1_000_000;

fn solved(problem: &str) -> Certificate {
    let d = discover(problem, WORK);
    d.certificate
        .unwrap_or_else(|| panic!("{problem}: {:?}", d.reason))
}

const MIXED: &str = "Count 1/(2*a)+3/(4*b^2)+1/c+1/(d*2)=7/8 over positive integers";

#[test]
fn two_ways_to_count_agree() {
    let mut state = 5u64;
    let mut pick = |n: u64| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        (state >> 33) % n
    };
    let mut seen = 0;
    for _ in 0..200 {
        let terms = ["x", "y", "z", "u"].map(|x| match pick(3) {
            0 => format!("{}/({}*{x}^2)", pick(3) + 1, pick(2) + 1),
            _ => format!("{}/{x}", pick(2) + 1),
        });
        let n = pick(2) as usize + 3;
        let problem = format!(
            "Count {}={}/{} over positive integers",
            terms[..n].join("+"),
            pick(9) + 4,
            pick(5) + 4
        );
        let c = solved(&problem);
        match c.lean_source_with_resources(Resources::with_work(WORK)) {
            Ok(source) => {
                assert!(source.contains("theorem certified : ∃ l"), "{problem}");
                seen += usize::from(!matches!(&c.answer, Answer::Count { count } if count == "0"));
            }
            Err(e) => assert_eq!(e, "Lean table limit", "{problem}"),
        }
    }
    assert!(seen > 100, "{seen}");
}

#[test]
fn the_proof_states_the_sum() {
    let mut c = solved(MIXED);
    let source = c.lean_source().unwrap();
    let question = "\
/-- The question, for a, b, c, d. -/
def Solves : List Nat → Prop
  | [v0, v1, v2, v3] => 0 < v0 ∧ 0 < v1 ∧ 0 < v2 ∧ 0 < v3 ∧ (((((1 : Rat) / ((2 : Rat) * v0)) + \
((3 : Rat) / ((4 : Rat) * (v1 ^ 2)))) + ((1 : Rat) / v2)) + ((1 : Rat) / (v3 * (2 : Rat)))) = ((7 : Rat) / (8 : Rat))
  | _ => False
";
    assert!(source.contains(question), "{source}");
    let Answer::Count { count } = &c.answer else {
        panic!("{:?}", c.answer)
    };
    let claim = format!(
        "theorem certified : ∃ l : List (List Nat), l.Nodup ∧ (∀ x, x ∈ l ↔ Solves x) ∧ l.length = {count} :="
    );
    assert!(source.contains(&claim), "{source}");
    c.answer = Answer::Count { count: "7".into() };
    assert_eq!(c.lean_source().unwrap_err(), "answer does not follow");
}

#[test]
fn a_long_search_is_refused() {
    let c = solved("Count 1/(2*x^2)+2/y+2/z^2+2/u=5/7 over positive integers");
    assert_eq!(c.lean_source().unwrap_err(), "Lean table limit");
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
fn lean_accepts_counts_and_rejects_altered_ones() {
    for problem in [
        "Count 1/a+1/b+1/c+1/d+1/e=3/2 over positive integers",
        "Count 1/a^2+1/b^2+1/c^2+1/d^3=1 over positive integers",
        "Count 7/(3*n)+7/(3*m)+1/k^2=5 over positive integers",
    ] {
        assert!(lean::verify_goal(&solved(problem)).unwrap(), "{problem}");
    }
    let source = solved(MIXED).lean_source().unwrap();
    assert!(accepts(&source));
    for (part, change) in [
        // The claim, the question, a term as Lean reads it, and how many
        // unknowns share one.
        ("l.length = ", "l.length = 1"),
        ("((7 : Rat) / (8 : Rat))", "((7 : Rat) / (9 : Rat))"),
        (
            "[⟨1, 2, 1⟩, ⟨3, 4, 2⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩]",
            "[⟨1, 2, 1⟩, ⟨3, 4, 2⟩, ⟨1, 1, 1⟩, ⟨1, 3, 1⟩]",
        ),
        ("(ms := [2, 1, 1])", "(ms := [1, 1, 1])"),
    ] {
        assert!(source.contains(part), "{part}: {source}");
        assert!(!accepts(&source.replace(part, change)), "{change}");
    }
}
