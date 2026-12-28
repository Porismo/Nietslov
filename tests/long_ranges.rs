//! Ranges with more values than a list holds.
use nietslov::{
    goal::{discover, Answer, Certificate, Resources, DEFAULT_BUDGET},
    lean,
    manifest::Manifest,
};
use serde_json::json;

#[path = "common/proofs.rs"]
mod proofs;

/// The answer as text. The certificate needs exactly the work of the search.
fn asked(text: &str) -> (String, usize, Certificate) {
    let d = discover(text, DEFAULT_BUDGET);
    let reason = d.reason;
    let c = d
        .certificate
        .unwrap_or_else(|| panic!("{text}: {reason:?}"));
    let verify = |work| c.verify_with_resources(Resources::with_work(work));
    assert_eq!(verify(d.work), Ok(true), "{text}");
    assert!(verify(d.work - 1).is_err(), "{text}");
    let value = match &c.answer {
        Answer::Count { count: v } | Answer::Value { value: v } => v.clone(),
        Answer::Extremum { value, example, .. } => format!("{value} at {example:?}"),
        other => format!("{other:?}"),
    };
    (value, d.work, c)
}

fn refused(text: &str) -> String {
    let d = discover(text, DEFAULT_BUDGET);
    assert!(d.certificate.is_none(), "{text}");
    d.reason.unwrap()
}

const N: i64 = 30_000;

fn listed(holds: impl Fn(i64) -> bool) -> Vec<i64> {
    (1..=N).filter(|&x| holds(x)).collect()
}

#[test]
fn every_goal_agrees_with_a_plain_list() {
    let of = listed(|x| x * x % 7 == 2);
    let ask = |goal: &str| asked(&format!("Space x in 1..{N}; where mod(x^2,7)=2; {goal}")).0;
    assert_eq!(ask("count"), of.len().to_string());
    let sum = |f: &dyn Fn(i64) -> i64| of.iter().map(|&x| f(x)).sum::<i64>().to_string();
    assert_eq!(ask("sum x"), sum(&|x| x));
    assert_eq!(ask("sum x^3-4*x"), sum(&|x| x.pow(3) - 4 * x));
    assert_eq!(
        ask("sum max(x,20000)*mod(x,4)"),
        sum(&|x| x.max(20000) * (x % 4))
    );
    let curve = |x: i64| x * x - 9000 * x + x % 5;
    let best = of.iter().map(|&x| curve(x)).min().unwrap();
    assert_eq!(ask("minimum x^2-9000*x+mod(x,5)"), best.to_string());
    let at = of.iter().find(|&&x| curve(x) == best).unwrap();
    let place = format!("{best} at {{\"x\": \"{at}\"}}");
    assert_eq!(ask("minimizer x^2-9000*x+mod(x,5)"), place);
    assert_eq!(ask("maximum x"), of.last().unwrap().to_string());
    let odd = of.iter().filter(|x| *x % 2 == 1).count() as i64;
    let all = of.len() as i64;
    for (goal, a, b) in [
        ("probability mod(x,2)=1", odd, all),
        ("expectation x", of.iter().sum(), all),
    ] {
        let found = ask(goal);
        let (n, d) = found.split_once('/').unwrap_or((&found, "1"));
        let (n, d): (i64, i64) = (n.parse().unwrap(), d.parse().unwrap());
        assert_eq!(n * b, a * d, "{goal}");
    }
    assert_eq!(ask("find mod(x^4,7)"), "4");
}

#[test]
fn conditions_that_always_hold_cost_nothing() {
    let plain = asked("Space x in 1..1000000; where mod(x^2,7)=2; count");
    assert_eq!(plain.0, "285714");
    for text in [
        "Space x in 1..1000000; where mod(x^2,7)=2 & x<=1000001; count",
        "Space x in 1..1000000; where mod(x^2,7)=2 & 0<1; count",
        "Space number in 1..1000000; where number^2>=0; where 2=mod(number^2,7); count",
        "Space x in 1..1000000; let s=x^2; where 0<x & (mod(s,7)=2 | s<x); count",
        "Space x in 1..1000000; u in [4]; where mod(x^2+u,7)=6; count",
    ] {
        let (count, work, _) = asked(text);
        assert_eq!(count, plain.0, "{text}");
        assert!(work < 100, "{text}: {work}");
    }
}

#[test]
fn a_range_is_cut_where_a_comparison_changes() {
    let count = |text: &str, holds: &dyn Fn(i64) -> bool| {
        let text = format!("Space x in 1..{N}; where {text}; count");
        assert_eq!(asked(&text).0, listed(holds).len().to_string(), "{text}");
    };
    count("x>=9000 & x<20001 & mod(x,11)=4", &|x| {
        (9000..20001).contains(&x) && x % 11 == 4
    });
    count("x^2<=123456789", &|x| x * x <= 123_456_789);
    count("(x<700 | x>28000) & gcd(x,30)=1", &|x| {
        !(700..=28000).contains(&x) && [2, 3, 5].iter().all(|p| x % p != 0)
    });
    count("mod(floor(x/10),10)=3 & mod(x,10)<5", &|x| {
        x / 10 % 10 == 3 && x % 10 < 5
    });
    count("abs(x-15000)>14000 & mod(x,4)!=1", &|x| {
        (x - 15000).abs() > 14000 && x % 4 != 1
    });
    // Six divides 498, so this is the square.
    count("mod(x^500,7)=1", &|x| x * x % 7 == 1);
    count("mod(floor(x^2/3),4)=1", &|x| x * x / 3 % 4 == 1);
}

#[test]
fn other_unknowns_may_divide_the_long_one() {
    type Test = fn(i64, i64, i64) -> bool;
    let gcd = |a: i64, b: i64| (1..=5).rev().find(|k| a % k == 0 && b % k == 0);
    let divisors: Vec<_> = (0..=5)
        .flat_map(|y| (0..=3).map(move |z| (y, z)))
        .map(|(y, z)| if y + z == 0 { 0 } else { gcd(y, z).unwrap() })
        .collect();
    // The divisor of a number and zero is the number itself.
    let above: usize = divisors
        .iter()
        .map(|g| listed(|x| x > 1000 * g).len())
        .sum();
    let text = format!("Space x in 1..{N}; y in 0..5; z in 0..3; where x>1000*gcd(y,z); count");
    assert_eq!(asked(&text).0, above.to_string());
    for (condition, holds) in [
        ("mod(x,y)=1", (|x, y, _| x % y == 1) as Test),
        ("mod(floor(x/y),z+3)=2", |x, y, z| x / y % (z + 3) == 2),
        ("mod(x*(x+1)/2,y+z)=1", |x, y, z| {
            x * (x + 1) / 2 % (y + z) == 1
        }),
        ("floor(x/y)=floor(x/(y+z))+1", |x, y, z| {
            x / y == x / (y + z) + 1
        }),
    ] {
        let pairs = (2..=5).flat_map(|y| (0..=2).map(move |z| (y, z)));
        let all: usize = pairs.map(|(y, z)| listed(|x| holds(x, y, z)).len()).sum();
        let text = format!("Space x in 1..{N}; y in 2..5; z in 0..2; where {condition}; count");
        assert_eq!(asked(&text).0, all.to_string(), "{condition}");
    }
}

#[test]
fn a_divisor_is_taken_value_by_value() {
    // Together the divisors up to 100 repeat after more than 10^40 steps.
    let pairs: i64 = (1..=100).map(|y| N / y).sum();
    let text = format!("Space x in 1..{N}; y in 1..100; where mod(x,y)=0; count");
    assert_eq!(asked(&text).0, pairs.to_string());
    let text = format!("Space x in 1..{N}; y in [7,60,7]; z in 0..50; where mod(x,y+z)=0; count");
    let pairs = [7, 60, 7].map(|y| (0..=50).map(|z| N / (y + z)).sum::<i64>());
    assert_eq!(asked(&text).0, pairs.iter().sum::<i64>().to_string());
    let text = format!("Space x in 1..{N}; y in 0..40; where gcd(x,y)>x-10; count");
    fn gcd(a: i64, b: i64) -> i64 {
        if b == 0 {
            a
        } else {
            gcd(b, a % b)
        }
    }
    let pairs = (0..=40).map(|y| listed(|x| gcd(x, y) > x - 10).len());
    assert_eq!(asked(&text).0, pairs.sum::<usize>().to_string());
    let text = format!("Space x in 1..{N}; y in 20..90; where mod(x,y)=y-1; maximum x+mod(x,y+1)");
    let best = (20..=90).flat_map(|y| {
        let of = listed(|x| x % y == y - 1).into_iter();
        of.map(move |x| x + x % (y + 1))
    });
    assert_eq!(asked(&text).0, best.max().unwrap().to_string());
}

#[test]
fn two_long_ranges_can_meet_in_a_comparison() {
    let pairs = (1..=5000i64).map(|y| (1..y).filter(|x| (x + y) % 3 == 0).count());
    let pairs: usize = pairs.sum();
    for (choice, count) in [
        ("x,y in 1..5000; where x<y & mod(x+y,3)=0", pairs),
        ("pick x,y from 1..5000; where mod(x+y,3)=0", pairs),
        ("draw x,y from 1..5000; where mod(x+y,3)=0", 2 * pairs),
    ] {
        assert_eq!(
            asked(&format!("Space {choice}; count")).0,
            count.to_string()
        );
    }
}

#[test]
fn the_reason_is_the_real_one() {
    for (text, reason) in [
        (
            "Space x in 1..1000000; where mod(x-4,9)=1; count",
            "natural number",
        ),
        (
            "Space x in 1..1000000; where 1/(x-5000)>0; count",
            "zero divisor",
        ),
        ("Space x in 1..1000000; find x", "quantity varies"),
        (
            "Space x in 1..1000000; where mod(x,4)=1 & mod(x,2)=0; minimum x",
            "empty",
        ),
        (
            "Space x,y in 1..9000; alike (x,y); count",
            "at most 4096 values",
        ),
        (
            "Space x in 1..1000000000; where mod(x^2,999983)<mod(x,999979); count",
            "budget exhausted",
        ),
    ] {
        let found = refused(text);
        assert!(found.contains(reason), "{text}: {found}");
    }
    let text = "Space x in 1..1000000; where mod(x,4)=1 & mod(x,2)=0; count";
    assert_eq!(asked(text).0, "0");
}

#[test]
fn altered_answers_are_refused() {
    let (_, _, mut c) = asked("Space x in 1..1000000; where mod(x,1000)=7; maximizer x");
    // The place is allowed but not the last one.
    c.answer = Answer::Extremum {
        value: "998007".into(),
        example: [("x".to_string(), "998007".to_string())].into(),
        identity: None,
    };
    assert!(!c.verify());
    let (_, _, mut c) = asked("Space x in 1..1000000; where mod(x,1000)=7; count");
    c.problem = c.problem.replace("1000000;", "1000007;");
    assert!(!c.verify());
}

#[test]
fn manifests_take_long_ranges() {
    let body = json!({"version":1,"unknowns":{"x":"1..1000000","y":"1..3"},
        "constraints":["mod(x*y,7)=2","x<=2000000"],"goal":{"minimum":"x-y"}});
    let m = Manifest::from_value(&body).unwrap();
    let d = m.discover(DEFAULT_BUDGET).unwrap();
    let c = d.certificate().unwrap();
    assert!(matches!(&c.proof.answer, Answer::Value { value } if value == "-1"));
    assert_eq!(c.verify_against(&m, None), Ok(true));
}

#[test]
fn the_least_and_the_largest_number_are_numbers() {
    for (text, value) in [
        (
            "Space x in [-9223372036854775808,1]; y in 0..3; where abs(x)>y; count",
            "5",
        ),
        (
            "Space x in [-9223372036854775808,1]; y in 0..3; sum x+y",
            "-36893488147419103216",
        ),
        (
            "Space x,y in [-9223372036854775808,1]; minimum x*y",
            "-9223372036854775808",
        ),
        (
            "Space x in -9223372036854775808..9223372036854775807; maximum abs(x)",
            "9223372036854775808",
        ),
        (
            "Space x in -9223372036854775808..9223372036854775807; minimum -2*x^2",
            "-170141183460469231731687303715884105728",
        ),
        (
            "Space x in -9223372036854775808..-9223372036854775700; sum x",
            "-1005347552017170557186",
        ),
        (
            "Space draw a,b from [-9223372036854775808,-9223372036854775808,3]; where a<b; count",
            "2",
        ),
    ] {
        assert_eq!(asked(text).0, value, "{text}");
    }
}

// One round of remainders stands for all, so the proof does not grow with the
// range. Each other choice has a round of its own.
const ROUNDS: [&str; 4] = [
    "Space d in 2..40; n in 1..1000000000000; e in 0..1; where mod(n^2,d)=e; count",
    "Space n in 4..5000000; a in [3,7,3,9]; where mod(n,a^2)>mod(n+a,4); sum a-mod(n,5)",
    "Space n in 1..1000000000; a,b in 1..9; where mod(a*n+b,7)=2 & a!=b; minimizer a*b-mod(n,8)",
    "Space draw a,b,c from 1..5; n in 3..99999; probability mod(n+a,3)=mod(n*b,c+1)",
];

#[test]
fn a_proof_goes_by_rounds() {
    for text in ROUNDS {
        let (_, _, mut c) = asked(text);
        let source = c.lean_source().unwrap();
        assert!(source.contains("def numbers : List Int := span "), "{text}");
        assert!(source.contains("  long.flatMap fun ("), "{text}");
        c.answer = Answer::Value { value: "7".into() };
        assert!(c.lean_source().is_err(), "{text}");
    }
    for (text, reason) in [
        (
            "Space x in 1..30000; y in 0..5; where x>1000*y; count",
            "a long range has no Lean export unless only remainders of it matter",
        ),
        (
            "Space x,y in 1..5000; where mod(x+y,3)=0; count",
            "several long ranges have no Lean export",
        ),
        (
            "Space x in 1..1000000; y in 0..5; where mod(x,99991)<y; count",
            "Lean table limit",
        ),
    ] {
        assert_eq!(asked(text).2.lean_source().unwrap_err(), reason, "{text}");
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_refuses_another_claim_about_a_long_range() {
    for (text, part, change) in [
        (
            ROUNDS[0],
            ".length = 12629309556732",
            ".length = 12629309556733",
        ),
        // The claim holds for this range only.
        (
            ROUNDS[0],
            "def numbers : List Int := span 1 1000000000000",
            "def numbers : List Int := span 1 1000000000039",
        ),
        (
            ROUNDS[2],
            "∀ a ∈ output, a ≥ (-5) :=",
            "∀ a ∈ output, a ≥ (-4) :=",
        ),
    ] {
        let source = asked(text).2.lean_source().unwrap();
        proofs::rejects(&source, part, change);
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_counts_whole_blocks() {
    for text in [
        "Space x in 1..1000000; where mod(x^2,7)=2 & x<=1000001; count",
        "Space x in 5..1000000; where x>30; where mod(x,8)=2 & mod(x,6)=4; minimum x",
    ]
    .into_iter()
    .chain(ROUNDS)
    {
        assert!(lean::verify_goal(&asked(text).2).unwrap(), "{text}");
    }
}
