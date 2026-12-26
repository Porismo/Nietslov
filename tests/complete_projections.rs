use nietslov::{
    execute,
    goal::{discover, Answer, Assumption, Certificate, Resources, DEFAULT_BUDGET},
};
use serde_json::json;

#[path = "common/worked.rs"]
mod worked;

const BUMBY: &str = "Bumby 1967";
const TOGBE: &str = "Togbé and Yuan 2011, Lemmas 2.1–2.3";
const DUJELLA: &str = "Dujella 1997, Theorem 1";

// The question with the published statement about its equation, if any.
fn assume(p: &str, source: Option<(&str, &str)>) -> String {
    let Some((name, statement)) = source else {
        return p.into();
    };
    let (head, goal) = p.rsplit_once(';').unwrap();
    format!("{head}; assume {name}: {statement};{goal}")
}

/// The value of an answer that a list found, or a bound for all real numbers.
fn value(c: &Certificate) -> &str {
    match &c.answer {
        Answer::Extremum { value, .. } | Answer::Bound { value, .. } => value,
        answer => panic!("{answer:?}"),
    }
}

fn prove(p: &str, expected: &str, source: Option<(&str, &str)>) -> Certificate {
    let p = assume(p, source);
    let d = discover(&p, DEFAULT_BUDGET);
    let c = d.certificate.unwrap();
    assert_eq!(value(&c), expected);
    let listed: Vec<_> = source
        .iter()
        .map(|(name, statement)| Assumption {
            name: name.to_string(),
            statement: statement.to_string(),
        })
        .collect();
    assert_eq!(c.assumptions, listed);
    assert!(c
        .verify_with_resources(Resources::with_work(d.work))
        .unwrap());
    assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
    // Lean checks no list.
    if matches!(c.answer, Answer::Extremum { .. }) {
        assert!(c.lean_source().is_err());
    }
    // The replay demands the same list of assumptions.
    if !listed.is_empty() {
        let mut bad = c.clone();
        bad.assumptions.clear();
        assert!(!bad.verify());
        bad.assumptions = listed;
        bad.assumptions[0].statement.push_str("+0");
        assert!(!bad.verify());
    }
    // With less work a finite range may still show the same value.
    if let Some(other) = discover(&p, d.work - 1).certificate {
        assert_eq!(value(&other), expected);
        assert!(other.verify());
    }
    c
}

#[test]
fn positive_roots_are_not_the_entire_natural_domain() {
    let q = &worked::request("largest-over-two-roots");
    let p = q["problem"].as_str().unwrap();
    let c = prove(p, "76", None);
    assert_eq!(json!(c), execute(q).unwrap()["certificate"]);
    prove(
        "Model natural x,y; x*(x^3-27)*(x^3-125)=0; y=x^2+2; minimum y+x",
        "2",
        None,
    );
    prove(
        "Model natural x,y; (x^2-4)*(x^2-9)=0; y=x^2; x>2; minimum y",
        "9",
        None,
    );
    // Over the integers the roots are still 3 and 5, so the answer holds.
    let mut same = c.clone();
    same.problem = p.replace("natural", "integer");
    assert!(same.verify());
    for changed in [
        p.replace("x,y", "x,y,z"),
        p.replace("125)", "125)*(x-8)"),
        p.replace("y=x^2+2", "y^2=x^2+2"),
        p.replace("maximum", "minimum"),
    ] {
        let mut bad = c.clone();
        bad.problem = changed;
        assert!(!bad.verify());
    }
}

#[test]
fn completeness_requires_distinct_checked_roots_before_filtering() {
    let p = "Model natural x,y; 3*x^4-2*y^2=1; maximum 4*x+y";
    let bumby = Some((BUMBY, "x<=3"));
    let c = prove(p, "23", bumby);
    prove(&p.replace("maximum", "x<3; maximum"), "5", bumby);
    prove(
        "Model natural x,y; 7*x^8-5*y^6=2; maximum x+y",
        "2",
        Some((TOGBE, "x<=1")),
    );
    // A weaker or a stronger statement is another question.
    for statement in ["x<=2", "x<=4", "y<=11"] {
        let mut bad = c.clone();
        bad.assumptions[0].statement = statement.into();
        assert!(!bad.verify());
    }
    // A real solution and a large searched prefix do not prove completeness.
    let one = "Model natural x,y; 5*x^4-4*y^2=1; maximum x";
    assert!(discover(one, 2 * DEFAULT_BUDGET).certificate.is_none());
    let mut bad = c;
    if let Answer::Extremum { example, value, .. } = &mut bad.answer {
        example.insert("x".into(), "1".into());
        example.insert("y".into(), "1".into());
        *value = "5".into();
    }
    assert!(!bad.verify());
}

#[test]
fn shared_scale_and_zero_are_checked_separately() {
    let p = "Model natural d,a,b,c; 6*d+1=a^2; 12*d+1=b^2; 36*d+1=c^2; maximum a+b+c";
    let dujella = Some((DUJELLA, "d*(3*d-420)=0"));
    let c = prove(p, "141", dujella);
    prove(&p.replace("maximum a+b+c", "minimum a"), "1", dujella);
    for changed in [
        p.replace("12*d", "10*d"),
        p.replace("36*d", "36*d^2"),
        p.replace("6*d+1=a", "6*d+1=b"),
        p.replace("maximum", "d<=50; maximum"),
    ] {
        let mut bad = c.clone();
        bad.problem = changed;
        assert!(!bad.verify());
    }
}
