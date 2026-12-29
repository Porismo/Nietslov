//! Ask a declaration and hold its certificate to the limits it reports.
use nietslov::{
    goal::{Answer, Resources},
    manifest::Manifest,
};
use serde_json::{json, Value};

pub fn declaration(mut body: Value) -> Manifest {
    body["version"] = json!(1);
    Manifest::from_value(&body).unwrap()
}

/// The answer is as expected, replays within the work it took (while
/// unguided legacy replay still takes the exact search work), needs no memory,
/// and no other answer passes.
pub fn check(body: Value, answer: &str) {
    let d = declaration(body);
    let limits = Resources::with_work(2_000_000);
    let r = d.discover_with_resources(limits).unwrap();
    let mut c = (r.certificate()).unwrap_or_else(|| panic!("{:?} {d:?}", r.result.reason));
    let found = match &c.proof.answer {
        Answer::Count { count } => count,
        Answer::Value { value } => value,
        Answer::Extremum { value, .. } => value,
        other => panic!("{other:?}"),
    };
    assert_eq!(found, answer);
    let exact = Resources::with_work(r.result.work);
    assert!(c.verify_against(&d, Some(exact)).unwrap());
    if exact.work > 0 {
        let short = Resources::with_work(exact.work - 1);
        let r = d.discover_with_resources(short).unwrap();
        assert!(r.certificate().is_none());
        assert!(c.verify_against(&d, Some(Resources::with_work(0))).is_err());
        let mut legacy = c.clone();
        legacy.proof.finite = None;
        assert!(legacy.verify_against(&d, Some(exact)).unwrap());
        assert!(legacy.verify_against(&d, Some(short)).is_err());
    }
    let none = Resources {
        table_bytes: 0,
        ..limits
    };
    let bare = d.discover_with_resources(none).unwrap();
    if let Some(bare) = bare.certificate() {
        assert_eq!(bare.proof.answer, c.proof.answer);
    }
    assert_eq!(bare.result.resources.unwrap().peak_table_bytes, 0);
    c.proof.answer = Answer::Count { count: "-1".into() };
    assert!(!c.verify_against(&d, Some(limits)).unwrap());
}
