use nietslov::{
    goal::{Answer, DEFAULT_BUDGET},
    manifest::Manifest,
};
use serde_json::json;
#[test]
fn an_unknown_can_be_the_index_of_another() {
    let f = json!({"type":"function","from":"-2..0","to":"-2..0","sampling":"draw"});
    // Two orders of three things that do not depend on which comes first.
    let input = json!({"version":1,"unknowns":{"alpha":f,"beta":f},
        "constraints":[{"forall":{"i":"-2..0"},"require":"alpha(beta(i))=beta(alpha(i))"}],
        "goal":{"count":"all"}});
    let m = Manifest::from_value(&input).unwrap();
    let c = m.discover(DEFAULT_BUDGET).unwrap().certificate().unwrap();
    assert!(matches!(&c.proof.answer,Answer::Count{count}if count=="18"));
    assert!(c.verify_against(&m, None).unwrap());
    for (k, v) in [("from", "1..3"), ("to", "1..3")] {
        let mut bad = input.clone();
        bad["unknowns"]["alpha"][k] = json!(v);
        assert!(Manifest::from_value(&bad).unwrap().compile().is_err());
    }
}
#[test]
fn frequency_uses_positions_and_keeps_signed_marks() {
    // Every position has three equally likely physical outcomes.
    let m = Manifest::from_value(&json!({
        "version":1,
        "unknowns":{"aux1":{"type":"function","from":"1..17","to":[-2,-2,3]}},
        "goal":{"expectation":"frequency(aux1,-2)"}
    }))
    .unwrap();
    let d = m.discover(DEFAULT_BUDGET).unwrap();
    let c = d.certificate().unwrap();
    assert!(matches!(&c.proof.answer,Answer::Value{value} if value=="34/3"));
    assert!(c.verify_against(&m, None).unwrap());
    assert!(m.discover(0).unwrap().certificate().is_none());
}

#[test]
fn shared_frequencies_are_scoped_by_family_and_label() {
    let f = json!({"type":"function", "from":"1..7","to":"0..1"});
    let m = Manifest::from_value(&json!({
        "version":1,"unknowns":{"x":f, "y":f},
        "constraints":["frequency(x,0)=2","frequency(y,0)=4"],
        "goal":{"expectation":"frequency(x,1)+frequency(y,0)"}
    }))
    .unwrap();
    let d = m.discover(DEFAULT_BUDGET).unwrap();
    assert_eq!(d.compiled.matches("let ").count(), 6);
    let c = d.certificate().unwrap();
    assert!(matches!(&c.proof.answer,Answer::Value{value} if value=="9"));
    assert!(c.verify_against(&m, None).unwrap());
}
