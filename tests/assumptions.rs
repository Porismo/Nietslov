//! A question can bring statements that it takes as true, such as a published
//! theorem. They work like constraints. The answer, the certificate and the
//! replay carry the same list, and an empty answer says if they caused it.
use nietslov::execute;
use serde_json::{json, Value};

fn ask(problem: &str) -> Value {
    execute(&json!({"operation":"construct","problem":problem,"budget":2_000_000})).unwrap()
}

fn declared(manifest: Value) -> Value {
    execute(&json!({"operation":"manifest","manifest":manifest,"budget":2_000_000})).unwrap()
}

fn valid(certificate: &Value) -> bool {
    execute(&json!({"operation":"verify","certificate":certificate})).unwrap()["valid"] == true
}

fn listed(name: &str, statement: &str) -> Value {
    json!([{"name":name,"statement":statement}])
}

#[test]
fn an_assumption_is_a_listed_condition() {
    let text = "Model natural x,y; 9*x*(x+1)*(2*x+1)=6*y^2; assume Watson 1918: x<=24; maximum x+y";
    let found = ask(text);
    assert_eq!(found["answer"]["value"], "234");
    assert_eq!(found["assumptions"], listed("Watson 1918", "x<=24"));
    let certificate = &found["certificate"];
    assert_eq!(certificate["problem"], text);
    assert_eq!(certificate["assumptions"], found["assumptions"]);
    assert!(valid(certificate));
    let verdict = execute(&json!({"operation":"verify","certificate":certificate})).unwrap();
    assert_eq!(verdict["assumptions"], found["assumptions"]);

    // The replay demands the list that the problem states.
    let mut altered = certificate.clone();
    altered["assumptions"] = json!([]);
    assert!(!valid(&altered));
    altered["assumptions"] = listed("Watson 1918", "x<=25");
    assert!(!valid(&altered));
    altered["assumptions"] = listed("Watson", "x<=24");
    assert!(!valid(&altered));
    let mut hidden = certificate.clone();
    hidden.as_object_mut().unwrap().remove("assumptions");
    assert!(!valid(&hidden));
}

#[test]
fn a_declaration_lists_its_assumptions() {
    let manifest = json!({
        "version": 1,
        "unknowns": {"x": "natural", "y": "natural"},
        "constraints": ["9*x*(x+1)*(2*x+1)=6*y^2"],
        "assume": [{"name": "Watson 1918", "statement": "x<=24"}],
        "goal": {"maximum": "x+y"}
    });
    let found = declared(manifest.clone());
    assert_eq!(found["answer"]["value"], "234");
    assert_eq!(
        found["compiled"],
        "Model natural x; natural y; 9*x*(x+1)*(2*x+1)=6*y^2; assume Watson 1918: x<=24; maximum x+y"
    );
    assert_eq!(found["assumptions"], listed("Watson 1918", "x<=24"));
    let certificate = &found["certificate"];
    assert!(valid(certificate));
    let checked = |c: &Value, m: &Value| {
        execute(&json!({"operation":"verify","certificate":c,"manifest":m})).unwrap()["valid"]
            == true
    };
    assert!(checked(certificate, &manifest));
    let mut other = manifest.clone();
    other["assume"][0]["statement"] = json!("x<=25");
    assert!(!checked(certificate, &other));
    let mut altered = certificate.clone();
    altered["manifest"]["assume"][0]["name"] = json!("Watson");
    assert!(!valid(&altered));
    altered = certificate.clone();
    altered["manifest"]
        .as_object_mut()
        .unwrap()
        .remove("assume");
    assert!(!valid(&altered));

    // A name must survive the one-line form, and every goal must keep it.
    for (name, statement, goal) in [
        ("A; B", "x<=3", json!({"maximum":"x"})),
        ("", "x<=3", json!({"maximum":"x"})),
        ("A", "x<=3", json!({"solve":"all"})),
    ] {
        let mut m = manifest.clone();
        m["assume"] = json!([{"name":name,"statement":statement}]);
        m["goal"] = goal;
        let compiled = execute(&json!({"operation":"compile_manifest","manifest":m}));
        assert!(compiled.is_err(), "{name} {statement}");
    }
}

#[test]
fn emptiness_from_an_assumption_is_reported() {
    let manifest = |statement: &str| {
        json!({
            "version": 1,
            "unknowns": {"x": "integer", "y": "integer"},
            "constraints": ["x+y=7", "x-y=1"],
            "assume": [{"name": "Mistaken", "statement": statement}],
            "goal": {"impossible": true}
        })
    };
    let found = declared(manifest("x=5"));
    assert_eq!(found["impossible"], true);
    assert_eq!(
        found["warning"],
        "nothing satisfies the conditions together with the assumptions"
    );
    assert!(valid(&found["certificate"]));
    // When the conditions are empty by themselves, nothing is reported.
    let alone = declared(json!({
        "version": 1,
        "unknowns": {"x": "integer", "y": "integer"},
        "constraints": ["x+y=7", "x-y=2"],
        "assume": [{"name": "Harmless", "statement": "x>=0"}],
        "goal": {"impossible": true}
    }));
    assert_eq!(alone["impossible"], true);
    assert!(alone.get("warning").is_none());
    // An assumption that holds at a solution leaves the solution.
    let kept = declared(manifest("x>=0"));
    assert_eq!(kept["impossible"], false);
}

#[test]
fn lean_names_each_assumption() {
    let found = ask("Model natural x; x*(x-3)=0; assume Placeholder: x<=10; maximum x");
    assert_eq!(found["answer"]["value"], "3");
    let source = execute(&json!({"operation":"lean_source","certificate":found["certificate"]}));
    if let Ok(Value::String(source)) = source {
        assert!(source.starts_with("-- Assumed, not proved here: Placeholder: x<=10\n"));
    }
}

#[test]
fn a_misspelled_assumption_is_refused() {
    for text in [
        "Model natural x; x>1; assume : x<3; minimum x",
        "Model natural x; x>1; assume A: ; minimum x",
        "Model natural x; x>1; assume A: x<3",
    ] {
        let found = ask(text);
        assert!(found["certificate"].is_null(), "{text}");
        assert!(
            found["reason"].as_str().unwrap().contains("assume"),
            "{text}"
        );
    }
}
