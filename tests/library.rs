//! Shared definitions: what a question takes from a file, what it keeps for
//! itself, and what is refused.
use nietslov::{
    execute,
    library::{self, Library},
    manifest::Manifest,
};
use serde_json::{json, Value};
use std::process::Command;

fn file(body: Value) -> Library {
    let mut body = body;
    body["title"] = json!("A test file");
    Library::from_value(&body).unwrap()
}
fn construct(problem: &str, include: Value) -> Result<Value, String> {
    execute(&json!({"operation":"construct","problem":problem,"include":include}))
}
fn manifest(body: Value, include: Value) -> Result<Value, String> {
    let mut body = body;
    body["version"] = json!(1);
    execute(&json!({"operation":"manifest","manifest":body,"include":include}))
}

#[test]
fn every_shipped_file_is_listed_with_its_words() {
    let all = library::shipped();
    let names: Vec<_> = all.iter().map(|(name, _)| *name).collect();
    assert_eq!(
        names,
        [
            "curves",
            "diagrams",
            "maps",
            "quantities",
            "relations",
            "shapes",
            "units"
        ]
    );
    let listed = execute(&json!({"operation":"library"})).unwrap();
    let mut seen = std::collections::BTreeSet::new();
    for ((name, file), row) in all.iter().zip(listed["files"].as_array().unwrap()) {
        assert_eq!(
            (&row["name"], &row["title"]),
            (&json!(name), &json!(file.title))
        );
        assert_eq!(row["defines"], json!(file.defines()));
        // One word has one meaning in all files.
        assert!(file
            .defines()
            .into_iter()
            .all(|w| seen.insert(w.to_string())));
        let read = execute(&json!({"operation":"library","name":name})).unwrap();
        assert_eq!(Library::from_value(&read).unwrap(), *file);
    }
    assert!(execute(&json!({"operation":"library","name":"../units"})).is_err());
}

#[test]
fn a_question_takes_what_it_uses_and_replays_without_the_file() {
    let p = "Theory R:Rectangle; R.area=21; R.height=3; find R.width";
    assert!(construct(p, json!([])).unwrap()["certificate"].is_null());
    let r = construct(p, json!(["shapes"])).unwrap();
    assert_eq!(r["answer"]["value"], "7");
    let c = &r["certificate"];
    let text = c["problem"].as_str().unwrap();
    assert!(text.contains("type Rectangle(") && !text.contains("Circle"));
    let replay = json!({"operation":"verify","certificate":c});
    assert_eq!(execute(&replay).unwrap()["valid"], true);

    let q = json!({"goal":{"evaluate":"rooted_maps(3,1)"}});
    assert!(manifest(q.clone(), json!([])).is_err());
    let r = manifest(q.clone(), json!(["maps"])).unwrap();
    assert_eq!(r["answer"]["value"], "20");
    let tables = r["certificate"]["manifest"]["tables"].as_object().unwrap();
    assert_eq!(tables.keys().collect::<Vec<_>>(), ["rooted_maps"]);
    // The question alone, the question with the file, and nothing at all.
    let ask = |extra: Value| {
        let mut args = json!({"operation":"verify","certificate":r["certificate"]});
        args.as_object_mut()
            .unwrap()
            .extend(extra.as_object().unwrap().clone());
        execute(&args).unwrap()
    };
    let mut question = q;
    question["version"] = json!(1);
    assert_eq!(ask(json!({}))["binding"], "enclosed_only");
    let with = json!({"manifest":question,"include":["maps"]});
    assert_eq!(ask(with)["valid"], true);
    // A complete declaration gains nothing from its own file.
    let mut whole = Manifest::from_value(&r["certificate"]["manifest"]).unwrap();
    let before = whole.clone();
    whole.include(&[Library::shipped("maps").unwrap()]).unwrap();
    assert_eq!(whole, before);
}

#[test]
fn a_word_of_the_question_never_changes_a_file() {
    let own = json!({"indices":["d","t","l","p"],"rules":[{"value":7}]});
    // Used by the question alone, the word keeps the question's meaning.
    let q = json!({"tables":{"marks":own},"goal":{"evaluate":"plane_curves(4)+marks(1,1,1,1)"}});
    let r = manifest(q, json!(["curves"])).unwrap();
    assert_eq!(r["answer"]["value"], "627");
    // Here the rules of the file need their own meaning of it.
    let goal = json!({"evaluate":"space_curves(1,4,0)"});
    for (kind, value) in [
        ("tables", own),
        ("given", json!(3)),
        ("definitions", json!({"value":"3"})),
        ("unknowns", json!("0..3")),
    ] {
        let mut q = json!({"goal":goal});
        q[kind] = json!({"marks":value});
        let e = manifest(q, json!(["curves"])).unwrap_err();
        assert!(e.contains("uses marks, which the question defines"), "{e}");
    }
    // Repeating a definition of the file does not change what it needs.
    let curves = Library::shipped("curves").unwrap();
    let table = |name: &str| json!(curves.tables[name]);
    let mut q = json!({"goal":goal,"tables":{"marks":table("marks")}});
    let r = manifest(q.clone(), json!(["curves"])).unwrap();
    assert_eq!(r["answer"]["value"], "2");
    q["tables"]["splits"] = json!({"indices":["d","t","a"],"rules":[{"value":0}]});
    let e = manifest(q.clone(), json!(["curves"])).unwrap_err();
    assert!(e.contains("uses splits, which the question defines"), "{e}");
    // The same in a text. The file measures a pole by its own span.
    let ropes = json!([{"title":"Ropes","statements":["unit span","unit pole=3 span",
        "type Rope(whole:nonnegative span,cut:nonnegative span)=whole=2*cut"]}]);
    let r = construct(
        "Measure R:Rope; R.whole=2 pole; find R.cut in span",
        ropes.clone(),
    )
    .unwrap();
    assert_eq!(r["answer"]["value"], "3");
    for unit in ["unit span=1/2 m", "unit span=1/2 m; unit pole=3 span"] {
        let own = format!("Measure {unit}; R:Rope; R.whole=2 pole; find R.cut in span");
        let e = construct(&own, ropes.clone()).unwrap_err();
        assert!(e.contains("uses span, which the question defines"), "{e}");
    }
    let all = "Measure unit span; unit pole=2 span; \
        type Rope(whole:nonnegative span,cut:nonnegative span)=whole=2*cut; \
        R:Rope; R.whole=2 pole; find R.cut in span";
    let r = construct(all, ropes).unwrap();
    assert_eq!(r["answer"]["value"], "2");
}

#[test]
fn files_agree_or_are_refused() {
    let one = json!({"title":"One","tables":{"f":{"indices":["n"],"rules":[{"value":"n+1"}]}}});
    let two = json!({"title":"Two","tables":{"f":{"indices":["n"],"rules":[{"value":"n+2"}]}}});
    let q = json!({"goal":{"evaluate":"f(1)"}});
    let r = manifest(q.clone(), json!([one, one])).unwrap();
    assert_eq!(r["answer"]["value"], "2");
    let e = manifest(q, json!([one, two])).unwrap_err();
    assert!(e.contains("define f in two ways"), "{e}");
    // An unused disagreement does not matter.
    assert!(manifest(json!({"goal":{"evaluate":"2+3"}}), json!([one, two])).is_ok());
    // Given values and definitions work like tables.
    let body = json!({"given":{"n":4},"definitions":{"steps":{"value":"sum(i in 1..n: i)"}}});
    let mut m = Manifest::from_value(&json!({"version":1,"goal":{"evaluate":"steps"}})).unwrap();
    m.include(&[file(body)]).unwrap();
    assert_eq!(
        m.compile().unwrap(),
        "Evaluate (((1)+(2)+(3)+(4)))".to_string()
    );
}

#[test]
fn a_request_names_files_and_never_opens_them() {
    for bad in [
        json!("units"),
        json!(["unit"]),
        json!(["/etc/hosts"]),
        json!(["library/units.json"]),
        json!([3]),
        json!([{"statements":["unit m"]}]),
        json!([{"title":"T","statements":["let x"]}]),
        json!([{"title":"T","statements":["unit a; unit b"]}]),
        json!([{"title":"T","path":"units.json"}]),
    ] {
        assert!(construct("Evaluate 2+3", bad.clone()).is_err(), "{bad}");
    }
    // Endless definitions end like any other rule.
    let circle = json!([{"title":"T","definitions":{"a":{"value":"b"},"b":{"value":"a"}}}]);
    assert!(manifest(json!({"goal":{"evaluate":"a"}}), circle).is_err());
}

#[test]
fn the_command_line_reads_a_file_by_its_path() {
    let dir = std::env::temp_dir().join(format!("nietslov-library-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("f.json");
    let body = json!({"title":"One","tables":{"f":{"indices":["n"],"rules":[{"value":"n+1"}]}}});
    std::fs::write(&path, body.to_string()).unwrap();
    let question = dir.join("q.json");
    let q = json!({"version":1,"goal":{"evaluate":"f(1)"}});
    std::fs::write(&question, q.to_string()).unwrap();
    let run = |include: &str| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_nietslov"));
        c.arg("manifest")
            .arg(&question)
            .args(["--include", include]);
        let out = c.output().unwrap();
        (
            out.status.success(),
            serde_json::from_slice(&out.stdout).unwrap_or(Value::Null),
        )
    };
    let (ok, reply) = run(path.to_str().unwrap());
    assert!(ok);
    assert_eq!(reply["answer"]["value"], "2");
    assert!(!run("units.json").0 && !run("nothing").0);
    std::fs::remove_dir_all(&dir).unwrap();
}
