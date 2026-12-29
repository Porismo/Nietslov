//! Curves, maps and layered boxes. The first two come from rules in shared
//! files, the last from conditions on whole numbers.
use nietslov::{
    goal::{Answer, Resources},
    library::Library,
    manifest::Manifest,
};
use serde_json::{json, Value};

fn decl(mut body: Value, file: Option<&str>) -> Manifest {
    body["version"] = json!(1);
    let mut input = Manifest::from_value(&body).unwrap();
    if let Some(name) = file {
        input.include(&[Library::shipped(name).unwrap()]).unwrap();
    }
    input
}
fn test(d: &Manifest, answer: &str) {
    let r = d.discover(20_000_000).unwrap();
    let mut c = r
        .certificate()
        .unwrap_or_else(|| panic!("{d:?} {:?}", r.result.reason));
    let v = match &c.proof.answer {
        Answer::Value { value } => value,
        Answer::Count { count } => count,
        _ => panic!(),
    };
    assert_eq!(v, answer);
    assert!(c
        .verify_against(d, Some(Resources::with_work(r.result.work)))
        .unwrap());
    let short = Resources::with_work(r.result.work - 1);
    assert!(c.verify_against(d, Some(Resources::with_work(0))).is_err());
    let mut legacy = c.clone();
    legacy.proof.finite = None;
    assert!(legacy.verify_against(d, Some(short)).is_err());
    assert!(d
        .discover_with_resources(short)
        .unwrap()
        .certificate()
        .is_none());
    c.proof.answer = Answer::Count { count: "-1".into() };
    assert!(!c.verify_against(d, None).unwrap());
}
fn table(file: &str, entry: &str, answer: &str) {
    test(
        &decl(json!({"goal":{"evaluate":entry}}), Some(file)),
        answer,
    );
}

#[test]
fn homogeneous_incidence_and_marked_domains() {
    // Two lines meet four lines in space. One plane curve of each low degree.
    table("curves", "space_curves(1,4,0)", "2");
    table("curves", "space_curves(2,8,0)", "92");
    table("curves", "space_curves(3,0,6)", "1");
    for (d, n) in [(1, "1"), (2, "1"), (3, "12"), (4, "620")] {
        table("curves", &format!("plane_curves({d})"), n);
    }
    table("curves", "marked_curves(6)", "34");
}

// Every curve of degree four in four-space through seven points is the one
// rational normal curve. The rules hold in any dimension when written out.
#[test]
fn two_ways_to_split_a_curve_agree() {
    let input: Value = serde_json::from_str(include_str!("enumeration.json")).unwrap();
    for (case, answer) in [("normal_curve", "1"), ("lines_in_five_space", "14")] {
        test(&decl(input[case].clone(), None), answer);
    }
}

#[test]
fn include_hyperplane_sections_and_multiple_covers() {
    let input: Value = serde_json::from_str(include_str!("enumeration.json")).unwrap();
    for case in ["two_cubics", "two_cubics_in_a_hyperplane"] {
        test(&decl(input[case].clone(), None), "1053");
    }
}

#[test]
fn symmetric_and_unrestricted_boxes() {
    let layers = |top: u32| {
        json!({"unknowns":{"h":{"type":"function","from":["1..2","1..2"],"to":format!("0..{top}")}},
        "constraints":[{"forall":{"i":"1..1","j":"1..2"},"require":"h(i,j)>=h(i+1,j)"},
        {"forall":{"i":"1..2","j":"1..1"},"require":"h(i,j)>=h(i,j+1)"}],"goal":{"count":"h"}})
    };
    test(&decl(layers(2), None), "20");
    // The same boxes as cells, alike under every exchange of two axes.
    test(
        &decl(
            json!({"given":{"I":"1..2"},"unknowns":{"c":{"type":"function","from":["I","I","I"],"to":"0..1"}},
            "constraints":[{"forall":{"i":"I","j":"I","k":"I"},"require":"c(i,j,k)=c(j,i,k)"},
            {"forall":{"i":"I","j":"I","k":"I"},"require":"c(i,j,k)=c(i,k,j)"},
            {"forall":{"i":"1..1","j":"I","k":"I"},"require":"c(i,j,k)>=c(i+1,j,k)"}],"goal":{"count":"c"}}),
            None,
        ),
        "5",
    );
    // A plane box needs one row of falling heights.
    test(
        &decl(
            json!({"unknowns":{"h":{"type":"function","from":"1..3","to":"0..4"}},
            "constraints":[{"forall":{"i":"1..2"},"require":"h(i)>=h(i+1)"}],"goal":{"count":"h"}}),
            None,
        ),
        "35",
    );
    table("maps", "unrooted_maps(2,1)", "1");
}

#[test]
fn unknowns_and_wrong_dimension_are_not_answers() {
    // The closed names for these domains are gone.
    for gone in [
        json!({"domain":{"curves":{"projective_space":3,"genus":0,"degree":1}},"constraints":["irreducible"]}),
        json!({"domain":{"cellular_maps":{"edges":3,"genus":0,"orientable":true}},"constraints":["connected"]}),
        json!({"domain":{"ideals":{"product":[2,2,2]}}}),
    ] {
        let goal = json!({"version":1,"goal":{"measure":gone}});
        assert!(Manifest::from_value(&goal).is_err());
    }
    // Too few or too many conditions leave no isolated curves, so the count is
    // zero by the first rule and never a guess.
    table("curves", "space_curves(2,7,0)", "0");
    // A file does not lend a name to a question that does not include it.
    let bare = decl(json!({"goal":{"evaluate":"plane_curves(3)"}}), None);
    assert!(bare.compile().is_err());
    assert!(Library::shipped("mapz").is_err());
}
