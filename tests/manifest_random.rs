//! Averages over random unknowns and constant terms. The controls pair up
//! factors, list outcomes or integrate, and share no step with the averages.
use nietslov::{
    goal::{Answer, Resources},
    manifest::Manifest,
    Rational,
};
use serde_json::{json, Value};

#[path = "common/proofs.rs"]
mod proofs;

fn read(mut body: Value) -> Manifest {
    body["version"] = json!(1);
    Manifest::from_value(&body).unwrap()
}
fn ask(body: Value) -> String {
    let m = read(body);
    let found = m.discover(20_000_000).unwrap();
    let proof = found
        .certificate()
        .unwrap_or_else(|| panic!("{m:?} {:?}", found.result.reason));
    let used = Resources::with_work(found.result.work);
    let short = Resources::with_work(used.work - 1);
    assert!(proof.verify_against(&m, Some(used)).unwrap());
    assert!(proof.verify_against(&m, Some(short)).is_err());
    assert!(m
        .discover_with_resources(short)
        .unwrap()
        .certificate()
        .is_none());
    let mut changed = proof.clone();
    changed.proof.answer = Answer::Value { value: "-7".into() };
    assert!(!changed.verify_against(&m, None).unwrap());
    match proof.proof.answer {
        Answer::Value { value } => value,
        Answer::Count { count } => count,
        other => panic!("{other:?}"),
    }
}
fn average(unknowns: Value, f: &str) -> String {
    ask(json!({"unknowns":unknowns,"goal":{"expectation":f}}))
}
fn refuse(body: Value) -> String {
    let mut body = body;
    body["version"] = json!(1);
    match Manifest::from_value(&body) {
        Ok(m) => m.compile().unwrap_err(),
        Err(e) => e,
    }
}

/// Every way to pair up the factors gives the product of their covariances.
fn pairings(factors: &[usize], covariance: &[[i64; 3]; 3]) -> i64 {
    let Some((&first, rest)) = factors.split_first() else {
        return 1;
    };
    let mut total = 0;
    for i in 0..rest.len() {
        let mut left = rest.to_vec();
        let other = left.remove(i);
        total += covariance[first][other] * pairings(&left, covariance);
    }
    total
}

#[test]
fn normal_averages_count_pairings() {
    // x, y and z are sums of independent parts, so they depend on each other.
    let parts = json!({"a":{"normal":{"mean":0,"variance":1}},"b":{"normal":{"mean":0,"variance":2}},"c":{"normal":{"mean":0,"variance":3}}});
    let names = ["(a+b)", "(b-c)", "(a+2*c)"];
    let covariance = [[3, 2, 1], [2, 5, -6], [1, -6, 13]];
    for factors in [
        vec![0, 1],
        vec![0, 1, 2],
        vec![0, 0, 1, 2],
        vec![0, 1, 1, 1, 2, 2],
        vec![0, 0, 1, 1, 2, 2],
    ] {
        let f = factors.iter().map(|&i| names[i]).collect::<Vec<_>>();
        let expected = pairings(&factors, &covariance).to_string();
        assert_eq!(average(parts.clone(), &f.join("*")), expected);
    }
    // A mean and a fraction.
    let x = json!({"x":{"normal":{"mean":"1/2","variance":"3/4"}}});
    assert_eq!(average(x, "x^2"), "1");
}

#[test]
fn uniform_averages_are_integrals() {
    let u = json!({"x":{"uniform":[-1,"1/2"]},"y":{"uniform":[0,3]}});
    for f in ["x", "x^3*y^2", "(x-y)^4+x", "(1+x+y)^5"] {
        let integral = format!("integral(integral({f},x,-1,1/2),y,0,3)/(3/2*3)");
        let expected = ask(json!({"goal":{"evaluate":integral}}));
        assert_eq!(average(u.clone(), f), expected, "{f}");
    }
}

#[test]
fn a_law_can_be_a_table_of_averages() {
    // Fair signs, listed as a finite space.
    let tables = json!({"m":{"indices":["k"],"rules":[{"value":"(1+(-1)^k)/2"}]}});
    for f in [
        "(e(1)+e(2)+e(3)+e(4))^4",
        "(e(1)+2*e(2)-e(3))^6+e(4)",
        "e(1)*e(2)",
    ] {
        let law = json!({"tables":tables,"unknowns":{"e":{"type":"function","from":"1..4","to":{"moments":"m"}}},"goal":{"expectation":f}});
        let list = json!({"unknowns":{"e":{"type":"function","from":"1..4","to":[-1,1]}},"goal":{"expectation":f}});
        assert_eq!(ask(law), ask(list), "{f}");
    }
    let wrong = json!({"m":{"indices":["k"],"rules":[{"value":"k+2"}]}});
    let e =
        refuse(json!({"tables":wrong,"unknowns":{"x":{"moments":"m"}},"goal":{"expectation":"x"}}));
    assert_eq!(e, "m(0) must be 1");
    let e = refuse(json!({"unknowns":{"x":{"moments":"m"}},"goal":{"expectation":"x"}}));
    assert_eq!(e, "unknown table m");
}

#[test]
fn matrices_have_independent_entries() {
    // The square of the determinant pairs equal permutations only.
    let square = |n: usize, symmetric: bool| json!({"M":{"type":"matrix","rows":n,"columns":n,"symmetric":symmetric,"domain":{"normal":{"mean":0,"variance":1}}}});
    for (n, factorial) in [(1, "1"), (2, "2"), (3, "6"), (4, "24")] {
        assert_eq!(average(square(n, false), "det(M)^2"), factorial);
    }
    // ab-c^2 with one c. Its square averages to 1-0+3.
    assert_eq!(average(square(2, true), "det(M)^2"), "4");
    assert_eq!(average(square(3, false), "trace(M)^2"), "3");
    let both = json!({"unknowns":square(2, false),"goal":{"evaluate":"expectation(det(M)^4)-expectation(det(M)^2)^2"}});
    // Write the determinant as ad-bc: E(ad-bc)^4 = 2*9+6*1 = 24.
    assert_eq!(ask(both), "20");
}

#[test]
fn constant_terms_count_walks_and_words() {
    // Closed walks on the square grid, one list of steps at a time.
    fn closed(x: i32, y: i32, steps: u32) -> u64 {
        if steps == 0 {
            return u64::from(x == 0 && y == 0);
        }
        [(1, 0), (-1, 0), (0, 1), (0, -1)]
            .iter()
            .map(|(a, b)| closed(x + a, y + b, steps - 1))
            .sum()
    }
    for n in [2, 4, 6] {
        let f = format!("coefficient(coefficient((x^2*y+y+x*y^2+x)^{n},x,{n}),y,{n})");
        let expected = closed(0, 0, n).to_string();
        assert_eq!(ask(json!({"goal":{"evaluate":f}})), expected);
    }
    // The sum over all powers is the value at one.
    let all = "sum(k in 0..12: coefficient((x^2+3*x+1)^6,x,k))";
    assert_eq!(ask(json!({"goal":{"evaluate":all}})), "15625");
}

#[test]
fn unsupported_laws_and_places_are_refused() {
    let normal = json!({"x":{"normal":{"mean":0,"variance":1}}});
    for (unknowns, goal) in [
        (
            json!({"x":{"normal":{"mean":0,"variance":-1}}}),
            json!({"expectation":"x"}),
        ),
        (
            json!({"x":{"normal":{"mean":0}}}),
            json!({"expectation":"x"}),
        ),
        (json!({"x":{"uniform":[1,1]}}), json!({"expectation":"x"})),
        (json!({"x":{"uniform":[2,1]}}), json!({"expectation":"x"})),
        (json!({"x":{"uniform":[0,1,2]}}), json!({"expectation":"x"})),
        (
            json!({"x":{"normal":{"mean":"y","variance":1}}}),
            json!({"expectation":"x"}),
        ),
        (json!({"x":{"poisson":1}}), json!({"expectation":"x"})),
        (normal.clone(), json!({"evaluate":"x"})),
        (normal.clone(), json!({"evaluate":"x-expectation(x)"})),
        (normal.clone(), json!({"evaluate":"expectation(x^2)+y"})),
        (normal.clone(), json!({"expectation":"1/x"})),
        (normal.clone(), json!({"expectation":"abs(x)"})),
        (normal.clone(), json!({"expectation":"x^-2"})),
        (normal.clone(), json!({"maximum":"x"})),
        (normal.clone(), json!({"probability":"x>0"})),
        (
            json!({"x":{"uniform":[0,1]},"n":"0..3"}),
            json!({"expectation":"n*x"}),
        ),
    ] {
        let e = refuse(json!({"unknowns":unknowns,"goal":goal}));
        assert!(!e.is_empty() && !e.contains("budget"), "{e}");
    }
    let bound = json!({"unknowns":normal,"constraints":["x>0"],"goal":{"expectation":"x"}});
    assert!(refuse(bound).contains("random unknowns take no constraints"));
}

#[test]
fn long_expansions_stop_at_the_limits() {
    let x = |k: usize| format!("x{k}");
    let names: Vec<_> = (0..12).map(x).collect();
    let laws: serde_json::Map<_, _> = names
        .iter()
        .map(|n| (n.clone(), json!({"uniform":[0,1]})))
        .collect();
    let f = format!("({})^12", names.join("+"));
    let m = read(json!({"unknowns":laws,"goal":{"expectation":f}}));
    let short = m.discover(100_000).unwrap();
    assert!(short.certificate().is_none());
    assert_eq!(short.result.reason.as_deref(), Some("budget exhausted"));
    assert_eq!(m.compile().unwrap_err(), "expression limit");
    let small = read(json!({"unknowns":{"x":{"uniform":[0,1]}},"goal":{"expectation":"x^2"}}));
    let none = Resources {
        table_bytes: 1,
        ..Resources::default()
    };
    let stopped = small.discover_with_resources(none).unwrap();
    assert_eq!(
        stopped.result.reason.as_deref(),
        Some("table budget exhausted")
    );
    let third: Rational = Rational::new(1.into(), 3.into());
    assert_eq!(
        ask(json!({"unknowns":{"x":{"uniform":[0,1]}},"goal":{"expectation":"x^2"}})),
        third.to_string()
    );
}

/// Several laws, one of them given by a table, and several averages.
fn exported() -> Vec<Value> {
    let moments = json!({"m":{"indices":["k"],"rules":[{"where":"k=0","value":1},
        {"where":"k%2=1","value":0},{"value":"(k-1)*m(k-2)/2"}]}});
    let laws = json!({"x":{"moments":"m"},"y":{"normal":{"mean":"1/3","variance":2}},
        "u":{"uniform":[-1,"1/2"]}});
    let matrix = json!({"M":{"type":"matrix","rows":3,"columns":3,
        "domain":{"normal":{"mean":0,"variance":1}}},"u":{"uniform":[0,1]}});
    [
        json!({"unknowns":matrix,"goal":{"expectation":"(det(M)+u)^2"}}),
        json!({"tables":moments,"unknowns":laws,
            "goal":{"evaluate":"expectation(x^4*y-u)/expectation((u+x)^2)-m(4)*expectation(y)^2"}}),
        json!({"unknowns":{"x":{"uniform":[0,1]}},"goal":{"expectation":"5"}}),
    ]
    .map(|mut body| {
        body["version"] = json!(1);
        proofs::solved(&proofs::manifest(body))
    })
    .into()
}

#[test]
fn a_proof_speaks_about_every_mean_with_these_laws() {
    let of = exported();
    let source = proofs::source(&of[1]).unwrap();
    for part in [
        "/-- The laws of the random unknowns. x 0 is x. x 1 is y. x 2 is u. -/\n",
        "  .given [1, 0, 1/2, 0, 3/4],\n  .normal (1/3) (2),\n  .uniform (-1) (1/2)]\n",
        "(E : ((Nat → K) → K) → K) (mean : Mean laws E) :\n    ",
        "E (fun x => ",
    ] {
        assert!(source.contains(part), "{part}{source}");
    }
    for mut c in of {
        proofs::answer(&mut c)["value"] = json!("8/3");
        assert_eq!(proofs::source(&c).unwrap_err(), "answer does not follow");
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_accepts_averages_and_rejects_altered_ones() {
    exported().iter().for_each(proofs::certified);
    let c = exported().remove(2);
    let source = proofs::source(&c).unwrap();
    proofs::rejects(&source, "= (5 : K) := by", "= (6 : K) := by");
    let c = proofs::solved(&proofs::manifest(json!({"version":1,
        "unknowns":{"x":{"uniform":[0,1]}},"goal":{"expectation":"x^2-x"}})));
    let source = proofs::source(&c).unwrap();
    assert!(proofs::accepts(&source));
    proofs::rejects(&source, ".uniform (0) (1)", ".uniform (0) (2)");
}
