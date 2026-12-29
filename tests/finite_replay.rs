use nietslov::{
    execute,
    goal::{
        discover_with_resources, Answer, Certificate, FinitePlan, FiniteStep, LinePart, Resources,
    },
    manifest::Manifest,
};
use serde_json::json;

fn min_work(cert: &Certificate, upper: usize) -> usize {
    assert_eq!(
        cert.verify_with_resources(Resources::with_work(upper)),
        Ok(true)
    );
    let (mut lo, mut hi) = (0usize, upper);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if cert.verify_with_resources(Resources::with_work(mid)) == Ok(true) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

#[test]
fn guided_replay_skips_witness_reconstruction_and_rejects_suboptimal_examples() {
    let problem = "Space x0,x1,x2,x3,x4,x5,x6,x7 in 0..1; where x0+x1+x2+x3=2 & x4+x5+x6+x7=2 & x0+x4<=1 & x1+x5<=1 & x2+x6<=1 & x3+x7<=1; minimizer 9*x0+2*x1+7*x2+4*x3+5*x4+8*x5+1*x6+6*x7";
    let limits = Resources::with_work(100_000);
    let d = discover_with_resources(problem, limits);
    let cert = d.certificate.expect("missing minimizer certificate");
    let Answer::Extremum { value, example, .. } = &cert.answer else {
        panic!("expected extremum answer");
    };
    assert_eq!(value, "12");
    assert!(cert.finite.is_some());

    let guided = min_work(&cert, d.work);
    let mut legacy = cert.clone();
    legacy.finite = None;
    let unguided = min_work(&legacy, d.work);
    assert!(guided < unguided, "guided={guided} unguided={unguided}");

    // Feasible but suboptimal point with matching suboptimal value must be rejected.
    let mut suboptimal = cert.clone();
    let mut bad_example = example.clone();
    // x0=1, x2=1, x5=1, x7=1 -> 9 + 7 + 8 + 6 = 30 (feasible, suboptimal)
    for (k, v) in [
        ("x0", "1"),
        ("x1", "0"),
        ("x2", "1"),
        ("x3", "0"),
        ("x4", "0"),
        ("x5", "1"),
        ("x6", "0"),
        ("x7", "1"),
    ] {
        bad_example.insert(k.into(), v.into());
    }
    suboptimal.answer = Answer::Extremum {
        value: "30".into(),
        example: bad_example,
        identity: None,
    };
    assert_eq!(suboptimal.verify_with_resources(limits), Ok(false));

    // Infeasible point must be rejected.
    let mut infeasible = cert.clone();
    if let Answer::Extremum { example, .. } = &mut infeasible.answer {
        example.insert("x0".into(), "1".into());
        example.insert("x4".into(), "1".into());
    }
    assert_eq!(infeasible.verify_with_resources(limits), Ok(false));

    // Claimed value better than true optimum must be rejected.
    let mut too_low = cert.clone();
    if let Answer::Extremum { value, .. } = &mut too_low.answer {
        *value = "11".into();
    }
    assert_eq!(too_low.verify_with_resources(limits), Ok(false));
}

#[test]
fn guided_replay_validates_line_orders_and_step_structure() {
    let problem = "Space draw p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13 from 1..14; where p0<p1 & p1>p2 & p2<p3 & p3>p4 & p4<p5 & p5>p6 & p6<p7 & p7>p8 & p8<p9 & p9>p10 & p10<p11 & p11>p12 & p12<p13; count";
    let limits = Resources::with_work(200_000);
    let d = discover_with_resources(problem, limits);
    let cert = d.certificate.expect("missing alternating count");
    let plan = cert.finite.as_ref().expect("expected finite plan");
    assert!(
        plan.steps
            .iter()
            .any(|s| matches!(s, FiniteStep::Line { parts } if !parts.is_empty())),
        "expected line plan, got {plan:?}"
    );
    let guided = min_work(&cert, d.work);
    let mut legacy = cert.clone();
    legacy.finite = None;
    let unguided = min_work(&legacy, d.work);
    assert!(guided < unguided, "guided={guided} unguided={unguided}");

    // Tampered plans must all be rejected cleanly (never panic or accept).
    let tampered_plans = [
        FinitePlan { steps: vec![] },
        FinitePlan {
            steps: vec![FiniteStep::Direct],
        },
        FinitePlan {
            steps: vec![FiniteStep::Added { apart: false }],
        },
        FinitePlan {
            steps: vec![FiniteStep::Line { parts: vec![] }],
        },
        FinitePlan {
            steps: vec![FiniteStep::Line {
                parts: vec![LinePart::Order {
                    vars: vec![0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
                }],
            }],
        },
        FinitePlan {
            steps: vec![FiniteStep::Line {
                parts: vec![LinePart::Order {
                    vars: vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 999],
                }],
            }],
        },
        FinitePlan {
            steps: vec![FiniteStep::Line {
                parts: vec![LinePart::Blocks { cap: 1024 }],
            }],
        },
        FinitePlan {
            steps: vec![plan.steps[0].clone(), FiniteStep::Direct],
        },
    ];
    for bad in tampered_plans {
        let mut c = cert.clone();
        c.finite = Some(bad);
        assert_eq!(c.verify_with_resources(limits), Ok(false));
    }
}

#[test]
fn guided_replay_preserves_manifest_wire_and_legacy_compatibility() {
    let m = Manifest::from_value(&json!({
        "version": 1,
        "given": {"V": "1..4"},
        "unknowns": {"color": {"type": "function", "from": "subsets(V,2)", "to": [0, 1]}},
        "constraints": [{
            "forall": {"T": "subsets(V,3)"},
            "require": "not all_equal(e in subsets(T,2): color(e))"
        }],
        "goal": {"count": "color"}
    }))
    .unwrap();
    let d = m.discover(100_000).unwrap();
    let cert = d.certificate().unwrap();
    assert!(cert.proof.finite.is_some());
    assert_eq!(cert.verify_against(&m, None), Ok(true));

    // Legacy certificate JSON without `finite` still verifies cleanly.
    let mut raw = serde_json::to_value(&cert).unwrap();
    raw["proof"].as_object_mut().unwrap().remove("finite");
    let verdict = execute(&json!({
        "operation": "verify",
        "manifest": m,
        "certificate": raw,
    }))
    .unwrap();
    assert_eq!(verdict["valid"], true);

    // Lean source export still works with `finite` present.
    let source = execute(&json!({
        "operation": "lean_source",
        "manifest": m,
        "certificate": cert,
    }))
    .unwrap();
    assert!(source.as_str().unwrap().contains("theorem certified"));

    // Non-finite certificate rejects an attached `finite` plan via wire API.
    let alg = execute(&json!({
        "operation": "construct",
        "problem": "Determine (r+s)^2 given r+s=13"
    }))
    .unwrap();
    let mut bad = alg["certificate"].clone();
    bad["finite"] = json!({"steps": [{"way": "direct"}]});
    let rejected = execute(&json!({
        "operation": "verify",
        "certificate": bad,
    }))
    .unwrap();
    assert_eq!(rejected["valid"], false);
}
