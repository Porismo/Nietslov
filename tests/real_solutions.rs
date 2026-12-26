//! Every real solution of equations and comparisons in one unknown, against
//! solutions that are known from how each question was made.
use nietslov::{
    execute,
    goal::{discover, Answer, Certificate, DEFAULT_BUDGET},
    lean, Rational,
};
use num_traits::ToPrimitive;
use serde_json::{json, Value};

fn solved(q: &str) -> Certificate {
    let d = discover(q, DEFAULT_BUDGET);
    let c = d
        .certificate
        .unwrap_or_else(|| panic!("{q}: {:?}", d.reason));
    assert!(c.verify(), "{q}");
    assert_eq!(discover(q, d.work).certificate.unwrap().answer, c.answer);
    assert!(discover(q, d.work - 1).certificate.is_none(), "{q}");
    c
}

fn reason(q: &str) -> String {
    let d = discover(q, DEFAULT_BUDGET);
    assert!(d.certificate.is_none(), "{q}");
    d.reason.unwrap()
}

/// Compare the solutions, their order and their intervals with real numbers.
fn check(q: &str, expected: &[f64]) {
    let c = solved(q);
    let Answer::RealRoots { roots, .. } = &c.answer else {
        panic!("{q}: {:?}", c.answer)
    };
    assert_eq!(roots.len(), expected.len(), "{q}: {roots:?}");
    for (root, x) in roots.iter().zip(expected) {
        let near = |s: &str| s.parse::<Rational>().unwrap().to_f64().unwrap();
        let (lo, hi) = (near(&root.value.lower), near(&root.value.upper));
        assert!(lo <= hi && lo <= x + 1e-9 && x - 1e-9 <= hi, "{q}: {x}");
        assert!(hi - lo < 1e-5, "{q}: {lo} {hi}");
        let coefficients = root.value.polynomial.iter().map(|c| near(c));
        let powers = (0..).map(|k| x.powi(k));
        let sum: f64 = coefficients.zip(powers).map(|(c, p)| c * p).sum();
        assert!(sum.abs() < 1e-6, "{q}: {x}");
    }
}

#[test]
fn products_of_known_factors() {
    for p in -2i32..=2 {
        for q in [2i32, 3, 5, 6] {
            let root = f64::from(q).sqrt();
            let mut all = vec![-root, f64::from(p), root];
            all.sort_by(f64::total_cmp);
            // The last factor is positive everywhere.
            let text = format!("Solve (x-({p}))*(x^2-{q})*(x^2+x+1)^2=0 over the reals");
            check(&text, &all);
            let cube = f64::from(q).cbrt() - f64::from(p);
            check(&format!("Solve (x+({p}))^3={q} over the reals"), &[cube]);
        }
    }
}

#[test]
fn sums_of_distances_on_a_line() {
    for a in -2..=1 {
        for b in a + 1..=3 {
            for c in 0..=7 {
                let text = format!("Solve abs(x-({a}))+abs(x-({b}))={c} over the reals");
                match c - (b - a) {
                    0 => assert_eq!(reason(&text), "infinitely many solutions"),
                    ..0 => check(&text, &[]),
                    _ => check(
                        &text,
                        &[f64::from(a + b - c) / 2.0, f64::from(a + b + c) / 2.0],
                    ),
                }
            }
        }
    }
}

#[test]
fn minima_maxima_and_quotients() {
    for a in -3..=3 {
        for c in -2..=3 {
            let text = format!("Solve max(x,{a}-x)={c} over the reals");
            let ends = [f64::from((a - c).min(c)), f64::from((a - c).max(c))];
            match 2 * c - a {
                ..0 => check(&text, &[]),
                0 => check(&text, &ends[..1]),
                _ => check(&text, &ends),
            }
            // The divisor cancels, but its zero still has no value.
            let text = format!("Solve (x^2-({a})^2)/(x-({a}))={c} over the reals");
            match c == 2 * a {
                true => check(&text, &[]),
                false => check(&text, &[f64::from(c - a)]),
            }
        }
    }
    check(
        "Solve min(x^2,3-x)=2 over the reals",
        &[-std::f64::consts::SQRT_2],
    );
    check(
        "Solve min(x,2*x,5)=max(x-1,-4) over the reals",
        &[-1.0, 6.0],
    );
}

#[test]
fn comparisons_and_more_equations_choose_among_the_solutions() {
    let cos = |d: f64| 2.0 * d.to_radians().cos();
    let three = "x^3-3*x+1=0";
    check(
        &format!("Solve {three} over the reals"),
        &[cos(160.0), cos(80.0), cos(40.0)],
    );
    check(&format!("Solve {three}; x>1 over the reals"), &[cos(40.0)]);
    check(
        &format!("Solve {three}; x<=1; x>=0 over the reals"),
        &[cos(80.0)],
    );
    check(&format!("Solve {three}; x^2>4 over the reals"), &[]);
    let two = std::f64::consts::SQRT_2;
    check("Solve x^2=2; x^3=2*x; x>-1 over the reals", &[two]);
    check("Solve x^2=2; x^3=2*x over the reals", &[-two, two]);
    check("Solve x^4=4; x^3=2*x; x^5=4*x over the reals", &[-two, two]);
    let none = solved("Solve x^2=2; x^3=3*x over the reals");
    assert_eq!(none.answer, Answer::Empty);
    for q in [
        "Solve x>1 over the reals",
        "Solve x^2+y^2=0; x>0 over the reals",
        "Solve x^2=2; x>1 over the integers",
        "Solve x^2=2; x>1",
    ] {
        assert!(!reason(q).is_empty(), "{q}");
    }
}

#[test]
fn complex_solutions_are_not_left_out() {
    assert_eq!(reason("Solve x^2+1=0"), "unresolved factor");
    assert_eq!(reason("Solve (x^2-2)*(x^2+x+1)=0"), "unresolved factor");
    check("Solve x^2+1=0 over the reals", &[]);
    check("Solve (x^2-2)*(x-1)=0", &[-(2f64.sqrt()), 1.0, 2f64.sqrt()]);
}

#[test]
fn declarations_ask_the_same() {
    let ask = |domain: &str, rows: Value| {
        let m = json!({"version": 1, "unknowns": {"x": domain}, "constraints": rows, "goal": {"solve": "x"}});
        let r = execute(&json!({"operation": "manifest", "manifest": m})).unwrap();
        let roots = r["answer"]["roots"].as_array().unwrap().iter();
        json!(roots
            .map(|r| r["value"].get("closed").unwrap_or(&r["value"]))
            .collect::<Vec<_>>())
    };
    assert_eq!(
        ask("real", json!(["x^2=2"])),
        json!(["-sqrt(2)", "sqrt(2)"])
    );
    assert_eq!(ask("real", json!(["x^2=2", "x>0"])), json!(["sqrt(2)"]));
    assert_eq!(ask("positive", json!(["x^2=2"])), json!(["sqrt(2)"]));
    assert_eq!(ask("nonnegative", json!(["x^3=x"])), json!(["0", "1"]));
    assert_eq!(ask("positive", json!(["x^3=x"])), json!(["1"]));
    assert_eq!(ask("real", json!(["abs(x-1)=2*x"])), json!(["1/3"]));
}

#[test]
fn whole_solutions_stay_known_beside_irrational_ones() {
    let answer = |q: &str| json!(solved(q).answer);
    let one = answer("Solve (x-1)*(x^2-2)=0 over the integers");
    assert_eq!(one["values"], json!(["1"]));
    assert_eq!(one["rest"], json!(["-2", "0", "1"]));
    // This has a root modulo every prime, but no whole one.
    let none = answer("Solve (x^2-2)*(x^2-3)*(x^2-6)=0 over the integers");
    assert_eq!(none["values"], json!([]));
    // Every root is whole or a fraction, so nothing is left.
    assert_eq!(
        answer("Solve (2*x-1)*(x-3)=0 over the integers")["rest"],
        json!(null)
    );
    let high = answer("Solve x^14=x^12 over the integers");
    assert_eq!(high["values"], json!(["-1", "0", "1"]));

    let c = solved("Solve (x-1)*(x^2-2)=0 over the integers");
    for (field, v) in [
        ("rest", json!(null)),
        ("rest", json!(["-3", "0", "1"])),
        ("rest", json!(["2", "0", "-1"])),
        ("values", json!([])),
        ("values", json!(["1", "2"])),
        ("factors", json!([])),
    ] {
        let mut bad = json!(c);
        bad["answer"][field] = v;
        let bad: Certificate = serde_json::from_value(bad).unwrap();
        assert!(!bad.verify(), "{field}");
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn lean_proves_that_these_are_all_solutions() {
    for q in [
        "Solve x^5=x+1 over the reals",
        "Solve (x-1)*(x^2-2)=0",
        "Solve ((x+1)^2-3)^2=0",
        "Solve abs(t^2-7)=abs(t) over the reals",
        "Solve abs(x)+abs(x-2)+abs(x-5)=8 over the reals",
        "Solve abs(x-1)+abs(x-4)=2 over the reals",
        "Solve (x^2-1)/(x-1)=2 over the reals",
        "Solve 1/x+1/(x+1)=1 over the reals",
        "Solve max(x,1/x)=2 over the reals",
        "Solve min(x^2,3-x)=2 over the reals",
        "Solve max(x,0,x-3)=2 over the reals",
        "Solve x^3=3*x-1; x>1 over the reals",
        "Solve x^2+1=0 over the reals",
        "Solve (x-1)*(x^2-2)=0 over the integers",
        "Solve (x^2-2)*(x^2-3)*(x^2-6)=0 over the integers",
        "Solve (2*x-1)*(x+3)*(x^2-5*x+5)=0 over the integers",
        "Solve x^2+x+1=0 over the integers",
    ] {
        assert!(lean::verify_goal(&solved(q)).unwrap(), "{q}");
    }
}
