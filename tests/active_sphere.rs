use nietslov::goal::{discover, Answer, Resources, DEFAULT_BUDGET};

/// Choose among n points at distance 3^(1/2) from the origin. Two chosen
/// points are at least c^(1/2) apart, and point i counts i + 1. `most` states
/// a published limit on their number.
fn model(n: usize, c: usize, most: Option<usize>) -> String {
    let mut vars = vec![];
    let mut rows = vec![];
    let mut terms = vec![];
    for i in 0..n {
        vars.extend([
            format!("x{i}"),
            format!("y{i}"),
            format!("z{i}"),
            format!("b{i}"),
        ]);
        rows.push(format!("3=x{i}^2+y{i}^2+z{i}^2"));
        rows.push(format!("b{i}=b{i}^2"));
        terms.push(format!("{}*b{i}", i + 1));
        for j in 0..i {
            rows.push(format!(
                "b{j}*{c}*b{i}<=(x{i}-x{j})^2+(y{j}-y{i})^2+(z{i}-z{j})^2"
            ));
        }
    }
    if let Some(most) = most {
        let all: Vec<_> = (0..n).map(|i| format!("b{i}")).collect();
        rows.push(format!("{}<={most}", all.join("+")));
    }
    format!(
        "Model real {}; {}; maximum {}",
        vars.join(","),
        rows.join("; "),
        terms.join("+")
    )
}

#[test]
#[ignore = "waits for the rule about chosen points"]
fn a_contact_theorem_is_given_only_when_needed() {
    for (n, c, k, given) in [
        (12, 3, 12, false),
        (14, 3, 12, true),
        (14, 6, 6, false),
        (7, 8, 4, false),
        (5, 13, 1, false),
    ] {
        let r = discover(&model(n, c, given.then_some(k)), DEFAULT_BUDGET);
        let mut cert = r.certificate.unwrap();
        assert_eq!(cert.verify_with_resources(Resources::default()), Ok(true));
        let Answer::Bound { value, example, .. } = &mut cert.answer else {
            panic!()
        };
        assert_eq!(*value, (n - k + 1..=n).sum::<usize>().to_string());
        assert_eq!(example["b0"], if n == k { "1" } else { "0" });
        example.insert("x0".into(), "9".into());
        assert_ne!(cert.verify_with_resources(Resources::default()), Ok(true));
    }
    // Without the theorem nothing is proved.
    let open = discover(&model(14, 3, None), DEFAULT_BUDGET);
    assert!(open.certificate.is_none());
}

#[test]
#[ignore = "waits for the rule about chosen points"]
fn no_relaxed_distances_or_misplaced_selectors() {
    let p = model(14, 3, Some(12));
    let mut cert = discover(&p, DEFAULT_BUDGET).certificate.unwrap();
    for q in [
        p.replace("b0*3*b1<=", "b0*3*b2<="),
        p.replace("(x1-x0)^2", "(x1-y0)^2"),
        p.replace("b0*3*b1<=", "b0*2*b1<="),
        model(14, 2, Some(12)),
        p.replace("b1=b1^2", "b1=b1^3"),
    ] {
        assert_ne!(p, q);
        cert.problem = q;
        assert_ne!(cert.verify_with_resources(Resources::default()), Ok(true));
    }
}
