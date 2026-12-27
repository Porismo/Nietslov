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
fn no_relaxed_distances_or_misplaced_selectors() {
    let p = model(14, 3, Some(12));
    let mut cert = discover(&p, DEFAULT_BUDGET).certificate.unwrap();
    for q in [
        p.replace("b0*3*b1<=", "b0*3*b2<="),
        p.replace("(x1-x0)^2", "(x1-y0)^2"),
        p.replace("b0*3*b1<=", "b0*2*b1<="),
        model(14, 2, Some(13)),
        p.replace("b1=b1^2", "b1=b1^3"),
    ] {
        assert_ne!(p, q);
        cert.problem = q;
        assert_ne!(cert.verify_with_resources(Resources::default()), Ok(true));
    }
}

#[test]
fn a_margin_holds_only_as_recorded() {
    // Seven points with cosines at most -1/3 in space: four count.
    let p = model(7, 8, None);
    let cert = discover(&p, DEFAULT_BUDGET).certificate.unwrap();
    assert_eq!(cert.verify_with_resources(Resources::default()), Ok(true));
    let text = serde_json::to_value(&cert).unwrap();
    let averages = &text["answer"]["proof"]["squares"]["averages"];
    assert_eq!(averages["chosen"]["count"], 4);
    let margin = averages["chosen"]["margin"].as_str().unwrap().to_string();
    let refused = |change: &dyn Fn(&mut serde_json::Value)| {
        let mut t = text.clone();
        change(&mut t);
        let c: nietslov::goal::Certificate = serde_json::from_value(t).unwrap();
        assert_ne!(c.verify_with_resources(Resources::default()), Ok(true));
    };
    fn chosen(t: &mut serde_json::Value) -> &mut serde_json::Value {
        &mut t["answer"]["proof"]["squares"]["averages"]["chosen"]
    }
    refused(&|t| chosen(t)["margin"] = format!("2*({margin})").into());
    refused(&|t| chosen(t)["margin"] = "0".into());
    refused(&|t| chosen(t)["count"] = 5.into());
    refused(&|t| chosen(t)["count"] = 3.into());
    refused(&|t| chosen(t)["margin"] = "1+sqrt(2)".into());
    // No point at all would claim that one alone breaks the rows.
    refused(&|t| {
        chosen(t)["count"] = 0.into();
        t["answer"]["value"] = "0".into();
        for i in 0..7 {
            t["answer"]["example"][format!("b{i}")] = "0".into();
        }
    });
    refused(&|t| t["answer"]["value"] = "23".into());
    refused(&|t| t["answer"]["example"]["b0"] = "1".into());
    refused(&|t| t["answer"]["proof"]["squares"]["squares"] = serde_json::json!([]));
    // The weight of a chosen point changes the value, of another one not.
    for (weight, holds) in [("+7*b6", false), ("maximum 1*b0+", true)] {
        let mut c = cert.clone();
        c.problem = p.replace(weight, &weight.replace(['1', '7'], "2"));
        assert_ne!(c.problem, p);
        let valid = c.verify_with_resources(Resources::default()) == Ok(true);
        assert_eq!(valid, holds, "{weight}");
    }
}

/// The same question with the unknowns renamed in reverse and the rows in
/// reverse order.
fn shuffled(p: &str) -> String {
    let (head, rest) = p.split_once("; ").unwrap();
    let (rows, goal) = rest.rsplit_once("; ").unwrap();
    let names: Vec<&str> = head.trim_start_matches("Model real ").split(',').collect();
    let n = names.len();
    let rename = |s: &str| {
        let (mut out, mut word) = (String::new(), String::new());
        for ch in s.chars().chain([' ']) {
            if ch.is_ascii_alphanumeric() {
                word.push(ch);
                continue;
            }
            match names.iter().position(|x| *x == word) {
                Some(k) => out += &format!("w{}", n - 1 - k),
                None => out += &word,
            }
            word.clear();
            out.push(ch);
        }
        out.pop();
        out
    };
    let mut rows: Vec<String> = rows.split("; ").map(rename).collect();
    rows.reverse();
    let all: Vec<String> = (0..n).map(|k| format!("w{k}")).collect();
    format!(
        "Model real {}; {}; {}",
        all.join(","),
        rows.join("; "),
        rename(goal)
    )
}

#[test]
fn renamed_and_shuffled_choices_keep_their_value() {
    // Antipodes only: two of six count.
    for (n, c, value) in [(7, 8, "22"), (6, 12, "11")] {
        let p = shuffled(&model(n, c, None));
        let c = discover(&p, DEFAULT_BUDGET).certificate.unwrap();
        assert_eq!(c.verify_with_resources(Resources::default()), Ok(true));
        let Answer::Bound { value: got, .. } = &c.answer else {
            panic!()
        };
        assert_eq!(got, value, "{p}");
    }
}

#[test]
fn a_fixed_unknown_keeps_the_value_only_if_the_example_meets_it() {
    // The heaviest point is among the four that count, and the points may
    // turn until one coordinate is zero.
    for row in ["b6=1", "x2=0"] {
        let p = model(7, 8, None).replacen("; ", &format!("; {row}; "), 1);
        let c = discover(&p, DEFAULT_BUDGET).certificate.unwrap();
        assert_eq!(c.verify_with_resources(Resources::default()), Ok(true));
        let Answer::Bound { value, .. } = &c.answer else {
            panic!()
        };
        assert_eq!(value, "22", "{row}");
        // The lightest point is not among them, and no point is that long.
        for other in ["b0=1", "x2=2"] {
            let mut c = c.clone();
            c.problem = p.replace(row, other);
            assert_ne!(c.verify_with_resources(Resources::default()), Ok(true));
            let d = discover(&c.problem, DEFAULT_BUDGET).certificate;
            let same = d
                .as_ref()
                .map(|d| &d.answer)
                .is_some_and(|a| matches!(a, Answer::Bound { value, .. } if value == "22"));
            assert!(!same, "{other}");
        }
    }
}

#[test]
fn a_row_that_always_holds_changes_nothing() {
    let p = model(7, 8, None).replacen("; ", "; y3^2+1>0; ", 1);
    let c = discover(&p, DEFAULT_BUDGET).certificate.unwrap();
    assert_eq!(c.verify_with_resources(Resources::default()), Ok(true));
    let Answer::Bound { value, .. } = &c.answer else {
        panic!()
    };
    assert_eq!(value, "22");
    // A row that no point meets is not left out.
    let mut c = c.clone();
    c.problem = p.replace("y3^2+1>0", "y3^2+1<0");
    assert_ne!(c.verify_with_resources(Resources::default()), Ok(true));
}

/// Choose among n unit points in four dimensions, chosen ones 60 degrees or
/// more apart, at most `most` of them. Point i counts i + 1.
fn four(n: usize, most: Option<usize>) -> String {
    let mut vars = vec![];
    let mut rows = vec![];
    let mut terms = vec![];
    for i in 0..n {
        let p: Vec<String> = (0..4).map(|k| format!("p{i}_{k}")).collect();
        rows.push(
            p.iter()
                .map(|x| format!("{x}^2"))
                .collect::<Vec<_>>()
                .join("+")
                + "=1",
        );
        rows.push(format!("b{i}=b{i}^2"));
        terms.push(format!("{}*b{i}", i + 1));
        for j in 0..i {
            let d: Vec<String> = (0..4).map(|k| format!("(p{i}_{k}-p{j}_{k})^2")).collect();
            rows.push(format!("{}>=b{i}*b{j}", d.join("+")));
        }
        vars.extend(p);
        vars.push(format!("b{i}"));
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
fn points_that_lie_tightly_are_found_all_together() {
    // 24 fit, and only all together: a search for 22 of them ends short.
    for (n, most, value) in [(25, Some(24), "324"), (24, None, "300")] {
        let p = four(n, most);
        let c = discover(&p, DEFAULT_BUDGET).certificate.unwrap();
        assert_eq!(c.verify_with_resources(Resources::default()), Ok(true));
        let Answer::Bound {
            value: got,
            example,
            ..
        } = &c.answer
        else {
            panic!()
        };
        assert_eq!(got, value);
        assert_eq!(example["b0"], if n == 25 { "0" } else { "1" });
        // Neither a larger value nor room for one point fewer holds.
        let mut more = c.clone();
        if let Answer::Bound { value, .. } = &mut more.answer {
            *value = (value.parse::<usize>().unwrap() + 1).to_string();
        }
        assert_ne!(more.verify_with_resources(Resources::default()), Ok(true));
        if let Some(most) = most {
            let mut fewer = c.clone();
            fewer.problem = p.replace(&format!("<={most}"), &format!("<={}", most - 1));
            assert_ne!(fewer.problem, p);
            assert_ne!(fewer.verify_with_resources(Resources::default()), Ok(true));
        }
    }
}
