use nietslov::{
    goal::{discover, Answer, BoundProof, Resources, DEFAULT_BUDGET},
    lean,
};

const Q: &str = "Model real a,b,x,y; minimum (a*x-4)^2+(a*y+3)^2+(b*x-6)^2+(b*y-8)^2";

#[test]
fn an_attained_loss_can_still_be_suboptimal() {
    let r = discover(Q, DEFAULT_BUDGET);
    let mut c = r.certificate.unwrap();
    assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == "25"));
    assert!(c
        .verify_with_resources(Resources::with_work(r.work))
        .unwrap());
    assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
    assert!(discover(Q, 1).certificate.is_none());
    if let Answer::Bound { value, example, .. } = &mut c.answer {
        *value = "100".into();
        for (x, q) in [("a", "1"), ("b", "0"), ("x", "4"), ("y", "-3")] {
            example.insert(x.into(), q.into());
        }
    }
    assert!(!c.verify());
}
#[test]
fn keep_all_product_pairs_and_the_original_domain() {
    let witness = discover(Q, DEFAULT_BUDGET).certificate.unwrap();
    for q in [
        Q.replace("b*y", "b*x"),
        Q.replace("b*y", "x*y"),
        Q.replace("+(b*x-6)^2", ""),
        Q.replace("minimum", "a>0; minimum"),
        Q.replace("minimum", "maximum"),
    ] {
        let mut changed = witness.clone();
        changed.problem = q;
        assert!(!changed.verify())
    }
}

#[test]
fn the_pairing_must_extend_across_the_whole_rectangle() {
    let q =
        "Model real a,b,c,d,e,f,g,h; minimum (a*e+b*f-3)^2+(a*g+b*h)^2+(c*e+d*f)^2+(c*g+d*h-5)^2";
    let c = discover(q, DEFAULT_BUDGET).certificate.unwrap();
    assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == "0"));
    let mut changed = c;
    changed.problem = q.replace("c*g+d*h", "c*h+d*g");
    assert!(!changed.verify());
}

/// How far this table is from the product of two tables with this many columns,
/// as a question with the given objective.
fn nearest(table: &[&[&str]], r: usize, objective: impl Fn(&str) -> String) -> String {
    let names = |a: &str, n: usize| {
        let of = |i: usize| (0..r).map(move |k| format!("{a}{i}{k}"));
        (0..n).map(|i| of(i).collect()).collect::<Vec<Vec<_>>>()
    };
    let (rows, columns) = (names("u", table.len()), names("w", table[0].len()));
    let mut squares = vec![];
    for (v, line) in rows.iter().zip(table) {
        for (w, t) in columns.iter().zip(*line) {
            let product = v.iter().zip(w).map(|(a, b)| format!("{a}*{b}"));
            squares.push(format!(
                "({}-({t}))^2",
                product.collect::<Vec<_>>().join("+")
            ));
        }
    }
    let all = rows.concat().join(",") + "," + &columns.concat().join(",");
    format!("Model real {all}; {}", objective(&squares.join("+")))
}

#[test]
#[ignore = "requires pinned Lean"]
fn the_nearest_table_has_a_lean_proof() {
    let least = |own: &str| format!("minimum {own}");
    for (q, value) in [
        // Two widths are the same at the cut.
        (
            nearest(
                &[
                    &["1", "1", "1", "1"],
                    &["2", "-2", "2", "-2"],
                    &["1", "1", "-1", "-1"],
                ],
                2,
                least,
            ),
            "4",
        ),
        // More columns than rows, fractions, a factor and a number added.
        (
            nearest(
                &[
                    &["1", "2", "0", "0"],
                    &["2", "1", "0", "0"],
                    &["0", "0", "1/2", "0"],
                ],
                2,
                |own| format!("maximum 5-({own})*2/3"),
            ),
            "29/6",
        ),
        // The widths are irrational, and so is the best value.
        (
            nearest(
                &[&["2", "1", "0"], &["1", "2", "1"], &["0", "1", "2"]],
                2,
                least,
            ),
            "6 + -4*sqrt(2)",
        ),
        // The table is such a product itself, with a direction to spare.
        (nearest(&[&["2", "0"], &["0", "1/2"]], 3, least), "0"),
    ] {
        let mut c = discover(&q, DEFAULT_BUDGET).certificate.unwrap();
        let Answer::Bound {
            value: own, proof, ..
        } = &c.answer
        else {
            panic!("{q}")
        };
        assert!(matches!(proof, BoundProof::Rank { .. }), "{q}");
        assert_eq!(own, value, "{q}");
        assert!(lean::verify_goal(&c).unwrap(), "{q}");
        if let Answer::Bound { proof, .. } = &mut c.answer {
            *proof = BoundProof::Rank { cut: "100".into() };
        }
        if value != "0" {
            assert!(c.lean_source().is_err(), "{q}");
        }
    }
}
