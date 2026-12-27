use nietslov::goal::{discover, Answer, Certificate, DEFAULT_BUDGET};

fn check(q: &str) -> Certificate {
    let d = discover(q, DEFAULT_BUDGET);
    let c = d
        .certificate
        .unwrap_or_else(|| panic!("{q}: {:?}", d.reason));
    assert_eq!(c.problem, q);
    assert!(c.verify());
    assert_eq!(discover(q, d.work).certificate.unwrap().answer, c.answer);
    assert!(discover(q, d.work - 1).certificate.is_none());
    c
}

#[test]
fn cancellation_needs_a_guard_and_a_witness() {
    let mut c = check("Model positive x,y,z,t; x*y=z; x*t=z^2; find t-y*z");
    assert!(matches!(&c.answer,Answer::Determined{value,..} if value=="0"));
    c.problem = c.problem.replace("positive", "real");
    assert!(!c.verify());
    assert!(discover(&c.problem, DEFAULT_BUDGET).certificate.is_none());
    assert!(discover(
        "Model positive x,y,z,t; x*y=z; x*t=z^2; x=0; find t-y*z",
        DEFAULT_BUDGET
    )
    .certificate
    .is_none());
}

#[test]
fn the_image_must_cover_both_signs_and_every_reciprocal_choice() {
    let mut c = check("Image b given a^2+b^2+c^2=101; a*b+b*c=54; a*c=8");
    let Answer::Image { values, examples } = &mut c.answer else {
        panic!()
    };
    assert_eq!(values, &["-9", "-6", "6", "9"]);
    values.pop();
    examples.pop();
    assert!(!c.verify());
    assert!(c.lean_source().is_err());
}

#[test]
fn powers_of_the_observation_depend_on_each_other() {
    for (q, expected) in [
        // Four numbers with given symmetric sums, paired in three ways.
        (
            "Image x*y+z*w given x+y+z+w=10; x*y+x*z+x*w+y*z+y*w+z*w=35; x*y*z+x*y*w+x*z*w+y*z*w=50; x*y*z*w=24",
            vec!["10", "11", "14"],
        ),
        // The second equation and the third fix a square, the first the rest.
        (
            "Image a*c given a^2+b^2+c^2=21; a*b+b*c=10; a*c=4",
            vec!["4"],
        ),
        // Every value needs its own assignment.
        (
            "Image p*q given (p-1)*(p-2)*(p-3)=0; (q-5)*(q+7)=0",
            vec!["-21", "-14", "-7", "5", "10", "15"],
        ),
        // The square of the sum would be 9 and 11.
        (
            "Image x*y given x+y+z=3; x^2+y^2+z^2=1; x*y+y*z+z*x=5",
            vec![],
        ),
    ] {
        let c = check(q);
        let Answer::Image { values, .. } = &c.answer else {
            panic!("{q}")
        };
        assert_eq!(values, &expected, "{q}");
        for change in 0..4 {
            let mut bad = c.clone();
            let Some(proof) = &mut bad.projection else {
                continue;
            };
            let Answer::Image { values, examples } = &mut bad.answer else {
                panic!("{q}")
            };
            match change {
                0 => {
                    let used = proof.multipliers.iter_mut().find(|m| !m.is_empty());
                    used.unwrap()[0].1 = "12345/7".into();
                }
                1 => proof.positive_factor = ["1", "0", "1"].map(String::from).into(),
                // One value more, with the point of another one.
                2 => {
                    values.push("999".into());
                    examples.push(examples.first().cloned().unwrap_or_default());
                }
                _ if values.is_empty() => continue,
                _ => examples[0].clear(),
            }
            assert!(!bad.verify(), "{q} {change}");
        }
    }
    // Irrational values, and points with complex coordinates only.
    for q in [
        "Image z^2 given x^2+y^2+z^2=1; x*y+y*z=2; x*z=3",
        "Image x given x+y=1; x*y=-1",
        "Image x^2+y given x^2=2; y=3*x",
        "Image x given x^3=2",
    ] {
        assert!(discover(q, DEFAULT_BUDGET).certificate.is_none(), "{q}");
    }
}

#[test]
fn a_factor_without_a_real_root_leaves_one_value() {
    for q in [
        "Image x given (x-1)*(x^2+x+1)=0; x>0",
        "Image x given (x-1)*(x^4-3*x+4)=0; x!=2",
    ] {
        let c = check(q);
        assert!(
            matches!(&c.answer, Answer::Image { values, .. } if values == &["1"]),
            "{q}"
        );
        assert!(c.lean_source().is_err());
    }
    // This factor has a real root on each side of zero.
    let q = "Image x given (x-1)*(x^4-3*x-4)=0; x>-1";
    assert!(discover(q, DEFAULT_BUDGET).certificate.is_none());
    // Without a declared domain the complex solutions count.
    let q = "Image x given (x-1)*(x^2+x+1)=0";
    assert!(discover(q, DEFAULT_BUDGET).certificate.is_none());
}

#[test]
fn isolated_cubes_survive_a_change_in_coordinate_order() {
    for vars in ["a,b,c", "c,b,a", "b,a,c"] {
        let q = format!("Model real {vars}; a!=0; a^3+b^2+c=-4; a^3-b^2-c=-12; a*b=4; find a+b+c");
        let c = check(&q);
        assert!(matches!(c.answer,Answer::Determined{value,..} if value=="-4"));
    }
}
