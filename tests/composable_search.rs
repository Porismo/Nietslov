use nietslov::{
    execute,
    goal::{discover, discover_with_resources, Answer, BoundDirection, BoundIdentity, Resources},
    lean, Rational,
};
use serde_json::json;

#[path = "common/worked.rs"]
mod worked;

const RECIP: &str = "Count 1/a+1/b+1/c+1/d+1/e+1/f=1 over positive integers";
const VARIABLE: &str = "Model real a,b,c,d,e; a>0; b>0; c>0; d>0; a+b+c+d+e>0; find a+b+c+d+e";
const CONTROL: &str = "Model real x,y; x^2+y^2=41; x*y=20; x>0; minimum x^3+y^3";

#[test]
fn reciprocal_sections_recover_multiplicity_and_follow_resources() {
    let mut budget = Resources::with_work(20_000_000);
    budget.workers = std::num::NonZeroUsize::new(1);
    let d = discover_with_resources(RECIP, budget);
    assert!(d.resources.unwrap().peak_table_bytes > 0);
    let c = d.certificate.unwrap();
    assert!(matches!(&c.answer,Answer::Count{count} if count=="2025462"));
    assert!(c.verify_with_resources(budget).unwrap());
    let source = c.lean_source_with_resources(budget).unwrap();
    assert!(source.contains("l.length = 2025462"));
    let mut changed = c.clone();
    changed.answer = Answer::Count { count: "0".into() };
    assert!(!changed.verify_with_resources(budget).unwrap());
    let mut short = budget;
    short.work = d.work - 1;
    assert!(c.verify_with_resources(short).is_err());
    assert!(discover_with_resources(RECIP, short).certificate.is_none());
    budget.table_bytes = 0;
    for workers in [1, 3] {
        budget.workers = std::num::NonZeroUsize::new(workers);
        let direct = discover_with_resources(RECIP, budget);
        assert_eq!(direct.resources.unwrap().peak_table_bytes, 0);
        assert_eq!(direct.certificate.unwrap().answer, c.answer);
    }
    let repeated = "Count 1/x+1/x+1/y+1/z=1 over positive integers";
    assert!(discover(repeated, 2000).certificate.is_none());
    // The last three terms would have to add up to zero.
    let fixed = "Count 1/x+1/y+1/z+1/w=1; x=1 over positive integers";
    let c = discover(fixed, 2000).certificate.unwrap();
    assert!(matches!(&c.answer,Answer::Count{count} if count=="0"));
    assert!(c.verify());
}

#[test]
fn open_values_and_constants_under_a_weaker_condition() {
    let wide="Model real a,b,c,d,e,f,g,h,j; a>0; b>0; c>0; d>0; a+b+c+d+e+f+g+h+j>=0; find a+b+c+d+e+f+g+h+j";
    for open in [VARIABLE, wide] {
        let d = discover(open, 200_000);
        assert!(d.certificate.is_none() && d.counterexample.is_some());
    }
    for mode in ["minimum", "maximum"] {
        let text = CONTROL.replace("minimum", mode);
        let c = discover(&text, 200_000).certificate.unwrap();
        assert!(c.verify());
        assert!(
            matches!(&c.answer,Answer::Extremum{identity:Some(BoundIdentity::Critical),value,..} if value=="189")
        );
        // With both signs allowed the value is no longer constant. The least
        // one changes and the greatest one does not.
        let mut bad = c.clone();
        bad.problem = text.replace("x>0", "x!=0");
        assert_eq!(bad.verify(), mode == "maximum");
        let c = discover(&bad.problem, 200_000).certificate.unwrap();
        let expected = ["189", "-189"][usize::from(mode == "minimum")];
        assert!(
            matches!(&c.answer,Answer::Extremum{identity:Some(BoundIdentity::Critical),value,..} if value==expected)
        );
        assert!(c.verify());
    }
}

#[test]
#[ignore = "requires Lean 4.37.1"]
fn constant_proofs_cover_both_directions() {
    for mode in ["minimum", "maximum"] {
        let c = discover(&CONTROL.replace("minimum", mode), 200_000)
            .certificate
            .unwrap();
        assert!(lean::verify_goal(&c).unwrap());
    }
}

#[test]
fn partial_bounds_never_impersonate_answers() {
    let p = "Space a,b,c,d,e,f,g,h,j in [-1,1]; minimum (a*b+c*d+e*f)^2+(g*h+j)^2";
    let d = discover(p, 4);
    assert!(d.certificate.is_none());
    let mut b = d.partial.unwrap();
    // Three signs never add up to zero.
    assert_eq!(b.value, "1");
    assert!(b.verify(4).unwrap());
    assert!(b.verify(0).is_err());
    let request = json!({"operation":"verify","certificate":b,"budget":{"work":4}});
    assert_eq!(execute(&request).unwrap()["scope"], "bound");
    b.direction = BoundDirection::Upper;
    assert!(!b.verify(128).unwrap());
    b.direction = BoundDirection::Lower;
    b.problem = p.replace("[-1,1]", "[0,1]");
    assert!(!b.verify(128).unwrap());
    b.problem = p.into();
    b.value = "2".into();
    assert!(!b.verify(128).unwrap());
    // It says nothing about a question for all values or for one side only.
    for goal in ["find", "sum", "maximum"] {
        b.value = "0".into();
        b.problem = p.replace("minimum", goal);
        assert!(!b.verify(128).unwrap());
    }
    let top = p.replace("minimum ", "maximum 3-(") + ")";
    let b = discover(&top, 4).partial.unwrap();
    assert_eq!(
        (b.direction, b.value.as_str()),
        (BoundDirection::Upper, "2")
    );
    assert!(b.verify(4).unwrap());
}

#[test]
fn a_value_that_no_point_reaches_is_proved_as_a_bound() {
    use BoundDirection::{Lower, Upper};
    for (p, direction, value, open, closed) in [
        ("Model positive x,y; x*y=1; minimum x", Lower, "0", "", ""),
        ("Model real x,y; minimum x^2+(x*y-1)^2", Lower, "0", "", ""),
        (
            "Model real x; x<2; maximum x^3-x",
            Upper,
            "6",
            "x<2",
            "x<=2",
        ),
        (
            "Model positive a,b; a+b=1; maximum 7*a^2+7*b^2",
            Upper,
            "7",
            "positive",
            "nonnegative",
        ),
        (
            "Model real x,y,z; x*z>1; minimum x^2+y^2+z^2",
            Lower,
            "2",
            ">1",
            ">=1",
        ),
    ] {
        let d = discover(p, 1 << 16);
        assert!(d.certificate.is_none() && d.reason.is_some(), "{p}");
        let b = d.partial.unwrap();
        assert_eq!((b.direction, b.value.as_str()), (direction, value), "{p}");
        assert!(b.verify(4096).unwrap() && b.verify(0).is_err());
        let request = json!({"operation":"verify","certificate":b});
        assert_eq!(execute(&request).unwrap()["scope"], "bound");
        let mut bad = vec![b.clone(); 4];
        bad[0].value = if direction == Lower { "9" } else { "-9" }.into();
        bad[1].direction = if direction == Lower { Upper } else { Lower };
        bad[2].problem = p.replace("Model", "Model real other; Model");
        bad[3].squares.as_mut().unwrap().hidden.push("1".into());
        assert!(bad.iter().all(|b| !b.verify(4096).unwrap_or(false)), "{p}");
        // With its boundary the same model has an answer.
        if !open.is_empty() {
            let c = discover(&p.replace(open, closed), 1 << 16)
                .certificate
                .unwrap();
            assert_eq!(json!(c.answer)["value"], value);
        }
    }
}

#[test]
fn asymmetric_terms_and_wrong_attainment_are_rejected() {
    for name in ["least-permanent", "commutator-of-two-matrices"] {
        let v = execute(&worked::request(name)).unwrap();
        let mut c: nietslov::goal::Certificate =
            serde_json::from_value(v["certificate"].clone()).unwrap();
        assert!(c.verify());
        let mut bad = c.clone();
        let Answer::Bound { value, example, .. } = &mut bad.answer else {
            panic!("missing bound");
        };
        *example.values_mut().next().unwrap() = "123".into();
        let value: Rational = value.parse().unwrap();
        assert!(!bad.verify());
        // Another constant moves the value, and the old proof with it.
        c.problem.push_str("+1");
        assert!(!c.verify());
        let mut next = worked::request(name);
        next["problem"] = json!(c.problem);
        let next = execute(&next).unwrap();
        let expected = (value + Rational::from_integer(1.into())).to_string();
        assert_eq!(next["answer"]["value"], expected);
    }
}

#[test]
fn one_exchange_halves_a_count_only_when_digits_tell_positions_apart() {
    let names = "a,b,c,d,e,f,g,h,j";
    let encode = |s: &str| {
        s.split(',')
            .fold("0".to_owned(), |x, y| format!("({x}*5+{y})"))
    };
    let p = format!(
        "Space {names} in 1..5; let w={}; where max({names})=5 & w<={}; count",
        encode(names),
        encode("b,a,c,d,e,f,g,h,j")
    );
    let boundary = |n| 5u64.pow(n) - 4u64.pow(n);
    let mut c = discover(&p, 4096).certificate.unwrap();
    // The choices with a=b are counted once, the others in pairs.
    let half = ((boundary(9) + boundary(8)) / 2).to_string();
    assert_eq!(c.answer, Answer::Count { count: half });
    assert!(c.verify());
    // Visit every choice of the changed questions.
    let count = |domain: [u64; 5], base: u64, order: [usize; 9]| {
        let code = |x: &[u64; 9], at: [usize; 9]| at.iter().fold(0, |n, &i| n * base + x[i]);
        let choices = (0..5usize.pow(9)).map(|mut n| {
            std::array::from_fn(|_| {
                let v = domain[n % 5];
                n /= 5;
                v
            })
        });
        choices
            .filter(|x: &[u64; 9]| {
                x.contains(&5) && code(x, std::array::from_fn(|i| i)) <= code(x, order)
            })
            .count()
            .to_string()
    };
    let swap = [1, 0, 2, 3, 4, 5, 6, 7, 8];
    for (changed, count) in [
        (p.replace("*5", "*2"), count([1, 2, 3, 4, 5], 2, swap)),
        (
            p.replace("1..5", "[1,1,3,4,5]"),
            count([1, 1, 3, 4, 5], 5, swap),
        ),
        (
            p.replace(&encode("b,a,c,d,e,f,g,h,j"), &encode("b,c,a,d,e,f,g,h,j")),
            count([1, 2, 3, 4, 5], 5, [1, 2, 0, 3, 4, 5, 6, 7, 8]),
        ),
    ] {
        let d = discover(&changed, 100_000).certificate.unwrap();
        assert_eq!(d.answer, Answer::Count { count });
        c.problem = changed;
        assert_eq!(c.verify(), c.answer == d.answer);
    }
}

/// The least last mark if all gaps differ, except the listed pairs.
fn marks(n: usize, free: &[[(usize, usize); 2]]) -> u64 {
    fn place(x: &mut Vec<u64>, n: usize, free: &[[(usize, usize); 2]], best: &mut u64) {
        if x.len() == n {
            *best = x[n - 1];
            return;
        }
        for v in x[x.len() - 1] + 1..*best {
            x.push(v);
            let gaps: Vec<_> = (0..x.len())
                .flat_map(|j| (0..j).map(move |i| (j, i)))
                .collect();
            let sound = gaps.iter().enumerate().all(|(k, &p)| {
                gaps[..k].iter().all(|&q| {
                    x[p.0] - x[p.1] != x[q.0] - x[q.1]
                        || free.contains(&[p, q])
                        || free.contains(&[q, p])
                })
            });
            if sound {
                place(x, n, free, best);
            }
            x.pop();
        }
    }
    let mut best = 64;
    place(&mut vec![0], n, free, &mut best);
    best
}

#[test]
fn a_small_last_mark_leaves_a_finite_question() {
    // Every natural coordinate is below the last one, so that a bound on the
    // least value bounds them all.
    let text = |n: usize, free: &[[(usize, usize); 2]]| {
        let vars = (0..n).map(|i| format!("z{i}")).collect::<Vec<_>>();
        let mut facts = vec![format!("Model natural {}", vars.join(","))];
        let mut gaps = vec![];
        for j in 1..n {
            facts.push(format!("{}<{}", vars[j - 1], vars[j]));
            for i in 0..j {
                for &(k, l) in &gaps {
                    if !free.contains(&[(j, i), (k, l)]) {
                        facts.push(format!("z{j}-z{i}!=z{k}-z{l}"));
                    }
                }
                gaps.push((j, i));
            }
        }
        format!("{}; minimum z{}", facts.join("; "), n - 1)
    };
    let free = [[(5, 4), (4, 3)], [(3, 2), (1, 0)], [(4, 3), (1, 0)]];
    for (n, free) in [
        (6, &free[..0]),
        (6, &free[..1]),
        (6, &free),
        (7, &free[..0]),
    ] {
        let least = marks(n, free);
        let q = text(n, free);
        let mut c = discover(&q, 16384).certificate.unwrap();
        assert!(c.verify());
        let Answer::Extremum { value, .. } = &mut c.answer else {
            panic!("missing extremum");
        };
        assert_eq!(*value, least.to_string());
        *value = (least + 1).to_string();
        assert!(!c.verify());
    }
    // An interrupted search still tells what it has ruled out.
    let d = discover(&text(7, &[]), 1000);
    assert!(d.certificate.is_none());
    let b = d.partial.unwrap();
    assert!(b.verify(1000).unwrap());
    let bound: u64 = b.value.parse().unwrap();
    assert!((8..=marks(7, &[])).contains(&bound));
}

#[test]
fn shared_slots_and_unused_squares_do_not_grant_extra_multiplicity() {
    let p="Model real a,b,c,d,e,f,g,h,j,k,l,m; a^2+b^2+b^2+c^2+d^2+e^2+e^2+f^2+g^2+h^2+h^2+j^2+k^2+l^2+l^2+m^2=4; let u=a*e+b*f-d*b-e*c; maximum u^2+u^2";
    let mut c = discover(p, 16384).certificate.unwrap();
    assert!(c.verify());
    assert!(matches!(&c.answer,Answer::Bound{value,..} if value=="8"));
    c.problem.push_str("+u^2");
    assert!(!c.verify());
    let c = discover(&c.problem, 16384).certificate.unwrap();
    assert!(matches!(&c.answer,Answer::Bound{value,..} if value=="12"));
    assert!(c.verify());
}
