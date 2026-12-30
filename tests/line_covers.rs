use nietslov::{
    goal::{Answer, Resources},
    manifest::Manifest,
};
use serde_json::json;
fn decl(h: usize, w: usize, op: &str, rhs: i32, drop_one: bool) -> Manifest {
    let n = h * w;
    let mut rows = vec![];
    for i in 0..n {
        let s = (0..n)
            .filter(|&j| {
                let (x, y) = (i / w, i % w);
                let (a, b) = (j / w, j % w);
                x == a || y == b || x + y == a + b || x + b == a + y
            })
            .map(|j| format!("s({})", j + 1))
            .collect::<Vec<_>>()
            .join("+");
        rows.push(format!("{s}{op}{rhs}"));
    }
    if drop_one {
        rows.pop();
    }
    Manifest::from_value(&json!({"version":1,"given":{"J":format!("1..{n}")},
        "unknowns":{"s":{"type":"function","from":"J","to":"0..1"}},
        "constraints":rows,"goal":{"minimum":"sum(i in J: s(i))"}}))
    .unwrap()
}
#[test]
fn tight_rectangle_is_checked_instead_of_assumed() {
    for (op, b) in [(">", 0), (">=", 1)] {
        for (h, w, v) in [(7, 7, 4), (6, 7, 4), (11, 11, 5)] {
            let input = decl(h, w, op, b, false);
            let r = input.discover(50_000_000).unwrap();
            let c = r.certificate().unwrap();
            assert!(matches!(&c.proof.answer,Answer::Value{value} if *value==v.to_string()));
            assert!(c
                .verify_against(&input, Some(Resources::with_work(r.result.work)))
                .unwrap());
            let short = Resources::with_work(r.result.work - 1);
            assert!(c
                .verify_against(&input, Some(Resources::with_work(0)))
                .is_err());
            let mut legacy = c.clone();
            legacy.proof.finite = None;
            assert!(legacy.verify_against(&input, Some(short)).is_err());
            assert!(input
                .discover_with_resources(short)
                .unwrap()
                .certificate()
                .is_none());
        }
    }
}
#[test]
fn changed_rows_change_the_minimum() {
    let sees = |w: usize, i: usize, j: usize| {
        let ((x, y), (a, b)) = ((i / w, i % w), (j / w, j % w));
        x == a || y == b || x + y == a + b || x + b == a + y
    };
    for (h, w) in [(4, 4), (3, 6)] {
        let n = h * w;
        let views: Vec<u32> = (0..n)
            .map(|i| (0..n).filter(|&j| sees(w, i, j)).fold(0, |s, j| s | 1 << j))
            .collect();
        for (op, rhs, drop) in [
            (">=", 1, false),
            (">=", 0, false),
            (">", 1, false),
            (">=", 1, true),
            ("=", 1, false),
        ] {
            // Visit every set of sites.
            let holds = |s: u32| {
                views[..n - usize::from(drop)].iter().all(|v| {
                    let seen = (v & s).count_ones() as i32;
                    match op {
                        ">" => seen > rhs,
                        ">=" => seen >= rhs,
                        _ => seen == rhs,
                    }
                })
            };
            let least = (0..1u32 << n)
                .filter(|&s| holds(s))
                .map(u32::count_ones)
                .min();
            let d = decl(h, w, op, rhs, drop).discover(1_000_000).unwrap();
            match (least, d.certificate()) {
                (Some(v), Some(c)) => {
                    assert_eq!(
                        c.proof.answer,
                        Answer::Value {
                            value: v.to_string()
                        }
                    );
                }
                (None, None) => {
                    let reason = d.result.reason.as_deref();
                    assert_eq!(reason, Some("empty conditioning space"));
                }
                (v, _) => panic!("{h} {w} {op} {rhs} {drop}: {v:?} {:?}", d.result.reason),
            }
        }
    }
    let wide = decl(16, 17, ">=", 0, false).discover(100_000).unwrap();
    let answer = &wide.certificate().unwrap().proof.answer;
    assert_eq!(*answer, Answer::Value { value: "0".into() });
}
