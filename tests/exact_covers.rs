use nietslov::{
    goal::{discover, Answer, DEFAULT_BUDGET},
    Nat,
};
fn model(n: usize, r: &str) -> String {
    let names = (0..n)
        .map(|j| format!("x{j}"))
        .collect::<Vec<_>>()
        .join(",");
    format!("Space {names} in 0..1; where {r}; count")
}
fn check(n: usize, facts: &str, count: Nat) {
    let p = model(n, facts);
    let mut c = discover(&p, DEFAULT_BUDGET).certificate.unwrap();
    assert_eq!(
        c.answer,
        Answer::Count {
            count: count.to_string()
        }
    );
    assert!(c.verify());
    c.answer = Answer::Count {
        count: (count + 1u8).to_string(),
    };
    assert!(!c.verify());
}
#[test]
fn components_repeated_choices_and_free_axes() {
    check(
        300,
        "x0+x1+x2=1 & x3+x4=1 & x0+x1+x2=1 & x5=1",
        Nat::from(6u8) << 294,
    );
    check(300, "x0+x1=1 & x0+x2=1 & x1+x2=1", Nat::ZERO);
    check(300, "x0+x1=1 & x1+x2=1 & x1+x3=1", Nat::from(2u8) << 296);
    let facts = (0..128)
        .map(|j| format!("x{j}=1"))
        .collect::<Vec<_>>()
        .join(" & ");
    check(300, &facts, Nat::from(1u8) << 172);
}
#[test]
fn every_changed_row_changes_the_count() {
    let rows = (0..129)
        .map(|j| format!("x{j}=1"))
        .collect::<Vec<_>>()
        .join(" & ");
    check(300, &rows, Nat::from(1u8) << 171);
    check(4096, "x0=1", Nat::from(1u8) << 4095);
    check(300, "x0+x0=1", Nat::ZERO);
    check(300, "x0+x1<=1", Nat::from(3u8) << 298);
    check(300, "x0+x1=1 & x2=x3", Nat::from(1u8) << 298);
    check(300, "x0+x1=1 & x0+x1=0", Nat::ZERO);
    // One of two positions with a one, in either place.
    let p = model(300, "x0+x1=1").replace("0..1", "[0,1,1]");
    let count = (Nat::from(4u8) * Nat::from(3u8).pow(298)).to_string();
    let c = discover(&p, DEFAULT_BUDGET).certificate.unwrap();
    assert_eq!(c.answer, Answer::Count { count });
    // Only the size of the question is refused.
    let long = format!("x0=1{}", " ".repeat(2_097_152));
    for q in [model(4097, "x0=1"), model(300, &long)] {
        assert!(discover(&q, DEFAULT_BUDGET).certificate.is_none());
    }
}
