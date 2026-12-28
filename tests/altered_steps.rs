//! A proof may change its question by steps that keep the best value. Every
//! altered certificate here would show a false value if its step were taken.
use nietslov::{
    execute,
    goal::{discover, Answer, Certificate, DEFAULT_BUDGET},
};
use serde_json::{json, Value};

fn certificate(problem: &str, value: &str, example: Value, proof: Value) -> Certificate {
    let c = json!({"schema":"nietslov/goal/v1","problem":problem,"depth":0,
        "answer":{"kind":"bound","value":value,"example":example,"proof":{"squares":proof}}});
    serde_json::from_value(c).unwrap()
}

fn unit(rows: Value, basis: &str) -> Value {
    json!({"rows":rows,"basis":[basis],"gram":[["1"]]})
}

#[test]
fn an_unknown_that_was_solved_for_cannot_turn() {
    let q = "Model real x,y,u; x=u^2; y=u+1; minimum x";
    let solve = |i: usize, n: &str| json!({"solve":{"equation":i,"unknown":n}});
    let steps = [solve(0, "x"), solve(1, "y")];
    let honest = json!({"steps":steps,"squares":[unit(json!([]), "1*u")]});
    assert!(certificate(q, "0", json!({"u":"0","x":"0","y":"1"}), honest).verify());
    // x and y are free names by now. Their motion says nothing about u + 1.
    let turn = json!({"turn":{"moves":[{"unknown":"x",
        "motions":[{"x":{"y":"1"},"y":{"x":"-1"}}]}]}});
    let steps = json!([steps[0], steps[1], turn]);
    let forged = json!({"steps":steps,"squares":[],"equations":[[2, "-1 + 1*u"]]});
    let c = certificate(q, "1", json!({"u":"-1","x":"1","y":"0"}), forged);
    assert!(!c.verify());
    assert!(c.lean_source().is_err());
}

#[test]
fn nothing_may_change_along_a_slide() {
    let slide = |n: &str| json!([{"slide":{"unknown":n,"direction":{"x":"1","y":"1"}}}]);
    let square = json!([unit(json!([]), "1*y")]);
    let zero = json!({"x":"0","y":"0"});
    let q = "Model real x,y; minimum (x-y)^2+1";
    let c = certificate(
        q,
        "1",
        zero.clone(),
        json!({"steps":slide("x"),"squares":square}),
    );
    assert!(c.verify());
    // The second square moves.
    let q = "Model real x,y; minimum (x-y)^2+(x-1)^2";
    let c = certificate(
        q,
        "1",
        zero.clone(),
        json!({"steps":slide("x"),"squares":square}),
    );
    assert!(!c.verify());
    // So does this row.
    let q = "Model real x,y; x>=1; y=0; minimum (x-y)^2+1";
    let c = certificate(
        q,
        "1",
        zero.clone(),
        json!({"steps":slide("x"),"squares":square}),
    );
    assert!(!c.verify());
    // An unknown that the direction leaves alone stays where it is.
    let q = "Model real x,y,z; minimum (x-y)^2+(z-1)^2";
    let still = json!([{"slide":{"unknown":"z","direction":{"x":"1","y":"1"}}}]);
    let zero = json!({"x":"0","y":"0","z":"0"});
    let c = certificate(
        q,
        "1",
        zero,
        json!({"steps":still,"squares":[unit(json!([]), "1*x + -1*y")]}),
    );
    assert!(!c.verify());
}

#[test]
fn only_alike_unknowns_can_be_sorted() {
    let sort = |all: &[&str]| json!([{"sort":{"unknowns":all}}]);
    let zero = json!({"x":"0","y":"0"});
    let square = "Model real x,y; x>=0; x<=1; y>=0; y<=1; ";
    // The greatest value is 1, at x=1 and y=0.
    let q = format!("{square}maximum x-y");
    let proof = json!({"steps":sort(&["x", "y"]),"squares":[unit(json!([4]), "1")]});
    assert!(!certificate(&q, "0", zero.clone(), proof).verify());
    // One bound differs.
    let q = "Model real x,y; x>=0; x<=1; y>=0; y<=2; maximum -(x-y)*(x-y-1)";
    let proof = json!({"steps":sort(&["x", "y"]),"squares":[unit(json!([4]), "1")]});
    assert!(!certificate(q, "0", zero.clone(), proof).verify());
    // A name in both places would make all of them equal.
    let q = format!("{square}maximum (x-y)^2");
    let proof = json!({"steps":sort(&["x", "y", "x"]),"squares":[unit(json!([4, 5]), "1")]});
    assert!(!certificate(&q, "0", zero.clone(), proof).verify());
    // Alike unknowns may ascend: x - y is not positive then.
    let q = format!("{square}minimum (x-y)^2");
    let proof = json!({"steps":sort(&["x", "y"]),"squares":[unit(json!([4, 4]), "1")]});
    assert!(certificate(&q, "0", zero, proof).verify());
}

#[test]
fn a_square_stands_only_for_a_growing_row() {
    let square = |i: usize| json!({"square":{"row":i}});
    let x = json!([unit(json!([]), "1*x")]);
    // The row falls where the objective grows. The least value is -5.
    let q = "Model real x; x>=0; x<=5; minimum -x";
    let c = certificate(
        q,
        "0",
        json!({"x":"0"}),
        json!({"steps":[square(0)],"squares":x}),
    );
    assert!(!c.verify());
    let q = "Model real x; x>=0; x<=5; minimum 3*x+1";
    let c = certificate(
        q,
        "1",
        json!({"x":"0"}),
        json!({"steps":[square(0)],"squares":x}),
    );
    assert!(c.verify());
    let twice = json!({"steps":[square(0), square(0)],"squares":x});
    assert!(!certificate(q, "1", json!({"x":"0"}), twice).verify());
    // A row with another unknown is no measure of the objective.
    let q = "Model real x,y; x+y>=0; y>=-1; y<=1; minimum x";
    let sum = json!([unit(json!([]), "1*x + 1*y")]);
    let c = certificate(
        q,
        "0",
        json!({"x":"0","y":"0"}),
        json!({"steps":[square(0)],"squares":sum}),
    );
    assert!(!c.verify());
}

#[test]
fn a_power_stands_only_for_a_growing_row() {
    let power = |i: usize, k: u32| json!({"power":{"row":i,"power":k}});
    let holds = |q: &str, value: &str, x: Value, steps: Value, basis: &str| {
        let squares = json!([unit(json!([0]), basis)]);
        certificate(q, value, x, json!({"steps":steps,"squares":squares})).verify()
    };
    let (q, zero) = ("Model real x; x>=0; x<=5; minimum 3*x+1", json!({"x":"0"}));
    let cube = |steps: Value| holds(q, "1", zero.clone(), steps, "1*x");
    assert!(cube(json!([power(0, 3)])));
    for k in [0, 1, 2, 4, 61, 1 << 31, u32::MAX] {
        assert!(!cube(json!([power(0, k)])), "{k}");
    }
    assert!(!cube(json!([power(0, 3), power(0, 3)])));
    assert!(!cube(json!([{"square":{"row":0}}, power(0, 3)])));
    assert!(!cube(json!([power(2, 3)])));
    // The row falls where the objective grows. The least value is -5.
    let q = "Model real x; x>=0; x<=5; minimum -x";
    assert!(!holds(q, "0", zero, json!([power(0, 3)]), "1*x"));
    // A row with another unknown is no measure of the objective.
    let q = "Model real x,y; x+y>=0; y>=-1; y<=1; minimum x";
    let zero = json!({"x":"0","y":"0"});
    assert!(!holds(q, "0", zero, json!([power(0, 3)]), "1*x + 1*y"));
}

#[test]
fn a_first_bound_has_to_add_up() {
    let part = |row: usize, c: &str| json!({"rows":[row],"basis":["1"],"gram":[[c]]});
    // The row that the step adds is the whole proof.
    let holds = |q: &str, value: &str, x: &str, sum: Value| {
        let steps = json!([{"floor":{"value":value,"squares":sum}}]);
        let proof = json!({"steps":steps,"squares":[part(2, "1")]});
        certificate(q, value, json!({"x":x}), proof).verify()
    };
    let q = "Model real x; x>=0; x<=5; minimum 3*x+1";
    assert!(holds(q, "1", "0", json!([part(0, "3")])));
    for sum in [json!([]), json!([part(0, "2")]), json!([part(2, "1")])] {
        assert!(!holds(q, "1", "0", sum));
    }
    assert!(!holds(q, "4", "1", json!([part(0, "3")])));
    // The least value is -5. No sum may take a row away.
    let q = "Model real x; x>=0; x<=5; minimum -x";
    assert!(holds(q, "-5", "5", json!([part(1, "1")])));
    for sum in [json!([]), json!([part(0, "-1")]), json!([part(1, "1")])] {
        assert!(!holds(q, "0", "0", sum));
    }
}

#[test]
fn a_sign_follows_only_from_another_sign() {
    // The last row is the sign of y, or of -y where that is negative.
    let holds = |q: &str, equation: bool, value: &str, x: i32, y: i32, rows: Value| {
        let row = if equation || q.contains("y; x<=1") {
            0
        } else {
            2
        };
        let one = |r: &Value| unit(r.clone(), "1");
        let squares: Vec<Value> = rows.as_array().unwrap().iter().map(one).collect();
        let mut proof = json!({"squares":squares,
            "steps":[{"sign":{"equation":equation,"row":row,"unknown":"y"}}]});
        if equation {
            proof["equations"] = json!([[0, "1"]]);
        }
        let point = json!({"x":x.to_string(),"y":y.to_string()});
        let c = certificate(q, value, point, proof);
        assert_eq!(c.lean_source().is_ok(), c.verify(), "{q}");
        c.verify()
    };
    // y-1 is (x*y-1) + y*(1-x), and so on.
    let all = json!([[2], [1, 3]]);
    let q = "Model real x,y; x>0; x<=1; x*y>=1; minimum y";
    assert!(holds(q, false, "1", 1, 1, all.clone()));
    let q = "Model real x,y; x<0; x>=-1; x*y>=1; maximum y";
    assert!(holds(q, false, "-1", -1, -1, all.clone()));
    let q = "Model real x,y; x>1; x<=2; (x-1)*y>=1; minimum y";
    assert!(holds(q, false, "1", 2, 1, all));
    let q = "Model real x,y; x>0; x<=1; x*y=1; minimum y";
    assert!(holds(q, true, "1", 1, 1, json!([[1, 2]])));
    // A product that is not zero has no factor that is.
    let q = "Model real x,y; x>=0; x<=1; x*y>=1; minimum y";
    assert!(holds(q, false, "1", 1, 1, json!([[2], [1, 3]])));
    // Here y goes down without end.
    let q = "Model real x,y; x>0; x<=1; x*y=-1; minimum y";
    assert!(!holds(q, true, "-1", 1, -1, json!([[1, 2]])));
    let q = "Model real x,y; x<=1; x*y>=0; minimum y";
    assert!(!holds(q, false, "0", 1, 0, json!([[2]])));
    for row in ["x*y>=-1", "x*y^2>=0", "x*y^2+x*y>=0", "x*y+y>=x-1"] {
        let q = format!("Model real x,y; x>0; x<=1; {row}; minimum y");
        assert!(!holds(&q, false, "0", 1, 0, json!([[3]])), "{row}");
    }
    let q = "Model real x,y; x>=0; x<=1; x*y>=0; minimum y";
    assert!(!holds(q, false, "0", 1, 0, json!([[3]])));
}

#[test]
fn only_a_sum_of_nothing_vanishes() {
    // Both would give x = 0 on the circle, where the least x is -1.
    let q = "Model real x,y; x^2+y^2=1; minimum x";
    let point = json!({"x":"0","y":"1"});
    let block = |c: &str| json!({"basis":["1*x"],"gram":[[c]]});
    for squares in [
        json!([block("1")]),
        json!([block("1"), block("-1")]),
        json!([]),
    ] {
        let steps = json!([{"vanish":{"squares":squares}}]);
        let forged = json!({"steps":steps,"squares":[],"equations":[[1, "1"]]});
        assert!(!certificate(q, "0", point.clone(), forged).verify());
    }
    // Here the row leaves no other choice.
    let q = "Model real x,y; x^2+y^2=1; x^2<=0; minimum x";
    let own = json!([block("1"), {"rows":[0],"basis":["1"],"gram":[["1"]]}]);
    let steps = json!([{"vanish":{"squares":own}}]);
    let proof = json!({"steps":steps,"squares":[],"equations":[[1, "1"]]});
    assert!(certificate(q, "0", point.clone(), proof).verify());
    let steps = json!([{"vanish":{"squares":own,"equations":[[7, "1"]]}}]);
    let proof = json!({"steps":steps,"squares":[],"equations":[[1, "1"]]});
    assert!(!certificate(q, "0", point, proof).verify());
}

#[test]
fn a_name_for_a_number_keeps_its_value() {
    let q = "Model real x,y; x^2=2; y>=1; minimum y";
    let example = json!({"x":"sqrt(2)","y":"1"});
    let squares = json!([unit(json!([0]), "1")]);
    let root = json!({"root":{"number":"sqrt(2)"}});
    let c = |steps: Value| {
        let proof = json!({"steps":steps,"squares":squares});
        certificate(q, "1", example.clone(), proof).verify()
    };
    assert!(c(json!([root])));
    // The name is the third unknown. No step may move it.
    for step in [
        json!({"sort":{"unknowns":["x", "~2"]}}),
        json!({"shift":{"from":{"~2":"1"}}}),
        json!({"slide":{"unknown":"~2","direction":{"~2":"1"}}}),
        json!({"solve":{"equation":1,"unknown":"~2"}}),
    ] {
        assert!(!c(json!([root, step])), "{step}");
    }
}

#[test]
fn powers_beyond_every_degree_are_refused_at_once() {
    // Such a power of the factor would overflow 32 bits and pass as constant.
    let q = "Model real x; x>0; x^4>=1/1000; minimum x^4";
    let scale = |k: i64| json!([{"scale":{"powers":{"x":k},"sum":["x"]}}]);
    let sum = json!([[0, "1 + 1*x + 1*x^2 + 1*x^3"]]);
    for k in [1, 1 << 30, i64::from(i32::MIN)] {
        let proof = json!({"steps":scale(k),"squares":[],"equations":sum});
        assert!(
            !certificate(q, "1", json!({"x":"1"}), proof).verify(),
            "{k}"
        );
    }
    let zero = json!({"x":"0"});
    let q = "Model real x; minimum x^2";
    let square = json!([unit(json!([]), "1*x")]);
    assert!(certificate(q, "0", zero.clone(), json!({"squares":square})).verify());
    for k in [u32::MAX, 1 << 31, 61] {
        let proof = json!({"power":k,"squares":square});
        assert!(!certificate(q, "0", zero.clone(), proof).verify(), "{k}");
        let q = "Model real x; x*0=0; minimum x^2";
        let steps = json!([{"express":{"terms":[["1", [[0, k]]]]}}]);
        let proof = json!({"steps":steps,"squares":square});
        assert!(!certificate(q, "0", zero.clone(), proof).verify(), "{k}");
    }
}

#[test]
fn long_numbers_are_paid_for() {
    let roots = |k: usize| {
        let one = |c: &usize| format!("root([-{c}, 0, 0, 0, 0, 0, 0, 0, 1], 1, 2)");
        let all: Vec<String> = [2, 3, 5, 7, 11, 13, 17].iter().map(one).collect();
        let powers = |r: &String| (1..=k).map(|k| format!(" + 1*{r}^{k}")).collect::<String>();
        format!("1{}", all.iter().map(powers).collect::<String>())
    };
    let q = "Model real x; minimum (x-x)^2+x^2-x^2";
    let zero = |x: String| certificate(q, "0", json!({"x":x}), json!({"squares":[]}));
    assert!(zero("1 + 1*sqrt(2)*sqrt(3)".into()).verify());
    // The powers of these sums have thousands of terms.
    for x in [
        format!("0 + 1*sqrt({})^14", roots(7)),
        format!("0 + 1*sqrt({0})^2*sqrt({0})^2", roots(7)),
        "0 + 1*sqrt(2)*sqrt(2)".into(),
        "0 + 1*sqrt(2)^2".into(),
    ] {
        assert!(!zero(x).verify());
    }
    // Every step makes the numbers longer than the certificate is.
    let long = |k: u32| format!("{}/{}", 7u128.pow(k), 5u128.pow(k + 9));
    let all = json!({"x":long(43),"y":long(44),"z":long(42),"w":long(41)});
    let q = "Model real x,y,z,w; minimum (x+y+z+w)^30";
    let zero = json!({"x":"0","y":"0","z":"0","w":"0"});
    let c = certificate(
        q,
        "0",
        zero,
        json!({"steps":[{"shift":{"from":all}}],"squares":[]}),
    );
    let request = json!({"operation":"verify","certificate":c,"budget":2_000});
    assert_eq!(execute(&request).unwrap_err(), "budget exhausted");
}

#[test]
fn a_larger_budget_finds_what_a_smaller_one_finds() {
    // Later degrees would use up any share before the right one had its turn.
    let sum = |k: u32| {
        let v = ["a", "b", "c", "d", "e", "f", "g"];
        let pairs = v
            .iter()
            .enumerate()
            .flat_map(|(i, x)| v[..i].iter().map(move |y| format!("({x}-{y})^{k}")));
        pairs.collect::<Vec<_>>().join("+")
    };
    let q = format!(
        "Model real a,b,c,d,e,f,g; {}=24; minimum {}",
        sum(2),
        sum(4)
    );
    // Written out, this power has millions of terms.
    let v: Vec<String> = (0..12).map(|i| format!("x{i}")).collect();
    let squares: Vec<String> = v.iter().map(|x| format!("{x}^2")).collect();
    let long = format!(
        "Model real {}; {}=1; maximum ({})^16",
        v.join(","),
        squares.join("+"),
        v.join("+")
    );
    for (q, best) in [(q, "48"), (long, "429981696")] {
        let small = discover(&q, DEFAULT_BUDGET);
        let large = discover(&q, 1 << 40);
        let c = large.certificate.unwrap();
        assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == best));
        assert_eq!(c.answer, small.certificate.unwrap().answer);
        assert_eq!(large.work, small.work);
    }
}

#[test]
fn hidden_equations_and_squared_rows_are_found_and_replayed() {
    for (problem, expected) in [
        ("Model real x,y; x^2+y^2=1; x>=1; find y", "0"),
        (
            "Model real x,y,z; x^2+y^2+z^2<=1; x+2*y+2*z>=3; find x*y*z",
            "4/27",
        ),
        ("Model real a,b; a^2+b^2<=2*a*b; a+b=6; find a*b", "9"),
        (
            "Model real x,y; x^2+y^2=25; 3*x+4*y>=25; minimum x+y/2",
            "5",
        ),
        (
            "Model real x,y,z; x^2+y^2+z^2<=3; x+y+z>=3; maximum x*y^2*z^3",
            "1",
        ),
        // The far end of the smallest disk around two disks.
        (
            "Model real x,y,s; s<=4; (x-3)^2+(y-4)^2<=(4-s)^2; (x+3)^2+(y+4)^2<=(4-s)^2; maximum 3*s",
            "-3",
        ),
        // Three numbers below and four above, not a common distance.
        (
            "Model real a,b,c,d,e; let s=a+b+c+d+e; 5*(a^2+b^2+c^2+d^2+e^2)-s^2=6; \
             minimum 5*(a^4+b^4+c^4+d^4+e^4)-4*s*(a^3+b^3+c^3+d^3+e^3)\
             +3*(a^2+b^2+c^2+d^2+e^2)^2",
            "6",
        ),
    ] {
        let d = discover(problem, DEFAULT_BUDGET);
        let c = d.certificate.unwrap_or_else(|| panic!("{problem}"));
        assert!(c.verify(), "{problem}");
        let (Answer::Determined { value, .. } | Answer::Bound { value, .. }) = &c.answer else {
            panic!("{problem}: {:?}", c.answer)
        };
        assert_eq!(value, expected, "{problem}");
        // The same work finds the same answer again.
        assert_eq!(discover(problem, d.work).certificate.unwrap().answer, c.answer);
        let request = json!({"operation":"verify","certificate":c,"budget":0});
        assert_eq!(execute(&request).unwrap_err(), "budget exhausted");
        let mut bad = c.clone();
        let (Answer::Determined { value, .. } | Answer::Bound { value, .. }) = &mut bad.answer
        else {
            unreachable!()
        };
        *value = "7/3".into();
        assert!(!bad.verify(), "{problem}");
    }
}

#[test]
fn rows_of_a_higher_degree_bound_what_grows_without_end() {
    // Equal parts are best, so a power of the best value is a product.
    let solved = |q: String, value: u32| {
        let d = discover(&q, DEFAULT_BUDGET);
        let c = d.certificate.unwrap_or_else(|| panic!("{q}"));
        let Answer::Bound { value: found, .. } = &c.answer else {
            panic!("{q}: {:?}", c.answer)
        };
        assert_eq!(*found, value.to_string(), "{q}");
        assert!(c.verify(), "{q}");
        assert_eq!(discover(&q, d.work).certificate.unwrap().answer, c.answer);
        let mut bad = c.clone();
        let Answer::Bound { value: found, .. } = &mut bad.answer else {
            unreachable!()
        };
        *found = (value + 1).to_string();
        assert!(!bad.verify(), "{q}");
    };
    for k in 1..=3 {
        let (k2, k3) = (k * k, k * k * k);
        for (a, b, root) in [(1, 1, 1), (1, 4, 2), (9, 4, 6)] {
            let q = format!("Model positive x,y; x*y>={k2}; minimum {a}*x+{b}*y");
            solved(q, 2 * root * k);
        }
        let q = format!("Model real x,y; x>0; x*y>={k2}; minimum x+y");
        solved(q, 2 * k);
        let q = format!("Model positive x,y; x*y>=x+y+{}; minimum x+y", k2 - 1);
        solved(q, 2 * k + 2);
        let q = format!("Model positive r,h; r^2*h>={k3}; minimum 2*r^2+4*r*h");
        solved(q, 6 * k2);
    }
    for (q, value) in [
        ("x,y; minimum x+y+8/(x*y)", 6),
        ("x,y; minimum x*y+8/x+8/y", 12),
        ("x,y,z; x*y+y*z+z*x>=12; minimum x+y+z", 6),
        ("x,y,z; x*y*z>=8; minimum x+y+z", 6),
    ] {
        solved(format!("Model positive {q}"), value);
    }
    // A sum or a difference may be a factor. The rows show its sign.
    for (q, value) in [
        ("Model positive a,b; a>b; minimum a+1/(b*(a-b))", 3),
        ("Model real x,y; x>0; (x+y)*x>=9; minimum 2*x+y", 6),
        ("Model real x,y; x*y^2>=4; minimum x+y^2", 4),
    ] {
        solved(q.into(), value);
    }
    // Nothing reaches the greatest lower bound here.
    for q in [
        "Model positive x,y; x*y>=1; minimum 1/x+1/y",
        "Model positive x,y; x*y>=1; minimum x",
        "Model positive x,y; x*y<=1; minimum x+y",
    ] {
        assert!(discover(q, DEFAULT_BUDGET).certificate.is_none(), "{q}");
    }
}

#[test]
fn a_divisor_needs_its_own_bound() {
    let q = "Model real x,y; x^2+y^2=1; maximum 1/(2-x)+1/(2-y)";
    let c = discover(q, DEFAULT_BUDGET).certificate.unwrap();
    assert!(c.verify());
    let own = serde_json::to_value(&c).unwrap();
    assert_eq!(own["answer"]["value"], "2/3 + 1/3*sqrt(7)");
    let at = "/answer/proof/squares/divisors";
    let proofs = own.pointer(at).unwrap().clone();
    assert_eq!(proofs.as_array().unwrap().len(), 2);
    let with = |list: Value| {
        let mut v = own.clone();
        *v.pointer_mut(at).unwrap() = list;
        serde_json::from_value::<Certificate>(v).unwrap().verify()
    };
    assert!(with(proofs.clone()));
    let first = |key: &str, value: Value| {
        let mut list = proofs.clone();
        *list.pointer_mut(&format!("/0{key}")).unwrap() = value;
        list
    };
    let (a, b) = (proofs[0].clone(), proofs[1].clone());
    let mut nested = proofs.clone();
    nested[0]["proof"]["divisors"] = json!([a]);
    for altered in [
        json!([]),
        json!([a]),
        json!([a, a]),
        json!([a, b, b]),
        first("/value", json!("0")),
        first("/value", json!("-1")),
        first("/value", json!("3")),
        first("/proof/squares", json!([])),
        nested,
    ] {
        assert!(!with(altered.clone()), "{altered}");
    }
    // A divisor that reaches zero leaves the question open.
    for q in [
        "Model real x,y; x^2+y^2=1; maximum x/(1-y)",
        "Model real x,y; minimum (x+y)/(x^2-2*x*y+y^2)",
        "Model real x,y; x*y>=0; minimum x/y+y/x",
    ] {
        assert!(discover(q, DEFAULT_BUDGET).certificate.is_none());
    }
}
