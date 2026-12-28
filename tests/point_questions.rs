//! Questions about many points as a whole. One typical pair stands for all.
use nietslov::{
    execute,
    goal::{discover, discover_with_resources, Answer, Certificate, Resources, Rule, Rules},
    lean,
};
use serde_json::{json, Value};

const WORK: usize = 200_000;

fn sphere(count: usize, dimension: usize, goal: &str) -> String {
    format!("Model points v[{count}] in {dimension}; all i: norm2(v(i))=1; {goal}")
}

/// Every copy of a value with one text changed.
fn altered(v: &Value, change: &dyn Fn(&str) -> Option<String>) -> Vec<Value> {
    match v {
        Value::String(s) => change(s).map(Value::String).into_iter().collect(),
        Value::Array(list) => (0..list.len())
            .flat_map(|i| {
                altered(&list[i], change).into_iter().map(move |x| {
                    let mut out = list.clone();
                    out[i] = x;
                    Value::Array(out)
                })
            })
            .collect(),
        Value::Object(map) => (map.iter())
            .flat_map(|(k, x)| {
                altered(x, change).into_iter().map(move |x| {
                    let mut out = map.clone();
                    out.insert(k.clone(), x);
                    Value::Object(out)
                })
            })
            .collect(),
        _ => vec![],
    }
}

fn verifies(c: &Value) -> bool {
    serde_json::from_value::<Certificate>(c.clone()).is_ok_and(|c| c.verify())
}

#[test]
fn best_values_replay_and_no_altered_copy_does() {
    for (problem, expected) in [
        (
            sphere(3, 2, "minimum 2*sum(i<j: dot(v(i),v(j)))-7/2"),
            "-13/2",
        ),
        (
            sphere(
                3,
                2,
                "minimum 3*max(i<j: dot(v(i),v(j)))+sum(i: norm2(v(i))^2)/3",
            ),
            "-1/2",
        ),
        (
            sphere(4, 3, "maximum min(i<j: distance2(v(i),v(j)))"),
            "8/3",
        ),
        (
            sphere(3, 2, "maximum 2*product(i<j: distance2(v(i),v(j)))"),
            "54",
        ),
        // Bounds where the objective is no worse than at the placed points.
        (sphere(6, 3, "maximum min(i<j: distance2(v(i),v(j)))"), "2"),
        // A value that needs a root, which all pairs then share.
        (
            sphere(5, 2, "maximum min(i<j: distance2(v(i),v(j)))"),
            "5/2 + -1/2*sqrt(5)",
        ),
        // Each distance pulls by its logarithm, so the distances are alike.
        (
            sphere(5, 4, "maximum product(i<j: distance2(v(i),v(j)))"),
            "9765625/1024",
        ),
        (
            sphere(
                6,
                3,
                "all i<j: distance2(v(i),v(j))>0; minimum sum(i<j: 1/distance2(v(i),v(j)))",
            ),
            "27/4",
        ),
    ] {
        let d = discover(&problem, WORK);
        let c = d.certificate.unwrap_or_else(|| panic!("{problem}"));
        let Answer::Bound { value, .. } = &c.answer else {
            panic!("{problem}: {:?}", c.answer)
        };
        assert_eq!(value, expected, "{problem}");
        assert!(c.verify(), "{problem}");
        assert!(d.work <= WORK);
        assert!(discover(&problem, 0).certificate.is_none());
        let request = json!({"operation":"verify","certificate":c,"budget":0});
        assert_eq!(execute(&request).unwrap_err(), "budget exhausted");
        // Another value, another place of a point or another square.
        let c = serde_json::to_value(&c).unwrap();
        let change = |s: &str| match s.parse::<i64>() {
            Ok(n) => Some((n + 1).to_string()),
            Err(_) => s.contains('/').then(|| format!("-{s}").replace("--", "")),
        };
        for bad in altered(&c["answer"], &change) {
            let mut c = c.clone();
            c["answer"] = bad;
            assert!(!verifies(&c), "{problem}: {}", c["answer"]);
        }
    }
}

/// The corners of an icosahedron are farthest apart. Their least squared
/// distance needs the square root of five, and no other number holds.
#[test]
fn a_value_with_a_root_holds_for_that_root_only() {
    let problem = sphere(12, 3, "maximum min(i<j: distance2(v(i),v(j)))");
    let c = discover(&problem, WORK).certificate.unwrap();
    let Answer::Bound { value, .. } = &c.answer else {
        panic!("{:?}", c.answer)
    };
    assert_eq!(value, "2 + -2/5*sqrt(5)");
    assert!(c.verify());
    let c = serde_json::to_value(&c).unwrap();
    for other in [
        "2 + 2/5*sqrt(5)",
        "2 + -1/5*sqrt(5)",
        "11/10",
        "2 + -2/5*sqrt(6)",
    ] {
        let mut c = c.clone();
        c["answer"]["value"] = other.into();
        assert!(!verifies(&c), "{other}");
    }
}

/// Four points of squared length 2 in four dimensions whose sum has squared
/// length 4, with names for their dot products.
fn spread() -> String {
    let p = |i: usize, k: usize| format!("p{i}x{k}");
    let line = |f: &dyn Fn(usize) -> String| (0..4).map(f).collect::<Vec<_>>().join("+");
    let mut rows: Vec<String> = (0..4)
        .map(|i| format!("{}=2", line(&|k| format!("{}^2", p(i, k)))))
        .collect();
    rows.push(format!(
        "{}=4",
        line(&|k| format!("({})^2", line(&|i| p(i, k))))
    ));
    let mut terms = vec![];
    for i in 0..4 {
        for j in i..4 {
            let dot = line(&|k| format!("{}*{}", p(i, k), p(j, k)));
            rows.push(format!("let part{i}_{j}={dot}"));
            terms.push(format!("({})*part{i}_{j}", if i == j { 4 } else { 2 }));
        }
    }
    let all: Vec<String> = (0..4).flat_map(|i| (0..4).map(move |k| p(i, k))).collect();
    format!(
        "Model real {}; {}; maximum {}",
        all.join(","),
        rows.join("; "),
        terms.join("+")
    )
}

#[test]
fn rows_over_all_points_bind_the_search() {
    // Equal points would give 56, but their sum allows only 28.
    let q = spread();
    let c = discover(&q, WORK)
        .certificate
        .unwrap_or_else(|| panic!("{q}"));
    let Answer::Bound { value, .. } = &c.answer else {
        panic!("{q}: {:?}", c.answer)
    };
    assert_eq!(value, "28");
    assert!(c.verify());
    // A row that holds for all numbers changes nothing, and neither does
    // one coordinate that the points can turn to.
    for (row, holds) in [
        ("2*p1x2^4+1/3>0", true),
        ("p2x1=0", true),
        ("p2x1=-1", true),
        ("p2x1=3/2", false),
    ] {
        let q = q.replacen("; ", &format!("; {row}; "), 1);
        let d = discover(&q, WORK).certificate;
        let value = d.as_ref().map(|c| &c.answer).and_then(|a| match a {
            Answer::Bound { value, .. } => Some(value.as_str()),
            _ => None,
        });
        assert_eq!(value == Some("28"), holds, "{row}");
        assert!(d.is_none_or(|c| c.verify()), "{row}");
    }
}

#[test]
fn a_pair_stands_only_for_sums() {
    for goal in [
        // The least square of this sum is 0, not the square of an average.
        "minimum sum(i<j: dot(v(i),v(j)))^2",
        "minimum sum(i<j: dot(v(i),v(j)))*sum(i<j: dot(v(i),v(j)))",
        "minimum 1/sum(i<j: distance2(v(i),v(j)))",
        "minimum max(i<j: dot(v(i),v(j)))^2",
        "maximum sum(i<j: dot(v(i),v(j)))-product(i<j: distance2(v(i),v(j)))",
        // One point of a pair, two of a point, and a point that is not there.
        "minimum sum(i<j: dot(v(i),v(i)))",
        "minimum sum(i: dot(v(i),v(j)))",
        "minimum sum(i<j: dot(v(i),v(k)))",
        "minimum sum(i<j: dot(v(i),w(j)))",
        // The least value of a largest value only.
        "maximum max(i<j: dot(v(i),v(j)))",
        "minimum min(i<j: dot(v(i),v(j)))",
        "minimum sum(i<j: indicator(dot(v(i),v(j))=0))",
        // Two equal points have no distance to divide by.
        "minimum sum(i<j: 1/distance2(v(i),v(j)))",
        "minimum",
        "",
    ] {
        let d = discover(&sphere(3, 2, goal), WORK);
        assert!(d.certificate.is_none(), "{goal}: {:?}", d.certificate);
        assert!(d.partial.is_none(), "{goal}: {:?}", d.partial);
    }
    for head in [
        "v[2] in 2",
        "v[3] in 1",
        "v[1025] in 2",
        "v[3] in 65",
        "v[99999999999999999999] in 2",
        "1[3] in 2",
        "v[3]",
    ] {
        let q =
            format!("Model points {head}; all i: norm2(v(i))=1; minimum sum(i<j: dot(v(i),v(j)))");
        assert!(discover(&q, WORK).certificate.is_none(), "{head}");
    }
}

#[test]
fn averages_need_positive_tables_of_small_degree() {
    let problem = sphere(3, 2, "minimum sum(i<j: dot(v(i),v(j)))");
    let c = discover(&problem, WORK).certificate.unwrap();
    let c = serde_json::to_value(&c).unwrap();
    assert_eq!(c["answer"]["value"], "-3/2");
    let averages = &c["answer"]["proof"]["squares"]["averages"];
    assert!(verifies(&c) && averages["tables"].is_array(), "{averages}");
    let table = |zone: u64, basis: Value, gram: Value| {
        let mut c = c.clone();
        c["answer"]["proof"]["squares"] = json!({"squares":[],
            "averages":{"tables":[{"zone":zone,"basis":basis,"gram":gram}]}});
        c
    };
    let one = json!([[[0, "1"]]]);
    // Half of the squared length of the sum of all points.
    assert!(verifies(&table(1, one.clone(), json!([["1/2"]]))));
    for bad in [
        table(1, one.clone(), json!([["-1/2"]])),
        table(1, json!([[[1, "1"]]]), json!([["1/2"]])),
        table(1, one.clone(), json!([["1/2", "0"]])),
        table(1, one.clone(), json!([])),
        table(61, one.clone(), json!([["1/2"]])),
        table(1 << 31, one.clone(), json!([["1/2"]])),
        table(u64::from(u32::MAX), one, json!([["1/2"]])),
    ] {
        assert!(!verifies(&bad), "{bad}");
    }
}

/// The least distance of n points in d dimensions at squared length r,
/// with every pair written out.
fn apart(n: usize, d: usize, r: usize) -> String {
    let v = |i: usize, j: usize| format!("u{i}v{j}");
    let sum = |f: &dyn Fn(usize) -> String| (0..d).map(f).collect::<Vec<_>>().join("+");
    let names: Vec<String> = (0..n).flat_map(|i| (0..d).map(move |j| v(i, j))).collect();
    let mut p = format!("Model real t,{}", names.join(","));
    for i in 0..n {
        p += &format!("; {}={r}", sum(&|j| format!("{}^2", v(i, j))));
        for k in 0..i {
            p += &format!("; t<={}", sum(&|j| format!("({}-{})^2", v(i, j), v(k, j))));
        }
    }
    format!("{p}; maximum t")
}

#[test]
fn one_strict_pair_keeps_the_value_if_a_pair_is_farther() {
    // A hexagon has pairs farther apart than its sides, a triangle does not.
    for (n, d, value) in [(6, 2, Some("3")), (6, 3, Some("8")), (3, 2, None)] {
        let q = apart(n, d, d + 1).replacen("t<=", "t<", 1);
        let c = discover(&q, WORK).certificate;
        let got = c.as_ref().map(|c| &c.answer).and_then(|a| match a {
            Answer::Bound { value, .. } => Some(value.as_str()),
            _ => None,
        });
        assert_eq!(got, value, "{q}");
        assert!(c.is_none_or(|c| c.verify()), "{q}");
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn a_question_that_writes_out_all_pairs_has_a_lean_proof() {
    // Rows in another form or order, and one more that changes nothing.
    let square = "a^2+b^2=2; 2*d^2+2*c^2=4; e^2+f^2=2; h^2+g^2=2; a^2+1>0";
    let dots = "(a*c+b*d)^2+(a*e+b*f)^2+(a*g+b*h)^2+(c*e+d*f)^2+(c*g+d*h)^2+(e*g+f*h)^2";
    let inverses = "q*((a-e)^2+(b-f)^2)=1; p*((a-c)^2+(b-d)^2)=1; 3*r*((a-g)^2+(b-h)^2)=3; \
        s*((e-c)^2+(f-d)^2)=1; t*((c-g)^2+(h-d)^2)=1; u*((e-g)^2+(f-h)^2)=1";
    // Only points whose mark is one have to be apart.
    let marks = "a,b,c,d,e,f,m,n,p; a^2+b^2=1; c^2+d^2=1; e^2+f^2=1; m^2=m; n^2=n; p^2=p";
    let names = "a,b,c,d,e,f,g,h";
    let sum = "places.sum_nonneg";
    for (q, value, by) in [
        (
            format!("Model real {names}; {square}; minimum 3*({dots})-1"),
            "23",
            sum,
        ),
        (
            format!("Model positive p,q,r,s,t,u; real {names}; {square}; {inverses}; minimum p+q+r+s+t+u"),
            "5/4",
            sum,
        ),
        // Radon's theorem, with one pair that is farther apart.
        (apart(5, 3, 2).replacen("t<=", "t<", 1), "4", sum),
        // One coordinate is fixed.
        (
            format!(
                "Model real {marks}; (a-c)^2+(b-d)^2>=7/2*m*n; (a-e)^2+(b-f)^2>=7/2*m*p; \
                    (c-e)^2+(d-f)^2>=7/2*n*p; a=0; maximum m+2*n+3*p"
            ),
            "5",
            "places.count",
        ),
        // Fewer because of a row.
        (
            format!(
                "Model real {marks}; m*n*(a*c+b*d+1/3)<=0; m*p*(a*e+b*f+1/3)<=0; \
                    n*p*(c*e+d*f+1/3)<=0; 2*(m+n+p)<5; minimum 7-m-2*n-3*p"
            ),
            "2",
            "places.limit",
        ),
    ] {
        // Squares alone prove some of these too, and which proof comes first
        // depends on the rounding of the machine.
        let limits = Resources {
            without: Rules::NONE.with(Rule::Squares).with(Rule::Split),
            ..Resources::with_work(10 * WORK)
        };
        let c = discover_with_resources(&q, limits).certificate.unwrap();
        let answer = serde_json::to_value(&c.answer).unwrap();
        assert_eq!(answer["value"], value, "{q}");
        assert!(c.lean_source().unwrap().contains(by), "{q}");
        assert!(lean::verify_goal(&c).unwrap(), "{q}");
    }
}

#[test]
fn rows_of_a_pair_push_the_search() {
    // No dot product is positive: the axes with both signs. The goal alone
    // finds other points, and those break the row.
    let row = "all i<j: dot(v(i),v(j))<=0";
    for (count, dimension, goal, expected) in [
        (6, 3, "minimum sum(i<j: dot(v(i),v(j))^2)", 3),
        (8, 4, "minimum sum(i<j: dot(v(i),v(j)))", -4),
        (6, 3, "maximum sum(i<j: indicator(dot(v(i),v(j))=0))", 12),
        (20, 10, "maximum sum(i<j: indicator(dot(v(i),v(j))=0))", 180),
    ] {
        let problem = sphere(count, dimension, &format!("{row}; {goal}"));
        let d = discover(&problem, WORK);
        let c = d.certificate.unwrap_or_else(|| panic!("{problem}"));
        let Answer::Bound { value, .. } = &c.answer else {
            panic!("{problem}: {:?}", c.answer)
        };
        assert_eq!(*value, expected.to_string(), "{problem}");
        assert!(c.verify(), "{problem}");
        // Neither another value nor a row that the axes break holds.
        let mut v = serde_json::to_value(&c).unwrap();
        v["answer"]["value"] = (expected + 1).to_string().into();
        assert!(!verifies(&v), "{problem}");
        let mut strict = c.clone();
        strict.problem = problem.replace("<=0", "<0");
        assert!(!strict.verify(), "{problem}");
    }
}

#[test]
fn a_search_stops_once_it_meets_the_bound() {
    // As many lines at one angle as the bound of the lowest degree allows. A
    // search that went on after it met the bound would need more work.
    let goal = "all i<j: dot(v(i),v(j))^2<1; minimum max(i<j: dot(v(i),v(j))^2)";
    for (count, dimension, expected, work) in [(28, 7, "1/9", 500), (276, 23, "1/25", 50_000)] {
        let problem = sphere(count, dimension, goal);
        let d = discover(&problem, work);
        let c = d.certificate.unwrap_or_else(|| panic!("{problem}"));
        let Answer::Bound { value, .. } = &c.answer else {
            panic!("{problem}: {:?}", c.answer)
        };
        assert_eq!(value, expected, "{problem}");
        assert!(c.verify(), "{problem}");
        // Neither another value nor one more line holds.
        let mut v = serde_json::to_value(&c).unwrap();
        v["answer"]["value"] = format!("-{expected}").into();
        assert!(!verifies(&v), "{problem}");
        let mut more = c.clone();
        more.problem = sphere(count + 1, dimension, goal);
        assert!(!more.verify(), "{problem}");
    }
}
