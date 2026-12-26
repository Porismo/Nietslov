use nietslov::goal::{discover, Answer, BoundIdentity, DEFAULT_BUDGET};

const JOIN:&str="Model natural a,b,c,d,p,q,r,s,t; a>0; b>0; c>0; d>0; a^2+b^2=p^2; b^2+c^2=q^2; c^2+d^2=r^2; d^2+a^2=s^2; a<=t; b<=t; c<=t; d<=t; minimum t";
const SUM: &str = "Model natural u,v,w,t; u>0; v>0; w>0; u^2+2*v^2+3*w^2=t^2; minimum t";
const BITS: &str = "Space a,b,c,d,e,f,g,h,j in 0..1; where a+b!=c+d & a+b!=e+f & c+d!=e+f; count";

#[test]
fn attainment_alone_cannot_certify_a_minimum() {
    let result = discover(JOIN, DEFAULT_BUDGET);
    assert_eq!(result.factorization.unwrap().variables, 9);
    let mut c = result.certificate.unwrap();
    assert!(c.verify());
    assert!(c.lean_source().is_err());
    let Answer::Extremum {
        value,
        example,
        identity,
        ..
    } = &mut c.answer
    else {
        panic!()
    };
    assert_eq!(*identity, Some(BoundIdentity::Sublevel));
    assert_eq!(value, "4");
    // All constraints still hold with this strictly looser upper bound.
    *value = "5".into();
    example.insert("t".into(), "5".into());
    assert!(!c.verify());
    let short = discover(JOIN, result.work - 1);
    assert!(short.certificate.is_none());
    assert_eq!(short.reason.as_deref(), Some("budget exhausted"));
}

/// The least `t` that some values up to it allow.
fn least(sound: impl Fn(u64, [u64; 4]) -> bool) -> String {
    let ways = |t: u64| {
        (1..=t.pow(4)).any(|n| {
            let x = std::array::from_fn(|i| (n - 1) / t.pow(i as u32) % t + 1);
            sound(t, x)
        })
    };
    (1..20).find(|&t| ways(t)).unwrap().to_string()
}
fn square(n: u64) -> bool {
    n.isqrt().pow(2) == n
}

#[test]
fn joins_preserve_guards_domains_and_output_coordinates() {
    for s in [
        // Nothing bounds d.
        JOIN.replace("d<=t; ", ""),
        JOIN.replace("natural", "positive"),
        JOIN.replace("a>0", "a>0 | d=0"),
        // Nothing at all is possible, whatever t is.
        JOIN.replace("b>0", "b>0; a=2"),
        JOIN.replace("c,d", "c,c"),
    ] {
        assert!(discover(&s, DEFAULT_BUDGET).certificate.is_none(), "{s}");
    }
    // No two positive squares add up to 16, which the ranges alone show.
    let none = JOIN.replace("p^2", "p^2; p=4");
    assert!(!(1..4).any(|a: u64| square(16 - a * a)));
    let mut c = discover(&none, DEFAULT_BUDGET).certificate.unwrap();
    assert_eq!(c.answer, Answer::Empty);
    assert!(c.verify());
    c.problem = c.problem.replace("p=4", "p=5");
    assert!(!c.verify());
    let ring = |[a, b, c, d]: [u64; 4]| {
        [(a, b), (b, c), (c, d)]
            .iter()
            .all(|(x, y)| square(x * x + y * y))
    };
    let ties = |[a, _, _, d]: [u64; 4]| d * d + a * a;
    for (s, value) in [
        (
            JOIN.replace("s^2", "r^2"),
            least(|_, x| ring(x) && ties(x) == x[2].pow(2) + x[3].pow(2)),
        ),
        (
            JOIN.replace("a<=t", "a<t"),
            least(|t, x| ring(x) && square(ties(x)) && x[0] < t),
        ),
        (
            JOIN.replace("s^2", "s^2+t"),
            least(|t, x| ring(x) && ties(x) >= t && square(ties(x) - t)),
        ),
    ] {
        let mut c = discover(&s, DEFAULT_BUDGET).certificate.unwrap();
        assert!(c.verify(), "{s}");
        assert!(
            matches!(&c.answer, Answer::Extremum{value: v, ..} if *v == value),
            "{s}"
        );
        if let Answer::Extremum { example, .. } = &mut c.answer {
            example.insert("b".into(), "1".into());
        }
        assert!(!c.verify());
    }
    let swapped = JOIN
        .replace("a^2+b^2=p^2", "p^2=b^2+a^2")
        .replace("d<=t", "t>=d")
        .replace("a>0", "a>=4");
    let c = discover(&swapped, DEFAULT_BUDGET).certificate.unwrap();
    assert!(c.verify());
    assert!(matches!(c.answer,Answer::Extremum{ref value,..} if value=="4"));
}

#[test]
fn additive_fibres_use_the_original_domain() {
    let result = discover(SUM, DEFAULT_BUDGET);
    assert_eq!(result.factorization.unwrap().variables, 4);
    let mut c = result.certificate.unwrap();
    assert!(c.verify());
    let Answer::Extremum { example, value, .. } = &mut c.answer else {
        panic!()
    };
    assert_eq!(value, "3");
    example.insert("v".into(), "0".into());
    assert!(!c.verify());
    let d = discover(&SUM.replace("natural", "real"), DEFAULT_BUDGET);
    assert!(d.factorization.is_none());
    let total = |u: u64, v: u64, w: u64| u * u + 2 * v * v + 3 * w * w;
    let least = |sound: &dyn Fn(u64, u64, u64, u64) -> bool| {
        let all = |t: u64, top: u64| {
            (1..=top.pow(3)).any(|n| {
                let [u, v, w] = [0, 1, 2].map(|i| (n - 1) / top.pow(i) % top + 1);
                sound(t, u, v, w)
            })
        };
        (1..20).find(|&t| all(t, 30)).unwrap().to_string()
    };
    for (problem, value) in [
        (
            SUM.replace("t^2", "t^3"),
            least(&|t, u, v, w| total(u, v, w) == t.pow(3)),
        ),
        (
            SUM.replace("w>0", "w>0; w=u"),
            least(&|t, u, v, w| total(u, v, w) == t * t && w == u),
        ),
        // u^2+5*v^2 leaves w free, so any w will do.
        (
            SUM.replace("3*w^2", "3*v^2"),
            least(&|t, u, v, _| u * u + 5 * v * v == t * t),
        ),
    ] {
        let c = discover(&problem, DEFAULT_BUDGET).certificate.unwrap();
        assert!(c.verify());
        assert!(matches!(&c.answer, Answer::Extremum{value: v, ..} if *v == value));
    }
    let zero = SUM.replace("u>0; v>0; w>0; ", "");
    let c = discover(&zero, DEFAULT_BUDGET).certificate.unwrap();
    assert!(c.verify());
    assert!(matches!(c.answer,Answer::Bound{ref value,..} if value=="0"));
}

#[test]
fn compact_only_complete_distinctness_graphs() {
    for (s, n, k) in [
        (BITS.to_owned(), "96", 3),
        (BITS.replace("c+d!=e+f", "c+d!=a+b"), "208", 0),
        (BITS.replace("c+d!=e+f", "c+d!=c+d"), "0", 0),
    ] {
        let d = discover(&s, 512);
        assert_eq!(d.factorization.unwrap().all_different, k);
        assert!(discover(&s, d.work - 1).certificate.is_none());
        let c = d.certificate.unwrap();
        assert!(c.verify());
        assert_eq!(c.answer, Answer::Count { count: n.into() });
    }
}

#[test]
fn shared_arithmetic_preserves_aliases_powers_multiplicity_and_shape() {
    let s="Space a,b,c,d,e,f,g,h,j in [1]; x in [-2,-2,3]; let l=x+a; let r=l*l; where max(r,1)=1; count";
    let c = discover(s, DEFAULT_BUDGET).certificate.unwrap();
    assert!(c.verify());
    assert_eq!(c.answer, Answer::Count { count: "2".into() });
    // The third value has more than six hundred digits.
    let c = discover(&s.replace("l*l", "(l^32)^32"), DEFAULT_BUDGET);
    let c = c.certificate.unwrap();
    assert!(c.verify());
    assert_eq!(c.answer, Answer::Count { count: "2".into() });
    let matrix = "Space a,b,c,d,e,f,g,h,j in 0..1; maximum det([[a,b,c],[d,e,f],[g,h,j]])";
    let c = discover(matrix, DEFAULT_BUDGET).certificate.unwrap();
    assert!(c.verify());
    assert_eq!(c.answer, Answer::Value { value: "2".into() });
    for bad in [
        matrix.replace("h,j]]", "h]]"),
        s.replace("l*l", "r*r"),
        s.replace("l*l", "l*l; let r=0"),
        s.replace("l*l", "l/0"),
        s.replace("count", "count junk"),
    ] {
        assert!(
            discover(&bad, DEFAULT_BUDGET).certificate.is_none(),
            "{bad}"
        );
    }
}

#[test]
fn roots_and_coefficients_must_be_exact() {
    for (rhs, n) in [("z^3", "4"), ("2*z^3", "1"), ("3*z^2", "2"), ("5*z", "3")] {
        let s = format!("Model natural x,y,z,t; x>0; y>0; x+y={rhs}; t>=x; t>=y; minimum t");
        let c = discover(&s, DEFAULT_BUDGET).certificate.unwrap();
        assert!(c.verify());
        assert!(matches!(c.answer,Answer::Extremum{ref value,..} if value==n));
    }
}

#[test]
#[cfg(target_pointer_width = "64")]
fn explicit_work_limits_reach_the_finite_search() {
    use nietslov::goal::MAX_EXTENDED_BUDGET;
    assert_eq!(MAX_EXTENDED_BUDGET, usize::MAX);
    // Ten unknowns are free and the last one reaches 111 at most.
    let q = "Space a,b,c,d,e,f,g,h,j,k,l in 1..11; maximum (a+100)^32";
    let value = nietslov::Nat::from(111u8).pow(32).to_string();
    for work in [DEFAULT_BUDGET, usize::MAX] {
        let c = discover(q, work).certificate.unwrap();
        assert_eq!(
            c.answer,
            Answer::Value {
                value: value.clone()
            }
        );
        assert!(c.verify());
    }
    // Such numbers leave only a visit to every choice, one unit each.
    let all = q.replace("(a+100)", "(a+b+c+d+e+f+g+h+j+k+l+100)");
    let short = discover(&all, 1000);
    assert_eq!(short.work, 1000);
    assert_eq!(short.reason.as_deref(), Some("budget exhausted"));
}

/// The best value of `f` over the points of a box where it is defined.
fn extreme(
    max: bool,
    r: std::ops::RangeInclusive<i64>,
    f: impl Fn(i64, i64, i64) -> Option<i64>,
) -> String {
    let mut values = vec![];
    for a in r.clone() {
        for b in r.clone() {
            values.extend(r.clone().filter_map(|c| f(a, b, c)));
        }
    }
    let best = if max {
        values.iter().max()
    } else {
        values.iter().min()
    };
    best.unwrap().to_string()
}

/// Where a factor that can be zero is not zero, a bounded product bounds the
/// other factor, which is free otherwise.
#[test]
fn a_factor_that_can_be_zero_splits_the_search() {
    let (n, z) = (0..=40, -40..=40);
    let cases = [
        (
            "Model natural a,b,c; a*b+c^2=0; maximum 7*a*b+3*c",
            extreme(true, n.clone(), |a, b, c| {
                (a * b + c * c == 0).then_some(7 * a * b + 3 * c)
            }),
        ),
        (
            "Model natural a,b,c; a*b+c^2=1; maximum 7*a*b+3*c",
            extreme(true, n.clone(), |a, b, c| {
                (a * b + c * c == 1).then_some(7 * a * b + 3 * c)
            }),
        ),
        (
            "Model natural a,b,c; a*b+c^2=1; minimum 7*a*b+3*c",
            extreme(false, n.clone(), |a, b, c| {
                (a * b + c * c == 1).then_some(7 * a * b + 3 * c)
            }),
        ),
        (
            "Model natural a,b,c; a*b+c^2=4; maximum 5*a*b+c",
            extreme(true, n.clone(), |a, b, c| {
                (a * b + c * c == 4).then_some(5 * a * b + c)
            }),
        ),
        (
            "Model natural x,y,z; x*y+y*z+z*x=1; maximum x+y+z",
            extreme(true, n.clone(), |x, y, z| {
                (x * y + y * z + z * x == 1).then_some(x + y + z)
            }),
        ),
        (
            "Model natural x,y,k; x=k*y; k>=2; x<=25; maximum x+y",
            extreme(true, n.clone(), |x, y, k| {
                (x == k * y && k >= 2 && x <= 25).then_some(x + y)
            }),
        ),
        (
            "Model natural w,h; w*h=36; maximum 2*w+2*h",
            extreme(true, n, |w, h, c| {
                (c == 0 && w * h == 36).then_some(2 * w + 2 * h)
            }),
        ),
        (
            "Model integer a,b; a*b=12; maximum a-b",
            extreme(true, z.clone(), |a, b, c| {
                (c == 0 && a * b == 12).then_some(a - b)
            }),
        ),
        (
            "Model integer a,b; a*b=-30; minimum a+b",
            extreme(false, z, |a, b, c| {
                (c == 0 && a * b == -30).then_some(a + b)
            }),
        ),
    ];
    for (s, expected) in cases {
        let mut c = discover(s, DEFAULT_BUDGET).certificate.expect(s);
        assert!(c.verify(), "{s}");
        let (Answer::Extremum { value, .. } | Answer::Bound { value, .. }) = &mut c.answer else {
            panic!("{s}")
        };
        assert_eq!(*value, expected, "{s}");
        *value = format!("{expected}1");
        assert!(!c.verify(), "{s}");
    }
}

/// The least greatest part of a number that is a sum of two like powers in
/// so many ways, by brute force over parts up to `top`.
fn least_part(power: u32, ways: usize, top: u64) -> String {
    let mut sums = std::collections::BTreeMap::<u64, Vec<u64>>::new();
    for a in 1..=top {
        for b in a..=top {
            sums.entry(a.pow(power) + b.pow(power)).or_default().push(b);
        }
    }
    // The ways with the least greatest parts, listed from the least.
    let least = sums.values().filter_map(|b| b.iter().rev().nth(ways - 1));
    least.min().unwrap().to_string()
}

/// A row that holds an unknown alone, as c*y^k, gives it as an exact root, so
/// only the other unknowns are listed, and rows that share unknowns join on
/// them.
#[test]
fn unknowns_that_a_row_fixes_are_solved_and_rows_join_on_them() {
    let two = "Model natural a,b,c,d,n; a>0; a<=b; a<c; c<=d; a^3+b^3=n; c^3+d^3=n; minimum b";
    let cases = [
        (two.to_string(), least_part(3, 2, 40)),
        (two.replace('3', "4"), least_part(4, 2, 200)),
        (
            two.replace("d; a", "d; c<e; e<=f; a")
                .replace("d,n", "d,e,f,n")
                .replace("=n; m", "=n; e^3+f^3=n; m"),
            least_part(3, 3, 500),
        ),
    ];
    for (s, expected) in cases {
        let mut c = discover(&s, 1 << 26).certificate.expect(&s);
        assert!(c.verify(), "{s}");
        let Answer::Extremum { value, .. } = &mut c.answer else {
            panic!("{s}")
        };
        assert_eq!(*value, expected, "{s}");
        *value = format!("{expected}1");
        assert!(!c.verify(), "{s}");
    }
}
