use nietslov::goal::{discover, discover_with_resources, Answer, Resources, DEFAULT_BUDGET};

const RING:&str="Space a,b,c,d,e,f,g,h,j,k,l,m,n,o,p,q in 0..1; where a*b=b & a=q*a & b*c=c & d=c*d & e=d*e & f=e*f & f*g=g & g*h=h & j=h*j & j*k=k & k*l=l & m=l*m & m*n=n & o=n*o & o*p=p & p*q=q; count";

fn answer(problem: &str) -> String {
    let result = discover(problem, DEFAULT_BUDGET);
    let mut c = result
        .certificate
        .unwrap_or_else(|| panic!("{:?}", result.reason));
    assert!(c.verify());
    let (Answer::Value { value } | Answer::Count { count: value }) = &mut c.answer else {
        panic!()
    };
    let answer = std::mem::replace(value, "-973".to_owned());
    assert!(!c.verify());
    answer
}

#[test]
fn keep_all_variables_that_change_a_later_predicate() {
    assert_eq!(answer(RING), "2");
    assert_eq!(answer(&RING.replace("a=q*a", "a=1-q*a")), "15");
    assert_eq!(answer(&RING.replace("a=q*a", "a=1-q*a & a=0")), "0");
    assert_eq!(
        answer(&RING.replace("; count", "; expectation 2*(a-b)+q-5")),
        "-9/2"
    );
    assert_eq!(answer(&RING.replace("; count", "; sum a*q-b-5")), "-10");
    assert_eq!(
        answer(&RING.replace("; count", "; probability a+q>1 & b=p")),
        "1/2"
    );
}

#[test]
fn preserve_multiplicity_and_normalize_after_conditioning() {
    let head="Space x in [-2,-2,3]; a,b,c,d,e,f,g,h,j,k,l,m,n,o in 0..1; let t=max(0,x^2-5); where x+a<4";
    for (query, expected) in [
        ("count", "40960"),
        ("probability t>0", "1/5"),
        ("expectation x", "-1"),
        ("sum a", "16384"),
        ("minimum x-3*a", "-5"),
        ("maximum x+3*a", "3"),
    ] {
        assert_eq!(answer(&format!("{head}; {query}")), expected);
    }
    let impossible = head.replace("x+a<4", "x+a>8");
    assert_eq!(answer(&format!("{impossible}; count")), "0");
    assert_eq!(answer(&format!("{impossible}; sum t")), "0");
    for q in ["probability t>0", "expectation x", "minimum a", "maximum x"] {
        assert_eq!(
            discover(&format!("{impossible}; {q}"), DEFAULT_BUDGET)
                .reason
                .as_deref(),
            Some("empty conditioning space")
        );
    }
}

#[test]
fn replay_charges_transitions_and_memory_only_saves_them() {
    let d = discover_with_resources(RING, Resources::default());
    let c = d.certificate.unwrap();
    assert!(d.work < DEFAULT_BUDGET);
    let budget = Resources {
        table_bytes: d.resources.unwrap().peak_table_bytes,
        work: d.work,
        workers: None,
        ..Default::default()
    };
    assert!(c.verify_with_resources(budget).unwrap());
    let short = Resources {
        work: d.work - 1,
        ..budget
    };
    assert!(discover_with_resources(RING, short).certificate.is_none());
    assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
    let mut legacy = c.clone();
    legacy.finite = None;
    assert!(legacy.verify_with_resources(short).is_err());
    let bare = Resources {
        table_bytes: 0,
        ..Resources::default()
    };
    let r = discover_with_resources(RING, bare);
    assert_eq!(r.resources.unwrap().peak_table_bytes, 0);
    assert_eq!(r.certificate.unwrap().answer, c.answer);
    assert!(c.verify_with_resources(bare).unwrap());
}

#[test]
fn refuse_unrepresented_guards_and_incomplete_domains() {
    for s in [
        RING.replace("p*q", "missing"),
        RING.replace("0..1", "[]"),
        RING.replace("count", "probability 1=1 & o<"),
        RING.replace("a=q*a", "a=q*a & p=1=1"),
    ] {
        assert!(discover(&s, DEFAULT_BUDGET).certificate.is_none(), "{s}");
    }
}

#[test]
fn alternatives_bind_weaker_than_the_rest_of_the_row() {
    // The row now says: the first two hold, or q=1 and all that follow do.
    let changed = RING.replace("q*a", "a | q=1");
    let holds = |x: u32| {
        let at = |i: u32| x >> i & 1;
        let next = |i: u32| at(i) * at(i + 1) == at(i + 1);
        next(0) || at(15) == 1 && (1..15).all(next)
    };
    let count = (0..1u32 << 16).filter(|&x| holds(x)).count();
    assert_eq!(answer(&changed), count.to_string());
}

#[test]
fn equality_unions_count_a_repeated_success_only_once() {
    let p = "Space x,y in 0..2; let t=max(x,y); where (x=2 | y=2 | x=2) & t>0";
    assert_eq!(answer(&format!("{p}; expectation t")), "2");
    assert_eq!(answer(&format!("{p}; probability x=y")), "1/5");
    assert_eq!(answer(&format!("{p}; count")), "5");
    assert_eq!(
        answer("Space x,y in 0..2; let t=max(x,y); expectation t"),
        "13/9"
    );
}

#[test]
fn signed_balances_survive_a_change_of_order() {
    for axes in ["a,b,c,d,e,f,g,h", "a,c,e,g,b,d,f,h"] {
        let q = format!(
            "Space {axes} in 0..1; u,v,w in 1..7; where (1-a)+b=c+d & e+f=g+h & u+v=w; count"
        );
        assert_eq!(answer(&q), (6 * 6 * 21).to_string());
    }
}

#[test]
fn products_of_many_unknowns_split_into_factors() {
    let head = "Space a,b,c,d,e,f,g in 0..1";
    let p = "(1+a)*(1+b)*(1+c)*(1+d)*(1+e)*(1+f)*(1+g)";
    let small = format!("{head}; sum (1+a)*(1+b)*(1+c)*(1+d)*(1+e)*(1+f)");
    assert_eq!(answer(&small), "1458");
    let wide = format!("{head}; sum {p}");
    assert_eq!(answer(&wide), "2187");
    assert_eq!(answer(&format!("{head}; sum max(0,{p})")), "2187");
    assert_eq!(answer(&format!("{head}; probability {p}=4")), "21/128");
    assert_eq!(answer(&format!("{head}; let h={p}; where h=4; sum a")), "6");
    assert!(discover(&format!("{head}; sum 1/({p}-1)"), DEFAULT_BUDGET)
        .certificate
        .is_none());
}
