use nietslov::{
    goal::{discover, Answer, DEFAULT_BUDGET},
    lean,
};

#[path = "common/worked.rs"]
mod worked;

#[test]
fn certificates_bind_the_objective_and_attaining_assignment() {
    for key in [
        "best-turn-of-a-frame",
        "largest-discriminant",
        "quartic-on-a-sphere",
    ] {
        let q = &*worked::question(key);
        let d = discover(q, DEFAULT_BUDGET);
        let c = d.certificate.unwrap();
        assert!(c.verify());
        assert!(discover(q, d.work / 2).work <= d.work / 2);
        assert!(discover(q, 0).certificate.is_none());
        let mut bad = c.clone();
        let (Answer::Extremum { example, .. } | Answer::Bound { example, .. }) = &mut bad.answer
        else {
            panic!()
        };
        *example.values_mut().next().unwrap() = "123".into();
        assert!(!bad.verify());
        let mut bad = c;
        let (Answer::Extremum { value, .. } | Answer::Bound { value, .. }) = &mut bad.answer else {
            panic!()
        };
        *value = "7".into();
        assert!(!bad.verify());
    }
}

#[test]
fn the_value_may_be_a_product_of_roots_of_the_example() {
    // The example has the roots of 2 and of 10.
    let q = "Model real x,y,z; x^2+y^2+z^2=1; maximum x*y+2*y*z";
    let c = discover(q, DEFAULT_BUDGET).certificate.unwrap();
    assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == "0 + 1/2*sqrt(5)"));
    assert!(c.verify());
}

#[test]
fn directions_and_signs_are_not_interchangeable() {
    for h in 2..6 {
        let q =
            format!("Model real a,b,c,d; a^2+b^2=1; c^2+d^2=1; a*c+b*d=0; maximum {h}*a+b+c+7*d");
        let c = discover(&q, DEFAULT_BUDGET).certificate.unwrap();
        let (Answer::Extremum { value, .. } | Answer::Bound { value, .. }) = &c.answer else {
            panic!()
        };
        assert_eq!(*value, (h + 7).to_string());
        assert!(c.verify());
        let mut wrong = c;
        wrong.problem = q.replace("a*c+b*d=0", "a*c+b*c=0");
        assert!(!wrong.verify());
    }
    // Neither has the shape above. Both values are irrational.
    let q = "Model real x,y; x^2+y^2=1; x<1; maximum x^3*y";
    let c = discover(q, DEFAULT_BUDGET).certificate.unwrap();
    assert!(c.verify());
    assert!(matches!(&c.answer, Answer::Bound { value, .. } if value == "0 + 3/16*sqrt(3)"));
    let q = "Model real a,b,c,d; a^2+b^2+a*c=1; c^2+d^2=1; b*d=0; maximum 4*a+b+c+7*d";
    let mut c = discover(q, DEFAULT_BUDGET).certificate.unwrap();
    assert!(c.verify());
    let Answer::Bound { value, .. } = &mut c.answer else {
        panic!()
    };
    assert!(value.contains("root("));
    *value = "11".into();
    assert!(!c.verify());
}

#[test]
#[ignore = "requires pinned Lean"]
fn translated_and_scaled_extrema_verify() {
    for q in ["Model real u,v,w; u^2+v^2+w^2=2; minimum 3*(u^2-v^2)^2+4*(w*u+w*v)^2",
        "Model real a,b,c,d; a+b+c+d=8; a^2+b^2+c^2+d^2=19; maximum ((a-d)*(a-b)*(a-c)*(b-c)*(d-b)*(d-c))^2"] {
        let c=discover(q,DEFAULT_BUDGET).certificate.unwrap();
        assert!(lean::verify_goal(&c).unwrap());
    }
}

#[test]
fn coalesce_bounded_summands_without_expanding_oversized_products() {
    let a = discover("Evaluate (2+3)^12+1", DEFAULT_BUDGET);
    assert!(matches!(a.certificate.unwrap().answer,Answer::Value{value} if value=="244140626"));
    let p="Model real a,b,c,d; a+b+c+d=0; a^2+b^2+c^2+d^2=6; minimum 11-2*((a-b)*(a-c)*(a-d)*(b-c)*(b-d)*(c-d))^2";
    let c = discover(p, DEFAULT_BUDGET).certificate.unwrap();
    assert!(matches!(&c.answer,Answer::Bound{value,..} if value=="-853"));
    assert!(c.verify());
    let c = discover(&p.replace(")^2", ")^3"), DEFAULT_BUDGET)
        .certificate
        .unwrap();
    assert!(matches!(&c.answer,Answer::Bound{value,..} if value=="11 + -10368*sqrt(3)"));
    // With one more term the product is not all that counts.
    let oversized = p.replace(")^2", ")^3+a");
    assert!(discover(&oversized, DEFAULT_BUDGET).certificate.is_none());
}

#[test]
#[ignore = "requires pinned Lean"]
fn a_bound_by_pieces_has_a_lean_proof() {
    let on_circle = "Model positive p,q,r; real a,b,c,d,e,f; a^2+b^2=2; c^2+d^2=2; e^2+f^2=2; \
        ((a-c)^2+(b-d)^2)*p^2=1; ((a-e)^2+(b-f)^2)*q^2=1; ((c-e)^2+(d-f)^2)*r^2=1; minimum ";
    let points = ["a,b,c,d", "e,f,g,h", "m,n,o,p", "q,r,s,t", "u,v,w,x"].map(|p| p.split(','));
    let mut apart = format!(
        "Model real y,{}",
        points.clone().map(Vec::from_iter).concat().join(",")
    );
    for (i, p) in points.iter().enumerate() {
        apart += &format!(
            "; {}<=2",
            p.clone()
                .map(|x| format!("{x}^2"))
                .collect::<Vec<_>>()
                .join("+")
        );
        for q in &points[..i] {
            let own = p
                .clone()
                .zip(q.clone())
                .map(|(x, y)| format!("({x}-{y})^2"));
            apart += &format!("; {}>=y", own.collect::<Vec<_>>().join("+"));
        }
    }
    for (q, value) in [
        // Each share divides by the sum of the others.
        (
            "Model positive a,b,c,d,e,p,q,r,s,t; 2*a=(b+c+d+e)*p; 2*b=(a+c+d+e)*q; \
                2*c=(a+b+d+e)*r; 2*d=(a+b+c+e)*s; 2*e=(a+b+c+d)*t; minimum p+q+r+s+t",
            "5/2",
        ),
        (
            "Model positive a,b,c,d,e,p,q,r,s,t; a+b+c+d+e=15; (b+c+d+e)*p=a^2; (a+c+d+e)*q=b^2; \
                (a+b+d+e)*r=c^2; (a+b+c+e)*s=d^2; (a+b+c+d)*t=e^2; minimum p+q+r+s+t",
            "15/4",
        ),
        (&format!("{on_circle}p+q+r"), "0 + 1/2*sqrt(6)"),
        (&format!("{on_circle}p^4+q^4+r^4+2"), "25/12"),
        (&format!("{apart}; maximum y"), "5"),
    ] {
        let c = discover(q, DEFAULT_BUDGET).certificate.unwrap();
        let answer = serde_json::to_value(&c.answer).unwrap();
        assert_eq!(answer["value"], value, "{q}");
        assert!(answer["proof"]["split"].is_object(), "{q}");
        assert!(lean::verify_goal(&c).unwrap(), "{q}");
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn every_kind_of_row_has_a_lean_proof() {
    for (q, value, part) in [
        (
            "Model real x,y; x^2=3; y^2=2; x>0; y>0; x!=y; minimum x^2*y^2+(x+y)^2-2*x*y",
            "11",
            "⟨.down 3, row2,",
        ),
        (
            "Model real x,y; x^2+y^2=2; x*y!=1; minimum (x+y)^4+(x*y+1)^2",
            "0",
            "⟨.up 0, row0,",
        ),
        (
            "Model real x,y; 1/3<x; x<=5/2; y^2<=x; minimum y^4+(x-1)^2-2*y^2",
            "-1",
            "(1/3 : K) < v0",
        ),
        (
            "Model nonnegative a,b,c; a+b+c=3; maximum a*b^2+b*c^2+c*a^2+a*b*c",
            "4",
            "[0, ",
        ),
        (
            "Model real x,y; x+y=3; x*y=1; x>y; find x^4+y^4",
            "47",
            "roots [",
        ),
        (
            "Model positive x,y,z; x*y+y*z+z*x>=12; minimum x+y+z",
            "6",
            "have h4 : (0 : K) ≤ ",
        ),
        (
            "Model positive x,y,z; x*y*z+x^3>=2; x<=y; y<=z; minimum x+y+z",
            "3",
            ".pow ",
        ),
        (
            "Model real x,y,w; x>=w; y>=w; (x-w)*(y-w)>=16; minimum x+y-2*w",
            "8",
            "(at2.drop 2)",
        ),
    ] {
        let c = discover(q, DEFAULT_BUDGET).certificate.unwrap();
        assert_eq!(
            serde_json::to_value(&c.answer).unwrap()["value"],
            value,
            "{q}"
        );
        assert!(c.lean_source().unwrap().contains(part), "{q}");
        assert!(lean::verify_goal(&c).unwrap(), "{q}");
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn every_change_of_the_point_has_a_lean_proof() {
    for (q, value, part) in [
        // Two turns about a common axis, and three in space.
        (
            "Model real a,b,c,d; a^2+b^2=1; c^2+d^2=1; maximum (a*c+b*d)*(a*d-b*c)",
            "1/2",
            "turned archimedean",
        ),
        (
            "Model real x,y,z,u,v,w; x^2+y^2+z^2=1; u^2+v^2+w^2=1; maximum (x*u+y*v+z*w)^3",
            "1",
            "turned archimedean",
        ),
        // After the turn the other unknowns are counted from the best point.
        (
            "Model real a,b,c,d,e,f,m,n,p; a^2+b^2=2; 2*d^2+2*c^2=4; e^2+f^2=2; m^2=m; \
                n*(n-1)=0; 2*p-2*p*p=0; m*n*(a*c+b*d+1/2)<=0; m*p*(a*e+b*f)<=-1/2*m*p; \
                2*n*p*(c*e+d*f)+n*p<=0; 2*(m+n+p)<5; minimum 7-m-2*n-3*p",
            "2",
            "turned archimedean",
        ),
        (
            "Model positive a,b,c,p,q,r; p*(b+c)=a; q*(c+a)=b; r*(a+b)=c; minimum p+q+r",
            "3/2",
            ":= scaled ",
        ),
        // The factor comes after an unknown that was solved for.
        (
            "Model positive a,b,c; c=a+b; a>=2*b; real t; t*c=a; minimum t",
            "2/3",
            ":= scaled ",
        ),
        (
            "Model real a,b,c; a>=0; b>=0; c>=0; a<=3/2; b<=3/2; c<=3/2; \
             maximum (a-b)^2+(b-c)^2+(a-c)^2",
            "9/2",
            ":= sorted ",
        ),
        (
            "Model real a,b,c; (a-b)^2<=1; (b-c)^2<=1; (a-c)^2<=1; \
             maximum (a-b)^2+(b-c)^2+(a-c)^2",
            "2",
            ":= sorted ",
        ),
        // One factor has the sign that the product and the other one have.
        (
            "Model real x,y; x>0; x*(y+1)>=1; x<=2; minimum y",
            "-1/2",
            ":= factor_more ",
        ),
        (
            "Model real x,y,z; x>0; x*(y-z)>=1; z>=0; x<=1; minimum y",
            "1",
            ":= factor_more ",
        ),
        (
            "Model real x,y; x<0; y<-1; minimum x/(y+1)+(y+1)/x",
            "2",
            ":= factor_more ",
        ),
    ] {
        let c = discover(q, DEFAULT_BUDGET).certificate.unwrap();
        assert_eq!(
            serde_json::to_value(&c.answer).unwrap()["value"],
            value,
            "{q}"
        );
        assert!(c.lean_source().unwrap().contains(part), "{q}");
        assert!(lean::verify_goal(&c).unwrap(), "{q}");
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn an_irrational_best_value_is_named_before_the_question() {
    for (q, value, part) in [
        (
            "Model positive x,y,z; x*y+y*z+z*x>=1; minimum x+y+z",
            "0 + 1*sqrt(3)",
            "∃ z0 : K, ((0 : K) ≤ z0 ∧ (z0 ^ (2 : Nat)) = (3 : K)) ∧",
        ),
        (
            "Model real x,y; x+y>=0; x^3+3*x^2*y+3*x*y^2+y^3>=2; minimum x+y",
            "0 + 1*root([-2, 0, 0, 1], 161/128, 323/256)",
            "z0 ≤ (323/256 : K) ∧ (z0 ^ (3 : Nat)) = (2 : K)",
        ),
        // The squares have roots as well, here one and there one in another.
        (
            "Model real x,y; x^2+y^2=1; maximum x*y+x",
            "0 + 3/4*sqrt(3)",
            "gap low0",
        ),
        (
            "Model real x,y; x^4+y^4=1; maximum x+y",
            "0 + 1*sqrt(0 + 2*sqrt(2))",
            "gap high1",
        ),
        // The polynomial falls where it is zero, and that is below zero.
        (
            "Model real x,y; x^2+4*y^2=1; maximum x*y-2*y+x^2",
            "0 + -1*root([-1879/1280, -13/5, 11/40, 12/5, 1], -379/256, -189/128)",
            "z0 ≤ (-189/128 : K) ∧ ",
        ),
    ] {
        let c = discover(q, DEFAULT_BUDGET).certificate.unwrap();
        let answer = serde_json::to_value(&c.answer).unwrap();
        assert_eq!(answer["value"], value, "{q}");
        assert!(c.lean_source().unwrap().contains(part), "{q}");
        assert!(lean::verify_goal(&c).unwrap(), "{q}");
    }
}

#[test]
#[ignore = "requires pinned Lean"]
fn a_bound_on_quotients_has_a_lean_proof() {
    for (q, value, part) in [
        (
            "Model positive a,b,c; a+b+c=1; minimum a/(1-a)+b/(1-b)+c/(1-c)",
            "3/2",
            "((1 : K) - v0) ≠ (0 : K) ∧ ",
        ),
        // Divisors below zero, by their own sign or by the rows.
        (
            "Model real x,y; x<0; y>0; maximum x/y+y/x",
            "-2",
            "undone (low ",
        ),
        (
            "Model real x,y; x^2+y^2<=1; minimum 1/(x^2+y^2-4)",
            "-1/3",
            "undone (low ",
        ),
        // Powers, numbers and quotients inside a divisor.
        (
            "Model positive x,y; minimum x^2/(3*y^2)+(12*y^2)/x^2",
            "4",
            "powered ",
        ),
        (
            "Model positive x,y; minimum (x/y+1)/(y/x+1)+y/x",
            "2",
            "undone_pos ",
        ),
        // The certificate has a bound for the divisor, so it is no premise.
        (
            "Model real x,y; x^2+y^2=1; maximum 1/(x*y-3)",
            "-2/7",
            "= (1 : K)) → ((v0 * v1) - (3 : K)) ≠ (0 : K) ∧ ",
        ),
        (
            "Model real x,y; minimum (x+y)/(x^2-x*y+y^2+1)",
            "-1",
            "undone (high ",
        ),
        // Whole numbers live in a field of fractions.
        (
            "Model natural x,y; x>=1; y>=1; minimum (x+y)^2/(x*y)",
            "4",
            "abbrev K := Rat",
        ),
    ] {
        let c = discover(q, DEFAULT_BUDGET).certificate.unwrap();
        let answer = serde_json::to_value(&c.answer).unwrap();
        assert_eq!(answer["value"], value, "{q}");
        assert!(c.lean_source().unwrap().contains(part), "{q}");
        assert!(lean::verify_goal(&c).unwrap(), "{q}");
    }
}
