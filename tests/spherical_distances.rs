use nietslov::{
    execute,
    goal::{discover, Answer, BoundProof, Certificate, Resources, DEFAULT_BUDGET},
};
use serde_json::json;

#[path = "common/worked.rs"]
mod worked;

fn prove(p: &str, value: &str, work: usize) -> Certificate {
    let d = discover(p, work);
    let c = d.certificate.unwrap();
    assert!(matches!(&c.answer, Answer::Bound { value: v, .. } if v == value));
    assert_eq!(c.problem, p);
    assert!(c.verify());
    assert!(c.verify_with_resources(Resources::with_work(0)).is_err());
    c
}

#[test]
fn respect_original_coordinates_and_guards() {
    let q = &worked::request("four-points-far-apart-on-a-circle");
    let p = q["problem"].as_str().unwrap();
    let c = prove(p, "2", DEFAULT_BUDGET);
    assert_eq!(json!(c), execute(q).unwrap()["certificate"]);
    assert!(c.lean_source().is_err());
    prove(
        &p.replace("(x0-x1)^2+(y0-y1)^2>=b", "b<=(y1-y0)^2+(x0-x1)^2"),
        "2",
        DEFAULT_BUDGET,
    );
    prove("Model real p,q,r,s,t,u,v; p^2+q^2=2; r^2+s^2=2; u^2+v^2=2; (p-r)^2+(q-s)^2>=t; (u-p)^2+(v-q)^2>=t; (u-r)^2+(v-s)^2>=t; maximum t", "6", DEFAULT_BUDGET);
    prove(&p.replace("b>0", "b<=1"), "1", DEFAULT_BUDGET);
    // Three points on the circle and one farther out.
    prove(&p.replacen("=1", "=2", 1), "1 + 1*sqrt(2)", DEFAULT_BUDGET);
    // A square has pairs farther apart than its sides.
    prove(&p.replacen(">=b", ">b", 1), "2", DEFAULT_BUDGET);
    for problem in [
        p.replace("(x0-x1)^2+(y0-y1)^2", "(x0-y1)^2+(y0-x1)^2"),
        p.replace("(x0-x1)^2", "(y0-y1)^2"),
        p.replace("(x0-x1)^2+(y0-y1)^2", "(x0-x2)^2+(y0-y2)^2"),
        p.replacen("=1", "=2", 1),
        p.replace("b>0", "b<=1"),
        p.replace("maximum", "minimum"),
    ] {
        let mut bad = c.clone();
        bad.problem = problem.clone();
        assert!(!bad.verify(), "{problem}");
        // A changed question gets its own proof or no answer.
        let own = discover(&problem, DEFAULT_BUDGET).certificate;
        assert!(own.is_none_or(|c| c.problem == problem && c.verify()));
    }
    // The four points have whole coordinates, so the proof serves those too.
    let mut same = c.clone();
    same.problem = p.replace("real", "integer");
    assert!(same.verify());
}

#[test]
fn sign_witness_replays_without_search() {
    // Scale and permute the terms independently of their declarations.
    let mut p = "Model nonnegative t; real ".to_string();
    let names = (0..12)
        .flat_map(|j| ["x", "y", "z"].map(|a| format!("{a}{j}")))
        .collect::<Vec<_>>();
    p += &names.join(",");
    for j in 0..12 {
        p += &format!("; 7=z{j}^2+x{j}^2+y{j}^2");
        for i in 0..j {
            p += &format!("; t<=(y{i}-y{j})^2+(x{j}-x{i})^2+(z{i}-z{j})^2");
        }
    }
    p += "; maximum t";
    let c = prove(&p, "14 + -14/5*sqrt(5)", 2_000_000);
    assert!(discover(&p, 1200).certificate.is_none());
    for edit in 0..4 {
        let mut bad = c.clone();
        let Answer::Bound {
            value,
            points,
            proof: BoundProof::Squares(proof),
            ..
        } = &mut bad.answer
        else {
            unreachable!()
        };
        match edit {
            0 => *value = "14".into(),
            1 => points.clear(),
            2 => proof.squares.clear(),
            _ => proof.averages = None,
        }
        assert!(!bad.verify(), "{edit}");
    }
}
