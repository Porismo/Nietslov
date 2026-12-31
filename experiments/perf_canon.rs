//! Release-mode verification and timing study for the Nietslov Performance Canon
//! rollout across Tiers 0-3:
//! - Tier 0: Motzkin/Farkas closed-form linear & strict-linear real refutation
//!   (dissolving `multi-strict-refute` from 85 ms SDP to < 1 ms exact degree-0/1
//!   Lean-verifiable proof) and modular + Integer-Root-Theorem cubic dissolution
//!   in `goal_integers.rs`.
//! - Tier 1-2: Certified counterexample screening + HEUGCD / primitive-positive
//!   Sturm normalization in `goal_multiplier_pieces.rs`, single-pass
//!   Baur-Strassen value+gradient in `goal_multiplier_search.rs`, O(1) rational
//!   fast paths in `goal_surd.rs`, sorted slice merge in `goal_multipliers.rs`,
//!   and early maximal-degree separating-form exit + sparse-right powers in
//!   `goal_grobner.rs`.
//! - Tier 3: Portable SWAR `u128` `Monomial::join`/`signs`, zero-alloc scratch
//!   buffers in `goal_squares_numeric.rs`, structural `Kernel` dedup in
//!   `goal_squares_round.rs`, flat `Vec<u64>` modular matrices in `linear.rs`
//!   and `goal_grobner.rs`, `#![forbid(unsafe_code)]`, gold-standard LTO=fat
//!   CGU=1 release profile, and zero `simp_all` in `lean/*.lean`.
use super::sample;
use crate::{
    goal::{discover, Answer, DEFAULT_BUDGET},
    Result,
};
use serde_json::{json, Value};

struct Case<'a> {
    name: &'a str,
    problem: &'a str,
    budget: usize,
    max_work: usize,
    expect_lean: bool,
    check_monotone: bool,
    repeats: u32,
}

fn check_case(c: Case<'_>, check: impl Fn(&Answer) -> bool) -> Result<Value> {
    let Case {
        name,
        problem,
        budget,
        max_work,
        expect_lean,
        check_monotone,
        repeats,
    } = c;
    let d = discover(problem, budget);
    let cert = d
        .certificate
        .as_ref()
        .ok_or_else(|| format!("{name}: unsolved ({:?})", d.reason))?;
    if !check(&cert.answer) {
        return Err(format!("{name}: unexpected answer {:?}", cert.answer));
    }
    if !cert.verify() {
        return Err(format!("{name}: replay failed"));
    }
    if d.work == 0 || d.work > max_work {
        return Err(format!("{name}: work {} exceeded max {max_work}", d.work));
    }
    if check_monotone {
        let at_exact = discover(problem, d.work);
        if at_exact.certificate.as_ref().map(|c| &c.answer) != Some(&cert.answer) {
            return Err(format!("{name}: discover(work) failed"));
        }
        let short = discover(problem, d.work - 1);
        if short.certificate.is_some() {
            return Err(format!("{name}: discover(work - 1) unexpectedly succeeded"));
        }
    }
    if expect_lean {
        let src = cert
            .lean_source()
            .map_err(|e| format!("{name}: expected Lean source, got {e}"))?;
        if src.is_empty() {
            return Err(format!("{name}: empty Lean source"));
        }
    }
    let timing = sample(repeats, || Ok(discover(problem, budget).work))?;
    Ok(json!({
        "name": name,
        "work": d.work,
        "verified": true,
        "lean_source": expect_lean,
        "timing": timing,
    }))
}

pub fn study() -> Result<Value> {
    let tier0_farkas = vec![
        check_case(
            Case {
                name: "farkas-strict-3var",
                problem: "Model real x,y,z; x>0; y>0; z>0; x+y+z=0; impossible",
                budget: DEFAULT_BUDGET,
                max_work: 80,
                expect_lean: true,
                check_monotone: true,
                repeats: 3,
            },
            |a| matches!(a, Answer::Empty),
        )?,
        check_case(
            Case {
                name: "farkas-nonstrict-3var",
                problem: "Model real x,y,z; x>=1; y>=1; z>=1; x+y+z<=2; impossible",
                budget: DEFAULT_BUDGET,
                max_work: 80,
                expect_lean: true,
                check_monotone: true,
                repeats: 3,
            },
            |a| matches!(a, Answer::Empty),
        )?,
    ];

    let tier0_diophantine = vec![
        check_case(
            Case {
                name: "cubic-hensel-mod9",
                problem: "Model integer x,y,z; 3*x^3+y^3+y^2*z-z^3=0; x^2+y^2+z^2!=0; impossible",
                budget: DEFAULT_BUDGET,
                max_work: 3500,
                expect_lean: false,
                check_monotone: false,
                repeats: 3,
            },
            |a| matches!(a, Answer::Empty),
        )?,
        check_case(
            Case {
                name: "cubic-integer-root-witness",
                problem: "Model integer x; x^4+5*x^3-17*x^2-21*x=0; x>0; impossible",
                budget: DEFAULT_BUDGET,
                max_work: 512,
                expect_lean: false,
                check_monotone: true,
                repeats: 3,
            },
            |a| matches!(a, Answer::Witness { values } if values.get("x").map(String::as_str) == Some("3")),
        )?,
    ];

    let tier1_to_3 = vec![
        check_case(
            Case {
                name: "coupled-levels-split-dissolution",
                problem: "Model nonnegative a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,a5,b5; a0+b0=2; a1+b1=2; a2+b2=2; a3+b3=2; a4+b4=2; a5+b5=2; a0+a1+a2+a3+a4+a5=2; b0+b1+b2+b3+b4+b5=10; minimum a0*b1*b2*b3*b4*b5+b0*a1*b2*b3*b4*b5+b0*b1*a2*b3*b4*b5+b0*b1*b2*a3*b4*b5+b0*b1*b2*b3*a4*b5+b0*b1*b2*b3*b4*a5",
                budget: DEFAULT_BUDGET,
                max_work: 300,
                expect_lean: false,
                check_monotone: false,
                repeats: 3,
            },
            |a| matches!(a, Answer::Bound { value, .. } if value == "6250/243"),
        )?,
        check_case(
            Case {
                name: "birkhoff-3x3-permanent-min",
                problem: "Model nonnegative v0,v1,v2,v3,v4,v5,v6,v7,v8; ((v0)+(v1)+(v2))=1; ((v3)+(v4)+(v5))=1; ((v6)+(v7)+(v8))=1; ((v0)+(v3)+(v6))=1; ((v1)+(v4)+(v7))=1; ((v2)+(v5)+(v8))=1; minimum (v0*v4*v8+v0*v5*v7+v1*v3*v8+v1*v5*v6+v2*v4*v6+v2*v3*v7)",
                budget: DEFAULT_BUDGET,
                max_work: 6500,
                expect_lean: false,
                check_monotone: false,
                repeats: 1,
            },
            |a| matches!(a, Answer::Bound { value, .. } if value == "2/9"),
        )?,
        check_case(
            Case {
                name: "rur-4var-16roots-d16",
                problem: "Solve x^2+y^2=5; x*y=2; z^2+w^2=10; z*w=3 over the reals",
                budget: 32768,
                max_work: 6000,
                expect_lean: true,
                check_monotone: false,
                repeats: 3,
            },
            |a| matches!(a, Answer::RealPoints { points, .. } if points.len() == 16),
        )?,
    ];

    Ok(json!({
        "tier0_farkas": tier0_farkas,
        "tier0_diophantine": tier0_diophantine,
        "tier1_to_3": tier1_to_3,
    }))
}
