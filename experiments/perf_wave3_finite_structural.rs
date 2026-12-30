//! Release-mode verification and timing study for PR-P5 Wave 3-B structural
//! performance elevation of the finite solver (`goal_parts*.rs`).
//!
//! Verifies:
//! 1. Lengauer-Tarjan (1979) / Cooper-Harvey-Kennedy (2001) dominator-tree
//!    directed strong bridges + spanning-arborescence multi-arc filtering.
//! 2. Tarjan-Yannakakis (1984) Maximum Cardinality Search (MCS) and Rose (1970)
//!    Min-Fill elimination orderings in `Near::best`.
//! 3. Warm-started `Con::Group` Lagrangian multipliers + conservative power-of-two
//!    right-shift `BigCost` surrogate in `Floor` + `best_big` bounds pruning.
//! 4. Duffin (1965) / Valdes-Tarjan-Lawler (1979) degree-2 series-parallel
//!    contraction in `Solver::gather` (exact for minimization & functional counting).
//! 5. Tarjan (1972) articulation-point (1-separator) branching in `Cases`.
//! 6. Canonical single-pass `ProductVec` vector semiring for multi-term
//!    `Question::products` / `products_big`.
use super::sample;
use crate::{
    goal::{discover, Answer, DEFAULT_BUDGET},
    Result,
};
use serde_json::{json, Value};

fn check_case(
    name: &str,
    problem: &str,
    budget: usize,
    max_work: usize,
    expect_lean: bool,
    check: impl Fn(&Answer) -> bool,
) -> Result<Value> {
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
    if expect_lean {
        let src = cert
            .lean_source()
            .map_err(|e| format!("{name}: expected Lean source, got {e}"))?;
        if src.is_empty() {
            return Err(format!("{name}: empty Lean source"));
        }
    }
    let timing = sample(3, || Ok(discover(problem, budget).work))?;
    Ok(json!({
        "name": name,
        "work": d.work,
        "verified": true,
        "lean_source": expect_lean,
        "timing": timing,
    }))
}

pub fn study() -> Result<Value> {
    let vars24: String = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let chain24: String = (0..23)
        .map(|i| format!("x{i}!=x{}", i + 1))
        .collect::<Vec<_>>()
        .join(" & ");
    let sum24: String = (0..24)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join("+");
    let rest24: String = (1..24)
        .map(|i| format!("{}*x{i}", i + 1))
        .collect::<Vec<_>>()
        .join("+");
    let chordal12_vars: String = (0..12)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let chordal12_cons: String = (0..10)
        .map(|i| format!("all_different(x{i},x{},x{})", i + 1, i + 2))
        .collect::<Vec<_>>()
        .join(" & ");
    let w8_decls: String = (0..8)
        .map(|i| format!("x{i} in [0:1,1:1000000000000000000]"))
        .collect::<Vec<_>>()
        .join("; ");
    let w8_sum: String = (0..8)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join("+");
    let w8_obj: String = (0..8)
        .map(|i| format!("{}*x{i}", i + 1))
        .collect::<Vec<_>>()
        .join("+");

    let cases = vec![
        check_case(
            "series-parallel-24var-opt",
            &format!("Space {vars24} in 0..2; where {chain24} & x0+x23>=2; minimum 5*x0+3*x23"),
            DEFAULT_BUDGET,
            1000,
            false,
            |a| matches!(a, Answer::Value { value } if value == "6"),
        )?,
        check_case(
            "series-parallel-24var-functional-count",
            &format!("Space {vars24} in 0..1; where {chain24}; count"),
            DEFAULT_BUDGET,
            1000,
            true,
            |a| matches!(a, Answer::Count { count } if count == "2"),
        )?,
        check_case(
            "articulation-bowtie-9var-count",
            "Space c,a1,a2,a3,a4,b1,b2,b3,b4 in 0..2; where c!=a1 & a1!=a2 & a2!=a3 & a3!=a4 & a4!=c & a1!=a3 & a2!=a4 & c!=b1 & b1!=b2 & b2!=b3 & b3!=b4 & b4!=c & b1!=b3 & b2!=b4; count",
            DEFAULT_BUDGET,
            1000,
            true,
            |a| matches!(a, Answer::Count { count } if count == "48"),
        )?,
        check_case(
            "mcs-chordal-12var-3clique-count",
            &format!("Space {chordal12_vars} in 0..3; where {chordal12_cons}; count"),
            DEFAULT_BUDGET,
            2000,
            false,
            |a| matches!(a, Answer::Count { count } if count == "12288"),
        )?,
        check_case(
            "bigcost-floor-24var-minimizer",
            &format!("Space {vars24} in 0..1; where {sum24}=12; minimizer 100000000000000000000*x0+{rest24}"),
            DEFAULT_BUDGET,
            2000,
            true,
            |a| matches!(a, Answer::Extremum { value, .. } if value == "90"),
        )?,
        check_case(
            "productvec-weighted-8term-expectation",
            &format!("Space {w8_decls}; where {w8_sum}=4; expectation {w8_obj}"),
            DEFAULT_BUDGET,
            2000,
            false,
            |a| matches!(a, Answer::Value { value } if value == "18"),
        )?,
        check_case(
            "directed-dominator-bridge-9v-count",
            "Space e0,e1,e2,e3,e4,e5,e6,e7,e8,e9 in 0..1; where joined([1,5,9], 1->2 if e0=1, 2->3 if e1=1, 3->4 if e2=1, 4->5 if e3=1, 5->6 if e4=1, 6->7 if e5=1, 7->8 if e6=1, 8->9 if e7=1, 9->1 if e8=1, 2->4 if e9=1); count",
            DEFAULT_BUDGET,
            1000,
            true,
            |a| matches!(a, Answer::Count { count } if count == "5"),
        )?,
    ];

    Ok(json!({ "cases": cases }))
}
