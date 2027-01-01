//! Fast, deterministic, zero-flake Performance Canon compliance gate.
//!
//! Enforces only static and deterministic invariants (soundness, safety,
//! release codegen, Lean library zero-search hygiene, documentation wiring,
//! and exact Tier 0-3 algebraic behavior + work monotonicity). Never gates CI
//! on noisy wall-clock timers.
use nietslov::goal::{
    discover, discover_with_resources, Answer, BoundProof, Resources, DEFAULT_BUDGET,
};
use std::{fs, num::NonZeroUsize, path::Path};

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn collect_rs_files(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    for entry in fs::read_dir(dir).unwrap_or_else(|e| panic!("read {}: {e}", dir.display())) {
        let path = entry.unwrap().path();
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

#[test]
fn forbid_unsafe_code_and_zero_unsafe_or_simd_in_src() {
    for entry in [
        "src/lib.rs",
        "src/main.rs",
        "crates/problema-manifest/src/lib.rs",
        "crates/problema-manifest/src/main.rs",
    ] {
        let text = fs::read_to_string(root().join(entry)).expect(entry);
        assert!(
            text.contains("#![forbid(unsafe_code)]"),
            "{entry} must declare #![forbid(unsafe_code)]"
        );
    }
    let mut files = Vec::new();
    collect_rs_files(&root().join("src"), &mut files);
    collect_rs_files(&root().join("crates/problema-manifest/src"), &mut files);
    for path in files {
        let text = fs::read_to_string(&path).unwrap();
        for (line_no, raw) in text.lines().enumerate() {
            let line = raw.trim();
            if line.starts_with("//") || line.contains("forbid(unsafe_code)") {
                continue;
            }
            for banned in [
                "unsafe {",
                "unsafe fn ",
                "unsafe impl ",
                "unsafe trait ",
                "std::arch",
                "core::arch",
                "target_feature",
            ] {
                assert!(
                    !line.contains(banned),
                    "forbidden `{banned}` in {}:{}",
                    path.display(),
                    line_no + 1
                );
            }
        }
    }
}

#[test]
fn gold_standard_release_profile_configured() {
    let cargo = fs::read_to_string(root().join("Cargo.toml")).expect("Cargo.toml");
    let section = cargo
        .split("[profile.release]")
        .nth(1)
        .expect("Cargo.toml must define [profile.release]");
    let body = section.split("\n[").next().unwrap_or(section);
    for required in ["lto = \"fat\"", "codegen-units = 1", "strip = \"symbols\""] {
        assert!(
            body.contains(required),
            "Cargo.toml [profile.release] must set {required}"
        );
    }
    let manifest_cargo = fs::read_to_string(root().join("crates/problema-manifest/Cargo.toml"))
        .expect("crates/problema-manifest/Cargo.toml");
    let m_section = manifest_cargo
        .split("[profile.release]")
        .nth(1)
        .expect("crates/problema-manifest/Cargo.toml must define [profile.release]");
    let m_body = m_section.split("\n[").next().unwrap_or(m_section);
    for required in [
        "lto = \"fat\"",
        "codegen-units = 1",
        "strip = \"symbols\"",
        "panic = \"abort\"",
    ] {
        assert!(
            m_body.contains(required),
            "crates/problema-manifest/Cargo.toml [profile.release] must set {required}"
        );
    }
}

#[test]
fn lean_libraries_satisfy_zero_search_tactic_hygiene() {
    let lean_dir = root().join("lean");
    let mut checked = 0usize;
    for entry in fs::read_dir(&lean_dir).expect("read lean/") {
        let path = entry.unwrap().path();
        if path.extension().and_then(|e| e.to_str()) != Some("lean") {
            continue;
        }
        checked += 1;
        let text = fs::read_to_string(&path).unwrap();
        for (line_no, raw) in text.lines().enumerate() {
            let code = raw.split("--").next().unwrap_or("");
            for banned in [
                "sorry",
                "axiom ",
                "native_decide",
                "simp_all",
                "interval_cases",
            ] {
                assert!(
                    !code.contains(banned),
                    "forbidden Lean token `{banned}` in {}:{}",
                    path.display(),
                    line_no + 1
                );
            }
        }
    }
    assert!(checked >= 4, "expected Lean library files in lean/");
}

#[test]
fn performance_canon_documentation_wired() {
    for competing in [
        "docs/performance-rubric.md",
        "docs/performance-doctrine.md",
        "docs/performance-canon.md",
    ] {
        assert!(
            !root().join(competing).exists(),
            "competing local canon file `{competing}` must not exist; reference https://github.com/Porismo/Perf-Canon in AGENTS.md"
        );
    }
    let agents = fs::read_to_string(root().join("AGENTS.md")).expect("AGENTS.md");
    for required in [
        "https://github.com/Porismo/Perf-Canon",
        "Strict-Exact",
        "Safe-Rust Exact-BigInt",
        "Worker-Invariant Parallel",
        "Replay-Dominant",
        "completeness trade-off",
    ] {
        assert!(agents.contains(required), "AGENTS.md missing `{required}`");
    }
    for doc in ["AGENTS.md", "docs/README.md", "CONTRIBUTING.md"] {
        let text = fs::read_to_string(root().join(doc)).expect(doc);
        assert!(
            text.contains("https://github.com/Porismo/Perf-Canon"),
            "{doc} must link https://github.com/Porismo/Perf-Canon"
        );
    }
}

#[test]
fn tier0_farkas_strict_and_nonstrict_refutation_with_work_monotonicity() {
    for (name, problem) in [
        (
            "strict-farkas-3var",
            "Model real x,y,z; x>0; y>0; z>0; x+y+z=0; impossible",
        ),
        (
            "nonstrict-farkas-3var",
            "Model real x,y,z; x>=1; y>=1; z>=1; x+y+z<=2; impossible",
        ),
        (
            "strict-farkas-mixed",
            "Model real x,y,z; x>0; y>=0; z>=0; 2*x+3*y+5*z=0; impossible",
        ),
    ] {
        let d = discover(problem, DEFAULT_BUDGET);
        let cert = d
            .certificate
            .as_ref()
            .unwrap_or_else(|| panic!("{name}: unsolved ({:?})", d.reason));
        assert_eq!(cert.answer, Answer::Empty, "{name}: expected Empty");
        assert!(cert.verify(), "{name}: replay failed");
        assert!(
            d.work > 0 && d.work <= 80,
            "{name}: expected Tier 0 Farkas-before-witness dissolution (work <= 80), got {}",
            d.work
        );
        // Structurally confirm Tier 0 Farkas emitted a degree-0/1 proof (only
        // 1x1 `basis: ["1"]` blocks, zero SOS/SDP Gram matrices).
        let proj = cert
            .projection
            .as_ref()
            .expect("expected Squares projection");
        let sq = &proj.identity[0];
        assert!(
            sq.squares
                .iter()
                .all(|b| b.basis.as_slice() == ["1"] && b.gram.len() == 1),
            "{name}: expected degree-0/1 Farkas blocks, got {:?}",
            sq.squares
        );
        // Exact work monotonicity: `d.work` succeeds, `d.work - 1` exhausts.
        let exact = discover(problem, d.work);
        assert_eq!(
            exact.certificate.as_ref().map(|c| &c.answer),
            Some(&Answer::Empty),
            "{name}: discover(work) must succeed"
        );
        let short = discover(problem, d.work - 1);
        assert!(
            short.certificate.is_none(),
            "{name}: discover(work - 1) must not succeed"
        );
        // Must export a standalone Lean 4.37.1 proof.
        let lean = cert
            .lean_source()
            .unwrap_or_else(|e| panic!("{name}: expected Lean source, got {e}"));
        assert!(lean.contains("Nietslov.Squares"), "{name}: bad Lean export");
    }
}

#[test]
fn tier0_integer_roots_cubic_filter_exact_parity() {
    // 1. Soluble cubic with multiple negative, zero, and positive roots: x*(x+7)*(x-3)*(x+1) = 0
    // with x > 0 selects the unique positive integer root x = 3.
    let d1 = discover(
        "Model integer x; x^4+5*x^3-17*x^2-21*x=0; x>0; impossible",
        DEFAULT_BUDGET,
    );
    let c1 = d1.certificate.expect("expected witness x=3");
    assert!(c1.verify());
    assert!(
        matches!(&c1.answer, Answer::Witness { values } if values.get("x").map(String::as_str) == Some("3")),
        "unexpected answer: {:?}",
        c1.answer
    );

    // 2. Soluble 2-var cubic: x^3 - 6*x^2 + 11*x - 6 - y = 0 with y = 0, x >= 3 -> witness x=3, y=0.
    let d2 = discover(
        "Model integer x,y; x^3-6*x^2+11*x-6-y=0; y=0; x>=3; impossible",
        DEFAULT_BUDGET,
    );
    let c2 = d2.certificate.expect("expected witness (3, 0)");
    assert!(c2.verify());
    assert!(
        matches!(&c2.answer, Answer::Witness { values } if values.get("x").map(String::as_str) == Some("3") && values.get("y").map(String::as_str) == Some("0")),
        "unexpected answer: {:?}",
        c2.answer
    );

    // 3. Insoluble projective cubic (mod 9 Hensel obstruction) still proves Empty cleanly.
    let d3 = discover(
        "Model integer x,y,z; 3*x^3+y^3+y^2*z-z^3=0; x^2+y^2+z^2!=0; impossible",
        DEFAULT_BUDGET,
    );
    let c3 = d3.certificate.expect("expected Empty");
    assert_eq!(c3.answer, Answer::Empty);
    assert!(c3.verify());
}

#[test]
fn tier1_rur_component_decomposition_verifies_and_rejects_tampering() {
    let problem = "Solve x^2+y^2=5; x*y=2; z^2+w^2=10; z*w=3 over the reals";
    let d = discover(problem, 32_768);
    let cert = d.certificate.as_ref().expect("expected 16 real points");
    assert!(cert.verify(), "decomposed RUR must replay");
    assert!(
        d.work <= 6_000,
        "expected Tier 1 component RUR work <= 6000, got {}",
        d.work
    );
    assert!(
        matches!(&cert.answer, Answer::RealPoints { points, .. } if points.len() == 16),
        "expected 16 real points, got {:?}",
        cert.answer
    );
    let rur = cert
        .projection
        .as_ref()
        .and_then(|p| p.rur.as_ref())
        .expect("expected RUR proof");
    assert_eq!(
        rur.components.len(),
        2,
        "expected 2 connected RUR components"
    );
    let lean = cert.lean_source().expect("expected modular Lean export");
    assert!(
        lean.contains("private theorem comp_0") && lean.contains("private theorem comp_1"),
        "expected component lemmas in Lean export"
    );
    // Tampering with component variable/row partition must fail replay.
    let mut bad = cert.clone();
    bad.projection
        .as_mut()
        .unwrap()
        .rur
        .as_mut()
        .unwrap()
        .components[0]
        .rows
        .swap(0, 1);
    assert!(
        !bad.verify(),
        "tampered component row order must not verify"
    );
    let mut bad2 = cert.clone();
    bad2.projection
        .as_mut()
        .unwrap()
        .rur
        .as_mut()
        .unwrap()
        .components
        .pop();
    assert!(!bad2.verify(), "dropped component must not verify");
}

#[test]
fn tier0_split_admissibility_dissolves_coupled_waste_without_losing_split_wins() {
    // Coupled 12-variable degree-6 Levels problem: Tier 0 linear-tangent
    // obstruction dissolves all ~3,040 wasted Split work.
    let coupled = "Model nonnegative a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,a5,b5; a0+b0=2; a1+b1=2; a2+b2=2; a3+b3=2; a4+b4=2; a5+b5=2; a0+a1+a2+a3+a4+a5=2; b0+b1+b2+b3+b4+b5=10; minimum a0*b1*b2*b3*b4*b5+b0*a1*b2*b3*b4*b5+b0*b1*a2*b3*b4*b5+b0*b1*b2*a3*b4*b5+b0*b1*b2*b3*a4*b5+b0*b1*b2*b3*b4*a5";
    let d1 = discover(coupled, DEFAULT_BUDGET);
    let c1 = d1.certificate.expect("expected coupled Levels bound");
    assert!(c1.verify());
    assert!(
        d1.work <= 300,
        "expected coupled Levels work <= 300 after Split dissolution, got {}",
        d1.work
    );

    // Genuine multi-part Split winner must remain solved by BoundProof::Split.
    let splittable = "Model positive x2,t2,x3,t1,x4,t5,x0,t4,x1,t3; 6*x4=2*(x3+x2+x1+x0)*t1; 3*x3=4*(x2+x1+x0+x4)*t2; 9*x2=9*(x1+x0+x4+x3)*t3; 6*x1=4*(x0+x4+x3+x2)*t4; 3*x0=1*(x4+x3+x2+x1)*t5; minimum 7+1*t5+2*t4+3*t3+4*t2+1*t1";
    let d2 = discover(splittable, DEFAULT_BUDGET);
    let c2 = d2.certificate.expect("expected Split proof");
    assert!(c2.verify());
    assert!(
        matches!(
            &c2.answer,
            Answer::Bound {
                proof: BoundProof::Split { .. },
                ..
            }
        ),
        "expected BoundProof::Split, got {:?}",
        c2.answer
    );
}

#[test]
fn worker_count_invariance_matches_answer_and_work() {
    let problem = "Space a,b,c in 0..8; a+b+c=12; a<b; b<c; count";
    let base = discover_with_resources(
        problem,
        Resources {
            workers: NonZeroUsize::new(1),
            ..Resources::with_work(DEFAULT_BUDGET)
        },
    );
    let base_cert = base.certificate.as_ref().expect("workers=1 must solve");
    assert!(base_cert.verify());
    for workers in [2usize, 4] {
        let run = discover_with_resources(
            problem,
            Resources {
                workers: NonZeroUsize::new(workers),
                ..Resources::with_work(DEFAULT_BUDGET)
            },
        );
        let cert = run
            .certificate
            .as_ref()
            .unwrap_or_else(|| panic!("workers={workers} must solve"));
        assert!(cert.verify());
        assert_eq!(cert.answer, base_cert.answer, "workers={workers} answer");
        assert_eq!(run.work, base.work, "workers={workers} work");
    }
}

#[test]
fn milp_infeasible_dixon_farkas_certifies_and_replays() {
    // Integer-infeasible LP with fractional simplex relaxation requiring B&B
    // infeasible leaves that hit the certified Dixon Farkas fast path.
    let problem = "Model integer x,y,z; x>=0; y>=0; z>=0; 2*x+2*y+2*z=5; impossible";
    let d = discover(problem, DEFAULT_BUDGET);
    let cert = d.certificate.as_ref().expect("expected MILP Empty");
    assert_eq!(cert.answer, Answer::Empty);
    assert!(cert.verify(), "MILP Farkas certificate must replay");
}
