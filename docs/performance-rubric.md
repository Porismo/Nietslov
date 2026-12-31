# Nietslov Performance Canon

Nietslov is an exact, verifiable, reproducible mathematical engine. Speed never comes from heuristics that drop exactness, approximate answers, or hard-code problem shapes.

Even disciplined systems engineering often stops at **"keep the hot path hot"**—making inner loops allocation-free and cache-friendly. This canon treats a fast inner loop as the **baseline floor (Tier 3)**, not the goal. The goal is to **dissolve the hot path entirely (Tier 0)** through bijective coordinate representations, addresses-as-data, closed-form identities, symbolic complements, envelopes, and reflected zero-search verification—moving every computation as high up the four-tier hierarchy as its mathematical structure allows.

---

## Declared Substrate & Domain Profiles

| Profile Axis | Nietslov Profile | Governing Rule |
|---|---|---|
| **1. Exactness & Search** | `Strict-Exact` | Zero approximate answers; every fast path, numerical warm-start, or modular screen is certified deterministically in exact arithmetic. Any uncertified floating-point early-exit gate (specifically `f64` SDP infeasibility short-circuiting `miss > 1e-2` in `src/goal_squares_round.rs` before `Long<4>`/`Long<8>`) is documented explicitly as a bounded completeness trade-off, never a soundness trade-off. |
| **2. Substrate & Safety** | `Safe-Rust Exact-BigInt` | `#![forbid(unsafe_code)]` on the core crate (`src/lib.rs`, `src/main.rs`); zero hand-written SIMD intrinsics (rely on Tier 0–2 elimination, portable SWAR `u64`/`u128` word ops, and flat layouts); `num-bigint`/`num-rational` with `(bits/64)^2` pre-charging; gold-standard `[profile.release]` (`lto = "fat"`, `codegen-units = 1`; retains default `panic = "unwind"` because the `bindings/` PyO3 `cdylib` requires unwinding across the FFI boundary). |
| **3. Concurrency & Cadence** | `Worker-Invariant Parallel` | Parallel workers produce identical answers and identical deterministic work counts with canonical reduction order; report whole-process peak RSS alongside internal memory bounds (`table_bytes`). |
| **4. Verification** | `Replay-Dominant` | Independent native and Lean 4.37.1 (`Std`, zero `sorry`/custom `axiom`/`native_decide`/`simp_all`/`interval_cases`) replay uses strictly less work than discovery (`replay_work < discovery_work`). |

---

## The Four-Tier Inversion

Every engine design, review, or optimization works **top-down from Tier 0 to Tier 3** on top of Law 0:

1. **Law 0 — Soundness, Exactness & Independent Verification (Immutable Foundation):** Performance never overrides exactness, determinism, or independent replay. Hashes locate candidate buckets only; structural equality authorizes reuse. Never weaken tolerances or accept discrete answer drift.
2. **Tier 0 — Dissolve the Hot Path *(The Goal — Laws 1–2)*:** Replace traversal, search, and numerical relaxation with coordinate bijections (`address <-> point`), packed bit-words (`Monomial` SWAR word arithmetic), Motzkin/Farkas closed-form certificates, modular/Integer-Root-Theorem filters, closed-form hypergeometric/C-finite formulas, $O(n^3 \log k)$ binary powering, symbolic complements, and minimal-core / reflected Lean checkers.
3. **Tier 1 — Collapse & Quotient *(Laws 3–5)*:** Fully decompose coupled systems (connected components, Tarjan SCC, Dulmage–Mendelsohn BTF, articulation points, series-parallel contraction, chordal cliques, MCS/min-fill, Lengauer–Tarjan dominators), factor polynomials to primitive irreducibles (Yun, Berlekamp/Cantor–Zassenhaus, quadratic Hensel, tight Landau–Mignotte), dispatch tractable fast paths and fixed-point kernelization ahead of general search, and quotient by symmetry/canonical invariants (Weisfeiler–Leman, McKay orbit pruning, state memoization) with disguise invariance.
4. **Tier 2 — Amortize & Adapt *(Laws 6–8)*:** Prepare once, traverse once, carry witnesses in a single pass (Baur–Strassen value+gradient, argmin backpointers, multi-term semirings, cached `Ideal`/`RUR`), maintain incremental/reversible state with adaptive sparse/dense crossover, and eliminate intermediate expression swell via fraction-free (Bareiss, Subresultant PRS), modular-CRT + Wang rational reconstruction + Dixon $p$-adic lifting, subtraction-free GTH, HNF/LLL, Descartes sign-variation isolation, and Gebauer–Möller criteria.
5. **Tier 3 — Execute the Residual Hot Path *(Baseline Floor — Laws 9–10)*:** Flat contiguous arenas (`Vec<u64>` instead of `Vec<Vec<u64>>`), zero-allocation inner loops with reusable scratch buffers (`reach`, `cholesky_into`, `schur`), portable `u64`/`u128` word ops (no SIMD intrinsics, `#![forbid(unsafe_code)]`), direct typed internal interfaces (zero AST-to-text round-trips), and gold-standard release codegen (`lto = "fat"`, `codegen-units = 1`).
6. **Cross-Cutting Laws *(Laws 11–12)*:** Pre-charged exact work bounds (`(bits/64)^2`), explicit `table_bytes` / peak-RSS accounting with zero hidden cliffs, variance-aware paired release benchmarking (`nietslov-baseline` vs candidate on identical inputs, verifying exact semantic parity independently of timings), and **non-blocking deterministic CI gates** (hard CI checks enforce only fast, zero-flake invariants—never flaky wall-clock merge blocks or ceremonial prose checkers).

---

## Part I — Eight Classical Structural Principles (1960s–1980s Lineage)

Many of the deepest performance breakthroughs in exact computation were discovered between 1958 and 1989—precisely because tight hardware limits forced total structural clarity rather than brute force. Every engine in `src/` builds on this classical lineage:

### 1. Everything Fully Decomposed & Block-Triangularized *(Law 3)*
> *Never solve a coupled system before maximally decomposing its incidence and dependency structure.*

- **Lineage:** Dulmage & Mendelsohn (1958, 1963), Steward (1962, 1965), Duffin (1965), Gallai (1967), Rose (1970, 1972), Tarjan (1972), Hopcroft & Tarjan (1973), Rose, Tarjan & Lueker (1976), Lengauer & Tarjan (1979), Valdes, Tarjan & Lawler (1979), Cunningham (1982), Freuder (1982), Tarjan & Yannakakis (1984), Dechter & Pearl (1987, 1989).
- **Mechanism:** Replace multiplicative complexity $\prod_i T_i$ with additive complexity $\sum_i T_i$ by isolating disjoint connected components, Tarjan SCCs & Dulmage–Mendelsohn BTF, 1-separators, degree-2 series-parallel contractions, chordal cliques, and dominators.
- **Engines:** `linear.rs`, `manifest_markov.rs`, `goal_grobner.rs`, `goal_milp.rs`, `goal_squares_solve.rs`, `goal_parts*.rs`.

### 2. Everything Fully Factorized Before Branching, Isolation, or Projection *(Law 3)*
> *Every polynomial entering root isolation, projection, dispersion, or congruence lifting is first primitive, squarefree, and factored into irreducibles.*

- **Lineage:** Berlekamp (1967, 1970), Zassenhaus (1969), Mignotte (1974), Abramov (1975), Musser (1975), Yun (1976), Wang (1978), Cantor & Zassenhaus (1981), McCallum (1984, 1988).
- **Mechanism:** Irreducible factors eliminate repeated roots, separate rational roots immediately, make algebraic equality structural, collapse Gosper dispersion to pairwise ratios, and shrink CAD projection sets.
- **Engines:** `goal_factor*.rs`, `goal_real.rs`, `goal_critical.rs`, `goal_cad.rs`, `goal_series_closed.rs`, `goal_grobner.rs`, `goal_roots.rs`.

### 3. Zero Uncontrolled Intermediate Expression Swell *(Law 8)*
> *Never run naive `BigRational` Gaussian elimination, naive Euclidean polynomial GCD, naive Sylvester determinants, or $O(n!)$ Laplace expansion when fraction-free, modular-CRT, $p$-adic lifting, or subtraction-free elimination exists.*

- **Lineage:** Collins (1967, 1971), Bareiss (1968), Lipson (1969), Brown & Traub (1971), McClellan (1973), Cabay & Lam (1977), Kannan & Bachem (1979), Wang (1981), Chou & Collins (1982), Dixon (1982), Lenstra, Lenstra & Lovász (1982, 1983), Sasaki & Murao (1982), Char, Geddes & Gonnet (1984), Grassmann, Taksar & Heyman (1985), Wiedemann (1986), Domich, Kannan & Trotter (1987).
- **Engines:** Shared HEUGCD/CRT/Subresultant PRS (`goal_factor_prime.rs`), Mersenne-61 + Wang + Dixon + Bareiss (`linear.rs`), GTH + Dixon + binary powering (`manifest_markov.rs`), float-guided Dixon LP + HNF + LLL + Gomory cuts (`goal_corner.rs`, `goal_milp.rs`), Bareiss LDLT (`goal_squares.rs`), $O(n^3)$ flat Hessenberg CRT charpoly (`goal_grobner.rs`), $O(n^3 \log k)$ matrix powering (`goal_matrix.rs`).

### 4. Sign-Variation, Linear-Algebra & Closed-Form Minimalism *(Laws 1, 4, 8)*
> *Dissolve searches with closed-form certificates, modular sieves, sign variations, and linear algebra before constructing heavy remainder chains or SDP relaxations.*

- **Lineage:** Vincent (1836), Motzkin (1936), Shanks (1972), Collins & Akritas (1976), Lagarias (1980), Lazard (1983), Gebauer & Möller (1988), Faugère, Gianni, Lazard & Mora (1989).
- **Engines:** Motzkin/Farkas closed-form linear & strict-linear refutation + non-strict feasibility short-circuit (`goal_squares_solve.rs`); modular + Integer-Root-Theorem cubic dissolution (`goal_integers.rs`); Descartes real-root isolation (`goal_real.rs`); transitive Gebauer–Möller + early maximal-degree separating-form RUR exit (`goal_grobner.rs`, `goal_squares_ideal.rs`); convergent-free half-period Pell & Jacobian-smooth Hensel (`goal_diophantine.rs`); $O(d^2)$ Gosper back-substitution (`goal_series_closed.rs`).

### 5. Quotient by Symmetry & Canonical Invariants First *(Law 5)*
> *Detect automorphisms and canonical normal forms once; divide search, DP, and SDP state spaces by the symmetry group.*

- **Lineage:** Golomb & Baumert (1965), Weisfeiler & Leman (1968), Caviness (1970), McKay (1978, 1981), Brown & Purdom (1981).
- **Engines:** Canonical WL memoization & dynamic orbit symmetry breaking (`goal_parts*.rs`), shared `View`/`Ideal` caching (`goal_squares_solve.rs`), hoisted `find_rur` & guard caches (`goal_grobner.rs`), pre-factored reciprocity & cached `m_irred` (`goal_diophantine.rs`, `goal_cad.rs`).

### 6. Single-Pass Multi-Query & Witness-Carrying Computation *(Law 6)*
> *Prepare once, traverse once, carry witnesses along, and never pay full discovery twice.*

- **Lineage:** Horowitz & Sahni (1974), Baur & Strassen (1983).
- **Engines:** Single-pass Baur–Strassen value+gradient (`goal_multiplier_search.rs`), witness-carrying `Line`/`Cases` & multi-term semiring `Weight` (`goal_parts*.rs`, `goal_choices.rs`), warm-started B&B (`goal_milp.rs`), single-pass `Goal::Image` (`goal_grobner.rs`), early-exit CAD cell lifting (`goal_cad.rs`).

### 7. Structure-Matched Representation & Zero-Allocation Hot Paths *(Laws 9–10)*
> *Pack structure into fixed words and flat buffers; eliminate heap allocations, debug-string keys, and AST-to-text round-trips from inner loops.*

- **Lineage:** Shooman (1960), Eklundh (1972), Fateman (1974), Hearn (1982).
- **Engines:** Portable SWAR `u128` `Monomial::join`/`signs` (`goal_squares_polynomial.rs`), zero-alloc scratch buffers for `cholesky_into`/`reach`/`schur` (`goal_squares_numeric.rs`), structural `Kernel` dedup without `format!("{kernels:?}")` (`goal_squares_round.rs`), flat `Vec<u64>` modular matrices (`linear.rs`, `goal_grobner.rs`), zero-alloc sorted monomial merge & O(1) `Surd` rational fast paths (`goal_multipliers.rs`, `goal_surd.rs`), watch lists & `BigCost` surrogates (`goal_parts*.rs`), direct exact Markov solver (`manifest_markov.rs`).

### 8. Pre-Charged Exact Work Accounting & Deterministic Resource Bounds *(Law 11)*
> *Every potentially expensive integer, polynomial, matrix, or search operation is charged proportionally to its bit-length and dimension before allocation.*

- **Mechanism:** Prevent runaway memory/CPU stalls by pre-charging `(bits / 64)^2` work before forming large integers, multiplying high-term polynomials, pivoting dense rational matrices, or extending continued fractions. Every optimization stays 100% deterministic across runs and worker counts.

---

## Part II — Verifiable Invariants & Non-Blocking CI Discipline *(Law 12)*

Every engine and every performance-changing PR must satisfy these invariants—enforced automatically by deterministic zero-flake CI checks (`tests/perf_canon.rs`) and evidenced by reproducible `nietslov run` studies without flaky wall-clock merge blocks:

1. **Zero-Search / Replay Dominance:** Independent certificate replay uses strictly less work than discovery—zero search for algebraic, MILP, Diophantine, Markov, CAD, and symbolic-series proofs, and strict guided savings (`guided_work <= unguided_work <= discovery_work`) for finite plans.
2. **Exact Work Monotonicity & Worker Invariance:** Reported work is bit-length-charged and deterministic: `discover(q, d.work)` reproduces the exact answer, `discover(q, d.work - 1)` fails with `"budget exhausted"` on deterministic searches, larger budgets never lose an answer, and parallel workers produce identical answers and work counts.
3. **Safety, Codegen & Lean Hygiene (Deterministic Gate):** Core crate enforces `#![forbid(unsafe_code)]` with zero `unsafe` in `src/`; `[profile.release]` enables `lto = "fat"` and `codegen-units = 1`; `lean/*.lean` contains zero `sorry`, custom `axiom`, `native_decide`, `simp_all`, or `interval_cases`.
4. **Memory-Bound Respect & Zero Hidden Cliffs:** Stateful caches obey `table_bytes` (including `table_bytes = 0` graceful fallback where optional) with bounded peak RSS; asymptotic complexity matches the mathematical structure with no silent fallback cliff below declared limits.
5. **Disguise & Symmetry Invariance:** Renaming unknowns, reordering equations, and adding redundant constraints preserve exact answers without exponential blowups (`nietslov run examples` + single-rule ablations).
6. **Hardware-Truth Before/After Evidence (Diagnostic, Never a Flaky CI Gate):** Performance PRs ship a reproducible `nietslov run` study and compare candidate vs. unmodified release baseline in alternating fresh-process pairs, reporting exact output equivalence (verified independently of timings), `work` counts, wall time, CPU time, and peak RSS.
