# Nietslov Structural Performance Rubric

Nietslov is an exact, verifiable, reproducible mathematical engine. Speed never comes from heuristics that drop exactness, approximate answers, or hard-code problem shapes. Instead, speed comes from **mathematical structure**: factoring, decomposing, bounding, quotienting, and eliminating intermediate expression swell using reusable exact algorithms that permeate every engine.

Every new or modified engine in `src/` must satisfy both the **Eight Structural Principles** and the **Six Verifiable Performance Invariants** below.

---

## Part I — Eight Reusable Structural Principles (1960s–1980s Lineage)

Many of the deepest performance breakthroughs in exact computation were discovered between 1958 and 1989—several of them rarely cited in modern software engineering—precisely because machines of that era forced algorithms to exploit algebraic and combinatorial structure rather than brute force.

### 1. Everything Fully Decomposed & Block-Triangularized
> *Never solve a coupled system before maximally decomposing its incidence and dependency structure.*

- **Historical lineage:**
  - **Dulmage & Mendelsohn (1958, 1963)** — *Coverings of Bipartite Graphs* & fine Block-Triangular Form (BTF) of sparse matrices.
  - **Steward (1962, 1965)** — *On an Approach to Techniques for the Analysis of the Structure of Large Systems of Equations* & *Partitioning and Tearing Systems of Equations* (SIAM Review / SINUM).
  - **Gallai (1967)** — *Transitiv orientierbare Graphen* (Modular Decomposition into parallel, series, and prime modules).
  - **Rose (1970, 1972)**, **Rose, Tarjan & Lueker (1976)** (LexBFS), **Tarjan & Yannakakis (1984)** (Maximum Cardinality Search) — chordal clique decomposition and minimum-fill elimination.
  - **Tarjan (1972)** — linear-time Strongly Connected Components (SCCs) and biconnected block-cut trees; **Hopcroft & Tarjan (1973)** — triconnected (SPQR) decomposition; **Lengauer & Tarjan (1979)** — linear-time dominators.
  - **Valdes, Tarjan & Lawler (1979)** / **Duffin (1965)** — linear-time Series-Parallel recognition and degree-2 elimination.
  - **Cunningham (1982)** — *Decomposition of Submodular Functions* (split/join decomposition).
  - **Freuder (1982)** & **Dechter & Pearl (1987, 1989)** — induced-width / cycle-cutset / tree-clustering decomposition.
- **Mechanism:** Replace multiplicative complexity $\prod_i T_i$ with additive complexity $\sum_i T_i$ by isolating:
  1. Disjoint connected components (union-find on variable-constraint incidence).
  2. Directed Strongly Connected Components & Dulmage–Mendelsohn block-triangular form (solving irreducible blocks sequentially in topological order).
  3. 1-separators (articulation points), degree-2 series-parallel contractions, chordal cliques, and tree decompositions.
- **Applies across Nietslov:** `linear.rs` (block & BTF solving), `manifest_markov.rs` (closed BSCCs + reverse-topological transient SCCs), `goal_grobner.rs` (variable-block decomposition + linear substitution), `goal_milp.rs` (independent LP/MILP blocks), `goal_squares_solve.rs` (chordal clique decomposition in optimization and refutation), `goal_parts*.rs` (component split, degree-2 `gather`, articulation split, min-fill/MCS ordering, Lengauer–Tarjan dominator bridges).

### 2. Everything Fully Factorized Before Branching, Isolation, or Projection
> *Every polynomial entering root isolation, projection, dispersion, or congruence lifting is first primitive, squarefree, and factored into irreducibles.*

- **Historical lineage:**
  - **Berlekamp (1967, 1970)** & **Cantor & Zassenhaus (1981)** — finite-field polynomial factorization via Frobenius matrices.
  - **Zassenhaus (1969)** — quadratic Hensel lifting from $\mathbb{F}_p[x]$ to $\mathbb{Z}[x]$.
  - **Mignotte (1974)** — *An Inequality About Factors of Polynomials* (tight Landau–Mignotte bound $2^{\lfloor n/2 \rfloor}\|f\|_2$).
  - **Musser (1975)** & **Wang (1978)** — squarefree/multivariate Hensel factorization.
  - **Yun (1976)** — *On Square-Free Decomposition Algorithms* (linear-time characteristic-0 squarefree decomposition).
  - **Abramov (1975)** & **Man–Wright** — factorization-based dispersion in $O(1)$ per equal-degree irreducible pair instead of $O((mn)^3)$ Sylvester resultants.
  - **McCallum (1984, 1988)** — reduced CAD projection over a primitive squarefree/irreducible basis.
- **Mechanism:** Irreducible factors eliminate repeated roots (preventing false $\text{disc} \equiv 0$ drops), separate rational roots immediately without interval bisection, turn algebraic root membership into a single exact division, make algebraic equality structural (`factor` identity), collapse Gosper dispersion from Sylvester interpolation to pairwise coefficient ratios, and shrink CAD projection sets dramatically.
- **Applies across Nietslov:** `goal_factor*.rs` (direct univariate dispatch, quadratic Hensel lifting, Frobenius reuse, tight Mignotte bound), `goal_real.rs` (irreducible `Real` minimal polynomials), `goal_critical.rs` (factor-deduplicated `Cuts`), `goal_cad.rs` (primitive squarefree basis + McCallum/Lazard 2D reduced projection), `goal_series_closed.rs` (factor-based dispersion + OGF partial fractions), `goal_grobner.rs` (factor RUR univariate polynomial before root isolation), `goal_roots.rs` (direct linear-factor extraction).

### 3. Zero Uncontrolled Intermediate Expression Swell — Fraction-Free, Modular-Homomorphic, and Subtraction-Free Exact Arithmetic
> *Never run naive `BigRational` Gaussian elimination, naive Euclidean polynomial GCD, naive Sylvester determinants, or $O(n!)$ Laplace expansion when fraction-free, modular-CRT, $p$-adic lifting, or subtraction-free elimination exists.*

- **Historical lineage:**
  - **Collins (1967, 1971)** & **Brown & Traub (1971)** — *Subresultant PRS* and modular polynomial GCD.
  - **Bareiss (1968)** — *Sylvester's Identity and Multistep Integer-Preserving Gaussian Elimination* (exact fraction-free determinants and elimination).
  - **Lipson (1969)** & **Sasaki & Murao (1982)** — *Efficient Gaussian Elimination Method for Symbolic Determinants and Linear Systems*.
  - **McClellan (1973)** & **Cabay & Lam (1977)** — *Congruence Techniques for the Exact Solution of Integer Systems of Linear Equations*.
  - **Kannan & Bachem (1979)**, **Chou & Collins (1982)**, **Domich, Kannan & Trotter (1987)** — polynomial-time Hermite Normal Form (HNF) with bounded intermediate bit-lengths.
  - **Wang (1981)** / **Wang, Guy & Davenport (1982)** — rational reconstruction via the extended Euclidean algorithm.
  - **Dixon (1982)** — *Exact Solution of Linear Equations Using $p$-adic Expansions* ($O(n^3)$ modular inverse + linear $p$-adic lifting + exact verification).
  - **Lenstra, Lenstra & Lovász (1982)** & **Lenstra (1983)** — LLL lattice basis reduction for exact integer programming and thin polytopes.
  - **Char, Geddes & Gonnet (1984)** — *HEUGCD* (one-shot integer evaluation GCD verified by exact division).
  - **Grassmann, Taksar & Heyman (1985)** — *GTH algorithm*: strictly subtraction-free exact elimination for finite Markov chains.
  - **Wiedemann (1986)** — sparse Krylov/Berlekamp–Massey linear algebra over finite fields.
- **Mechanism:** Perform heavy elimination inside machine-word finite fields ($\mathbb{F}_p$, e.g. $p = 2^{61}-1$ or $p < 2^{31}$), fraction-free integer rings (Bareiss / Subresultant PRS), or subtraction-free Markov recurrences (GTH), then lift to $\mathbb{Z}/\mathbb{Q}$ via CRT or Dixon $p$-adic lifting and verify deterministically in exact arithmetic.
- **Applies across Nietslov:** One shared univariate GCD/Subresultant PRS core (`goal_factor_prime.rs` -> `goal_real.rs`, `questions.rs`, `goal_grobner.rs`, `goal_cad.rs`, `goal_series_closed.rs`, `goal_diophantine.rs`); Dixon $p$-adic + Bareiss exact linear solver (`linear.rs`); GTH + Dixon + binary powering (`manifest_markov.rs`); `goal_corner.rs` (float warm-start + Dixon basis certification) + HNF + LLL + Gomory cuts (`goal_milp.rs`); Bareiss LDLT (`goal_squares.rs`); $O(n^3)$ charpoly & $O(n^3 \log k)$ matrix powering (`goal_matrix.rs`, `goal_grobner.rs`).

### 4. Sign-Variation & Linear-Algebra Minimalism Over Heavy Remainder Sequences
> *Prefer pure sign-variation, linear-algebra, and Jacobian-guided methods over polynomial remainder sequences and brute-force enumeration.*

- **Historical lineage:**
  - **Vincent (1836) / Collins & Akritas (1976)** — *Real Root Isolation Using Descartes' Rule of Signs* (bit-shift + $+1$ Taylor shift subdivision; zero divisions, zero Sturm chain swell).
  - **Lazard (1983)** — *Gröbner-Bases, Gaussian Elimination and Resolution of Systems of Algebraic Equations* (linking Buchberger reduction to sparse linear algebra).
  - **Gebauer & Möller (1988)** — optimal product + chain critical-pair criteria for Buchberger's algorithm.
  - **Faugère, Gianni, Lazard & Mora (1989/1993)** — FGLM change-of-ordering by linear algebra.
  - **Shanks (1972)** / **Lagarias (1980)** — compact norm-only/infrastructure reasoning for Pell equations without materializing megabyte convergents.
- **Mechanism:** Avoid constructing large intermediate symbolic objects (Sturm chains, unpruned S-pairs, convergent pairs $(p_k, q_k)$ for infeasibility, full $p^{n-1}$ smooth lift trees) when sign variations, Jacobian ranks, modular filters, or norm recurrences decide the same mathematical fact exactly.
- **Applies across Nietslov:** Collins–Akritas Descartes root isolation (`goal_real.rs`); clean Gebauer–Möller + tail interreduction + modular separating-form filter (`goal_grobner.rs`, `goal_squares_ideal.rs`); Jacobian Hensel lifting with smooth-point early exit and convergent-free half-period Pell (`goal_diophantine.rs`); triangular $O(d^2)$ Gosper back-substitution (`goal_series_closed.rs`).

### 5. Quotient by Symmetry & Canonical Invariants First
> *Detect automorphisms and canonical normal forms once; divide search, DP, and SDP state spaces by the symmetry group.*

- **Historical lineage:**
  - **Weisfeiler & Leman (1968)** — color / equitable partition refinement.
  - **McKay (1978, 1981)** — *Practical Graph Isomorphism* (orbit pruning and canonical labeling).
  - **Golomb & Baumert (1965)** & **Brown & Purdom (1981)** — symmetry breaking in backtrack search.
- **Mechanism:** Equivalent variables, constraints, subproblems, and Gram blocks must be quotiented before branching or building relaxations, and invariant intermediates (`Ideal`, `m_irred`, factored scalars, RUR bases, `known` quotient tables) must be cached across iterations rather than recomputed.
- **Applies across Nietslov:** Canonical WL memoization & dynamic orbit symmetry breaking (`goal_parts*.rs`); shared `View`/`Ideal` caching across `level` & `min/max` (`goal_squares_solve.rs`); hoisted `find_rur` & guard caches (`goal_grobner.rs`); hoisted `others_never_zero` & factored `rec.alpha` (`goal_diophantine.rs`); cached `m_irred` & fiber resultants (`goal_cad.rs`).

### 6. Single-Pass Multi-Query & Witness-Carrying Computation
> *Prepare once, traverse once, carry witnesses along, and never pay full discovery twice.*

- **Historical lineage:**
  - **Horowitz & Sahni (1974)** — exact meet-in-the-middle decomposition.
  - **Baur & Strassen (1983)** — simultaneous derivative / adjoint evaluation in constant factor.
- **Mechanism:**
  - Record argmin/witness backpointers during DP/B&B so witness reconstruction takes $O(n)$ tracebacks instead of $O(n \cdot d)$ full re-solves.
  - Combine simultaneous queries over the same feasible space (`(min, max)` for `Measure::Same`, vector weights for multi-term expectations and weighted `(num, den)`) into one traversal.
  - Do not discard exact structures (Simplex basis, Gröbner basis, RUR, CAD projection) or re-run full discovery inside `solve()` via a discovery-repeating `verify()` call; keep certificate verification strictly independent and zero-search.
- **Applies across Nietslov:** Witness-carrying `Line`/`Cases` and multi-term semiring `Weight` (`goal_parts*.rs`, `goal_choices.rs`); warm-started B&B + Gomory cuts (`goal_milp.rs`); single-pass `Goal::Image` (`goal_grobner.rs`); early-exit CAD cell lifting (`goal_cad.rs`); avoiding redundant `verify()` re-discovery across Wave 1–3 engines.

### 7. Structure-Matched Representation & Zero-Allocation Hot Paths
> *Match data layouts to sparsity and bit-width; eliminate AST-to-text-to-AST round-trips and full-vector scans in inner loops.*

- **Historical lineage:**
  - **Fateman (1974)** & **Hearn (1982)** — canonical sparse representations and subexpression sharing.
- **Mechanism:**
  - Pass typed algebraic structures directly between internal modules rather than formatting text strings and re-parsing (eliminating hidden parser/constraint limits such as `manifest_markov.rs` -> `goal_model.rs`'s 8-constraint cap).
  - Use variable-indexed watch lists, sparse active-variable lists, pre-reduced `u64` modular arrays, `u128`-accumulated inner products, and direct $O(d^2)$ traces (`sum A_ij B_ji`) instead of materializing $O(d^3)$ matrix products just to read a diagonal.
  - Do not invoke 256-bit/512-bit software-float SDP refinement on a degree relaxation already shown infeasible in `f64`.
- **Applies across Nietslov:** Direct exact Markov solver (`manifest_markov.rs`); `BigCost` branch-and-bound + conservative `i64` surrogate `Floor`/`Share` bounds (`goal_parts*.rs`); watch lists & sparse `settle` (`goal_parts.rs`, `goal_parts_line.rs`); `u128` modular poly arithmetic (`goal_factor_prime.rs`); $O(d^2)$ trace (`goal_grobner.rs`); `u64` pre-reduced `eval_mod` (`goal_diophantine.rs`); infeasible-degree short-circuit (`goal_squares_round.rs`).

### 8. Pre-Charged Exact Work Accounting & Deterministic Resource Bounds
> *Every potentially expensive integer, polynomial, matrix, or search operation is charged proportionally to its bit-length and dimension before allocation.*

- **Mechanism:** Prevent runaway memory/CPU stalls (such as multi-GB `BigInt` explosions) by pre-charging `(bits / 64)^2` work before forming large integers, multiplying high-term polynomials, pivoting dense rational matrices, or extending continued fractions. Every optimization must remain 100% deterministic across runs and worker counts.

---

## Part II — Six Verifiable Performance Invariants

Every engine and every performance-changing PR must satisfy all six invariants, verified through reproducible `nietslov run` studies and integration tests:

1. **Zero-Search / Replay Dominance:** Independent certificate replay uses strictly less work than discovery—zero search for algebraic, MILP, Diophantine, Markov, CAD, and symbolic-series proofs, and strict guided savings (`guided_work <= unguided_work <= discovery_work`) for finite plans.
2. **Exact Work Monotonicity & Worker Invariance:** Reported work is bit-length-charged and deterministic: `discover(q, d.work)` reproduces the exact answer, `discover(q, d.work - 1)` fails with `"budget exhausted"` on deterministic searches, larger budgets never lose an answer, and parallel workers produce identical answers and work counts.
3. **Memory-Bound Respect:** Stateful caches obey `table_bytes` (including `table_bytes = 0` graceful fallback without answer drift where memoization is optional) with bounded RSS.
4. **Asymptotic Scaling & Zero Hidden Cliffs:** Complexity matches the mathematical structure ($O(\log k)$ transient Markov steps, endpoint-invariant symbolic sums, additive block-decomposed solves, polynomial-time HNF/Dixon/Bareiss) with no silent fallback cliff below declared engine limits.
5. **Disguise & Symmetry Invariance:** Renaming unknowns, reordering equations, and adding redundant constraints preserve exact answers and avoid exponential blowups (`nietslov run examples` + all single-rule ablations).
6. **Release-Mode Before/After Evidence:** Every performance PR ships a reproducible `nietslov run` study reporting release-mode workload, `work` counts, `median_ns` timings, and exact output equivalence against the prior implementation (verified independently of timings).
