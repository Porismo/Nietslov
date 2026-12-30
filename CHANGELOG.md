# Nietslov changelog

What changed, newest first. Dates are those of the merge.

[README](README.md) · [Documentation](docs/README.md) · [Contributing](CONTRIBUTING.md)

## 0.3.0

### 2026-12-30

- **Wave 2 structural performance elevation (Hessenberg CRT RUR, Dixon/HNF/Gomory MILP, half-period Pell & Jacobian Hensel).** Fixed the active-only Gebauer–Möller chain criterion in `goal_grobner.rs`, replaced $O(d^4)$ Faddeev–LeVerrier `charpoly` with $O(d^3)$ 61-bit Hessenberg + explicit Hadamard-bound CRT lifting, replaced $O(d^3)$ matrix-product traces with $O(d^2)$ `mat_mul_trace`, added M61 modular separating-form pre-filtering in `find_rur` and modular Krylov degree prediction in `minpoly_of_one`, fixed per-guard caching in `rur_real_points`, hoisted RUR extraction out of `Goal::Image`, replaced $O(m!)$ Laplace `poly_det` with Samuelson–Berkowitz (1984), and removed duplicate in-solver `verify()` recomputation. In `goal_milp.rs`, connected `goal_corner::best` (float + Dixon $p$-adic LP certification), eliminated doubled columns for nonnegative variables, upgraded exact `Simplex` to Dantzig pricing with Bland anti-cycling and bit-length charging, added Kannan–Bachem (1979) / Chou–Collins (1982) multi-row HNF lattice infeasibility (2-node Lean-exported `Cut -> Dual` proofs), vertex Chvátal–Gomory cuts via Dixon `linear::factor`, primal rounding heuristics, and connected-component block decomposition. In `goal_diophantine.rs`, added convergent-free half-period Pell CF analysis (`pell_period_and_norms`), `a=0, c!=0` binary quadratic swapping, pre-reduced `u64` Hensel evaluation with Multivariate Hensel Jacobian smooth-point early exit and incremental lifting, pre-factored reciprocity `alpha`, cached `both_table`, and exact real-root discriminant domain bounds (solving high-offset Mordell curves such as `y^2 = x^3 - 2745`). Verified by the `perf-wave2-algebra-milp-diophantine` study.
- **Wave 1 structural performance elevation (Markov SCC/GTH/Dixon, `BigFactor` weighted spaces, decomposed SOS/Positivstellensatz).** Added Tarjan SCC block-triangularization, Grassmann–Taksar–Heyman (1985) subtraction-free elimination, Dixon $p$-adic linear solving, and $O(n^3 \log k)$ binary powering in `manifest_markov.rs` (scaling Markov chains cleanly to 128 states and 10,000 transient steps while preserving standalone Lean 4.37.1 balance-equation proofs on small chains and honest `"no Lean export"` refusal on direct-evaluated large chains); added exact Dixon `linear::factor` fast path in `Stage::express` (lifting the $10^9$ single-prime denominator cliff for linear `Model`s); added arbitrary-precision `Question::products_big` in `goal_parts_setup.rs` and unconstrained weighted-variable cancellation in `goal_choices.rs`; unblocked Hilbert Nullstellensatz refutations when inequalities are present; short-circuited 256/512-bit software-float `narrow()` on clearly infeasible relaxation degrees; added chordal cliques in `refute_stage` & relaxed clique cutoff (`<= 6`), single-row strict Rabinowitsch probing, `Climb` `Ideal` caching across levels, Gebauer–Möller chain criteria in `Ideal::new`, symmetric `weave()`, and Bareiss fraction-free LDLT in `semidefinite::eliminated()`. Verified by the `perf-wave1-markov-sos` study.
- **Elevated structural performance rubric & core exact algebra upgrades (`docs/performance-rubric.md`).** Codified Nietslov's eight-principle structural performance rubric (grounded in 1960s–1980s exact-computation algorithms) and six verifiable performance invariants in `docs/performance-rubric.md` and `AGENTS.md`, and applied them across the core algebra backbone: Mersenne-61 (`2^61-1`) modular pivot discovery + Wang (1981) rational reconstruction + Dixon (1982) $p$-adic lifting + Bareiss/Tarjan BTF helpers in `linear.rs` (19.8× speedup on `reuse` rational factorization, 6.4× speedup on 256×256 block-diagonal `execution-plans`); unified HEUGCD (Char–Geddes–Gonnet 1984) + stabilization-checked CRT polynomial GCD and Collins/Brown–Traub Subresultant PRS across all five engines; balanced binary-tree quadratic Hensel lifting, Frobenius reuse, tight Landau–Mignotte $2^{\lfloor n/2 \rfloor}$ bounds, and direct univariate factoring in `goal_factor*`; $O(n^3 \log k)$ binary matrix exponentiation in `goal_matrix.rs`; irreducible `Real` minimal polynomials with Vincent–Collins–Akritas (1976) Descartes real-root isolation in `goal_real.rs` (20.1× less work on degree-10 real roots, 6.6× less work on multi-quadratic real roots, 16× smaller Lean proof interval denominator on `2x+3/x`); and direct linear-factor rational root extraction in `goal_roots.rs`. Verified by the `perf-core-algebra` study.
- **Finite solver scaling (`CaseTrack`, `BigCost`, pre-indexed `Web`, directed bridges).** Replaced recursive scratch restarts in `Cases` and `Share` turns across `slice *= 2` rounds with an iterative resumable stack (`CaseTrack<W>`), preserving exact `FinitePlan` guided replay; lifted the `2^52` `BOUND` cap for finite `Space` `minimum`, `maximum`, `minimizer`, `maximizer`, and `find` via arbitrary-precision `BigCost(Option<Int>)` weights (solving 24-variable `10^18`-weighted optima in ~0.02 s with standalone Lean 4.37.1 proof export); pre-indexed `Web` DP transitions to eliminate binary searches and per-step heap allocations in `joined`/`loop_free` grid percolation; and added directed cut-variable bridge forcing in `Links::arcs`. Verified by the `finite-scaling` study and the `large-weight-finite-optima` worked example.
- **Real quantifier elimination, `infimum`/`supremum`, and symbolic series (`cell-projection`, `telescoping`).** Added 1D exact `infimum`/`supremum` (`Answer::LimitBound` with `attained` flag and optional attaining point) for open and asymptotic real domains; exact 2D Collins Cylindrical Algebraic Decomposition (`CadProof`, supporting `forall x [where ...]: ...` and `exists x [where ...]: ...` in `Model` and real-quantified `manifest` declarations, including irrational algebraic critical points and unattained open bounds); Gosper hypergeometric telescoping (`Answer::ClosedSum` for rational, exponential-polynomial, and factorial sums); and exact C-finite linear recurrence closed forms (`Answer::ClosedSequence` over `Q` and `Q(sqrt(d))` with arbitrary multiplicity), with standalone Lean 4.37.1 inductive proof export for rational/exponential-polynomial sums and rational-root recurrences. Verified by the `real-qe-and-series` study and five new worked examples.
- **Exact unbounded MILP and Diophantine engine (`integer-program`, `binary-quadratic`, `local-obstruction`).** Added exact rational simplex with row-GCD lattice checks, Chvátal-Gomory cuts, and branch-and-bound (`MilpProof` / `MilpNode`) certifying unbounded integer and mixed-integer `minimum`, `maximum`, `determine`, and `impossible` goals with standalone Lean 4.37.1 `omega` proof export for pure-integer programs; Lagrange continued-fraction period parity and huge fundamental witness extraction (`PellPeriod`, solving `x^2 - 61*y^2 = 1` with `y = 226153980` and `D = 109` with 15-digit `x`); and projective/inhomogeneous prime-power Hensel lifting (`Hensel`) plus ternary-conic quadratic reciprocity (`Jacobi`), lifting `impossible-manifests` (`impossible100.json`) from 0/100 to 61/100 independently proved and replayed declarations. Verified by the `integer-programs` study and six new worked examples.
- **Multivariate grevlex Gröbner basis, certified RUR real points, Nullstellensatz, and KKT extrema (`grobner`).** Added exact graded reverse lexicographic Gröbner basis computation with Gebauer-Möller criteria, lazy exact cofactor reconstruction, and Rouillier Rational Univariate Representation (`RurProof`) returning exact lexicographically sorted `Answer::RealPoints` for zero-dimensional multivariate `Solve ... over the reals` and real/positive `manifest` `goal: {solve: all}` systems (with Lean 4.37.1 proofs for rational and empty solution sets), pure-equation Hilbert Nullstellensatz refutations (exported to Lean 4.37.1 via `Squares.lean`), grevlex fallback for multivariate `Determine` / `Image`, and certified compact smooth equality-constrained KKT critical-point optimization (`KktProof`). Verified by the `grobner-elimination` study and four new worked examples.
- **Weighted finite spaces, weighted discrete laws, and exact Markov chains.** Added `Domain::Weighted` (`{values, weights}` in manifests and `[v:w,...]` in `Space`) for exact rational conditional probability and expectation over arbitrary weighted finite spaces (with arbitrary-precision BigRational fallback for large weights), `Law::Discrete` (`{discrete: [[x, w], ...]}`) for independent weighted discrete random variables with Lean 4.37.1 export in `lean/Means.lean`, and `Object::Markov` (`type: markov`) lowering finite-state discrete-time Markov chain hitting probabilities, transient `at(k, ...)` distributions/rewards, expected hitting steps/rewards, and stationary distributions to exact linear `Model` equations with automatic Lean 4.37.1 proof export. Verified by the `markov-chains` study and four new worked examples.
- **Real Positivstellensatz refutations & real-nonzero divisors (`refutation`).** `Model` and `manifest` `impossible` goals now work over `real`, `nonnegative`, and `positive` domains (and as a real relaxation for `integer`/`natural` impossibility), returning either a verified `witness` or an exact `empty` Positivstellensatz certificate (`−1 = squares + equations`, with Rabinowitsch inverses for `!=` and strict `>` rows). The same rule proves real-nonzero divisors whose infimum is zero (resolving issue #173's `Model real a,b; a*b!=0; maximum a*b/(a^2+b^2) = 1/2`), with Lean 4.37.1 export for polynomial refutations, `Step::Inverse`, and refuted divisors.
- **Universal algebraic lifting (`lift`).** Real `Model` and `manifest` problems now lift `sqrt` (on provably nonnegative radicands), `abs`, `min`, `max` anywhere in constraints or objectives, and pure `sin`/`cos`/`tan`/`exp` variables into exact polynomial relations with verified hidden coordinates (`atan2(s, c)` and `ln(u)` witnesses). Verified by the `real-refutation` study and six new worked examples.

### 2026-12-29

- **Guided finite replay.** Finite-space certificates (`nietslov/goal/v1`) record their winning strategy decisions in the optional `finite` field (`direct`, `cases`, `share`, `line` component variable orders or block cuts, and `added` whole-vs-product choices). Native `verify` checks any optimizer witness on the original expressions and follows `finite` directly at the tight cost cap without repeating exploratory turns, variable-order searches, cap raising, or witness reconstruction. Legacy certificates without `finite` remain accepted. Verified by the `finite-replay` study and documented with explicit [verification and trust boundaries](docs/reference.md#verification-and-trust-boundaries).
- **Breaking.** Removed the 15 legacy research archive directories, `_nietslov_archive`, legacy Python archive runners, and the optional `[project.optional-dependencies] research` Python dependencies (`milfoil`, `z3-solver`, `scipy`) so the repository and Python/Rust distributions ship as a clean standalone package. Historical archive materials remain in git history at revision `7a417b2`. `nietslov.run_experiment` now calls the in-process native module directly.
- Hardened the Lean subprocess runner with concurrent stdin/stdout/stderr pipes and a 600-second timeout, enforced duplicate JSON key rejection across all requests, fixed CLI `verify` / `lean_source` handling of `{manifest, certificate}` payloads, fixed `usize::MAX` work accounting in rule tables and fraction-sum counts, forwarded replay limits into manifest Lean compilation, guarded `mod(a, b)` for `b <= 0` in manifest compilation, guarded `goal_squares::glance` against non-finite values and `i128` overflow, released the Python GIL around long-running PyO3 calls, and removed unreferenced dead files (`src/goal_dyadic.rs`, `lean/Separation.lean`, `lean/Trace.lean`).

### 2026-12-28

All of these came with [#174](https://github.com/Porismo/Nietslov/pull/174) and [#175](https://github.com/Porismo/Nietslov/pull/175).

- Sums of powers of positive unknowns have [a method of their own](docs/reference.md#bounds-on-sums-of-powers), the rule `powers`. The least x + y + z with `x*y*z>=x+y+z` is 3√3, and the least a + 1/((a − b)(b − c)c) for falling numbers above zero is 4. Neither had an answer within the default budget before. Most of these answers take fewer than twenty units of `work`, and Lean checks them.
- The inverse of a positive divisor gets its sign before the search for squares starts. The least (a² + b² + c² + d²)/(ab + bc + cd + da) of positive numbers takes 22 units, where the default budget used to end without an answer.
- Finding the exact point that meets a bound takes less work. A closed chain of six weighted fractions takes 5,020 units instead of 494,963.
- A question is read with a fixed share of the budget, so a larger budget never loses an answer to a long product. The largest (x₁ + … + x₁₂)¹⁶ on a sphere takes 1,177 units instead of 15,718.
- `verify` accepts a best value that is a product of the roots in its example, such as ½√5 for the largest x·y + 2·y·z on the unit sphere. It used to refuse the certificate of that right answer.
- One unit of `work` stands for 1,024 small steps in [tables given by rules](docs/reference.md#tables-given-by-rules) and in counts of [fraction sums](docs/reference.md#integer-domains) too, as in sums of squares. The same budget reaches much further there. Reported amounts of `work` are smaller.
- The search for [points as a whole](docs/reference.md#points-as-a-whole) moves only the first point of each orbit in symmetric starts, and it tries such starts first. 276 lines at one angle in 23 dimensions take 11,012 units instead of 513,927. The starts may also move blocks of coordinates alike. So 176 lines in 22 dimensions and 126 in 21 now meet the bound 1/25.
- **Breaking.** `Factor` finds the [factors over the rationals that do not split further](docs/reference.md#irreducible-factors), in up to 8 unknowns. x⁴ + 4y⁴ is (x² − 2xy + 2y²)(x² + 2xy + 2y²). It used to know only linear factors. The answer `factors` has `variables`, and `terms` for each factor, in place of `variable`, `linear` and `constant`. Lean checks the answer when every factor is linear.
- Totals and averages over finite choices take weights of 2⁵² and more, such as `expectation 1000000000000000000*a`. A `Model` over real unknowns may have more than 128 of them.
- An exponent may be a whole constant in brackets, such as `2^(2^3)` or `x^(2+1)`. `all_different(x,y,z)` works in the one-line `Space` and `Model` too.
- The search for [finite questions](docs/reference.md#how-finite-questions-are-answered) is several times faster. It recognises equal parts with less work and compares several orders of the unknowns before it takes one. In processor time the study `cycle-seams` takes 3.6 seconds instead of 28.8, `exact-covers` 4.6 instead of 17.9 and `affine-caps` 5.0 instead of 15.1.
- Lean checks many more finite answers: [tables given by rules](docs/reference.md#tables-given-by-rules), [averages over random unknowns](docs/reference.md#averages-over-random-unknowns), counts of [fraction sums](docs/reference.md#integer-domains), [joined points and loops](docs/reference.md#joined-points-and-loops), counts up to [declared changes](docs/reference.md#counting-up-to-declared-changes), one long range that is seen through remainders, images under comparisons or with a finite complement, and [larger tables](docs/reference.md#checking-a-table-in-lean), such as colourings and draws with given sums.
- Lean checks many more best values over real unknowns, also irrational ones: bounds that turn, scale or sort the unknowns, averages over pairs of points, bounds in pieces, powers around one inner expression such as a determinant, the nearest table of low rank, and alike unknowns with a fixed sum. That a divisor is not zero is now part of what the theorem proves wherever its sign follows in a few steps. A refused export names its reason.

### 2026-12-27

All of these came with [#172](https://github.com/Porismo/Nietslov/pull/172).

- **Breaking.** Nietslov has only general methods now. The code that recognised single families of questions is gone, and those questions are [examples](examples) that the general methods answer. The `examples` study asks each one in changed versions and in disguise, with other names, another order and one more condition that changes nothing. It also switches off each rule in turn, and a rule that fewer than two examples need fails the check. `nietslov examples` prints an example with its request. The `replaced-methods` study asks the questions of the old methods again.
- `rules` lists the [rules of the search](docs/reference.md#the-rules-of-the-search) with their purpose, for finite questions and for all others. A budget can leave some out with `without`, and `resources.rules` names those that a search tried.
- A count over positive integers of [one sum of fractions](docs/reference.md#integer-domains) with any positive weights and powers, such as `2/u+1/v^2+3/(2*w)=1`, needs no bound in the question. It takes the place of the counters for three unit fractions and for equal unit fractions. **Breaking.**
- A count over wide positive ranges uses [the other root](docs/reference.md#positive-integer-ranges-and-the-other-root) of any equation in which every unknown is squared with a constant coefficient, in place of the search for ∑ xᵢ² = k ∏ xᵢ alone. Ranges may reach any signed 64-bit integer. The example `vieta_descent_example` is now `other_root_example`.
- A best value over whole numbers grows a bound on the value until the rows bound every unknown, in both directions, and splits a product that must be zero. An unknown that an equation gives as a root is not listed, so the least sum of two fourth powers in two ways, 635318657, takes 1,139 units of `work`.
- **Breaking.** The engine knows no theorem about particular equations any more. The identities `mediants`, `support` and `complete_projection`, the Rust type `ProjectionBound` and the fields `forced`, `additive_terms` and `shared_images` of `factorization` are gone. The growing search answers their questions from the rows. Where a best value needs a published result, such as a bound on the solutions of 3x⁴ − 2y² = 1, the question [assumes](docs/reference.md#whole-numbers-and-published-theorems) it. A box without points is proved empty, and its replay repeats the box.
- A question can [assume](docs/reference.md#assumptions) statements, such as a published theorem, with `assume` in a manifest or `assume NAME: STATEMENT` in a text request. They work like constraints. The result and its certificate list them, `verify` demands the same list, and a result that is empty only because of them says so.
- A manifest can bring [tables given by rules](docs/reference.md#tables-given-by-rules), such as `T(n)=T(n-1)+T(n-3)`, and use their entries wherever it takes a number. Unknowns can be [random](docs/reference.md#averages-over-random-unknowns) with a normal or uniform law or with given moments, and the average of a polynomial in them is exact. [Constant terms](docs/reference.md#constant-terms) read longer polynomials in several unknowns. The `given-rules` study compares all three with direct lists.
- Questions can include files of [shared definitions](docs/reference.md#shared-definitions). Seven files come with the package. `nietslov library` lists them, `--include` and the field `include` use them, and a certificate holds the definitions that its question uses.
- **Breaking.** The solver no longer knows shapes, quantities, relations and units by name. Include `shapes`, `quantities`, `relations` or `units`, or declare them in the question. The constants `THEORY_TYPES`, `OBJECT_TYPES`, `MEASURE_TYPES` and `MEASURE_UNITS` are gone.
- [One method](docs/reference.md#how-finite-questions-are-answered) answers every finite question. It takes the place of about thirty solvers that each recognised one kind, such as Latin rectangles, exact covers, orders, spanning trees or balanced draws. Their questions keep their answers and work after renaming, reordering and small changes too. The amounts of `work` are different. The new `finite-questions` study asks 182 questions of 23 kinds.
- A finite question can ask for [joined points and no closed loop](docs/reference.md#joined-points-and-loops), count up to [declared changes](docs/reference.md#counting-up-to-declared-changes) and let [an unknown choose the entry](docs/reference.md#entries-chosen-by-an-unknown), as in `f(f(i))=f(i)`.
- A sum or an average over finitely many choices is taken apart into products, and each factor goes along with its unknown. `Space x0,x1,x2,x3,x4,x5,x6,x7,x8,x9 in 0..5; where x0+x1+x2+x3+x4+x5+x6+x7+x8+x9=20; sum x0*x1*x2*x3*x4*x5*x6*x7*x8*x9` takes 1,059 units of `work`. Such products may be larger than 2⁵².
- Finite questions have up to 4,096 unknowns and definitions, 65,536 comparisons and 2 MiB of text, for counts and sums as well.
- Lean checks draws in the [same way](docs/reference.md#checking-a-table-in-lean) as other tables, also from lists that repeat a value. The theorem of a large `find` now says that every choice has the value. It used to say only that none has less.
- **Breaking.** The operations `partition_proof` and `draw_reduction` and the studies `partition-proofs` and `draw-reductions` are gone. So are the field `required_work`, the identity `determinant` and in Rust `BoundStep`. A best determinant is reported as a value. Ask for `maximizer` to get a matrix as well.
- **Breaking.** The bound of a stopped search has the schema [`nietslov/bound/v2`](docs/reference.md#bounds-from-a-stopped-search) and no steps. `verify` searches again with the same budget.
- **Breaking.** The manifest goals `measure`, `integral` and `volume` are gone, with all their domains and measures for graphs, orders, tilings, partitions, curves, maps, flags and words. Plain declarations ask the same questions. The reference shows [how to state them](docs/reference.md#constant-terms).
- **Breaking.** `reduce`, `successor_sweep` and `construct` with a sum or run problem serve studies only. Like `list` and `run` they need the default feature `research`. In Rust they are in `experiments::tools`.
- Expanding a polynomial counts toward the `work` of a manifest.
- One general method finds best values over real unknowns. It writes the difference from the value as a [sum of squares](docs/reference.md#bounds-by-sums-of-squares) plus multiples of the conditions. Floating point only proposes the numbers and exact arithmetic decides. Values and points may be irrational. `find` can use the same proof, also when only inequalities force the value. A value that is approached and never reached comes back as a proved bound in `partial`. Lean checks identities with rational numbers with one [fixed checker](lean/Squares.lean).
- `Model points v[12] in 3` asks about [all points of a family or all their pairs](docs/reference.md#points-as-a-whole) without coordinates. Large families of vectors in manifests compile to it.
- [`Image`](docs/reference.md#possible-values) reduces the powers of the observation by the equations until they depend on each other. This replaces the rule for autocorrelations, settles other systems too and gives the empty image for equations that contradict each other.
- `Solve` finds [every real solution](docs/reference.md#real-solutions) in one unknown, rational or not. The equation may use `abs`, `min`, `max` and quotients, and more equations and comparisons can stand beside it. `Solve x^5=x+1 over the reals` had no answer before. A manifest can ask the same with a `real`, `positive` or `nonnegative` unknown.
- **Breaking.** The answer kind `real_roots` replaces `square_preimages`, `quadratic_branches`, `nested_preimages` and `radical_pairs`, each of which knew one shape of polynomial. It lists the solutions themselves, with square roots where that is possible.
- Integer solutions of an equation in one unknown stay known beside irrational ones, up to degree 64. The new field `rest` of `integer_roots` holds the factor that no integer makes zero.
- **Breaking.** The general method replaces separate rules for single families of questions. Answers of the kinds `quadrature` and `gram_extremum` no longer occur, nor do the identities `balanced_product`, `capacity`, `centered_trace`, `contacts`, `cubic_support`, `discriminant`, `finite_image`, `hankel`, `kissing_bound`, `ordered_gaps`, `principal_minors`, `rank_fit`, `ratio_sum`, `separation`, `simplex_squares`, `spectral`, `spherical_selection`, `sum_of_squares`, `symmetric_vertex` and `tangent`. New answers have the kind `bound`. Certificates with the old names no longer replay, nor do those of autocorrelations, which had the plan `relations` for an image. A published theorem that such a rule relied on is now assumed by the question.
- **Breaking.** The composition plans `bounds`, `reductions`, `square_forms` and `products`, the answer kind `normalized_extremum` and the identity `constant` are gone. Sums of squares answer their questions, and Lean can now check the ones that had a normalized direction. The result field `reduction_search` is replaced by `counterexample`, two points where the asked expression differs.
- A best value over whole numbers or fractions may follow from a [bound for all real numbers](docs/reference.md#bounds-by-sums-of-squares) that a point of the question reaches. `Model integer x,y,z; x+y+z=9; maximum x*y+y*z+z*x` had no answer before.
- **Breaking.** One method solves [linear programs](docs/reference.md#proving-affine-bounds-by-duality), in place of three that eliminated unknowns. An assignment of ten people takes 140 units of `work`, a schedule of forty steps 37. The answers have the kind `bound`. The identity `linear` and the field `weights` of `extremum` are gone.
- Lean checks more answers: the best values of [one free coordinate](docs/reference.md#one-free-coordinate) that has to be whole, and those over whole numbers that a bound for all real numbers gives.
- Best values over points of a family may need [square roots](docs/reference.md#points-as-a-whole), such as the least largest scalar product of twelve points. A question may choose some of the points, weigh them, fix one coordinate or ask one pair to be strictly farther apart.
- The least `max(…)` or `abs(…)` and the greatest `min(…)` of expressions in real unknowns are ordinary objectives.
- `describe` lists the forms of `construct` and `manifest` by topic, with a runnable example for each.

### 2026-12-25

- [CI](.github/workflows/check.yml) runs every published study that needs neither Python packages nor a C++ compiler, so a study whose expectations a change overtakes fails the check ([#169](https://github.com/Porismo/Nietslov/pull/169)).

### 2026-12-24

- The project is available under the [MIT License](LICENSE).
- The project now lives at [github.com/Porismo/Nietslov](https://github.com/Porismo/Nietslov). GitHub redirects the old address.
- The README, the documentation and this changelog follow the structure shared by every Porismo project.
- **Breaking.** A command that checks supplied evidence exits with status 1 when the evidence is rejected or the check runs out of budget. [CI](.github/workflows/check.yml) runs every check on each push and pull request ([#161](https://github.com/Porismo/Nietslov/pull/161)).
- **Breaking.** `exclusion`, `induce`, `transfer`, `blindspots` and `necessity` refuse null evidence, as `verify` does. They used to ignore it and start a new search. Omit the field to search ([#165](https://github.com/Porismo/Nietslov/pull/165)).
- A certificate that only native replay can check is refused with `no Lean export`, whether or not Lean is installed ([#162](https://github.com/Porismo/Nietslov/pull/162)).
- Lean checks counts, sums, means, probabilities and optima that the solver finds by merging partial results. They used to have no Lean proof, a proof that listed every choice, or one about the solver's own program ([#166](https://github.com/Porismo/Nietslov/pull/166)).
- The least and greatest value of a function of one unknown is exact, including irrational values, which have the new answer kind `algebraic_extremum`. Integer equations can be counted or proved to have no solution without a given range, and long sums can be evaluated. Lean checks the polynomial sums. The other new answers have native replay only ([#167](https://github.com/Porismo/Nietslov/pull/167)).
- Lean checks those other answers too: rational and irrational turning points, integer counts and exclusions from finite ranges or moduli, and points found by substitution. All 1,153 answers of the `elementary-questions` study have a Lean proof, which the new `elementary-lean` study checks. A turning point where the difference from the value vanishes to a higher order keeps native replay only ([#170](https://github.com/Porismo/Nietslov/pull/170)).

### 2026-12-21

- Integer declarations accept `impossible` as a goal, with a frozen set of 100 cases ([#158](https://github.com/Porismo/Nietslov/pull/158)).
- Exact counts share boundary states across cuts and cycles ([#153](https://github.com/Porismo/Nietslov/pull/153), [#160](https://github.com/Porismo/Nietslov/pull/160)) and cover orders, layered objects and relabeled relations ([#150](https://github.com/Porismo/Nietslov/pull/150), [#157](https://github.com/Porismo/Nietslov/pull/157)).
- Certificates cover sharp bounds on spherical pairs ([#155](https://github.com/Porismo/Nietslov/pull/155)), sign conditions on finite images ([#156](https://github.com/Porismo/Nietslov/pull/156)), images with a finite complement ([#151](https://github.com/Porismo/Nietslov/pull/151)) and empty sets of optimizers ([#149](https://github.com/Porismo/Nietslov/pull/149)).
- Joint moments, conditioned path probabilities and closed character measures are exact ([#152](https://github.com/Porismo/Nietslov/pull/152), [#154](https://github.com/Porismo/Nietslov/pull/154)).

### 2026-12-20

- **Breaking.** Mathematical manifests must be formal declarations. Statement-only documents are no longer accepted ([#143](https://github.com/Porismo/Nietslov/pull/143)).
- Versioned manifests compile to mathematics, and their proofs replay against the original document ([#105](https://github.com/Porismo/Nietslov/pull/105)). Complete integer and finite solution sets are certified ([#146](https://github.com/Porismo/Nietslov/pull/146)).
- The solver discovers intermediate questions and reductions from the target ([#67](https://github.com/Porismo/Nietslov/pull/67) to [#69](https://github.com/Porismo/Nietslov/pull/69)).
- Exact duality, Gram witnesses, quadrature and descent certify bounds, extrema and counts ([#71](https://github.com/Porismo/Nietslov/pull/71) to [#104](https://github.com/Porismo/Nietslov/pull/104)).

### 2026-12-19

- Search takes one budget for work, table storage and workers ([#63](https://github.com/Porismo/Nietslov/pull/63) to [#65](https://github.com/Porismo/Nietslov/pull/65)).
- Partition searches and balanced draws are certified in Lean ([#61](https://github.com/Porismo/Nietslov/pull/61), [#62](https://github.com/Porismo/Nietslov/pull/62)).

## 0.2.6

### 2026-12-19

- Shared equations are reduced and forced coordinates proved before anything is enumerated ([#54](https://github.com/Porismo/Nietslov/pull/54)).

## 0.2.5

### 2026-12-19

- Inverse images, exact observations and attained optima are certified ([#53](https://github.com/Porismo/Nietslov/pull/53)).

## 0.2.4

### 2026-12-19

- The solver reuses a proved value while keeping the original model's restrictions and evidence ([#52](https://github.com/Porismo/Nietslov/pull/52), [release](https://github.com/Porismo/Nietslov/releases/tag/v0.2.4)).

## 0.2.3

### 2026-12-19

- Replaying an interpretation preserves its units and witness requirements ([#51](https://github.com/Porismo/Nietslov/pull/51), [release](https://github.com/Porismo/Nietslov/releases/tag/v0.2.3)).

## 0.2.2

### 2026-12-19

- Declared domains survive translation, and an unspaced comma between digits returns `unknown` before search ([#50](https://github.com/Porismo/Nietslov/pull/50), [release](https://github.com/Porismo/Nietslov/releases/tag/v0.2.2)).

## 0.2.1

### 2026-12-19

- Exact requests keep their operands and domain across the Rust, command-line, agent and Python interfaces ([#43](https://github.com/Porismo/Nietslov/pull/43), [release](https://github.com/Porismo/Nietslov/releases/tag/v0.2.1)).

## 0.2.0

### 2026-12-17

- The exact engine and its native studies run in Rust, after 18 parity runs against the earlier engine.

## 0.1.0

### 2026-12-17

- The first Nietslov engine, with a decoder experiment ([#1](https://github.com/Porismo/Nietslov/pull/1)).
