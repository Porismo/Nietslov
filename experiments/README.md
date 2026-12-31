# Learning from observations

## Worked examples

Run `nietslov run examples --output answers` outside the checkout with the
standard installation. The [study](examples.rs) asks every question in
[`examples`](../examples). Each file holds one question, its known answer,
where that answer comes from and at least one changed version. A change is a
`problem` or `manifest` of its own, or it adds conditions to the declaration
with `add` and gives other values or ranges with `set`. The engine has no code
of its own for any of them.

`nietslov examples` lists them. Give a name to read one and to ask it:

```sh
nietslov examples two-equal-cards | jq .request | nietslov agent
```

Every version is asked as it is written and in three
[disguises](disguises.rs). A disguise gives the unknowns other names and other
places, puts the conditions in another order and adds one condition that
changes nothing: one that holds for every number, one of the others again, or
a weaker one. The answer has to stay the same, and every certificate has to
replay.

A question that no rule answers yet says why under `open`. It stays in the
study. Once a rule answers it, the study fails until the mark is gone.

Then the study asks each version again without every single
[rule](../docs/reference.md#the-rules-of-the-search) that its search used. The
report lists under `rules` which examples lose an answer that way. A rule that
fewer than two examples need fails the study: it would be a rule for one
question.

## Methods that general rules replaced

Run `nietslov run replaced-methods --output answers`. Until revision `4c90d09`
the engine had many methods that each recognised one kind of question. The
tests and studies of this repository asked 21,048 different questions then,
and 847 of them got their answer from such a method only. The
[study](replaced_methods.rs) asks all [847](declarations/replaced-methods.jsonl)
of the general rules, compares each answer with the old one and replays each
certificate.

Some questions used words that are gone, such as the name of a graph or a
curve. They are asked in plain declarations now. Some old methods relied on a
published theorem that no certificate proved or named. The question now states
that theorem as an assumption, and the certificate repeats it. The report
counts both kinds and lists every question that stays open, with the reason.

All 847 keep their answer: 438 in the same words, 294 in other words and 115
with a stated theorem. Of these, 2 need more than the default budget.

## Shared integer impossibility declarations

Run `nietslov run impossible-manifests --output results` anywhere with the
standard installation. The [study](impossible_manifests.rs) submits the
[100 original declarations](impossible100.json) individually, without their
case labels. The file is byte-identical to the
[Adynatos corpus](https://github.com/Porismo/Adynatos/blob/6647f82d8b85fd59c7a3c8e3d3c314e0b214204a/benchmarks/impossible100.json).
Its SHA-256 is `8cd16f9366855e5dd47ad1ac2158319ad5f5a3a6c34c64e9448d4a032e902672`.
Ten declarations exclude the simultaneous zero. No transcription was needed.

Nietslov 84ce7ee rejected all 100 goals. On 3b07afc all 100 compiled
and reached search. All remained unknown, with no certificates to replay.
The independent control varies the sum of two integers whose difference
is one. All five contradictions and six witnesses replayed against their
declarations. Adynatos independently proved and replayed 65 of the 100,
leaving 35 unknown. To reproduce that check from a configured Adynatos
checkout, set `FILE` to the absolute path of this same JSON file and run

```sh
python3 -BS manifest.py compile_manifest "$FILE" --batch
python3 -BS manifest.py manifest "$FILE" --batch --out proofs
python3 -BS manifest.py verify "$FILE" --batch --out proofs
```

Median release CPU time in milliseconds per batch, using 15 alternating
JSONL runs of 20 batches each on Apple silicon, was as follows. The
baseline spent only the time needed to reject the new goal. As a control,
the 90 single equations with `goal: {find: x}` gave identical compiler and
discovery responses before and after the change.

| Batch | Compile before | Compile after | Manifest before | Manifest after |
| --- | ---: | ---: | ---: | ---: |
| 100 impossibility goals | 1.61 | 2.15 | 1.23 | 20.65 |
| 90 existing goals | 2.01 | 1.76 | 6.58 | 6.38 |

The later search for [integer points](#can-ordinary-questions-be-settled-without-a-special-method)
tries finite ranges, moduli and nearby points. It settled none of these 100
before exact Diophantine rules were added (all 100 ended with `budget exhausted`
after 0.48 s per batch). With `binary-quadratic` (Lagrange continued-fraction
period parity) and `local-obstruction` (projective prime-power Hensel lifting
and ternary-conic quadratic reciprocity), Nietslov now independently proves and
replays **61 of the 100** declarations (16/16 `pell`, 8/10 `t61`, 14/18 `t73`,
7/10 `t710`, 6/12 `t711`, 9/18 `t78`, 1/16 `t75`), plus all 11 parity controls,
with zero search during certificate replay.

## Unbounded MILP and Diophantine engine

Run `nietslov run integer-programs --output results` outside the checkout. The
[study](integer_programs.rs) checks 16 exact cases across unbounded integer and
mixed-integer linear programming (`integer-program`: Chvátal-Gomory cuts,
branch-and-bound, forced linear `determine`, and linear infeasibility),
binary-quadratic continued fractions (`binary-quadratic`: even-period negative
Pell refutations and 10- to 15-digit fundamental witnesses), and Diophantine
obstructions (`local-obstruction`: projective cubic Hensel lifting modulo 4 and
9, Mordell curves, and ternary conic surfaces), verifying standalone Lean
4.37.1 proof export on pure-integer MILP and Pell witness cases and confirming
that four tampered certificates fail replay.

## Real quantifier elimination and symbolic series

Run `nietslov run real-qe-and-series --output results` outside the checkout.
The [study](real_qe_and_series.rs) verifies 17 exact cases across 1D
`infimum`/`supremum` (`LimitBound`), 2D Collins CAD real quantifier
elimination (`cell-projection`: universal, existential, guarded, algebraic
critical points, unattained open bounds, and quantified impossibility), Gosper
hypergeometric sums (`telescoping`: rational, exponential-polynomial, and
factorial summands, both numeric and symbolic), and C-finite linear recurrences
(distinct rational roots, repeated roots, and quadratic surds such as
Fibonacci), confirming standalone Lean 4.37.1 inductive proof export on
rational/exponential-polynomial sums and rational-root recurrences and verifying
that three tampered certificates fail replay.

## Performance Canon rollout

Run `nietslov run perf-canon --output results` outside the checkout. The
[study](perf_canon.rs) verifies exact answers, native replay, standalone Lean
4.37.1 proof exports, work boundaries (`work` reproduces, `work - 1` exhausts),
and release-mode timings for Nietslov's adoption of the
[Porismo Performance Canon](https://github.com/Porismo/Perf-Canon) (declared in
`AGENTS.md`, enforced deterministically by
`tests/perf_canon.rs`): Tier 0 Motzkin/Farkas closed-form linear &
strict-linear real refutation hoisted before witness search
(`goal_squares.rs`, `goal_squares_solve.rs`), Tier 0 modular +
Integer-Root-Theorem cubic dissolution (`goal_integers.rs`), Tier 0/1
`Split` structural admissibility + `F_p` linear-tangent obstruction over
`Q(sqrt(d))` + Pigeonhole single-equation forcing + canonical state memoization
+ `f64` critical-point exact-`Surd` counterexample screen + `F_p` modular
squarefree certification + integer pseudo-remainder Sturm chains
(`goal_multipliers.rs`, `goal_multiplier_pieces.rs`), Tier 1 connected-component
`RurProof` decomposition with modular Lean 4.37.1 proof export (`goal_grobner.rs`),
precomputed `SMALL` lookup table + native `i64` `convergent_small` + single-pass
Baur–Strassen value+gradient (`goal_multiplier_search.rs`), O(1) rational fast
paths (`goal_surd.rs`), Tier 2/3 fast `Long<N>` arithmetic
(`goal_squares_long.rs`), portable SWAR `u128` `Monomial::join`/`signs`
(`goal_squares_polynomial.rs`), zero-alloc IPM scratch buffers
(`goal_squares_numeric.rs`), structural `Kernel` deduplication
(`goal_squares_round.rs`), flat `Vec<u64>` modular matrices (`linear.rs`,
`goal_grobner.rs`), `#![forbid(unsafe_code)]`, gold-standard `lto = "fat"` +
`codegen-units = 1` release codegen, and zero-`simp_all` Lean library hygiene.

## Wave 3-B finite solver structural performance

Run `nietslov run perf-wave3-finite-structural --output results` outside the
checkout. The [study](perf_wave3_finite_structural.rs) verifies exact answers,
replay, Lean exports, and release-mode timings for the PR-P5 upgrades:
Lengauer–Tarjan (1979) / Cooper–Harvey–Kennedy (2001) dominator-tree directed
strong bridges with spanning-arborescence multi-arc filtering, Tarjan–Yannakakis
(1984) Maximum Cardinality Search (MCS) and Rose (1970) Min-Fill orderings in
`Near::best`, warm-started `Con::Group` multipliers + conservative power-of-two
right-shift `BigCost` surrogates in `Floor` and `best_big` bounds pruning,
Duffin (1965) / Valdes–Tarjan–Lawler (1979) degree-2 series-parallel
contraction in `Solver::gather`, Tarjan (1972) articulation-point (1-separator)
branching priority in `Cases`, and the canonical single-pass `ProductVec`
vector semiring for multi-term `Question::products` / `products_big`.

## Wave 3-A CAD and symbolic series structural performance

Run `nietslov run perf-wave3-cad-series --output results` outside the checkout.
The [study](perf_wave3_cad_series.rs) verifies exact answers, replay, Lean
exports, and release-mode timings for the PR-P4 upgrades: Collins (1967) /
Brown–Traub (1971) Subresultant PRS resultant and GCD over `Z[a][x]`, finest
primitive squarefree pairwise-coprime basis (fixing repeated-factor `disc_x == 0`
soundness on `(x-2)^2*(x^2+2*x+a)>=0`), McCallum (1988) / Lazard (1994) 2D
reduced projection (dropping spurious non-leading coefficient cuts), cached
algebraic-fiber `m_irred` and `Res_a`, Abramov (1975) / Man–Wright (1994)
factorization-based Gosper dispersion, `O(d^2)` in-place Ruffini–Horner Taylor
shift and triangular back-substitution, unified C-finite recurrence solving over
`Q` and `Q(sqrt(d))` (mixed rational + quadratic, repeated quadratic, and
negative-discriminant oscillatory recurrences), and standalone Lean 4.37.1 proof
export for factorial sums and quadratic-extension recurrences.

## Wave 2 Gröbner, MILP, and Diophantine structural performance

Run `nietslov run perf-wave2-algebra-milp-diophantine --output results` outside
the checkout. The [study](perf_wave2_algebra_milp_diophantine.rs) verifies exact
answers, replay, Lean exports, and release-mode timings for the PR-P3 upgrades:
active-only Gebauer–Möller chain pruning, $O(d^3)$ 61-bit Hessenberg + CRT
`charpoly`, $O(d^2)$ `mat_mul_trace`, M61 separating-form pre-filtering, Krylov
minimal-polynomial prediction, Dixon $p$-adic LP + Dantzig/Bland simplex,
Kannan–Bachem (1979) / Chou–Collins (1982) multi-row HNF lattice infeasibility,
vertex Chvátal–Gomory cuts, connected-component MILP decomposition,
convergent-free half-period Pell CF analysis, pre-reduced `u64` Jacobian Hensel
lifting, pre-factored reciprocity `alpha`, and exact real-root discriminant
domain bounds (`y^2 = x^3 - 2745`).

## Wave 1 Markov, weighted space, and SOS structural performance

Run `nietslov run perf-wave1-markov-sos --output results` outside the checkout.
The [study](perf_wave1_markov_sos.rs) verifies exact answers, replay, and
release-mode timings for the PR-P2 upgrades: Tarjan SCC + Grassmann–Taksar–Heyman
(1985) + Dixon $p$-adic Markov chains scaling cleanly from 12 through 100 states
and `at(100, ...)` transient queries (lifting the old 8-constraint `Model`,
`WIDTH = 63`, and `MAX_TRANSIENT_VARS = 120` walls), 16-variable $10^{20}$-weighted
finite expectations via `BigFactor` `Product(Int)` DP (avoiding $2^{16}$ Cartesian
enumeration), and decomposed Positivstellensatz/SOS refutations (Nullstellensatz
with non-empty inequalities, infeasible-degree short-circuit before `Long<4>`/`Long<8>`
SDPs, chordal cliques, cached `Ideal`, and Bareiss fraction-free LDLT).

## Core algebra structural performance

Run `nietslov run perf-core-algebra --output results` outside the checkout. The
[study](perf_core_algebra.rs) measures release-mode work counts, exact work
boundaries (`work` reproduces, `work - 1` exhausts), exact replay, and timings
for the [Porismo Performance Canon](https://github.com/Porismo/Perf-Canon) core algebra upgrades: Mersenne-61 + Wang
(1981) + Dixon (1982) exact rational linear factorization (including a
10×10 Hilbert inverse requiring multi-step $p$-adic lifting and a dense 28×24
system), balanced binary-tree quadratic Hensel + tight Landau–Mignotte
factoring, irreducible `Real` + Vincent–Collins–Akritas (1976) Descartes
real-root isolation (20.1× less work on degree-10 real roots and 6.6× less work
on multi-quadratic real roots vs the Sturm-chain baseline), and $O(n^3 \log k)$
binary matrix exponentiation (`trace(A^16)` in 1 work unit).

## Finite solver scaling

Run `nietslov run finite-scaling --output results` outside the checkout. The
[study](finite_scaling.rs) verifies 12 cases covering arbitrary-precision
`BigCost` finite optimization (`minimum`, `maximum`, `minimizer`, `maximizer`,
quadratic products, fractional weights, and constant `find`) on 24-variable
`Space` problems with `10^18` weights beyond `2^52` (with standalone Lean
4.37.1 proof export), resumable iterative `Cases`/`Share` turns crossing
`SLICE = 4096` (11-queens count 2,680), pre-indexed `Web` frontier DP on grid
percolation (`4x4`, `5x5`, `6x6`), directed `joined` bridge forcing, and
rejection of tampered certificates.

## Rational witness width

Run `nietslov run witness-width --output witnesses` outside the checkout
with the standard installation. The [study](witness_width.rs) declares
two equations for x and its shifted reciprocal. It grades the witnesses
against 7/A and A/(A+7) for A = 100^e. At e = 10 and 19 both versions
replay. At e = 20, 23 and 31 the previous search failed to recover the
witness. All five now replay within the same default work budget.
Each case records the independent coordinates and certificate.

## Guarded finite images

Run `nietslov run guarded-images --output images` outside the checkout
with the standard installation. The [study](guarded_images.rs) compares
strict and weak quadratic inequalities at seven thresholds. An independent
integer loop checks membership by position relative to the endpoints and
grades the distinct rational values after squaring. Each case records
the control, work and replayable proof. Zero work must yield no proof.
On c3e9585 the compiler rejected all 14 guarded inputs. Native replay
now verifies all 14 in 3,490 work units. Removing the comparisons gives
14 proofs in 2,912 units on both versions. All 14 guarded images also have a
Lean proof, which they had not before.

## Cofinite coordinate images

Run `nietslov run cofinite-images --output images` outside the checkout
with the standard installation. The [study](cofinite_images.rs) varies
two independent linear equations in hidden variables. The first coefficient
has a repeated root. A vanishing residual restores that point unless the
second equation rules it out. The grader computes the exclusions directly.
Previously all six images were unresolved. All six now replay natively
at default work and have a [Lean proof](../docs/reference.md#more-mathematical-objects), while a
zero allowance yields no proof.

## Empty finite optimizers

Run `nietslov run empty-optimizers --output optima` outside the checkout
with the standard installation. The [study](empty_optimizers.rs) varies
the parity of a linear constraint over a 5 by 5 grid. A separate nested
loop grades the minimum and maximum of the coordinate difference.
On a78230c the two feasible cases replayed and the other two stopped at
`empty conditioning space`. All four now replay, including the two
empty sets. A zero work allowance returns no certificate.

## Exact image coefficients

From outside the checkout run `nietslov run image-coefficients --output images`.
The [study](image_coefficients.rs) uses only the installed engine. For nine
values of n from 2 through 32 it declares A as the sum of the first n odd
numbers, R = (A + n) / (3(n + 1)), and (z − R)²(z + R)² = 0 over the
rationals with each factor written twice. The independent identity A = n²
gives the two expected values −n/3 and n/3. Only the grader uses this identity.

On d5ee36d all nine declarations compiled and discovery stopped at
`expression limit` before search. With closed coefficients all nine compile,
return both distinct values and replay against their original declarations
at the default budget. A zero budget still yields no certificate. Each case
records the input, expanded problem, proof, work and independent values.

## Exit status of checked evidence

Run `nietslov run evidence-status --output status` outside the checkout
with the standard installation. The [study](evidence_status.rs) finds
evidence for seven inputs, covering the six operations that check it. It
replays each for its own input and for a different one, repeats two
replays without enough budget and submits null in place of all seven.
Submit the 23 recorded requests through the CLI and compare its exit
status with the expected one:

```sh
jq -r '.cases[] | [.evidence, .expected_exit, .operation, (.arguments | tojson)] | @tsv' status/result.json |
  while IFS="$(printf '\t')" read -r evidence expected operation arguments; do
    nietslov "$operation" "$arguments" > /dev/null 2>&1
    echo "$operation $evidence: expected $expected, got $?"
  done
```

On e32467b all 16 commands with evidence exited with status 0, including
seven with rejected evidence and two without a verdict. Now only the seven
intact replays do. The printed verdicts and the agent replies are identical.

## Guided finite replay

Run `nietslov run finite-replay --output replay` outside the checkout with
the standard installation. The [study](finite_replay.rs) compares guided
native replay (using the recorded `finite` plan on `nietslov/goal/v1`
certificates) against unguided legacy replay (stripping `finite`) across
eleven finite questions covering every recorded strategy variant (`direct`,
`cases`, `share`, `line` variable orders, `line` block cuts, and `added`
whole-vs-product choices) as well as `minimizer`, `maximizer`,
`probability`, `alike` orbit counts and `find`. Each answer is checked
against an independent control, and tampered answers, truncated/trailing
plans, duplicate or out-of-range variable indices and plans attached to
non-finite certificates are verified to be rejected.

| Case | Strategy | Unguided work | Guided work | Saved |
| --- | --- | ---: | ---: | ---: |
| `alternating-line` | `line` (`order`) | 297 | 34 | 263 |
| `latin-blocks` | `line` (`blocks`) | 658 | 224 | 434 |
| `no-rect-share-max` | `share` | 7,846 | 693 | 7,153 |
| `no-rect-share-maximizer` | `cases` (optimality only) | 2,411 | 844 | 1,567 |
| `assignment-minimizer` | `cases` (dual bound) | 14 | 1 | 13 |
| Remaining 6 first-turn cases | `added`, `cases`, `direct` | 842 | 842 | 0 |
| **Total (11 cases)** | **all 8 tags** | **12,068** | **2,638** | **9,430** |

Guided replay uses at most as much work as unguided replay on every case
and cuts total replay work across the suite from 12,068 to 2,638 units
(78.1% less).

## Real refutations and algebraic lifting

Run `nietslov run real-refutation --output refute` outside the checkout with
the standard installation. The [study](real_refutation.rs) tests 17 real and
integer-relaxation questions covering Positivstellensatz infeasibility
certificates (`Model` and `manifest`), Rabinowitsch inverses for `!=` and
strict `>` rows, real feasible witnesses, real-nonzero divisors (including
`a*b/(a^2+b^2)` under `a*b!=0` from issue #173), and exact algebraic lifting
of `sqrt`, `abs`, `min`, `max`, `sin`, `cos`, `tan`, and `exp`. Every answer
replays natively, every polynomial refutation and non-scaled refuted-divisor
bound exports a Lean 4.37.1 proof, five unsafe domain-violation inputs are
rejected, and three tampered witness or refutation certificates fail replay.

## Weighted spaces, discrete laws, and Markov chains

Run `nietslov run markov-chains --output markov` outside the checkout with
the standard installation. The [study](markov_chains.rs) verifies 16 exact
probability, expectation, and stationary-distribution problems across
absorbing and ergodic Markov chains (`Object::Markov`), weighted discrete
random laws (`Law::Discrete`), and conditioned weighted finite spaces
(`Domain::Weighted` and `[v:w,...]` syntax, including `>2^52` huge-weight
exact BigRational fallback) against independent matrix-power and exact
enumeration controls. All 13 Markov and discrete-law cases export standalone
Lean 4.37.1 proofs, all 3 weighted finite spaces report consistent
`no Lean export` refusals, and 5 invalid specifications (non-stochastic row,
infinite hitting time, non-positive weight, weighted `sum`, weighted `count`)
are rejected.

## Multivariate Gröbner bases, RUR real points, and KKT systems

Run `nietslov run grobner-elimination --output grobner` outside the checkout
with the standard installation. The [study](grobner_elimination.rs) checks 15
multivariate polynomial problems under `Rule::Grobner`: rational, guarded,
irrational, and empty real solution sets via certified Rouillier RUR
(`Answer::RealPoints`, both `construct` and `manifest`), Hilbert
Nullstellensatz refutations (`Solve` and pure-equation `Model`), multivariate
`Determine` and `Image` eliminations, and compact smooth equality-constrained
KKT extrema (`KktProof`). All 12 rational/empty cases export Lean 4.37.1
proofs, all 3 irrational/KKT cases emit consistent `no Lean export` refusals,
and 3 tampered certificates (dropped RUR point, altered Nullstellensatz
system, flipped KKT extremum) are rejected.

On 916c99a five of the seven commands with null started a new search and
exited with status 0. Only the two `verify` commands failed. Now all seven
are errors, for the CLI and the agent alike.

## Complete solution sets

Run `nietslov run solution-sets --output sets` from outside the checkout.
[The study](solution_sets.rs) compares 55 point lists on square integer
grids against direct enumeration of every ordered pair. It also checks
18 signed cubic equations against divisibility of the linear factors,
including repeated, coincident and nonintegral roots. The controls only
grade the returned sets. Each certificate must replay against the original
declaration. Repeating each search with one less unit of work must yield
no certificate.

## Formal families

Can the caller name a family once and have the compiler preserve exactly
the choices in the original problem? Run the installed CLI from an empty
directory.

```sh
nietslov run formal-families --output families
nietslov run problem-manifests --output coordinates
nietslov run manifest-spacing --output transport
```

[Formal families](formal_families.rs) compares two declarations for each
of three complete graphs on 3, 4 and 5 labeled vertices. One assigns a
color to each two-element subset and quantifies over triangles. The other
enumerates the edges and writes each constraint explicitly. The compiled
problems must agree. Independent enumeration of all edge masks gives
6, 18 and 12 admissible colorings. A second family defines the pairwise
differences of binary variables and their total squared difference.
For each size 2 through 6 a separate enumeration uses the number of
ones times the number of zeros. The definitions add no choices.

For real families of size 4, 6 and 8 the experiment names pairwise
differences and fixes the sum of their squares at n²/4. Center the
coordinates and let S be their sum of squares. The pairwise square sum
equals nS. The fourth-power sum equals n times the sum of fourth powers
of the coordinates plus 3S², hence is at least 4S². Assigning half the
entries to −1/2 and half to 1/2 attains the bound. The expected minima
are 4, 9 and 16. Grouping by references in the original spelling missed
the last two bounds. Grouping by the expanded coordinates recovers both.

Each result must replay against its declaration. A zero budget must
yield no certificate.

[Problem manifests](problem_manifests.rs) compares 12 declarations of
binary functions with explicit coordinates and an independent count.
[Manifest spacing](manifest_spacing.rs) compares 18 folded YAML documents
against their JSON controls. See the [declaration contract](../docs/reference.md#problem-manifests)
for scope, expansion limits and verification.

## Declaration controls

The [input files](declarations/) contain 1,048 mathematical controls. The
file name gives the installed study name. For example, run the following
from outside the checkout.

```sh
nietslov run declared-scalars --output scalars
nietslov run indexed-sums --output sums
nietslov run polynomial-curves --output curves
```

The [shared runner](declarations.rs) sends only the declaration to
discovery at the specified or default budget. It compares an answer to
the independent expected value afterwards, replays the proof against the
same input and checks the zero-budget stop. Six controls in indexed sums
allow an unknown result. A wrong answer fails even on those controls. Six
others, on polynomial curves, stayed open until the search compared
[turning points](#can-ordinary-questions-be-settled-without-a-special-method).
Eight bounds rest on published inequalities, which their declarations
state as a condition: Shapiro's inequality for five cyclic sums with seven
to eleven quotients, and the inequality of Böttcher and Wenzel for three
commutators. The engine then has to find the point that attains the bound.
Five declared scalars divide in several free coordinates by expressions that
no row keeps from zero directly. Linear rows, a row about a product or a sum of
squares have to show it. The expected values come from the inequality of the
means and from the derivative in x + y. The engine before sums of squares
answered none of the five. Integer simplices and finite moments keep their
additional independent checks.

These fixtures retain the mathematics and controls from the
[earlier experiments](https://github.com/Porismo/Nietslov/tree/78a843bcba9e8cf79a52507853cb0e1bdc10d530/experiments).
Use that revision to reproduce the former wording studies. The caller
now supplies every declaration. Only compilation, mathematical discovery
and replay are measured here.

## Which weighted points fit on a sphere?

```sh
nietslov run active-sphere --output selections
```

Needs Lean 4.37.1. In twelve questions each point on a sphere has a
yes/no unknown and a weight, and chosen points keep a distance. Radius,
dimension, distance and the number of points vary. The controls are known
numbers of points that fit: simplices, signed axes, pairs of opposite points
and directions 60 degrees apart, 6 in the plane, 12 in space and 24 in
dimension four. The weights go up by one from point to point, so the answer
is the sum of the largest weights that fit.

The numbers 12 and 24 are published theorems for
[three](https://arxiv.org/abs/math/0410324) and
[four](https://annals.math.princeton.edu/2008/168-1/p01) dimensions. The
engine knows no such number. The two questions that need one state it with
[`assume`](../docs/reference.md#assumptions), and the study checks that both
stay open without it. Every certificate must replay within the work used for
discovery, and a changed value must be refused. With one unit of work neither
the search nor the check succeeds. Lean checks all twelve, from 20 unknowns
for five points up to 125 for the 25 points in dimension four. An assumed
theorem is a premise there. On b6a2993 none of them had an export. See
[points as a whole](../docs/reference.md#points-as-a-whole).

## Can one method answer finite questions of every kind?

```sh
nietslov run finite-questions --output finite
```

No external dependencies. [The study](finite_questions.rs) asks 182 questions
of 23 kinds. Small ones are checked by a list of all choices and large
ones by a calculation made for their kind. Each question is asked again with
other names, in another order and with a condition that is always true, and
the small ones with one value fixed. Every answer must replay with exactly
its own work. One unit less must stop, and a changed answer must fail.

| Kind | Questions | Most choices | Calculation for large ones | Answer | Work |
| --- | ---: | ---: | --- | ---: | ---: |
| Colors of a ring | 8 | 10⁵⁰ | (k − 1)ⁿ + k − 1 for even n | 488736… (47 digits) | 10 |
| Separate points of a ring | 10 | 10²⁴ | Lucas numbers, half of the points | 40 | 5 |
| Products of a set | 8 | 10¹⁸ | (n + 1)! | 507580… (84 digits) | 3 |
| Products of neighbours | 8 | 10¹⁰ | The average of all pairs | 770 | 4,274 |
| Dominoes on a board | 10 | 10³⁴ | Fill the first free cell, keep the profile | 21,001,799 | 279 |
| Trees on named points | 8 | 10⁶ | nⁿ⁻² | 16,807 | 357 |
| Trees inside a board | 6 | 10³ | List only | 192 | 100 |
| Closed tours of a board | 8 | 10¹⁸ | Walk from one cell | 1,072 | 335 |
| Two joined points | 8 | 10¹² | (3/4)ⁿ for n steps with two sides each | 3486784401/1099511627776 | 3 |
| Orders with given descents | 8 | 10⁸ | Insert the largest number | 162,512,286 | 8,652 |
| The best full bag | 8 | 10⁹ | Best gain for each weight | 288 | 6 |
| The total of dice | 8 | 10³¹ | Count by total | a fraction | 403 |
| Queens on a board | 8 | 10⁷ | Place queen by queen | 92 | 186 |
| The cheapest assignment | 8 | 10⁸ | Least price for each set of used tasks | 55 | 7 |
| The largest determinant | 6 | 10⁴ | List only | 16 | 5 |
| Partial orders | 8 | 10⁶ | List only | 4,231 | 302 |
| Squares with equal sums | 6 | 10⁵ | List only | 8 | 18 |
| Equal sums of squares | 8 | 10⁷ | Count by total | 11,080 | 3,876 |
| Rings of beads | 6 | 10⁷ | Average over the turns | 1,398,500 | 25 |
| Arrays of different labels | 9 | 10⁷⁷ | Fill cell by cell, a published number for 9 by 9 | 6,670,903,752,021,072,936,960 | 38,461 |
| Orders without a pattern | 8 | 10⁶ | Insert the largest number | 591,950 | 440 |
| Orders without a mean between | 8 | 10⁸ | Place number by number | 6,128 | 4,441 |
| Maps by a rule | 9 | 10³ | List only | 196 | 2 |

On 4c90d09 about thirty solvers each recognised one kind of finite question.
Together they answered 112 of these 182 questions, 43 of 75 as stated,
39 of 66 in another order and 30 of 41 with a fixed value. In their place
[one method](../docs/reference.md#how-finite-questions-are-answered) knows no
kind. It splits a question into parts and remembers each part by its shape.
It answers all 182.

It visits far fewer cases, but each one costs more. The studies of the removed
solvers ask the same questions as before, and they take longer. The table gives
processor seconds for a whole study, with startup, replay and altered answers,
on an Apple M1 Max that had other work as well.

| Study | Before | Now |
| --- | ---: | ---: |
| affine-caps | 1.4 | 5.0 |
| exact-covers | 0.3 | 4.6 |
| cycle-seams | 1.2 | 3.6 |
| determinant-bounds | 1.2 | 2.5 |
| sum-streams | 0.1 | 2.5 |
| binary-selections | 0.1 | 1.8 |
| order-relations | 0.1 | 1.5 |
| edge-counts | 0.1 | 1.4 |
| cyclic-words | 0.0 | 0.7 |
| conditional-choices | 0.6 | 0.7 |
| finite-orders | 0.1 | 0.5 |
| rank-gaps | 0.0 | 0.5 |
| finite-frontiers | 0.1 | 0.2 |
| orbit-intervals | 0.1 | 0.2 |
| latin-rectangles | 0.0 | 0.1 |
| block-arrays | 0.0 | 0.1 |

## Can transitivity recover a labeled order?

```sh
nietslov run order-relations --output orders
```

No external dependencies. For three through seven labels, the
[study](order_relations.rs) independently enumerates triangular zero-one
matrices, rejects failures of transitivity and counts the compatible
permutations of each surviving matrix. This restores the labels for both
partial and total orders. Check native replay, changes to the count and
interruption one work unit short.

The question only lists its conditions, one for each pair and one for each
triple of labels. The 6,129,859 partial orders of seven labels take 6,690
units, which fits the default work.

## Can inequalities reveal complete rows and columns?

```sh
nietslov run latin-rectangles --output rectangles
```

No external dependencies. For widths three through five, the
[study](latin_rectangles.rs) assigns symbols cell by cell and counts every
completed row prefix. For two rows of widths six through nine, it uses
inclusion-exclusion on fixed points of the second permutation. Check native
replay, altered counts and interruption. The declaration only says which
cells differ. The engine reads off the rows and columns in which every
symbol occurs.

## Can distance constraints recover a cycle through all binary words?

```sh
nietslov run cyclic-words --output words
```

No external dependencies. For lengths two through four, the
[study](cyclic_words.rs) pins zero to all or some initial bits of the first
word, including the empty subset. A direct walk from every allowed start
supplies an independent count. It neither orders the axes nor prunes forced
moves. The study checks native replay, a changed count and work exhaustion.

## Can implications count functions under composition constraints?

```sh
nietslov run conditional-choices --output choices
```

The [study](conditional_choices.rs) compares with direct enumeration
of pairs of functions on three or four points. They satisfy different
composition identities at one argument or everywhere. The last case
counts tuples of commuting maps on two points. Of the four possible
maps, only the identity commutes with every other one. This supplies
a separate count. Every result must replay and reject both a changed
count and a replay one work unit below completion.

Here each value of a function has its own switch. A manifest can write the
same identities directly, as in `f(g(i))=g(f(i))`. See
[entries chosen by an unknown](../docs/reference.md#entries-chosen-by-an-unknown).

## Can forbidden triples reveal independent affine geometries?

```sh
nietslov run affine-caps --output caps
```

The [study](affine_caps.rs) combines independent components with free
choices. Direct subset search supplies the comparison through dimension
three. For dimension four the control is Pellegrino's published maximum,
as reported in [Partitions of AG(4,3) into maximal caps](https://www.sciencedirect.com/science/article/pii/S0012365X14003069).
Only the experiment uses this value.

A question lists its triples and says nothing of a geometry. The solver finds
the independent parts on its own. For the 81 points of dimension four it
settles a few points first and then ever larger sets around them, by
[average shares](../docs/reference.md#how-finite-questions-are-answered): points
trade places without changing a condition, so some best choice takes at least the
average share of such a set. 4c90d09 had a solver that reconstructed the
coordinates of the lines and knew nothing else. Changed questions rename and
reorder the unknowns, turn inequalities around and repeat rows.

| Workload | Work limit | Answered | Work | Processor seconds |
|---|---:|---:|---:|---:|
| Study | 16,384 | 16 → 16 / 17 | 67,781 → 25,235 | 0.00 → 0.52 |
| Study | 1 billion | 17 → 17 / 17 | 466,408,336 → 92,121 | 0.45 → 1.62 |
| Changed questions | 16,384 | 16 → 16 / 17 | 69,274 → 25,079 | 0.00 → 0.56 |
| Changed questions | 1 billion | 17 → 17 / 17 | 466,410,552 → 92,667 | 0.44 → 1.74 |

The general solver is slower here. The 81 points alone take 1.5 processor
seconds instead of half a second. It needs the trades. With one point given it
takes 124,954 units and 1.9 seconds, with one point left out 187,484 units and
2.6 seconds, and with one triple left out 315,680 units and 5.1 seconds. The old
solver answered none of these three.

## Can a selection meet coverage and capacity constraints together?

```sh
nietslov run binary-selections --output selections
```

The [study](binary_selections.rs) tests two representations. Sixteen
intersecting-edge families have an independent control. If every pair
of selected edges meets, they share a vertex or form a triangle.
Removing one coverage condition permits a full star. For sixteen
binary tables an independent scan checks every assignment, including
variants that fix a partial sum. The experiment requires replay,
rejection of changed maxima and abstention one work unit below completion.

## Can incidence determine an edge count?

```sh
nietslov run edge-counts --output edges
```

The [study](edge_counts.rs) checks 44 pairs of simultaneous statistics
by decoding every Prüfer word on five through eight vertices. Four
coloring problems use an independent enumeration of all 32,768 colorings
on six vertices and containment for larger graphs. Each answer must
replay, reject an altered count and stop one work unit below completion.

The trees are given by the condition that every set of vertices except the
full one is joined to the rest. With
[joined points](../docs/reference.md#joined-points-and-loops) the same
question needs only two conditions.

## Which positive coordinates can contribute to the optimum?

```sh
nietslov run integer-support --output support
```

The [study](integer_support.rs) compares bounds before and after
changing coordinates. The 36 square sums
[assume](../docs/reference.md#whole-numbers-and-published-theorems) Watson's
result, and the 24 sums of fourth powers Fermat's descent. The 24
questions with a zero product need no assumption. A finite square scan checks 36 scaled sums
on a short interval. It provides no information outside that interval.
The engine must independently check two positive witnesses in the
larger coordinate before taking exact preimages. The other 48
controls exercise exclusions by signs or by fourth powers. All
answers require attainment and all interrupted searches abstain.
See [published theorems as assumptions](../docs/reference.md#whole-numbers-and-published-theorems)
for the scope of native replay.

Release comparison against `222d741` with default limits. Timings
include startup and are medians of five alternating batches after
warmup.

| Requests | Answered | Total work | Median ms |
| --- | ---: | ---: | ---: |
| 84 study questions | 0 → 84 | 30,180 → 35,352 | 21.10 → 18.13 |
| 510 additional requests | 0 → 510 | 155,780 → 185,480 | 66.64 → 71.65 |

The additional checks vary scale, orientation, powers, and support.
All 594 certificates replayed. Verification rejected all 594 altered
values. Other controls remove a necessary positivity assumption,
change the coefficient powers, exclude the witness or omit one
of the intermediate roots.

With the published statements as assumptions and the general search, all
84 answers are the same. Work rose from 35,352 to 52,783 units in total,
and the largest question from 560 to 933. Each of the 60 assumed questions
is refused without its statement, and a certificate whose list of
assumptions is cleared fails to replay.

## Does each projected root lift through the entire polynomial?

```sh
nietslov run polynomial-lifts --output lifts
```

The [study](polynomial_lifts.rs) has two possible source values per
question and evaluates the objective independently at their lifts.
In 32 cases zero is feasible but suboptimal. The old reader silently
kept just one power of a polynomial, so a valid nonzero root could
vanish during both discovery and replay. The full polynomial now
determines each candidate. Multiple target terms cannot supply a
unique lift through this method.

Release comparison against `e18e4eb` at default limits. Timings
include startup and are medians after warmup over five alternating
study runs and three additional batches. These adversarial cases
deliberately exercise the defect and do not estimate its frequency.

| Requests | Correct | Incorrect | Unanswered | Total work | Median ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| 64 study questions | 0 → 64 | 32 → 0 | 32 → 0 | 25,888 → 28,592 | 12.68 → 18.82 |
| 450 varied powers and coefficients | 0 → 450 | 164 → 0 | 286 → 0 | 181,963 → 201,112 | 49.23 → 57.96 |

The earlier verifier accepted all 196 wrong certificates. The new
one rejected all 196 and all 514 altered values. Every corrected
answer replayed. A separate set of 3,663 earlier requests produced
byte-identical replies.

## Can descending one coordinate count a finite integer variety?

```sh
nietslov run vieta-descent --output descent
```

The [study](vieta_descent.rs) compares search on sorted solutions with
direct enumeration of labeled tuples in three to seven dimensions.
It varies the product coefficient, imposes asymmetric ranges, and
compares unrestricted, ordered and unequal coordinates. All 90
counts matched. Each certificate replayed and each interrupted
search stopped without an answer.

Release comparison against `b90bf77` at the default budget. Median
times include startup across five alternating batches after warmup.

| Requests | Answered | Total work | Median ms |
| --- | ---: | ---: | ---: |
| 90 direct controls | 52 → 90 | 753,603 → 10,527 | 74.6 → 23.5 |
| 240 reordered and rescaled cases | 85 → 240 | 639,167 → 10,182 | 92.3 → 37.1 |

The second control independently enumerates the short ranges and
solves a single quadratic for the remaining coordinate. It includes
disjunctions, unequal lower bounds and up to eight coordinates.
The first prototype recognized only 92 of these 240 because it
required declaration order to match polynomial order. Matching range
endpoints by variable name recovered the others. All previously
answered counts were unchanged. Native replay rejected all 330
altered counts.

The search for ∑ xᵢ² = k ∏ xᵢ alone has since given way to the general
rule of [the other root](../docs/reference.md#positive-integer-ranges-and-the-other-root):
every unknown squared, the other value of one unknown leads to another
solution, cut parts of the box hold the solutions with no step down.
On the 90 direct controls it answers all 90 with the same counts, using
83,202 work units instead of 10,527, and the study takes 1.35 s instead
of 0.9 s (median of three release runs, startup included). Saved
changed questions gain two answers that the narrow search refused,
a² + b² + c² = 3abc + 1 (none up to a million) and a² + b² + 2c² = 4abc
(121 up to a million). Up to 1,500 nine equations, with and without the
filters `a<=b & b!=c`, matched a count that solves the quadratic in c
for every pair a, b.

The study also asks x² + y² + z² + c = kxyz with ranges up to 100,000 for 31
choices of k and c. The control goes through all pairs x ≤ y that a sorted
solution can have. With k = 1 and x = 2 the square of the distance of the two
values of z is −4(4 + c) for every y. Bounds on each term do not show that, so
the search went through every y. It now drops a part of the box where this
square is negative, or settled and not a square. The default budget answers 31
of the 31 instead of 9. With c = 0 and k = 1 there are 136 solutions, for 1,212
units instead of 401,102. Where the square is a square, as with c = −5, every y
gives a solution, and the count takes work for each of them.

## Can adjacent fractions bound an unbounded integer search?

```sh
nietslov run integer-rays --output rays
```

The [study](integer_rays.rs) varies both signs of a quadratic
difference, unequal coefficients, signed objectives and filters that
exclude the first positive solution. Three families attain the smallest
allowed second coordinate. A separate integer square scan checks the
fourth. All 64 optima passed native replay and interruption checks.

Release comparison against `d08edee` at default limits. Timings
include startup and are medians of five alternating runs after warmup.

| Requests | Answered | Total work | Median ms |
| --- | ---: | ---: | ---: |
| 64 study questions | 0 → 64 | 19,952 → 22,032 | 9.09 → 10.08 |
| 714 additional requests | 125 → 714 | 805,905 → 259,518 | 116.77 → 70.28 |

The extra controls use 206 direct scans with unit difference, 400
with varying differences and 108 requests with powers or a feasible
axis. They include shared factors and permutations. Of the 125 earlier
answers, 124 replies remained identical. One quartic minimum kept its
value and assignment and changed from a two-root projection to a
fraction proof, using 362 work units instead of 629. The prototype
taking one mediant at a time ran out of work on eight requests. Whole
continued fraction steps closed all eight. A separate 2,500-request
check found 190 solutions within the first 500 second coordinates.
All 190 minima matched. A finite scan supplies no exclusion beyond
that interval.

The fraction search has since given way to the general
[growing search](../docs/reference.md#factored-search), which bounds the
value and lets the rows bound each unknown. It answers all 64 questions
with the same values and examples. Discovery work rose from 22,032 to
50,865 units in total, and the largest single question from 376 to 2,291.

## Can remaining requirements determine the count?

```sh
nietslov run exact-covers --output covers
```

The [study](exact_covers.rs) counts pairings with four or five copies of
each choice. Two independent bipartite components give a squared factorial
control. Complete graphs on even and odd numbers of vertices give a
double factorial control and zero respectively. Each pair contributes
its own choice of copy. All 30 answers match and replay natively.
The study also checks interrupted search and exhausted table space.

## Can incidence reveal a hidden order?

```sh
nietslov run finite-orders --output orders
```

The [study](finite_orders.rs) encodes directed tours and pairwise
comparisons with fixed precedences on seven or eight objects. Five
cost assignments vary the objective, direction and declaration order.
A separate control enumerates permutations on the original objects.
All 20 values match and pass native replay. One work unit less stops both
discovery and replay.

## Can ordered streams count equal sums without storing every pair?

```sh
nietslov run sum-streams --output streams
```

The [experiment](sum_streams.rs) varies the domain on three families.
Diagonal lengths in a square control the three-variable count and their
squared lengths control the four-variable count. Jacobi's four-square
formula controls a nonlinear family with signed domains. Only the
experiment uses these controls. Native replay checks all 60 answers, one
work unit less stops both discovery and replay, and without any memory the
answer is the same.

## Which partial assignments leave the same finite question?

```sh
nietslov run finite-frontiers --output frontiers
```

The [experiment](finite_frontiers.rs) varies the number of binary axes
from 13 through 24. It measures the average size of independent sets on
a cycle, balanced signed sums, coverage of triples, a product under pair
constraints and cyclic implications. Independent counts and extrema
supply controls only. All answers replay natively. Removing one work
unit from each discovery leaves all 60 without a certificate.

The same study also includes 12 products across six to eight binary
axes. Summing a factor `k+x` over one axis gives `2*k+1`. Multiplying
these one-axis sums gives an independent control without expansion.
All twelve answers replay and each stops one unit below its cost.

## Can a few integer witnesses exhaust an unbounded problem?

```sh
nietslov run complete-projections --output projections
```

The [study](complete_projections.rs) varies polynomial roots, quartic
coefficients and scaled simultaneous squares. Its five families use
12 parameters each. All 60 results matched the independent objectives
and replayed within 256 work units. One unit below each discovery cost
every search stopped without a certificate. See [published theorems as
assumptions](../docs/reference.md#whole-numbers-and-published-theorems).

After warmup, five alternating release batches compared the same
default-budget requests against `57e9c5a`. Times include startup while
other jobs were running. Additional work tests positive candidates
and lifts the survivors after simpler bounds failed.

| Cases | Answered before → after | Total work before → after | Median elapsed before → after |
| --- | ---: | ---: | ---: |
| Installed study | 0/60 → 60/60 | 26,880 → 33,998 | 19.6 → 26.1 ms |
| Univariate equations with varying powers, lifts and filters | 8/160 → 160/160 | 76,552 → 85,008 | 24.1 → 34.3 ms |
| Shuffled and rescaled simultaneous squares and quartics | 0/130 → 130/130 | 80,580 → 123,257 | 26.5 → 25.2 ms |

The tests also reject duplicate roots, a feasible but suboptimal
witness, changed hypotheses, and a single hit when two are needed.
The separate 3,567-request regression archive was byte-identical.

The engine now knows none of these theorems. Each quartic and quadruple
question [assumes](../docs/reference.md#whole-numbers-and-published-theorems)
the published statement about its equation, with the source as its name:
Akhtari for N x⁴ = (N−1) y² + 1, Dujella for the quadruple and Togbé and
Yuan for the last two families. The polynomial roots need no assumption:
the growing search splits the product that has to be zero. All 60 answers
are the same and replay with their own work. Discovery work rose from
33,998 to 44,768 units in total. Each of the 48 assumed questions is
refused without its statement, and a certificate with the statement
dropped or renamed fails to replay.

## Can positive ratios reveal a bound after scaling and permutation?

```sh
nietslov run ratio-sums --output ratios
```

The [study](ratio_sums.rs) varies the length from 3 to 26, reverses
row order and uses nonuniform scales. It tests a single successor,
two successors and all other vertices, counting identical cases once.
Equal source values independently predict an attainable value. The
positive controls require a global lower bound, a witness and native
replay. A search with less work must never prove another value. The
eight out-of-range cycles must stay open. The tests include explicit
rational counterexamples for lengths 14 and 25.

With one successor the ratios multiply to one, and weighted means prove
the bound. With all other vertices the sum splits into one part for each
vertex. With two successors the sharp bound is a published theorem,
[Ando, Theorem 1.1](https://www.math.s.chiba-u.ac.jp/~ando/Shapiro.pdf),
for odd lengths 3 to 23 and even lengths 4 to 12. The engine does not
know it. From length four on the declaration states it as a further row
and the engine recovers the scales and the point. Nothing is stated for
the other lengths. See [bounds by sums of squares](../docs/reference.md#bounds-by-sums-of-squares).

## Can a sign matrix realize a candidate Gram determinant?

```sh
nietslov run determinant-bounds --output volume
```

The [installed study](determinant_bounds.rs) asks for binary maxima, sign
minima at orders 4 through 12 and the largest determinant with entries from 0
through 9 at orders 4 through 7. It compares with
[OEIS A003432](https://oeis.org/A003432) after accounting for the border and the
size of the entries. A determinant is linear in every entry, so the largest one
with entries from 0 through 9 is reached by entries 0 and 9 alone. Reference
values are confined to the experiment. Reducing the work allowance to one unit
below each observed search cost leaves every question open.

4c90d09 enumerated Gram matrices and knew entries 0, 1 and −1 only. Now the
[finite solver](../docs/reference.md#how-finite-questions-are-answered) builds the
matrix row by row, and a bound on the volume discards what cannot win.

| Work limit per question | Answered | Total work | Processor seconds |
| ---: | ---: | ---: | ---: |
| 16,384 | 9 → 18 / 21 | 54,541 → 56,156 | 0.13 → 0.54 |
| 500,000,000 | 16 → 21 / 21 | 290,445,553 → 91,774 | 0.66 → 0.93 |

## Can tight constraints prove a global quadratic bound?

```sh
nietslov run convex-faces --output faces
```

With Lean 4.37.1 the [experiment](convex_faces.rs) checks minima and
maxima on closed half-spaces, including cross terms, simultaneous
contacts and an affine equality. A former release had a rule for this one
shape. Now all six come from the general search for
[sums of squares](../docs/reference.md#bounds-by-sums-of-squares). Each witness
must attain the reference value, replay within the discovery budget, pass Lean
and fail with a negative multiplier.
See [the proof](../docs/reference.md#quadratic-bounds-on-affine-faces).

## Can Lean check dense rational bounds?

Run `nietslov run tangent-arithmetic --output tangent-proofs` with
Lean 4.37.1. The [experiment](tangent_arithmetic.rs) varies the
dimension from three to eight and alternates minima and maxima.
The last residual is fixed at one. Triangular back substitution can
make all earlier residuals vanish, so the signed final weight gives
an independent control.

Lean once reached its recursion limit on the largest of the six. It verifies
all six now that the kernel compares
[polynomials with whole coefficients](../docs/reference.md#verifying-dense-rational-bounds-in-lean).

## Can one identity certify a quadratic extremum on a linear subspace?

Run `nietslov run quadratic-sections --output sections`. The
[study](quadratic_sections.rs) asks 13 questions through the public Rust API
and replays every certificate. Independent product bounds, comparisons of
square coefficients and equal-coordinate witnesses give the controls.
No external solver is required.

Ten answers come back. Two objectives are unbounded and stay open, and
contradictory equations are named as such without a certificate. On the unit
circle 2(x² + xy) equals 1 + cos 2t + sin 2t, so the least value is
(1 − √2)/2.

A method of its own used to compare the two quadratic forms on the subspace
and to give a direction with its length. [Sums of squares](../docs/reference.md#certifying-quadratic-extrema-on-linear-subspaces)
replaced it. On the same 13 questions, with five alternating runs:

| | Own method | Sums of squares |
| --- | ---: | ---: |
| Answers | 9 | 10 |
| Work | 6,084 | 659 |
| Median time of the batch, ms | 18 | 483 |

The nine old answers are the same. The new answers name an exact point, and
Lean can check the ones with a rational value.

## Can a few touching constraints prove a global bound?

Run `nietslov run quadratic-contacts --output contacts` with Lean 4.37.1.
The [experiment](quadratic_contacts.rs) checks one to four active sites,
unequal offsets, a rescaled metric and a reversed objective. Diameter
bounds control the intervals and opposing sites. Positive barycentric
weights give independent bounds for the triangle and tetrahedron.

The solver bounds the square of the radius by an ordinary sum of squares,
without a rule for this shape. The six optima pass native replay and Lean
verification. The disk around (0, 0) and (1, 1) has the irrational radius
√2/2. A missing lower branch restriction and a strict tangency leave the two
remaining queries open. See the [proof](../docs/reference.md#proving-bounds-from-touching-quadratic-constraints).

## Can a few constraints certify sharp moment bounds?

Run `nietslov run affine-duality --output moments`. The
[study](affine_duality.rs) gives the public API one model at a time.
Probability weights live on 12, 16, 20 or 24 consecutive integer sites
starting at zero. At three prescribed half-integer means per grid it
requests both second-moment extrema and an affine observation. The
independent controls use the chord joining neighboring sites for the
minimum and the chord joining the two endpoints for the maximum.

Nine larger models follow. They assign 6, 8 or 10 people to as many tasks,
plan 12, 25 or 40 steps that wait for each other, and play three fair games
with 7, 11 or 15 moves. A list of all sets of tasks, a walk through the steps
and the symmetry of the games are the controls.

Six dense programs have 30, 60 or 120 unknowns and 25, 50 or 100 rows, with
and without signs. They are made around a chosen point. Every row touches it
or leaves room there, and the objective adds touching rows, so the best value
is known in advance.

All 51 requests have matching answers and native replays at the default
allowance, and a changed value is refused. The engine before the general
methods answered the first 36 and four of the larger nine. See how the
[weights of the rows](../docs/reference.md#proving-affine-bounds-by-duality)
are found and checked.

## Can a finite distribution attain the next moment bound?

```sh
nietslov run moment-quadrature --output quadrature
```

For each degree from two through nine, the [experiment](moment_quadrature.rs)
constructs independent examples for a minimum and a maximum. The
engine receives the interval, lower moments and objective. It must
prove the bound and provide an attaining distribution using no more
than the declared slots. Each result must replay within its discovery
budget and fail once a point of the distribution loses its weight.
See [bounds by sums of squares](../docs/reference.md#bounds-by-sums-of-squares).

## Can a projection certify a least-squares matrix fit?

```sh
nietslov run rank-approximation --output fits
```

The [experiment](rank_approximation.rs) uses ten rectangular targets
with orthogonal columns, rotating pairs of coordinates and varying the
inner dimension. Dropping the shortest columns gives an independent
attainable loss. The solver receives only scalar products in a real
model and must prove optimality. Each certificate must replay within
the discovery budget and reject the feasible zero product at its true
loss. See [bounds by sums of squares](../docs/reference.md#bounds-by-sums-of-squares).

## Do sums of squares reach the extremes of a cubic?

```sh
nietslov run cubic-moments --output cubics
```

The [experiment](cubic_moments.rs) varies the size of a symmetric
matrix and the support of a nonnegative vector. Each of the nine
questions goes to the public engine as an ordinary real model.
Independent examples give attainable values. The engine must prove
matching bounds, replay within the discovery budget and reject each
altered value. The matrices have up to 28 free entries. A change of
basis that keeps the question removes the entries off the diagonal
before the search for squares begins. See
[bounds by sums of squares](../docs/reference.md#bounds-by-sums-of-squares).

## Can squares prove a sharp bound on one coefficient?

```sh
nietslov run coefficient-bounds --output coefficients
```

The [experiment](coefficient_bounds.rs) varies degree and coefficient
position over twelve real systems. Expanding a product of complex
linear factors independently gives an attainable value. The engine
receives only the coefficient equations and objective and must prove
a matching upper bound. Each proof must replay within the discovery
budget. Without its squares it must be refused. See
[bounds by sums of squares](../docs/reference.md#bounds-by-sums-of-squares).

## Can one method prove three different geometric bounds?

```sh
nietslov run gram-projections --output projections
```

The [experiment](gram_projections.rs) varies the dimension, number
of points and objective. Independent controls use repeated simplex
vertices for a diameter bound, equal nonzero eigenvalues for a frame,
and oriented edges of a simplex for signed correlations. Each result
must pass native replay within the work used for discovery. See
[bounds by sums of squares](../docs/reference.md#bounds-by-sums-of-squares).

On a line and in the plane the diameter bound needs nothing else. In three and
four dimensions the question brings along Jung's theorem of 1901
(J. Reine Angew. Math. 123, 241-257) as an
[assumption](../docs/reference.md#assumptions). Points with all distances at
most 1 lie in a ball with squared radius d/(2d+2). The bound itself then
follows from a sum of squares.

## Can a Gram matrix certify the largest attainable volume?

```sh
nietslov run gram-volumes --output volumes
```

The [experiment](gram_volumes.rs) asks for three maxima in each
dimension from two through four. It uses mutually orthogonal points,
a fixed squared length of their sum, and a simplex on the sphere.
Direct evaluation of the three attaining matrices gives independent
controls. Each answer must include a witness and pass native replay.
See [bounds by sums of squares](../docs/reference.md#bounds-by-sums-of-squares).

## Can a Gram matrix prove an inverse-power energy minimum on a sphere?

Run `nietslov run spherical-energy --output energies`. The
[study](spherical_energy.rs) requests 18 minima using only the public
API. The first 16 compare even powers with independently computed chord
lengths of centered simplices and signed axes in dimensions two through
five. The other two sum reciprocal distances of two points more than the
dimension. Their controls use the lengths within orthogonal regular simplices
and between them. The solver receives only the coordinate equations and the
requested sum. The default budget suffices, and all certificates must replay
within their reported work. See
[points as a whole](../docs/reference.md#points-as-a-whole).

## Can distances determine a configuration without choosing coordinates?

```sh
nietslov run spherical-distances --output distances
```

[The study](spherical_distances.rs) uses the installed engine alone.
In dimensions 2 through 6 it compares the results with centered simplices
and signed coordinate vectors. A regular hexagon and an icosahedron
supply two further chord-length controls. Every model has a second
version with one strict comparison. In a simplex all pairs have the
least distance. None can be farther apart, so the strict version has no
greatest value and must stay open. Every other arrangement has a pair
that is farther apart, and the value stays the same.

The engine proves the bound for one typical pair of points and then
looks for an arrangement that reaches it. See
[points as a whole](../docs/reference.md#points-as-a-whole).

## Can the prover find a value that depends on an unasked one?

```sh
nietslov run backward-questions --output backward
nietslov verify --verifier lean - < backward/certificate0.json
```

[This study](backward_questions.rs) requires Lean 4.37.1. For each k
from 1 through 12 it asks five questions. The first three need a value that
the request does not mention. The other two have varying objectives with an
attainable endpoint. The solver receives only the model and request. The study
checks the following results independently and replays every answer natively
and in Lean.

| Request | Independent control | Answers |
| --- | --- | ---: |
| Find y on the circle of radius k with x ≥ k | y = 0 | 12/12 |
| Find z = x²y² given k ≤ xy ≤ k | k² | 12/12 |
| Maximize v = 3z + 2 with the same constraints | 3k² + 2 | 12/12 |
| Minimize x²y² + z with k ≤ xy ≤ k and −1 ≤ z ≤ 2 | k² − 1 | 12/12 |
| Maximize 2x²y² − 3z + 1 with those bounds | 2k² + 4 | 12/12 |

All 36 controls stay open. Lowering the circle cutoff by one allows different
values of y. Raising it by one leaves no point. Opening the lower endpoint of
z removes the minimum. The direct search is an additional control in the
installed study.

A search for such unasked questions used to run backward from the target.
[Sums of squares](../docs/reference.md#values-that-the-rows-fix-together)
replaced it. One identity uses all rows at once, so no question in between has
to be guessed. On the same 96 questions, with five alternating runs:

| | Search for questions | Sums of squares |
| --- | ---: | ---: |
| Answers | 60 | 60 |
| Work | 762,525 | 109,314 |
| Median time of the batch, ms | 176 | 3,185 |

The 60 answers take 987 units together. The rest of the work and nearly all of
the time go to the 36 questions that stay open.

## Can several rows together fix a value that none of them fixes alone?

```sh
nietslov run target-reductions --output reductions
nietslov verify --verifier lean - < reductions/certificate0.json
```

[The study](target_reductions.rs) requires Lean 4.37.1. For k from 1 through
12, the first three families each include a fixed target, a relaxed guard
admitting two answers and a tightened guard admitting no point. The other
three families test a different sign condition, a change of scale and
coincident bounds on both product and sum. The engine receives only the
model and target. The study checks the expected answers separately.

| Fixed cases | Answers |
| --- | ---: |
| Sum of cubes, fixed sum of squares and product, nonnegative sum | 12/12 |
| Circle of radius k with x ≥ k | 12/12 |
| Square of a product with coincident product bounds | 12/12 |
| Replace the nonnegative sum with x > 0 | 12/12 |
| Replace y with 2y and retain x > 0 | 12/12 |
| Coincident bounds on both product and sum | 12/12 |

All 36 variable controls returned two feasible points that disagree on the
target. All 36 empty controls stayed open. The study replays each answer
natively and in Lean and times the default and direct searches separately.
These families test particular mechanisms. They do not estimate coverage on
unrelated problems.

A chain of intermediate questions used to give these answers.
[Sums of squares](../docs/reference.md#values-that-the-rows-fix-together)
replaced it. On the same 144 questions, with five alternating runs:

| | Chain of questions | Sums of squares |
| --- | ---: | ---: |
| Answers | 72 | 72 |
| Work | 1,111,025 | 516,664 |
| Median time of the batch, ms | 1,048 | 1,224 |

All 72 answers can be exported to Lean. Before, 54 could.

## Can one counted graph answer many conditional questions?

```sh
nietslov run conditional-access --output conditional
```

[The study](conditional_access.rs) uses only the standalone package.
It builds one 20-node graph for x + y = 63 with all three coordinates
between 0 and 63. It tests three signed linear observations at eight
values of z. Seven restrictions give 64 points each and one gives none.
All 24 counts and endpoint pairs agreed with address enumeration and the
closed form from substituting y = 63 − x. Both witnesses of each nonempty
query were members with the requested z and claimed value.

In a local release run, projecting all 24 queries took a median 0.040 ms.
Reading the 4,096 addresses once, caching the points and scanning them
for the same queries took 6.75 ms. Both paths reuse the prepared graph
and exclude setup. The timing depends on graph size and machine load.

## Can successive readings replace richer arithmetic?

In [continuation](https://github.com/Porismo/Nietslov/blob/7a417b2/continuation/README.md), one snapshot with rational drive
recovered the linear decoder for only 5 of 112 six-site networks. That
study used algebraic numbers to carry several independent values in one
snapshot.

The [new experiment](observations.rs) keeps the rational drive.
It gives Nietslov all six readings at each step, starting from rest. When the
current decoder cannot reconstruct a reading, the difference supplies the
next independent site and its reconstruction weights. The decoder stores only
the selected sites and their weights. The experiment passes only that model
from one step to the next, testing whether a new caller can resume it.

| Observations since rest | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Reference decoders recovered | 5 | 24 | 57 | 84 | 104 | 112 |

At step four, keeping only that snapshot recovers 5 decoders. Learning from
all four recovers 84. At each step the recovered networks match exactly
those in the [earlier control](controls.json) at the corresponding
algebraic degree. This agreement holds for these 112 networks.

We check that the learned and reference spaces have equal dimension and
that every reference basis vector can be reconstructed. After six observations
we freeze the decoder. Reading only its selected sites reproduces all six
values at step seven in every network.

## Can a new combination be ruled out before we learn it?

[Two sensors](joints.rs) report whether their source is at the
low or high end of a three-position range. Both streams have the same six
initial readings, including an unrelated bit. Both then show the two sensors
on together for the first time, once for each value of that bit.

| Decoder input | Linear rank before and after | Readings rejected | Joint tests learned |
| --- | ---: | ---: | ---: |
| Readings alone | 4 | 0 | 0 |
| Two laws sharing one source | 4 | 2 | 1 |
| Same laws with independent sources | 4 | 0 | 0 |

Run `nietslov run joints` after installing the package. The decoder
gets each sensor's law separately. It receives no joint feature or error flag.

`Decoder(sites, relations=[left, right])` takes finite tables. Each row is a
dictionary of simultaneous assignments. Integer keys and decimal strings
index sites from zero. Other strings name hidden variables. Values are
rational. Each table allows any of its rows. Omitted keys are unconstrained. All tables must allow a
common assignment. Supply complete alternatives for each law. Treating a
sample as a complete table would turn missing data into false exclusions.

`observe(values)` learns a compatible reading as before. Otherwise it leaves
the linear decoder unchanged and returns a `Conflict`. Its `terms` exclude
the reading even with all other sites free. Dropping any one term permits
a completion, recorded in the corresponding entry of `witnesses`. This
gives one inclusion-minimal explanation. Other explanations may exist.
The decoder reuses that joint test on subsequent observations. You can
also call `conflict.matches(values)` directly. `read` remains linear and
does not certify feasibility.

The search can be exponential in the number of tables. It establishes
incompatibility relative to the supplied laws. It cannot infer from the
stream alone whether the sources are shared or which reading to change.

The same experiment inserts 16 independent hidden bits between the two
sensor laws. There are 65,536 assignments to these bits. Earlier, for a
fixed incompatible source, the search retried the last sensor for every
assignment. Now it tries just one. If a row adds no binding that a later
table can read, a failure further down cannot be repaired by choosing a
different row here. The excluded pair is unchanged.

Pass the same tables to `decode`, `nietslov decode --relations`, or the JSON
agent. For example, these laws copy a shared bit to two sites.

```sh
nietslov decode '[[0,0],[1,0],[1,0]]' --relations '[[{"0":0,"x":0},{"0":1,"x":1}],[{"1":0,"x":0},{"1":1,"x":1}]]'
```

The two rejected rows share a single conflict. Each entry in `rejected`
pairs a zero-based observation index with an index into `conflicts`.
Pass the returned model to resume with the same laws. The conflict cache
and rejection indices are local to each batch.

## Can a linear model rule out every impossible observation?

Run `nietslov run implications`. In each of the 256 functions on four sites, a lit
site requires its successor to be lit. Train only on the four smallest
closed readings obtained by following each site forward. Then test every
binary reading against the original implication rule.

| Method | Systems classified exactly | Impossible readings admitted |
| --- | ---: | ---: |
| Linear reconstruction alone | 24 / 256 | 1,288 |
| Same training plus the implication tables | 256 / 256 | 0 |

The [experiment](implications.rs)
also compares the complete set of admissible readings with the join of the
tables and with an independently addressed polynomial relation. The laws
are supplied. The agreement does not establish that the linear observations
alone reveal those laws.

## Which consequences can the engine discover?

Run `nietslov run exploration`. The [experiment](exploration.rs) uses the
same 256 four-site systems as `implications`. Only the apparatus sees the
transitions. The learner can activate a set of sites and observe its least
settled superset. An independent check enumerates legal readings from the
hidden transitions and intersects those containing the seed.

| Evidence | Proven impossible | Proven settled | Undetermined |
| --- | ---: | ---: | ---: |
| Four settled responses with seeds removed | 0 | 1,138 | 2,958 |
| The same responses paired with their singleton seeds | 2,512 | 1,138 | 446 |
| Engine chooses probes from scratch | 2,512 | 1,584 | 0 |

All 1,288 false positives of the linear decoder are among the 2,512
exclusions. The 446 open readings really are settled in these systems,
but the singleton evidence also fits systems with additional joint
requirements. After just the first two probes, six systems already have
two unseen two-site readings for which the engine proves opposite verdicts.
The [API example](../docs/reference.md#learning-from-probes) shows how.

For an observed pair A → B, every settled superset of A must include B,
and B itself must be settled. Repeatedly applying those implications
gives the least compatible closure L. Intersecting observed settled
supersets gives the greatest U, taking the full set when there are none.
Both constructions reproduce every consistent pair. This makes the
bounds attainable, including when they disagree. The engine asks for an
X with L(X) = X and U(X) larger. If none exists, U fixes every L(X),
so L(X) ⊆ U(X) ⊆ U(L(X)) = L(X) everywhere.

Starting fresh, the engine needed 4–12 probes per system. It asked for
2,003 responses and inferred the other 2,093. All 4,096 matched the
control. Searching large sets first took 2,077 probes. Trying the empty
set early raised that to 2,113. Testing nonempty lower endpoints reduced
it to 2,000. Discarding redundant premises changed the search order and
cost three extra probes. The retained version also finishes both 64-site
controls within 128 probes each. No optimality claim follows.

On one release run, the median time per prepared batch of 4,096 readings
was 3.11 ms for the decoder with supplied tables and 39.8 µs for learned
bounds after singleton probes. Both identified the same exclusions.
These are seven warmed samples, excluding training, probe selection and
I/O. The decoder also maintains a rational projection and caches conflicts.
The narrower binary operation assumes an extensive, monotone, idempotent
response on up to 64 sites. Passive observations alone cannot exclude a
reading because the identity operator fits all of them.

## When does a history become a set?

Run `nietslov run histories`. The [engine](../src/history.rs) receives a
finite transition table, its starting state and the output at each state.
It receives no candidate sets or settled responses. Two histories have
the same consequences if every common continuation gives equal outputs.
The empty continuation counts. Starting with equal output labels, the
engine splits classes whenever an action enters different classes.
When splitting stops, induction on continuation length proves equivalence.

An action a can be recorded by presence alone exactly when, in every
reachable class, aa has the same effect as a and ab has the same effect
as ba for every b. These tests are necessary because each pair would
have the same record. They suffice because a can then move to the end
of any word and duplicate occurrences can collapse. A failure supplies
a prefix reaching the class, the two alternatives and a continuation
that exposes their difference.

Fix the ordered remainder of a history and let S be its set of movable
actions. Let C(S) contain every movable action that leaves the resulting
class unchanged. Each member of S can move to the end and repeat silently,
so S ⊆ C(S). Every silent action stays silent after further actions because
it commutes with them. Thus C is monotone. Appending all silent actions
preserves the class, so C(C(S)) = C(S). **Closure follows from which
distinctions the machine can still express.** The conclusion concerns
final and future outputs. It does not reconstruct the past trace.

The [experiment](histories.rs) checks every labeled three-state table
with two actions, a fixed starting state and one output bit. For each
action a separate control defers that action to the end and uses
`finite::distinguish` to compare every possible word. All classifications
agreed and every negative witness replayed.

| Actions retained as a set | All machines | Machines with varying output |
| --- | ---: | ---: |
| Neither | 2,712 | 2,712 |
| One | 296 | 296 |
| Both | 2,824 | 448 |

### Can a single bit reveal a whole closure?

A positive control hides the 256 successor systems from `exploration`.
A contact records a site and updates an internal phase that depends on
order and repetition. The only output is the parity of the number of
legal readings containing all contacted sites. Order independence of
the output is built into this control. The unrestricted test above
checks whether the engine rejects that shortcut where it fails.

If an extra site is forced, every surviving reading contains it. Otherwise
choose an inclusion-maximal surviving reading missing that site. Contact
all sites of this reading. Now exactly one surviving reading lacks the
extra site, so adding it flips parity. This argument works for the family
of fixed sets of **any finite closure**. The tests exercise all 61 closures
on three sites. The construction is an existence result and can require
exponentially many states.

All 4,096 inferred sets matched independent graph reachability. Using
only immediate equality of the output would have falsely declared 2,112
individual actions redundant. In one installed release run, classifying
all four actions on the 256 machines took a median 3.31 ms with shared
classes and 30.65 ms with separate comparisons across seven warm samples.
The measurement excludes construction of the control machines and I/O.

## When does unbounded arithmetic have a finite description?

Run `nietslov run arithmetic`. Given integer updates x → ax + b and
observations x < t, the [engine](../src/affine.rs) works backwards. For
a positive a and t > b, the observation after that update is equivalent
to x < ⌈(t − b)/a⌉. Otherwise the observation is constant. Every new
boundary is at most its parent, so only finitely many can arise on the
nonnegative integers.

Once no new boundaries appear, each update sends an entire interval to
a single interval. Each boundary comes from a test after some finite word.
Consequently any two intervals can be distinguished, and keeping only
the reachable intervals gives the smallest machine for these observations.

The [experiment](affine.rs) independently runs a register that stores
every value below 64 and one state for all larger values. The chosen
updates keep that last region intact or reset to a digit. Machine
comparison checks all continuations from each seed and finds a separating
word for every pair of discovered states.

| Update with digit b | Seeds | Tests x below | Reachable register states | Discovered states |
| --- | --- | --- | ---: | ---: |
| b | 0 | 1, 64 | 2 | 2 |
| x + b | 0 | 1, 64 | 65 | 65 |
| 2x + b | 0 | 1, 64 | 65 | 8 |
| 3x + b | 0 | 1, 64 | 17 | 6 |
| 3x + b | 0 | 1 | 17 | 2 |
| 3x + b | 0 | 1, 32, 64 | 17 | 9 |
| 3x + b | 0, 2 | 1, 64 | 29 | 9 |
| 3x + b with b in {0, 1, 2} | 0 | 1, 64 | 65 | 9 |

Digits are binary except in the final row. For tripling from zero the
first 1 takes the machine out of zero. After three more digits it lies
between 27 and 40. The next digit takes it to at least 81. These six
states preserve every future test. They lose the exact integer and its
history. Passing this six-state machine to `history` shows that neither
digit can be reduced to presence alone.

In an installed release run, building the tripling machine took 2.20 µs
at 64 and 3.26 µs at 4,096. Running `History` on a prebuilt register took
10.66 µs and 222.71 µs respectively. Medians use seven warmed samples.
The forward path also classifies actions. Both methods agree on class
counts and future outputs. Counting shows that compression can disappear.
The number of boundaries can grow linearly with the largest threshold.

## When is a list of roots complete?

Run `nietslov run complete-roots --output roots` with Lean 4.37.1 on PATH.
The [study](complete_roots.rs) passes ten questions to the public engine.
The previous release answered none. The engine solves four equations
and factors three polynomials, one of them in two unknowns. Lean checks
all seven, including signs, scale and repeated roots. A separate control
generates 91 expanded quadratics and checks the exact answers against the
roots used to generate them.

On (x − 13)(x² + 2) = 0 the index finds 13. After exact division the
residual degree is two. The solver withholds the list. The other two
misses are the zero polynomial and an equation with irrational roots.
The study below solves the latter. `Factor` no longer searches for roots:
it splits u² − v², which the search for roots refused, and needs 5 and 3
units instead of 20 for the two polynomials in one unknown. Inspect `roots/result.json` or run
`(cd roots && lean Proof2.lean)` to check the repeated root case separately.

The median release time per ten requests through `agent --jsonl` rose
from 207 µs to 833 µs in seven samples of 100 batches. These times include
the process and serialization, excluding Lean. The former engine only
reported unknowns. The new search took 665 µs per batch inside Rust.

## Which changes of coordinates preserve every solution?

Run `nietslov run inverse-images --output inverse` with Lean 4.37.1 on PATH.
The [experiment](inverse_images.rs) asks 20 questions, including eight
controls that must remain unanswered. It checks every answer natively
and in Lean. Run `nietslov verify --verifier lean - < inverse/certificate0.json`
to verify the first independently. For an equation the experiment records
the expected real solutions in order, written with square roots.

The first request gives only a polynomial definition and a composition.
The solver finds the four solutions 0, −4 and −2 ± √10.
An independent control generates 63 expanded quartics from seven centers
and nine pairs of squared distances. It submits only coefficients and
checks all four solutions.
The other cases test positive denominators, constrained real witnesses,
matrix powers and rejection of missing or conflicting domains.

## Can the solver prove a bound and construct a point attaining it?

Run `nietslov run attained-optima --output optima` with Lean 4.37.1
on PATH. The [study](attained_optima.rs) uses 17 independent inputs.
It checks each answer against an exact control and verifies its
certificate natively and in Lean. Replay a proof with
`nietslov verify --verifier lean - < optima/certificate0.json`.
The timing covers discovery alone.

The first build with these methods answered nine, among them a simplex bound,
a quadratic minimum, a weighted product, a polynomial chain, a conic, a
product matrix and an ordered draw. It missed the cyclic game with five
strategies. Its value is 3 by uniform mixing and averaging the constraints,
which the solver now proves. The seven unresolved controls include an open
endpoint, an indefinite objective, inconsistent equations and a pole outside
a filter.
An unresolved case makes no assertion about feasibility.

## Which reductions preserve the observation and its domain?

Run `nietslov run certified-reductions --output reductions` with Lean
4.37.1 on PATH. Replay an exported proof with
`nietslov verify --verifier lean - < reductions/certificate0.json`.
The [experiment](certified_reductions.rs) asks 24 independent questions
through the public solver. It compares exact results and checks every
answer natively and in Lean. The study tests power sums with repeated
roots, signed quadratic forms, interpolation, rational systems, symmetric
extrema, ellipsoid sections, radical sets, integer counts, a sum of
fractions and matrix traces.
On the first 20 questions, `c2ceb5a` answered two and the following
release answered eleven. Now it is twelve, because `Solve` also leaves out
the factors that have no real root. Eight controls remain unresolved,
including a pole, a sign ambiguity, an impossible sign condition and an
unbounded integer axis. An unanswered
control makes no claim about whether its solution set is empty.
The reported time covers discovery only.

The last four questions test cancellation before substitution. They add
three complete images and one ambiguous value request, for 15 answers
in 24 cases. For the first added case put Q = 2x² + 3y² + 5z². The
equations Q = 130, 2Q + x − y = 260 and 3Q + x − z = 394 force
x = y = z + 4. Substituting x = t + 2 leaves 10t² = 90, so the two
values of xy + z are −4 and 26. The other images have a mixed quadratic
and a repeated cubic root respectively. The final request asks for a
unique value despite the two branches. The solver must abstain.

On 0.2.5 these four controls also gave three answers. Work fell from
15,525 to 3,654 units in total. The median for all four via the release
agent fell from 15.57 to 2.76 ms of CPU time on arm64, excluding Lean
(seven alternating samples of ten batches after warm-up).

The proof exporter clears a common denominator from both sides of the
projection identity before Lean checks the polynomial. This changes
only the proof text. The rational certificate is still independently
replayable. If the common denominator exceeds 1,024 bits, the exporter
keeps the original rational form.

## Which exact observations survive a change of representation?

Run `nietslov run exact-observations --output exact` with Lean 4.37.1
on PATH. [The study](exact_observations.rs) supplies 21 requests through
the public solver. It checks every answer natively and with Lean, then
exports each certificate and proof. For example, run
`nietslov verify --verifier lean - < exact/certificate0.json` to replay
the reciprocal sum. The prior build answered two requests. The new
build answers twelve, including two extrema, two sets of roots, a
subset count and the seventh power trace of an unknown matrix.

Nine controls remain unanswered, including a removable pole, an
unattained infimum, a negative discriminant and inconsistent matrix
layouts. A separate control generates 40 power traces from four
diagonal matrices, gives only the three invariants to the engine and
checks the results against direct sums of powers. These generated
checks use native verification and twice the default budget. With three
equal eigenvalues the third and the fourth power need up to 24,545 units
of work. Timing in `result.json` covers discovery on the 21 requests and
excludes verification.

## When does the domain determine the answer?

Run `nietslov run finite-goals --output integer-goals` with Lean 4.37.1
on PATH. The [study](finite_goals.rs) starts with r + s = 1. Over
nonnegative integers the engine infers both upper bounds, finds two
assignments and verifies that both yield r·s = 0. Changing the sum to
three leaves that product undetermined. Removing the domain also loses
the conclusion.

An assignment satisfies a finite list of equalities precisely when the
negative sum of squared residuals is nonnegative. This lets the solver
reuse its existing counted decision graph. Two additional counts compare
a separable form and a coupled form with full enumeration. Lean checks
both by quadratic sections. Eleven of fifteen requests receive certificates
checked by Lean. The four misses distinguish a missing
field conclusion, a varying quantity, a missing bound and inconsistent
premises. Run `(cd integer-goals && lean Proof1.lean)` to check the
first integer result separately.

The last three controls have 4, 30 and 0 solutions. They test chained
equalities, two independent components and a forced coordinate outside
the box. Lean proves that restricting each forced coordinate to its
only possible value preserves the entire list of satisfying assignments.
The original predicate still checks every retained candidate.
On an arm64 release build the three count requests took 8.45 ms per
batch against 8.61 ms on 0.2.5. The three proof exports rose from
8.48 to 8.51 ms. Both comparisons use seven alternating CPU samples,
ten batches per sample after warm-up, and exclude Lean. The benefit is
in Lean, where the three boxes now need at most 17, 121 and 13 complete
assignments checked instead of 83,521, 161,051 and 28,561.

For 5h + 7k = b, compare direct enumeration, a manually specified index
and the new search. The two index paths agree with enumeration. The
local release medians include construction of the index and exclude Lean.

| b | Points | Supplied test and bounds | Automatic |
|---:|---:|---:|---:|
| 14 | 1 | 18.5 µs | 27.8 µs |
| 70 | 3 | 114.1 µs | 124.4 µs |
| 350 | 11 | 331.8 µs | 341.1 µs |

The extra work pays for parsing and deriving the test and bounds.

## Can a finite distribution retain the operands of an exact expression?

Run `nietslov run finite-expressions --output expressions` with
Lean 4.37.1 on PATH. Replay an answer with
`nietslov verify --verifier lean - < expressions/certificate1.json`.

Choose x and y independently from 0 through 3. Given that their sum
leaves remainder one modulo three, what is the expected maximum?
The [study](finite_expressions.rs) supplies the condition and target.
Of 16 pairs, five survive. Their maxima sum to ten. The answer is
**2**. The engine can also group differences before taking their
absolute value. Lean enumerates original positions independently.

Two further controls test early filtering of total congruences in a
32,768-point product and rejection of a partial modulus operand.

The original release answered 12 of 18 controls, up from two on
4e0e8a1. The existing answers are unchanged. All 12 pass native replay
and Lean. Six controls exercise invalid domains, empty conditioning and
nonconstant targets. Another 140 generated cases check sums against
direct enumeration. The 18-request release batch took 329 µs before
and 560 µs after, including ten new solves. Seven previously supported
finite requests returned identical responses in 421 and 284 µs.
Measurements use medians of seven alternating samples of 100 batches
after warmup and exclude Lean. Concurrent work can affect these times.

## Can irrational inputs attain a rational observation?

Run `nietslov run quadratic-witnesses --output witnesses-real` with
Lean 4.37.1 on PATH. Replay an answer using
`nietslov verify --verifier lean - < witnesses-real/certificate1.json`.

The [study](quadratic_witnesses.rs) asks whether an observation forced by
the equations is actually attained. Given a + b = 7 and ab = 11, the
only possible fourth-power sum is 487. The engine intersects the line
with the product constraint and constructs an exact pair using √5.
Lean checks existence in an ordered field with square roots of
nonnegative elements and checks that every feasible pair yields 487.
Changing the domain can invalidate existence. The study also checks
90 generated conjugate pairs against direct even-power identities.

The installed release answered ten of 16 controls, up from two on
09163b2. The two existing answers were unchanged. All ten passed
native and Lean verification. Six remain unanswered, including missing
real solutions, inconsistent constraints, an integer restriction, an
unrestricted field and a varying observation. The batch increased from
1,645 to 2,354 µs including eight new answers. Six unchanged controls
gave identical responses in 454 and 368 µs. Local medians use seven
alternating samples of 100 batches after warmup and exclude Lean.

## Can a product determine a finite integer domain?

Run `nietslov run product-bounds --output products` with Lean 4.37.1
on PATH. Replay `nietslov verify --verifier lean - < products/certificate1.json`.
The [study](product_bounds.rs) supplies only equations and the domain of
nonnegative integers. The engine can bound both coordinates by forming
a nonzero product of two shifted factors. It passes those bounds to the
existing integer index. Lean checks the factorization, containment of
all solutions and the count by independent enumeration.

At f18a1b5 the engine answered two of 17 fixed requests. Product bounds
raised this to 12. Version 0.2.5 proves an additional empty count because
(u + 1)(v + 1) cannot vanish for nonnegative integers. All 13 certificates
pass native replay and Lean. The later
[integer search](#can-ordinary-questions-be-settled-without-a-special-method)
also counts x² + xy = 11, with native replay only. Three requests remain
open, including uv = 0 with a free axis. The study also checks 150
generated cases against independent enumeration of signed divisors. Both
signs matter because nonnegative coordinates can yield negative shifted
factors.

The release agent took 464 µs before and 2,272 µs after per 17 requests,
including ten new index constructions. Six unchanged controls gave
identical responses in 365 and 345 µs respectively. Medians use seven
alternating samples of 100 batches after warmup and exclude Lean.

## How much of a periodic domain must be examined?

Run `nietslov run periodic-observations --output periods` with Lean
4.37.1 on PATH. Replay the first certificate using
`nietslov verify --verifier lean - < periods/certificate0.json`.

Between 12 and 1,000,000,011 inclusive, how many integers have exactly
one of two properties, a remainder of 1 modulo 13 or divisibility by 15?
The [study](periodic_observations.rs) supplies the interval and predicates.
Nietslov finds a period of 195. Each block contains 26 matches, and the
last 25 positions add four. The result is **133,333,334**. Lean proves
the period and the count over the original interval. The study also
compares 216 generated polynomial filters with direct enumeration.

Across the 16 fixed requests, the preceding release (0bf4eb3) answered
two and this version answers eleven. The two old answers agree. All
eleven certificates pass native replay and Lean. The other five requests
cover incompatible constraints, a zero modulus, an unsupported exclusion
and two missing upper bounds. The installed release agent took 179 µs
before and 247 µs after per 16 requests, including the nine new solves.
Six unchanged requests returned identical responses in 376 and 374 µs.
These local medians use seven alternating samples of 100 batches after
warmup and exclude Lean.

A `Space` is now cut into pieces that repeat themselves, so it can also ask for
[much more](../docs/reference.md#long-ranges) than remainders of the unknown. The
study asks 64 such questions about ranges of up to 22,339 integers. Their
conditions change inside the range, always hold, or use `floor`, `gcd`, `abs`
or `max`. They ask for counts, sums of polynomials and best values. A plain
loop over every integer gives the same answers. The preceding engine (4c90d09)
answered four of the 64 and refused the rest, two of them only because of a
condition that always holds.

## Which bounds on the observation can be attained?

Run `nietslov run observation-bounds --output bounds` with Lean 4.37.1
on PATH. The [study](observation_bounds.rs) supplies the original equations,
inequalities and objective to the public engine. Replay a proof using
`nietslov verify --verifier lean - < bounds/certificate5.json`.

The solver projects inequalities onto the requested quantity. In one
case (x + y)² = 49, x ≥ −4 and y > −3. The last two conditions rule out
−7 together. Relaxing the last condition to y ≥ −3 leaves both signs
possible. In another case the solver constructs the identity

```text
3a² + 3b² + 1 − 205 = 3(a + b + 10)(a + b − 10) + 6(16 − ab)
```

when a + b = 10 and ab ≤ 16. The witness (8, 2) attains 205.
For the related minimum of a² + b² with ab ≤ 40, the projected bound
is loose. Version 0.2.5 uses (a − b)² ≥ 0 and a + b = 10 to prove
the minimum 50, attained at (5, 5).

On the same 22 requests the preceding release at `b45ab42` answered two.
The original study preserved both and added twelve. From 0.2.3, the
integer bound `x<=5/2` also gives the attained maximum 2. With the new
quadratic minimum, native and Lean checks cover all sixteen answers.
Six controls stay open,
including a strict real endpoint and an unbounded objective. A second check varies the slopes and sizes of triangles with
integral vertices. All 150 optima agree with independent enumeration of
the integer lattice, including constant objectives and optimal edges.

On this machine the median release time per batch of 22 requests through
`agent --jsonl` rose from 1.032 to 2.106 ms. The previous binary rejected
the new extrema at input. A control batch of six unchanged requests gave
byte-identical replies in 0.331 and 0.332 ms respectively. Timings use
seven alternating samples of 100 batches after warmup and exclude Lean.
The installed study also measures search without serialization.

## Can a forced observation be attained inside the allowed region?

Run `nietslov run affine-witnesses --output witnesses` with Lean
4.37.1 on PATH. The [study](affine_witnesses.rs) gives the engine
the equations, restrictions and requested observation. It checks all
returned certificates natively and verifies the fixed answers in Lean.
Replay one with `nietslov verify --verifier lean - < witnesses/certificate0.json`.

On the same 16 requests the preceding release at `63009df` answered
one. Reusing the affine basis to find a permitted example preserves that
answer and adds nine. All six controls remain open. They include a varying
observation and regions with no admissible point.

The independent control varies the three lower bounds on a plane with
a fixed coordinate sum. If their sum equals the plane's constant, the
only possible point lies on all three boundaries. Making even one bound
strict excludes that point. Of 96 generated cases, 36 have an answer and
60 do not. The study checks all 96 and measures search separately from
verification.

## Can several possible values force one answer?

Run `nietslov run composed-observations --output composed` with Lean
4.37.1 on PATH. The [study](composed_observations.rs) compares
`goal::discover_direct` and `goal::discover` on twelve requests under
the same work limit. Direct search answers one. Composition preserves
it and answers seven more. Both leave four open for ambiguity, an
undefined root, an inconsistent system and an unbounded operand.

In the fifth request, three sums A, B and C have possible values ±3,
±7 and ±9. The original equations also require AB = 21 and BC = 63.
Two of eight sign choices survive. Both give A³C³ = 19,683. The
certificate records the three projections. Replay checks every choice
and an assignment satisfying the original equations. Check the full
conclusion with either verifier.

```sh
nietslov verify --verifier native - < composed/certificate4.json
nietslov verify --verifier lean - < composed/certificate4.json
```

All eight certificates pass native and Lean verification. A separate
control enumerates signed pairs for 33 systems and checks three
observations per system. All 99 native results match. In seven local
release samples the median search time for the twelve requests fell
from 16.98 ms to 12.04 ms. The timing excludes proof verification and
the generated controls. An individual request can cost more when the
direct search fails and additional projections are attempted.

## Can the possible answers be finite when the state is not?

Run `nietslov run observable-images --output images` with Lean 4.37.1
on PATH. [The study](observable_images.rs) supplies only requests. It
asks for a single forced value in 16 nonlinear systems, then for every
attainable value in 16 more. Eight further requests test ambiguity,
inconsistency, unresolved factors, missing witnesses and undefined operations.

For an observation q the engine appends t − q to the original residuals.
It reduces leading terms in lexicographic order, eliminating the old
coordinates first. When two leading monomials share a factor, it constructs
multiples whose leading terms cancel. Every row tracks its representation
in the input rows. A polynomial in t alone bounds the possible answers.
The first such bound can be too wide. Discovery continues if a candidate
root lacks a witness. Only a complete factorization and an original
assignment per distinct root establish the exact image.

At 10d9d819 none of the 40 requests returned a result. The first 16
already used the published determination language. The next 16 introduce
a new request. The updated engine answers all 32 with native and Lean
checks. The eight controls returned unknown at first. Later versions
answer two of them, which Lean checks as well. If xy = 12, x takes every
value but zero. If x² = 4, 1/x is ±1/2. Check a single stored proof with
`nietslov verify --verifier lean - < images/certificate16.json`.

A separate population mixes the sum and product of two hidden numbers
by an invertible linear change. The two possible orderings have the
same fifth power sum but may have different signed differences. The
engine recovered all 64 forced values and all 64 sets of differences.
It also recovered 64 sets of products over infinite families and
withheld 64 varying differences. These 256 controls use exact independent
formulas and native certificate replay. They are separate from the 40
requests and external measurements.

Across seven alternating release samples of 100 batches with the installed
agent, the median time per 40 requests rose from 2.67 to 17.33 ms. The
40 preceding matrix requests had byte-identical responses with medians
of 1.63 and 1.45 ms. These timings include startup and exclude Lean.

## Which matrix observations share a representation?

Run `nietslov run matrix-observations --output matrices` with Lean
4.37.1 on PATH. The [study](matrix_observations.rs) asks for different
conclusions from exact matrix data. Rank uses the independent rows of
the shared factorization. Inversion asks for all identity rows in those
coordinates. A dependent row supplies a left kernel vector when the
matrix is singular. Factoring the columns gives the nullspace. Run
`(cd matrices && lean Proof8.lean)` to check a complete parametrization.

For unknown entries, the determinant and trace become expressions
in the original variables. The same determinant expansion on tI − A
gives a characteristic polynomial. Eigenvalue discovery must account
for its entire degree, including repeated factors.

The previous release answered none of 40 independent requests. This
version answered 29, all checked by Lean. The other eleven include
invalid shapes, undefined entries, a specified field or method and
incomplete factorizations. For every two-by-two matrix with entries in
{−1, 0, 1}, independent formulas check determinant, rank, nullity and
the inverse or singularity decision. All 324 controls agreed.

Over seven alternating samples of 100 batches, the median time per
40 requests through the installed release `agent --jsonl` interface
rose from 417 to 1,541 µs. On the preceding 30 calculus requests the
median moved from 554 to 551 µs with byte-identical responses. These
measurements exclude Lean.

## Can one polynomial representation prove slopes and integrals?

Run `nietslov run polynomial-calculus --output calculus` with Lean
4.37.1 on PATH. The [study](polynomial_calculus.rs) uses the same
polynomial coordinates as the finite sum experiment. Dropping the
constant and scaling coordinate k by k gives a diagonal map. Inverting
it recovers every coefficient except the constant. Definite integrals
cancel that free coordinate.

For a direct external check, run `(cd calculus && lean Proof14.lean)`.
The [Lean library](../lean/Calculus.lean) builds a bounded quadratic
remainder by induction on Horner form. It proves the difference
quotient limit and bounds the error of a sum over arbitrary tagged
subintervals. Each exported file includes the library and a proof
that the original expression agrees with the discovered model.

The previous release answered none of 30 independent requests. The
new version answered 22, each checked natively and by Lean. The
remaining eight include mismatched variables, an undefined function,
ambiguous scope, a singular integral and a degree above the limit.
Independent controls apply the chain rule and a change of variable
directly to powers of affine functions. All 120 slopes and 120 definite
integrals agreed with those controls.

Across seven alternating samples of 100 batches, the median time per
30 requests through the installed release `agent --jsonl` interface
rose from 241 to 559 µs. On the preceding `question-roles` requests it
rose from 946 to 957 µs. All responses on that batch were byte-identical.
These measurements exclude Lean. The shared degree check now reports
`polynomial degree or coefficient limit` for the degree-17 sum. It still
withholds the answer.

## Can an exact value feed different representations?

Run `nietslov run exact-scalars --output scalars` with Lean 4.37.1 on
PATH. The [study](exact_scalars.rs) embeds closed operations in equations,
observations, integer counts, polynomial identities and finite sums. Run
`(cd scalars && lean Proof0.lean)` to check the binomial coefficient
and the forced observation together.

Independent controls count subsets by size for sets of 0 through 10
elements, including one impossible size per set. They also construct
121 squares of nonnegative rationals and 11 integers strictly between
consecutive squares. All 209 controls agreed. No control values enter
discovery.

On 30 separate requests the previous version answered none. This
version answered 22, all checked by Lean. The other eight include a
zero modulus, unsupported roots, a double factorial and an additional
rounding requirement. The local release median per batch through
`agent --jsonl` rose from 352 to 962 µs over seven alternating samples
of 100 batches, excluding Lean. The later composition experiment also
settles `Determine sqrt(x) given x=4`, bringing this set to 23 answers.

## Which statistics survive an unknown translation?

Run `nietslov run finite-observations --output readings` with Lean
4.37.1 on PATH. The [study](finite_observations.rs) supplies lists and
constraints through the same public request as any polynomial.
The solver represents variance using the sum and sum of squares. Lean
instead uses deviations from the mean. Run
`(cd readings && lean Proof3.lean)` to check the free-translation case.

For each of 81 pairs of differences a and b, the study asks for three
observations of r, s and t subject to r − s = a and s − t = b.
An independent control uses the sum of squared pairwise differences
a² + b² + (a+b)². Dividing by 9 gives population variance and by 6
gives sample variance. The engine found both values in every case and
declined all 81 means. These controls supply no input to discovery.

On 30 separate requests the previous version returned no answers.
The new version answered 22, all checked by Lean. The eight abstentions
include ambiguous or missing conventions, inconsistent dimensions,
unsupported domains and insufficient constraints. The median time per
batch through the installed `agent --jsonl` interface rose from 344 to
1,141 µs across seven samples of 100 batches, excluding Lean.

## Can an identity reveal the solution space?

Run `nietslov run polynomial-operators --output operators` with Lean
4.37.1 on PATH. Replay the first proof with
`(cd operators && lean Proof0.lean)`. The [study](polynomial_operators.rs)
gives the identity, point constraints and requested observation. The
[solver](../docs/reference.md#unknown-polynomial-functions) infers the degree
bound from the first nonzero operator weight. It factors the identity
and constraint rows together with coordinate rows. Extra independent
coordinates can vary freely. An answer must be independent of all of them.

Seven of twelve cases return a value. Lean verifies all seven, including two
observations that stay fixed across infinitely many solutions. A tenth derivative tests a 15-coordinate witness with only six
visible coordinates. Lowering the derivative of the observation makes it
undetermined. The five abstentions cover a varying observation, inconsistent data, a vanishing
operator and a representation exceeding the coordinate limit. Direct
evaluation agrees on 90 independently generated polynomial identities.

For f(x+2) − f(x) + f′(x) = 9x² + 2 with f(0) = 1, the solver finds
f(4) = 107/3. A separate control provides the cubic coefficient equations
to `Solve` and obtains the same value. Local release medians over seven
samples of 25 calls were 36.7 µs for discovery from structured terms and
67.1 µs for parsing and solving those supplied equations. These measure
different inputs and exclude verification.

Through `agent --jsonl`, revision 427b5ff rejected all ten structured
requests in 96 µs per batch. Discovery and serialization took 349 µs.
Four existing requests covering the assisted control, summation,
differentiation and a constrained observation gave byte-identical results
in 186 and 188 µs respectively. Medians use seven alternating samples
of 100 batches per binary after warmup.

## Which sums have a uniform formula?

Run `nietslov run polynomial-sums --output sums` with Lean 4.37.1 on PATH.
The [study](polynomial_sums.rs) supplies the summand and interval. A
degree d polynomial can be represented in the basis of differences
xᵏ − (x − 1)ᵏ for k from 1 to d+1. Nietslov factors these rows and
expresses the summand in their coordinates. The constant term follows
from the empty prefix. Run `(cd sums && lean Proof0.lean)` to check a
symbolic result independently.

Ten of fifteen requests receive certificates, up from zero. Lean verifies
all ten. The five unresolved cases cover a rational function, an unbound
variable, an index reused as a bound, excessive degree and ambiguous
scope. Direct addition agrees on 196 generated examples. In seven
samples of 100 batches, median time for the fifteen requests through
`agent --jsonl` went from 93 to 362 µs, excluding Lean.

For the sum of 3j² − 5j + 7 starting at 4, the direct control uses
machine integers within range. Discovery includes parsing, exact
factorization and evaluation of the resulting polynomial. Local
release medians exclude serialization and verification.

| Upper endpoint | Direct addition | Discovery |
|---:|---:|---:|
| 10 | 0.033 µs | 17.9 µs |
| 1,000 | 1.36 µs | 18.6 µs |
| 1,000,000 | 1,301 µs | 20.0 µs |

## Which observations survive a change of coordinates?

Run `nietslov run observables --output observations` with Lean 4.37.1 on
PATH. The [study](observables.rs) asks 15 questions. The previous release
answered none. The new one answers ten, all independently verified in
Lean. It declines a varying observation, inconsistent premises, a free
variable in a definition, an undefined argument and an unparsed request
for an explanation. Run `(cd observations && lean Proof6.lean)` to check
the case with one free parameter.

For 264 generated controls the equation is 3x + 3my = 3t. As y varies,
(x + my)ᵏ stays at tᵏ, while (x + (m+1)y)ᵏ varies. The solver receives
only the equation and the observation. It identifies exactly the 132
constant cases. No sample of the solution set is used to prove constancy.

For 3u + 6v = 15, compare (u + 2v)ᵏ at degrees two through six. The
previous release settled two of five and used 24–151 work units per
question. Substitution settles all five with four units each. Median
release time per five requests fell from 535 to 302 µs. On the separate
15-question workload, time rose from 212 to 616 µs as ten answers
became available. Both measurements use seven samples of 100 batches
through `agent --jsonl`, including process startup and excluding Lean.

## Which quantity is determined?

Run `nietslov run goal-discovery --output goals` with Lean 4.37.1 on PATH.
The [study](goal_discovery.rs) supplies 16 independent requests. The
release before text goals rejected all 16 inputs. Nine are now settled
without multiplying equations, including two by substitution on an
affine line and one by the root index. Multiplication by single variables
settles one more and products of two variables settle another.
Lean verifies all eleven statements
independently. Run `(cd goals && lean Proof6.lean)`
to check the two-variable example without Nietslov.

For p·q = 63 and p²·q = 441, the two monomials initially behave like
independent quantities. Multiplying the first equation by p relates
them and forces p. A further product determines q. The solver checks
the point against both original equations. In another case the equations
force t = 3 and t² = 8. The linear representation is consistent, yet
the original equations have no solution.

The solver returns no value for inconsistent premises or a variable
difference when only a sum is known. It also leaves a product constraint,
division by a variable and a restricted integer domain unanswered.
These five cases remain in the evidence.

The control repeats each input with only enough work for its initial
representation, including the full cost of a root index where used.
Before root discovery, local release medians per batch were 159 µs for the
control and 348 µs for the full search, excluding Lean and I/O. Both
paths include parsing and preparation. The external evaluation set is
kept separate from this study.

## Can the solver discover a construction from the question alone?

Run `nietslov run constructions --output families` with Lean 4.37.1 on PATH.
The [experiment](constructions.rs) gives [the engine](../docs/reference.md#discovering-infinite-families)
each question independently. No examples, reduced equation, residue,
formula or recurrence enter the search.

| Question | Result |
| --- | --- |
| Infinitely many triples of cubes summing to 2 | A cubic polynomial family |
| Infinitely many positive starts with minimum cube counts 2, 3, 4, 4, 3, 2 | A growing recurrence |
| The same question with 1 prepended | Seven observed starts, infinitude unknown |

For the first question, the previous finite index and the new sampler each
find three ordered triples with bases in [−4,4]. Stopping after the 81 pair
probes yields no construction. Given room to continue, the solver recovers
the bases 1−6t³, −6t² and 1+6t³. The local release medians over seven
batches were 1.59 ms to build the finite index, 1.77 µs to sample the first
box and 26.2 ms to discover and check the family natively. Only the index
supports subsequent address queries. Lean verification runs outside the
measured loop.

For the six counts, the engine keeps positions 0 and 5, derives the
interior rows by adding unit cubes and infers the update
(x,y) ↦ (1+x+4y, x+5y) starting at (0,0). The first starts are 2, 56
and 1946. Modulo 9, shorter representations miss every required residue.

For the seven counts it independently chooses positions 0 and 6.
The final round reaches base radius 1536. It tests 112 ordered histories
for polynomials and 35 triples for recurrences. None yields a proof.
The search is bounded and leaves this question open.

`result.json` includes the rounds and timing samples. Each success writes
a portable certificate and a proof. Run `(cd families && lean Proof0.lean &&
lean Proof1.lean)` to check the two quantified claims without Nietslov.

## Which questions can the solver invent?

Run `nietslov run auxiliary-questions --output evidence` with Lean 4.37.1
on PATH. The [experiment](auxiliary_questions.rs) takes all 36 nonempty
windows of 1, 2, 3, 4, 4, 3, 2, 1 and asks the 32 distinct cube questions
independently. The default solver receives only the power, the requested
counts and the standard 8,000,000 work allowance. It has no access to the
surrounding sequence, other answers or control runs.

For example, ask for 4, 4. Both positions exceed the two-term sampler.
The solver finds a relation of the form a³ + b³ + 5 = c³ + d³. It moves
b³ to the right as (−b)³, then adds three units on the left and subtracts
one on the right. The results are consecutive and each has four terms.
The certificate proves growth and rules out shorter sums for the new pair.

| Search | Cubes / 32 | Squares / 340 | Fourth powers / 340 | Cube work | Cube median |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct, as in #21 | 13 | 17 | 7 | 14,017,528 | 116 ms |
| First feasible extension | 25 | 26 | 10 | 42,139,314 | 330 ms |
| Enumerate extra counts | 25 | 26 | 10 | 42,146,020 | 333 ms |
| Unit extensions only | 25 | 26 | 10 | 42,144,790 | 351 ms |
| Automatic, including signed moves | 29 | 26 | 10 | 14,241,124 | 115 ms |

These are local release medians over seven batches of all 32 questions,
excluding Lean and I/O. The time difference from direct search is small.
Separate CLI runs over all 32 requests peaked at 29 MiB for the previous
binary and 33 MiB for the new one. Each proposal, child search and
projection shares the original allowance.

Of the 16 additional claims, 12 use the same source question
`[2,3,4,4,3,2]`. The other four use `[2,3]`, `[2,3,4]` twice and
`[4,3,2]`. The first two of these shorter questions share the same
polynomial bases 1 ± 3x. Counting source questions separately still
overstates the number of independent constructions. The two length-seven
windows and the full length-eight window return `unknown`.

The even-power controls cover every list of one through four counts in
1–4, including existing examples. The solver was fixed before that sweep.
Unit extensions suffice for all 12 additional successes there. Total work
grew from 9.32 to 9.49 million for squares and from 85.22 to 154.20 million
for fourth powers. Stopping at the first feasible extension took 147.45
million for fourth powers. These controls give no evidence that the extra
trials improve coverage on even powers. The signed move has only been
tested on the original cube questions.

`result.json` records each strategy's [success, work] pair in `strategies`
order, plus the default search's auxiliary questions and certificates.
All successes are checked natively. Lean checks the 65 default successes
against their original claims. Each has a numbered certificate and proof.
Run `(cd evidence && lean Proof0.lean)` to check the first independently.

## Can Lean independently prove the result for 1/4?

Run `nietslov run quarter --output quarter` with Lean 4.37.1 on PATH.
The [experiment](quarter.rs) compares the original exclusion proof with a
fresh [portable certificate](../docs/reference.md#portable-certificates) after a
JSON round trip. Both start at zero and allow x → x/3 or x → (x+2)/3.

The reachable values stay in [0, 1]. Within this interval the only
predecessor of 1/4 is 3/4 and the only predecessor of 3/4 is 1/4.
Neither is the seed. A first visit to either would require an earlier
visit to the other. Yet the second action followed by the first gives
(x+2)/9. Each repetition divides the distance to 1/4 by nine.

The [Lean theorem](../lean/Limit.lean) proves both conclusions for any
accepted witness. Lean and the native checker accepted the discovered
certificate. Both rejected it after removing 3/4 and, separately, after
reversing the cycle. The first change breaks exclusion, the second
breaks convergence to the stated target.

The output includes `certificate.json`, `Proof.lean`, `lean-toolchain` and
`result.json`. Run `(cd quarter && lean Proof.lean)` to check the theorem
without Nietslov. The report times discovery and certification on a
prepared system over seven batches of 100 searches each. On one arm64
release run, median times were 6.11 µs and 6.18 µs per search. A separate
Lean check took 1.46 s including process startup. Timing does not affect
the verdict.

## When can an event be excluded forever?

Run `nietslov run absence`. Start at zero and allow x → x/3 or
x → (x+2)/3 in any order. The [engine](../src/exclusion.rs) asks which
values could precede the target. It follows every possible last action
backwards, discharging predecessors outside a derived invariant interval
or lattice. A seed or a matching constant action gives a concrete word.
Otherwise a closed list of predecessors excludes its own first occurrence.
A first occurrence would have to follow an earlier one.

For a point q with predecessor p under x → ax + b, distances obey
|ax + b − q| = |a| |x − p|. Starting from the seed and boundary distances,
the engine reduces bounds until every inequality holds or it finds a
cycle whose product of absolute slopes is below one. The cycle supplies
a sequence approaching the target. Replaying a proof needs only the local
inequalities or exclusions and the indicated word.

The [control](absence.rs) removes middle thirds six times. On the grid
i/729 the surviving intervals have width one grid unit. Their 64 left
endpoints are finite words. Their 64 right endpoints require infinitely
many trailing twos. The other 602 points lie in gaps. Each result must
pass verification and each lower bound must fit the independently measured
gap. The first possible hit of 2/3¹⁰²⁴ takes 1,024 actions. A budget of
32 must leave that question open.

With x → 2x/3 or (2x+1)/3, the two images cover [0,1]. Every point
admits arbitrarily long inverse paths, so the forward orbit from zero
comes arbitrarily close. Every finite denominator divides a power of
three. The engine excludes 1/2 by finding the forbidden factor two.
Changing the slopes to 3/4 and the offsets to 0 and 1/4 invalidates
that proof. The two predecessors of 1/2 are now 1/3 and 2/3.
Both require the forbidden factor three. Adding a reset to 1/6 to the
first system instead admits both primes. At 64 backward points the
search for 1/2 returns `unknown`.

The timing comparison uses the common integer domain, starting at zero
with 3x and 3x+2. For each integer t from 0 to 729, the existing `affine`
engine tests equality using the two cuts t and t+1. Both paths must agree
with the ternary digits of t before timing. Each sample measures one batch
of 730 queries, excluding setup and verification.

### Discovering impossible events without naming them

The same `absence` experiment gives `System::exclusions` just the seed
zero, 3x and 3x+1, and a budget of 4,096 residue states. The engine
reduces the updates at successive moduli and closes each finite graph
from the seeds. It retains exclusions modulo 3, 9, 27 and 81. A proof
lists the reached residues in discovery order and their complement.
The verifier checks that each reached entry follows from a seed or
earlier entry, and that every successor stays in the list.

As an independent control, reduction modulo 81 retains four ternary
digits. Each digit can be zero or one, so exactly 16 remainders occur.
The experiment compares all 81 results with direct digit inspection and
with the preceding point search on 0 through 80. The timing compares
one complete discovery with 81 separate point searches. On this domain
each reachable residue is itself reachable as an integer.

The excluded remainders include 64. Adding a reset to two invalidates
the old proof. The new system must admit the route 0 → 2 → 7 → 21 → 64,
and none of its discovered exclusions may rule that route out.

## Which states and interactions do the readings require?

Run `nietslov run induction`. The [engine](../src/induction.rs) receives
one ordered record. A representation assigns state labels to positions
and action labels to gaps. Equal states must emit equal readings. Equal
source states with equal actions must give equal successors. Conversely,
if both conditions hold, the assignments define a partial deterministic
machine that replays the record. This characterizes the entire space on
observed occurrences. It cannot settle which untried actions are possible.

For each state assignment up to renaming, group the steps by source and
destination. An action can be reused on the same edge, borrowed from a
different source or introduced for the first time. If k names have been
used, u at this source and v on this edge, those choices have multiplicities
v, k − u and 1. The engine stores these counts and shares the computation
across assignments with the same edge boundaries. It can recover an
individual explanation by following one path through the counts.

Two extremes also follow directly. With one state per reading, the
largest number of different successors of a reading is the minimum
action count. With just one action, the first repeated state forces the
remaining suffix to agree with an earlier occurrence. The longest such
suffix, including overlaps, gives the earliest possible repeat. Both
constructions run in linear expected time.

The [experiment](induction.rs) checks every reading pattern through
length six up to relabelling. An independent control tries every pair
of partitions, rejects violations and compares the surviving set to
every address. It also checks both extremes. There are 278 patterns
and 93,887 compatible assignments across them.

For `A B A C A D`, the existing `Sweep` receives all 6,070 deterministic
assignments of six positions and five gaps before seeing the readings.
It filters them using unequal readings and counts the remaining size
pairs. The new engine starts with only the record. Timing excludes
construction of the supplied table and requires identical counts.
The minimal pairs of state and action counts are (4,3), (5,2) and (6,1).

For 41 distinct readings every partition of the 40 gaps works. The
experiment checks the total against the Bell triangle and reads the
last address in each size pair. Finally, a proposed model that merges
both departures from A in `A B A C` must fail verification.

## Which interactions have the same effect?

Run `nietslov run interactions`. The [control](interactions.rs) computes
x → (ax + u) mod m from zero, reporting only whether x is zero. It tries
(a,m) = (1,2), (2,3), (3,4) and (5,3). The [learner](../src/interactions.rs)
starts with the word [0,1,2,3] and its binary outcome. It sees neither
the formula nor a state bound. The control answers the learner's requests
and shortest unobserved challenges until all words through length three
have been tested. There are 86 trials in each case, including the initial
four-token word.

A state is identified provisionally by its responses to common test
suffixes. If replay disagrees with a trial, the engine replaces successive
prefixes with their candidate state representatives. The first changed
response reveals a suffix that distinguishes two histories previously
merged. The resulting access histories and suffixes witness a lower
bound on predictive states. The fitted machine realizes the bound.
Tokens can share a column when every state gives the same successor
and permission signal. A difference in either has a distinguishing
context in the recorded trials.

The four systems give 2, 3, 4 and 3 predictive states and equally many
action classes. The two modulo-three systems are indistinguishable.
The control expands learned columns to the original tokens and checks
the product of the learned and generating machines for any separating
word. This all-length comparison uses access to the generator only in
the experiment. It also checks all 4,096 words of length six. The second
and third systems return true 1,366 and 1,024 times, with 580 in common.

Timings compare predictive class recovery from the full supplied machine
using `History` with the final fit from the 86 trials. They exclude data
collection. The modelled tasks use different inputs. In particular,
learning includes replay and finding separating experiments.

## Can one history supply its own trials?

```sh
nietslov run renewal
```

[The experiment](renewal.rs) gives the engine one uninterrupted sequence
of readings with one opaque token per step. No restart, state count,
transition table or trial boundaries are supplied. A hidden counter t
increases forever. At odd steps the reading is the current binary token
plus one. At even steps it is zero. No word can bring opposite phases
to the same phase, so the system has no global reset word.

### What comes back

The engine enumerates partial deterministic explanations by increasing
numbers of visited states. It intersects the visits to the current state
in every smallest explanation. Each interval between consecutive common
visits can be traversed again in all those explanations. No recovered
word can be a proper prefix of another. Such a prefix would have created
an intermediate common visit.

The engine then tries to break repeatability with successively larger
explanations. Starting at the final state of each fit, it applies every
trial from each reachable trial boundary. It checks every intermediate
response and includes the resulting boundary states in the search.
Closure proves agreement for every finite composition by induction on
the number of trials. This permits drift in the hidden state. A missing
transition or a different reading yields a finite obstruction. A state
per position always leaves the last state without an observed exit.
The bound concerns visited transitions in the model class. No finite
record rules out that last explanation.

As a negative control, the readings A B A C A under attempts 0 1 0 1
have two minimum four-state explanations. They disagree on which earlier
A is the present one. The engine withholds the trial.

### Observation and control

In eight autonomous streams the token at positive step t is the parity
of the number of set bits of kt, for odd k from 1 to 15. Doubling a
multiplier gives the same stream. The experiment records each missing
probe after 32 steps and lets the system run unchanged for another 32.
Six probes enter the learner's measured evidence. The two remaining
probes stay open at this horizon. The control checks the actual token
windows independently at the generator's known phase. These counts
describe the eight chosen streams.

For k = 1, the first twelve steps already supply all four two-step
trials. The learner requests 000. Every three consecutive positive
integers include a pair 2j, 2j+1 whose bit parities are opposite.
This source can never supply 000. An alternative source with the same
history accepts future attempts. In that case the engine proposes
00 followed by 01. The first three steps run the probe. The fourth
completes the trial. The experiment executes six successive plans on
the same growing stream and checks every reading.

Across all 4,096 twelve-token words, 1,560 yield machines matching the
three-state response rule for every continuation, checked by product
traversal. Two histories contain just one token type. The other 2,534
produce requests for missing evidence. The experiment checks each
proposed plan for the requested prefix and return phase.

### Autonomous readings and cost

With a single step type, the first repeated state fixes a periodic tail.
For n readings, a k-state fit with k < n and period d exists exactly when
the final n − k readings match those d positions earlier. The reversed
Z array gives all such lengths in linear time. Shared visits lie on
every minimum cycle, separated by a common multiple of the periods.
A competing period preserves every future reading exactly when it is a
multiple of the repeating block's primitive period and its whole block
lies within the matching periodic suffix. The longest match violating
this condition gives a smallest dissenting orbit.

On 4,097 alternating readings, two states suffice and every fit through
4,096 states continues the alternation. Across five release runs the
median of the reported medians was 39.0 µs for renewal and 105.2 µs for
the earlier induction extremes, which supplies the minimum state count.
On the twelve-token example, recovery and learning took 8.7 µs versus
3.2 µs for fitting the same seven already separated observations.
The experiment checks equality of the learned results before timing.
These workloads exclude gathering observations and measure different
amounts of work.

## Which consequences transfer?

```sh
nietslov run transfer
```

[The experiment](transfer.rs) gives the engine six complete tables without
outputs, paired starts, shared action names or a proposed connection.
It returns twelve links. Only the six-state and nine-state tables support
two-way transfer, in two distinct readings.

The finer reading groups the six states in pairs and the nine in triples.
On the left, check whether action 0 changes the start, then whether
repeating it changes the endpoint again. On the right, compare action 1
with doing nothing and with action 2. These different experiments reveal
the same three levels. A direct drop on the right takes two steps on the
left. Motion inside a level can translate to the empty word. For example,
once either side enters the bottom level it can never return to a higher
one. Independent reachability searches check the implied inclusions for
all 112 matched pairs of starts across the twelve links.

### Why the search works

From a state x, let K(x) contain all pairs of words with equal endpoints.
Run words in parallel from two starts. The first collision on only one
side supplies a separating test. If none occurs, the paired endpoints
form a bijection of the two reachable parts that respects every action,
so no such test exists. At most n − 1 successful tests separate all
distinct K values on n states. Prefixing both words by the same action
shows that starts with equal K values still agree after each action.

Any reading determined by these experiments must group states with equal
K values. The engine merges classes and propagates each merge through all
actions. This reaches every stable coarsening, since merges within a
desired stable partition can only force further merges within it.
For each alignment of equal-size readings, every source action must act
like one destination word on the entire reading. This condition suffices
by concatenation. Searching the finite set of simultaneous effects avoids
a maximum word length.

Two negative controls matter. State numbers can label the phases of a
cycle but no endpoint comparison can tell them apart. Also, two constant
resets can take **each** start to either state. They can never exchange
both states with **one** word. The only possible effects are the identity
and the two constants. The one-way link records this closed set and the
missing swap for independent replay.

### Approach versus attainment

Starting at one, multiply by a digit divided by five. The digit sets
{1,2,4} and {0,3,4} have the same mean and largest digit. Both processes
approach zero, and only the second can reach it. The control supplies a
finite encoding of the numerator product modulo five. For these digits,
zero modulo five is equivalent to an actual zero product.

The search separates the singleton zero from the other residues on both
sides. Only the first system's actions transfer to the second, since all
three preserve the reading while the second system also has a reset.
Both alignments survive, so assigning the singleton the same arithmetic
meaning on both sides needs separate justification. The experiment checks
the original rationals with `exclusion`. Discovery receives neither the
rational problem nor a designated zero.

### Cost

The earlier `History` operation gives one class with blank outputs.
Given the three levels as outputs it reproduces the discovered partition
on each table. Ten alternating release runs gave median times of 3.5 µs
for those two supplied-output fits, 17.4 µs for discovery on the same pair,
34.3 µs on all six systems and 1.5 µs for replaying the three-level link.
These are local medians of seven batches of 100 calls per run. Discovery
also finds the tests, coarser readings, alignments and translations.

Looking up complete alignments by effect took about 6% longer on this
small pair than scanning effects in the prototype. On a five-state cycle
with a swap and a collapse, the lookup finished all 120 alignments under
the default budget. The scan stopped after 39. With a larger budget the
certificates agreed.

## What do the measurements hide?

```sh
nietslov run blindspots
```

[The audit](blindspots.rs) starts with the same six- and nine-state
tables. Both earlier transfers still work. Now the engine also discovers
a limit in each direction. For **every** sequence w in the six-state
system, repeating w twice and four times gives the same raw effect.
The nine-state system has a rotation that breaks that equation. Every
sequence on the nine-state side gives equal results after two and five
repetitions. A swap on the six-state side breaks that equation. The
three-level reading misses both differences.

### How the audit challenges its own measurements

Take the finest classes used by `transfer`. Compare two action histories
from each common start. Equal final classes mean no subsequent action
followed by a local endpoint test can separate those results. But the
two histories can still lead to different endpoints when compared
directly. The engine finds such a pair and uses the start where they
disagree to add an experiment. Only equality between outcomes from
the same start matters.

With one table, each added experiment compares the effects of words
at a start that was previously unnecessary for distinguishing states.
At most one such experiment per start suffices. The resulting graph
has one row per distinct action effect. An arbitrary number of identical
disconnected copies of a state with only self-loops needs just one row.

With a second table as reference, the engine can replace each target
action by any reference word, including the empty word. It reuses the
reference's own graph of effects to try these substitutions. When one
exposes a collision it adds that experiment and searches again. If none
works, the colliding histories form an equation valid for every reference
substitution and false in the target. No combination of those experiments
can repair this loss. Different probes may use different substitutions.

Each successful refinement separates two previously identical records.
There are finitely many starts and substitutions by effect. If a search
completes without a remaining collision, the returned graph gives a
finite proof. It starts at the empty word, contains every next step, and
has a unique raw effect for each combined reading. Induction covers any
word length. This guarantee requires complete tables and access to
endpoint comparisons from a common start.

### Controls and cost

On five- and ten-position cycles, moves of 4 and 8 give five effects
each. Adding a move of 1 leaves every position indistinguishable within
each cycle. The effects now number five and ten. Repeating any word five
times restores every five-cycle start. Five unit steps on the ten-cycle
violate that law. For 144 ordered pairs of unit-step cycles through size
twelve, reference period p hides an obstruction on target period q
exactly when q does not divide p. All 109 such obstructions were found.

Six permutations and a six-cycle have equally many effects. The audit
finds that changing the order of two actions matters only on the
permutation side. Another control uses two buttons that individually
stop changing the state after one press. Their composition can act as
a swap and is needed to separate a pair of words.

On the expanded five- and ten-position pair, the earlier transfer
search took 5.4 µs. Auditing both systems and both directions, including
the recovered graphs, took 209 µs. Checking the obstruction took 7.4 µs.
These are local medians of seven release runs, each reporting the median
of seven batches of 100 calls. The earlier search returns no links in
either version of the cycle example and remains available unchanged.

## Which distinctions can a changing record ignore?

```sh
nietslov run necessity
```

[The experiment](necessity.rs) gives the Rust engine one table at a time.
The earlier audit recovers the effect of every word. The new operation
asks what else would disappear if a record treated two effects as equal.
Every result must reproduce the earlier effect graph and pass independent
replay. No marker, protected effect or action pairing enters the search.

On ten positions, moves of four and eight generate five effects. Any
record that changes must distinguish all ten pairs. Add a move of one.
**Every one of the ten earlier distinctions becomes optional.** The
engine supplies a record with two values. Both old moves preserve its
value and the new move exchanges the values. Of the 45 pairs now
available, 20 are required for any change. All 45 survive every common
continuation.

A reset gives the converse. Any changing record distinguishes the
empty word from a reset, but another reset erases that difference.
Fixed points alone generate just one effect. Five independent switches
and a button flipping all five generate 32 effects. Each of the 496
differences can be ignored individually while retaining 16 classes.
The 496 possible omissions cannot all be made together in a changing
record.

On cycles of length n from 1 through 16 with a single unit step, the
independent arithmetic control checks 680 pairs. Identifying i and j
forces precisely the residue classes modulo gcd(n, j − i). This follows
by translating the pair around the cycle and joining the resulting edges.

On the expanded ten-position table, the previous single-system audit
took 10.0 µs, discovery of all 45 conditional records took 28.0 µs and
independent checking took 10.6 µs. These local release figures are
medians over seven runs of seven batches of 100 calls. The new search
runs only when requested.

## How far do small examples generalize?

```sh
nietslov run reductions --output reductions
(cd reductions && lean Proof.lean)
```

[This study](reductions.rs) requires Lean 4.37.1. Use one shortcut step
for an odd update and its forced halving. Among 999,999 starts from 2
through 1,000,000, direct iteration leaves 17,083 that fail to fall
below their start within 24 steps. Allow a smaller start up to 24 extra
steps to meet the original path. Learn rules on each prefix separately,
then apply them to all 17,083 cases.

| Last training start | Rules | Later cases covered | All cases covered |
|---:|---:|---:|---:|
| 100 | 4 | 8,055 of 17,077 | 8,060 |
| 1,000 | 9 | 8,426 of 17,063 | 8,441 |
| 10,000 | 35 | 9,666 of 16,920 | 9,781 |
| 100,000 | 182 | 9,628 of 15,402 | 10,789 |
| 1,000,000 | 1,146 | No later cases | 12,003 |

The engine records the earliest visit to each state by a smaller start.
For a path of length a, adding a multiple of 2ᵃ to the start preserves
each parity choice. Adding exactly 2ᵃ moves the endpoint by the product
of the branch multipliers. Match the shifts on both paths using their
greatest common divisor, then move back as far as strict ordering and
positivity allow. The same derivation works with d branches and dᵃ.

Every shorter run must reproduce a prefix of the full certificate.
The study checks all 1,146 rules in Rust and Lean. Applying them to
the direct control must leave precisely the same 5,080 starts as discovery.
27 is the first such case. A missed reduction says nothing about eventual
convergence. The result file includes those starts and timing samples.

A negative control selects the first positive multiple of 3⁵ one less
than a multiple of 2⁵. This gives 1,215. At depth five with five extra
steps, a separate enumeration of every smaller start rules out any
meeting in budget. Discovery must leave 1,215 unresolved. It falls below
its start at step 13.

Local medians over seven release runs were 4.3 ms for direct descent
and 268 ms for discovery including native verification. Discovery pays
for indexing earlier paths and deriving reusable rules. These timings
exclude Lean, serialization and the separate coverage checks.

## Which questions can we skip?

Run `nietslov run questions --output questions` with Lean 4.37.1 on PATH.
[The study](questions.rs) bundles 14 coefficient lists from 420
Math-in-Steps prompts. We took literal integer polynomials in x set
equal to zero or appearing as denominators. Each asks whether the
polynomial vanishes at one shared complex input. This isolates algebra
inside the prompts. The full exercises have different goals and domains.
Only coefficients reach discovery. No solutions, methods, problem numbers,
input values or proposed links enter the search.

The cubic in item 106 stays intact alone. Adding items 98 and 107
exposes its three factors, x − 3, x − 1 and x + 2. Yet both other
tests are false at 0 and 1 while the cubic changes answer. Shared
factors do not guarantee that the answers transfer.

With the denominators in items 103 and 272, the engine finds

    x³ − 2x² − 5x + 6 = 0  ↔  x² − x − 6 = 0  or  x² + x − 2 = 0.

The four inputs 0, 1, 3 and −2 realize all combinations. The existing
`factor` operation, even with a constant row, finds no affine rule on
those answers. The discovered rule recovers all four. Changing 6 to 7
makes the answer ambiguous when both denominators are nonzero.

Across all 14 tests, 10 coprime factors give 11 distinct answer patterns.
There are 15 shortest rules for individual targets, four from repeated
polynomials. Some point back to one another. The engine retains eight
tests and recovers the other six directly from them. A separate count
over all 16,384 subsets of columns finds two sufficient sets of eight
and none smaller. Lean checks all polynomial identities and recovery
rules. The subset count checks minimality separately.

Across seven local release runs the median affine check took 3.34 µs
on the four precomputed evaluations. Discovery from the three
polynomials took 6.96 µs. Replaying the certificate and answering the
four rows together took 3.79 µs. Discovery on all 14 took 96.6 µs.
These medians exclude Lean, input conversion and the independent checks.

## Where does zero come from?

Run `nietslov run spectrum --output spectrum` with the standalone binary.
[The experiment](spectrum.rs) reuses the 14 coefficient lists in
[questions](questions.rs) to build an environment. Only its transition
table goes to the engine. Rows and action columns are relabeled.

Take the four residues 1, 3, 5 and 6 modulo seven. They realize all
four combinations of the two denominator tests from the earlier study.
A hidden state consists of four field elements. An action multiplies
each element by the value of its polynomial at the corresponding residue.
This gives 2,401 states. The engine receives no factorization of that
state space, coordinate names, field, formula, sample inputs or zero labels.

It finds 1,321 different effects of action sequences and four points.
The study checks the value at each point against the hidden multiplier
for every effect, up to renaming. All 56 individual answers agree with
direct evaluation. Items 103 and 272 together recover all 14 answers
on this domain, including the inclusive OR for 106. Over the complex
numbers, the earlier experiment needs eight. These are different domains.

The choice of four residues matters. The study also runs all 35 subsets
of size four, allowing 150 million work units per subset.

- Five recover every answer. A control that waits for the entire local
  transformation to become absorbing succeeds on only two of those five.
  In the other three, a distinction can disappear while a smaller context
  survives. The engine detects that no return to the original context
  can contain this action.
- The other 30 include 0 or 4, where none of the polynomials vanishes
  modulo seven. The engine finds no common zero test. A sequence of
  nonzero multipliers cannot reveal the missing loss at those positions.

At all three residues modulo three, keeping the coefficients and switching
from multiplication to addition replaces three points with one reversible
context. It has no zero test. On the multiplicative table the earlier
`necessity` operation and `spectrum` agree on all 21 effects and their
successors. The former reports implications between differences. The
latter constructs local values and answer rules.

Local release medians over seven samples were 249 µs for `necessity` and
112 µs for `spectrum` on that smaller table. On 2,401 states discovery took
302 ms. Applying the result to all four partial rows took 0.26 µs.
Timings exclude table generation, serialization and the separate sweep.

## Which relationships determine an observation?

Run `nietslov run relational-models --output models` with Lean 4.37.1
on PATH. [The study](relational_models.rs) sends 40 formal statements
through the public solver. It compares each result with an independent
expectation and checks every certificate natively and with Lean. The
questions cover scalar domains, unknown polynomials, bounded recurrences,
plane geometry and locally defined relations. Each group includes six
positive controls and two expected abstentions.

The previous release accepts none of the new statements. The new one
proves 30 values. Ten receive no answer. Among these are inconsistent
givens, ambiguous observations, an impossible sequence reference and a
distance without a rational witness. An abstention does not establish
nonexistence. A separate set of 216 native checks varies the unknown,
names and order of premises and compares against direct scalar equations.
The timing sample measures discovery alone. The result measures
formal statement handling. No prose interpretation is supplied by the
experiment.

## Which attributes do the observations determine?

`nietslov run definition-closure --output definitions` with Lean 4.37.1
on PATH reproduces [40 controls](definition_closure.rs). The study varies
which attributes of one object are observed, connects different objects,
introduces local types and checks the effect of hidden domain violations,
conflicting observations and cyclic definitions. A five-purchase case
contains 15 scalar fields before substitution. The existing limit of
eight free coordinates is unchanged.

The prior release declined all 40 requests. The compiler now produces
34 models and proves all 27 intended values. The remaining 13 controls
require refusal. The initial result was 26/27. Two nested squares imply
a fourth power of 16 with a positive input. The measured objects study
introduced a certificate that the remaining factor is positive, closing
the earlier miss. Each success replays the compiled Model at the original
work budget and verifies the certificate natively and in Lean.

A further 216 native checks cover 36 pairs of side lengths, each in
three directions and two separate representations. A small arithmetic
control checks both results after discovery. The solver never receives
the alternate representation or expected answer. Seven samples of five
passes measure discovery alone. This study measures the defined
mathematical input language. Generalization to external questions
requires separate evidence.

## Which assignments have identical continuations?

Run `nietslov run conditioned-spaces --output spaces` with Lean 4.37.1
on PATH. [This experiment](conditioned_spaces.rs) varies the domain,
sampling order, multiplicities, conditions and requested observation.
It also conditions on the domain of a mathematical object.

Of 40 statements, 32 have exact answers verified natively and by Lean. The
other eight require abstention. Another 216 generated comparisons
independently enumerate positions, including repeated values. The solver
receives only the mathematical request.

For a separate stress test, the solver finds the probability that eight
independent six-sided dice sum to 28. Partial assignments with the same
total share the rest of the computation. The experiment compares the result
with a visit to all 1,679,616 tuples. The independent count is 135,954,
giving 7553/93312. The study uses native replay and explicit enumeration
here. Lean can check this answer
[from a table](#can-lean-check-a-count-or-an-optimum-that-comes-from-a-table).

Seven timed samples of each method measure the median per question.
The solver timing includes parsing and preparation. The direct loop
is specific to the control and about as fast. Neither timing includes
certificate replay.

## Does an expression keep its meaning in a larger question?

Run `nietslov run expression-closure --output expressions` with Lean
4.37.1 on PATH. The study puts the same 26 closed expressions in four
contexts. Each independent control supplies a target for comparison
only after discovery. A second group asks 12 combined questions. For
example, a recurrence may have an unknown first term and an observed
last term. The solver expands the dependencies and seeks the requested
statistic over all admissible sequences.

| Context | Previous verified | Current verified |
|---|---:|---:|
| Evaluate | 26/26 | 26/26 |
| Model | 10/26 | 26/26 |
| Theory | 9/26 | 26/26 |
| Space | 9/26 | 26/26 |
| Combined questions | 0/12 | 12/12 |

The previous version is commit `36d469dbbf3bf3e996bb281d8594f98a66fd15ae`.
Each of its other requests was unanswered. To repeat the comparison, send
the `problem` of each case in `result.json` through the previous installed
`construct` operation. Check every returned certificate natively and with
Lean. The current study requires all 116 checks to pass on both verifiers.
These are designed checks of expression composition. They cannot establish
a general solve rate or accuracy on English questions.

## Which measurements determine the requested quantity?

```sh
nietslov run measured-objects --output measurements
```

The [measurement study](measured_objects.rs) compares the declared
observations with the requested quantities and checks their evidence.

## Do equivalent requests preserve operands, domains and answers?

```sh
nietslov run equivalence --output equivalent
```

The [equivalence study](equivalence.rs) checks formal inputs and their
representations. See the recorded inputs and results in the output
directory. Comparisons involving free prose belong to the historical
release linked above.

### Can the solver use what it has already proved?

Run `nietslov run equivalence --output equivalents` with Lean 4.37.1.
Version 0.2.4 adds 520 requests to the 1,089 above. For each k from 5
through 24 the [experiment](equivalence.rs) checks four families.

- Among natural pairs with x+y = k, x > k−2 and x ≠ k, only (k−1, 1)
  remains. Compare x and xy with their absolute values. Restate the
  domain with integer bounds, then exclude the last feasible pair.
- The positive root of z² = (k²−1)² gives z+1 = k². Evaluate a square
  root and reciprocal with and without a redundant absolute value.
  Removing the sign condition leaves the square root undefined on one branch.
- Give t² as k², a product, the square root of k⁴ or the square of a
  binomial coefficient. Both signs give |t| = k. A negative radicand
  must prevent an answer.
- Put r² strictly between two consecutive squares at k²+1. Compare
  the polynomial, its absolute value, its quotient by itself and its
  floor. An integer declaration rules out both roots.

| Requests | Count | Correct in 0.2.3 | Correct in 0.2.4 | Abstentions in 0.2.4 |
| --- | ---: | ---: | ---: | ---: |
| Earlier controls | 1,089 | 844 | 844 | 245 |
| Filtered integer pairs | 140 | 60 | 120 | 20 |
| Positive root | 160 | 80 | 140 | 20 |
| Calculated premises | 120 | 60 | 100 | 20 |
| Irrational witnesses | 100 | 20 | 80 | 20 |
| Total | 1,609 | 1,064 | 1,284 | 325 |

Neither version returned an incorrect answer. All 1,064 previous answers
retained their certificates and work counts. Of the 1,089 earlier replies,
1,060 were identical. Only work changed on 29 abstentions. The solver
declined all 80 new negative controls. These results cover the forms above.
The new scalar step requires one provably unique rational input, even when
the assignment that produces it is irrational.

Trying finite enumeration first exhausted the budget for
`Model integer x,y; x+y=50000; x>0; y>=0; find abs(x+y)`.
Keeping projection first for this case restored the answer in 57 units
of work. A regression test checks that budget.

With the alternating release timing method above, the median CPU time
per sweep of the original 1,089 rose from 71.48 to 73.25 ms (2.5%).
Work rose from 53,911 to 54,977 units. The new 520 took 114.24 and
151.75 ms as work rose from 93,326 to 126,884 units. The combined sweep
rose from 182.08 to 217.22 ms (19.3%). These timings exclude proof
checking and serialization.

## Can one representation prove a global bound and attain it?

Run `nietslov run sharp-bounds --output sharp` with Lean 4.37.1 on PATH.
The [study](sharp_bounds.rs) contains twelve controls. Eight have exact
optima and four remove feasibility, attainment or closedness. The 0.2.6
build abstained on all twelve. All eight optima now pass native and Lean
verification. The four negative controls still receive no certificate.

The three separation controls change the center, spread, normalization
and direction. The last adds a constant to the objective. The other
controls test polynomial square identities, linear objectives on
orthogonal frames and dual weights for a dense system of inequalities.
Every answer requires equality at an admissible point. See
[bounds by sums of squares](../docs/reference.md#bounds-by-sums-of-squares).

## Can hidden relations determine an observation?

Run `nietslov run hidden-relations --output relations` with Lean 4.37.1
on PATH. The [study](hidden_relations.rs) compares fifteen requests.
The original 0.2.6 release answers one. Ten now have native and Lean
certificates. Two weighted sums change the declaration order. Two cubics
reverse the sign of a root. Two complete correlations ask for different
observations and require all signs and scales. Equations that contradict
each other give the empty image. The pairings of four numbers with given
symmetric sums take three values. All these images follow from one rule, a
dependence among the powers of the observation. Removing the guard from
either cancellation, a correlation that only complex numbers satisfy, an
incomplete correlation and an irrational image give five abstentions.
Replay the first result with
`nietslov verify --verifier lean - < relations/certificate0.json`.

## Can matching bounds determine an observation?

Run `nietslov run matching-bounds --output matching` with Lean 4.37.1.
The [study](matching_bounds.rs) asks for x in five models for each k
from 1 through 12. It uses the public direct strategy as a control.
For every returned value it checks the original question, native replay
and an independent Lean proof of equality and attainment.

| Conditions | Direct answers | Default answers |
| --- | ---: | ---: |
| x + y = 2k, x ≥ k, y ≥ k | 0/12 | 12/12 |
| x ≥ k, x ≤ k, y = 4 | 0/12 | 12/12 |
| x² + y² = k², x ≥ k | 0/12 | 12/12 |
| x + y = 2k + 2, x ≥ k, y ≥ k | 0/12 | 0/12 |
| x + y = 2k − 1, x ≥ k, y ≥ k | 0/12 | 0/12 |

In the first three groups a sum of squares and rows is zero everywhere, so
each part is zero. The fourth permits x = k and x = k + 1. The last admits no
assignment. Neither control group warrants a determined value.

A separate step used to prove the two bounds after everything else.
[Sums of squares](../docs/reference.md#determining-a-value-from-matching-bounds)
replaced it. The 60 answers and abstentions are the same. The work fell from
147,852 to 52,837 units, and the median time of the batch rose from 49 to
102 ms over five alternating runs.

## When is a quadratic edge optimum global?

Run `nietslov run simplex-bounds --output simplex` with Lean 4.37.1.
The [study](simplex_bounds.rs) varies the objective, the orientation
and weights of the constraint, and the number of coordinates. It checks
nine attained bounds natively and in Lean. In two of them the best edge is
not the answer. On the unit simplex xy + yz + zx reaches 1/4 on an edge, but
the center gives 1/3. With x ≤ 1/3 the best value of 4xy + 2xz falls from 1 to
8/9. Without the sign of z the values grow without a bound, and this stays
open. Over whole numbers only the three unit points are left. The growing
search finds their best value, 0, which an independent list checks. Replay with
`nietslov verify --verifier lean - < simplex/certificate0.json`.

## Can equal-sum partitions count draws without replacement?

Run `nietslov run balanced-draws --output groups` with Lean 4.37.1.
[The experiment](balanced_draws.rs) asks for ordered assignments of all
positions of a list. The installed CLI saves the bound certificates and
generated proofs.

| Constraint | Count |
| --- | ---: |
| Three equally valued triples using 1 through 9 | 2,592 |
| Three equally valued triples using three copies of −1, 0 and 1 each | 46,656 |
| Two crossing partitions using −4 through 4 | 72 |
| Two crossing partitions and one transversal | 24 |
| Two crossing partitions and two intersecting transversals | 8 |
| Three groups whose total is indivisible by three | 0 |
| Two pairs with equal sums from two copies each of −1 and 1 | 16 |

All seven replay natively and in Lean. The Lean statement speaks about the
list of all choices, and its table only remembers which values are used, or
which places if the list repeats a value. Earlier versions needed two
special theories in Lean for these draws.

Squares whose rows, columns and both diagonals have one total are asked in
steps. The total is a value on its own, 34 for the numbers 1 through 16. Of
their sets of four, 86 have this total. There are 7,040 squares and, with
turns and mirror images [declared as alike](../docs/reference.md#counting-up-to-declared-changes),
880 kinds of them. A 5 × 5 square of 25 given numbers that satisfy few other
equations has 32 arrangements. These counts replay natively.

## Can shared constraints recover the requested minimum or count?

Run `nietslov run factored-search --output factored`. The
[study](factored_search.rs) gives the public solver only the declarations,
constraints and requested output. It replays every certificate natively.
The independent controls enumerate small boxes after choosing the questions.
No control supplies a bound to the engine.

| Question | Independent calculation | Result |
| --- | --- | ---: |
| Least common upper bound on four positive legs with adjacent pairs forming integral right triangles | Enumerate all four legs from 1 to 8 | 4 |
| Least positive target whose square equals three positive squares weighted by 1, 2 and 3 | Enumerate the four variables from 1 to 8 | 3 |
| Three distinct sums of disjoint bit pairs with three free bits | Enumerate all nine bits | 96 |
| Largest determinant of a binary three by three matrix | Expand six signed products for every matrix | 2 |

The first two controls cover every smaller possible minimum because
the target bounds the inputs. A one-unit budget must leave the first
question open. Lean can check the count of distinct sums
[from a table](#can-lean-check-a-count-or-an-optimum-that-comes-from-a-table).
The first two search over all whole numbers and the last one has a
determinant, so these three have no Lean export.

The same study asks for the maximum of `(100+x)^32` over `10^7` to `10^11`
choices of ten-value axes. The number is far too large for machine words.
The answer `110^32` comes within the default work. One unit less must stop.

It also asks for the least greatest part of a number that is a sum of two
like powers in several ways, with 2²⁶ work units:

| Question | Independent calculation | Result | Work |
| --- | --- | ---: | ---: |
| Sum of two cubes in two ways | Every sum of two cubes with parts up to 40 | 12 | 104,995 |
| Sum of two fourth powers in two ways | Every sum of two fourth powers with parts up to 200 | 158 | 6,402,935 |
| Sum of two cubes in three ways | Every sum of two cubes with parts up to 500 | 436 | 10,134,805 |

The greatest part bounds the others, so each control covers every smaller
answer. The number is too wide to list, but each sum equation gives it
from its parts, so the search lists parts only and joins the equations on
the number. Before that rule none of the three had an answer. One unit
less than each answer took leaves it open.

## Can a change of orbit order turn a finite count into interval lengths?

Run `nietslov run orbit-intervals --output bracelets`. The
[study](orbit_intervals.rs) counts four-position bracelets subject to
two strict polynomial inequalities. The input compares a word with all
rotations and reflections. An independent control visits every tuple,
applies the original inequalities and stores one array per orbit.
The two methods agree on 35, 3, 812, 35, 0 and 6 orbits. Among these,
137 have repeated maximum labels. One unit less than an answer took leaves
it open, and so does a budget of one unit. With no memory the answers are
the same.

The same command pairs each case with an expanded affine ordering
and reversed comparison. The weights include a common scale, a common
offset and a leading coefficient that is not a power of the radix.
One pair also splits a strict guard into three signed factors and
adds a rotated determinant inequality. Compare `result` and `alternate`
in every row against the independent array count. Both presentations
complete within 4,096 units and replay for every case.

The rotations and reflections can also be declared as
[changes that make no difference](../docs/reference.md#counting-up-to-declared-changes).

## Can modular constraints keep a minimum search within a small table?

Run `nietslov run power-windows --output windows`. The [study](power_windows.rs)
gives the solver ten weighted sums of three positive powers with exponents
four, six and eight. Each asks for the least natural target. Discovery
receives only the equation and a 350,000 unit budget with 64 KiB for
tables. An independent enumeration checks every feasible triple through
target 256. All ten minima lie inside that box. The solver receives no
ceiling or proposed solution.

At the same allowance the previous release completed three and ran out of
table space on seven. The new search completes all ten and replays all
ten natively. With a larger table the previous search produces the same
certificates. Each one-unit-short run and each zero-table run must stay
open without excluding the true minimum. This study needs no Lean
installation. Sublevel certificates currently have native replay only.

The residue windows have since given way to the general
[growing search](../docs/reference.md#factored-search). It finds all ten
minima with 5,750 work units instead of 23,914, the largest question
taking 3,463 instead of 6,389. A run without table bytes finds the same
minima with 6,449 units. One unit short of the work still stays open
without excluding the true minimum.

## Can search limits change independently?

Run `nietslov run resource-budgets --output limits`. The
[study](resource_budgets.rs) uses only the installed engine. Each control
is computed independently and successful results undergo native replay.

| Resource varied | Control | Observation on a 64-bit host |
| --- | --- | --- |
| Work | Maximum four-digit base-12 number | The answer 20,735 takes two units. One unit gives the bound 20,735 without an answer. |
| Table bytes | Enumerate positive triples of cubes through the first cube sum | With the 816 bytes a full run remembers, the minimum is 6 in 139 units. With 815, 408 or none it is found in 155, 153 or 152 units. |
| Workers | Enumerate two disjoint ordered triples of sum 15 among 1 through 9 and permute within triples | One and up to two workers both count 2,592 orderings in 14 units. |

The storage threshold is measured again on each platform. The experiment also
records the excluded range and the first table entry that did not fit.
Before the [growing search](../docs/reference.md#factored-search) replaced
the sums retained in a table, 1,151 bytes abstained and 1,152 bytes gave
the minimum 6 in 1,411 units.

## Can ordering the values or the coordinates prove an exact extremum?

Run `nietslov run ordered-representations --output ordered`. The
[study](ordered_representations.rs) supplies the original equations and
objective. Each successful answer must pass native replay. None of the
four questions had a certified answer in the preceding release.

| Question | Independent check | Result |
| --- | --- | --- |
| Least shared value of 2a² + b³ on positive pairs with distinct first coordinates | Count all positive pairs for consecutive values | 99 |
| Minimum of 2(a²c² + b²d²) + a²d² + b²c² given ac + bd = 3 | Twice the objective minus 3(ac + bd)² equals (ac − bd)² + 2(ad − bc)² | 27/2 |
| Minimum sum of five fourth powers given a sum of squares of seven | Cauchy applied to the squares with equality at equal squares | 49/5 |
| Minimum of (ac)² + (bd)² + (ad)² given ac + bd = 3 | The infimum 9/2 would require ac = bd = 3/2 and ad = 0. Take a = 1, c = 3/2, b increasing and d = 3/(2b) to approach it. | Open |

A search with less work can take a shorter way. The experiment therefore
lowers the limit of each successful request until one unit less gives no
answer. That last request must report an exhausted budget. The first proof
uses native arithmetic and has no Lean exporter. The two bounds are sums of
squares, which Lean can check.

## Can overlapping sums share counts of continuations?

Run `nietslov run partial-sums --output totals` with Lean 4.37.1.
The [study](partial_sums.rs) asks only for counts. Each result must
match an independent value and pass native and Lean verification.

| Space | Independent check | Count |
| --- | --- | ---: |
| Five selected positions among twelve | Binomial coefficient | 792 |
| Ten signed steps, nonnegative path returning to zero | Fifth Catalan number | 42 |
| Five rows and columns each containing one unit | Permutations of five indices | 120 |
| Two overlapping six-bit sums | Sum of cubes of 1, 3, 3, 1 | 56 |
| Two ones among nine positions with two distinct zeros | 36 × 2⁷ | 4,608 |
| One fixed digit among 48 base-four digits | 4⁴⁷ | 19,807,040,628,566,084,398,385,987,584 |
| Incompatible bounds on a shared sum | Empty intersection | 0 |

Assignments agreeing on every still-needed subtotal have identical
continuations. A cache entry depends only on the subtotals read by its
block. Counts include unused choices and duplicated domain entries.
Lean checks [a table](#can-lean-check-a-count-or-an-optimum-that-comes-from-a-table)
of the original question without reading the solver’s transitions. Replay with
`nietslov verify --verifier lean - < totals/certificate0.json`.

## Which observations are fixed before naming a target?

Run `nietslov run observable-basis --output basis` with Lean 4.37.1.
The [study](observable_basis.rs) uses twelve positive integer scales k.
For x + y = 2k + d with x ≥ k and y ≥ k it requests a basis and six
observations for each d in {0, 1, −1}. At zero both variables are fixed.
At one only their sum is fixed among the six targets. At minus one no
assignment exists. For a + b + c = 3k with a ≥ k and b + c ≥ 2k the
study asks five more questions per scale. The product a(b + c) is
fixed even though b and c vary. The expression ab + c is constant
only at k = 1. This gives 312 requests, including 36 without targets.

The study checks independently derived values and bases, replays each
certificate natively and verifies it in Lean. It also runs the public
direct strategy for every named target. The evidence includes the
requests, answers, controls, work counts and abstentions. Replay the
first basis with `nietslov verify --verifier lean - < basis/certificate0.json`.

The basis comes from linear algebra over the rows and the bounds that meet.
A named target used to be looked up in that basis first.
[Sums of squares](../docs/reference.md#values-that-the-rows-fix-together)
replaced that step. On the same 312 requests, with five alternating runs:

| | Lookup in the basis | Sums of squares |
| --- | ---: | ---: |
| Answers | 145 | 145 |
| Work | 1,170,447 | 552,792 |
| Median time of the batch, ms | 597 | 1,293 |

Half of the work takes about twice the time. These cases measure affine models only.

### Composable search

```sh
nietslov run composable-search --output search
```

The [experiment](composable_search.rs) uses the installed engine without
external dependencies. It compares symmetric reciprocal counts to direct
ordered multiplicity calculations, tests the same constant through a
minimum, and checks rectangular selections and partial matrix objectives
against explicit attaining values. The shortest ruler with seven marks has
length 25. Two objectives with an extra term stayed open until sums of squares
proved them. Where the first product counts twice, its first factor vanishes
and four numbers share the sum. One more than the largest square sum is 73.
Searches that stop early leave bounds with separate replay and tamper checks.
Two controls without a determined value stay open. A partial bound never
counts as an answer. The [reference](../docs/reference.md#bounds-from-a-stopped-search)
says how a bound is verified.

## Can discovery and replay reuse independent work?

```sh
nietslov run execution-plans --output plans
```

The experiment has no external dependencies. Compare the sum of eight disjoint binary
pair products with and without a redundant guard and require an
attaining assignment. The maximum is eight at all ones. Four equal
pairs over four positions admit 4⁴ assignments. For four-position bracelets on 13 labels,
check three work limits against independent enumeration modulo rotations
and reflections. A block diagonal
matrix of 32 copies of 2I + J must give identity weights. Every probe
bisects 64 rows even with 63 fixed factors. The report times the
public calls separately from these checks.

Compared with `78a843b`, both the unguarded maximum and its witness
fell from 65,536 work units to 18, matching the guarded value.
The current bracelet count of 812 orbits uses 188 units and 101,218 table
bytes at default work, 13⁴ − 1 and 13⁴. On a tied optimum the
frontier preserves the first assignment in the old enumeration order.

Release comparison on an Apple M1 Max, median process CPU time over
nine alternating pairs. Use the compiled questions in the primary
`cases` arrays of `conditional-samples`, `cyclic-positions`,
`finite-families`, `finite-frontiers`, `finite-transitions`,
`indexed-sums`, `integer-simplices` and `state-values`. Time
`discover_with_resources` at default limits including parsing and
certificate construction. Time `linear::factor` on prepared rows and
`Sweep::next_probe` on prepared tables. Exclude transport and replay.

| Workload | Previous | New |
|---|---:|---:|
| 210 questions | 181.51 ms | 56.26 ms |
| 8 integer simplices | 70.56 ms | 7.89 ms |
| 36 conditional samples | 70.90 ms | 6.55 ms |
| 256 × 256 block matrix | 42.75 ms | 4.26 ms |
| One dense 32 × 32 block | 7.44 ms | 7.30 ms |
| 63 fixed factors, one active | 64.95 µs | 18.88 µs |
| One active factor alone | 19.21 µs | 18.99 µs |

The dense block and single active factor showed little change.
All 210 questions and four extended simplex counts at 20 million
units retained identical answers and certificates. All replayed.
The 104 available Lean sources matched byte for byte. No case needed
more work or table space. Labeled diameter 5 now fits default work.
Labeled diameter 6 still needs 22,932 units.

The study also asks for the least greatest edge of a tetrahedron with whole
edges, face areas and volume, and gives discovery 200 million work units.
The growing search lists the bounds 8 and 64 on the greatest edge whole.
At 512 the areas and the volume have too many values to list, so each
equation that holds one of them alone gives it as an exact root of the
edges. The search then lists edges only, face by face, the face with the
fewest edges still open first, and checks each equation as soon as its
unknowns are known, so faces that share edges join on them. Faces with
512 values per edge still list too many choices, so the bound grows in
finer steps, halfway from the last bound listed: 288 and 176 are too
wide, and the box up to 120 holds 117. That takes 85,356,747 work units
and 517,704 table bytes. The join of whole triangles that this search
replaces needed 6,373,705 units. The study checks the tetrahedron with
edges 51, 52, 53, 80, 84 and 117 independently, and that the engine's
diameter is 117 with an example that holds and a certificate that
replays.

### Counting modulo finite actions

Run `nietslov run cycle-index --output actions`. The
[study](cycle_index.rs) enumerates a three-color function on two binary
arguments independently of the solver. It compares all eight subsets
of three symmetry generators, checks native replay, and repeats discovery
and replay one work unit below completion.

For a group acting on a finite set the sum of fixed counts counts pairs
of an object and a change that leaves it alone. Each kind of object
contributes exactly the number of changes. So the number of kinds is the
average count of objects that a change leaves alone, and that count is an
ordinary finite question.

### Joint integrals and boundary contact

Run `nietslov run joint-integrals --output paths`. The
[study](joint_integrals.rs) asks two kinds of joint average and changes
every answer to check that replay refuses it.

Six questions are about two or three walks that end where they began. The
declaration lists the steps, defines the positions as sums and asks for the
probability that the walks never meet, with and without a wall at zero.
The control goes through all sequences of steps. The denominator counts all
walks that return, so the control uses no determinant and no reflection.

Fifteen questions are averages of |trace U|^(2k) over random unitary matrices
of order one to three. The eigenvalues have the product of their squared
distances as density. That makes the average the constant term of a
polynomial, which the declaration writes out. The same number counts the
permutations of k without an increasing subsequence longer than the order.
The control lists the permutations and finds their longest one.

### Colorings across a cut

Run `nietslov run cut-states --output cuts`. The [experiment](cut_states.rs)
relabels the same graph three ways and varies the number of colors.
Each count is checked against every assignment. It records work and
proofs, replays each result and rejects a changed answer. No external
dependencies are required.

### Simultaneous subsequence restrictions

Run `nietslov run character-counts --output shapes`. The
[study](character_counts.rs) asks for the probability that an order has
neither a long increasing nor a long decreasing subsequence. It asks each of
twelve cases twice. One declaration puts the conditions on the order itself.
The other counts pairs of fillings of a diagram that fits into the two
bounds, with the shared file `diagrams`. That both agree with an enumeration
of all permutations and their subsequences is the evidence for the shape
rule. All proofs are replayed and altered probabilities refused. The
installed CLI includes the controls and needs no external data.

### Removing the root from a map

Run `nietslov run map-orbits --output maps`. The
[study](map_orbits.rs) enumerates rotation systems on paired darts.
Walking from every possible initial dart gives a canonical description
of each connected orientable map. The experiment compares those counts
with the tables of the shared file `maps`. Its rules take a published
recursion for maps with a marked half-edge and average over the rotations
that leave a map alone. The solver knows neither, so the enumeration is the
evidence for the file. All answers are replayed and modified counts
rejected. It requires only the installed CLI.

### Sharp bounds on uniform vector families

Run `nietslov run spherical-designs --output designs`. The
[study](spherical_designs.rs) varies dimensions, radii and powers.
A centroid inequality and Jensen's inequality give independent lower
bounds. The study checks all normalized Gram entries, replays the
answers and rejects changed entries. No extra data is required.

### Intersecting orders

Run `nietslov run order-intersections --output orders` after installing
the package. The [study](order_intersections.rs) checks two simultaneous
affine exclusions by trying all permutations of two to eight labels.
It compares the direct counts to compiled declarations, replays the
certificates and rejects a changed count in every case. The controls
need no external dependencies.

### Selection bounds

Run `nietslov run selection-bounds --output selections`. The
[study](selection_bounds.rs) directly checks all binary choices for
two systems on 15 to 18 labels. It compares translated triples on a
line and independent sets on a circle to their exhaustive optima,
replays every proof and checks that raising the result fails verification.
Only the installed CLI is required.

### Minimum covers

Run `nietslov run line-covers --output covers` with the installed CLI.
The [study](line_covers.rs) compares six rectangular covering systems
with direct enumeration of all smaller cardinalities. It replays every
result and rejects a decrease of one. No external dependencies are needed.

### Overlapping partitions

Run `nietslov run block-arrays --output blocks`. The [study](block_arrays.rs)
interleaves the regions and relabels the coordinates. It checks the
recovered counts against independent cell assignments on three systems,
then replays each result and rejects a modified one. The installed CLI
needs no additional dependencies.

### Rules and laws that a question brings

Run `nietslov run given-rules --output rules`. The
[study](given_rules.rs) asks 27 small questions with a table given by rules,
with random unknowns or with a constant term. Each has a control that lists
the objects themselves: falling lists, lists that use every value, pairings
of factors, orders of numbers, signs and moves of a king. Where the solver can
also search the same objects, the study asks for that too and records both
amounts of work. Every proof is replayed within exactly its own work. One
unit less, a reversed list of rules and a changed answer must all fail.

Rules pay off when the lists grow. The three falling lists of two numbers
with the sum 4 take two units either way. For the 23 lists of four numbers
with the sum 10 the search takes 25 units and the table 3. The
3,972,999,029,388 partitions of 200 take 673 units, and no list could reach
them. A law given by its averages helps too. The sixth power of a sum of
eight signs takes 27 units, and 62 when a search draws the signs. The study
needs only the installed CLI.

### Transportation sections

Run `nietslov run margin-volumes --output volumes` from the installed
CLI. The [study](margin_volumes.rs) states a table whose entries count the
whole points in the multiples of a section, and asks for its last difference.
This is the volume in units of the smallest lattice simplex. The control is
inclusion-exclusion on capped simplex sections. The study replays every
result and rejects a changed volume. No extra dependencies are needed.

### Interior cuts in products of chains

Run `nietslov run ideal-layers --output ideals`. The [study](ideal_layers.rs)
builds finite ideals directly by adding one point whose immediate
predecessors are present. It deduplicates sets of points, compares
all sizes from zero through seven in one to four dimensions against
the public measure, replays each result and rejects altered totals.

### Partitions of sparse graphs

Run `nietslov run edge-partitions --output partitions`. The
[study](edge_partitions.rs) lists all subsets of each edge set, tests
which are legal parts, and compares an exhaustive cover count to the
public measure. Replay checks every certificate and rejects altered totals.

### Forbidden relative orders

Run `nietslov run rank-gaps --output orders`. The [study](rank_gaps.rs)
compares the public declaration against direct tests of relative ranks
on every subsequence of every permutation at three sizes. It replays
the certificates and rejects altered totals.

### Paths glued across a cut

Run `nietslov run cycle-seams --output circuits`. The [study](cycle_seams.rs)
checks closed spanning chains on paired rings with varying offsets
between attachments. A direct walk counts both directions from a fixed vertex.
It compares the unoriented count, replays the public certificate and
rejects an altered count.

## Which certificates can Lean check?

```sh
nietslov run lean-exports --output exports
```

No external dependencies. Lean is not needed either. [The study](lean_exports.rs)
solves every worked example of `construct` and `manifest` and every question
in [`examples/`](../examples), replays each certificate natively and asks for
its Lean source. A refusal must contain `no Lean export` or be
`Lean table limit`, and `verify` with the `lean` verifier must repeat it.

It also asks for eleven best values over real unknowns, each with another
kind of proof: another point that is as good, another scale, sorted unknowns,
the sign of a factor, a bound for the divisor, irrational squares, averages
over the best choice, pieces, an inner expression, the widths of a table and
alike unknowns. All of them must have a Lean source, and none may have one
after its value is changed. On b6a2993 all eleven were refused.

| Certificates with Lean source | On b6a2993 | Now |
| --- | ---: | ---: |
| Worked examples | 53 of 67 | 64 of 67 |
| Questions in `examples/` | 116 of 198 | 166 of 210 |

What still has native replay only, with the reason that the refusal gives:

| Reason | Certificates |
| --- | ---: |
| `Lean table limit` | 20 |
| `a search over all whole numbers` | 10 |
| `a question about points as a whole` | 3 |
| `a determinant` (3), `the function gcd` (2), `a quotient` (1) | 6 |
| `a factor of a higher degree` | 2 |
| `several long ranges` | 2 |
| `a bound for alike unknowns with open cases`, `a bound with so many unknowns`, `a bound with sums over all elements`, `turning point`, one each | 4 |

Counts, sums, means and optima over finite lists have a Lean proof if a table
or one of the ways to [count without
one](../docs/reference.md#checking-a-table-in-lean) is small enough. These
kinds came last: joined points and loops, tables given by rules, averages over
random unknowns, sums of fractions, counts up to declared changes, one long
range seen through remainders, images with a finite complement or with
comparisons, colourings and Latin squares by classes of values, and draws
whose teams have given sums.

## Can Lean check a count or an optimum that comes from a table?

```sh
nietslov run table-proofs --output tables
```

Requires Lean 4.37.1 on PATH. No research package.
[The study](table_proofs.rs) asks nine questions with 262,144 to 3.5
billion choices, more than Lean could list. The solver finds the answers
by merging partial choices. Each answer must equal an independent
calculation, replay natively and pass Lean. The Lean statement must be
about [the list of all choices](../docs/reference.md#checking-a-table-in-lean),
and an altered answer must be refused.

| Question | Choices | Independent calculation | Answer |
| --- | ---: | --- | ---: |
| Closed walks of 20 steps on a triangle | 3²⁰ | 2²⁰ + 2 | 1,048,578 |
| Half of 24 positions | 2²⁴ | Binomial coefficient | 2,704,156 |
| Subsets of 1 to 20 adding up to 105 | 2²⁰ | Count by total | 15,272 |
| Remainder 3 modulo 7 of x₁ + 2x₂ + … + 8x₈, digits 0 to 4 | 5⁸ | Count by total | 55,805 |
| Greatest gain from 18 objects in a bag of size 60 | 2¹⁸ | Best gain for each capacity | 86 |
| Most separate positions on a ring of 25 | 2²⁵ | Half of 24 | 12 |
| Mean of the largest of 12 dice | 6¹² | 6 − ∑ₖ₌₁⁵ (k/6)¹² | 12799240637/2176782336 |
| Probability that ten dice add up to 35 | 6¹⁰ | Count by total | 7631/104976 |
| Mean square of a die when eight add up to 28 | 6⁸ | Count by total | 291887/19422 |

All nine pass. On an Apple M1 Max Lean took 2.8 to 3.2 s and up to 611 MB.
About 2.7 s of each check goes into the general theorem, which every file
proves anew. On b6a2993 the same questions took 2.7 to 3.6 s and up to
401 MB, and the mean of the largest die 6.2 s: the kernel now looks through a
list of values once, and calculates with integers in fewer steps. The larger
memory is Lean's own library, which a tactic in the files needs.

On d4f338c none of the nine could be checked. Seven had no export. The
other two were exported as lists of choices, on which Lean gave no answer
in 100 s of CPU time and more than 8 GB. That version did have proofs for
[overlapping sums](#can-overlapping-sums-share-counts-of-continuations),
but about its own program, such as `ways0 = 792`. The proof now says
`output.length = 792` about the list of choices. This costs time. The
seven checks of that study went from 0.1–0.5 s to 2.4–2.9 s.

The study also asks for the 34 positive solutions of a² + b² + c² = 3abc
up to 96. The native search finds them by descent. A table would have to
try 884,736 values for the last variable, so the exporter must refuse it
with `Lean table limit`.

## Can ordinary questions be settled without a special method?

```sh
nietslov run elementary-questions --output questions
```

No external dependencies. [The study](elementary_questions.rs) asks 1,153
questions of the kind found in a first course. Each answer must equal an
independent calculation and replay, an altered answer must fail, and a
search without any budget must find nothing.

| Question | Number | Independent calculation | On d4f338c |
| --- | ---: | --- | ---: |
| Least ax + b/x for x > 0 | 81 | Its square is 4ab | 0 |
| Least x + y for positive x and y with xy = n | 40 | Its square is 4n | 0 |
| Least material for an open box of volume 4k³ | 20 | 12k² | 0 |
| Least and greatest x³ − 3k²x from −2k to 3k | 40 | −2k³ and 18k³ | 0 |
| Least (x − a)²(x − b)² + c | 45 | c | 0 |
| Integer points on ax² + bxy + cy² = n | 297 | List of pairs | 0 |
| Integer points on a circle and a line | 100 | List of pairs | 0 |
| Integer points with x² + y² ≤ n and x < y | 12 | List of pairs | 0 |
| The same with x − x < 1 or x − x > 1 instead of x < y | 24 | List of pairs | 0 |
| Integer points on xy + x − 2y = n | 59 | Divisors of n − 2 | 0 |
| Can ax² + by² equal c for integers x and y? | 399 | Substitution, all residues or a list of pairs | 128 |
| Sum of iᵏ up to n = 3,000 | 16 | Addition | 0 |
| Sum of 1/(i(i + 1)) | 10 | n/(n + 1) | 0 |
| Sum of 1 + 2 + … + i | 10 | n(n + 1)(n + 2)/6 | 0 |

All 1,153 are answered now, by four methods. The
[turning points](../docs/reference.md#one-free-coordinate) of a function
decide its least and greatest values. An equation can
[bound its own solutions](../docs/reference.md#integer-points). A modulus
can exclude them all. A [long sum](../docs/reference.md#long-sums) keeps its
index, so that one formula covers every length, or is added up exactly. Of
the 399 decisions, 166 are solutions, 113 rest on finite ranges and 120 on
the moduli 3, 4, 5, 7, 8 and 9.

Thirteen more questions must stay open and say why. Seven of them have no
answer, such as the least value of 1/x for x > 0 or of x/(x − x). The number
of integer points on a line is infinite. The last five show the limits of
the search. The least y > 0 in x² − 61y² = 1 is 226,153,980. The curve
y² = x³ − 5 has no integer points, since no prime 4k + 3 divides
y² + 4 = x³ − 1. No modulus shows this. The other three need numbers that
are too long for the default budget: a tower b = a³², c = b³², … of eight
unknowns, the 2³¹ factorizations of the product of the first 30 primes,
and the exact total of 1/(i² + 1) up to i = 4,096.

An independent review of the first version found nine defects, which are
fixed. A condition without unknowns, as in the 24 new questions, crashed
the integer search. Long numbers cost no work, so the budget bounded
neither time nor memory: counting the factorizations above used 29 GB
before it was stopped.
Now the work grows with the length of the numbers and is charged before
they are formed. A forged certificate could claim a bound on a quotient
with an identity that ignores the divisor, and a rational unknown could
take an irrational optimum. Both are refused now. The answers of the study
are the same as before the review. Of the 1,129 earlier questions, 98 with
an irrational optimum take four or six more units of work.

The earlier methods still run first. All 1,167 earlier answers to the worked
examples and the [declaration controls](#declaration-controls) keep their
certificate and their work, and the replies are identical byte for byte. Six
polynomial curves that had stayed open are solved. The median CPU time of
seven alternating runs, one process for each batch, on a busy Apple M1 Max:

| Batch | Before | After |
| --- | ---: | ---: |
| 138 worked examples | 0.16 s | 0.16 s |
| 1,043 declaration controls | 5.24 s | 4.92 s |
| [100 impossibility declarations](#shared-integer-impossibility-declarations) | 0.03 s | 0.48 s |

The last row is a regression. None of these declarations has an answer yet,
and the search now spends the whole budget on each. Coming last also costs
the turning points. A question about a rectangle takes about 7,900 of the
16,384 units of work in the default budget, most of them in methods that
fail.

Every answer has a Lean source, which
[the next study](#can-lean-check-the-answers-to-ordinary-questions) checks.
On d3467e4 only the 36 sums had one. Of a sum that is added up while
compiling, Lean sees only the total. The study also requires that an
altered answer has no Lean source, and it reports why an answer has none.

## Can Lean check the answers to ordinary questions?

```sh
nietslov run elementary-lean --output lean
```

Requires Lean 4.37.1 on PATH. No research package.
[The study](elementary_questions.rs) asks the 1,153 questions of
[the previous study](#can-ordinary-questions-be-settled-without-a-special-method)
with the same checks. Then it runs `verify` with the Lean verifier on every
answer that has a Lean source, one check per core. The output holds each
certificate and its Lean file.

| Question | Answers | Lean source on d3467e4 | Lean accepts | Mean | Longest |
| --- | ---: | ---: | ---: | ---: | ---: |
| Least ax + b/x for x > 0 | 81 | 0 | 81 | 4.6 s | 6.8 s |
| Least x + y for positive x and y with xy = n | 40 | 0 | 40 | 5.8 s | 9.0 s |
| Least material for an open box of volume 4k³ | 20 | 0 | 20 | 3.9 s | 6.3 s |
| Least and greatest x³ − 3k²x from −2k to 3k | 40 | 0 | 40 | 3.2 s | 4.9 s |
| Least (x − a)²(x − b)² + c | 45 | 0 | 45 | 3.4 s | 5.2 s |
| Integer points on ax² + bxy + cy² = n | 297 | 0 | 297 | 2.1 s | 4.3 s |
| Integer points on a circle and a line | 100 | 0 | 100 | 1.5 s | 2.0 s |
| Integer points with x² + y² ≤ n and x < y | 12 | 0 | 12 | 2.0 s | 2.7 s |
| The same with x − x < 1 or x − x > 1 instead of x < y | 24 | 0 | 24 | 1.7 s | 2.5 s |
| Integer points on xy + x − 2y = n | 59 | 0 | 59 | 1.5 s | 2.3 s |
| Can ax² + by² equal c for integers x and y? | 399 | 0 | 399 | 1.3 s | 2.1 s |
| Sum of iᵏ up to n = 3,000 | 16 | 16 | 16 | 1.4 s | 1.8 s |
| Sum of 1/(i(i + 1)) | 10 | 10 | 10 | 1.0 s | 1.3 s |
| Sum of 1 + 2 + … + i | 10 | 10 | 10 | 1.2 s | 1.4 s |

Lean accepts all 1,153 answers. On d3467e4 the other 1,117 were refused
with `turning point has no Lean export` (226),
`no Lean export for an integer count` (492),
`no Lean export for model infeasibility` (233) and
`no Lean export for a model witness` (166).

A [turning point](../docs/reference.md#one-free-coordinate) is proved in
every ordered field of characteristic zero, 128 of them at a rational
example and 98 at an irrational one. An
[integer answer](../docs/reference.md#integer-points) is proved over `Int`.
The kernel visits a box whose ranges Lean derives again, every class of a
modulus, or one point. Tests change nine such files, in the value, an end
of its interval, a condition, the example, the objective, the count, a range
of the box, the modulus and the point. Lean rejects all 18 changes. An
altered answer gets no Lean file at all.

The times are those of each `verify`, ten at a time on a busy Apple M1 Max:
244 s for the study and 1,028 s of CPU. Every check starts a new `lean` that
imports `Std`.

Some answers outside the study still have native replay only. A turning
point where the difference from the value vanishes faster than (x − t)², as
for (x² − 2)² at √2, is refused with `turning point has no Lean export`.
Six of the 1,043 [declaration controls](#declaration-controls) ask for the
largest (a − b)² with b = a² − k, a = b² − k and a ≠ b. The equation left
for a has two irrational roots that only a ≠ b excludes, so the proof
divides the equation by a − b first. For k = 1 and 3 Lean now checks the
answer. For k = 2, 4, 5 and 6 only two irrational points remain, and the
refusal stays. A box of more than 16,384 candidates, as for
x² + y² = 20,000, gives `Lean table limit`.

The exports change no reply and no earlier Lean file. Against d3467e4, the
replies to the 1,043 declaration controls, the
[100 impossibility declarations](#shared-integer-impossibility-declarations),
the 154 examples of `src/operations.json` and the 92 commands in the
documentation are identical byte for byte, and so are all 1,071 Lean files
they had. Of the 1,032 certificates among the declaration controls, 922 now
have a Lean file instead of 920. The median CPU time of seven alternating
runs, one process for each batch, on a busy Apple M1 Max:

| Batch | Before | After |
| --- | ---: | ---: |
| `lean_source` for the 1,153 answers of the study | 0.43 s | 0.59 s |
| 1,043 declaration controls | 0.56 s | 0.54 s |
| `elementary-questions` | 2.19 s | 3.09 s |
| `lean-exports` | 0.32 s | 0.32 s |

Before, 1,117 of the 1,153 calls of `lean_source` ended at once with a
refusal. The study takes 0.9 s longer because it now also asks for the
Lean file of every answer and of an altered answer.
