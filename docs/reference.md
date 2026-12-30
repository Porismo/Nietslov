# Nietslov reference

The declaration format, every operation, certificates and limits.

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md)

The [Rust library](../src/lib.rs) exposes typed operations for embedding.
Use `relation::Decoder` for streams, `closure::Explorer` for probes and
`grid::Graph` for repeated address queries. Each keeps state in memory.
Use `nietslov::execute(&request)`
for a single JSON value or `Session::default().execute(&request)` for a
stateful caller. Each returns `Result<serde_json::Value, String>`.

## Calling conventions

- `nietslov describe` and `{"operation":"describe"}` return the installed
  version, revision, protocol and catalog, including required arguments,
  optional arguments and examples.
  Use `nietslov NAME --help` for one operation.
- Pass a JSON argument object to `nietslov NAME` or use `-` for stdin.
  The human shortcuts are `rules`, `examples [NAME]`, `list`,
  `run NAME [--output DIR]`, and
  `decode [ROWS] [--model MODEL] [--relations TABLES] [--live VALUES]`.
- A command that checks supplied evidence prints its verdict and succeeds
  only when `valid` is true. It exits with status 1 when `valid` is false
  or when the check ran out of budget and `valid` is null. This applies to
  `verify` and to replays with `exclusion`, `induce`, `transfer`,
  `blindspots` and `necessity`. Errors also exit with status 1. They leave
  stdout empty and write to stderr. Null evidence is an error and never
  starts a search. Omit `proof`, `model`, `link` or `audit` to search. In
  Python, `None` counts as omitted.
- `nietslov agent` reads one JSON object with an `operation` field and the
  named arguments. It writes one JSON object with `ok` and `result`, or
  `ok: false` and a string `error` with a nonzero exit status.
- `nietslov agent --jsonl` reads and flushes one JSON object per line.
  Errors are reported per request. A malformed line leaves the session
  available for the next request. Close stdin to end the session.
- Use zero-based indices, exact integer literals and strings such as
  `"1/3"`. Preserve arbitrary-precision integers when parsing JSON.
  Rational weights are returned as strings. Unknown arguments are errors.
  In relation rows only ASCII digit strings identify numbered sites.
  Other names, including Unicode digits, identify hidden variables.
  Two keys that name the same site are an error.

### Incomplete searches

An incomplete search leaves the question open. Keep any independently
verified evidence. Never infer absence or uniqueness from exhaustion.
For discovery requests, check the operation's own completion signal.

| Operations | Inconclusive signal |
| --- | --- |
| `questions`, `affine`, `spectrum`, `necessity`, `blindspots`, `transfer`, `renewal`, `induce` | `finished: false` |
| `index` | `stats.finished: false` |
| `closure` | `probe.status: "exhausted"` |
| `construct`, `exclusion` | `status: "unknown"` |
| `reduce` | `finished: false` means an incomplete range. `status: "unknown"` means no certificate was found. |
| `certify` | The error `search inconclusive` reports an unfinished search. |

In the agent response, `ok` describes request execution. Check the result
even when it is true. For a single request the agent's exit status follows
`ok`, so checking a rejected certificate still exits with zero there. Handle
other errors separately. An unsupported `construct` reading can also return
`unknown`. Inspect its `reason` before increasing a budget.

## Operations

| Operation | Arguments | Result |
| --- | --- | --- |
| `describe` | Optional `name` | Complete operation catalog or one specification. |
| `rules` | None | Every [general rule](#the-rules-of-the-search) of the search with one line on what it does. |
| `examples` | Optional `name` | Names and titles of the [worked examples](../experiments/README.md#worked-examples), or one of them with its request, its answer and its changed versions. |
| `list` | None | Experiment names, questions and requirements. |
| `run` | `name`, optional `output` | Recomputed report and optional evidence in a new directory. |
| `spectrum` | `system`, optional `answers`, `budget` | [Discover a common domain](#discovering-a-common-domain), its values and possible zero tests. |
| `questions` | `polynomials`, optional `budget`, or `certificate` and `answers` | [Discover which zero tests suffice](#discovering-relations-between-questions) or complete partial answers. |
| `reduce` | `branches`, `through`, `depth`, optional `extra`, `budget`, or `certificate` and `starts` | [Discover or apply reductions](#reducing-whole-progressions) to smaller starts. |
| `compile_manifest` | `manifest`, optional `budget` | Inspect [compiled mathematics and coordinate bindings](#problem-manifests) without search |
| `manifest` | `manifest`, optional `budget` | Search the same formal declaration and return the proof when found |
| `construct` | `problem`, optional `budget`, `strategy` | [Exact result](#asking-for-a-mathematical-result) for text, [unknown polynomial](#unknown-polynomial-functions) for operators or [infinite family](#discovering-infinite-families) for power sums. Includes evidence or an inconclusive outcome. |
| `certify` | `seeds`, `updates`, `target`, optional `budget` | A [portable limit certificate](#portable-certificates). |
| `verify` | `certificate`, optional `verifier` | Checked problem, verifier (`native` by default or `lean`) and `valid`. |
| `lean_source` | `certificate` | Self-contained Lean source string. |
| `decode` | `observations`, `sites` or `model`, optional `relations`, `live` | Model, optional live reconstruction, rejected readings and explanations. |
| `sweep` | `factors` or `model="current"`, optional `observations`, `objective`, `column` | Count compatible hypotheses, choose a probe and recover the predictions. |
| `successor_sweep` | `sites`, optional `observations`, `objective`, `probes` | Count distinct reachability behaviors and choose a seed. |
| `closure` | `sites` or `model="current"`, optional `observations`, `queries`, `budget` | Exact bounds, settled reading verdicts and the next distinguishing probe. |
| `matches` | `terms`, `values` | Whether a reading contains all the supplied conflict terms. |
| `factor` | `rows`, optional `queries`, `modulus` | Earliest independent row indices, reconstruction weights and coordinates for each query. Rational rows can split by disjoint column support. Queries may span blocks. A query outside the span gives `null`. Supply a prime modulus for integer rows over a finite field. |
| `nullspace` | `rows` | Pivot and free columns, with one rational solution to the homogeneous system per free column. |
| `binary_span` | `rows` of nonnegative integers | Echelon basis over GF(2), keyed by leading bit. Each integer encodes one row. |
| `join` | `sites`, `tables` as for `decode` | All distinct compatible assignments including hidden variables. |
| `supports` | `rows`, `lower`, optional `upper` | All sets of selected columns whose row sums meet the inclusive bounds. Nonnegative integers only. Omitting `upper` asks for equality. |
| `reachable` | adjacency lists `graph`, `starts`, optional `allowed` | Reachable states and corresponding minimum edge distances within the allowed states. |
| `cycles` | `successor`, one destination per state | Each recurrent cycle of the finite function once. |
| `affine` | `seeds`, `updates`, `below`, optional `budget` | Minimal machine, start indices and reachable intervals for integer arithmetic. |
| `exclusion` | `seeds`, `updates`, optional `target`, `budget` or `proof` | Discover excluded residue classes or check a specific target under rational affine actions. |
| `interactions` | `trials` | Ask for a missing observation or infer a predictive machine and action effects from repeatable trials. |
| `renewal` | `readings`, optional `attempts`, `budget` | Recover trials from a single history, test arbitrary repetition and plan the next probe and return where supported. |
| `transfer` | `systems`, optional `budget` or `link` | Find shared measurements and action translations, or check a proposed link. |
| `blindspots` | `systems`, optional `budget`, `audit` | Detect actions that transfer measurements conflate. Recover their effects or give an obstruction. |
| `necessity` | `system`, optional `budget`, `proof` | Discover which differences imply others, find erasing continuations or check the result. |
| `induce` | `readings`, optional `queries`, `budget` or `model` | Infer state and action assignments together or check an explanation against the record. |
| `history` | `machine` with `start`, `next` and `out`, optional `words` | Actions that can be kept as a set, behavior classes, witnesses and replayable records. |
| `distinguish` | `left`, `right`, each with `start`, transition rows `next` and state labels `out` | A shortest sequence of input indices separating the machines. An empty sequence separates their initial states. Equivalent machines give `null`. |
| `normalize` | `bounds`, `expr` | Lowered expression and primitive polynomial as exponent and coefficient pairs. |
| `index` | `bounds`, `expr`, optional `order`, `budget`, `trace` | A counted decision graph for `expr >= 0`, statistics and optional interval trace. Budget exhaustion returns a null graph with `finished=false`. |
| `prepare` | `graph` | Validate a serialized graph and retain it. Return dimensions and count. |
| `access` | `graph` and one of `point`, `address`, `project` or `queries` | Rank, unrank, or count and optimize under fixed coordinates. A batch returns answers in order. |

## Discovering the state space

```sh
nietslov affine '{"seeds":[0],"updates":[[3,0],[3,1]],"below":[1,64]}'
```

Each action `[a,b]` replaces x with ax + b. Outputs are the truth values of
x < t in the order of the thresholds in `below`. All numbers are exact
nonnegative integers. The example asks whether x is zero and whether it is
below 64. The engine discovers six reachable states. Give the returned
`machine` directly to `history` or `distinguish`.

State i represents a half-open interval `intervals[i]`, with a null upper
endpoint for an unbounded interval. Some intervals may contain integers
that no input produces. Intervals unreachable from every seed are omitted.
`starts` gives the state of each seed. The first is `machine.start`.

`budget` limits the number of intervals before unreachable ones are
dropped. The default is 65,536. On exhaustion the engine returns
`finished=false` and a null machine. In Rust, `affine::discover` returns
`Ok(None)` in this case. Python exposes `nietslov.affine` with the CLI
argument names. See [the derivation and controls](../experiments/README.md#when-does-unbounded-arithmetic-have-a-finite-description).

## Discovering a common domain

```sh
nietslov spectrum '{"system":[[0,0,0],[1,0,0],[0,2,0],[1,2,0]],"answers":[[true,null,null],[true,true,null]]}'
```

Supply a complete finite deterministic system. Rows are states, columns
are 1 to 64 unnamed actions, and entries are zero-based destination states.
There is no designated initial state. The indices have no arithmetic
meaning. The default budget of 67,108,864 work units covers exploration
and reduction. There can be exponentially many effects. The product table
alone takes quadratic space in their count. Exhaustion returns
`finished: false` and a null spectrum.

The `spectrum` lists one shortest word per effect in `words`, starting
with the empty word. Two words agree if they end at the same state from
every start. Row i of `next` gives the effects of appending each action
to word i. Use `next[0]` for the supplied actions.

A context is the set of effects reachable from one effect by appending
arbitrary words. Each retained context is a `point` at which all the words
can be evaluated. A word's local value is the transformation it induces
on that context. The `values` array names each transformation by the first
effect that realizes it. These names are local to the point.

- `separates` gives two effects with different values here that agree on
  every strictly smaller context contained here. Discarding contexts
  without such a pair preserves all differences. Agreement on the retained
  contexts implies agreement on every context by induction on size. The
  context of the empty word contains every effect.
- `absorber` is the local value unchanged by every prefix and suffix,
  or null. Two such values would both equal their product.
- `vanishing` lists the values that send the entire context into the union
  of its strict subcontexts. This removes precisely the possibility of
  returning to a generator of this context after some prefix, the word
  and some suffix. Restricted to the part outside those subcontexts,
  such words all induce the empty partial function, a two-sided zero.
  They can still have different consequences further down.

Only a nonempty domain with a vanishing value at every point produces
`questions`. These include a Boolean profile per point and the same
`rules`, `basis` and `decoders` as [polynomial questions](#discovering-relations-between-questions).
True means the action vanishes at that point. With optional `answers`,
each partial row concerns one unknown point shared by all columns.
The example returns `[[true,false,true],null]`. A null cell is ambiguous,
a null row is inconsistent. A null top-level `answers` means no batch
was supplied or no common test was available.

The resulting domain describes observable distinctions in this system.
It can have nested points and need not recover a unique hidden mechanism,
numerical labels or a polynomial formula.

Rust exposes `transfer::spectrum::discover` and `Spectrum::apply`.
The latter requires a discovered question set. Python exposes
`nietslov.spectrum(system, budget=None, answers=None)`.

## Discovering relations between questions

```sh
nietslov questions '{"polynomials":[[-6,-1,1],[-2,1,1],[6,-5,-2,1]]}'
nietslov run questions --output questions
nietslov verify --verifier lean - < questions/certificate.json
```

Supply 1 to 64 integer polynomials in one variable, constant term first.
Use `[0]` for zero and omit trailing zeros. Each column asks whether its
polynomial vanishes at the same unknown complex number. Indices start at
zero. Discovery takes no sample points, proposed pairings or target column.
The default work budget is 4,194,304. Search can be exponential. Exhaustion
returns `finished: false` and a null certificate, leaving the question open.

On success the `nietslov/questions/v1` certificate contains the input and
a witness. Its `factors` are pairwise coprime and need not be irreducible.
The result lists their indices with multiplicity in `parts`. Each
`profiles` row gives all answers together, first away from every root,
then at a root of each factor in order. Rows can repeat.

- `rules` lists every smallest set of other columns determining each
  target. A target with no such set has no entry. The target is true
  exactly for the patterns in `positive`, in `sources` order, on realizable
  inputs. In the example, columns 0 and 1 determine column 2 by inclusive OR.
- `basis` is one smallest subset determining all columns together. Its
  `decoders` recover each omitted column directly. Individually shortest
  rules can be circular, so these decoders may use more sources.

Call `questions` again with `certificate` and `answers`, one row per query.
Use true, false or null for each column. Replay fills every forced cell.
A null cell remains ambiguous. A null row means no input fits. For the
three polynomials above, `[null,true,null]` yields `[null,true,true]`,
while `[false,false,true]` yields a null row.

Native verification checks exact division, coprimality, the rules on all
profiles and recovery from the basis. Lean 4.37.1 proves the polynomial
identities and each stated equivalence for every input in a field of
characteristic zero. Neither verifier repeats the minimization or checks
that all shortest rules were listed. A smaller domain can admit more rules.
Compare the certificate's `problem` with the intended input.

Rust exposes `questions::discover`, `Certificate::{apply,verify,lean_source}`,
`wire::{question_certificate,parse_questions}` and `lean::verify_questions`.
Python exposes `nietslov.questions` with the same argument names as the CLI.

## Reducing whole progressions

This search belongs to the studies. A build without the `research` feature
does not have it.

```sh
nietslov reduce '{"branches":[[1,0],[3,2]],"through":100,"depth":24,"extra":24}'
nietslov run reductions --output reductions
nietslov verify --verifier native - < reductions/certificate.json
nietslov verify --verifier lean - < reductions/certificate.json
```

A table of d branches defines one deterministic update on nonnegative
integers. Entry r is a pair [p,q] sending d·k+r to p·k+q. The example
halves even numbers and sends odd numbers to (3x+1)/2.

Search positive starts in order from 1 to `through` inclusive (at least 2).
The first is a reference. A `drop` means the path reaches a strictly
smaller positive number within `depth` steps. Otherwise, try the earliest
meeting of the current path at step a ≤ depth with a smaller start's
path at step b ≤ a + extra. Both counts can be zero. Prefer the least b,
then the least smaller start. The engine attempts to extend this meeting
to a whole progression. It can miss alternatives if the extension fails.

`extra` defaults to zero. The sum of both allowances cannot exceed 256.
Branch entries, sampled states and starts must fit unsigned 64-bit integers.
An overflowing sample is an error. The optional `budget` counts visited
states (default 8,000,000). On exhaustion `finished=false` and `through`
names the last fully processed start, or zero. `work` includes partial
work. The completed starts after 1 divide into `drops`, `reduced` and
the `unresolved` list. A `found` result includes a nonempty certificate.
`unknown` means this search found no rules. Neither verdict settles the
remaining starts.

Each rule in `nietslov/reduction/v1` contains `steps` [a,b], `bases`
[c,f] and `strides` [D,E]. For every integer t ≥ 0, the positive start
Et+f is strictly smaller than Dt+c and their paths meet after b and a
steps respectively. This transfers properties of their common future.
A property of their earlier histories may differ.

For example, one rule from starts through 100 pairs 256t+63 with
192t+47. Apply just that rule to two new starts without searching again.

```sh
nietslov reduce '{"certificate":{"schema":"nietslov/reduction/v1","problem":{"branches":[[1,0],[3,2]]},"witness":{"rules":[{"steps":[8,6],"bases":[63,47],"strides":[256,192]}]}},"starts":[319,320]}'
```

This returns `[[0,239],null]`. The engine checks the certificate once,
then returns the first matching rule index and smaller start, or null.
Compare the certificate's branch table with the intended system.
`verify` and `lean_source` also accept the same certificate. The native
checker and Lean both propagate the two progressions exactly. Lean proves
the property for every t. Invalid evidence cannot be exported as a proof.

Rust callers use `reduction::{discover,Certificate}` and `verify_reduction`,
`reduction_certificate` and `parse_reduction` in `experiments::tools`.
The Python binding exposes `nietslov.reduce` with the same argument names.

## Unknown polynomial functions

Use `operator::discover(&problem, budget)` or send the `operator_example`
from `nietslov describe construct` to `nietslov agent`. The unknown f is a
polynomial over the rationals. A term with weight a, shift h and derivative
order r means a times the rth derivative of f evaluated at x + h.

- `operator` sums terms. The sum must equal `rhs` identically. Give
  1 to 12 ordinary polynomial coefficients in ascending order.
- `given` optionally lists equalities. Each has `terms` and `value`.
  Evaluate the sum of those terms at x = 0. `find` is a list of terms
  evaluated the same way.
- Supply weights, shifts, coefficients and values as integer or fraction
  strings up to 48 bytes each. A shift defaults to zero. A derivative
  order is an integer from 0 to 12 and defaults to zero. Each sum has
  1 to 8 terms. Supply up to 8 givens. Omit `strategy`.

For f(x+1) − f(x) = 2x + 1, the constant in f is free. Ask for
f(2) − f(0) and the result is 4. Remove the second term of `find` and
the result is `unknown`.

```sh
nietslov construct '{"problem":{"operator":[{"weight":"1","shift":"1"},{"weight":"-1"}],"rhs":["1","2"],"find":[{"weight":"1","shift":"2"},{"weight":"-1"}]}}'
```

The certificate `nietslov/polynomial-operator/v1` contains the problem,
one witness in ordinary ascending coefficients, the common value,
the first nonzero operator order k and reconstruction weights.
In Taylor coordinates uᵢ = f⁽ⁱ⁾(0), a term contributes a·hⁱ⁻ʳ/(i−r)!
at i ≥ r and zero below. Call the summed row m. Row j of the identity
has j leading zeros followed by m and equals j! times coefficient j
of the right side. If the last nonzero u is at d ≥ k, row d−k gives
mₖ·u_d ≠ 0. This proves a finite bound on every admissible polynomial.

Let b be the length of the right side after trimming trailing zeros.
The engine uses n = k + b coordinates, taking b = 1 when both k and b
are zero. The weights express the target as a combination of the b
identity rows followed by the givens. Verification checks that identity
and the witness without searching. The exported Lean theorem quantifies
over all finitely supported rational Taylor sequences.

The default budget is 16,384 entries. With g givens and r coordinates used by the
identity, givens or observation, the factorization costs r·(b + g + r + 1)
with a minimum cost of one. The witness retains all n coefficients,
filling unused positions with zeros. The engine declines if no leading
order is found through 12, r exceeds 12, the budget is insufficient, the
conditions conflict, the target varies, or any result rational exceeds
4,096 bytes.

## Problem manifests

A caller owns the transcription. Declare the mathematical objects,
domains, relations and one goal. Keep source prose, answer keys, proofs
and search instructions outside the declaration. An unknown field, a
`statement` field or a missing goal is an error. This deliberately ends
support for the earlier statement-only and mixed documents. For an
existing formal document, store any source statement separately. For
a prose-only input, write and review the mathematics before solving.
Retain the original release for historical statement certificates.

### Calling the compiler

```sh
nietslov describe manifest
nietslov compile_manifest problem.yaml
nietslov manifest problem.yaml --budget 16384
echo '{"operation":"compile_manifest","manifest":{"version":1,"goal":{"evaluate":"7*13"}}}' | nietslov agent --jsonl
```

The two operations accept the same document. Only the CLI reads files,
including `-` for stdin. An agent passes a JSON object or a YAML/JSON
document string. `describe` supplies the generated structural schema and
runnable examples. The compiler checks the mathematical bindings. The
optional search budget belongs to the outer request. To reproduce an
evaluation save the exact document, revision from `describe`, budget,
result and verification response.

`compile_manifest` returns the normalized manifest, `compiled` and
`coordinates`. Each coordinate records an object, its integer indices
and the generated symbol. Symmetric entries can share a symbol. Entries
describe coordinate expansion before further algebraic reductions.
Specialized solvers such as formal power series have no such expansion.
Inspection makes no claim about existence or solvability.

```yaml
version: 1
given: {I: 1..n, n: 4, colors: [1, 2]}
unknowns:
  c: {type: function, from: I, to: colors}
constraints:
  - forall: {a: I, b: I}
    where: a+b <= n
    require: not all_equal(c(a), c(b), c(a+b))
goal: {count: c}
```

Two colorings satisfy this condition. Repeated summands are allowed.
The compiler creates the coordinates, substitutes exact indices, removes
duplicate tests and chooses the native problem form. It can produce a
valid problem beyond the current search limits. Check `status` and
`reason` and retain `compiled` even for an inconclusive search.

- Give integer constants, rational strings such as `"-1/3"`, inclusive
  ranges or lists of integers. Lists retain repeated sampling positions.
  Index sets require distinct entries. Named constants can be used in range
  endpoints. Names start with an ASCII letter, use letters, digits and
  underscores and have at most 24 characters.
- A scalar unknown takes a finite domain, `real`, `positive`, `nonnegative`,
  `integer`, `natural` (includes zero) or `positive_integer`. Functions
  take one or several index sets, such as `from: [I, J]` with `m(i,j)`.
  Finite choices are independent by default. Function field `sampling`
  can request `draw` for ordered sampling without replacement or `pick`
  for subsets in increasing source position order.
- Use explicit `+ - * / ^`, parentheses, comparisons `= != < <= > >=`,
  `all_different(...)`, `not all_equal(...)` and indexed expressions such
  as `"sum(i in I: c(i)^2)"` and `"product(i in I: c(i))"`. A condition
  is a comparison or a quantified `require`. The optional `where` filters
  indices by comparisons joined with `&`. Index arithmetic is checked
  signed 64-bit arithmetic with exact division, positive modulus `%` and
  nonnegative whole powers, as in `(i-j)^2*(k-l)^2=4`. A range can depend
  on the indices before it. A sum over no indices is 0 and a product 1.
  A least or greatest value needs at least one index.
  Unknown-dependent indices, shadowing and a `forall` that covers nothing
  fail.
- Use `evaluate` for a closed expression such as a [long sum](#long-sums),
  `find` for a determined value, `minimum` or `maximum` for optimization.
  Finite spaces also accept `minimizer`, `maximizer`, `sum`,
  `expectation`, `probability` and `count`. Count `all` or name the only
  unknown. Integer unknowns admit a count if the constraints
  [bound them](#integer-points). Real equations on single-letter variables
  accept `image` of an expression and `solve` for the sole variable or `all`.
- Version 1 rejects mixed finite and unbounded domains. Up to eight
  indices per binder, 4,096 coordinates and 2 MiB of compiled text are
  allowed, subject to expansion and native solver limits. Invalid
  declarations return errors. Search can return `unknown`. Budget follows
  `construct`. There is no strategy, result or proof field in the input.

### Impossibility over integers

Use the same version 1 declaration in Nietslov and Adynatos.

```yaml
version: 1
unknowns: {x: integer, y: integer}
constraints: ["x+y=7", "x-y=2"]
goal: {impossible: true}
```

Ask whether **no** assignment satisfies every constraint. Supply at least
one scalar unknown and one constraint. Nietslov accepts `integer`, `natural`,
`positive_integer` and finite integer domains under its usual domain rules.
For polynomial equations, a guard such as `not (x=0 and y=0)` excludes
the simultaneous zero. It compiles to a nonzero sum of squared differences.

The `manifest` result includes `impossible`. A certified contradiction or
zero finite count gives `true`. A checked witness or positive finite count
gives `false`. An inconclusive search gives `null`, status `unknown` and
no certificate. In Rust, use `Discovery::impossible()`. Replay with
`verify` against the original declaration. Unbounded model certificates
use native replay. Each engine runs its own search and verifier.

### Integer points

```sh
nietslov describe manifest | jq '.integer_points_example' | nietslov agent
nietslov construct '{"problem":"Model integer x,y,z; x^3+y^3+z^3=4; impossible"}'
nietslov construct '{"problem":"Model natural x,y; x^2+y^2<=10; x<y; count"}'
```

```yaml
version: 1
unknowns: {x: integer, y: integer}
constraints: ["x^2+x*y+3*y^2=59"]
goal: {count: all}
```

Four pairs satisfy this equation. The unknowns can be `integer`, `natural`
or `positive_integer`. Constraints are equations, comparisons and
exclusions between polynomials with integer or rational coefficients.
`all_different(x,y,z)` excludes equal values in every pair.

A count needs a finite range for every unknown whose value is not already
fixed by the others. The solver removes unknowns through affine equations and
takes ranges from completed squares and from the least values of the other
terms. An equation with two unknowns that splits into two linear factors
gives one candidate for every divisor of its constant. The solver then runs
through the ranges and solves the equations for the remaining unknowns.
Without a finite range, a count is 0 if some modulus excludes every
assignment. Otherwise it stays open with the reason
`no certified finite bound`.

Arithmetic on long numbers costs work that grows with their length, so the
budget also bounds time and memory. The work is charged before such a
number is formed. A range end longer than
16,384 bits counts as absent, and a substitution that grows past 4,096 terms
is dropped. Both only widen the ranges.

The goal `impossible` uses the same search. It looks at the points nearest
to zero, then for a modulus, then further out. A found point is the
certificate. If there is none, `composition.plan` names the proof:

| Plan | Native replay |
|---|---|
| `integer_range` | Derives the ranges again and visits every candidate. |
| `{"residues":{"modulus":9}}` | Substitutes every residue class into the equations. |

The second command above gives the modulus 9. Beyond finite boxes and single
residue moduli, three general integer rules close unbounded linear and
Diophantine problems:

- **`integer-program` (`projection.milp`)**: Exact rational simplex with
  row-GCD lattice checks, Chvátal-Gomory integrality cuts, and branch-and-bound
  certifies unbounded integer and mixed-integer `minimum`, `maximum`,
  `determine`, and `impossible` goals (including integrality gaps where real
  relaxations fail). Pure-integer MILP certificates export standalone Lean
  4.37.1 proofs (`omega` + branch splits).
- **`binary-quadratic` (`projection.diophantine`, `PellPeriod`)**: Exact
  continued-fraction period analysis of `sqrt(D)` for binary quadratic integer
  equations (`D = b^2 - 4ac > 0` non-square) extracts huge fundamental
  witnesses (such as `x^2 - 61*y^2 = 1` with `y = 226153980`, or `D = 109`
  with 15-digit `x`) and proves impossibility via Lagrange's theorem whenever
  `0 < |N| < sqrt(D)` is absent from the convergent norms.
- **`local-obstruction` (`projection.diophantine`, `Hensel` and `Jacobi`)**:
  Projective and inhomogeneous prime-power Hensel lifting (`mod p^k`,
  excluding the origin on homogeneous systems with a `!= 0` origin guard) and
  ternary conic quadratic-reciprocity obstructions on completed-square
  identities `scale(t) * f(x) == A(t)*U(x)^2 + B(t)*V(x)^2 + C(t)*W(x)^2`
  refute Mordell curves and Diophantine surfaces that have solutions modulo
  every modulus. Every certificate replays independently without search.
- **`cell-projection` (`projection.cad`)**: Exact two-dimensional Collins
  Cylindrical Algebraic Decomposition eliminates `forall x [where ...]: ...`
  and `exists x [where ...]: ...` clauses over a single real parameter (in
  both `Model` and real-quantified `manifest` declarations). Bareiss
  fraction-free Sylvester resultants, discriminants, and exact algebraic fiber
  sign evaluation certify `impossible`, `find`, `minimum`, `maximum`,
  `infimum`, and `supremum` goals (returning `Answer::LimitBound` when a
  1D or quantified bound is approached without attainment).
- **`telescoping` (`Answer::ClosedSum` and `Answer::ClosedSequence`)**:
  Exact Gosper hypergeometric telescoping (`Sum EXPR for i=A..B` for rational,
  exponential-polynomial, and factorial summands) and C-finite linear
  recurrence closed forms (`Recurrence a(0)=..., a(1)=...; a(n)=... [; at n=K]`
  over `Q` and quadratic extensions `Q(sqrt(d))`). Certificates verify the
  telescoping or recurrence identities algebraically without search and export
  standalone Lean 4.37.1 inductive proofs for rational/exponential-polynomial
  sums and rational-root recurrences.

The order of the steps does not depend on the budget, so the reported `work`
is enough to repeat an answer. `Count EQUATIONS over nonnegative integers`
keeps its [finite index and its Lean proof](#integer-domains) where that
index applies.

The goal `impossible` also works over `real`, `nonnegative`, and `positive`
unknowns (in both `Model` and `manifest`). When a real feasible point is found,
it is returned as `witness` and checked directly. Otherwise the rule
`refutation` searches for a Positivstellensatz certificate proving
`−1 = squares + equations` (introducing Rabinowitsch inverses for `!=` and
strict `>` rows when needed), stored in `projection.identity`. The rule
`grobner` complements it with an exact graded reverse lexicographic Gröbner
basis (Gebauer-Möller criteria and lazy exact cofactor reconstruction) and
Rouillier Rational Univariate Representation (RUR): it certifies Hilbert
Nullstellensatz refutations (`1 = sum h_i g_i`, exported as pure-equation
`Squares` proofs to Lean 4.37.1), multivariate `Determine` and `Image`
eliminations beyond lex limits, complete real solution sets of zero-dimensional
multivariate polynomial systems (`Solve ... over the reals` and real/positive
`manifest` `goal: {solve: all}`, returning lexicographically sorted exact
`real_points` with `projection.rur` and Lean 4.37.1 proofs for rational and
empty solution sets), and compact smooth equality-constrained multivariate KKT
critical-point extrema (`projection.kkt`). The same rule `refutation`
also proves real-nonzero divisors (such as `a^2 + b^2 != 0` under `a*b != 0`)
and exports polynomial refutations and refuted divisors to Lean 4.37.1. Real
models also support exact algebraic lifting (rule `lift`) of `sqrt` (on
provably nonnegative radicands), `abs`, `min`, `max`, and pure `sin`/`cos`/`tan`
or `exp` variables via polynomial auxiliary relations and verified `atan2(s, c)`
or `ln(u)` witnesses.

`lean_source` exports the other counts, exclusions and points when every
unknown is an integer and every equation and condition has integer
coefficients. The theorem states the declared conditions over `Int`, with
0 ≤ x for an unknown that is counted from zero. A count names a list of
points without repeats, of the claimed length, that holds exactly the
solutions. An exclusion states that no integer point meets the conditions.
Lean proves every range again from the completed squares, the least values
of the other terms, the linear conditions and the divisors of a factored
equation. An unknown that an equation determines is solved, and the kernel
visits every candidate for the others. A residue proof writes each unknown
as r + m·q and checks every class of r. A point is checked by substitution,
over the rationals if some unknown is not an integer. More than 16,384
candidates or classes, or more than 1,024 points, give `Lean table limit`.
A condition that an expression other than an unknown is an integer has no
Lean export.

### Complete solution sets

Use `goal: {solve: all}` to request every assignment. For a single
unknown you can also name it. The two examples run through the agent.

```sh
nietslov describe manifest | jq '.integer_solutions_example' | nietslov agent
nietslov describe manifest | jq '.finite_solutions_example' | nietslov agent
```

```yaml
version: 1
unknowns: {x: integer}
constraints: ["x^2=9"]
goal: {solve: all}
```

The `integer_roots` answer has `variable: x` and `values: ["-3","3"]`.
Values are distinct, sorted decimal integers. The accompanying linear
factors retain multiplicity and nonintegral roots for replay. This route
accepts one polynomial equation in a single letter with integer sums,
products and powers of degree 1 through 64. If irrational or complex
roots are left, `rest` holds the coefficients of the remaining factor
from the constant upwards. No integer makes it zero, because it keeps one
sign between the integers around its real roots. So `2*x=3` and `x^2=2`
both have a certified empty list, and `(x-1)*(x^2-2)=0` has the value 1.

```yaml
version: 1
unknowns: {x: 0..2, y: 0..2}
constraints: ["x+y=2"]
goal: {solve: all}
```

The `points` answer has `variables: [x,y]` and
`points: [[0,2],[1,1],[2,0]]`. Read coordinates in the returned variable
order. This route handles polynomial equalities covering all single-letter
scalars on a common `0..N` range, or natural numbers when the equations
prove sufficient bounds. The native list limit is 256 points.
An unsupported declaration, a larger set or a budget stop never produces
a partial list labelled complete.

One returned assignment witnesses existence. Where `count: all` applies,
a positive count proves existence and a count of one proves uniqueness.
To prove a universal claim, retain the premises and count assignments
satisfying the negation when expressible. Zero counterexamples suffice,
even when the premises have no solutions. Check the original count as
well if nonemptiness matters. `find` requests a fixed value across the
solutions. It does not choose an arbitrary witness.

### More mathematical objects

The compiler uses each object's domain, shape and goal together.
Inspect any declaration with `compile_manifest` before spending a search
budget. For example, both occurrences of a symmetric matrix entry name
the same coordinate.

```yaml
version: 1
unknowns:
  A: {type: matrix, rows: 2, columns: 2, domain: real, symmetric: true}
constraints: ["trace(A)=5", "det(A)=6"]
goal: {find: "trace(A^2)"}
```

| Declaration inside `unknowns` | Mathematical contract |
|---|---|
| `M: {type: matrix, rows: 2, columns: 3, domain: real}` | Entries `M(i,j)` start at 1. Set `symmetric: true` only for square matrices. |
| `v: {type: vectors, count: 4, dimension: 3}` | Real vectors indexed from 1. Use `dot(v(i),v(j))` or `distance2(v(i),v(j))`. |
| `p: {type: polynomial, field: real, max_degree: 3}` | `max_degree` is an upper bound. `degree` requires a nonzero leading coefficient. Use one of the two. |
| `p: {type: polynomial, field: rational}` | With no degree bound, use a linear polynomial identity and a value observation. |
| `T: {type: series, variable: z}` | Supply the series relation and its constant term. Ask for a coefficient. |
| `a: {type: sequence, domain: integer, initial: [2,3], index: n, rule: "a(n+2)=a(n+1)+a(n)"}` | Supply the initialized prefix and recurrence. Use `find` with an indexed observation. |

For a fixed table use `given: {W: {entries: [[1,2],[3,4]]}}` and refer
to `W(i,j)`. For an image of rational scalars, declare the coordinates
as `rational`. A finite image requires completeness over the
reals and a rational witness for each value. It can therefore stop without
a result even if the rational image is finite.

For **one rational variable**, combine a polynomial equation with
polynomial comparisons `<`, `<=`, `>`, `>=` or `!=` in `constraints`.
Native replay proves the finite coordinate cover in `projection.preimages`,
including rejected roots. A factor without a real root is dropped after an
exact count of its real roots.
Replay tests every condition exactly and evaluates
the polynomial target on the surviving coordinates. It sorts distinct
outputs and keeps the first surviving witness for each. The result can be
empty. An unresolved cover stays unknown. The eight-condition limit covers
equations and comparisons together.

The Lean theorem gives a solution for each output and says that no solution
in any ordered field has another one. That a factor has no root is proved on
pieces of the line. Written in the distances from both ends of its piece, the
factor has no negative coefficient there.

```sh
nietslov describe manifest | jq '.guarded_image_example' | nietslov agent
```

An image of a single coordinate can also be cofinite. The answer
`{"kind":"cofinite","excluded":["-3"]}` denotes the declared field
minus −3. An empty exclusion list denotes the whole field. Native replay
checks independent equations A(t)u + B(t) = 0, each with a separate
auxiliary u. It verifies a complete rational split of A and excludes
exactly its roots where B is nonzero. A common root leaves u free.
Repeated exclusions occur only once, in increasing order. Unresolved
factors or shared auxiliary coordinates do not establish this result.
The Lean theorem says for every field that contains the rational numbers that
exactly the values outside the list are observed.

```sh
nietslov describe manifest | jq '.cofinite_image_example' | nietslov agent
```

For polynomial images, the engine can use wider rational
witnesses at low degree. Above 128 bits, the component width times
the largest monomial degree must fit 8,192 bits, with the usual 1,024-bit
ceiling per numerator and denominator. Discovery checks the elimination
basis. Replay checks the original generators. Both check guards and the
target, charge additional work for wider arithmetic and require exact
substitution.

```sh
nietslov describe manifest | jq '.wide_witness_example' | nietslov agent
```

When an image exceeds the ordinary expression limit, the reader can
evaluate parenthesized groups containing no unknowns as exact rational
coefficients. Identical groups within an equation share the evaluation.
Use a named definition to keep repeated mathematics readable.

```sh
nietslov describe manifest | jq '.image_coefficients_example' | nietslov agent
```

The example gives `["-4/3","4/3"]`. The expanded problem stays in the
certificate. Replay rebuilds the coefficients and checks the full image.
Each closed group must be defined, even under multiplication by zero.
The remaining expression must fit the ordinary size and depth limits.
An `expression limit` leaves the result `unknown`.

The [declaration controls](../experiments/declarations/) contain complete
examples for individual object types. Only the `manifest` member of a
control is input. Reserved names include domain names, operators, native
keywords and functions such as `sum`, `total`, `min` and `avg`.

### Ordered entries

Use `strictly_increasing`, `strictly_decreasing`, `nondecreasing` or
`nonincreasing` with two or more entries. The compiler compares
neighbors in the supplied order. Repeated entries matter. A single
function or matrix name denotes its cells in lexicographic index order.

```yaml
version: 1
unknowns:
  f: {type: function, from: 1..3, to: 1..4}
constraints: ["strictly_increasing(f)"]
goal: {count: f}
```

This returns four. To order each row separately, quantify the row index
and use a list such as `nondecreasing(A(i,1),A(i,2),A(i,3))`.
Use `all_different` for distinct entries in any order.

### Observing repeated labels

A finite sample chooses positions. In a population `[7,7,9]` there are
three equally likely positions. Both copies of 7 contribute independently
to the mass of that label. `contains_all(f,a,b)` asks whether each named
value occurs at least once among the entries of `f`. Repeating a requested
value has no effect. Use the predicate in a constraint to condition a
sample, or as the probability goal to observe an event.

```yaml
version: 1
unknowns:
  f: {type: function, from: 1..2, to: [7,7,9], sampling: draw}
constraints: ["contains_all(f,7)"]
goal: {probability: "contains_all(f,7,9)"}
```

Four of the six ordered draws contain both labels, so the probability
is `2/3`. Repeated values keep their original sampling mass.

### Inferring finite ranges

For integer counts with inequalities, sums, expectations and probabilities,
the compiler can infer finite ranges from required comparisons. For example,
the constraints `-2<=p`, `p<q` and `q<=4` on integers bound both variables.
The compiler retains all three comparisons. It uses only conditions shared
by all assignments. A probability event never bounds its own sample space.
Every coordinate needs both bounds within signed 32-bit range. An interval
can still exceed the solver's resources.

### Named mathematical expressions

```yaml
version: 1
given: {n: 4}
unknowns:
  s: {type: function, from: 0..n, to: [-1,1]}
definitions:
  C:
    indices: {k: 1..n}
    value: "sum(i in 0..n-k: s(i)*s(i+k))"
goal: {minimum: "sum(k in 1..n: C(k)^2)"}
```

A definition names a scalar expression or an indexed family of expressions.
Its optional `where` filters the finite integer indices. Argument order is
the order of the declared indices. All entries are checked before search.
An entry can refer to other definitions in any order. Cycles, shadowing,
empty families and out-of-domain references fail compilation. Definitions
introduce no independent choices. Each expression is expanded in its own
scope with parentheses. They apply to ordinary models and finite spaces.
Sequence and formal identity compilers have their own binding rules and
reject extra definitions.

### Long sums

```yaml
version: 1
goal: {evaluate: "sum(i in 1..1000000: i^2)"}
```

An `evaluate` goal normally writes out every term of a sum. If the result is
too long for the expression reader, there are two other forms.

- A polynomial of degree at most 12 in consecutive indices becomes a
  [polynomial sum](#polynomial-sums). Its closed formula is proved for every
  upper end, so a million terms take no more work than ten.
- Other sums and products are added up exactly while compiling. For example,
  `sum(i in 1..100: 1/(i*(i+1)))` compiles to `Evaluate (100/101)`. Replay
  compiles the declaration again and thereby repeats the addition. A Lean
  export covers the compiled problem, which here is only the total. The
  limits on expansion still apply. All terms of one request share 262,144
  units of work, and totals are formed in pairs. If the work runs out or a
  partial total has more than 65,536 bits, the sum is written out term by
  term instead. A long one then ends with `expression limit`.

### Tables given by rules

```yaml
version: 1
tables:
  T:
    indices: [n]
    rules:
      - {where: "n<0", value: 0}
      - {where: "n=0", value: 1}
      - {value: "T(n-1)+T(n-3)"}
goal: {evaluate: "T(30)"}
```

This counts the 58,425 ways to fill a strip of 30 cells with pieces of one
and three cells. An entry follows the first rule whose `where` holds, and a
rule without `where` always holds. A rule can use every table of the
question in any order. An entry is worked out when it is first needed and
then kept. So a table has no size, and entries that nobody uses cost nothing.

A rule reads its indices, `given` numbers, matrices and index domains.

| Part | Meaning |
| --- | --- |
| `+ - * /` | Exact arithmetic on fractions |
| `a%b`, `mod(a,b)` | The remainder from 0 to b−1 of whole numbers, for positive b |
| `x^k` | A whole power. `x^0` is 1 for every x, also for 0. |
| `=`, `!=`, `<`, `<=`, `>`, `>=`, `&`, <code>&#124;</code> | Conditions for `where` |
| `abs`, `floor`, `ceil`, `factorial`, `choose`, `gcd`, `lcm`, `min`, `max` | Functions of numbers |
| `sum(a in 0..n, b in 0..a where a!=b: ...)` | A total over indices. `product`, `min` and `max` read the same way. |

A range can depend on the indices before it. An empty sum is 0 and an empty
product is 1. An empty minimum or maximum is an error.

Nothing missing counts as zero. Compilation stops if no rule covers an entry,
if entries need each other in a circle, if a divisor is zero or if an index is
no whole number. The error names the entry.

Use an entry wherever a declaration takes a number: in the goal, constraints,
definitions, ranges, domains and `where`. An unknown with a finite domain can
[choose the entry](#entries-chosen-by-an-unknown). All other indices must be
known while compiling.

Rules are assumptions of the question, like its other declarations. The
certificate says what follows from them. A rule can state a published
recursion, and the caller answers for its source. Files that several
questions share can hold such rules, see [Shared definitions](#shared-definitions).

Working out entries is part of `work`, and the kept entries are part of
`table_bytes`. The search gets the rest. `compile_manifest` takes the
same `budget` and allows 65,536 units and 256 MiB without one. The
compiled problem shows the numbers. Replay starts from the declaration
and works out every used entry again.

[Lean](#portable-certificates) checks the rules too, not only the numbers
they give. The exported file writes each rule the way it was declared. For
the example above it reads:

```lean
def rule_T (table : Name → List Rat → Rat) (n : Rat) : Rat :=
  if n < 0 then 0
  else if n = 0 then 1
  else table .T [n - 1] + table .T [n - 3]
def goal (table : Name → List Rat → Rat) : Rat :=
  table .T [30]
```

The theorem `certified` says that a table with these rules exists and that
every such table gives the answer. It asks for the rules only at the entries
that the goal leads to. If a question with unknowns uses entries, the file
proves those entries first and then the question with their values.
[`lean/Rules.lean`](../lean/Rules.lean) proves the arithmetic once for all
rules. More than 8,192 entries or 524,288 steps give `Lean table limit`.

### Averages over random unknowns

```yaml
version: 1
unknowns:
  M: {type: matrix, rows: 2, columns: 2, domain: {normal: {mean: 0, variance: 1}}}
  u: {uniform: [0, 1]}
goal: {expectation: "(det(M)+u)^2"}
```

The answer is 7/3. A random unknown has one of four laws.

| Domain | Law |
| --- | --- |
| `{normal: {mean: m, variance: v}}` | Normal. The variance is not negative. |
| `{uniform: [a, b]}` | Evenly spread between a and b |
| `{discrete: [[x1, w1], ...]}` | Weighted discrete distribution on exact rational values `xi` with positive rational weights `wi` (automatically normalized). |
| `{moments: name}` | Given by a table with one index k, the average of x^k. `name(0)` must be 1. The caller answers for the existence of such a law. |

Numbers in a law can be fractions such as `"1/2"`, `given` numbers and table
entries. The coordinates of a matrix or function are independent, and so are
different unknowns. A symmetric matrix uses each coordinate twice.

### Weighted finite spaces and Markov chains

Finite choices in both `Space` (`x in [1:1/4,2:3/4]`) and manifests
(`{values: [1, 2, 3], weights: [1, 2, 3]}`) accept exact positive rational
weights. Weighted spaces compute exact `probability`, `expectation`, `find`,
and extrema (`minimum`, `maximum`, `minimizer`, `maximizer`) under arbitrary
boolean/arithmetic conditioning constraints, falling back to arbitrary-precision
rational arithmetic when scaled weights exceed 64 bits. `count`, `sum`, `draw`,
`pick`, and `alike` are rejected on weighted domains, and weighted finite spaces
currently verify natively (`weighted finite choices have no Lean export`).

A finite-state discrete-time Markov chain can be declared in a manifest with
`type: markov`, `states` (up to 128 named states), `transitions` (or a `given`
`matrix` name) whose rows are nonnegative rationals summing to 1, optional
`start` state, and optional per-state `rewards`:

```yaml
version: 1
unknowns:
  chain:
    type: markov
    states: [S0, S1, S2, S3]
    start: S1
    transitions:
      - [1, 0, 0, 0]
      - ["2/3", 0, "1/3", 0]
      - [0, "2/3", 0, "1/3"]
      - [0, 0, 0, 1]
    rewards: [0, 2, 5, 0]
goal: {probability: S3}
```

Supported goals lower directly to exact linear `Model` equations (so every
answer replays natively and exports a standalone Lean 4.37.1 proof):

- `probability`: hitting/absorption probability (`"S3"`, `"reach(S1, S2)"`,
  `"Win before Lose"`), or exact k-step transient probability `"at(k, State)"`.
- `expectation`: expected steps or cumulative reward until absorption or until
  hitting target states (`"steps"`, `"steps(S)"`, `"reward"`, `"reward(S)"`),
  or exact k-step expected reward `"at(k, reward)"`. Chains with a reachable
  state that cannot reach any target are rejected as infinite.
- `find`: stationary distribution equations `pi = pi P`, `sum(pi) = 1`, `pi >= 0`
  evaluating a state (`"Sunny"`, `"stationary(Sunny)"`), `"reward"`, or any
  linear expression in state names.

The goal `expectation` takes a polynomial in the random unknowns. For other
statistics use `expectation(...)` in `evaluate`, for example
`expectation(x^4)-expectation(x^2)^2`. Random unknowns take no constraints
and cannot stand next to other unknowns. A law with a joint density is a
quotient of [constant terms or integrals](#constant-terms). Work and replay
follow the same rules as for tables.

Lean's own library has no integrals, so the theorem in Lean speaks about
every function `E` that treats polynomials in the unknowns as an average does.
Sums and constant factors come out, and a product of powers of different
unknowns gives the product of the moments of their laws. The file states the
laws and the question as they are. For
`expectation((x+u)^2)-expectation(u)^2` with a normal `x` and an evenly spread
`u` it reads:

```lean
def laws : List Law := [
  .normal (0) (1),
  .uniform (0) (1)]

theorem certified {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
    (E : ((Nat → K) → K) → K) (mean : Mean laws E) :
    (E (fun x => ((x 0 + x 1) ^ 2)) - (E (fun x => x 1) ^ 2)) = (13/12 : K)
```

[`lean/Means.lean`](../lean/Means.lean) proves that the moments then settle the
average of every polynomial. Sums, products, quotients and powers of averages
have a proof. A question whose polynomials have more than 8,192 exponents
gives `Lean table limit`.

### Constant terms

`coefficient(f,x,k)` is the coefficient of x^k in a polynomial and
`integral(f,x,a,b)` its integral between rational ends. Both can be nested,
which covers several unknowns.

```yaml
version: 1
goal: {evaluate: "coefficient(coefficient((x^2*y+y+x*y^2+x)^6,x,6),y,6)"}
```

This counts the 400 closed walks of six steps on the square grid. A step
multiplies by x, 1/x, y or 1/y. Every step has an extra factor xy, so that
all powers stay positive, and the coefficient moves accordingly.

Many counts and averages have this form.

| Question | Declaration |
| --- | --- |
| Invariants of a representation of SL(2) with weights w | The coefficient of 1 in the sum of all x^w times 1−x² |
| Intersections of conditions on k-planes in n-space | The coefficient of the product of all xᵢ^(n−i) in the symmetric polynomials of the conditions times all xᵢ−xⱼ with i<j |
| Averages over unitary matrices of order n | The constant term of the function of the eigenvalues times all 1−xᵢ/xⱼ with i≠j, divided by n! |
| Averages for a density with powers of xᵢ−xⱼ | A quotient of two nested integrals |
| Volume of a body with whole corners in dimension d | `sum(j in 0..d: (-1)^(d-j)*choose(d,j)*P(j))`, where P(j) counts the whole points of its j-th multiple. The unit is the smallest simplex. |

A variable is a single letter that the question does not use otherwise. It
occurs with powers up to 128. An expansion may take up to 1,048,576 products
of two terms. They are part of `work`.

### Subsets and scoped predicates

```yaml
version: 1
given: {V: [5,8,2,7]}
unknowns:
  x: {type: function, from: "subsets(V,2)", to: 0..1}
constraints:
  - forall: {S: "subsets(V,3)"}
    require: "not all_equal(e in subsets(S,2): x(e))"
goal: {count: x}
```

Each subset is enumerated once in increasing label order. An index set
has distinct labels. Subset sizes range from one through eight and each
domain has at most 4,096 entries. A subset may itself be the source of a
nested subset. Refer to a subset-indexed function with the bound subset.
Use a rectangular domain for ordered pairs. All labels count as different,
unless the question [declares changes](#counting-up-to-declared-changes).

Ordered and distinctness predicates accept the same binders as sums.
For example `all_different(i in I, j in I where i<j: a(j)-a(i))`
compares every selected difference. For distinct bit coordinates a
nonconstant tuple has a sum between 1 and one less than the tuple size.
The compiler can use these bounds for `not all_equal` when every
argument is a bit. Other domains keep the general comparison.
At least two arguments are required.
Repeated expressions retain their multiplicity.

### Entries chosen by an unknown

```yaml
version: 1
unknowns:
  f: {type: function, from: 0..3, to: 0..3}
constraints:
  - forall: {i: 0..3, j: 0..3}
    require: "f(mod(i+f(j),4))=mod(f(i)+j,4)"
goal: {count: f}
```

Two functions satisfy this. With finite domains an index can depend on the
choice, as in `f(f(i))`, `W(x,y)` or `T(x+y)`. This works for functions,
matrices, named expressions and [tables given by rules](#tables-given-by-rules).
An index can use `+`, `-`, `*`, exact `/`, whole powers and `mod`. The
unknowns in one index can have up to 4,096 combinations of values. Each value
of the index needs an entry, whether or not the constraints allow it.
Otherwise compilation stops and names the missing entry.

### Joined points and loops

```yaml
version: 1
given: {P: 1..5}
unknowns:
  x: {type: function, from: "subsets(P,2)", to: 0..1}
constraints:
  - "joined(P, (i in P, j in P where i<j: i-j if x(i,j)=1))"
  - "loop_free((i in P, j in P where i<j: i-j if x(i,j)=1))"
goal: {count: x}
```

This counts the 125 trees on five named points. A pair `i-j` links two points
in both directions and a pair `i->j` in one. After `if` stands any condition
on the unknowns. A pair without `if` is always there.

| Condition | Meaning |
| --- | --- |
| `joined(points, pairs)` | From each listed point the chosen pairs lead to every other listed point. They may pass through points that are not listed. |
| `loop_free(pairs)` | The chosen pairs close no loop. With `i->j` no loop runs along the directions. |

Points are natural numbers. The listed points are a range, a list such as
`[0,m*n+1]` or the name of an index domain. Write pairs one by one, separated by commas, or let
indices run in parentheses, as in the terms of a sum. `joined` can mix both
kinds of pairs and `loop_free` cannot. Two pairs between the same points close
a loop.

Use the conditions in `constraints` or as the event of a `probability` goal,
with other conditions joined by `&`. They cannot be one side of `|`. Finite
domains are required. A text request has the same conditions with each pair
written out, for example
`Space a,b in 0..1; where joined([1,3],1-2 if a=1,2-3 if b=1,1-3 if a=b); count`.

Chosen edges, paths, cycles, tours, directions of edges and connections
between two sides are all questions of this kind. A path from s to t has one
chosen edge at s and at t, none or two at every other point, and no loop.
For a connection between two sides add one point for each side.

### Counting up to declared changes

```yaml
version: 1
unknowns:
  f: {type: function, from: [1..2, 1..2], to: 1..3}
alike:
  - map: {"f(i,j)": "f(j,i)"}
  - permute: {p: 1..3}
    map: {"f(i,j)": "p(f(i,j))"}
goal: {count: f}
```

There are 81 such functions and ten kinds of them, if exchanging the two
arguments or renaming the values makes no difference. Each entry of `alike`
declares changes that turn a choice into one of the same kind. `count` then
counts kinds. Everything that the changes generate together counts as well.

The left side of a `map` names an unknown with index names and the right side
says which old entry it takes over. `permute` declares names for all
arrangements of a list. Use such a name in an index to move entries, as in
`"x(a,b)": "x(p(a),p(b))"`, or around the entry to change its value. The
right side can also calculate with the entry, for example `"1-x(i)"`. Entries
that a map leaves out stay as they are.

A change has to be reversible and has to turn every allowed choice into an
allowed one. If it breaks a constraint the request ends with
`a declared change breaks a condition`. The goal has to be `count`, and the
domains have to be finite with at most 128 values each. A text request
declares changes as cycles of unknowns or of values, `alike (a,b)(c,d),(e=0,e=1)`.

The number of kinds is the average, over all changes, of the number of choices
that a change leaves as they are. The engine counts one change of each cycle
type for arrangements of a list and lists all changes of any other group.

The Lean theorem `Kinds changes output N` says that no declared change turns an
allowed choice into a forbidden one, and that there are N choices of which no
two are alike and one is alike every other. The file holds all allowed choices
in a search tree. The kernel finds the same number of choices from
[a table](#checking-a-table-in-lean) and follows every declared change from each
of them. [`lean/Kinds.lean`](../lean/Kinds.lean) proves why this is enough. More
than a few thousand choices give `Lean table limit`.

### Assumptions

```yaml
version: 1
unknowns: {x: natural, y: natural}
constraints: ["9*x*(x+1)*(2*x+1)=6*y^2"]
assume:
  - name: Watson 1918
    statement: x<=24
goal: {maximum: x+y}
```

A question can bring statements that it takes as true without proof, such as a
published theorem. `x(x+1)(2x+1)/6` is a square only for `x` = 0, 1 and 24, so
the maximum is 234 at `x=24`. Each entry of `assume` has the source as its
`name` and a condition on the unknowns as its `statement`, written like a
constraint. The engine uses the statement like any other condition, with every
method. The result lists every assumption under `assumptions`, the
certificate holds the same list, and `verify` refuses a certificate whose list
differs from the question. A Lean export starts with one comment line for each
assumption, and the theorem has each one as a hypothesis.

An assumption never stands in for an example: a best value still comes with a
point that satisfies every condition. Give the published statement about the
equation, such as its complete solution set or a bound from it, not the answer
to the question. An assumption that contradicts the constraints makes every
conclusion provable. When the engine finds that nothing satisfies the
conditions, it asks again without the assumptions, and if that does not show
the same, the result has `warning: nothing satisfies the conditions together
with the assumptions`.

A text request writes each assumption as one part of a `Model` or `Space`,
between the unknowns and the question, with the name before the first colon:
`Model natural x,y; 9*x*(x+1)*(2*x+1)=6*y^2; assume Watson 1918: x<=24; maximum x+y`.
A name has 1 to 256 characters without `;` or `:`. A declaration with
assumptions compiles to such a model or space, so its goal has to be one that
they ask.

### Replay and scope

The Rust entry points are `manifest::Manifest::parse`, `inspect`,
`compile`, `discover`, `discover_with_resources` and
`Discovery::certificate`. Call `Certificate::verify_against` or send
the original declaration with the outer certificate to `verify`.

```sh
jq -n --rawfile manifest problem.yaml --slurpfile r result.json \
  '{operation:"verify",manifest:$manifest,certificate:$r[0].certificate,verifier:"native"}' | nietslov agent
```

For a manifest certificate, `binding` reports `against_input` when the
caller supplies the original document and `enclosed_only` otherwise.
Always check `valid`. Passing a plain goal proof with a manifest is an
error. `lean_source` accepts the same optional original declaration.
Rust checks the declaration and recompiles it for exact agreement with
the inner proof. Where supported, Lean checks the compiled mathematical
claim. The Rust compiler and the caller's translation remain outside that
kernel proof. Keep timeouts, unavailable exports and inconclusive searches
separate from fully verified answers.

### Verification and trust boundaries

Different certificate kinds carry different forms of evidence, and native
verification and Lean 4.37.1 verification have distinct trusted computing
bases.

- **Standalone witnesses (native).** Algebraic bounds (`squares`, `powers`,
  `split`, `rank`, `levels`, `inner`), elimination `projection`s,
  `composition` plans, complete root and factor sets, polynomial operators,
  affine limits (`nietslov/affine-limit/v1`) and polynomial `questions`
  certificates verify explicit mathematical witnesses directly without
  repeating discovery.
- **Guided finite replay (native).** Finite-space certificates record their
  winning strategy choices in `finite.steps` (`direct`, `cases`, `share`,
  `line` with component variable orders or block cuts, and `added`
  whole-vs-product choices). Native `verify` checks any attaining optimizer
  example on the original expressions first, then replays the recorded plan
  directly at the tight cost cap without repeating exploratory turns,
  variable-order searches, cap raising or witness reconstruction. Legacy
  certificates without `finite` remain accepted and replay without guidance.
- **Re-executed bounded searches (native).** Partial bounds
  (`nietslov/bound/v2`), growing integer `sublevel` searches, long-range
  period decompositions and unguided finite certificates re-run their bounded
  search within the replay budget.
- **Lean 4.37.1 kernel proofs (`verifier: "lean"`).** Exported Lean files
  compile standalone against pinned Lean 4.37.1 and end with
  `#print axioms certified`, admitting only Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms and no
  `sorry`. Real-number theorems that need roots or Archimedean ordering carry
  explicit typeclass or field hypotheses, and random-moment exports
  (`lean/Means.lean`) take the stated moment laws as explicit hypotheses.
  For manifests, Rust's `Manifest::lower` binds manifest syntax to the
  compiled problem (with `lean_with` proving `entries ∧ question` for rule
  tables and random laws); the Rust parser/compiler and the caller's
  translation from prose to formal declaration remain outside the Lean kernel
  proof.

### Additional mathematical objects

In `nietslov describe manifest`, each example is a complete executable
request. The following examples cover the remaining formal object types.

| Object | Example | Semantics |
| --- | --- | --- |
| Finite arrays | `array_example` | Product axes preserve labeled entries. |
| Sequences | `statistics_example` | A recurrence and initial values bind successive entries. |
| Weighted arrays | `network_example` | Matrix entries are integers or declared scalar names. |
| Matrices | `matrix_example`, `minors_example` | Matrix words retain factor order, dimensions and symmetry. |
| Vectors | `vectors_example` | Use dot products, squared norms and distances on indexed vectors. |
| Points and signals | `metric_example`, `lag_example` | Signed orientation and aperiodic products use explicit coordinates. |
| Bounded polynomials | `integral_example` | Specify the field and exactly one of `degree` and `max_degree`. |
| Unbounded rational polynomials | `identity_example` | A quantified identity and point values constrain the unknown function. |
| Power series | `series_example` | Equations, initial values and the requested coefficient supply the problem. |
| Finite assignments | `minimizer_example` | An attaining assignment accompanies the optimal value. |

```sh
nietslov describe manifest | jq '.identity_example' | nietslov agent
```

Ask for `minimizer` or `maximizer` when a question over finite domains
requires a choice that attains the best value. The example is checked on the
original expressions. If no choice is allowed, a complete search returns
`{"kind":"empty"}`. Native replay checks the same constraints and objective.
A budget stop remains inconclusive. A value-only minimum, maximum,
expectation or conditional probability on an empty space remains undefined.

```sh
nietslov describe manifest | jq '.empty_optimizer_example' | nietslov agent
```

## Asking for a mathematical result

```sh
nietslov construct '{"problem":"Evaluate (17-5/2)*(-1/3)"}'
echo '{"operation":"construct","problem":"Determine r^2-s^2 given r-s=0"}' | nietslov agent
nietslov construct '{"problem":"Solve a*b=22; a*b-a=11"}'
nietslov run goal-discovery --output goals
nietslov verify --verifier lean - < goals/certificate5.json
```

Use `goal::discover(problem, budget)` in Rust. Supply a complete request
in the following language. The engine discovers intermediate observations
automatically. Use `goal::discover_direct` or `"strategy":"direct"` for a
comparison with composition disabled.

| Request | Required result |
| --- | --- |
| Evaluate, Compute, Calculate or Find | An exact rational value for a closed expression |
| Expand or Simplify | Polynomial coefficients with their exponent vectors in first variable order, or a scalar |
| Solve | A unique assignment, the complete set of rational or real roots, all assignments or the empty set |
| Factor | A scalar and irreducible factors over the rationals with multiplicities |
| Sum *expression* for i=A..B | A polynomial in the upper endpoint, the empty-range result and a value when B is numeric |
| Determine *expression* given *equations* | One value shared by all solutions and an example establishing existence |
| Image *expression* given *equations* | Every value with a witness, or the finite complement of a coordinate image |

Use single Latin letters, decimal or integer literals, parentheses, `+`,
`-`, `*`, division by nonzero scalars and integer powers of magnitude 1–32.
An exponent in brackets can be a whole constant, such as `2^(2^3)` or
`x^(2+1)`, with the same limit on its value.
In a [composed target](#composed-observations), divisors and bases of
negative powers can also vary if each case proves them nonzero.
Write explicit products when in
doubt. Adjacent coefficients and letters are allowed. Separate equations
with semicolons. Simple inline LaTeX with braced fractions is supported.
Unrestricted polynomial identities hold over fields of characteristic zero.
For a finite integer domain use the form below.

The solver expands each equality as a polynomial equal to zero. It tries
the original equations and then products with monomials of total degree
at most one and two. Every monomial has a shared coordinate. All actual
solutions satisfy this linear system with the constant coordinate fixed
to one. The converse can fail. The engine checks a proposed point in
the original equations. For a requested quantity it also checks that
every free direction leaves its value unchanged. An inconsistent system
cannot justify an arbitrary value.

The [search budget](#search-resources) counts matrix entries across trials
or one normalization for a scalar or polynomial. Parsing and
expansion have separate limits including 1,024 input bytes, eight variables,
eight equations, 128 nonconstant coordinates and 4,096 uncollected terms
per expression. Exceeding a limit, an unsupported request or an insufficient
representation returns `unknown` with a reason. Multiple isolated solutions
and arbitrary solution families can remain unresolved.

For `found`, compare the certificate's `problem` and `answer` to the request
and returned result. The portable `nietslov/goal/v1` certificate gives the
depth to replay. Native verification reconstructs just that representation.
Lean proves the parsed identity, solution equivalence or forced value with
existence directly. The translation from text to mathematics is outside the
Lean proof. Inspect it using `lean_source`. An external proof that fails
to compile is a verification error.

Some kinds of certificate have no Lean proof to export. `lean_source`,
and `verify` with the `lean` verifier, refuse them with an error containing
`no Lean export`, whether or not Lean is installed. A partial bound or a
proof beyond a Lean size limit is refused with its own message. Replay
all of these natively. A finite count or optimum that no list of choices
could settle can still have a proof [from a table](#checking-a-table-in-lean).

### Search resources

```sh
nietslov describe construct
nietslov construct '{"problem":"Space a,b,c,d in 0..11; maximum 1728*a+144*b+12*c+d","budget":{"work":25000,"table_bytes":4194304,"workers":1}}'
nietslov run resource-budgets --output limits
```

Text goals accept a numeric `budget` or an object. Each field is optional.

| Field | Default | Scope |
| --- | --- | --- |
| `work` | 16,384 | Total search units across attempts and workers, up to the host's maximum `usize` |
| `table_bytes` | 33,554,432 | Remembered parts of [finite questions](#how-finite-questions-are-answered), solutions a descent has seen, remembered counts of fraction sums, ordered row heads and matching pairs, what each equation of a box over whole numbers allows, and affine program cells |
| `workers` | automatic | Positive upper bound on parallel workers for counts of fraction sums, also limited by available CPUs and jobs |
| `without` | none | Names of [rules](#the-rules-of-the-search) that the search may not use |

The numeric form sets work alone and preserves the existing response shape.
An object adds `resources` with the effective limits, `peak_table_bytes`,
`workers_used` and `rules`, the names of the rules that the search asked. The top-level `work` gives the charged units. A limit is an
allowance. Completed searches and unsupported representations can stop early.
In sums of squares, tables given by rules and counts of fraction sums, one unit
stands for 1,024 small steps, such as an operation on two numbers.
Automatic scheduling stays serial below 65,536 remaining units. An
explicit worker limit also enables parallel scheduling on smaller counts.

Storage accounts for entry sizes, retained row data and integer magnitudes.
Successive minimum search boxes reuse the allowance. Process RSS also
includes allocator overhead, spare capacity, worker scratch space and other
memory outside these indexes. Use an OS limit for a hard RSS boundary.
[Sums of squares](#bounds-by-sums-of-squares) do not draw on `table_bytes`.
Their own limits on monomials and rows bound the memory. The largest searches
measured took 110 MB.

A question about real polynomials is searched in rounds, the first with
16,384 units and each later one with eight times as many. A larger budget
finds whatever an earlier round finds, with the same work.

An incomplete search returns `unknown`. After a full unsuccessful minimum
search box, `excluded_through` records its upper endpoint. On storage
exhaustion `required_table_bytes` gives the size with the next entry included.
It does not estimate the total cost of finding an answer. A finite question
never fails for want of storage. It then forgets parts and takes more work.

Rust callers use `goal::Resources`, `discover_with_resources` and
`discover_direct_with_resources`.
The corresponding `verify_with_resources`, `lean_source_with_resources`
and `lean::verify_goal_with_resources` let the verifier choose its own
limits. In the CLI and agent, pass `budget` alongside a goal certificate
in `verify` or `lean_source`. With no replay request the defaults are
16,384 units for ordinary goals, 4,194,304 for finite questions and 100
million for counts of fraction sums. So even a false claim ends within
minutes. Explicit limits override all of them. An
insufficient native replay budget returns an error. For larger results
supply the same or greater resources when checking. Certificates contain
no resource grants. Lean kernel, input shape and arithmetic limits remain
independent of native work.

### The rules of the search

```sh
nietslov rules
nietslov construct '{"problem":"Model real x,y; x^2+y^2=1; maximum x+y","budget":{"work":16384,"without":["squares"]}}'
```

The first command lists every general rule of the search with one line on
what it does. A search tries the rules that fit the form of a question, one
after the other. None of them knows a particular question. The second command
asks without one rule. If another rule finds an answer, it is the same one,
because a certificate proves it. A replay ignores `without`.

In Rust the list is `goal::RULES` and the field takes a `goal::Rules`, as in
`Rules::NONE.with(Rule::Squares)`. The [worked examples](../experiments/README.md#worked-examples)
use the switch to check that every rule serves more than one question.

### Admissible examples

```sh
nietslov construct '{"problem":"Model real x,y,z; x+y=5; y+z=8; x>2; z<6; find z-x"}'
```

The answer is 3 for every solution. The example in the certificate
must also respect both strict inequalities. When the initial solution
violates a constraint, `goal::discover` can reuse the free parameters of
an affine system to find another solution. It eliminates one parameter
at a time by comparing its lower bounds with its upper bounds. It then
reconstructs a point and checks all the original equations and guards.

The search is bounded by the request budget and a limit of 256 bound
pairs per step. Integer and disequality constraints are checked on the
reconstructed point. Finding a rational point need not settle either.
An unsuccessful search gives no proof of infeasibility.

### Periodic observations

```sh
nietslov construct '{"problem":"Model natural t; t>=5; t<100; mod(t,8)=2; mod(t,6)=4; maximum t"}'
echo '{"operation":"construct","problem":"Model natural u; u>4; u<40; mod(u^2+1,5)=0; count"}' | nietslov agent
nietslov construct '{"problem":"Evaluate mod((41^511+3)*5^1234,119)"}'
```

The answers are 82, 14 and 81. Use `goal::discover` or `construct`.
The engine can treat one natural variable as a repeating sequence.
Use `Model natural x` with optional separate lower or upper bounds on x.
Conditions compare `mod(P(x),d)` to natural literals using `=`, `!=`, `<`,
`<=`, `>` or `>=`. Use parentheses, `&` and `|` to combine tests. The requests
`minimum x` and `maximum x` return a value. A `count` returns the number of
matching integers. Only a minimum can omit an upper endpoint. A `Space` with a
[long range](#long-ranges) takes many more conditions and goals.

P uses natural constants, addition, multiplication and positive powers.
An outer `mod` can also enclose a closed expression with large exponents.
The engine reduces after each operation, including repeated squaring.
This representation accepts positive 32-bit moduli, bounds through
2⁶³ − 1, up to 32 comparisons and expressions with a conservative
unreduced size of at most 65,536 bits. Other existing scalar forms
retain their original limits.

The least common multiple of the moduli supplies a period. Each position
checked costs one budget unit. A count uses the multiplicity of each
position in the original interval. An extremum stops at the first
accepted position from the relevant end. Missing witnesses or exhausted
budgets leave the request unanswered. Native replay reconstructs the
domain. Lean checks the witness and every better candidate, or proves
the count over the full interval by induction on repeated blocks. The same
proof covers a `Space` over one long range that asks for no more than this.

### Finite spaces

```sh
nietslov construct '{"problem":"Space x,y in 1..6; where x+y>=6; probability x=y"}'
echo '{"operation":"construct","problem":"Space k in 0..3; R:Rectangle; R.width=k; R.height=k+1; expectation R.area","include":["shapes"]}' | nietslov agent
```

Conditioning on a sum of at least six leaves 26 ordered pairs, four with
equal values. The first request returns **2/13**. In the second, the
positive side lengths required by Rectangle leave three admissible
positions. The mean area is **20/3**.

Use `goal::discover` or `construct`. A `Space` consists of semicolon-separated
declarations, optional conditions and one final question. Each assignment
of **positions** carries equal initial weight. A list can repeat a value.
Each new declaration starts an independent group.

| Declaration | Meaning |
|---|---|
| `x,y in -3..7` | Independent choices from an inclusive integer range |
| `draw x,y from [2,3,3,7]` | Different positions, ordered draws without replacement |
| `pick x,y from [2,3,3,7]` | Two-element subset, bound in increasing position order |
| `let t=x+y` | A scalar expression in names already in scope |
| `where x>0 & (x=y \| t<4)` | Restrict the space before measuring |
| `where joined(1..3,1-2 if x>0,2-3)` | Chosen pairs [join points or close no loop](#joined-points-and-loops) |
| `alike (x,y)` | Choices that [count as the same](#counting-up-to-declared-changes) |

Both ranges and lists work with all three binding forms. Use comparisons
`=`, `!=`, `<`, `<=`, `>`, `>=` and `all_different(x,y,z)` for values that
differ in every pair. Conjunction `&` binds tighter than
disjunction `|`. Retain [object declarations](#mathematical-objects)
and their constraints if needed. Every unbound field must reduce to a
function of the positions. Unknown continuous choices have no implied
distribution.

| Question | Answer |
|---|---|
| `count` | The number of allowed choices of positions |
| `sum EXPR`, `expectation EXPR` | The total or the average of a value over the allowed choices |
| `probability CONDITION` | The share of the allowed choices that meet the condition too |
| `minimum EXPR`, `maximum EXPR` | The best value |
| `minimizer EXPR`, `maximizer EXPR` | The best value with a choice that attains it. Of several, take the smallest position for the last declared unknown, then for the one before, and so on. |
| `find EXPR` | The one value that all allowed choices share |

Without an allowed choice, count and sum are zero and `minimizer` and
`maximizer` give the kind `empty`. The other questions have no answer then.
Counts are exact integers of any size and the other values are exact fractions.

Expressions can use the operations of [closed calculations](#closed-operations-inside-a-request),
with fractions, order statistics, rounding, remainders, divisors, roots of
squares and determinants up to order 12. Every operation must be defined for
every choice, also for those that a condition excludes. Otherwise the request
stays unanswered. For example,

```sh
nietslov construct '{"problem":"Space x,y in 0..3; where mod(x+y,3)=1; expectation max(x,y)"}'
```

returns 2.

With up to eight names, lists of up to 64 values and no more than 1,024 bytes
a space can contain declared objects, units and attributes. Every other space
is read as one shared graph of expressions, in which each `let` is a node.
It has up to 4,096 names, 65,536 comparisons, 65,536 nodes, 2 MiB of text and
lists of up to 4,096 signed 64-bit integers. An expression can nest
48 parentheses. A range `a..b` can be [longer than a list](#long-ranges).

### How finite questions are answered

One search answers all of these questions and their forms in a manifest. It
knows no family of problems. It has these steps. A name in parentheses is that
of a [rule](#the-rules-of-the-search) that a budget can leave out.

1. **Read.** An unknown is a position in its list. A comparison becomes a sum
   with one weight for each position, a table for two unknowns, or a formula.
   Values that all have to differ are labels in one group. Unknowns with the
   same conditions can become one.
2. **Remove.** Take away positions that no allowed choice can use and
   conditions that always hold. Labels that fit no complete assignment go as
   well (`matching`). A condition that others imply is set aside (`spare`). It
   still shortens lists and has no part in the choice of the next step.
   Unknowns whose part is settled leave a factor. An unknown that only one
   condition speaks of is summed out (`gather`).
3. **Split.** Parts that share no condition are independent. Counts multiply,
   totals combine, best values add.
4. **Remember** (`memory`). Write each part down in an order that depends on its
   shape alone. The complete description is the key of its answer. So a part
   comes up again under other names, in another order or with its values shifted,
   and still costs nothing. Parts with equal keys have equal answers because the
   key is the part. What only the whole question implied about a part belongs to
   its description too.
5. **Branch.** Otherwise settle some unknowns in every possible way and go on
   with what each choice leaves. Of unknowns that can trade places only one is
   tried (`twins`). No order suits every question, so several ways take turns
   with growing shares of the work. What one of them finds out about a part
   stays true for the others.
   - *The tightest condition first.* It is always there.
   - *Along a line* (`line`). All choices settle the unknowns in the same order.
     Of each choice only what it leaves of the conditions is kept. Choices that
     leave the same go on as one. Several orders are compared by how many
     different choices they are likely to meet, and the one with the fewest is
     taken. If it is soon done, it gets the time to finish. If it would take far
     too long, it waits. This estimate changes the time and never the answer. If
     all unknowns take different labels and only the order of the labels counts,
     the remaining labels get new numbers after every choice, and more choices
     leave the same (`ranks`).
   - *By blocks* (`blocks`). This is for questions that only ask for different
     labels. The
     unknowns are cut into blocks. A table says for each block in how many ways
     the labels can use its places, and the blocks are joined one after the
     other. Exchanging labels, and trades of unknowns that keep all conditions,
     make most of the cases on the way equal. A label that some unknowns cannot
     take counts as one more unknown. Cases that leave a label more uses than
     there is room for are dropped. A rough estimate picks the cut. It changes the
     time and never the answer.
   - *By shares* (`share`). This is for best values. Some questions stay the same when
     their unknowns trade places. Take a few of them. Averaged over all such
     trades, a choice spends on them exactly the share that their number has in
     the whole. So some best choice spends at most that share there, and these
     unknowns can be settled first.

Some general facts shorten this.

- Equations are combined until each has few terms (`short-rows`). If all labels
  of a group are used up, their sum is known, which is one more equation. An
  equation of the question gives way only to shorter ones that say the same. A
  new one has to be much shorter than those it comes from.
- For an equation with fewer choices than possible sums, list the sums of
  either half and keep only values that some meeting pair needs (`halves`).
- For a best value every condition gets a price for each unit it is broken by
  (`prices`). Every unknown then takes its cheapest value on its own. No allowed
  choice costs less than that sum. The prices are whole numbers, so the bound is
  exact. The search looks just above this bound first, then further and further
  (`raise`).
- A sum over all choices is the sum of its parts, and so is an average
  (`products`). The target is taken apart into products of expressions that each
  read one unknown. Every factor goes along with its unknown. So a product needs
  no unknown of its own, and what independent parts add up to multiplies. If the
  target has several products, this way takes turns with carrying the target as
  one number. Constant parts go into the coefficients exactly. A target too
  large to carry goes this way even if it reads only one unknown.
- The size of a determinant is the product of the distances of each row from
  the span of the rows before it (`volume`). This bounds what the free rows can
  add, and some free row has at least the average share. Exchanging or negating
  rows and columns changes no size, so one of each kind is enough.

Every constraint intermediate stays below 2⁵². Counts, totals, products of a
sum, and polynomial objective weights for `minimum`, `maximum`, `minimizer`,
`maximizer`, and `find` have no limit: when objective weights exceed 2⁵², the
solver switches automatically to arbitrary-precision `BigCost` weights while
retaining `line` DP, `cases` memoization, `FinitePlan` guided replay, and Lean
4.37.1 export. `Cases` and `Share` turns also resume iteratively across
`slice *= 2` rounds via an explicit frame stack (`CaseTrack`) without
restarting from scratch, undirected `joined`/`loop_free` frontier DP uses
pre-indexed transition tables, and directed `joined` graphs force cut-variable
bridges during propagation. If a question needs other larger intermediates, the
search visits all choices and calculates with exact fractions. `work`
counts parts, listed choices and other steps in like units. `table_bytes`
limits what steps 4 and 5 remember, which only saves time. With no memory at all
the same answer comes later or not at all.

A finite-space certificate records its winning strategy choices in the
optional `finite` field (`steps`, each tagged by `way`: `direct`, `cases`,
`share`, `line` with component `parts` of `order` or `blocks`, or `added` for
whole-target vs factored-product sums). Native replay checks any attaining
choice on the original expressions first, then follows `finite` directly at
the tight cost cap without repeating exploratory turns, variable-order
searches, cap raising or optimizer witness reconstruction. Certificates
without `finite` still replay without guidance. Lean can check
[a table](#checking-a-table-in-lean) or a short list of all choices. A search
for a best value that stops early can still give
[a bound](#bounds-from-a-stopped-search).

```sh
nietslov examples trees-on-five-points | jq .request | nietslov agent
nietslov run finite-questions --output finite
nietslov run finite-replay --output replay
```

The examples whose names speak of selections, covers, orders, words, draws,
rectangles, sums and determinants are ordinary questions of this kind. So are
the matching [studies](../experiments/README.md).

#### Long ranges

```sh
nietslov construct '{"problem":"Space n in 1..1000000; where mod(n^2,7)=2 & n<=600000; count"}'
nietslov construct '{"problem":"Space n in 1..1000000000000; where gcd(n,30)=1; sum n"}'
nietslov construct '{"problem":"Space x,y in 1..5000; where x<y & mod(x+y,3)=0; count"}'
```

The answers are 171,428, then 133,333,333,332,666,666,666,668 and 4,165,834.
A range can have more than 4,096 values. It is not listed. The engine cuts it
until each piece is short, or until nothing in the question sees more of the
unknown than a remainder (`repeat`). To find out, it follows every expression through the
piece. It computes between which values the expression stays, and how fast it
changes when the unknown moves by a multiple of the common period. Then a piece
repeats itself if such steps change no condition. That is so for remainders, for
`gcd` with a constant and for comparisons that hold or fail in the whole piece.
A condition that always holds therefore costs nothing.

One period stands for the whole piece.

- A count takes it as often as it fits, and once more for the values left over.
- A sum also needs how the target grows. If the target is a polynomial of
  degree d along these steps, its sums over the first d + 1 periods determine
  the sum over all of them.
- For a best value the target has to rise or fall along the steps. Then the
  first or the last period is enough. The engine skips pieces that cannot hold a
  better value than the one it already has.

If an unknown divides the long one, its values together can have a common
period too long to list. Then that unknown is taken value by value (`cases`).

A comparison of two long unknowns, such as `x<y`, changes along a line. The
short pieces beside it are listed, so the work grows with the length of the
range. An unknown over a long range cannot be part of `alike`. The field `index`
of the trial says how many values were listed.

Lean can check a question with one long unknown if, once the others have
their values, nothing sees more of it than remainders. One round of remainders
and what is left after the last whole round then stand for the whole range, as
[`lean/Ranges.lean`](../lean/Ranges.lean) proves, so a million million numbers
take no longer than a thousand. If the long unknown is the only one, it can
also be cut where a comparison changes. Other long ranges are refused with the
reason.

#### Positive integer ranges and the other root

```sh
nietslov construct '{"problem":"Space a,b,c in 1..96; where a^2+b^2+c^2=3*a*b*c; count"}'
```

A `count` over one through eight independent positive integer ranges can
exceed 64 entries per range when a mandatory equality has every unknown
squared, with a constant coefficient on its square that divides its other
coefficients. The example counts 34 labeled triples. Adding `a<=b & b<=c`
leaves seven. Endpoints are signed 64-bit integers. All other filters are
checked on the solutions. An equality inside a disjunction alone cannot
generate the search. Ordinary input and model limits apply.

Write the equation as A t² + B t + C = 0 in one unknown t, with B and C
polynomials in the others. The two values of t add up to −B/A and multiply
to C/A, so replacing t by the other value leads from one whole solution to
another. A solution where some replacement is smaller and still inside the
range steps down, and the sum of its coordinates falls, so every solution
steps down to one where none does. Cutting the box finds all of those: a
part goes when the equation's range over it excludes zero, or when for some
unknown the sum or the product of the two values shows that the other value
is smaller and still inside the range at every point of the part. It also goes
when (B² − 4AC)/A², the square of the distance of the two values, is negative
over the whole part, or has one value there that is not a square. When the
equation and the ranges are the same for every order of the unknowns, only
sorted parts are cut and the solutions found are put in every order. From
them, every replacement that stays inside the ranges reaches the rest.

Work charges cut parts, solutions and replacements, and the solutions kept
count towards `table_bytes`. Native verification recomputes the count. Lean
does not follow the steps. It checks short ranges through
[a table](#checking-a-table-in-lean).

### Shared definitions

```sh
nietslov library
nietslov library shapes
nietslov construct '{"problem":"Theory R:Rectangle; R.area=21; R.height=3; find R.width"}' --include shapes
echo '{"operation":"construct","problem":"Theory T:Tank; T.depth=4; find T.litres","include":[{"title":"Tanks","statements":["type Tank(litres:nonnegative,depth:positive)=litres=3*depth"]}]}' | nietslov agent
```

The solver knows no shape, quantity, relation or unit by name. A caller
declares them in the question, or includes files that do. The package
comes with seven such files. `library` lists them with the words they define.

| File | Defines |
|---|---|
| `shapes` | Lengths, areas and volumes of common figures and bodies |
| `quantities` | Motion, work, mixtures, purchases and other pairs of amounts and rates |
| `relations` | Relations between numbers and between points of the plane |
| `units` | Units of length, area, volume, time, mass and speed |
| `diagrams` | The number of fillings of a diagram of boxes that increase along rows and columns |
| `maps` | Maps on orientable surfaces by edges and genus, with or without a marked half-edge |
| `curves` | Rational curves in the plane and in space through general points and lines, and spaces of marked curves |

The last three hold tables for a manifest. `maps` states the
[recursion of Carrell and Chapuy](https://arxiv.org/abs/1402.6300) and the
[averages over cyclic quotients](https://www.mathnet.ru/PresentFiles/7556/nedela.pdf#page=37).
`curves` states the recursions that follow from splitting curves with four
marked points. These theorems are assumptions of a question that includes the file.

```sh
nietslov manifest maps.yaml --include maps
```

`construct`, `manifest`, `compile_manifest`, `verify` and `lean_source`
accept `include`, a list. An item is the name of a file that comes with
the package or an object with the same fields as such a file.
On the command line `--include` takes a name or the path of a JSON file.
A request never makes Nietslov read a file. In Rust use `library::include`
for a text and `Manifest::include` for a manifest.

| Field | Content |
|---|---|
| `title` | One line that says what the file defines. Required. |
| `statements` | `type`, `rel` and `unit` statements for a text question |
| `given`, `definitions`, `tables` | The fields of a [manifest](#problem-manifests) with the same names |

Only the definitions that a question uses, and those that they need, become
part of it. The certificate holds the complete question, so it replays
without the files. A word that the question declares itself keeps its own
meaning in the question. If an included definition needs that word with the
meaning of its file, the request is refused. So are two included files that
define one word differently.
The definitions do not count toward the 1,024 characters of a text question.
They may use another 15,360.

### Mathematical objects

```sh
nietslov construct '{"problem":"Theory A,B:Motion; A.time=2; A.distance=30; A.speed=B.speed; B.distance=45; find B.time"}' --include quantities
echo '{"operation":"construct","problem":"Theory type Gauge(x:real,y:real)=y=3*x+1; A,B:Gauge; A.x=2; B.x=A.y; find B.y"}' | nietslov agent
```

The two trips share a speed. The requested duration is **3**. The second
request introduces a new mathematical object. Each instance has its own
input and output. Connecting the first output to the second input gives
a final reading of **22**.

Use `goal::discover` or `construct`. Both accept
`Theory DECL; FACT; ...; find EXPR`. Declare each type in the question
or [include](#shared-definitions) a file that does. The files `shapes` and
`quantities` define the common ones. These definitions specify the model's
assumptions. For example, Motion has a strictly positive duration and
nonnegative distance and speed. Use a scalar rate for signed change. Work in
a single consistent system of units.

- Bind names before use with `A,B:Rectangle` or `k:integer`. Scalar
  domains are `real`, `positive`, `nonnegative`, `integer` and
  `natural` (includes zero). A field such as `A.area` always denotes the
  same quantity. `Segment` contains points, so `S.start.x` is a scalar.
- Define a type with `type Name(field:Type,other:Type)=FACT&FACT`.
  Omit the equals sign and facts for a record with independent fields.
  Inside its definition only its own fields are visible. Types may nest.
  A type must be used. Recursive instantiation and a second definition of
  a type are rejected. Names are case sensitive and begin with a letter
  followed by letters or digits. Underscores separate field paths in
  the compiled model.
- State simultaneous comparisons and equations. Use the scalar expression
  syntax of [Model](#relational-models) with explicit multiplication.
  Each attribute is a scalar wherever an expression accepts one.
  Unit conversions are never implicit.
  The last clause requests one scalar value.

The compiler first binds literal observations, then looks for equalities
that can define remaining fields. It orders dependencies, preserves
constraints even when a field is substituted and leaves cycles as
simultaneous equations. Integer coordinates remain explicit. A directly
observed sign restriction can exclude an otherwise possible root. The
resulting Model is the replayable `interpretation`. A certificate binds
the entire original Theory request. Lean verifies the unfolded model,
including a satisfying instance for a determined result. Applicability
of a type to the situation and the meaning of its defining equations
remain assumptions.

Limits include 1,024 bytes each for the input without its definitions and
for the compiled model, 24 bytes per flattened field name, eight levels below each root, 128 objects
including scalar fields and 128 expanded facts. Model limits apply to
the remaining unknowns and constraints. A determination can fail even
when a value is unique, including when a polynomial factor remains
unresolved.

### Measured objects

```sh
echo '{"operation":"construct","problem":"Measure A:Motion; B:Motion; A=3 km; A=20 min; B.speed=A.speed; B=12 km; find B.time in h","include":["quantities","units"]}' | nietslov agent
nietslov construct '{"problem":"Measure unit m; unit s; unit min=60 s; type Pace(way:nonnegative m,time:positive s,pace:nonnegative s/m)=time=way*pace; P:Pace; P=200 m; P=5 min; find P.pace"}'
```

The two journeys share a speed. The second takes **4/3 h**. Give each
object a name and a type, record literal observations or equal fields,
then ask for one field. Use one declaration per object. A literal can be
a signed integer, decimal or fraction. Supply units on every literal or
omit them throughout. An equality between fields requires matching
dimensions. Omit a field name only when its dimension singles it out.
A length alone cannot distinguish the side of a square from its perimeter.

Units and dimensions come from the question or from an
[included](#shared-definitions) file, here `units` and `shapes`.

- `unit m metre metres` declares a base unit and its other spellings.
  `unit min minute=60 s` and `unit L litre=dm^3` declare multiples.
  Up to eight base units give the axes.
- A field takes its unit after its domain, as in
  `type Pace(way:nonnegative m,time:positive s,pace:nonnegative s/m)`.
  A field without one is a pure number. Add `named` to a field that must
  always be named, as in `areaOverPi:positive m^2 named`.
- Use `cm^2`, `cm²` or `square centimetres` for area, `*` between units, and
  `/` or ` per ` for rates.

An explicit `in UNIT` selects the output basis. Other axes use their base
unit. Without a requested unit, all observations must agree on one scale
per axis.

With `shapes` and `units`, `Measure X:Cube; X.volume=8 L; find X.side in cm`
gives **20 cm**. The clauses correspond to the formal fields. Lean checks
the normalized equations and witnesses. Units and conversions are
assumptions of that mathematical proof.

For a nonnegative target, a projection certificate may include a
`positive_factor` in ascending powers. The verifier checks the original
polynomial identity, an explicit sign restriction and a monic factor
with nonnegative coefficients and positive constant. Such a factor has
no root on the allowed half-line. This can certify a unique positive
side from a volume even when the polynomial does not split into
rational linear factors.

### Relational models

Use `goal::discover` or the text `construct` operation. The same text
works through the agent transport.

```sh
echo '{"operation":"construct","problem":"Model poly u 2; u[1]=3; u(0)=7; find u(4)-u(-4)"}' | nietslov agent
nietslov construct '{"problem":"Model seq natural s 6=5|s(i-1)+2; positive x; rate(total(s),x,3); find x"}' --include relations
nietslov construct '{"problem":"Model rel shear(A,k,B)=B.x=A.x+k*A.y&B.y=A.y; point U=3,7; point V=17,7; real k; shear(U,k,V); find k"}'
```

Start with `Model`, separate declarations and facts with semicolons and
end with `find EXPR`. Use the original measurement units consistently.
A model is a formal statement. The caller is responsible for matching it
to the original wording, including units, object identity and domain.

| Input | Meaning |
|---|---|
| `real x,y`, `positive p`, `nonnegative u`, `integer k`, `natural n` | Unknown scalars. Naturals include zero. |
| `rational x` | Rational coordinate requiring a rational witness. The legacy syntax `inferred real x` remains an alias. |
| `let a=EXPR` | A scoped name for a previously expressible quantity. |
| `poly f 2`, `poly g <=3` | Unspecified polynomials of exact or bounded degree. `f(7)` evaluates and `f[2]` refers to the quadratic coefficient. |
| `point A`, `point B=u,v` | Unknown or given point with coordinates `A.x`, `A.y`. |
| `seq integer a 4=4,3,7,9` | Four entries in order. `a(1)` is first. `total(a)` and `avg(a)` require a complete sequence. |
| `seq real b 6=1\|b(i-1)/2` | Initial terms before the bar, then the update for each remaining one-based index `i`. Terms may depend on earlier terms and scalar unknowns. Indices must be closed. |
| `rel link(a,b,t)=a+2*b=t&a>0` | Relation defined by simultaneous comparisons separated by `&`. Uppercase initial parameters are points, lowercase are scalars. Only formal parameters are in scope. Each definition must be used. |

The file `relations` defines these. [Include](#shared-definitions) it to use them.

| Relation | Meaning |
|---|---|
| `rate(a,t,r)`, `ratio(a,b,c,d)` | Uniform amount over positive duration, or equal ratios with both divisors nonzero. |
| `distance(A,B,d)`, `midpoint(A,B,M)`, `collinear(A,B,C)` | Nonnegative Euclidean distance, midpoint or collinearity. |
| `parallel(A,B,C,D)`, `perpendicular(A,B,C,D)` | Directions of AB and CD, each with distinct endpoints. Parallel includes coincident lines. |
| `turn(A,C,B)`, `translate(A,u,v,B)`, `reflectX(A,k,B)`, `reflectY(A,k,B)` | B is A after a counterclockwise quarter turn around C, a translation, a reflection across x = k or one across y = k. |

Use `=`, `!=`, `<`, `<=`, `>` or `>=` for one comparison. Write
multiplication explicitly. Division requires a nonzero constant divisor,
except in an objective with [one free coordinate](#one-free-coordinate).
Use powers from 1 to 32. Model, Theory and Space share the same scalar
operations as Evaluate. Variance, dot products, determinants and traces
accept polynomial entries. Order statistics, rounding, absolute value,
square roots and natural-number operations normally require known arguments.
[Composed targets](#composed-observations), [finite spaces](#finite-spaces)
and [periodic observations](#periodic-observations) can also use bound variables.
For example, `Space x,y in 1..3; probability det([[x,1],[y,1]])=0`
returns 1/3. An unsupported operation on a bound variable stays unresolved.

A complete Model sequence can supply the entries to `sum`, `product`, `mean`,
`sumsq`, `pvar`, `svar`, `min`, `max`, `range` or `median`, subject to the same
restrictions. For example, `Model real x; seq real a 4=x|a(i-1)+3; a(4)=17; find mean(a)`
determines the starting term and returns 25/2.

Names start with an ASCII letter followed by ASCII letters, digits
or underscores, up to 24 characters. Keywords, built-ins and i are reserved.
Each request has at most 1024 bytes, eight unknown scalar coordinates
including coefficients, eight equality rows, 64 terms per sequence and
256 closed checks. Expansion limits also apply.

**Proof boundary.** Scalar and point bindings expand structurally.
A polynomial of exact degree requires a nonzero leading coefficient.
Closed sequence terms are evaluated once, with separate checks on steps
and indexed lookups. Each symbolic term expands into its defining expression
with the original domain guard. Lean checks the expanded polynomial and
the closed indices. A closed model returns a value. With unknowns,
a determined answer includes an admissible assignment. The equality
proof can cover a larger domain. One rational witness must satisfy
every original comparison and integrality requirement. The existence
check prevents contradictory data from implying an answer.

For an affine observation the solver can project simultaneous linear
conditions onto its value to exclude candidates, including endpoints
ruled out by a strict inequality. The optional `projection.excluded` array holds
root and power pairs. Both retained and excluded factors participate
in the checked identity. Lean checks the expanded equations, rational
witness and any necessary restriction on the requested root in an ordered
field. It trusts the translation from declarations to that statement.
Unresolved cases include irrational witnesses and some nonlinear
restrictions. A search limit gives `unknown`.
A local relation introduces hypotheses. Supplying an inferred theorem or
a reduction as a hypothesis changes the question.

### Factored search

```sh
nietslov construct '{"problem":"Model natural u,v,w,t; u>0; v>0; w>0; u^2+2*v^2+3*w^2=t^2; minimum t"}'
nietslov run factored-search --output factored
```

When a scalar `Model` extremum exceeds the dense expression limit,
`goal::discover` can keep a shared graph. Each `let` references its
defining node. A larger [finite space](#finite-spaces) is read as the same
kind of graph. The optional `Discovery.factorization` reports variables,
nodes, constraints after compression and the size of one complete pairwise
`all_different` group. A graph can accompany `unknown`. Only a certificate
supplies an answer.

For a best value over whole numbers, discovery also tries the graph after a
dense attempt fails. Ranges carried through every row, in both directions,
bound each unknown once the value is bounded. If the ranges hold no point,
the answer is empty. Otherwise a bound seven past the best value the rows
allow leaves a [finite question](#how-finite-questions-are-answered), and so
does a bound eight times as far, and so on. The first of these with an
answer has the best value. A maximum moves down from the greatest value the
rows allow in the same way, as in `maximum 5-2*v`. When the rows fix the best
value but not every unknown, the search looks for a point with that value in
growing boxes. A product that has to be zero, such as
`(x^3-27)*(x^3-125)=0`, splits the question in two, at most eight times, and
the better answer of the parts is the answer. A finite question lists at most
65,536 values of each unknown. Where an unknown has more, an equation that
holds it alone, as c·y^k beside terms without it, gives it as an exact root
once the rest are known, where only one root can hold. The search then lists
only the other unknowns, equation by equation (`join`), the one with the
fewest unknowns still open first, and at most 4,194,304 choices for each. It
remembers what each equation allows, sorted by the unknowns it shares with the
ones before, and checks every equation as soon as its unknowns are known.
Where an equation has more choices, the bound on the value grows in finer
steps, halfway from the last one listed. A box where all equations together
have at most 16,384 choices is listed this way first, before it becomes a
finite question. A minimum that stops early reports in `excluded_through` the
bound up to which every value is ruled out.

```sh
nietslov construct '{"problem":"Model natural x,y,z,t; x>0; y>0; z>0; 16*x^4+26*y^4+31*z^4=t^4; minimum t","budget":{"work":350000,"table_bytes":65536}}'
nietslov run power-windows --output windows
nietslov construct '{"problem":"Model natural a,b,c,d; a>0; b>0; c>0; d>0; a<c; 2*a^2+b^3=2*c^2+d^3; minimum 2*a^2+b^3"}'
nietslov run ordered-representations --output ordered
```

A `sublevel` certificate
contains an attaining assignment. Native verification checks the original
equations and inequalities and repeats the search. An empty answer of such a
search repeats the search of its box. There is no Lean export.
Work charges every node and row in each round that narrows the ranges, the
finite questions and the first dense attempt. The search equation by equation
charges one unit for 1,024 steps: a listed choice, or a node worked out for an
equation that is checked or solved. The default budget is 16,384.
[Explicit limits](#search-resources) control discovery and native replay.
Incomplete searches, table limits and arithmetic overflow leave the
answer open.

The graph of a model accepts up to 2 MiB of input, 4,096 names and 65,536
comparisons. It supports integer constants, addition, subtraction,
multiplication, positive integral powers up to 32, `max` and square
determinants of order at most 12.

### Checking a table in Lean

```sh
nietslov construct '{"problem":"Space a,b,c,d,f,g,h in 1..6; where max(a,b)>=c; sum a*b"}'
nietslov run table-proofs --output tables
nietslov verify --verifier lean - < tables/certificate0.json
```

Lean can check a count, sum, mean, probability or optimum over finite
integer choices without going through the choices. The exported file
first states the whole question. For the example above it reads:

```lean
def d0 : List Int := [1, 2, 3, 4, 5, 6]
noncomputable def output : List Int :=
  d0.flatMap fun (v0 : Int) => -- a
  d0.flatMap fun (v1 : Int) => -- b
  d0.flatMap fun (v2 : Int) => -- c
  d0.flatMap fun (_v3 : Int) => -- d
  d0.flatMap fun (_v4 : Int) => -- f
  d0.flatMap fun (_v5 : Int) => -- g
  d0.flatMap fun (_v6 : Int) => -- h
  only (max v0 v1 ≥ v2) <|
  [v0 * v1]
```

`output` has one entry for every choice that meets the conditions. The
theorem `certified` is a statement about this list. Repeated entries of a
domain count separately. A draw adds the condition `[v0, v1, v2].Nodup`. If its
list repeats a value, the unknowns are places in the list and `pick d0 v0` is
the value at place `v0`. A `pick` asks for places in increasing order.

| Answer | Theorem |
| --- | --- |
| Count | `output.length = N` |
| Sum | `output.sum = S` |
| Mean | `output ≠ [] ∧ (output.sum : Rat) / output.length = q` |
| Probability | `Given.output ≠ [] ∧ (output.length : Rat) / Given.output.length = q`, where `Given` leaves out the event |
| Maximum | `m ∈ output ∧ ∀ a ∈ output, a ≤ m` |
| Maximizer | `gives x y = [m] ∧ ∀ a ∈ output, a ≤ m`, where `gives` is the same question at one choice |
| One value for all choices | `z ∈ output ∧ ∀ a ∈ output, a = z` |
| Nothing allowed | `output = []` |

Two partial choices can share the rest of the calculation when every
unfinished condition and the unfinished target have the same value so
far, and when every unfinished draw has used the same set of values. The set
is one number with a bit for each value.
[`lean/Table.lean`](../lean/Table.lean) proves for all questions of
this form, in any order of the variables, that merging them changes no
answer. The exported file writes one short function per variable. Lean
checks that these functions are the table of the question above and then
evaluates them in its kernel, which computes equal calls once. The file
contains nothing from the native table except the order of the variables.

The supported operations are addition, subtraction, multiplication,
powers, `min`, `max`, absolute value and remainders by a positive
constant. Fractions, other functions and determinants have no table.
The exporter fills the same table first. A wrong answer gives
`answer does not follow`. A table that would take Lean more than about
fifteen seconds or two gigabytes gives `Lean table limit`, even if native
replay is fast.

If the conditions only say that unknowns differ, apart from conditions
about a single unknown, values are interchangeable as long as the same
open unknowns may still take them. [`lean/Colours.lean`](../lean/Colours.lean)
proves this, and counts with one step for all such values.

If all unknowns are one draw and the conditions are linear equations,
unknowns with the same factors in each equation form a team, and the
equations may fix the sum of each team.
[`lean/Values.lean`](../lean/Values.lean) then deals out one value after
the other, the largest first, and proves that only the open places and the
open sum of each team matter. If a mix of the equations has no solution in
whole numbers, that is the proof that there is no choice.

The exporter uses either way if it takes Lean less time than a table. The
question and the theorem stay the same.

[Joined points and loops](#joined-points-and-loops) are stated as
`Joined directed points (chosen pairs)` and `LoopFree directed (chosen
pairs)`, where each pair has the condition under which it is chosen. Of the
pairs that are already chosen the table keeps only which points lead to
which. A point leaves as soon as no open pair touches it.
[`lean/Paths.lean`](../lean/Paths.lean) proves that this changes no answer.
The file contains it only if the question has such a condition.

### Attained bounds

```sh
nietslov construct '{"problem":"Model real u,v; u>=0; v>=0; 2*u+v<=17; u+3*v<=21; maximum 4*u+3*v"}'
echo '{"operation":"construct","problem":"Model real x; x>=-2; minimum x/3+7"}' | nietslov agent
```

End a `Model` with at least one unknown with `minimum EXPR` or
`maximum EXPR`. The same requests work through `goal::discover`.
The result has goal `minimum` or `maximum`. The answer contains the exact
`value`, one attaining assignment in `example` and a proof that no allowed
assignment does better. It has one of three kinds.

* `bound` carries a [sum of squares and rows](#bounds-by-sums-of-squares).
  This is the usual kind. The first example returns 39 at (6, 5).
  Multiplying the two upper bounds by 9/5 and 2/5 gives exactly this value,
  and the proof says so with
  `{"rows":[2],"basis":["1"],"gram":[["9/5"]]}` and
  `{"rows":[3],"basis":["1"],"gram":[["2/5"]]}`.
* `extremum` names an `identity`. That is `critical` for
  [one free coordinate](#one-free-coordinate) and `sublevel` for
  [whole numbers](#integer-domains).
* `algebraic_extremum` gives an irrational best value for one free
  coordinate.

Native verification checks the identity and evaluates every premise and the
objective at the example. Lean proves the inequality over an ordered field
and checks an exact rational assignment including any integer or
disequality conditions.

The rows may leave an unknown only a few values. In `Model real s,t;
t=s^3+2*s; (t-4)*(t+1)*t=0; t!=0; minimum 2*t+3` t is −1 or 4. The minimum is
1 at t = −1. There s is the real root of s³ + 2s + 1, which the example
gives as an exact number `root([1, 2, 0, 1], lower, upper)`.

For extrema on integer coordinates (including naturals) the reader rounds a
one-variable affine inequality inward to its equivalent closed integer bound.
For example, `n<6` and `2*n<=11` both yield `n<=5`. This step precedes the
proof.

The value must be attained at an allowed point. Open endpoints, missing
witnesses, unbounded objectives and exhausted resources can all give
`unknown`.

#### One free coordinate

```sh
nietslov construct '{"problem":"Model real x; maximum (2*x-1)/(x^2+2)"}'
nietslov construct '{"problem":"Model real x,h; x^2*h=32; x>0; minimum x^2+4*x*h"}'
nietslov construct '{"problem":"Model positive x; minimum 2*x+3/x"}'
```

If no other method proves a bound, the solver tries to write the objective
with a single coordinate. An equation that is linear in a coordinate gives it
as a quotient of polynomials in another one. The first maximum is 1/2 at
x = 2. The minimum of the second objective is 48 at (4, 2).

The real roots of the derivative, of each divisor and of each condition cut
the line into intervals. The objective is monotone on every interval. Its
values at the cuts and its limits at open ends therefore decide. For integer
coordinates the first and last integer of every interval take the place of
the cuts. The free coordinate is rational if it is declared `rational`, or if
a rational coordinate is a fraction of degree one in it. An irrational cut
then counts only as a limit. `Model rational x; (x^2-2)^2*(x-5)>=0; minimum
x^2` has the minimum 25 at x = 5, because x = √2 is excluded.

A rational optimum has kind `extremum` and the identity `critical`. Replay
does not repeat the search. It evaluates the objective at the example and
proves that the difference from the value keeps one sign under the
conditions. Any other optimum has kind `algebraic_extremum`. The last minimum is 2√6 at x = √6/2. Its `value` and every entry of `example`
are exact numbers. A fraction is text, such as `"3/2"`. Any other number has
these fields:

| Field | Contents |
|---|---|
| `closed` | A formula with a square root, or null. |
| `polynomial` | Integer coefficients in ascending order. |
| `lower`, `upper` | Rational ends. Exactly one root of the polynomial lies between them. |

Replay derives an algebraic optimum again.

`lean_source` exports both kinds. The theorem holds in every ordered field
of characteristic zero. It solves the equations in the order of the
elimination, so every condition, divisor and difference from the value
becomes the sign of a polynomial in the free coordinate. An equation first
loses every factor that it shares with a condition `≠`. Rational cuts split
the line into pieces. On each piece a polynomial equals a positive
number times powers of distances to the cuts, or keeps the sign of its
Bernstein coefficients after the piece is halved. For an algebraic optimum
the claim covers every root t of the example's polynomial between its
rational ends, and the kernel checks that the polynomial changes sign
there. The difference from the value at s, times the squares of the
divisors at s and t, is (s − t)² times the divisor at s times a polynomial
in t, modulo the polynomial of t. The interval is halved until that
polynomial, the conditions and the divisors keep one sign on it. Where the difference vanishes faster than (s − t)², as for
(x² − 2)² at x = √2, the reason is `turning point has no Lean export`. So
it is where the conditions leave only a few irrational points, as
b = a² − 2, a = b² − 2 and a ≠ b do. A theorem about a whole unknown covers
all real ones too, so x² − 3x with its best whole x = 1 has no export either.
A polynomial of degree above 12, more than 32 cuts or more than 64 pieces in
a subdivision give `Lean table limit`.

The objective may divide by an unknown expression. No divisor may vanish
under the conditions, even if it cancels. The other coordinates must follow
from the equations, with up to 16 coordinates in all, at most 512 terms and
degree 64 after each step and 128 conditions. The work grows with the degree
and with the length of the coefficients. Quotients in several free
coordinates need a [sum of squares](#bounds-by-sums-of-squares).

An open question states the `reason`. The first five are final:

| Reason | Example |
|---|---|
| `the objective is unbounded` | `Model real x; x!=0; minimum x+1/x` |
| `the bound is approached but not attained` | `Model positive x; minimum 1/x` |
| `a divisor vanishes on the domain` | `Model real x; minimum 1/x` |
| `inconsistent conditions` | `Model real x; x>2; x<1; minimum x+1/x` |
| `no rational point attains the bound` | `Model rational x; x>0; minimum 2*x+3/x` |
| `a quotient needs a single free coordinate` | `Model real x,y; minimum x/y+y/x` |
| `a rational coordinate is a fraction of higher degree in the free one` | `Model rational x; real y; x=y^2; y>0; minimum 2*y+3/y` |

A divisor that is zero everywhere vanishes on the domain unless the
conditions leave no point, as in `Model real x; x^2<0; minimum 1/(x-x)`.

### Possible values

```sh
nietslov construct '{"problem":"Image x*y given (x*y-1)*(x*y+2)=0"}'
echo '{"operation":"construct","problem":"Image x given x^2=1"}' | nietslov agent
```

Use `goal::discover` or `construct` with `Image EXPR given EQUATIONS`.
For unrestricted polynomial observations the claim holds in every field
of characteristic zero. `answer.values` lists the distinct values in
increasing rational order. Each entry in
`answer.examples` gives one assignment for the value at the same index.
Empty arrays certify inconsistency. The examples need not exhaust the
assignments. For the first request above the product is either −2 or 1,
with infinitely many choices of x and y for either product.

`Determine` still requires one common value and a nonempty solution set.
A `relations` composition derives consequences from polynomial premises
before introducing the observation. It can cancel factors with explicit
nonzero guards and eliminate a coordinate from a single equation with a
provably nonzero monomial coefficient. A constant remainder still requires
an admissible witness. A pure cube with a rational root determines its
coordinate over ordered fields.

`Image` first multiplies the observation by itself and rewrites every power
with the equations, until the powers depend on each other. The roots of that
dependence are the only possible values. For each of them the solver adds
the value as another equation and looks for an assignment. If the powers stay
independent it eliminates the other unknowns instead. For example,
`Image b given a^2+b^2+c^2=101; a*b+b*c=54; a*c=8` gives −9, −6, 6 and 9.
`nietslov run hidden-relations --output relations` exercises both paths.

For unrestricted nonlinear equations, it first tries the original
unlifted representation. If that does not settle the observation,
it asks the same projection question as `Image` and accepts a singleton.
For a quadratic in two unknowns, discriminant endpoints can suggest
integer slices to search for a witness. Failure to find a point supplies
no evidence against a value.

When several given equations have the same leading monomial, direct
cancellation can expose a lower-degree equation before substitution.
The solver tracks the linear combination in the original coordinates.

The optional `projection` field of a goal certificate supplies a polynomial
identity. Let fᵢ be the left side minus the right side of each given
equality, followed by t minus the requested expression. Each entry
in `multipliers` is a sparse polynomial hᵢ encoded as pairs of exponent
vectors and rational strings. Coordinates follow the first appearance of
variables in the target, then the givens, with t last. Terms have strictly
increasing lexicographic exponent vectors. Native replay multiplies out

```text
sumᵢ hᵢ fᵢ = productⱼ (t − valueⱼ)^powersⱼ
```

and checks every example against the original equations and observation.
An optional `positive_factor`, a monic polynomial in t with ascending
coefficients, also multiplies the right side. It must have no zero on
the declared domain. Replay accepts nonnegative coefficients with a positive
constant for a nonnegative observation, the same with only even powers for
real unknowns, and for the image of one real unknown any polynomial whose
exact count of real roots is zero.
The exponents in `powers` belong to this identity. They carry no claim
about the number of assignments. Lean checks the identity before using
the givens, then proves coverage and existence for each reported value.
Projection certificates have depth zero. Verification uses the supplied
identity and examples without searching for them.

This is a bounded search. Up to 64 rows, 4,096 terms per polynomial, total
degree 64 and a final covering polynomial of degree at most 32 are
supported. The budget counts term operations, specializations, root
search and the closing arithmetic checks. Unresolved factors, missing
rational witnesses and exhausted resources can all give `unknown`.
For example, the image of x² given x² = 2 depends on the field. The
solver cannot give one set with rational witnesses for every field.

### Real quadratic witnesses

```sh
nietslov construct '{"problem":"Model real a,b; a+b=7; a*b=11; find a^4+b^4"}'
```

A real declaration in `Model`, `Theory` or a recovered number group
allows irrational coordinates. For example, `Theory x:real; x^2=7; find x^4`
and `Let x be a real number. If x^2=7, find x^4.` both replay as
`Model real x; x^2=7; find x^4` and give 49. A bare `Determine` request
supplies no such domain.
If a projection fixes a rational value but rational witness search
fails, Nietslov can restrict the equations to an affine line. A quadratic
on that line may supply a common square root. In this example the
coordinates are 7/2 − √5/2 and 7/2 + √5/2 and their fourth powers sum
to 487. A polynomial identity separately proves uniqueness of the value.

An optional `projection.quadratic` contains a positive integer `square`
as a string and one pair of rational strings per coordinate in variable
order. A pair [a, b] represents a + b z with z² = square. All coordinates
share z. The readable `answer.example` must match those pairs. Native
verification substitutes into the original equations and the requested
expression and checks the constant and linear coefficients modulo
z² − square. It rejects a mismatch even when the displayed value is right.

Lean proves the theorem over an ordered field with square roots of all
nonnegative elements, a property of the reals. The theorem explicitly
quantifies this property and checks nonnegativity before using it.
The extension also accepts `Determine … given … over the reals` and an
explicit declaration such as `Real x,y satisfy x+y=6 and xy=7. Find x^2+y^2.`
The declaration must cover exactly the variables in the request. Unknown
point coordinates and nonnegative real variables admit a shared square
root. When a coordinate must be nonnegative the checker requires a
nonnegative offset and coefficient of the nonnegative root. For example,
two distance equations can imply an affine constraint by cancellation
while the shared distance is irrational. A restriction involving only
fixed rational coordinates can be checked directly. Integer conditions
still require a rational witness. Unrestricted
`Determine` and `Image` retain the field-independent guarantee above.

For `Determine 1/u+1/v given u+v=9; u*v=14 over the reals`, the result
is 9/14. For a variable denominator, projection keeps the numerator N
and denominator D of the requested expression and a product G of
all divisor conditions, including those in the givens. The graph
equation is G(tD−N) = 0. If a cleared solution makes any divisor zero
then every t satisfies this equation there, so a finite covering
identity is impossible. The engine can therefore abstain even if the
answer would be unique after excluding those points. Lean checks
definedness and the conclusion in the original expressions.

### Composed observations

```sh
nietslov construct '{"problem":"Determine abs(x+y) given x^2+y^2=65; x*y=28"}'
echo '{"operation":"construct","problem":"Image max(x,y) given x+y=4 over 0..4"}' | nietslov agent
nietslov run composed-observations --output composed
nietslov verify --verifier native - < composed/certificate4.json
nietslov verify --verifier lean - < composed/certificate4.json
```

The first request proves that the sum is either −11 or 11. Both give
11 after taking the absolute value. The second returns 2, 3 and 4.
Use `Determine … given …` or `Image … given …` with polynomial equations.
For nonpolynomial targets the solver can project operands, condition later projections
on earlier values and reject combinations that violate a linking equation.

A `Model` or `Theory` declaration can use the same scalar operations.
For example, `Model integer x; x^2=9; find abs(x)` returns 3. For a bounded
natural domain, the finite plan filters the points by every condition
before evaluating a polynomial or scalar target. With integer coordinates,
an affine lower bound that excludes −1 and every smaller integer also
establishes nonnegativity. The original bound still applies.

A projection can cover several possible inputs giving the same output.
If that fails, a model can instead determine a single rational operand
under its original restrictions. For example,
`Model real z; z^2=576; z>0; find sqrt(z+1)` gives 5. The restriction
excludes the negative root before taking the square root. Omitting
`z>0` leaves the request unresolved. Rejecting one example alone cannot
exclude a whole branch.

The `determined` plan has one step. Its projection proves the operand
has exactly one value and supplies an admissible assignment. The final
calculation may use that value repeatedly. For example,
`Model real r; r^2=26; find (r^2)/(r^2)` returns 1. Its quadratic
witness establishes existence over the reals. The scalar calculation
only uses 26. The same witness restrictions apply on replay. Native and
Lean verification also check closed calculations in the premises, such
as `Model real t; t^2=sqrt(625); find abs(t)`.

A nonempty image requires a solution even for a component that
contributes no operand.
An undefined operation on any feasible branch leaves the request open.
For example, `Determine sqrt(x) given x^2=4` has a negative branch.
For `Determine x/x given x^2=x` the branch at zero prevents cancellation.
Even `0*(1/x)` requires a proof that x cannot vanish.

A depth-zero goal certificate may carry `composition` in place of
`projection`. Its `plan` selects shared expressions, coordinates, a whole
system, connected components, a finite integer index or a determined operand. Within each
component coordinates follow their order of appearance in the givens.
The `steps` list contains the ordered local images, examples and
projection identities.
The checker reconstructs each local question and every required child
from the original request and preceding results. It checks the identities,
tests every link and reconstructs the complete image and final witnesses.
For the finite plan the steps are empty and replay rebuilds the index.
Omitting a case or supplying an extra step invalidates the certificate.

One real reduction also uses an empty `steps` array. The `moments`
plan takes the first n power sums of n variables for 2 ≤ n ≤ 4.
For a sum of the same rational function of each variable, the power
sums fix the multiset. The witness supplies every root including repeats.
Lean checks the annihilating polynomial and interpolates the function
on its distinct roots, checking every denominator. A pole, an incomplete
set of powers or failure to split the polynomial over the rationals
prevents this reduction.

Lean proves the original conclusion, including an assignment for each
reported value. Polynomial covers use characteristic-zero fields. Targets
with deferred scalar operations use rational arithmetic and explicit
domain conditions. Integer domains use bounded natural numbers and Lean
checks any inferred bounds. The native checker and Lean export require
no new search for a projection. Lean may need more resources for large
case splits or boxes.

The default 16,384 work units are shared across direct search, attempted
plans, splits and joins. Larger systems reserve part of this allowance
for composition. The direct control can therefore explore a single
projection further. Each composition allows up to 128 projection steps,
256 live rows and 256 distinct results. Exhaustion gives `unknown`.

### Observations and definitions

```sh
nietslov construct '{"problem":"Determine (u+2v)^5 given 3u+6v=15"}'
nietslov construct '{"problem":"Let f(t)=t^3-2t and g(z)=3z+4. Evaluate f(g(-2))"}'
echo '{"operation":"construct","problem":"Let f(x)=(2x-5)^2. Solve f(t)=9"}' | nietslov agent
```

A value request may start with `If EQUATIONS,` or `Given EQUATIONS,`.
It may instead place the equations after `given`, `when`, `if`, `where`
or `at`. Include all
premises, including ones unrelated to the requested expression.

Use `Let f(t)=EXPR. REQUEST` or `Define f(t)=EXPR. REQUEST` for a unary
polynomial. Up to eight definitions can appear together in declaration
order. Each body may use its own parameter and earlier functions. It
cannot depend on any other variable. Names for functions and parameters
are single letters. Calls expand by structural substitution with a
512-node limit per substitution. An undefined argument is rejected even
when the function is constant. The certificate retains the complete text.
Lean sees the expanded expression. The translation, including expansion
of definitions, remains outside its proof.

For a nonlinear polynomial observation with affine equations, Nietslov
finds a particular solution and a basis for all possible changes of the
variables. It substitutes this representation into the observation.
Only a constant polynomial gives a unique value. This trial uses one
matrix entry per row and coordinate plus one normalization. The optional
`parameters` field reports the dimension of the solution space, including
zero for a unique point. If expansion exceeds the limit, the solver can
still try multiplying the equations as above. Explicit finite integer
domains continue to use their own index.

### Closed operations inside a request

```sh
nietslov construct '{"problem":"Determine (x+y)^2 given x+y=choose(8,3)"}'
nietslov construct '{"problem":"Count x+y=choose(5,2) over nonnegative integers"}'
echo '{"operation":"construct","problem":"Sum sqrt(4)*j for j=1..n"}' | nietslov agent
```

Arguments are normally closed and evaluated before search, including
inside constraints and function definitions. A [composed observation](#composed-observations)
can also evaluate these operations in the target after proving a finite
set of possible arguments. Lean checks the domain
and exact value together with the requested conclusion.

| Expression | Domain and result |
|---|---|
| `abs(x)`, `floor(x)`, `ceil(x)` | Absolute value, floor or ceiling of a rational |
| `sqrt(x)`, `\sqrt{x}` | Nonnegative rational square root, if exact |
| `factorial(n)`, `n!` | Factorial of a natural number up to 128, including 0! = 1 |
| `choose(n,k)`, `\binom{n}{k}` | Natural arguments up to 128, zero when k exceeds n |
| `gcd(a,b)`, `lcm(a,b)` | Greatest common divisor or least common multiple of two natural numbers, zero for (0,0) |
| `mod(a,b)` | Nonnegative remainder for natural a and positive b |

Numerators and denominators at these boundaries are limited to 1,024 bits.
Write `3! = x` with a space to avoid `!=`. Double factorials and irrational
roots return `unknown`. `Determine sqrt(x) given x=4` returns 2.

### Observations of finite lists

```sh
nietslov construct '{"problem":"Solve mean(a,7,10)=6"}'
nietslov construct '{"problem":"Evaluate median(13,-5,2,7)"}'
nietslov construct '{"problem":"Determine dot([25%,75%],[r,s]) given r+3s=48"}'
echo '{"operation":"construct","problem":"Count sumsq(r,s)=25 over 0..5"}' | nietslov agent
```

List entries are expressions. Each occurrence counts, including duplicates.
Use nonempty comma-separated lists inside calls. The following operations
compose with other expressions in a single request.

| Expression | Meaning |
|---|---|
| `sum(a,b,c)`, `product(a,b,c)` | Sum or product of all entries |
| `sumsq(a,b,c)` | Sum of their squares |
| `mean(a,b,c)` | Arithmetic mean |
| `pvar(a,b,c)`, `svar(a,b,c)` | Sum of squared deviations from the mean divided by n or n−1 |
| `dot([a,b],[c,d])` | Sum of pairwise products of two equally long vectors |
| `min(a,b,c)`, `max(a,b,c)`, `range(a,b,c)` | Minimum, maximum or maximum minus minimum |
| `median(a,b,c)` | Middle entry after sorting, averaging both middle entries for even length |

A sample
of size one gives `unknown`. Order comparisons use rational entries,
either closed or proved case by case in a composed target. Lean sorts
them independently. Integer constraints accept sums, products, squares
and dot products of integer expressions. They exclude divisions and
variances.

An attached percent sign divides by 100. Write
`12.5% * 16`. An apparent remainder such as `17%5` is rejected.
Percentages return exact rational values.

### Matrix observations

```sh
nietslov construct '{"problem":"Evaluate rank([[2,4,0],[1,2,0],[0,0,3]])"}'
nietslov construct '{"problem":"Compute inverse([[2,-1],[-4,2]])"}'
nietslov construct '{"problem":"Evaluate $\\det\\begin{pmatrix} 3 & 4 \\\\ 2 & 5 \\end{pmatrix}$"}'
echo '{"operation":"construct","problem":"Evaluate eigenvalues([[2,1],[0,2]])"}' | nietslov agent
```

Use a rectangular list of nonempty rows. In the table, replace A with
the entire matrix. The reader also accepts a single TeX `matrix`,
`pmatrix` or `bmatrix` environment. Indices start at zero.

| Request | Result |
|---|---|
| `Evaluate rank(A)` | Number of independent rows, their indices and weights reconstructing every row |
| `Evaluate nullspace(A)` | Basis vectors as rows and the free columns used to read their coefficients |
| `Evaluate inverse(A)` | Entries of the two-sided inverse or a nonzero left kernel vector proving singularity |
| `Evaluate charpoly(A)` | Coefficients and powers of the characteristic polynomial det(tI − A) |
| `Evaluate eigenvalues(A)` | Complete list of eigenvalues with algebraic multiplicities when the characteristic polynomial splits over the rationals |
| `det(A)`, `trace(A)` | Scalar expressions that can also appear in equations, observations, counts and calculus |

Rank and nullspace accept rectangular matrices. The other operations
require square matrices. Each dimension is at most six, reduced to
four for determinants, characteristic polynomials and eigenvalues.
The ordinary expression limits also apply. Only determinants and
traces allow unknown entries. Inside `trace` or `det`, an exponent from 1 through
32 applies to the square matrix itself. A matrix of the same dimensions
may then be added or subtracted. For instance
`Evaluate trace([[1,2],[3,4]]^2)` returns 29. Expansion of the diagonal
products shares a limit of 512 copied expression nodes.
For example, `Determine det([[u,v],[1,1]])
given u-v=11` has the value 11 while both entries remain free.

For a free 3×3 real matrix a separate representation accepts nine distinct
scalar names in a single declaration. Give the trace, trace of the square
and either the determinant or trace of the cube as rational constants
in any order. In the latter case Newton's identities recover the determinant.
Repeat the same matrix
in each expression, as in `nietslov examples trace-of-a-seventh-power`.
From these three invariants the characteristic polynomial determines a
third-order recurrence for all power traces. A companion matrix witnesses
the givens. Lean proves the recurrence for arbitrary matrix entries and
checks the witness. The work charge is nine entries plus three per power.

Rank and nullspace cost one unit per entry. Inversion also charges
for the identity matrix. Polynomial goals use their existing budgets.
Lean checks row reconstruction and independence, equivalence to the
nullspace parametrization, both inverse products or a nonzero
annihilator. Determinants are translated to polynomial expressions by
cofactor expansion. Lean checks the resulting equations and identities.

### Polynomial calculus

```sh
nietslov construct '{"problem":"Differentiate (2x-3)^5"}'
nietslov construct '{"problem":"Let f(t)=t^3-7t+2. Find f\u0027(3)."}'
nietslov construct '{"problem":"Integrate 5 with respect to y"}'
nietslov construct '{"problem":"Evaluate $\\int_{-2}^{3} (2x+1)\\,dx$."}'
echo '{"operation":"construct","problem":"Integrate (x+2)^2 from -1 to 3"}' | nietslov agent
```

Use one variable and a polynomial of degree at most 12. State the
variable for a constant. An evaluation point or integration bound
can be a signed integer, decimal or fraction. Write `at x=3` for
evaluation, or give the function definition and ask for `f'(3)`.
Use an explicit group for a sum following a typeset derivative
operator. Typeset integrals require a differential such as `dx`.
Unbound variables, nonconstant divisors and unsupported conditions
return `unknown`.

All coefficient vectors start with the constant term. The trial uses
one unit of work per input coefficient including zero coordinates.

| Answer kind | Contents |
|---|---|
| `derivative` | Variable and derivative coefficients. Optional `at` and `value` specify the point and slope. |
| `antiderivative` | Coefficients of the primitive with zero constant. Add any constant when `arbitrary_constant` is true. |
| `integral` | Variable, original `from` and `to`, coefficients of a `primitive` and the signed `value`. Reversing the bounds reverses the sign. |

Native verification checks a polynomial identity by simultaneous Horner
evaluation of a polynomial and its first-order change. The number of
distinct checks exceeds the degree of the possible difference. The
[Lean proof](../lean/Calculus.lean) works over linearly ordered fields
and quantifies over all points or all sufficiently fine tagged
partitions. It requires the pinned Lean toolchain and its standard library.

### Polynomial sums

```sh
nietslov construct '{"problem":"Sum (u+2)^4/7 for u=0..m"}'
nietslov construct '{"problem":"Evaluate $\\sum_{j=2}^{7} (2j+1)$."}'
echo '{"operation":"construct","problem":"Let f(t)=t^3-2t. Sum f(k) for k=2..17"}' | nietslov agent
```

Bounds are inclusive. Use a nonnegative integer as the lower endpoint
and either a nonnegative integer or a different single letter as the
upper endpoint. Numeric endpoints have at most 48 digits. The summand
is a rational polynomial in the index alone, of degree at most 12,
with at most 1,024 bits per coefficient after clearing denominators and
the same limit on the denominator. Group additive summands in parentheses
in LaTeX. The parser declines expressions with unclear scope.

For `answer.kind = "sum"`, read `coefficients` in order of increasing
power of `upper`. Use the polynomial when the endpoint is at least
`start` and `below_start` (zero) otherwise. A symbolic endpoint ranges
over all natural numbers and has `value: null`. A numeric endpoint also
returns the exact `value`. For degree d the budget counts (d+1)(d+2)
entries, independent of the number of terms.

Native replay checks the boundary and the polynomial difference identity
at d+1 distinct arguments. The degree bound makes this exact. The Lean
proof uses induction on the number of terms, including a proof of the
empty interval. It evaluates a numeric result only after proving the
general formula.

### Complete root sets

```sh
nietslov construct '{"problem":"Solve y^4=4*y^2 over the reals"}'
```

For one nonlinear equality in one variable, `Solve` can return `roots`
as sorted pairs of exact values and positive multiplicities. The
example gives `[["-2",1],["0",2],["2",1]]`. An explicit `over the reals`
or `over the complex numbers` is supported when the conclusion holds over
every field of characteristic zero.

The index searches for rational roots after clearing denominators. For
primitive leading coefficient a > 0, every rational root x has integral
a·x and |a·x| is at most a plus the largest absolute nonleading coefficient.
`root_search` records this scale and radius, index states, candidates and
remaining degree. The index accepts degrees through 12 and a radius under
2⁶⁴. Work counts states, addressed candidates and exact division attempts.
Native verification of rational roots uses exact division without
repeating the search. Lean checks the product identity and the
equivalence between the equation and the stated solution set.

### Irreducible factors

```sh
nietslov construct '{"problem":"Factor 3y^4/7-12*y^2/7"}'
nietslov construct '{"problem":"Factor x^4+4*y^4"}'
```

`Factor` writes a polynomial with rational coefficients as a rational
`scalar` times powers of `factors` that no product of two polynomials
with rational coefficients gives. Each factor lists its `terms` as
exponent vectors in the order of `variables` with whole coefficients,
in increasing order of the vectors. The coefficients have no common
divisor and the last term is positive. Factors come in increasing total
degree, then by their terms from the last one down, each with its
`multiplicity`. The second example gives
`(x^2-2*x*y+2*y^2)*(x^2+2*x*y+2*y^2)`. Append `over the integers` to
require integral coefficients. The scalar is then whole as well.

The search takes out the common divisor, the powers of each unknown and
the repeated factors. It splits what is left modulo primes below 2³¹,
lifts the pieces to a power of the prime and multiplies subsets of them
in increasing size until the factors divide. Kronecker's substitution
turns several unknowns into one, which needs (d₁+1)·…·(dₙ+1) ≤ 1024 for
the degree dᵢ in each unknown. Work counts operations on machine words
of the numbers, 1024 to a unit. A polynomial with many factors modulo
every prime needs many subsets, and the budget limits them.

The replay multiplies the factors out and compares the product with the
polynomial. Then it factors every factor again and accepts it only if
it stays whole. The degrees of its factors modulo a few primes usually
prove this without lifting. Lean checks the product identity when every
factor has degree one and refuses the others with the reason
`a factor of a higher degree has no Lean export`. Without the
rule `factors` the reason is `unresolved factor`.

### Real solutions

```sh
nietslov construct '{"problem":"Solve x^5=x+1 over the reals"}'
nietslov construct '{"problem":"Let g(z)=(z+2)^2-9. Solve g(g(w))=0 for w"}'
nietslov construct '{"problem":"Solve abs(x-1)+abs(x-4)=5 over the reals"}'
nietslov construct '{"problem":"Solve 1/x+1/(x+1)=1; x>0 over the reals"}'
```

`Solve` finds every real solution in one unknown, whether or not it is
rational. The equation may use `abs`, `min`, `max` and quotients that
contain the unknown. More equations and comparisons can stand beside it.
Each absolute value, minimum or maximum can go several ways, and every
choice leaves polynomials with conditions on their signs. A condition can
only change at a real root of its polynomial. The solver isolates all
these roots between rationals, decides every sign there and keeps the
roots that meet all conditions. A quotient has no value where its divisor
is zero, so such a point is no solution even if the divisor cancels.

The answer has `kind: real_roots`, the `variable` and its solutions in
increasing order in `roots`. An empty list says that there are none. Each
`value` is a fraction as text, or the only root of its `polynomial`, with
coefficients from the constant upwards, between the rationals `lower` and
`upper`. `closed` writes such a root with numbers and square roots where that
is possible, such as `-2+sqrt(10)`. One polynomial equation alone also has the
`multiplicity` of each root. The optional `for w` must name the only unknown.

Without a domain the complex numbers count as well, so all roots have to
be real. Solutions that fill an interval give the reason `infinitely many
solutions`. A declaration asks the same with one `real`, `positive` or
`nonnegative` unknown and the goal `solve`.

Native replay repeats the calculation from the original statement. Lean
proves for every ordered field that a value meets all conditions exactly
if it is one of the solutions. It takes the irrational ones as roots of
their polynomials between the stated rationals, where a change of sign
shows that the real numbers have them.

### Integer domains

```sh
nietslov construct '{"problem":"Count 5h+7k=70 over nonnegative integers"}'
nietslov construct '{"problem":"Solve u^2+v^2=25 over 0..7"}'
echo '{"operation":"construct","problem":"Determine r*s given r+s=1 over nonnegative integers"}' | nietslov agent
```

Append `over 0..N` for one inclusive range applying to every variable.
For large affine counts with this range, a row whose last variable has
coefficient ±1 fixes that variable from earlier choices. Lean proves the
shorter enumeration gives exactly the original list, including when a
forced value falls outside the range. This affects proof cost only.

For one sum of fractions w/x^k with a positive weight w and a power k for
each unknown, equal to a positive number, `Count` over positive integers
needs no bound in the question. Every term falls as its unknown grows, and
some term is at least the average q/n of the n terms. So take each set of
terms that are, with each of their finitely many values. The others stay
below the average and must add up to what is left, which is the same
question again with fewer terms and a cap. Unknowns of the same weight and
power are interchangeable: one sorted choice stands for all its orders,
the product of the unknowns left over the factorials of the runs of equal
values. What is left depends only on how many of each kind remain, and is
remembered within `table_bytes`. Several workers each take every few
choices at the top and share the same work allowance. Work includes visited
remainders and attempted values. Checked overflow and budget exhaustion
leave the question open.

Lean checks these counts with a shorter argument. Some unknown is the
smallest, and only finitely many values are small enough for all terms
together to reach the sum. For each of them, say how many unknowns of each
kind have it and count the others above it.
[`lean/Fractions.lean`](../lean/Fractions.lean) proves once that this finds
every solution once, and the kernel runs it. The exported theorem says that
a list without repetitions holds exactly the solutions and has the given
length. More than 100,000 choices give `Lean table limit`, which is about
fifteen seconds. The two million sums of six unit fractions to 1 take 67,000.

For other counts, `over positive integers` shifts each coordinate by one before
inferring bounds. For example `Count 1/u+1/v=1/4 over positive integers`
returns 5. Arithmetic can include division by a variable or a positive
integer literal. The solver clears only divisors guaranteed positive.
Lean checks the original rational equality on all successor coordinates
before using the finite count. Trial bounds apply to the zero-based indices.
With `over nonnegative integers`, the solver needs to prove an upper
bound for each variable. In a row whose nonconstant coefficients all
have one sign, each pure power bounds its variable by an exact integer
root. Mixed monomials can vanish and supply no such bound alone.
The solver also checks equations of the
form axy + bx + cy + d = 0 for distinct x and y with a ≠ 0. They imply
(ax + c)(ay + b) = bc − ad. If the product is nonzero, its absolute
value bounds both integer factors, including negative factors. A zero
product supplies no bound. Each variable keeps the smallest certified
upper bound from any row. If any variable remains unbounded by these
rules, the result is `unknown`.

```sh
nietslov construct '{"problem":"Count x*y+2*x=3*y+9 over nonnegative integers"}'
nietslov construct '{"problem":"Image x+y given x*y=6 over nonnegative integers"}'
```

The first count is 1, with inferred bounds [6, 1]. The second image
is {5, 7}. In both cases Lean derives containment from the input before
checking the entire finite domain.

Use integer constants and polynomial sums, differences and products
including positive integer powers. Each expression is limited to 64
uncollected terms. Bounds must fit in an unsigned 32-bit integer.

- `Count` returns the exact cardinality as a decimal string.
- `Solve` lists the complete set of points in lexicographic order, with
  variable names in first appearance order. More than 256 points gives
  `unknown`. Counting has no such limit.
- `Determine` returns a common value and a satisfying assignment. The
  solver first counts all feasible assignments. It then imposes the
  value observed at one witness and checks that the count is unchanged.
  No feasible assignment or more than one possible value gives `unknown`.
- `Image` and composed targets evaluate the expression at each feasible
  point within the work allowance, retaining one witness per value.

The shared work allowance counts completed index states and addressed
points. Each trial's `index` records bounds, states and the count, which
is null on incomplete search. The native checker rebuilds the index.
The Lean export checks the original integer predicates by independent
enumeration and proves any derived bounds. Large boxes can exceed the
external verifier's resources even when the counted index is small.

## Discovering infinite families

This search belongs to the studies. A build without the `research` feature
does not have it.

```sh
nietslov construct '{"problem":{"sum":{"power":3,"terms":3,"value":2}}}'
echo '{"operation":"construct","problem":{"run":{"power":3,"counts":[2,3,4,4,3,2]}}}' | nietslov agent
nietslov run constructions --output families
nietslov verify --verifier lean - < families/certificate1.json
nietslov lean_source --raw - < families/certificate1.json > Family.lean
```

Supply one question. Every base is an integer and the exponent is 2, 3 or 4.

- `sum` asks for infinitely many distinct ordered tuples of two or three
  bases whose powers add to `value`, a signed 64-bit integer.
- `run` asks for infinitely many positive starts N such that N+i requires
  exactly `counts[i]` powers. Supply 1–16 counts between 1 and 4.

The solver derives independent positions (`anchors`, zero-based) by
appending unit powers to shorter representations. It computes the shortest
sums modulo 2 through 16 and joins matching observations by start. It tries
integer polynomials of degree at most four and infers two-state recurrences
from triples of observations using exact linear algebra. Direct search
requires at most two independent positions of at most two terms each and
a common modular proof of minimality.

When one or both positions need more terms, the default `auto` strategy
can ask a different question. A row of k powers can come from c powers
k−c positions earlier by adding ones. For odd powers it can also come
from later positions by adding negative ones. The solver tries the
shortest extensions first. For odd powers, it can also turn a difference
of one and three powers into a difference of two pairs by negating one
base. Each new question gets a direct search only. The solver reverses
the move, selects the requested rows and checks the entire original claim
again, including growth and minimality.

```sh
echo '{"operation":"construct","problem":{"run":{"power":3,"counts":[4,4]}}}' | nietslov agent
```

When this search runs, `auxiliary` lists blocked positions, proposal and
rejection counts, and the attempted questions. Each attempt reports the
original window's zero-based `offset`, the optional reverse `transfer`
[from, to] and `moved_index` in the source row, reuse within this request,
work, rounds and outcome. The certificate always names the original
problem. No part of the trace is needed to verify it.

For comparison, `direct` disables the extra search, `nearest` tries the
first feasible unit extension, `extend` continues through unit extensions
and `blind` enumerates arbitrary extra counts within the same distance
limits. Only `auto` moves signed terms. Rust callers can select these
controls with `discover_with` and `Strategy` in
`experiments::tools::construction`.

`rounds` records the base radius, observations retained, up to 16 example
starts, histories tested for polynomials and recurrences, and the number of
uniquely inferred steps. `work` counts sampling probes, histories and step
trials plus one unit per proposal and projection check. The optional
`budget` defaults to 8,000,000 shared across all searches for one input.
Each round keeps up to
32,768 observations and tries up to 100,000 ordered histories per length
from 2 to 5. The largest possible radius is 2048. A search can finish below
budget. `unknown` with a null certificate is inconclusive, including when
no supported plan exists. The observations need not exhaust the box.

For `found`, pass the returned `certificate` field to `verify` or
`lean_source`. Compare the checked `problem` with the question. The
`nietslov/family/v1` witness describes an orbit starting at (0,0).
`step=[p,q]` sends (x,y) to (1+x+p·y, x+q·y). Each base in `rows` has
coefficients in the order 1, x, x², x³, x⁴, y. An independent checker can
verify the initial sum or row differences, then prove they are invariant
under substitution of the step. For a run, the first row starts positive,
stays in one residue class modulo `modulus` and grows strictly. Shorter
sums must miss each required residue. For a fixed sum, `measure` gives the
sign and one-based index of a coordinate that grows strictly. Growth follows
from a positive constant increment with all other coefficients nonnegative
on the nonnegative state space. The unused field is zero.

Rust callers use `construction::{discover,Certificate}` and `verify_family`,
`family_certificate` and `parse_family` in `experiments::tools`.
Native replay checks polynomial identities without repeating discovery.
Lean export requires a valid witness. The generated theorem proves the
quantified claim directly. Rejected input to the exporter or failure of
the external proof returns an error.

## Portable certificates

```sh
nietslov certify '{"seeds":[0],"updates":[["1/3",0],["1/3","2/3"]],"target":"1/4"}' > certificate.json
nietslov verify --verifier native - < certificate.json
nietslov verify --verifier lean - < certificate.json
nietslov lean_source --raw - < certificate.json > Proof.lean
```

The last three commands take a bare certificate on stdin. In the JSON API
pass the same object as `certificate`. For example, an agent can send
`{"operation":"verify","verifier":"lean","certificate":...}` using the
result of `certify`. The response identifies the exact `problem` checked.
Compare it with the intended inputs when receiving evidence from others.

The schema `nietslov/affine-limit/v1` asserts that no finite word reaches
the target and every positive rational tolerance admits a finite word
strictly within that distance. It has two data fields alongside `schema`.

- `problem` contains nonempty `seeds`, ordered `updates` of the form
  `[a,b]` for x ↦ ax + b, and `target`. All rationals are reduced strings
  with positive denominators. Write integers as `"0"` or `"-1"`.
- `witness` contains a closed `interval`, distinct excluded `points` with
  the target first, and two words, `cycle` and `suffix`. Words list
  zero-based update indices in execution order.

An independent checker can validate the following conditions.

1. All seeds and points lie inside the interval. No seed is an excluded
   point. Every update has positive slope and maps the interval into itself.
2. Every preimage of an excluded point under every update lies outside
   the interval or is itself listed. This rules out a first visit.
3. The cycle composes to x ↦ ax + b with 0 < a < 1. Its fixed point
   b/(1−a) maps to the target under the suffix. Repeating the cycle
   before applying the suffix multiplies the error by a each time.

`certify` errors on an inconclusive search, hit, positive gap, arithmetic
limit or unsupported update system. The existing `exclusion` operation
retains those cases. A malformed certificate is an error. A rejected
witness returns `valid:false` and leaves the mathematical claim open.

Rust callers use `exclusion::System::certify`, `Certificate::verify`,
`wire::{certificate, parse_certificate}` and `lean::{source, verify}`.
Only external verification requires Lean 4.37.1. The [Lean proof](../lean/Limit.lean)
defines reachability and proves that every accepted witness implies both
claims. The adapter supplies the exact numbers. The kernel checks the
instance with `decide +kernel`. A rejection requires a proof that the
witness fails the check. Toolchain errors and resource limits return
errors. There is no fallback to another verifier.

## Proving exclusion

```sh
nietslov exclusion '{"seeds":[0],"updates":[[3,0],[3,1]]}'
```

Omit `target` to discover impossible events. Here the engine finds
exclusions modulo 3, 9, 27 and 81. For example, 64 is excluded modulo 81,
so no sequence can reach 64, 145, 226 or any other value in that class.

The `residues` result gives `classes`, each with a `modulus`, `reachable`
remainders in discovery order and the sorted `excluded` complement.
A reachable remainder says that some value has this remainder. To ask
about one exact value, supply `target`. A rational x = n/d reduces
to n times the modular inverse of d. The engine skips moduli where
an input denominator has no inverse.

Discovery tries m = 2, 3, …, charging m units of `budget` per attempt
(default 4,096, through m = 90). It skips a report if each exclusion
already follows from a reported divisor of m. No discovery within
budget gives `unknown`. Pass the result as `proof` without `target`
to check its classes. In Rust, use `System::exclusions(budget)` and
`verify_residues(&class)`. An empty result leaves the question open.

For a specific target, run

```sh
nietslov exclusion '{"seeds":[0],"updates":[["1/3",0],["1/3","2/3"]],"target":"1/4"}'
```

Give the complete list of allowed actions x → ax + b. Any finite word,
including the empty word, may act on any seed. The engine derives its
own invariant from the rational inputs. A finite record alone cannot
justify excluding an event under other possible actions.

- `hit` gives a `seed` index and a `word` of action indices in execution order.
- `separated` proves that every reachable value stays at least `bounds[i]`
  from `points[i]`. The target comes first. The bound can be conservative.
- `limit` proves that the target never occurs and that the infimum
  distance is zero. In the example the excluded `points` are 1/4 and
  3/4. Repeating `cycle` [1,0] divides the error by nine each time.
  Apply `suffix` after the repetitions. A second form gives a `divisor`
  coprime to all reachable denominators. It excludes the target or
  its predecessors in an interval covered by contracting images.
- `unknown` makes no claim. The default `budget` allows 4,096 distinct
  backward points. Some searches can keep growing without bound.

Pass the completed result as `proof` with the original inputs to check
it without searching. For example, the following returns `{"valid":true}`.

```sh
nietslov exclusion '{"seeds":[0],"updates":[["1/3",0],["1/3","2/3"]],"target":"1/4","proof":{"status":"limit","points":["1/4","3/4"],"cycle":[1,0],"suffix":[]}}'
```

Rust callers prepare `exclusion::System::new(&seeds, &updates)` once
and reuse `discover(&target, budget)` and `verify(&target, &proof)`.
`Ok(None)` means unknown. Python exposes `nietslov.exclusion` with the
CLI argument names. See [the experiment](../experiments/README.md#when-can-an-event-be-excluded-forever).

## Inferring states and interactions

```sh
nietslov induce '{"readings":["A","B","A","C"],"queries":[[3,2,1]]}'
```

Supply one nonempty sequence of reading labels. Only equality and order
matter. The engine infers a state for each position and an action for
each gap. A state emits one reading. The same state and action always
give the same next state. No action names, state count, arithmetic or
candidate machines are required.

Here `forks` is `[[0,2]]`. The two departures from A lead to different
readings. They must differ in state, action or both. Each row of `forks`
keeps the first departure to each distinct successor reading for one
repeated reading.

- `counts` lists each feasible pair of state and action counts and how
  many assignments realize it. Assignments related by renaming count
  once. The example has eight assignments across five size pairs.
- `frontier` gives one assignment per size pair where reducing one
  count requires increasing the other. Here three states need two
  actions. With four states, one action suffices. No pair is preferred.
- `models` answers each query `[states, actions, address]`. Addresses
  start at zero within a size pair. An unavailable address gives `null`.
  Counts and addresses are arbitrary-precision integers.

Pass a returned assignment as `model` with the original readings to check
it without searching. For example, the following attempt to merge both
departures fails at positions 0 and 2.

```sh
nietslov induce '{"readings":["A","B","A","C"],"model":{"states":[0,1,0,2],"actions":[0,0,0]}}'
```

A successful check returns the observed `[state, action, successor]`
rules. Unobserved transitions stay open. The count excludes unused
names and makes no assumptions about extending a model beyond the record.
Different assignments can fit every observation. Counts carry no
probability interpretation.

The search can grow exponentially. The default `budget` of 262,144
charges one unit per stored state position and new action-count node.
If the search cannot finish, `finished=false` returns the forks and
`extremes` only. These minimize states first and actions first respectively,
breaking ties by the other count. A single model suffices when they
coincide. Set `budget` to zero to compute just these results.

Rust callers use `induction::Space::discover(&readings, budget)`,
`counts()`, `frontier()` and `model(states, actions, &address)`.
`Ok(None)` means the index did not fit. The functions `induction::forks`,
`induction::extremes` and `Model::check` work independently of the index.
Python exposes `nietslov.induce` with the CLI argument names.
See [the controls](../experiments/README.md#which-states-and-interactions-do-the-readings-require).

## Discovering transfers

```sh
nietslov transfer '{"systems":[[[0],[0],[1]],[[0,0],[0,0],[0,1]],[[1],[0]]]}'
```

Give two or more complete deterministic tables. Each row lists one state's
successors under local actions numbered from zero. State numbers and columns
have no shared meaning. The search takes no start, target, outputs, probes
or proposed pairing.

Each link names two systems by index. For each side, run both words of
each test from the same raw state and compare the endpoints. The vector
of yes/no answers determines a value in `left_classes` or `right_classes`.
The arrays give that value in row order. Equal readings must always give
equal next readings under the same local action.

`forward[a]` is a shortest word on the right implementing left action
`a` from **every** matching start. An empty word leaves the reading
unchanged. Concatenation translates any finite sequence. Reachability of
measured values therefore carries forward and exclusion carries back.
`backward` describes the opposite translation. A missing direction is
`null`. Its `obstruction.action` requires a simultaneous effect outside
`obstruction.closed`, a set of vectors containing the identity and closed
under all destination actions. Each vector lists the images of classes
0, 1, … in order.

Here the first two tables share three values. Action 0 on the right
requires two applications of action 0 on the left. There is also a
two-value reading. No combination of endpoint comparisons can identify
the phase of the third table's cycle.

With `finished=true`, the result covers every pair, nonconstant stable
reading obtainable from endpoint comparisons, and alignment up to common
renaming. Different alignments can disagree. A fact about a particular
named state needs an interpretation consistent with the chosen alignment.
Durations, probabilities and differences hidden by a reading have no
guarantee. The search can grow exponentially or worse. The default budget
of 1,048,576 charges work on state pairs, tests, partitions, word effects,
alignments and certificates. With `finished=false`, returned certificates
still hold and missing links remain open.

Pass one returned `link` with the original `systems` to check it without
search. Replay checks readability, stability, each translation and any
obstruction. It returns `valid` and a conflict on failure. Malformed input
is an error. Replay does not check minimality or completeness of a list.
Rust exposes `transfer::discover(&systems, budget)` and
`Link::check(&systems)`. Python exposes
`nietslov.transfer(systems, budget=None, link=None)`.
See [the controls](../experiments/README.md#which-consequences-transfer).

## Auditing blind spots

```sh
nietslov blindspots '{"systems":[[[1],[0]],[[1],[2],[3],[0]]]}'
```

Give one or more complete deterministic tables in the same format as
`transfer`. The engine computes its finest state measurements again.
It then asks which different sequences of actions these measurements
identify, even if every coarser reading and all future actions are
available. A word means a sequence of local column indices, with `[]`
for doing nothing.

On both cycles above every state looks alike. Try doing nothing and
moving one step. The new states still look alike. Comparing the two
endpoints **from a common start** reveals that the words did different
things. On the four-cycle the difference between doing nothing and
moving twice survives this comparison too. No experiment substituting
a word from the two-cycle for the step can expose that difference.
Repeating any such word twice restores every two-cycle start.

The report contains `classes` in row order and `audits` for the systems
themselves, then for every ordered pair of distinct systems. Each audit
asks whether experiments in the `reference` can recover the raw effects
hidden by the `target` measurements.

- A probe's `collision` gives two target words whose final classes agree
  from every start and whose earlier probe results also agree. Its
  `start` and `endpoints` exhibit a raw disagreement. The probe's own
  `start` is in the reference. Replace each target letter a with
  `images[a]` and run the two translations from that reference start.
  Their endpoints differ. Each probe may use a different substitution.
- `verdict.recovered` is an executable machine on target letters. For
  each reachable row, `out` gives the target endpoints from all starts
  followed by one reference endpoint per probe. Replace the first block
  with its original classes. The resulting observations identify exactly
  one row. The machine is closed under every action, so this holds for
  all finite words. An empty probe list means no effect needed repair.
- `verdict.obstruction` gives a remaining collision. Every substitution
  by reference words, including empty words, makes the two words agree
  everywhere in the reference. No collection of those probes suffices.

The numbers in a row identify endpoints for replay. Only equality within
each coordinate matters. There is no shared naming or designated origin.
The audit assumes access to both endpoints from the same start. It cannot
recover differences erased before the tables were supplied. Its guarantee
covers action effects. Timing, cost and interpretations remain outside it.

The budget defaults to 1,048,576 units of work on measurements, rows,
paths and substitutions. Joint histories and assignments can grow
exponentially. With `finished=false`, only completed audits are returned.
Omitted cases remain undecided. To replay a single audit pass it as
`audit` with the original `systems`. The result is `valid` with a boolean
or `null` on insufficient budget. Invalid input structure is an error.

Rust exposes `transfer::audit(&systems, budget)` and
`Audit::check(&systems, budget)`. Python exposes
`nietslov.blindspots(systems, budget=None, audit=None)`.
See [the experiment](../experiments/README.md#what-do-the-measurements-hide).

## Which distinctions are necessary?

```sh
nietslov necessity '{"system":[[1],[2],[3],[0]]}'
```

Give one complete action table. No observation, start, target or pair to
protect is required. Two words have the same **effect** if they end
together from every starting state. A **record** assigns a value to each
effect. Its value and the next action must suffice to update it. This
allows a record that stays constant. It excludes hidden memory of the
path taken to reach an effect.

The result's `proof.words` lists a shortest word for each effect, starting
with `[]`. Follow `next[i][a]` to append action a to effect i. For every
unordered pair of distinct effects, `pairs` answers two separate questions.

- **Can later actions erase the difference?** `erase` indexes a shortest
  word in `words` that makes the two effects identical. Both sides receive
  the same continuation. A null value rules out every finite continuation.
- **Can a changing record ignore it?** `if_equal` assigns a class to each
  effect. It is the finest record identifying this pair. If it also
  identifies x and y, every record distinguishing x from y must
  distinguish the original pair. Otherwise this very record is a
  counterexample. To run it, start at class `if_equal[0]`. For any effect
  i in the current class, action a leads to class `if_equal[next[i][a]]`.
  The choice of i makes no difference.

`forces_constant` is true exactly when `if_equal` has one class. Then any
record that changes anywhere must distinguish the pair. The table alone
never demands that a record change. Each pair is tested separately.
Different optional distinctions may require different records.

In the example, forgetting the difference between zero and one step
forces every step to look alike. Forgetting the difference between zero
and two steps leaves the alternating record `[0,1,0,1]`. Neither difference
can be erased by walking further. In contrast, with `[[0],[0]]` one more
reset erases the difference between resetting and doing nothing. Any
changing record must still distinguish their initial effects.

Pass the returned `proof` and original `system` to check the entire result.
Replay checks the effect graph and word order. It independently composes
all transformations and connects every pair of common suffix images.
The connected components must agree exactly with the reported classes.

The work budget defaults to 1,048,576. The number of effects m can grow
exponentially. Listing all conditional records takes O(m³) entries.
Discovery returns `finished=false` and `proof=null` on exhaustion. Replay
returns `valid` with a boolean or null if its separate budget runs out.
Malformed input is an error.

Rust exposes `transfer::necessity(&table, budget)` and
`Necessity::check(&table, budget)`. Python exposes
`nietslov.necessity(system, budget=None, proof=None)`.
See [the experiment](../experiments/README.md#which-distinctions-can-a-changing-record-ignore).

## Recovering trials from one history

```sh
nietslov renewal '{"readings":["A","B","A","B","A","B","A"]}'
nietslov renewal '{"readings":[0,2,0,1,0,1,0,2,0,1,0,2,0],"attempts":[1,1,0,1,0,0,1,1,0,0,1,0]}'
```

Give an ordered record ending **now**. Each state emits one exact reading.
The same attempt in the same state has the same successor. For an autonomous
process omit `attempts`. This assumes one fixed evolution step per gap.
For recorded attempts give one opaque nonnegative ID per gap. The engine
receives no state count, trial markers, return word or designated start.

The `access` result describes the evidence for repetition.

- `minimum` counts states in a smallest deterministic realization. `models`
  counts such fits on visited positions up to renaming. Unobserved transitions
  have no assigned destinations. `visits` gives positions sharing the final
  state in **every** smallest fit. This is a hypothesis about the present.
- `trials` gives one representative span `[l,r]` per distinct word between
  consecutive visits. Read the attempts at indices `l..r` excluding `r`
  and their responses at `l+1..=r`. `order` is the recorded sequence of
  trial indices. `challenge` is a shortest unseen sequence of those indices.
  An empty trial list means no common earlier visit was established.
- `through` is the largest completed state count for which **every** fit
  up to that size supports **every** finite trial schedule from now, with
  identical readings on observed transitions. Hidden states may change.
  `obstruction.states` gives a first larger fit that loses this property.
  From its last state run the trial indices in `schedule`. On the final
  trial, `step` indexes the attempted gap in the input. `observed` points
  to the conflicting successor reading or is null for a missing transition.
  Missing evidence leaves the response open. Without trials both fields
  are null. A finite record alone gives no upper bound on the real state count.

When attempts and visits permit it, `learning.evidence` lists the actual
spans used by [the trial learner](#learning-from-repeatable-trials).
`learning.inference` is its answer. The engine checks a proposed machine
against every recorded prefix from each shared visit. A disagreement adds
the corresponding observed span and triggers a new fit. For the next
missing word or challenge, `learning.plan` lists trial indices that run
the probe and complete its return. A null plan means these trials cannot
supply that prefix. No attempt is assumed controllable or permitted.
Append actual outcomes to the history and call again. A new measurement
can revoke the previous identification.

In the first example, two states suffice. Every fit through six states
continues the alternation. Seven distinct states can leave the next step
open. In the second example the learner asks for `000`. The plan `[2,1]`
expands to `00` then `01`. The fourth step completes the return.

The default budget of 262144 covers search nodes and replay steps.
The autonomous fit charges one unit per reading. Learning has a separate
allowance of the same size for refit inputs and prefix checks. With
`finished=false`, an incomplete minimum returns `access=null`. Later
exhaustion retains completed layers only. An unfinished learning pass
gives `learning=null`. Search with multiple attempts can be exponential.

Rust exposes `renewal::discover(&readings, attempts, budget)` and Python
exposes `nietslov.renewal(readings, attempts=None, budget=None)`.
See [the experiment](../experiments/README.md#can-one-history-supply-its-own-trials).

## Learning from repeatable trials

```sh
nietslov interactions '{"trials":[{"word":[],"reading":1},{"word":[7],"reading":0},{"word":[7,7],"reading":1}]}'
```

Use this when observations include identifiable attempts from a common
reset. Give the sequence of opaque nonnegative attempt IDs as `word` and
the final reading as `reading`. The engine derives the vocabulary from
those words. In the example it finds a two-state toggle. The trial with
one attempt gives a zero reading. Its permission is still unknown.

An optional boolean `permission` records reliable evidence that the final
attempt was allowed or denied. Omit it on reset. A denial is an observed
outcome of an attempt. Never infer denial from a missing response.
If any explicit permission is supplied, required transitions also need
this evidence. Conflicting readings or permission reports for the same
word violate the deterministic reset assumption.

- `need_attempt` means there is no recorded token to investigate.
- `ask` gives a `word` to try from reset. The boolean `permission` here
  indicates whether to **measure** permission. Add the trial to the
  accumulated set and call again.
- `hypothesis` gives a smallest predictive `machine` consistent with the
  trials. Column j corresponds to the raw IDs in `actions[j]`.
  `permissions[state][j]` is the recorded permission for its representative
  trial, or null without a signal. Keep this table alongside the machine
  if permission matters. The machine alone predicts readings.

The raw `histories` reach the inferred states. The `suffixes` are common
continuations whose recorded responses distinguish the states. A
`challenge` is a shortest unobserved word using the known tokens.
It can expose a false merge. Agreement on a finite record cannot rule
out additional states, unknown tokens or future distinctions.

Rust exposes `interactions::discover(&trials)` and Python exposes
`nietslov.interactions(trials)`. See [the controls](../experiments/README.md#which-interactions-have-the-same-effect).

## Learning from histories

Supply a finite deterministic machine with its starting state, a complete
table `next[state][action]` and an observable label `out[state]`. Each word
starts afresh. No action order, implication, settled response or grouping
of the states is required as a separate input.

```sh
nietslov history '{"machine":{"start":0,"next":[[1,2],[1,3],[3,0],[3,1]],"out":[0,1,2,3]},"words":[[0,1,0,1]]}'
```

Here action 0 sets a bit and action 1 toggles another. The result has
`set_actions=[0]`. The word gives `ordered=[1,1]`, `closed=[0]` and
`output=1`. Replaying `[1,1,0]` preserves the output after **every**
subsequent word. The two toggles matter. The witness `[1,1]` versus
`[1]` produces different outputs.

- `classes` assigns each reachable state a number. States in the same class
  have equal outputs and matching successor classes for every action.
  Unreachable states have `null`.
- `set_actions` contains every action whose presence alone suffices.
  Each other action has a pair of witness words. Erasing that action
  from both leaves identical words, yet the original final outputs differ.
- In each record, `ordered` retains all other actions in order. `closed`
  lists the set actions that now make no further observable difference,
  including any already implied by the history. Replay `ordered` followed
  by `closed`. Intermediate outputs during the replay may differ.

Rust callers prepare `history::History::new(&machine)` once and reuse
`record(&word)`. Python callers use `nietslov.history(machine, words)`.
The result concerns the supplied transitions and observable labels.
[The experiment](../experiments/README.md#when-does-a-history-become-a-set)
gives the criterion and tests its limits.

## Counting possible answers

Use `sweep` when you can list what each candidate predicts for each
question. Each row is a candidate and each column a probe. Answers are
nonnegative integers. Put candidates with shared constraints in one table.
Multiple tables describe independent choices. Each probe must report a
separate answer for each table.

```sh
nietslov agent --jsonl <<'JSONL'
{"operation":"sweep","factors":[[[0,0],[0,1],[1,1]],[[1,0],[0,0]]]}
{"operation":"sweep","model":"current","observations":[[0,[0,1]]]}
{"operation":"sweep","model":"current","observations":[[1,[1,0]]]}
JSONL
```

The six initial combinations predict four different responses to column
zero. Seeing `[0,1]` leaves two combinations. Column one then distinguishes
them. The final `resolved` rows are `[[0,1],[1,0]]`. An impossible batch
leaves the previous model intact. Outside a session, send the tables and
all observations together.

`remaining` counts compatible row combinations including repeated rows.
`behaviors` counts distinct predictions. Let b be the number of remaining
combinations giving a particular answer. The default `objective="worst"`
minimizes the largest b. With `objective="mean"` every row combination has
equal weight, so the expected remaining count is `sum_squares / remaining`,
where `sum_squares` sums b² over answers. Both scores factor across
independent tables. The solver multiplies the local results using arbitrary
precision. Once a table has only one distinct response left, its
multiplicity scales the selected scores once. Only unresolved tables
participate in comparing probes. Ties go to the
lowest column. The scores optimize one step.

Pass `column` to score just one probe. An `ask` splits the population.
`unresolved` means the restricted choice cannot separate the remaining
behaviors. `complete` means every answer is known within the supplied family.
Rust callers use `sweep::Sweep::new`, `observe`, `split`, `next_probe` and
`resolved`. Clones share the prepared tables. Python exposes `nietslov.sweep`.

### One successor per site

Use `successor_sweep` when each of 1–14 sites has one unknown successor
and a probe returns all sites reachable from its seed, including the seed.
Count each distinct reachability behavior once. The general `closure`
operation admits additional joint rules and can require further probes.

```sh
nietslov successor_sweep '{"sites":14}'
nietslov successor_sweep '{"sites":4,"observations":[[[0],[0,2]]],"probes":[[1],[2,3]]}'
```

Send the full transcript on each call. The first call uses symmetry to
score every seed size. Later calls score singleton seeds, whose responses
determine every union. Give `probes` to choose another set of candidate
seeds. Ties use the lowest bit mask. At completion `resolved[i]` contains
the sites reachable from i. Several wirings can still agree on every answer.

It belongs to the studies, so a build without the `research` feature does
not have it. Rust's `experiments::tools::successors::successor_sweep` takes
bit masks with bit i for site i.
The CLI, agent and Python's `nietslov.successor_sweep` use lists of sites.
The search can take exponential time and space. The [five studies](../experiments/sweeps.md)
measure how many observations the choices save over complete runs.

## Learning from probes

Use `closure` when activating a set of sites returns its least settled
superset. This assumes a deterministic closure operator. The response
contains the seed, grows monotonically with it and stays unchanged when
probed again. Each observation is a pair `[seed,response]` of site lists.
If you only know that X is settled, send `[X,X]`.

```sh
nietslov closure '{"sites":4,"observations":[[[0],[0,2,3]],[[1],[1,2,3]]],"queries":[[0,1],[2,3],[2]]}'
```

Neither two-site query has appeared. Any settled set containing 0 or 1
must include both 2 and 3. So `[0,1]` is excluded. The intersection
`[2,3]` is forced to be settled. Whether `[2]` settles alone remains
undetermined. Each answer includes the smallest and largest possible
response across all compatible closure operators. Equal bounds determine
the response exactly.

For `probe.status="ask"`, activate the returned seed and add its response.
In `agent --jsonl` use `"model":"current"` in place of `sites` for the
next batch. A failed batch leaves the previous model intact. A seed of
`[]` is a real probe. `complete` means every response is determined.
`exhausted` means the search ran out of nodes. Raise `budget` to retry
the search from the start. The default is 4,096 nodes per call.
Search and the total number of probes can be exponential.

Rust callers use `closure::Explorer::new(sites)`, `observe(seed, response)`,
`bounds(seed)` and `next_probe(budget)`. There are 1 to 64 sites and
bit i of a `u64` represents site i. See the [experiment](../experiments/exploration.rs)
for the loop. Python's `nietslov.closure` takes the same arrays as the CLI.

## Retaining work

```sh
nietslov agent --jsonl <<'EOF'
{"operation":"decode","observations":[[2,1,0]]}
{"operation":"decode","model":"current","observations":[[0,1,1]]}
{"operation":"decode","model":"current","live":[3,5]}
EOF
```

The last result contains `"values":["3","5","7/2"]`. A session retains
one decoder, one closure explorer, one sweep and one graph. The last successful `decode` supplies
`"model":"current"`. To resume in another process, pass the previous
result object as `model`. Its ports, weights and relations suffice.
A new model does not inherit the previous conflict cache.

A relation is a list of alternative assignment objects. Decimal keys name
sites and other keys name hidden variables. Omitted keys are unconstrained.
Every relation must allow an observation. Rejected readings leave the
projection intact. Each `rejected` pair indexes an observation in this batch
and a returned conflict. Each conflict contains an inclusion-minimal set
of terms and a completion for each omitted term. A live reconstruction
uses the linear projection alone. See the [joint observations study](../experiments/README.md).

```sh
nietslov agent --jsonl <<'EOF'
{"operation":"decode","sites":2,"relations":[[{"0":0,"1":0},{"0":1,"1":1}]]}
{"operation":"decode","model":"current","observations":[[1,0]]}
{"operation":"matches","terms":[[0,"1"],[1,"0"]],"values":[1,0]}
EOF
```

A completed `index` or successful `prepare` supplies `"graph":"current"`.
Exhausting the budget clears the previous graph. An `access` request with
an explicit graph is independent and can contain many queries.

`grid::Graph::project` counts completions under partial assignments and
returns attained endpoints of a signed integer linear observation. The
`access` equivalent works with an explicit or prepared graph. The following
two requests can share one `nietslov agent --jsonl` session.

```jsonl
{"operation":"index","bounds":[3,5],"expr":["-","x1",["*",2,"x0"]]}
{"operation":"access","graph":"current","queries":[{"project":{"fixed":[2,null],"weights":[2,-1]}},{"project":{"fixed":[3,null],"weights":[0,1]}},{"point":[2,5]}]}
```

The first projection fixes x₀ = 2 and leaves x₁ free. Two points remain.
The minimum of 2x₀ − x₁ is −1 at (2, 5) and the maximum is 0 at (2, 4).
Fixing x₀ = 3 gives count zero and two null endpoints. Each nonempty
endpoint has a `value` and a `point` in the original coordinates. Equal
endpoints prove constancy over that restricted graph. Both arrays have one
entry per coordinate. A restriction is a nonnegative integer or `null`.
All-zero weights give a count and a witness. Each projection visits the
decision nodes once and follows two paths, accounting for skipped bits.
It leaves the graph and its global addresses unchanged.

## Bounds and expressions

Bounds are inclusive integer maxima from zero. Build expressions from
rational constants, names `x0`, `x1`, … and binary arrays such as
`["+", "x0", 1]` with `+`, `-` or `*`. A positive constant divided by a
square root minus a positive threshold can be lowered when the radicand
is provably positive. An explicit order lists every coordinate bit once
as `[coordinate, power_of_two]`. The budget stops new expansions once
that many states have finished. In-flight states can finish as the stack
unwinds. Enumeration and graph construction can require exponential space.

```sh
nietslov factor '{"rows":[[1,2],[3,6]],"queries":[[0,1]]}'
echo '{"operation":"index","bounds":[3,5],"expr":["-","x1",["*",2,"x0"]]}' | nietslov agent
```

## Reproducing studies

```sh
echo '{"operation":"list"}' | nietslov agent
echo '{"operation":"run","name":"observations","output":"readings"}' | nietslov agent
```

The installed `list` catalog gives each study's `requires`. Native studies
run in-process. Those marked Lean also invoke the pinned checker and export
their certificates and proofs when given an output directory.

`revision.txt` in each evidence directory records the same source revision
as `describe.revision`. Pin that revision to reproduce the checker. A
`-dirty` suffix means local changes were present. Builds without source
metadata report `unknown`. Save the exact build in either case. Certificates
keep their existing schema. An older checker may reject newer evidence.

The earlier Python/Milfoil/Z3/C++17 historical study archives remain preserved
in git history at revision `7a417b2` and are no longer bundled into the package.

### Further extremum certificates

`construct` uses the ordinary model grammar for all bounds. See
`nietslov examples quartic-on-a-sphere` and `nietslov examples
best-turn-of-a-frame`. The answer gives an exact value and an attaining assignment.
Native replay reconstructs the reduction. Lean checks the original bound and
existence. A finite search for a point never proves a global bound on its own.

### Determining a value from matching bounds

```sh
nietslov construct '{"problem":"Model real x,y; x+y=10; x>=5; y>=5; find x"}'
nietslov run matching-bounds --output matching
nietslov verify --verifier lean - < matching/certificate0.json
```

Here the equations alone leave x free. The first inequality gives x ≥ 5.
The sum and the second inequality give x ≤ 5. The assignment (5, 5)
satisfies the full model. The answer has kind `determined` and value 5.

The default search proves both bounds as
[sums of squares](#bounds-by-sums-of-squares). The two values must agree
exactly and be attained. A missing bound, unequal values or an infeasible
witness leaves the request open. The certificate holds both proofs, and Lean
checks the equality and an admissible assignment.
`strategy: "direct"` only eliminates unknowns and leaves this question open.

### Values that the rows fix together

```sh
nietslov construct '{"problem":"Model real x,y; x^2+4*y^2=25; x*y=6; x>0; find x^3+8*y^3"}'
nietslov run target-reductions --output reductions
nietslov verify --verifier lean - < reductions/certificate0.json
nietslov run backward-questions --output backward
```

Here (3, 2) and (4, 3/2) are the only points. No single row fixes the asked
expression, but together they leave only 91. The search proves the least and
the largest value at once, or eliminates the other unknowns and excludes the
roots that a condition rules out.

If the value stays open, `counterexample` may give two points that satisfy
all rows, with the different `values` of the expression there. Then there is
no single value to find. No `counterexample` proves nothing.

```sh
nietslov construct '{"problem":"Model real x,y; x^2+y^2=25; x>=5; find y"}'
nietslov construct '{"problem":"Model real x,y,z; x*y>=3; x*y<=3; z>=-1; z<=2; minimum x^2*y^2+z"}'
```

The first query asks for y. Only (5, 0) satisfies both rows, so y = 0. In the
second query xy = 3 and the least z give 8, attained at (3, 1, −1). Replacing
z ≥ −1 with z > −1 makes 8 unattainable and leaves this minimum open.

### Whole numbers and published theorems

```sh
nietslov construct '{"problem":"Model natural u,v; v>1; u^2=1+15*v^2; maximum 5-2*v"}'
nietslov construct '{"problem":"Model natural x,y; (x^3-27)*(x^3-125)=0; y=x^2+2; maximum 3*y-x"}'
nietslov construct '{"problem":"Model natural a,b,c; a*b+c^2=0; maximum 7*a*b+3*c"}'
```

The engine knows no theorem about particular equations. The
[factored search](#factored-search) answers these three from their rows
alone: the first admissible pair (31,8) gives −11, the roots 3 and 5 give
76, and a product and a square that sum to zero both vanish, so the best
value is 0.

Some best values follow only from a published result about the equation,
such as a bound on its solutions. The question then
[assumes](#assumptions) that result, with its source as the name:

```sh
nietslov construct '{"problem":"Model natural x,y; 3*x^4-2*y^2=1; assume Bumby 1967: x<=3; maximum 4*x+y"}'
```

The statement is the published one about the equation, never the answer.
For example:

* a X⁴ − b Y² = 1 with a,b positive has at most two positive pairs
  ([Akhtari, Theorem 1.1](https://arxiv.org/abs/0903.1742)), and at most
  one for b = 1 and nonsquare a > 2 or for a right side of 2 with odd a,b
  ([Togbé and Yuan, Lemmas 2.1–2.3](https://web.math.pmf.unizg.hr/glasnik/46.2/46%282%29-04.pdf));
* {k−1, k+1, 4k} extends to a Diophantine quadruple only by 16k³ − 4k
  ([Dujella, Theorem 1](https://dujella.github.io/pdf/pdeb1.pdf));
* the sum of the first t squares is a square only for t = 0, 1 or 24
  ([Watson](https://mathworld.wolfram.com/CannonballProblem.html));
* U⁴ + V⁴ = W² has no solution with U V ≠ 0
  ([Fermat's descent, Theorem 3.1](https://kconrad.math.uconn.edu/ross2007/descent.pdf#page=5)).

The search uses the statement like any other row, but the example of a best
value must meet the original rows. The result, its certificate and every
replay list the statement. The caller checks that it is the published one.

### Published inequalities

```sh
nietslov construct '{"problem":"Model positive a,b,c,d,p,q,r,s; p*(b+c)=a; q*(c+d)=b; r*(d+a)=c; s*(a+b)=d; minimum p+q+r+s"}'
nietslov construct '{"problem":"Model positive a,b,c,d,e,f,p,q,r,s,t,u; p*(b+c)=a; q*(c+d)=b; r*(d+e)=c; s*(e+f)=d; t*(f+a)=e; u*(a+b)=f; assume Shapiro: p+q+r+s+t+u>=3; minimum p+q+r+s+t+u"}'
```

The unknowns p to u stand for the fractions a/(b+c), b/(c+d) and so on. With
four of them the search proves the least value 2 itself. With more it soon
needs [squares](#bounds-by-sums-of-squares) that are too large. A published
inequality can then take part as an [assumption](#assumptions). The search
still has to find a point that reaches the bound, and proves everything else.
In the second question that gives 3. The expression may also carry factors,
constants or further terms: the assumed row is used like any other.

Some inequalities that serve such questions:

* The sum of xᵢ/(xᵢ₊₁ + xᵢ₊₂) around a ring of n positive numbers is at least
  n/2 for odd n up to 23 and even n up to 12, and not in general beyond
  ([Ando, Theorem 1.1](https://www.math.s.chiba-u.ac.jp/~ando/Shapiro.pdf)).
* The squared entries of AB − BA add up to at most twice the product of those
  of A and of B
  ([Lu and Wenzel](https://lu.math.uci.edu/pdfs/publications/2016-2020/52.pdf)).
* For symmetric matrices, twice the squared entries of all AᵢAⱼ − AⱼAᵢ with
  i < j add up to at most the square of the sum of all squared entries
  ([Lu](https://lu.math.uci.edu/pdfs/publications/other-papers/0711.3510.pdf)).
* The permanent of a nonnegative n × n matrix whose rows and columns add up
  to one is at least n!/nⁿ
  ([Gurvits](https://arxiv.org/abs/0711.3496)).

### Quadratic bounds on affine faces

```sh
nietslov examples nearest-point-in-a-corner | jq .request | nietslov agent
nietslov run convex-faces --output faces
```

For real variables with affine equations and closed affine inequalities
gᵢ(x) ≥ 0, minimize a positive definite quadratic or maximize a negative
definite one. The example minimizes u² + v² subject to u + 2v ≥ 8 and
u ≤ 1. Its value is 53/4 at (1, 7/2).

The answer is a [sum of squares](#bounds-by-sums-of-squares) of the lowest
degree. Let f be the objective for a minimum or its negative for a maximum.
At the best point z some inequalities gᵢ are tight, and

    f(x) − f(z) = Σ squares + Σᵢ wᵢ gᵢ(x) + multiples of the equations

with wᵢ ≥ 0. Every square is zero at z. A block with one row holds the weight
of that row, here 7/2 and 3/2. A strict inequality that would have to be tight
leaves the question open.

### Verifying dense rational bounds in Lean

```sh
nietslov examples quadratic-with-large-fractions | jq .request | nietslov agent
nietslov run tangent-arithmetic --output tangent-proofs
```

Dense squares have long rational coefficients. The export clears every
denominator first. Lean's kernel then multiplies polynomials with whole
coefficients and compares them term by term, so the size of a proof grows
with the number of terms. The theorem requires the bound for every admissible
assignment and attainment at the submitted point.

### Certifying quadratic extrema on linear subspaces

```sh
nietslov examples product-on-a-circle-of-a-sphere | jq .request | nietslov agent
nietslov run quadratic-sections --output sections
```

The example maximizes `(3*b*c)^2` subject to `a+b=0` and
`a^2+b^2+c^2=2`. Substitution gives `2*b^2+c^2=2`. The two nonnegative
summands have product at most one, attained when both equal one.
The optimum is 9/2.

The [sum of squares](#bounds-by-sums-of-squares) starts with the same
substitution, the step `solve`. What remains compares two quadratic forms. If
the objective is xᵀAx and the row says xᵀBx = 1, then λ is the least value
exactly when A − λB is positive semidefinite, and the certificate writes that
matrix as squares. The square of a form needs degree four. The example of an
irrational optimum names its roots, and Lean checks it as well.

Long sums in explicit real equality models can be read as balanced sums
of smaller expressions within the existing polynomial expansion limits.
Budget exhaustion leaves the question open.

### Proving bounds from touching quadratic constraints

```sh
nietslov examples smallest-circle-around-three-points | jq .request | nietslov agent
nietslov run quadratic-contacts --output contacts
```

The example asks for a disk containing three points. The radius is 5
and the center is the origin. All three constraints are tight. With
weights 3/8, 5/16 and 5/16 their sum gives
`t² − 25 ≥ x² + y²`. The requirement `t ≥ 0` removes the negative branch.

So the constraints bound the square of the radius, not the radius. If a row
says that the objective, or a growing affine expression in it, is not
negative, the solver can bound the square of that expression. The step
`square` names the row. With `u = c·objective + d ≥ 0` and c positive, a proof
of `u² ≥ w²` with `w ≥ 0` gives `u ≥ w`. State the radius restrictions
explicitly. Squaring a distance comparison alone can admit another branch.

The rest is an ordinary [sum of squares](#bounds-by-sums-of-squares): the
touching constraints with their weights and the squares of the distances to
the center. An irrational radius is proved in the same way.

### Proving affine bounds by duality

```sh
nietslov examples least-mean-square-of-a-number | jq .request | nietslov agent
nietslov run affine-duality --output moments
```

The example minimizes a second moment at mean 9/2 on the sites 0 to 11.
Equal mass at 4 and 5 gives 41/2. Every integer site satisfies
`i² ≥ 9i − 20`, so the same number is a lower bound.

If the objective and all rows are affine, one linear program gives the value,
a point that reaches it and the weight of every row. It runs first and may use
the whole budget. The search walks from
corner to corner in floating point. Then it solves the last corner in whole
numbers and checks that no other one is better. If that check fails, a second
walk takes every step exactly. The answer is a `bound` whose squares are the
weights of the rows, so Lean can check it. Models may use real, positive and
nonnegative coordinates and shared expressions. Strict rows only count at the
example, which has to meet them.

The same program handles rows with products as far as it can. It takes every
product for an unknown of its own. A `find` over affine rows needs no such
program. See [values that the rows fix together](#values-that-the-rows-fix-together).

### Bounds by sums of squares

```sh
nietslov construct '{"problem":"Model real x,y; x^2+y^2=1; maximum x*y+x"}'
nietslov examples largest-discriminant | jq .request | nietslov agent
nietslov run cubic-moments --output cubics
```

This is the general method for `minimum` and `maximum` over real unknowns.
The objective and the rows may use products, powers, `det` and divisors that
no allowed point makes zero. The whole objective may also be `minimum max(…)`,
`maximum min(…)` or `minimum abs(…)`.
Unknowns with at most eight values, such as `b^2=b`, may take part. The
certificate is one identity between polynomials. For a minimum it reads

    objective − value = Σ squares · inequality rows + Σ multiples · equations.

Every term on the right is nonnegative at each allowed point, so the value is
a lower bound. The `example` reaches it. A maximum uses the negative
objective. Nothing in the certificate comes from floating point. The solver
proposes numbers, exact arithmetic decides.

**Reading the proof.** The answer has kind `bound`. Its `proof` is `squares`:

| Field | Contents |
|---|---|
| `squares` | Blocks with `rows`, `basis` and `gram`. A block is the product of the listed inequality rows times Σ Gᵢⱼ bᵢ bⱼ. `gram` holds the lower half of the positive semidefinite matrix G. |
| `equations` | Pairs of an equation row and the polynomial that multiplies it. |
| `steps` | Changes of the question before the identity, see below. |
| `power` | The identity is multiplied by this power of one plus all squares. |
| `hidden` | Values of the example for unknowns that stand for inverses of divisors or for a largest value. |
| `divisors` | The least value of a divisor, or its largest if that is negative, with its own `proof`. Only for divisors that need it, see below. |
| `averages` | Present for [points as a whole](#points-as-a-whole). |

Rows count from zero, equations and inequalities apart, conditions of the
declaration first. New rows follow in the order of the steps. Replay repeats
each step on the original question.

| Step | Effect |
|---|---|
| `opposite` | Two inequalities p ≥ 0 and −p ≥ 0 become an equation. |
| `solve` | An equation gives one unknown, which leaves the question. |
| `express` | The equations rewrite the objective. |
| `inverse`, `root` | A new unknown stands for one over a row that is never zero, or for an irrational root. |
| `turn` | Motions that keep the question make some unknowns zero. |
| `slide` | Nothing changes along a direction, so one unknown becomes zero. |
| `sort` | Unknowns that can change places ascend. |
| `scale` | A sum of powers becomes one by a common factor. |
| `shift` | The origin moves. |
| `square` | A row grows with the objective. Its square is bounded instead. |
| `vanish` | A sum of squares, rows and equations is zero everywhere, so each of its squares is zero. That gives new equations. |
| `sign` | A row says that a product is positive, and one factor is. So the other one is too. That gives a new inequality. |
| `floor` | Squares, rows and equations prove a first, lower bound. That gives a new inequality, which grows with the objective. |
| `power` | Like `square`, for a higher power. |

`vanish` finds equations that the inequalities hide. Of all points of the
circle `x^2+y^2=1` only (1, 0) satisfies `x>=1`, so `find y` gives 0.

The last three serve sums that grow without end where the rows have a higher
degree. With positive x, y and z and `x*y+y*z+z*x>=12` no sum of squares
bounds x + y + z itself. The rows give x + y + z ≥ 0, and then the square has
a proof: (x + y + z)² − 36 = ½(x − y)² + ½(y − z)² + ½(z − x)² +
3(xy + yz + zx − 12). So the least sum is 6. The power is the one that makes
products of the rows as large as the objective, such as the third for
`x^3+x*y*z>=2`. Rows with one product only, such as `x*y>=16`, belong to the
[sums of powers](#bounds-on-sums-of-powers), which come first.

The inverse of a divisor with products of unknowns gets its sign by `sign`
before the search starts. For positive numbers this settles the least
(a² + b² + c² + d²)/(ab + bc + cd + da), which is 1.

**Search.** Three attempts share the work.

1. Given rows may add up to the bound with constant weights once the equations
   have rewritten the products. An exact linear program finds the weights, for
   models of any size. So a published inequality that is given as a row is used
   as it stands.
2. Programs of growing degree look for the squares in floating point. Exact
   points that reach the numerical bound then tell where every square is zero.
   That leaves a problem with an interior, which can be rounded. Symmetries,
   motions, groups of unknowns that share rows and an equation basis keep the
   programs small. At most 63 unknowns, 1,500 monomials and 1,500 rows per
   program are tried.
3. Models with many alike unknowns are treated like
   [points as a whole](#points-as-a-whole).

**Divisors.** Often the signs of the unknowns or the rows show directly that a
divisor is never zero. With positive unknowns `a+b+c=1` does so for `1-a`, and
`x*y>0` for `x`. Any other divisor needs a positive least value or a negative
largest value of its own, as `x^2-x*y+y^2+1` or, on the circle
`x^2+y^2=1`, `2-x`.

**Irrational values.** The value and the example are exact numbers. They read
`1/2 + 3/2*sqrt(5)`, or `1*root([-2,0,0,1], 1, 2)` for the root of −2 + t³
between 1 and 2.

**Whole numbers and fractions.** A bound for all real numbers also holds for
whole numbers and for fractions. So `integer`, `natural` and `rational`
unknowns may take part, but the `example` has to consist of such numbers.

```sh
nietslov construct '{"problem":"Model integer x,y,z; x+y+z=9; maximum x*y+y*z+z*x"}'
```

The answer is 27, at 3, 3 and 3. If only other real points reach the bound, as
for `x+y+z=10`, the values have to be listed, or the bound is no answer.

**Without a point.** A value that is only approached, or whose point was not
found, is no answer. The proved bound then stands in
[`partial`](#bounds-from-a-stopped-search).

**Finding a value.** `find` accepts the same proof without squares when the
equations fix the expression. Otherwise the least and the largest value can be
proved separately, and `projection.identity` holds both proofs.

**Lean.** `lean_source` exports identities between polynomials with rational
numbers. The theorem states the original question over any ordered field. An
example with roots needs the premise that a polynomial has a root where its
values change sign. An irrational best value is named first: there is a z with
`0 ≤ z` and `z ^ 2 = 2` such that some point reaches 2z and no point is below.
If the squares have irrational numbers too, the bounds of these roots prove the
signs of their factors.
For whole numbers and fractions the field is `Rat`, and `x.den = 1` says that x
is whole. The export contains the
[checker](../lean/Squares.lean), which proves once that such an identity gives
a bound. The rest is the identity itself as data, and Lean's kernel computes
that both sides agree.

A step `sign` finds the sign of the other factor and of the product from the
rows, as sums of products of them. The steps [`turn`](../lean/Turn.lean),
[`scale`](../lean/Scale.lean) and [`sort`](../lean/Sort.lean) go on with
another point. Each has one lemma: all
rows hold at the new point too, and the objective has the same value. Motions
get there in small steps. So a proof with `turn` has one more premise,
`Archimedean K`: every number is at most some whole number. That is true of
the real numbers.

A common multiplier gives `no Lean export` with the reason. So does an example
whose rows do not follow from the bounds of its roots.

**Quotients in Lean.** The theorem keeps every quotient as the question states
it and says that no divisor is zero. For `x+y=1` and positive unknowns the
bound of `1/x+4/y` reads `v0 ≠ 0 ∧ v1 ≠ 0 ∧ 9 ≤ 1/v0 + 4/v1`. The rows prove
the signs of the divisors first, or the bound that the certificate has for a
divisor does. Then every quotient becomes a product with an inverse. A divisor
is a premise of the bound instead if its sign takes more than a few steps from
the rows and its own bound needs steps or irrational numbers.

Another kind of `proof`, `split`, serves sums of many independent parts. It
subtracts multiples of the rows until the rest falls apart into pieces without
common unknowns, and shows that no piece is negative. An equation first
shortens the other rows where it saves the most terms. A short search for
squares comes before it. In Lean a piece that is no sum of squares gets a row
of its own: something positive times the piece is a sum of squares, each times
signs and rows, plus multiples of the equations. A piece that needs more than
that is refused with `a piece of another form has no Lean export`.

The kind `inner` serves an objective that depends on the unknowns through one
expression only, such as `(x*z+y*w)^8` or `det(...)^2/36`. The best values of
that expression are questions with their own certificates in `bounds`. Steps
that keep or turn the order lead from there to the objective. For a
determinant the inner question is a weighted sum. If M has m rows and E is
`M*M^T`, or if `E` itself is the table and is never negative, then
`det(W)*det(E) <= (sum of W*E / m)^m` for every positive table W of numbers,
which stands in `weights`. In Lean the inner bounds are theorems of their own.
[One lemma](../lean/Range.lean) takes a power between two ends to the next
ones, and [another](../lean/Determinant.lean) proves the inequality for
determinants from its expansion by rows.

The kind `rank` serves the squared distance from a table of numbers to a
product of two thin tables with r columns each. The nearest such product keeps
the r widest directions of the given table. Replay checks that what it misses
lies at right angles to them. The squares of the widths are at least `cut` for
the directions that it keeps and at most `cut` for all others. In Lean
[one theorem](../lean/Rank.lean) takes r directions off the given columns, one
after the other, and bounds what each of them can take away.

The kind `levels` serves many unknowns that can change places, such as the
product of eight numbers with a given sum. If the rows and the objective are of
low degree in the sums of their powers, some best point has few different
values between the ends of the common range. Replay lists these points. Where
such values are not fixed by the rows, `cases` holds one proof for each case.
In Lean [one theorem](../lean/Levels.lean) covers a group with a fixed sum and
no open cases. Of two unknowns that differ, either both can move to their mean
or one can move to an end, and the objective gets no worse. Other questions of
this kind are refused with `a bound for alike unknowns with open cases has no
Lean export` or a similar reason.

### Bounds on sums of powers

```sh
nietslov examples product-no-less-than-the-sum | jq .request | nietslov agent
nietslov construct '{"problem":"Model real a,b; a>b; b>0; minimum a+1/(b*(a-b))"}'
```

The first example asks for the least sum of three positive numbers whose
product is at least their sum. It is 3√3, where all three are √3.

This method serves sums of positive terms, each a product of powers of
positive unknowns, and also a single such product that has to be large. In the
logarithms of the unknowns these sums are convex, and so is every row that
keeps one term above a sum of others. So a point is best as soon as the slope
of the objective there is a combination of the slopes of such rows. Floating
point finds the point and exact numbers check it, so the work hardly depends
on the degree. The search runs before the one for squares.

The `proof` of the answer is `powers`:

| Field | Contents |
|---|---|
| `weights` | Pairs of a row and its weight in that combination. Rows count over the equations, then over the inequalities. |
| `turned` | Inequalities of degree one that take the place of as many unknowns. |
| `hidden` | Values of the example for unknowns that stand for inverses of divisors. |

With `turned` the method also serves differences. The second question has
falling numbers a > b > 0. The gaps a − b and b are positive, and a is their
sum. So the objective is a sum of three terms whose product is one, and its
least value is 3.

The unknowns have to be positive, by their declaration or because the rows say
so. Of `x>0` and `x*y>=16` the second row then shows that y is positive too.
Rows of another form do not take part, but the example has to meet them.
Replay evaluates the example and the slopes with exact numbers. Nothing is
searched.

**Lean.** [One theorem](../lean/Powers.lean) says that positive numbers with
the product one add up to at least their number. Every term of the objective
and of the rows gets a whole number, its share in the best value. The terms
divided by their shares are such numbers. The kernel checks the powers and
that all exponents cancel. An irrational best value is named first, as for
[squares](#bounds-by-sums-of-squares). If the shares are no fractions of the
best value, the reason is `a bound between irrational terms has no Lean
export`.

### Points as a whole

```sh
nietslov construct '{"problem":"Model points v[12] in 3; all i: norm2(v(i))=1; all i<j: distance2(v(i),v(j))>0; minimum sum(i<j: 1/distance2(v(i),v(j)))","budget":8000000}'
nietslov run spherical-energy --output energies
nietslov run spherical-designs --output designs
```

A question about all points of a family, or all their pairs, needs no
coordinates. The head names 3 to 1,024 points in dimension 2 to 64. Rows start
with `all i:` or `all i<j:`. The terms are `norm2(v(i))`, `dot(v(i),v(j))` and
`distance2(v(i),v(j))`, combined by polynomials and by divisors that a row
keeps from zero. The goals are

    minimum or maximum   sum(i: …), sum(i<j: …) and combinations of them
    minimum              max(i<j: …)
    maximum              min(i<j: …)
    maximum              NUMBER*product(i<j: …), if the term is nonnegative

`indicator(dot(v(i),v(j))=1/2)` counts pairs in a sum. The
[manifest](#problem-manifests) has the same form with indexed families, see
[large families of vectors](#large-families-of-vectors). A model that writes
out all coordinates of such a question is recognised as well, if its points can
change places.

**Bound.** The proof speaks of one typical pair. Its identity holds on average
over all pairs. Besides squares and rows it may use matrices of zonal
polynomials. Their average over all pairs of points in this dimension is
nonnegative by the addition theorem for spherical harmonics. `averages.tables`
lists them by degree `zone`. Replay relies on this theorem and checks the rest.
The identity may also use the row that the goal is no worse than the claimed
value, because elsewhere the bound holds anyway. If the value needs roots, the
identity names them as numbers that all pairs share, held by their equations,
and proves that the goal less the value is at least zero.

More than d + 1 points in d dimensions fall into two groups with a common
mean (Radon's theorem). So if no dot product of two points is above c, then c
is not negative. For example, five points on a sphere cannot all be more than
90 degrees apart.

**Example.** `points[0].products` is the matrix of dot products in declared
order. Replay checks that it is positive semidefinite with the rank that the
dimension allows, checks all rows and evaluates the goal. The goal pulls the
points of the search. If none of the points it finds meets the rows of a pair,
as when no dot product may be positive, those rows push too, harder and harder,
where they break. Many bounds are known to be sharp only for arrangements with
much symmetry. Some starts are therefore orbits of a group that moves the
coordinates. Their places fall into blocks of m, with m dividing the
dimension, and in every block alike place k goes to u k + s modulo m, with the
multipliers u from one subgroup of the units. Only the first point of each
orbit moves on its own and the others follow it, so a step costs a fraction of
one that moves all points, and as many starts as an orbit holds points on
average cost about as much as two random starts. No points lie below a bound,
so the search tries that many starts of each group first and stops once one
meets the bound of the lowest degree in floating point. Thus it finds 1/25
for 276 lines in 23 dimensions, for 176 lines in 22 with two blocks of 11
places, and for 126 lines in 21. If no exact bound holds there, it goes on.
The search for such arrangements can
fail although the bound is right. Then the question stays open.

**Lean.** A model that writes out all coordinates has an export, and its
theorem is about these unknowns. The [checker](../lean/Points.lean) proves
Radon's theorem and that a sum of zonal polynomials over all pairs is not
negative, for any number of points. For the addition formula it uses identities
between polynomials, which Lean's kernel computes for the degrees that a proof
needs. The data say in which row of the question each pair has its rows. For
chosen points the bound for pairs is about those whose mark is one. More than
`count` of them would make a sum negative that is not. So the marks add up to
at most `count`, and each adds only what its weight has above the next one.
Questions with `Model points`, sums over all points and irrational values give
`no Lean export` with the reason.

**Chosen points.** A model that writes out all coordinates may mark each
point with a yes/no unknown, `b=b^2`, and add a weight for each chosen point.
The best value takes the best weights of as many points as can be chosen
together, `averages.chosen.count`. The example chooses that many and puts the
others on top of a chosen one. Unless a row over all points limits the count,
or every point that helps is chosen, `averages.chosen.margin` is a positive v
and the identity says that −v is a sum of squares and tables for one more
point, all chosen, without the rows over all points. Points with room to spare
are moved to directions with rational coordinates. The search places as many
points as may be chosen first, with half of its work: points that lie
tightly, such as 24 directions 60 degrees apart in four dimensions, are often
found only all together, and fewer are among them. Then it adds one point at a
time.

**Rows that set one point apart.** A row that every real number meets, such
as `x^2+1>0`, is left out before the points are read. A row that fixes one
unknown at a number, such as `b4=1` or `x0=0`, is first left out too: the
bound still holds without it, and the example must meet it. A fixed mark must
have its value; among equal weights the fixed marks are chosen first. The
points may turn about the origin, so one coordinate of one point may take any
value that the length of the point allows. If only some rows are strict, such
as `t<d01` beside `t<=d02`, that reading takes them as not strict. The bound
still holds, and the example must meet them as written; two alike points may
trade places for it. If that reading fails, the question is read with all its
rows. Replay tries the same two readings.

### Bounds from a stopped search

```sh
nietslov construct '{"problem":"Space a,b,c,d,e,f,g,h,j in [-1,1]; minimum (a*b+c*d+e*f)^2+(g*h+j)^2","budget":2}' > open.json
jq '{certificate:.partial}' open.json | nietslov verify -
nietslov run composable-search --output search
```

A search for a best value that runs out of work, or finds no point that reaches
it, returns `unknown`, without an answer or certificate. The optional field
`partial` then holds what is already settled. It gives the `problem`, the
`direction` `lower` or `upper` and a `value` that no allowed choice passes, in
the schema `nietslov/bound/v2`. It never says that the value is attained.

- For a [finite space](#finite-spaces) it is what the search had ruled out when
  its budget ended.
- For a real minimum or maximum that no known point reaches, `squares` carries a
  [sum of squares](#bounds-by-sums-of-squares). `minimum x` with `x*y=1` over
  positive numbers gives the lower bound 0. If the bound itself has no short
  proof, a slightly weaker one is reported.

Pass a partial bound as `certificate` to `verify`, with a `budget` if needed.
The verifier checks the squares. Without them it searches again with that much
work and accepts if it settles at least as much. The response has
`scope: "bound"`. In Rust use `PartialBound::verify`. There is no Lean export.

### Quadratic extrema on a weighted simplex

```sh
nietslov construct '{"problem":"Model nonnegative x,y,z; x+y+z=1; maximum 4*x*y+x+3"}'
nietslov run simplex-bounds --output simplex
nietslov verify --verifier lean - < simplex/certificate0.json
```

The greatest value is 73/16 at (5/8, 3/8, 0), on an edge of the triangle. One
unknown leaves the question with the equation. A square, zero at the best
point, and products of the remaining inequalities with nonnegative factors
[prove the bound](#bounds-by-sums-of-squares) on the whole triangle.
A better point inside or a further row changes the identity but not the
method. The same request answers `maximum x*y+y*z+z*x`, which is 1/3 at the
center.

### Discovering what is fixed before naming a target

```sh
nietslov construct '{"problem":"Model real a,b,c; a+b+c=9; a>=3; b+c>=6; observables"}'
nietslov construct '{"problem":"Model real a,b,c; a+b+c=9; a>=3; b+c>=6; find a*(b+c)"}'
nietslov run observable-basis --output basis
nietslov verify --verifier lean - < basis/certificate0.json
```

The first request discovers a = 3 and b + c = 6. The second proves
a(b + c) = 18. Neither b nor c has an individual value. In Rust, use
`goal::discover` with the same text and inspect `Answer::Observables`.

* Each `basis` entry is a pair of a coefficient vector and an exact
  value, in `variables` order. Here they are `[["1","0","0"],"3"]`
  and `[["0","1","1"],"6"]`. All fixed linear combinations are
  linear combinations of these rows, including when the basis is empty.
* `free_columns` gives zero-based coordinate indices. Here it is `[2]`.
  `points` starts with a feasible assignment. Each subsequent assignment
  increases one free coordinate while keeping the other free coordinates
  unchanged. Here (3,6,0) and (3,5,1) show the remaining freedom.
  The original inequalities still restrict the allowed values.
* Use real variables with affine equations and strict or weak linear
  inequalities. An inconsistent model, an unsupported domain or a missing
  proof yields `unknown`. An empty basis on a feasible model is a result.

The `observables` plan first looks for a point that keeps every inequality
above zero that can be. If one is zero there, weights of the other conditions
prove that it is zero everywhere, and it counts as an equation. The independent
feasible displacements prove that no linear relation is missing. Native
replay reconstructs the basis and witnesses. Lean checks the equalities
and the witnesses against the original constraints.

### Large families of vectors

A manifest can declare a family of real vectors and speak of all of them, or of
all pairs, without coordinates. Inspect `spherical_example` under `describe
manifest`. Rows bind one index, or two with `i<j`, `i!=j` or no filter. The
bound names, the direction of an inequality and the order of the arguments do
not matter. If the rows and the goal use nothing but `norm2`, `dot`,
`distance2` and `indicator`, a family with more than 640 products of
coordinates is compiled to [points as a whole](#points-as-a-whole). Smaller
families are written out.

The goals are sums over all vectors or pairs, the least largest value, the
greatest smallest value and the greatest product of a term over all pairs.
Reciprocal powers of distances, squared dot products and frequencies of one
dot product are examples. The answer lists the dot products in declared order.
A search without success proves nothing.

