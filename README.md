# Nietslov

Nietslov answers formally declared mathematical questions exactly and returns a certificate that anyone can replay, for researchers and for the agents that work with them.

## Why Nietslov?

A question often has a definite answer even when its unknowns do not. If $r + s = 13$, neither $r$ nor $s$ is known, yet $(r + s)^2$ must be 169. Finding such answers takes the right change of representation. Nietslov is for people and programs that need the answer exactly and need to show why it holds.

A computer algebra system applies the method you choose. A solver such as an SMT engine decides formulas you have already encoded. Nietslov takes the declaration alone, searches for a representation that settles it, and hands back a certificate — a standalone mathematical witness or a guided replay plan — that can be checked natively or in Lean 4.37.1 where exported (see [verification and trust boundaries](docs/reference.md#verification-and-trust-boundaries)).

**What it leaves out.** Nietslov does not interpret prose. You or your agent write the declaration, and you judge whether it says what you meant. When a search ends without a proof the answer is `unknown`, which leaves the question open.

## Demonstration

### How many completed Sudoku grids are there?

**6,670,903,752,021,072,936,960** completed grids. Start with an empty 9 × 9 grid. Each digit from 1 to 9 must appear once in every row, column and 3 × 3 box. Grids that differ only by a relabeling of the digits count separately.

The two starts below differ in six cells. Each column still contains the same three digits. Every way to finish the first grid also finishes the second.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/sudoku-night.svg">
  <img src="docs/figures/sudoku-paper.svg" width="680" alt="Two different fillings of the first three rows have identical column sets. Either can sit above the six rows on the right to make a valid Sudoku grid.">
</picture>

There are **948,109,639,680** ways to fill the first three rows. Nietslov records which digits each column has used, groups interchangeable digits and uses symmetry to reduce 22,620 patterns to **44 cases**. Each case carries the number of fillings it represents.

Save the question as `sudoku.yaml`.

```yaml
version: 1
given: {N: 1..9, B: 0..2}
unknowns:
  cell: {type: function, from: [N, N], to: 1..9}
constraints:
  - forall: {r: N}
    require: "all_different(c in N: cell(r,c))"
  - forall: {c: N}
    require: "all_different(r in N: cell(r,c))"
  - forall: {a: B, b: B}
    require: "all_different(i in 1..3, j in 1..3: cell(3*a+i,3*b+j))"
goal: {count: cell}
```

This count takes 38,493 work units, above the default budget of 16,384. Raise the budget for this run.

```console
$ nietslov manifest sudoku.yaml --budget 65536 | jq -r .answer.count
6670903752021072936960
```

[Check the certificate](#quickstart) or [see how the count changes with one clue or a fixed first row](docs/case-studies.md#sudoku).

### How many colorings avoid a single-color triangle?

Color the six edges between four labeled points with two colors. There are **18** ways to do it without making a triangle of a single color. Here they all are.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/demonstration-night.svg">
  <img src="docs/figures/demonstration-paper.svg" width="480" alt="The 18 ways to color the six edges between four points with two colors so that no triangle has a single color.">
</picture>

With five points there are **12** such colorings. With six there are **none**. [Run all three counts](docs/case-studies.md#edge-colorings).

### Two more case studies

- **[Five charges on a sphere](docs/case-studies.md#five-charges-on-a-sphere).** Where should five equal charges sit to minimize their energy? Put two at opposite poles and three at the vertices of an equilateral triangle on the equator. Nietslov certifies the exact minimum.
- **[Ten queues sharing capacity](docs/case-studies.md#ten-queues-sharing-capacity).** Dividing spare capacity equally gives an average of 70 jobs in the system. With the same total capacity, Nietslov finds a split that brings the average to **55** and proves no split does better.

## Performance

The [performance canon](docs/performance-rubric.md) puts mathematical shortcuts first. In [one study](experiments/README.md#performance-canon-rollout), splitting four equations into two independent pairs cut the search from **18,116 to 5,134 work units**. Each pair has four solutions. Combining them gives all 16.

In [paired release runs on Apple silicon](https://github.com/Porismo/Nietslov/pull/191), the [847-question study](experiments/README.md#methods-that-general-rules-replaced) ran **2.48× faster** (14.305 s to 5.773 s) with all 847 answers unchanged. Peak memory rose from 626.5 MB to 788.6 MB.

## Status

- **Version.** 0.3.0.
- **Maturity.** Pre-1.0 research engine, actively developed. The declaration format is version 1.
- **Platforms.** macOS on Apple silicon and Linux, with Rust 1.100.0. [CI](.github/workflows/check.yml) runs on Ubuntu 24.04. Lean 4.37.1 is needed only for proofs checked in Lean.
- **Maintainer.** [Mikko Kotila](https://github.com/mikkokotila), as part of [Porismo](https://github.com/Porismo).
- **Changes.** See the [changelog](CHANGELOG.md).

## Install

You need Git, [rustup](https://rustup.rs/) and a system linker. The checkout pins Rust 1.100.0.

```sh
git clone https://github.com/Porismo/Nietslov.git
cd Nietslov
cargo install --locked --path .
```

The demonstration and quickstart use [jq](https://jqlang.org/) to read the answer and pass the certificate along.

## Quickstart

Save [the Sudoku declaration](#how-many-completed-sudoku-grids-are-there) as `sudoku.yaml`. Inspect the compiled question, count the grids and check the certificate against the same file.

```sh
nietslov compile_manifest sudoku.yaml
nietslov manifest sudoku.yaml --budget 65536 > result.json
jq -r .answer.count result.json
jq -n --rawfile manifest sudoku.yaml --slurpfile result result.json \
  '{manifest: $manifest, certificate: $result[0].certificate, budget: 65536}' | nietslov verify -
```

The native verifier reports `"valid": true` and `"binding": "against_input"`. Add [one clue](docs/case-studies.md#sudoku) to `sudoku.yaml` and repeat just the verification step. The old certificate now fails because the question has changed.

## Usage

| To | Run |
| --- | --- |
| Answer a declared question | `nietslov manifest FILE` |
| Ask in the small expression language | `nietslov construct '{"problem":"Determine (r+s)^2 given r+s=13"}'` |
| Reconstruct readings from fewer sites | `nietslov decode '[[2,1,0],[0,1,1]]' --live '[3,5]'` |
| Look up any operation, with an example | `nietslov describe decode` |
| Read and ask a worked example | `nietslov examples two-equal-cards` |
| Serve a program or an agent | `nietslov agent --jsonl` |
| Repeat a published experiment | `nietslov run observations --output readings` |

The same operations are available from Rust through `nietslov::execute`.

**Full documentation:** [Guide](docs/guide.md) · [Case studies](docs/case-studies.md) · [Reference](docs/reference.md) · [All pages](docs/README.md)

## Help

- **Questions.** Ask in [GitHub Issues](https://github.com/Porismo/Nietslov/issues).
- **Bugs.** [Open an issue](https://github.com/Porismo/Nietslov/issues/new) with the declaration, the command, its output and the output of `nietslov describe`.
- **Security.** [Write to the maintainer privately](https://mikkokotila.com/contact/). Keep sensitive details out of public issues.

## Contributing

Contributions are welcome. Every change to the engine comes with an experiment that shows what it improves. The [contribution guide](CONTRIBUTING.md) covers the checks to run before you open a pull request.

## License

[MIT License](LICENSE) © 2026 Mikko Kotila.

## Citation

If you use Nietslov in your research, please cite it. Both forms mirror [CITATION.cff](CITATION.cff), which also feeds **Cite this repository** on GitHub. There is no DOI yet.

Kotila, M. (2026). Nietslov (Version 0.3.0) [Computer software]. https://github.com/Porismo/Nietslov

```bibtex
@software{Kotila_Nietslov_2026,
  author = {Kotila, Mikko},
  license = {MIT},
  month = dec,
  title = {{Nietslov}},
  url = {https://github.com/Porismo/Nietslov},
  version = {0.3.0},
  year = {2026}
}
```
