# Nietslov case studies

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md)

These four questions use the same [declaration format](reference.md#problem-manifests). Run them with the [installed CLI](../README.md#install) and `jq`. The inputs specify the objects, the constraints and the quantity to find. They leave the choice of method to Nietslov.

## Sudoku

Start with [the 9 × 9 declaration](../README.md#how-many-completed-sudoku-grids-are-there) saved as `sudoku.yaml`. Save two more copies. In each copy, insert one of the following conditions at the end of `constraints`, just above `goal`.

**One clue.** In `clue.yaml`, fix the top left digit.

```yaml
  - "cell(1,1)=1"
```

**One row.** In `row.yaml`, fix the first row in ascending order.

```yaml
  - forall: {c: N}
    require: "cell(1,c)=c"
```

```sh
for file in sudoku.yaml clue.yaml row.yaml; do
  nietslov manifest "$file" --budget 65536 | jq -r .answer.count
done
```

| Given digits | Completed grids | Share of the full count |
| --- | ---: | ---: |
| None | 6,670,903,752,021,072,936,960 | 1 |
| Top left is 1 | 741,211,528,002,341,437,440 | $1/9$ |
| First row is 1 through 9 | 18,383,222,420,692,992 | $1/9!$ |

Renaming digits gives a bijection between any two choices for the top left cell. The same argument works for the $9!$ orders of the first row. Both ratios follow independently of the search.

**What the search keeps.** Only the columns cross the boundary between the first three rows and the next three. Once the first three rows are legal, the rows below need to know which digits have already appeared in each column. The [block counter](../src/goal_parts_blocks.rs) groups digits that appear in the same columns and records how often each pattern arises. The first band gives 22,620 patterns. Symmetries of the columns reduce those to 44 representatives. Each representative carries its multiplicity into the next band.

The count agrees with the [Felgenhauer–Jarvis result](../examples/sudoku-with-a-sum.json). The [native replay](../README.md#quickstart) checks the count against the declaration. This grid exceeds the Lean table limit.

## Edge colorings

How many ways can two colors be assigned to the edges of a complete graph on labeled points without creating a triangle of one color? Save the following as `edges.yaml`.

```yaml
version: 1
given: {V: 1..4}
unknowns:
  color: {type: function, from: "subsets(V,2)", to: [0,1]}
constraints:
  - forall: {T: "subsets(V,3)"}
    require: "not all_equal(e in subsets(T,2): color(e))"
goal: {count: color}
```

```sh
for n in 4 5 6; do
  sed "s/1\.\.4/1..$n/" edges.yaml | nietslov manifest - | jq -r .answer.count
done
```

The counts are **18**, **12** and **0**. The [README](../README.md#how-many-colorings-avoid-a-single-color-triangle) shows all 18 colorings on four points.

For five points, each point must meet exactly two edges of each color. Three blue edges from one point would force the three other endpoints to form a red triangle to avoid a blue one. So the blue edges form a cycle through all five points, and the red edges form its complement. With one starting point fixed and the two directions identified, there are $4!/2 = 12$ cycles.

With six points, five edges meet each point. At least three of those edges have the same color, forcing a triangle by the same argument.

## Five charges on a sphere

Five equal charges move freely on a sphere of radius $\sqrt{2}$. The energy is the sum of the reciprocals of all ten pairwise distances. Which arrangement minimizes it?

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="figures/charges-night.svg">
  <img src="figures/charges-paper.svg" width="580" alt="Two charges at opposite poles and three equally spaced around the equator. Six distances are 2, three are the square root of 6 and one is twice the square root of 2.">
</picture>

Save this as `charges.yaml`. Each point has three real coordinates. For each pair, the nonnegative unknown $u$ satisfies $u^2 d^2 = 1$, so $u$ is the reciprocal of the distance $d$.

```yaml
version: 1
given: {I: 1..5, K: 1..3}
unknowns:
  p: {type: function, from: [I,K], to: real}
  u: {type: function, from: "subsets(I,2)", to: nonnegative}
constraints:
  - forall: {i: I}
    require: "sum(k in K: p(i,k)^2)=2"
  - forall: {i: I, j: I}
    where: i<j
    require: "u(i,j)^2*sum(k in K: (p(i,k)-p(j,k))^2)=1"
goal: {minimum: "sum(i in I, j in I where i<j: u(i,j))"}
```

```sh
nietslov manifest charges.yaml > charges.json
jq -r .answer.value charges.json
jq '.answer.points[0].products' charges.json
```

The matrix of dot products tells us where the points sit. Two points have dot product $-2$, placing them at opposite poles. The other three have dot product zero with the poles and $-1$ with each other, making an equilateral triangle on the equator. Adding the ten terms gives the attained energy.

$$
6\cdot\frac{1}{2} + 3\cdot\frac{1}{\sqrt{6}} + \frac{1}{2\sqrt{2}}
= 3 + \frac{\sqrt{6}}{2} + \frac{\sqrt{2}}{4}.
$$

The arrangement shows that this energy can be reached. The certificate also proves the lower bound. This [five-charge example](../examples/five-charges-on-a-sphere.json) supports native replay. Its proof currently has no Lean export.

**Change the question.** Replace `I: 1..5` with `I: 1..4`. The four charges form a regular tetrahedron and the minimum becomes $3\sqrt{3}/2$.

## Ten queues sharing capacity

Ten queues have loads $1^2, 2^2, \ldots, 10^2$. The total load is 385, leaving 55 spare units of service capacity out of 440. How should we distribute them to minimize the mean number of jobs in the system?

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="figures/queues-night.svg">
  <img src="figures/queues-paper.svg" width="648" alt="The equal allocation gives 5.5 spare units to each queue and 70 jobs on average. Giving queue i exactly i spare units lowers the average to 55.">
</picture>

Each bar shows the spare capacity of one queue. In this [queueing model](../examples/capacity-of-ten-queues.json), queue $i$ has service capacity $m_i$ and mean job count $t_i = i^2/(m_i-i^2)$. Positivity of $t_i$ forces capacity to exceed load. Save the model as `queues.yaml`.

```yaml
version: 1
given: {I: 1..10}
unknowns:
  m: {type: function, from: I, to: positive}
  t: {type: function, from: I, to: positive}
constraints:
  - "sum(i in I: m(i))=440"
  - forall: {i: I}
    require: "(m(i)-i^2)*t(i)=i^2"
goal: {minimum: "sum(i in I: t(i))"}
```

```console
$ nietslov manifest queues.yaml | jq -r .answer.value
55
```

**Check the optimum by hand.** Write $s_i=m_i-i^2$ for the spare capacity. Since $\sum_i s_i=55$, Cauchy–Schwarz gives

$$
55^2=\left(\sum_{i=1}^{10}i\right)^2
\leq \left(\sum_i s_i\right)\left(\sum_i \frac{i^2}{s_i}\right)
=55\sum_i t_i.
$$

Taking $s_i=i$ gives equality. The optimal capacities are $2,6,12,20,30,42,56,72,90,110$. An even split gives $385/5.5=70$ jobs on average. The optimal split brings that down to **55**, a reduction of $3/14$ with the same total capacity.

**Check the comparison.** Add this condition above `goal` to require 5.5 spare units at every queue. Run the same command again to get 70.

```yaml
  - forall: {i: I}
    require: "2*(m(i)-i^2)=11"
```

## Replay a certificate

Use an unmodified case above. Set `file=charges.yaml` for the sphere or `file=edges.yaml` for the graph. The [Sudoku quickstart](../README.md#quickstart) includes its larger search budget.

```sh
file=queues.yaml
nietslov manifest "$file" > result.json
jq -n --rawfile manifest "$file" --slurpfile result result.json \
  '{manifest: $manifest, certificate: $result[0].certificate}' |
  nietslov verify - | jq '{valid,binding,verifier}'
```

For the original queue model, add `verifier: "lean"` to the object passed to `nietslov verify` to check the compiled claim in Lean 4.37.1. In either verifier, look for `"valid": true` and `"binding": "against_input"`. See [verification and trust boundaries](reference.md#verification-and-trust-boundaries).
