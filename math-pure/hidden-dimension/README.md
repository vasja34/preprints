# [The Geometry of Hidden Dimension for Three Flags —<br>Structural Factorization of an Absolute Shtuka Experiment](hidden-dimension.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Will picking one of two groups give each group half a chance?

Five nodes carry the labels 1, 1, 2, 3, 3. Four are connected. One is alone. Choose **one node** uniformly, take its entire group and pay two dimensions per node in the group. Predict the chance that you will pay eight. Then detach the outlined square from the 2 and put it under the lone 3. Will the price of the two possible groups tell you everything?

![Two roots labelled 3. The left has a child 2 and two grandchildren labelled 1. One square can move to the empty root on the right.](visualizations/opening.svg)

Four of the five picks cost eight, so the answer is **4/5**. The move leaves groups of three and two. Now the highest price is six. Choosing each group with probability 1/2 would change the reported averages. For instance each group contains one root. Its mean number of roots per dimension would be (1/8 + 1/2)/2 = 5/16. The sheet calls for 2/10. Choosing a node gives (4/5)(1/8) + (1/5)(1/2) = 2/10.

## What we found

A hidden experiment records fractions of a vector space occupied by intersections. Repeating it can hide large changes in dimension. For a complete feasible rational record the least size of a single space is the common denominator in lowest terms. If measurements are missing, even the multiples that survive can have gaps. With random spaces we can find the smallest probability of crossing a given size. One random choice must explain every entry. Different size thresholds may require different choices.

[Research PDF](hidden-dimension.pdf) · [Illustrated companion](hidden-dimension-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## Could a cleverer grouping cost less?

In the [six-count experiment](dashboard.html#counts), type 23 means a node labelled 2 attached to a 3. Type 22 means a root labelled 2. A root can take one child. A nonroot can take two. Labels decrease on the way down. The six counts below are in order **11, 12, 13, 22, 23, 33**. Divide each count by twice the number of nodes to get a mixed difference. Each reported corner is the sum of these differences over a triangle.

Try the third row before looking at the result. Give every possible parent labelled 2 one child first. Each remaining request of type 12 needs a second slot on a 23. That forces four nodes together, two children, their parent and its root. Different second slots force disjoint groups. This explains why a different grouping cannot improve the answer. To apply that argument to arbitrary random spaces, first turn their ranks into counts and then average the lower bound.

| Counts before division | Requests at 3 / slots | Excess at 2 | Minimum chance of at least eight |
|---|---|---|---|
| 0, 2, 0, 0, 1, 2 | 1 / 2 | 2 − 0 − 1 = 1 | 4/5 |
| 0, 1, 1, 0, 1, 2 | 2 / 2 | 0 | 0 |
| 0, 3, 0, 1, 1, 2 | 1 / 2 | 3 − 1 − 1 = 1 | 4/7 |
| 0, 0, 2, 0, 1, 2 | 3 / 2 | 0 | Impossible |

The last row would give a tempting zero if we missed the capacity check. [Try this proof on paper](hidden-dimension-companion.pdf#page=3). Then use **One missing child** and add one to 12. The optimum jumps from zero to one. **Reset all** returns each experiment to its own starting input.

## Eight trees and seven vertices

A tree can be impossible to split into two nonempty integer tables and still lie between two normalized records. Give a root 3 one child 2 and let that child carry one leaf 1. In positions 12, 23, 33 this gives (1,1,1)/6. Compare the two trees with zero or two such leaves.

**(1,1,1)/6 = (1/3)(0,1,1)/4 + (2/3)(2,1,1)/8.**

The left tree has one root, so it cannot be an integer sum of two nonempty forests. The equality on the right rules it out as a vertex. At three levels [the theorem](hidden-dimension.pdf#page=7) leaves seven vertices, one per nonempty set of levels. The eighth tree is useful when seeking a low price. It stays below eight on every draw, whereas the displayed mixture reaches eight two times in three.

## Construction algorithm

1. Read the [rank derivation](hidden-dimension.pdf#page=5). Each corner measures a common intersection. Subtract adjacent rectangles in two directions. This removes all larger pieces and isolates one count. No basis of the hidden space is supplied.
2. Use the [Construction Algorithm](hidden-dimension.pdf#page=6) and the [proof for actual subspaces](hidden-dimension.pdf#page=7). Check signs and capacities before clearing denominators. A choice of bases realizes the table. Only the field and the readings are fixed.
3. For repeated draws, [work through the example](hidden-dimension.pdf#page=8). A group of size s uses 2s dimensions. Weight it by its share of the nodes. For more levels the [direct algorithm at the largest tree size](hidden-dimension.pdf#page=19) chooses a compatible tree and subtracts as much as possible before reaching the next tight constraint. [`decompose`](src/python/sparse.py) returns counts and intensities without expanding a large basis.

```bash
python3 -IB src/python/sparse.py
```

Expect `Greedy last cutoff 3082 tree inputs, ten sharp rational inputs and mixed scores`. This finite calculation cannot test every real table or optimize every threshold at once.

## Why it matters

Someone using ranks to infer the size of a hidden representation can separate three questions. How big must a single space be? How often must a large space occur? How many different records must a law use? In the [fourteen-count example](dashboard.html#support), erase just one count. Among laws with every draw in dimension four, the minimum number of distinct rank tables falls from fourteen to seven. The [support theorem](hidden-dimension.pdf#page=12) explains the general gap. A different [sharp bound](hidden-dimension.pdf#page=20) counts the outcomes needed by an optimal law for a complete record.

For a fixed mean, how much must we change a nearly optimal experiment? [Pack four nodes with one singleton](dashboard.html#stability). The extra chance of paying eight is 1/8. The mean stays fixed. Use ten copies of the four-node group and the excess drops to 1/80. Over half the draws still give a new record, yet the distance to the optimum is just 1/41 when we charge for how far those records have moved. See [the worked calculation](hidden-dimension-companion.pdf#page=5) and the [sharp bound](hidden-dimension.pdf#page=23).

## What the absolute shtuka contributes

Its signed cuts specify two growing flags and a shrinking one, with complementary measurements made on the same run. The [application](hidden-dimension.pdf#page=31) takes a Gaussian rank estimate as an additional hypothesis. The structural factorization first converts intersections into a triangular table and then takes measured sums. Without the complement data the local capacities need not describe the experiment. The finite theorems use only the stated subspace and rank conditions. Recovering a unique arithmetic origin from those ranks is outside their scope.

## What was known and what changes here

| Earlier work | Question answered here | Scope |
|---|---|---|
| [Brox, signed four-letter filtrations, a1131bf](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a1131bffe3238ccf5fcfaff5fac3e1703c71dcb7/research/intrinsic-comparison/four-letter-filtrations.md) and [Rodgers, 16 December, Theorem 25.2](https://zenodo.org/records/25282862) | Which dimensions and which tail costs are forced by a specified finite record? | Signed measurements and random-dimension obstructions have precedents. See the [comparison](hidden-dimension.pdf#page=2). |
| [Kopczyński, Theorems 2.7 and 2.9](https://arxiv.org/abs/1501.04245v3) | How does sampling by size change the cost of a tree decomposition? | Integer balance reconstruction has precedents. The [optimization](hidden-dimension.pdf#page=18) fits normalized ranks. |
| [De Loera and Onn, Theorem 1.1](https://www.math.ucdavis.edu/~deloera/researchsummary/universalitytransportation.pdf#page=2) | What happens when only individual corners on a two-dimensional grid are supplied? | [Theorem 10.2](hidden-dimension.pdf#page=9) retains the lattice scale. The earlier representation uses three-way tables. |

The exact overlap with other formulations of these inverse problems remains open to comparison. Adaptive measurements and finite precision require separate hypotheses.

## Technical abstract

A normalized rank of one sixth requires at least six dimensions in a single space. Random four-dimensional spaces can give the same mean. We determine which dimensions can explain the intersection ranks of two increasing flags and one decreasing flag. A structural factorization of this finite absolute shtuka experiment through triangular arrays separates deterministic realization from sampling. A complete feasible rational record permits exactly the positive multiples of its least denominator. With missing readings the multipliers of the visible denominator, with zero adjoined, can form any nonzero additive submonoid of the nonnegative integers. For each cutoff we minimize the probability of reaching it by choosing a size-weighted tree law. With n levels and cutoff 2ⁿ a cubic algorithm uses at most n(n+1)/2 outcomes, a sharp bound. A simplex of records has unique optimal tree laws. On this simplex, before splitting into trees, transport distance to an optimum is at most twice the price error. The factor two is sharp even at one fixed mean. The finite results hold over every field.

**[Theorem 5.2](hidden-dimension.pdf#page=5)** is the link between measurements and a single space. [Theorem 5.1](hidden-dimension.pdf#page=5) supplies simultaneous opposite chains. [Theorem 12.2](hidden-dimension.pdf#page=18) gives the last tail cost and [Theorem 12.4](hidden-dimension.pdf#page=19) constructs an attaining law.

## Proof and computation

| Printed result | Check in the reader files | Extent |
|---|---|---|
| [Simultaneous opposites](hidden-dimension.pdf#page=5) | [`Opposite.simultaneous`](src/lean/HiddenDimension/Opposites.lean) | Both directions for a prescribed intersection, positive number of chains, arbitrary field |
| [Full record](hidden-dimension.pdf#page=5) | [`FullTable.dimension_criterion`](src/lean/HiddenDimension/Scale.lean) | Feasible real record and positive dimension, equivalence with integer readings at that scale |
| [All deterministic dimensions](hidden-dimension.pdf#page=5) | [`FullTable.exact_dimensions`](src/lean/HiddenDimension/Divisibility.lean) | Positive multiples of the least denominator for the full rational record |
| [Integer generators and vertices](hidden-dimension.pdf#page=7) | [`LastCut.generating`](src/lean/HiddenDimension/Hilbert.lean) and [`LastCut.vertex_bijection`](src/lean/HiddenDimension/Vertices.lean) | Trace-one decomposition for full counts, nonempty subsets for both views |
| [Last cutoff at all levels](hidden-dimension.pdf#page=18) | [`LastCut.exact_formula`](src/lean/HiddenDimension/Feasibility.lean) and [`LastCut.finite_law`](src/lean/HiddenDimension/Recover.lean) | A lower bound for all admissible laws and one finite law attaining it on actual subspaces |
| [Three levels](hidden-dimension.pdf#page=8) | [`ThreeLevels.arbitrary_law`](src/lean/HiddenDimension/RawLaw.lean) and [`ThreeLevels.eight_upper`](src/lean/HiddenDimension/Optimal.lean) | Measurable event and integrable entries for the lower bound, common weights on actual subspaces for attainment |
| [Algorithms and other cutoffs](hidden-dimension.pdf#page=18) | [Count algorithm](src/python/sparse.py), [native enumeration](src/rust/src/lib.rs), [linear readings](src/notes/probes.md) | Printed proofs for arbitrary cutoffs, running time and sharp support bounds |
| [Distance to an optimum](hidden-dimension.pdf#page=36) | [Exact rational transport](src/python/stability.py) | Finite checks through six levels. The general bounds are proved in print. |

See [formal coverage](src/lean/README.md), [integer decompositions](src/notes/combinatorics.md) and [native checks](src/rust/README.md). The enumeration for the small support bound is a computational premise. The denominator examples and low-dimensional rank checks are separate controls.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. The example, static diagrams and calculations work without a server. Interactive controls require JavaScript. From the unzipped article directory with the [listed tools](tests/README.md), choose one mode.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first checks proof sources, reader experiments, exact Python calculations and [Rust comparisons](src/rust/README.md). It prints **FORMAL VERIFICATION SKIPPED (--quick)**. The second adds a clean Lean build, rejection controls, declaration audits and two fresh kernel replays. Add `--offline` with preinstalled dependencies. Use `--lean` alone for just the formal checks.

The terminal names a new directory under `$XDG_CACHE_HOME/absolute-shtuka/hidden-dimension/runs`, using `$HOME/.cache` by default. Open `formal-verification.txt` beside `stages.tsv` there. Each PASS names its completed check. A FAIL records the cause and log, returns a nonzero exit and keeps the partial report. A SKIP identifies the mode or missing prerequisite. The only permitted foundations are `propext`, `Classical.choice` and `Quot.sound`. The [index](src/lean/results.csv) gives the exact scope. A successful replay certifies the statements in that scope.

## Subject classification

- **Primary Subject** `math.RA` — Rings and Algebras
- **Secondary Subjects** `math.CO` — Combinatorics · `math.MG` — Metric Geometry
- **[MSC2020](https://msc2020.org/)** Primary `15A03` · Secondary `52B12`, `05C05`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/hidden-dimension>\
**Website** <https://vasja34.github.io/preprints/math-pure/hidden-dimension/>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *The Geometry of Hidden Dimension for Three Flags — Structural Factorization of an Absolute Shtuka Experiment* (2026). Research manuscript. Codex provided AI assistance. For corrections, give the named result, the relevant input and the observed output to [Vadim Moldavsky](mailto:vajsa34@gmail.com), [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785).

```bibtex
@misc{Moldavsky2026HiddenDimension,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {{The Geometry of Hidden Dimension for Three Flags — Structural Factorization of an Absolute Shtuka Experiment}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research manuscript. Codex provided AI assistance}
}
```
