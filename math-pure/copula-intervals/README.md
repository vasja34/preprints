# [Individually Attainable Bounds on Discrete Copulas<br>Can Exclude Every Permutation](copula-intervals.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can you replace half-rooks by whole rooks?

Put a rook in each row and column of a two-by-two board. The word **12** puts the first rook in column 1 and the second in column 2. The other placement is **21**. Average them. Each square now has half a rook. When asked for a count, look at a rectangle starting at the top left. Only the total rounded down and rounded up is disclosed. Can you put down whole rooks that respect all the answers at once?

![Two two-row placements, shown by dots and squares. The outlined top-left cell contains one dot and no square. Its average is one half.](visualizations/opening.svg)

The first count is (1 + 0)/2 = 1/2, so either 0 or 1 is legal. The other three counts are 1, 1 and 2. Both placements work. Predict whether this argument still works with seven rows. In the [offline experiment](dashboard.html#question), click **Seven rows**. Try the rectangle ending at row 3 and column 3.

## What we found

Integer bounds can allow fractional rooks and rule out every whole placement. The smallest such board has seven rows. Fourteen counts force a fifteenth to be exactly one and a half. A stronger requirement asks that every bound be reached by some legal board. Different boards may witness different bounds. Even then a whole placement can fail. On our board of order 54 every pair among three chosen counts can be whole, yet the three can never be whole together.

[Research PDF](copula-intervals.pdf) · [Illustrated companion](copula-intervals-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## Try the trap on paper

A count Fᵢⱼ covers rows 1 through i and columns 1 through j. Average the placements **4137526** and **2561374**. Among their first three letters, respectively two and one are at most three. So F₃₃ = 3/2 and the written bounds there are 1 and 2. Why can neither endpoint be used? Count the following entries in both words.

| Rectangle | 11 | 14 | 22 | 23 | 32 | 34 | 36 | 41 | 43 | 45 | 54 | 55 | 63 | 66 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Fixed answer | 0 | 1 | 1 | 1 | 1 | 2 | 3 | 1 | 2 | 3 | 3 | 4 | 3 | 5 |

Take rows and columns 2 through 4 and omit the squares 33 and 44. The seven remaining weights sum to **0 − 1 − 1 + 1 + 1 + 2 − 1 + 2 − 2F₃₃**. This cannot be negative, so 2F₃₃ ≤ 3. Now take rows and columns 4 through 6. Omit 55 and count 44 twice. The total is **2F₃₃ − (2 + 3 + 2 − 3 − 3 + 4 + 3 − 5)**. Thus 2F₃₃ ≥ 3. [See both sets of squares in Figure 3](copula-intervals-companion.pdf#page=3). The trap uses only the fourteen fixed answers, even if the other bounds are forgotten.

## Does a single change free the rooks?

For the [repair experiment](dashboard.html#repair), make the [one swap shown in the companion](copula-intervals-companion.pdf#page=3). It raises F₅₂ from 3/2 to 2. Round that new board outwards. Will raising the upper bound at 34 to 3 be enough?

| Change from the new board | Check | Result |
|---|---|---|
| Allow 3 at 34 | F₃₄ + F₅₂ ≤ F₅₄ + F₃₂ = 4 and F₅₂ = 2 | The old trap still holds |
| Also allow 1 at 52 | The first five letters of 4137526 contain one letter at most 2 | 4137526 fits |
| Reset and allow 1 at 11 | Only the first count changes | 1536274 fits |

Fourteen minimal repairs change one bound. Two others need two changes. The [classification](copula-intervals.pdf#page=5) explains why the full feasible set is a point, a segment or a square. It assumes real feasibility. Seven is the minimum for unrestricted integer bounds. The [least order with every bound attainable](copula-intervals.pdf#page=23) is open.

## Construction algorithm

1. A [mixed difference](copula-intervals.pdf#page=2) recovers the weight of one square from four counts. The [derivation](copula-intervals.pdf#page=6) then expresses a system of equations through deviations from a known background.
2. The [Construction Algorithm](copula-intervals.pdf#page=7) lays out those equations before any solution has been supplied. Containment between integer bounds alone need not give attainable endpoints.
3. For [coherence at width one](copula-intervals.pdf#page=14), use the [second construction](copula-intervals.pdf#page=15). Imagine two yes-or-no questions asked of k people. If X said yes to one and Y to the other, the number t saying yes to both must lie between max(0, X + Y − k) and min(X, Y). The four group sizes are t, X − t, Y − t and k − X − Y + t. Try k = 3, X = 2 and Y = 1. Forbid the group saying yes to both, then forbid a different group in the [four-weight experiment](dashboard.html#joint). A forced negative size signals failure.
4. The [six plans](copula-intervals.pdf#page=17) build an actual coherent board. [Read the three counts](dashboard.html#payments) and add the first two minus the third. The [certificate](copula-intervals.pdf#page=18) proves that every legal solution gives 1/2. The [hidden-sum experiment](dashboard.html#arity) illustrates a separate family. Five numbers in [0,1] sum to 5/2. Any four can be whole if the fifth is chosen afterwards. Doubling allows five ones. **Reset all** restores the initial examples.

```bash
python3 -IB src/python/reference.py
```

Expect `Minimal repairs 16`, `Prescribed-reading matrix lifts 115` and `Copula calculations passed.` The [finite calculation](src/python/construct.py) tests concrete lifts. The general placement proof and the assertion for every denominator are in the article.

## Why it matters

A real interpolation test answers whether weights fit the observations. It can leave unresolved whether those weights can be replaced by a matching. Even perfect knowledge of the range of each count can miss an integer obstruction. [Theorem 14.1](copula-intervals.pdf#page=21) separates how many **designated** questions are needed from the denominator they expose. A smaller set elsewhere on the board may still reveal a different obstruction.

## What the absolute shtuka contributes

The shared question is how much discrete structure survives when only selected sums are observed. The board factors weights into cumulative counts and then restricts those counts. The problem about permutations comes from discrete copulas. All proofs here are independent of the absolute shtuka. No arithmetic assumption enters the board construction.

## What was known and what changes here

| Earlier work | Difference | Where to check |
|---|---|---|
| [Košir, Perrone and Stopar, §8, second version](https://arxiv.org/pdf/2607.06178v2#page=29) | A permutation need not exist even when a discrete copula does. | [Counterexample](copula-intervals.pdf#page=3) and [minimum order](copula-intervals.pdf#page=4) |
| [Košir and Perrone, Theorem 4.10](https://pure.tue.nl/ws/portalfiles/portal/348851578/1-s2.0-S016501142400397X-main.pdf#page=15) | The dense case has a positive result. The article isolates the one-dense-endpoint condition under (IC2). | [Proposition 2.2](copula-intervals.pdf#page=3) |
| [Omladič, Vuk and Zalar, Theorem 4.4](https://arxiv.org/abs/2611.14008v1) and [De Loera and Onn, Theorem 1.1](https://www.math.ucdavis.edu/~deloera/researchsummary/universalitytransportation.pdf#page=2) | Real interpolation and three-way lattice universality give different comparisons. Here each prescribed value is a single northwest sum in two dimensions. | [Scope](copula-intervals.pdf#page=2), [transfer](copula-intervals.pdf#page=14) and [sets of scales](copula-intervals.pdf#page=19) |

The construction answers the stated question. Priority for every equivalent formulation has not been established.

## Technical abstract

Place nonnegative weights on a square board with every row and column sum one. Can a permutation satisfy the same integer bounds on upper-left sums? We answer a question of Košir, Perrone and Stopar for discrete imprecise copulas. For unrestricted integer bounds the first failure has order seven. If each bound is reached by some feasible board (coherence), the first failure lies between eight and 54 inclusive. At seven, fourteen counts force a half-integer. Two enumerations and a sixteen-case test classify the failures at seven. Our coherent interval of width one and order 54 admits exactly the even scales. Three counts have a fixed half-integral signed sum although each pair can be integral. At order O(r+log d) we prescribe r ≥ 5 counts whose simultaneous integrality first occurs at scale d ≥ 2, with every proper subset integral on some solution at scale one. Under coherence and width one, permutation existence remains NP-complete even with integer solutions at all higher scales. The same class realizes every nonzero additive submonoid of the nonnegative integers as feasible scales with zero adjoined. The construction resolves crossings of prefix constraints by joint distributions.

**[Theorem 3.1](copula-intervals.pdf#page=3)** addresses existence. [Corollary 12.1](copula-intervals.pdf#page=17) and [Proposition 12.2](copula-intervals.pdf#page=17) treat a coherent interval. A scale k multiplies all margins and bounds, leaving the order fixed.

## Proof and computation

| Printed claim | Check in the reader files | Extent |
|---|---|---|
| [Rounding](copula-intervals.pdf#page=2) | [`Prefix.inward`](src/lean/CopulaIntervals/Rounding.lean) | General integer bounds on a feasible real table |
| [Order seven](copula-intervals.pdf#page=5) | [`OrderSeven.box_classification`](src/lean/CopulaIntervals/Box.lean), [independent counts](src/python/halves.py) | Formal classification assumes the chosen top table fits and permutations are excluded. Exhaustion and reversal supply the reduction. |
| [Local crossing](copula-intervals.pdf#page=14) | [`Crossing.integer_lift`](src/lean/CopulaIntervals/Crossing.lean) | One joint support with integer marginals. Global placement requires the printed argument. |
| [Order 54](copula-intervals.pdf#page=17) | [`OrderFiftyFour.exact_scales`](src/lean/CopulaIntervals/Dilation.lean), [`no_triple`](src/lean/CopulaIntervals/Three.lean) | Explicit permutation pairs, real solutions and all positive integer scales on this board |
| [Arbitrary designated sets](copula-intervals.pdf#page=21) | [Matrix constructions](src/python/construct.py) | Finite tests supplement the proof in print. They do not establish the asymptotic order. |

See [formal coverage](src/lean/README.md), [native controls](src/rust/README.md) and the [twenty-four rectangle checks](src/data/rectangles.tsv). An enumeration is used to exclude smaller orders and to reach the classification at seven. The seven-row witness and the order-54 obstruction have direct proofs.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. The example, static diagrams and calculations work without a server. Interactive controls require JavaScript. From the unzipped article directory with the [listed tools](tests/README.md), choose one mode.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first checks proof sources, reader experiments, exact Python calculations and [Rust comparisons](src/rust/README.md). It prints **FORMAL VERIFICATION SKIPPED (--quick)**. The second adds a clean Lean build, rejection controls, declaration audits and two fresh kernel replays. Add `--offline` with preinstalled dependencies. Use `--lean` alone for just the formal checks.

The terminal names a new directory under `$XDG_CACHE_HOME/absolute-shtuka/copula-intervals/runs`, using `$HOME/.cache` by default. Open `formal-verification.txt` beside `stages.tsv` there. Each PASS names its completed check. A FAIL records the cause and log, returns a nonzero exit and keeps the partial report. A SKIP identifies the mode or missing prerequisite. The only permitted foundations are `propext`, `Classical.choice` and `Quot.sound`. The [index](src/lean/results.csv) gives the exact scope. A successful replay certifies the statements in that scope.

## Subject classification

- **Primary Subject** `math.CO` — Combinatorics
- **Secondary Subjects** `math.PR` — Probability · `math.MG` — Metric Geometry
- **[MSC2020](https://msc2020.org/)** Primary `05B20` · Secondary `60E05`, `52B11`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/copula-intervals>\
**Website** <https://vasja34.github.io/preprints/math-pure/copula-intervals/>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *Individually Attainable Bounds on Discrete Copulas Can Exclude Every Permutation* (2026). Research manuscript. Codex provided AI assistance. For corrections, give the named result, the relevant input and the observed output to [Vadim Moldavsky](mailto:vajsa34@gmail.com), [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785).

```bibtex
@misc{Moldavsky2026CopulaIntervals,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {{Individually Attainable Bounds on Discrete Copulas Can Exclude Every Permutation}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research manuscript. Codex provided AI assistance}
}
```
