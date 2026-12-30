# [How Far Can Noise Hide a Negative Box? —<br>Scalar Factorization in the Absolute Shtuka Ω′](hidden-boxes.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Could a box hold a negative number of points?

Imagine three dials, each set to 8 or 9 sixteenths. Count the fraction passing all three settings. The reading increases if you turn any dial up. You also know that any pair behaves like two independent uniform draws. Could every reading have come from one list of triples?

![Two layers of four readings. Add 729 and three copies of 576. Subtract 514 and three copies of 648. The result is minus one.](visualizations/drawing.svg)

Read these numbers in units of 1/4096. Take 729, the count below all three high settings. Remove the three low slabs of 648 each. You removed their double overlaps twice, so restore three copies of 576. Remove the triple overlap of 514 once. The total is **2457 − 2458 = −1**. No list of points can put a negative amount inside the little box.

Raise 729 to 730. This box is now empty. Can you conclude that one list works? Other boxes could fail. And changing a reading on a known boundary would change a measured pair. [Enter all eight values](dashboard.html#hand) or [follow the hand calculation](hidden-boxes-companion.pdf#page=1).

## What we found

When noise hides a bad box, the first place to search and the required precision have different geometric answers. From the intersections of flags in the Absolute Shtuka Ω′ form a weighted integral F. A nearest zero in the maximum norm sets the leading size of the search window. A nearest zero in the Euclidean norm sets the leading logarithmic cost of fitting the whole table by **one** probability law with the prescribed pairs.

There can be no zero at any finite tilt and still no law for any positive signal share. We construct such flags with every prescribed power above one half. A different preparation has a sharp interior transition. [Compare the two costs](hidden-boxes.pdf#page=3) · [See the escaping example](hidden-boxes.pdf#page=4)

## Try it on paper

Move the high interval on one axis to the boundary at one. Four corners now read known pair probabilities, so only four can be moved. The required change doubles from 1/32768 to 1/16384. If every high interval touches the boundary only one corner can change. The eight placements are exact exercises in the [companion](hidden-boxes-companion.pdf#page=2) and [Reader Lab](dashboard.html#bound).

## Construction algorithm

1. Put each threshold on a probability axis. Specify the three pair margins before changing a value. For a finite grid, introduce one nonnegative mass in each cell.
2. Require each collapsed array to equal the supplied pair table. At each queried corner bound the discrepancy of the cumulative cell sum by a common variable. Minimize that variable.
3. A negative box supplies a lower bound immediately. On the full uniform grid with n intervals per axis the optimal discrete error z brackets the continuous optimum between z and z + 3/n. Extend each admissible grid law with uniform density on its cells. A restricted query list only certifies those readings.
4. In the worked family correct all cells at once by multiplying three signed lists of total zero. The new mass of the negative cell is exactly zero. All pair sums remain unchanged. Compare filling just that cell and renormalizing, which changes a pair from 16/4096 to 17/4097.

[Derive the sign test](hidden-boxes.pdf#page=4) · [Build the grid](hidden-boxes.pdf#page=5) · [Costs and stopping](hidden-boxes.pdf#page=7)

## Why it matters

A measurement device might have little error on any fixed window, yet no exact probability model for its full response. Range, absolute precision and existence of a model are separate questions. The [transition experiment](dashboard.html#noise) illustrates how the distinction changes the test. The power examples require prescribed real threshold maps. The article makes no inference about the origin or authenticity of empirical data.

## What the shtuka contributes

A subspace rank behaves like probability on a common coordinate chart. The three pair charts need not fit together. In one rational system three complementary half-rank cuts give a sector whose mixed increments have the wrong sign. Independent axes let us add prescribed noise and change where this sector appears. For elementary positive bit and parity marks the finite-zero obstruction follows from a common reference. The threshold-map families allow a different mechanism. [Build the sector](hidden-boxes.pdf#page=8).

## What was known and what changes here

The elementary common-reference estimate appears in earlier work. Ishii studies zeros of heat solutions with rapidly decaying data. The paired compatibility literature asks which lower-dimensional laws extend to a joint law. Our two prices require a single simultaneous correction of the whole cumulative table and sharp lower bounds, including at a multiple zero. An escaping defect is invisible to every fixed limiting tilt. See [the comparison and sources](hidden-boxes.pdf#page=2). The comparisons are selective.

## Technical abstract

For a grounded rank table M with independent standard Gaussian pairs, each one-coordinate increment bounded by its marginal increment and residual D from the product, the zero set of a normalized bilateral Laplace transform of D controls scalar factorization after Ornstein–Uhlenbeck smoothing. Write λ for retained variance. If the nearest zero radii are finite, √λ times the threshold radius for incompatible symmetric windows tends to the maximum-norm radius and λ times the logarithm of the best uniform cumulative error tends to minus half the squared Euclidean radius. For every α > 1/2 we construct composite flags with strictly positive limiting tilt, window asymptotic to λ^(−α) and log error asymptotic to −3λ^(−2α)/2.

## Proof and computation

| Claim | What to inspect |
|---|---|
| Real boxes and exact optimal repair | [Proposition](hidden-boxes.pdf#page=11), [Lean](src/lean/HiddenBoxes/Costs.lean) and [proof index](src/lean/results.csv) |
| Heat estimates, realization of flags and integral criterion | [Analytic proof](hidden-boxes.pdf#page=5) and [limitations](hidden-boxes.pdf#page=12) on paper |
| Conditional limits | [Bounds and their consequences](src/lean/HiddenBoxes/Limits.lean) require the stated real inequalities |
| Independent computations | [Fine cells](src/python/reference.py) and [interval integrals](src/rust/README.md) |
| Reader and verification | [Browser sources](visualizations/README.md), [scope and licence](src/lean/README.md), [running the checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` checks 32,768 fine cells and 1,000 aggregated cells. The driver also builds the independent Rust calculation and compares both masses and cumulative sums for all eight placements.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.AP` — Analysis of PDEs · `math.ST` — Statistics Theory
- **[MSC2020](https://msc2020.org/)** Primary `60E05` · Secondary `35K08`, `62H20`, `60G15`, `68V20`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/hidden-boxes>\
**Website** <https://vasja34.github.io/preprints/math-pure/hidden-boxes/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *How Far Can Noise Hide a Negative Box? — Scalar Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026hiddenboxes,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {How Far Can Noise Hide a Negative Box? --- Scalar Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
