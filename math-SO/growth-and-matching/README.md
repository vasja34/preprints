# [Splitting and Observation: The Same Scales, Lengths and Budgets<br>Can Reveal or Hide a Growth Law](growth-and-matching.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Who received budget two?

Three scales are 1, 2, 3. Assign each of the lengths 1, 2, 3 once. Multiply the scale by its length to get the row budget. The sorted budgets are 2, 3, 6. Which scale received 2? Cover the right picture and see if the left one is forced.

![The same budget 2 moves from scale 1 to scale 2. One link joins like shapes on the left and all three do on the right.](visualizations/links.svg)

| Scale order | Lengths in that order | Budgets in that order | Sorted budgets |
|---|---|---|---|
| 1, 2, 3 | 2, 3, 1 | 2, 6, 3 | 2, 3, 6 |
| 1, 2, 3 | 3, 1, 2 | 3, 2, 6 | 2, 3, 6 |

Both work. A square marks scale 2 and budget 2. They meet on the second page. A real measurement can change too. Imagine one object at every whole price starting at zero. With two picks at budget two, the pairs (0,0), (0,1), (1,0), (0,2), (2,0), (1,1) fit. With one pick at that budget there are only three choices. Order and repeats count.

[Research PDF](growth-and-matching.pdf) · [Illustrated companion](growth-and-matching-companion.pdf) · [Offline Reader Lab](dashboard.html) · [Proof index](src/lean/results.csv) · [Verification](tests/README.md)

## What we found

Run a sequence of larger and larger experiments. Two readings approach the number e. Does that guarantee a predictable increase in the number of affordable objects when the allowance doubles, triples or changes by any fixed factor?

On one schedule every admissible shop passing those tests obeys the growth law. On another, one fixed shop passes while its growth ratio keeps fluctuating. The three lists still agree, including all repetitions. The links alone moved. Changing even a million rows once cannot change a limit. Infinitely many changes can matter even when any long stretch of rows contains very few.

## Try the difficult step

A reading can jump up but can fall by at most one unit per step. Two readings 0.2 steps apart both equal 5. The midpoint cannot be below 4.90 or above 5.10. An answer above 5.10 could never fall back to 5 in time. Narrow the gap to 0.02. Only 4.99 through 5.01 remains possible. [Try both gaps](dashboard.html#bracket).

In the proof the reading is the log count after subtracting predicted growth. The first schedule uses pairs of nearby budgets to force agreement between different comparison levels. The other schedule removes key comparisons. The marks in the drawing illustrate this mechanism. They do not prove an infinite result.

## Construction algorithm

[Enumerate all six orders](dashboard.html#orders). Sort each product list and keep it if it equals the reported list. Give the middle scale a separate tag and only one answer survives. Change the reported maximum from 6 to 7 and none survives. Try 2, 4, 5 as lengths with scale factor 2. The target budgets are 16, 20, 40.

The [infinite construction](growth-and-matching.pdf#page=9) reserves scales for every possible tag choice before receiving any tags. Within a fixed logarithmic band, 2C + 1 candidates force three to share one of C tags. The resulting schedules can depend on the tags. A single alphabet of integer costs then witnesses failure. The finite calculator never tries to certify a limit.

## What the observation retains

Splitting one budget across ordered positions gives a count of lists. Forgetting the row links collects several designs under the same observation. The question from the series is what is constant on that collection. Here even the power of an experiment to force a growth law can vary. Recording the row links, keeping groups of size at most two or reducing logarithmic uncertainty can protect the inference under the conditions in the [paper](growth-and-matching.pdf#page=6).

Equal projections are familiar in discrete tomography. The new conclusion concerns a universal growth implication under integer, density, tag and sparsity constraints together. The [comparison with earlier work](growth-and-matching.pdf#page=3) explains the role of translated sampling limits and the classical Müntz weight. The [sampling appendix](growth-and-matching.pdf#page=15) treats the distinct question of observations without a budget reading.

## Technical abstract

Fix $\nu>0$. On increasing integer scales $x$ and integer lengths $k\to\infty$, let $B$ count ordered tuples under $\nu kx$, $P=\sum_w(1-w/(kx))_+^k$ and $N$ count objects up to a given cost. For admissible fixed alphabets, identification is the implication from $J,E\to e$ to $N(cy)/N(y)\to c^\nu$ for every $c>0$, where

$$J^\nu=B^{1/k}/P,\qquad E^\nu=(\nu k)^\nu B^{1/k}/(\Gamma(1+\nu) N(\nu kx)).$$

[Theorem 3.1](growth-and-matching.pdf#page=3) changes identification with the same three design lists even inside labels chosen from the complete input list. The changes respect any prescribed nondecreasing integer allowance tending to infinity and starting at one or more, in every window of consecutive rows. A general classification of prescribed schedules remains open.

## Reproduce the results

Open `dashboard.html` locally. From the extracted folder use Linux, Bash, Git, Python with the pinned requirements, Chromium, Rust with Clippy and rustfmt, and Lean 4.37.1 through elan. See [setup and expected outputs](tests/README.md), [Rust commands](src/rust/README.md) and [proof scope](src/lean/README.md).

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first checks finite examples, the dashboard and proof sources. The second includes a clean build and two fresh kernel replays. Rust and Python independently check 726,000 three-row comparisons including 280 equal reports. The index covers 18 theorems and two definitions. The main analytic arguments are written proofs.

Read `formal-verification.txt` beside `stages.tsv` in the printed run directory. PASS names a completed check. FAIL records a diagnostic and log, preserves a partial report and returns nonzero. SKIP identifies the mode or failed prerequisite. Quick mode skips formal verification. The formal audit allows only `propext`, `Classical.choice` and `Quot.sound` as foundational axioms.

## Subject classification

- **Primary Subject** `math.CA` — Classical Analysis and ODEs
- **Secondary Subjects** `math.CO` — Combinatorics · `math.CV` — Complex Variables
- **[MSC2020](https://msc2020.org/)** Primary `26A12` · Secondary `44A10`, `05A05`, `30H10`, `41A30`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/growth-and-matching>\
**Website** <https://vasja34.github.io/preprints/math-SO/growth-and-matching/>\
**DOI** <https://doi.org/10.5281/zenodo.25804784>

Vadim Moldavsky and Codex GPT-6.3 Astra Max, fifth article in *Splitting and Observation*, 30 December 2026. Correspondence and corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com). Codex provided AI assistance in drafting, mathematical checks, programming and illustrations.

```bibtex
@misc{MoldavskyMatching2026,
  doi = {10.5281/zenodo.25804784},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {{Splitting and Observation: The Same Scales, Lengths and Budgets Can Reveal or Hide a Growth Law}},
  year = {2026},
  url = {https://vasja34.github.io/preprints/math-SO/growth-and-matching/},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 30 December}
}
```
