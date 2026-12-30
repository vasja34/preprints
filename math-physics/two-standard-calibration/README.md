# [How Wrong Can a Clock Be?<br>Sharp Calibration Rates from Two Return Lengths in an Absolute Shtuka](two-standard-calibration.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Where can a clock hide a fifth of a tick?

Imagine a clock that can pause and jump ahead. Its only promise is never to go backwards. Every time you send a signal, you can inspect the display at departure and return. One trip lasts a tick. The other lasts √2 ticks, the diagonal of a square of side one.

Ten comparisons give perfectly correct readings. Can the clock still be 0.2 ticks behind at some point in the first tick? Walk one diagonal and subtract one. That gives A ≈ 0.4142. Repeat to get B ≈ 0.8284. Now add the diagonal and subtract **two**. Does C come before A?

![Four landings in walk order A B C D and in time order C A D B. The first and third gaps are tied.](visualizations/landings.svg)

Yes. C is 3√2 − 4 ≈ 0.2426. The clock can stand still at zero for 0.21 ticks and catch up before C. None of the ten comparisons sees the pause. Find the second hiding place in the [Reader Lab](dashboard.html#gap).

- [Read the illustrated companion](two-standard-calibration-companion.pdf) and [sort the marks by hand](two-standard-calibration-companion.pdf#page=3).
- [Open the research article](two-standard-calibration.pdf) or jump to the [construction](two-standard-calibration.pdf#page=6).
- [Change the budget](dashboard.html#list), [forbid late launches](dashboard.html#window) or inspect the [proof index](src/lean/results.csv).

## What we found

For the two trips, the best guarantee has order **1/N + √ε**. A test costs one queried interval, N is the budget and ε is the largest permitted discrepancy in one increment. Passing requires every requested comparison to meet that threshold. There is no free initial reading. We allow repeated launches and stored intervals. The display may jump.

A finite guarantee forces the tester to inspect zero on a perfect record. With at most N − 1 interior starts it can still miss an open interval of length 1/N. A different display with a small sinusoidal correction passes even at every legal start. The [two obstructions](two-standard-calibration.pdf#page=6) explain why tolerance matters most beyond about 1/√ε tests.

## Try it on paper

Keep the budget at 13. The conservative rule first reserves room for three comparisons per new landing and one anchor. The actual cost is often smaller.

| Tolerance | Chosen pair | Tests issued | Coarse error ceiling in ticks |
|---|---|---:|---:|
| 1/100 | (7, 5) | 10 | 0.55 |
| 1/50 | (7, 5) | 10 | 0.70 |
| 1/16 | (3, 2) | 3 | 1.375 |

In the [worked example](two-standard-calibration.pdf#page=9) the maximum gap is 3√2 − 4. Up to nine intervals carry uncertainty to any landing. The refined ceiling at 1/100 is therefore 3√2 − 4 + 0.09 ≈ 0.332641. For a clock running 2% fast the very first unit test fails. No bound from the passing rule applies to that input.

## Construction algorithm

1. Start at (1, 1). Replace (p, q) by (p + 2q, p + q) while the new pair still satisfies 3q − 2 ≤ N and q²ε ≤ 1.
2. Test the unit from zero. Starting at zero, make q − 1 diagonal advances. Bring each endpoint into the first tick by subtracting one or two units. Query each of those unit intervals from its smaller end.
3. Check all requested increments. On success, sort the landing times with the endpoint one. The display at an intermediate time is trapped between its two neighbours. Add the gap length to the larger endpoint allowance for that gap.

The [derivation](two-standard-calibration.pdf#page=5) explains why the walk covers the interval. The coarse certificate is 3qε + 2/q. It may exceed the simpler unit-only guarantee 1 + ε.

## Why it matters

Halving a precision-limited guarantee can require a fourfold improvement in comparison tolerance. Allowing launches after one matters too. The [joined wave](two-standard-calibration.pdf#page=4) passes every early test with zero tolerance. A legal launch at 1.10 exposes its error. This is a mathematical testing problem with prescribed return lengths.

## What the shtuka contributes

A binary path keeps two equally likely symbols distinguishable up to time k. In the rational component of a numerical absolute shtuka it gives a mark Yₖ. Along this ray the distance between two marks is the difference in their erasure times in absolute value times √(log 2). The chosen marks Y₁, Y₂ and Y(1+√2) thus give return lengths in ratio √2. We supply the trajectory, signal rule and unit. See [the geometric input](two-standard-calibration.pdf#page=3), [ULAM.AI, Theorem 4.2(iii)](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11) and the [binary path in the earlier paper](https://github.com/vasja34/preprints/blob/287e9cec419b52f8c086ea2fcffc9d246af431ee/math-pure/absolute-shtuka/absolute-shtuka.pdf).

## What was known and what changes here

The [literature comparison](two-standard-calibration.pdf#page=4) separates earlier results on periods, gaps, monotone approximation and stability of rotations from the present cost model. Here every edge used to carry error must be tested. The two converse arguments cover adaptive endpoint observations. The classification specifies exactly which changes of the second arm preserve the rate.

## Technical abstract

Let C be nondecreasing. Inspect at most N pairs (C(s), C(s+h)) with h in {1, α}, 0 ≤ s and s+h ≤ 1+α. The loss is the supremum of |C(t) − C(0) − t| for 0 ≤ t ≤ 1. Infimize the worst loss among passing displays over deterministic policies. For α = √2, N ≥ 1 and 0 ≤ ε ≤ 1/2 the [main theorem](two-standard-calibration.pdf#page=2) bounds this value below by max{1/N, √ε/(4π)} and above by 18/(N+2) + 9√ε. For fixed α > 1 the uniform rate holds [exactly when α is badly approximable](two-standard-calibration.pdf#page=7).

## Proof and computation

The [Lean guide](src/lean/README.md) explains the 75 theorems and 27 definitions, including what enters as cited geometry. The [Python reference](src/python/reference.py) orders a rational grid by residues. The [Rust control](src/rust/README.md) walks the true points and sorts them by exact signs. The first ten grids end at q = 2378. A separate eleventh test at q = 5741 uses 13,858 comparisons against a cap of 17,221. The [Lab guide](visualizations/README.md) distinguishes the live plots from the exact controls.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Run the following from the extracted folder with the tools in the [test guide](tests/README.md).

```bash
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command covers only numerical and integer examples. The quick run explicitly skips formal replay. The full run builds the proof sources and replays both roots. A new directory under the user cache contains `stages.tsv`, `formal-verification.txt` and the underlying logs.

## Subject classification

- **Primary Subject** `math.CA` — Classical Analysis and ODEs
- **Secondary Subjects** `math.NT` — Number Theory · `math.NA` — Numerical Analysis
- **[MSC2020](https://msc2020.org/)** Primary `41A55` · Secondary `11J71`, `26A48`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-physics/two-standard-calibration>\
**Website** <https://vasja34.github.io/preprints/math-physics/two-standard-calibration/>

Research preprint, 26 December 2026. Codex provided AI assistance. Please send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) with the theorem or example and the relevant input.

```bibtex
@misc{moldavskyCalibration,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {How Wrong Can a Clock Be? Sharp Calibration Rates from Two Return Lengths in an Absolute Shtuka},
  year = {2026},
  note = {Research preprint, 26 December},
  orcid = {https://orcid.org/0009-0003-6223-4785}
}
```
