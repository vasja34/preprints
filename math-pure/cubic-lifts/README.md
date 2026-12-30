# [What a Missing Point Reveals:<br>Single-Harmonic Tomography of Cubic Lifts (p ≥ 41 vs p = 37)](cubic-lifts.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can you spot a missing point when every line is occupied?

Put one counter on each line marked **1, 6, 11, 16, 21**. I put five more counters together on one of those lines and cover the board. You can ask how many more counters each of the first four lines has than the last. You get **−5, −5, −5, −5**. Where did the five land? Now move the group to line 11. How many of the four readings will change?

![The group on line 21 gives four differences of minus five. Moving it to line 11 changes them to zero, zero, five, zero.](visualizations/five-lines.svg)

All four change. The counts went from 1, 1, 1, 1, 6 to 1, 1, 6, 1, 1. Two counts changed and one was the reference. In the first picture four lines missed the group even though all four still had a counter.

A cubic equation places the counters. Two hidden numbers in the equation decide where the groups land. Picture each line as a tick on a circular dial. Every counter contributes one arrow pointing to its tick. Five equally spaced arrows cancel, so subtracting the last count from the other four gives exactly the same sum. The answer comes as the exact whole-number weights of the remaining ticks. The difficult step is to choose a tilt that keeps two useful groups separate. We must do this before seeing any of the hidden digits.

[Try it before uncovering](dashboard.html#question) · [Cut the problem down to five lines](cubic-lifts-companion.pdf#page=1) · [Research paper](cubic-lifts.pdf) · [Proof index](src/lean/results.csv) · [Reproduction guide](tests/README.md)

## What we found

For every prime from 41 onwards, a smooth small cubic tells us how to tilt the lines. Smooth means that $4a^3+27b^2$ leaves a nonzero remainder. One exact sum on the larger grid then recovers both numbers, at every depth. At 37 one particular small grid defeats every single tilt, even if we count every line separately. The pair of hidden answers that fools us can change with the tilt. Together, tilts 1 and 3 recover both numbers. The grid labels and the small equation must be known.

## Try it on paper

Use the rule $y^2=x^3+Ax+B$, keeping remainders after division by $41^2=1681$. The small equation has $A=B=1$ modulo 41. A tilt $m$ catches the point $(x,y)$ when $3x^2+1=2ym$ modulo 41. At $x=0,3,5,6$ the smaller tilts from the two signs of $y$ are 20, 13, 18, 13. Which two points give the repeated tilt? Check the signs in the [small table](cubic-lifts-companion.pdf#page=6).

At tilt 13 the points $(3,20)$ and $(6,31)$ sit on lines labelled $y-13x=22,35$ modulo 41. Use the records one at a time. Each listed tick has weight 41. Unlisted weights vanish. Sort the ticks by the two remainders, **22 first**.

| Record | Ticks | Ordered heights | Clues modulo 41 |
|---|---|---|---|
| I | 158, 350 | 350, 158 | $3u+v=0$, $6u+v=0$ |
| II | 145, 814 | 145, 814 | $3u+v=5$, $6u+v=8$ |

Write $A=1+41u$, $B=1+41v$. At depth two we can hold the old $x$ fixed. For II, the ordinate at 3 is $13\cdot3+145=184$. Subtract $3^3+3+1$ from its square, then divide by 41. The quotient 825 leaves 5. At 6, the ordinate 892 gives quotient 19401, leaving 8. Subtract the clues to get $3u=3$, then $v=2$.

Before uncovering the numbers, count the points again. At 3 and 6 the squared ordinates leave 236 and 551, exactly what the trial coefficients require. All 41 moves from each selected point work. There is no third contact and all other classes cancel. Both [complete records](cubic-lifts.pdf#page=15) check, giving **(1, 1)** and **(42, 83)**. Add weight 1 at tick 0. Both clues still work, yet the record is impossible.

## Construction algorithm

1. Supply the prime, smooth small equation and fixed coordinates. The [field scan](dashboard.html#tilt) orders triples by second horizontal coordinate, first horizontal coordinate and slope. The two selected points must give independent clues. An empty search and a corrupted reply are different outcomes.
2. Choose the depth and an extension of the slope. Request one labelled sum. In its [exact power coordinates](cubic-lifts.pdf#page=4) the last position in every block is implicit. Append zero. At even depth read the maximum, at odd depth the mean. [Try the tied maxima](dashboard.html#read) by choosing **5 · Odd depth** in step 2. The parity labels provide a second way to read the heights.
3. Use the two discriminants to [solve for successive digits](cubic-lifts.pdf#page=6). The same two horizontal coordinates keep the equations independent. Regenerate every weight and compare. See the [derivation](cubic-lifts.pdf#page=4), [worked examples](cubic-lifts.pdf#page=15) and [implementation](src/python/tomography.py).
4. For a new puzzle choose **Make a fresh hidden lift**. Predict a height, read the two rows and verify. Add one to a spare term, then read and verify again. **Reset all** starts over. The [paper exercise](cubic-lifts-companion.pdf#page=7) also works with a partner.

From the extracted directory, run

```bash
python3 -IB src/python/practice.py 41 2 1 1 auto 145=41 814=41
```

```text
Slope 13
(3,20)  base 22  label 43  height 145
(6,31)  base 35  label 59  height 814
Depth 2  residuals (9, 30)  right sides (5, 8)  digits (1, 2)
Forward comparison passed. Coefficients (42, 83)
```

The program checks the supplied instance. The infinite range requires the proof.

## Why it matters

If you design a projection experiment, the [contact test](cubic-lifts.pdf#page=7) lets you decide in advance whether a direction will distinguish every possible lift. A bad direction leaves whole families tied even in complete line counts. For instance all 1,681 candidates above agree under [horizontal projection](dashboard.html#zero). A good direction can carry much more than its magnitude. At tilt 13 exactly 41 candidates share each length at depth two.

One exact value can be large. Its dense representation has $(p-1)p^{e-1}$ signed integers. On promised data two fixed binary labels suffice within three bits of the counting bound. At 41² they take 12 bits. Certification of an arbitrary reply still uses the full record. A different question concerns [absolute error in a complex sample](cubic-lifts.pdf#page=14). If there are exactly two reduced contacts, both ordinary and at distinct horizontal coordinates, we give an attained minimum distance. The [midpoint experiment](dashboard.html#price) shows why the half-distance condition is strict.

## Which lift lies closest to a blurred sample?

Try [the signed ruler](dashboard.html#ruler). Aim five units to the right. The direction with the largest projection misses by about 2.429. A **negative** mark on the other setting misses by about 0.270. Move the tip to ten units and the winner changes. Each orientation uses the same signed marks, so testing the largest and smallest projections covers both signs.

In the [two-scan theorem](cubic-lifts.pdf#page=14) this works with exactly two reduced contacts, both ordinary with distinct abscissae. After simulating one public reference, compare 41 projections and 82 distances here. For an example inside the half-gap, try

```bash
python3 -IB src/python/nearest.py 41 2 1 1 13 -2.20 -13.47
```

The third step around the dial and mark 9 give heights 842 and 1593, hence **(124, 821)**. The distance is about 0.004697. A nearest reply identifies the sender's lift under the stated noise and score bounds. The [program](src/python/nearest.py) illustrates the search with rounded numbers. It cannot certify its own rounding errors.

## What the shtuka contributes

The shared question is how much a labelled observation retains when we pass between levels. Here the maps are the familiar reductions modulo powers of a prime. Keeping the labels lets us follow a selected residue class across levels. Changing coordinates or keeping only lengths can lose that information. The argument is independent of any construction of an absolute shtuka. It assumes neither an intrinsic measurement device nor an earlier theorem identifying curves up to isomorphism.

## What was known and what changes here

| Earlier result | What this paper does | Where to look |
|---|---|---|
| [Lam and Leung, first identity of Theorem 2.2 and (2.4)](https://arxiv.org/pdf/math/9511209v1#page=4) | Translates of the prime relation give the constants lost in a block. We derive this special case directly and locate a contact despite the loss. | [Power coordinates and pairing](cubic-lifts.pdf#page=4) |
| [Zúñiga-Galindo, Theorem 3.1](https://arxiv.org/pdf/math/0207201v1) | A large-frequency estimate concerns a given curve under the stated origin conditions. Here the curve varies and its critical values determine two coefficients. | [Local model](cubic-lifts.pdf#page=4) |
| [Levinson and Markel, Theorem 1](https://arxiv.org/pdf/2011.10130v2) and [Levinson, Markel and Triantafillou, Theorem 8](https://arxiv.org/pdf/2112.05855v3) | A known population and one coefficient suffice for prime-length binary vectors. A frequency band applies to generic prime-power binary images. We select a single frequency for every lift of a fixed smooth cubic. | [Comparison](cubic-lifts.pdf#page=2) and [uniform theorem](cubic-lifts.pdf#page=2) |
| [Harshan and Rajan, equation (3) and Fig. 4](https://arxiv.org/pdf/0908.1163#page=4) | They group phase sums on circles. For odd order we separate rotation from position on one signed scale and recover the cubic. | [Common ruler](cubic-lifts.pdf#page=14) |
| [Stepanov, 1969](https://doi.org/10.1070/IM1969v003n05ABEH000834) | A polynomial argument bounds the two sign classes needed for the slope count. The small fields use explicit witnesses. | [Tail](cubic-lifts.pdf#page=9) and [finite proof](cubic-lifts.pdf#page=10) |

This is a reconstruction and extension. Priority is unresolved. The paper proves the estimates it uses and assumes no previous result of the series. The [open questions](cubic-lifts.pdf#page=18) include bit costs for certified scores and separation with more contacts.

## Technical abstract

One exact Fourier coefficient determines both lifted coefficients of a smooth short Weierstrass equation for every prime $p≥41$. Choose a direction from the known reduction in fixed coordinates before the depth or the hidden digits are specified. On $y^2=x^3+9$ at 37, every primitive direction admits collisions even in complete line counts. Two fixed directions suffice there.

For $p≥5$ a primitive direction succeeds exactly when contacts have at least two distinct abscissae. Differences of counts reveal critical heights and, at depth two, the lines missing a contact class. A character estimate and finite certificates give the sharp inequality $43N≥2p$ for the number of successful nonzero slopes when $p≥41$. Linear binary storage comes within three bits of the counting bound after exact acquisition. With exactly two contacts, both ordinary and at distinct abscissae, we give the sharp complex error radius. After public calibration, scanning projections and two rows of distances replaces a quadratic search. We bound the score errors allowed by a prescribed noise margin.

**The main result is [Theorem 1.1 on page 2](cubic-lifts.pdf#page=2).** First [pair the points](cubic-lifts.pdf#page=4). Next [invert the two rows](cubic-lifts.pdf#page=5). Finally [count the available slopes](cubic-lifts.pdf#page=8) and [test the boundary at 37](cubic-lifts.pdf#page=11). Dropping the fixed reduction can make even the [cause of a zero](cubic-lifts.pdf#page=16) ambiguous.

## Proof and computation

All names below are in `CubicLifts`. The [index](src/lean/results.csv) gives each page, declaration, line and import root. The [formal guide](src/lean/README.md) identifies the hypotheses and bridges.

| Claim | Lean source | Independent control |
|---|---|---|
| Selection and sharp fraction | [`density` and `uniform_slope`](src/lean/CubicLifts/Boundary.lean) | Two orders of counting in [Rust](src/rust/README.md) and an [orbit calculation](src/python/census.py) |
| Every primitive direction at 37 | [`collision37` and `two_directions37`](src/lean/CubicLifts/Exception.lean) | [All 1,406 direction classes at depth two](src/python/profiles.py) |
| Exact response and recognition | [`Search.acquisition`](src/lean/CubicLifts/Select.lean) | [Raw enumeration, changed digits and false replies](tests/test_cubics.py) |
| Storage, phase and minimum distance | [`Binary.overhead`](src/lean/CubicLifts/Sketch.lean), [`PairOnly.magnitude_count`](src/lean/CubicLifts/Magnitude.lean), [`PairOnly.least_distance`](src/lean/CubicLifts/Precision.lean) | [Six direct distance checks](tests/test_distance.py) with absolute tolerance $10^{-10}$, plus exact records at 41 |
| Nearest response and identification under a margin | [`PairOnly.ruler`](src/lean/CubicLifts/Ruler.lean), [`scan`, `margin` and `read_grid`](src/lean/CubicLifts/Nearest.lean) | [All lifts on five grids](tests/test_nearest.py) |
| Polynomial families under the three regularity hypotheses | [`Family.affine_rank`](src/lean/CubicLifts/Affine.lean) | [Quintic at 11](src/rust/src/quintic.rs) and [three failures](cubic-lifts.pdf#page=19) |

## Reproduce the results

Open [dashboard.html](dashboard.html) directly in a modern browser. It uses no network. See the [requirements, cached runs and diagnostics](tests/README.md) for Python 3.12, Chromium, Rust, Lean 4.37.1 and the pinned Mathlib checkout. The public driver builds the Rust controls with locked dependencies and compares exact CSV output for 93 primes. No TeX installation is needed.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command checks sources, calculations and the Lab. Its successful receipt ends with `FORMAL VERIFICATION SKIPPED (--quick)`. The second includes a clean Lean build, counterexamples, two dependency audits and two fresh kernel replays. Use `--lean` for proofs alone and add `--offline` with cached dependencies. The foundation allowlist is `propext`, `Classical.choice` and `Quot.sound`. A formal pass concerns elaborated statements. Correspondence with the mathematical claims requires independent review.

The command prints the run directory and saves `formal-verification.txt` beside `stages.tsv` there. Check each PASS against its evidence, FAIL against the diagnostic and log, and SKIP against the mode or earlier failure. A failed check exits nonzero and retains partial results. The [reproduction guide](tests/README.md) explains the individual records.

## Subject classification

- **Primary Subject** `math.NT` — Number Theory
- **Secondary Subjects** `math.AG` — Algebraic Geometry · `math.IT` — Information Theory
- **[MSC2020](https://msc2020.org/)** Primary `11T23` · Secondary `11L07`, `11G20`, `94A12`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/cubic-lifts>\
**Website** <https://vasja34.github.io/preprints/math-pure/cubic-lifts/>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *What a Missing Point Reveals: Single-Harmonic Tomography of Cubic Lifts (p ≥ 41 vs p = 37).* Research preprint, 26 December 2026. [Contact Vadim Moldavsky](mailto:vajsa34@gmail.com) with the claim, example or run log in question. Codex provided AI assistance. The ORCID belongs to Vadim Moldavsky.

```bibtex
@misc{MoldavskyCubicLifts,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {What a Missing Point Reveals: Single-Harmonic Tomography of Cubic Lifts
           ({$p\ge 41$} vs {$p=37$})},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 26 December. Codex provided AI assistance.}
}
```
