# [Two Thresholds for Random Field Repair<br>and Factorization in the Absolute Shtuka Ω′](two-thresholds.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can all six streets get their best deal?

Arrange nine lamps in a square. A row may have zero, one or three lights. A column may have zero or two. Each crossing has just one lamp. The cards below give the chances of the different pictures, with every placement of a given type equally likely.

![Four blank cards, nine pairs and three cards with six lights](visualizations/drawing.svg)

Pick eight cards for the eight highest scores. Can you get thirty lights? Even the three brightest cards give only eighteen. The five remaining places give at most ten more. So the best eight cards hold 28 of the 36 lights. That is 7/9. A separate street can keep all its lights in the high half.

## Four experiments

1. [Test a picture](dashboard.html#window). Six street rules and their frequencies fix the chances of all thirteen legal windows. A picture with four lights cannot work.
2. [Fill the top half](dashboard.html#high). Replacing one bright card with a pair lowers the count by four. The [companion](two-thresholds-companion.pdf#page=2) explains how the card count constrains a continuous normal score.
3. [Move a point](dashboard.html#map). Demand at least three quarters of the lights above the median. With the other reading zero every street can achieve its own best cost simultaneously. The same readings cannot come from the prescribed linear measurements in characteristic two. In this arithmetic 1 + 1 = 0. The [rank obstruction](two-thresholds.pdf#page=7) is stronger than the count.
4. [Set the first reading to 9/10](dashboard.html#price). The shared rule now costs about 0.02420 more than the best separate rule per site. The display sums the losses over all score levels.

For a common score these measurements give two exact regions. Changing scores from site to site preserves [a gap](two-thresholds.pdf#page=4) for the specified finite-range construction. The exact boundaries for every finite range are open.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](two-thresholds.pdf#page=3), [construction](two-thresholds.pdf#page=5), [limitations](two-thresholds.pdf#page=15) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` prints the thresholds 2/9 and 2/7. The quick command below also checks the independent 48,573-line control and the offline exercises.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.OC` — Optimization and Control · `math.RA` — Rings and Algebras
- **[MSC2020](https://msc2020.org/)** Primary `60G60` · Secondary `49Q22`, `15A03`, `06C05`, `60G15`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/two-thresholds>\
**Website** <https://vasja34.github.io/preprints/math-pure/two-thresholds/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Two Thresholds for Random Field Repair and Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026twothresholds,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Two Thresholds for Random Field Repair and Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
