# [Covariance Loss in Gaussian Feedback —<br>Scalar Factorization in the Absolute Shtuka Ω′](feedback-loss.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## How far can three fair switches drift?

All eight words are equally likely. Sort the score into four blocks of 6, 18, 18 and 6 cards. The original predictions, multiplied by three, are −3, −1, 1 and 3. Can three fair switches reverse every prediction and still arise from a linear gate with the same reports?

![Four groups of predictions across 48 cards](visualizations/drawing.svg)

Read the new scores in order. The first six sum to zero. On the next five cards the running total drops to −15. The next twelve steps bring it to −3, and one more to zero. In that second block the changes from −1 total 38. Across the four blocks the changes total 112, so the actual mean change is 112 ÷ (48 × 3) = 7/9.

## Four experiments

1. [Trace the deck](dashboard.html#deck). At full reversal the total is positive on the first card. No ordinary joint distribution test on the signs alone sees this problem.
2. [Choose a target](dashboard.html#target). At 5/6 an ordinary joint law works. With both requirements the largest error is 7/9, and the 16 entries in the table are forced. Try 7/12 to find a mixture that works.
3. [Balance two branches](dashboard.html#branch). Two unequal values can still have conditional mean zero. These values come from the limiting problem with many calibration moments.
4. [Move one score](dashboard.html#walk). At step target 1.34 the optimal Gaussian coupling fails a test at the median. The step target and its attained mean distance are distinct.

The [article](feedback-loss.pdf#page=4) constructs every admissible marked response on a fixed score in the rank closure. The [limiting endpoint](feedback-loss.pdf#page=15) is about 1.385315 after multiplying errors by the square root of the number of switches. The [companion](feedback-loss-companion.pdf#page=2) works through the deck. These calculations use exact probability laws.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](feedback-loss.pdf#page=4), [construction](feedback-loss.pdf#page=6), [limitations](feedback-loss.pdf#page=19) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` checks the deck and prints the three-sign endpoints and the limiting marked maximum. The full local command also runs the independent Rust calculations, tests the offline laboratory and invokes both formal checks.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.OC` — Optimization and Control · `math.ST` — Statistics Theory
- **[MSC2020](https://msc2020.org/)** Primary `60E05` · Secondary `49Q22`, `60G15`, `60E15`, `06C05`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/feedback-loss>\
**Website** <https://vasja34.github.io/preprints/math-pure/feedback-loss/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Covariance Loss in Gaussian Feedback — Scalar Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026feedbackloss,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Covariance Loss in Gaussian Feedback --- Scalar Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
