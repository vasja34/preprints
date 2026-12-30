# [How the Absolute Shtuka Ω′ Detects Hidden Time Patterns<br>by Factorization of Extreme-Event Costs](hidden-runs.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

Two stationary fields have identical finite-set entropies and Gaussian pair laws. Even the equal-level prices of all reports on a single word agree. Which calendars reveal a difference in the extreme-event cost?

[Choose the dates](dashboard.html#calendar) or [start with the thirteen-bit word](hidden-runs-companion.pdf#page=1). Can days 0, 1 and 2 contain all of b, b + 1 and b + 3? Their span is only 2. Move the final date to day 3. Now the three reports of word zero fit exactly.

![The three reports of word zero arrive in the highlighted columns](visualizations/drawing.svg)

Try weights 1, 1, 1 on that word. Half their sum gives the water level 3/2. The local correction is 3(3/2 − 1)/24 = 1/16. This is the change in the squared support at fixed weights. The price of a calendar uses optimized weights across all contributing words. The complete three-date calculation gives 636/275 against 1200/527.

The [main theorem](hidden-runs.pdf#page=4) prescribes a finite list of patterns. The gap is bounded above and below by constants times the weighted count of complete occurrences, even at one sufficiently high level. The [sparse observation law](hidden-runs.pdf#page=13) recovers the smallest pattern size. The statistic concerns exact intersection ranks. It is not an estimator for noisy samples.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](hidden-runs.pdf#page=4), [construction](hidden-runs.pdf#page=6), [limitations](hidden-runs.pdf#page=14) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` reports the exact gap on three dates. The offline command adds 1,015 comparison lines against Rust. A quick run skips Lean.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.ST` — Statistics Theory · `math.IT` — Information Theory
- **[MSC2020](https://msc2020.org/)** Primary `60G15` · Secondary `60F10`, `60G10`, `51F99`, `94A17`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/hidden-runs>\
**Website** <https://vasja34.github.io/preprints/math-pure/hidden-runs/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *How the Absolute Shtuka Ω′ Detects Hidden Time Patterns by Factorization of Extreme-Event Costs*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026hiddenruns,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {How the Absolute Shtuka {Ω′} Detects Hidden Time Patterns by Factorization of Extreme-Event Costs},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
