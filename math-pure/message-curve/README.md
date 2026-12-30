# [From Compression to Rare Events and Back —<br>Information Factorization in the Absolute Shtuka Ω′](message-curve.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Is the best one-bit announcement worth eight, or six?

The labelled requests in [the opening experiment](message-curve.pdf#page=1) cover four independent fair bits. They agree on all joint upper ranks for the old questions. At a public budget of one bit the two optimal rewards are different. The [companion](message-curve-companion.pdf#page=1) proves the upper bound by charging the same message to four bits.

![The value of announcing bit zero](visualizations/drawing.svg)

In the [experiment](dashboard.html), change the reward attached to each receiver, then move the two added questions together. Use the three readings of one interval to count how many slopes exceed it. The [recovery formula](message-curve.pdf#page=10) uses second differences at known precision.

## A comparison that can reverse

At the same weights the augmented energies are 250 and 248. At the same thresholds the exponents are 250 and 760/3 in bits. The [two contacts](message-curve.pdf#page=11) explain why the ordering changes. A final [noncommuting example](message-curve.pdf#page=11) separates the forward hypothesis from the inverse hypothesis.

The oracle bound assumes access to exact yes-or-no queries on the asymptotic exponent in the specified units. The finite programs instead take the questions as known. They check the formulas and changed cases.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](message-curve.pdf#page=3), [construction](message-curve.pdf#page=5), [limitations](message-curve.pdf#page=13) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` prints the counts for all 17,612 rows. The full verification command compares the independent executable and the reference output in the same order.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.IT` — Information Theory
- **Secondary Subjects** `math.PR` — Probability · `math.OC` — Optimization and Control
- **[MSC2020](https://msc2020.org/)** Primary `94A15` · Secondary `94A17`, `60F10`, `06C05`, `52A41`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/message-curve>\
**Website** <https://vasja34.github.io/preprints/math-pure/message-curve/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *From Compression to Rare Events and Back — Information Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026messagecurve,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {From Compression to Rare Events and Back --- Information Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
