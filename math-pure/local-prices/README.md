# [Same Local Data, Different Rare Events —<br>The Cost of Joint Factorization in the Absolute Shtuka Ω′](local-prices.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Why do two rooms give different answers?

All one-, two- and three-person observations match, even up to changes of coordinates. The first observer can still see whether the same line survives a change of partners. The two choices give exponents 12/5 and 5/2 for the fourfold high cut in the Absolute Shtuka Ω′. The [first computation](local-prices-companion.pdf#page=2) shows where each number comes from.

![The two relations seen by the first observer](visualizations/drawing.svg)

In the [lab](dashboard.html), start with equal heights. Try to pay for every intersection in the first room. No vote can fix the deficit on a certain plane. Switch rooms. Who can receive an extra vote now? Try the last observer and then the third. The [weight test](local-prices.pdf#page=10) describes all the successful choices.

## A second prediction

At 5 in 13 the same calculation gives a sharp lower reciprocal exponent of 77/200. Its [graph interpretation](local-prices.pdf#page=5) gives 54/65 for the smallest total joint yes probability on twelve ordered edges. This compares two optima. It supplies no rule for lifting an individual finite-field arrangement to real space.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](local-prices.pdf#page=4), [construction](local-prices.pdf#page=7), [limitations](local-prices.pdf#page=17) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` reports 221,004 incidences and 350 dimension pairs. The verification script adds a line-by-line comparison with Rust of 1,404 histogram entries and 350 endpoint rows.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.IT` — Information Theory · `math.FA` — Functional Analysis
- **[MSC2020](https://msc2020.org/)** Primary `60F10` · Secondary `94A17`, `51E20`, `42C15`, `81P45`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/local-prices>\
**Website** <https://vasja34.github.io/preprints/math-pure/local-prices/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Same Local Data, Different Rare Events — The Cost of Joint Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026localprices,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Same Local Data, Different Rare Events --- The Cost of Joint Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
