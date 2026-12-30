# [Why Consistent Rank Prediction Costs More —<br>Matrix Pencil Factorization and the Absolute Shtuka Ω′](rank-prediction.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Where would you put one counter?

Hide the counter in one of three boxes. Guess half a counter in each box. Every guess misses by exactly one half. Now draw the prediction by distributing a single counter. Three halves will not fit.

![Half in each of three boxes compared with one third in each](visualizations/drawing.svg)

Two boxes still fit. For three, the equal split gives the smallest possible worst error, two thirds. Try a different size in the [box experiment](dashboard.html#boxes) and connect losses to ranks in the [companion](rank-prediction-companion.pdf#page=1).

## A decision that costs sixteen

Buy powers 1, 2 and 4 at a small factor. These measurements cost seven in total. Two extra degree-sixteen candidates fit the remaining uncertainty on generic replies. A third raises the price of a law to twenty-three. The numerical answers still cost seven. [Change the degree](dashboard.html#bill) and [check the tight allocation](rank-prediction-companion.pdf#page=4). On a different task, [skip a measurement](dashboard.html#skip) after seeing the previous answers. Notice how the slope determines the next question.

## What transfers to the Absolute Shtuka?

A marked circuit of integral projections supplies a height budget. This transfers upper bounds for the abstract problem. A positive two-colour Laplacian even has [forced rank](rank-prediction.pdf#page=17). The abstract alternatives used for lower bounds need not arise from the marked circuit. [Exact prices](rank-prediction.pdf#page=12) have a support hypothesis. The code uses small, exact examples and does not enumerate a height class.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](rank-prediction.pdf#page=3), [construction](rank-prediction.pdf#page=5), [limitations](rank-prediction.pdf#page=18) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` prints the four finite counts and a note about the independent run. With the verification script, all 3,043 rows must agree exactly. The first price example gives 7 and 23 with three degree-sixteen alternatives. The skipped fifth power has normalized error 1/80.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.RA` — Rings and Algebras
- **Secondary Subjects** `math.NT` — Number Theory · `math.IT` — Information Theory
- **[MSC2020](https://msc2020.org/)** Primary `16S85` · Secondary `15A22`, `11G50`, `41A46`, `94A17`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/rank-prediction>\
**Website** <https://vasja34.github.io/preprints/math-pure/rank-prediction/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Why Consistent Rank Prediction Costs More — Matrix Pencil Factorization and the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026rankprediction,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Why Consistent Rank Prediction Costs More --- Matrix Pencil Factorization and the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
