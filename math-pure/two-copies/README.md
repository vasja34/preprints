# [When Two Copies Certify Factorization in the Absolute Shtuka Ω′](two-copies.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## When does one pair predict a whole family?

Two finite assemblies agree on every one-site rational rank. A coincidence measured on the pair changes from 1/42 to 1/6. It marks exactly where the prediction from the single-site profile fails. In the Absolute Shtuka the same comparison gives an equivalence for all rational linear tests of four ternary cuts.

![One choice in forty-two or in six](visualizations/drawing.svg)

Open the [Reader Lab](dashboard.html). Start with three copies and then change the polynomial. In the [companion](two-copies-companion.pdf#page=1) subtract two coordinates to see why the missing fraction is one quarter of the coincidence. The [main theorem](two-copies.pdf#page=4) explains the role of zero excess. A complete arithmetic example with strictly positive excess is open.

## Four experiments

1. Switch between two polynomials. The [field calculation](two-copies.pdf#page=11) uses a different tensor product for the same one-site diagram.
2. Count the chains that reach each height. [The prediction](two-copies.pdf#page=4) weighs the common heights of two blocks.
3. Two random rules can agree on their pair and differ on their triple. This ordinary example explains why the criterion compares with a calibrated prediction.
4. Tighten the excess at a hundred stations and evaluate the [error radius](two-copies.pdf#page=4). The general estimate can be vacuous for imprecise readings.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](two-copies.pdf#page=3), [construction](two-copies.pdf#page=5), [limitations](two-copies.pdf#page=12) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` computes the two pair values 1/42 and 1/6 by rational elimination. The full command also checks all 3,217 rows against independent orbit and column counts.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.RA` — Rings and Algebras
- **Secondary Subjects** `math.PR` — Probability · `math.CO` — Combinatorics
- **[MSC2020](https://msc2020.org/)** Primary `16S50` · Secondary `15A03`, `15A27`, `60G09`, `06C05`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/two-copies>\
**Website** <https://vasja34.github.io/preprints/math-pure/two-copies/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *When Two Copies Certify Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026twocopies,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {When Two Copies Certify Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
