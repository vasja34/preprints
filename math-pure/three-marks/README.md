# [Recovering Rank Distance from Residues —<br>Factorization of Depth Profiles in the Absolute Shtuka Ω′](three-marks.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can two lines look the same on two rulers?

One line stays level. The other rises by 36 at each step. Keep only the remainder of the height after division by four, then by nine. Both rulers give the same readings for every integer step. Try eight and the agreement breaks. Can any finite list of rulers force a permanent answer?

![The two directions have equal readings with two rulers and differ with the third](visualizations/drawing.svg)

[Change the ruler](dashboard.html#rulers) or [work on paper](three-marks-companion.pdf#page=1). Replacing 36 by 72 restores equality for these three rulers. The need to pay for the new direction leads to a sharp quantitative reconstruction estimate in the Absolute Shtuka Ω′. The same arithmetic inequality controls every prime. Without a common budget, finite agreement can coexist with rational distance one.

The article gives a triple of rational subspaces with no finite preparation. Each prescribed finite list of observations admits an exact finite match, even by complementary subspaces. The paper distinguishes the two meanings of a finite answer and shows how two power series control the later readings. The natural boundaries occur for a completed example. The general recurrence question for finite preparations remains open.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](three-marks.pdf#page=3), [construction](three-marks.pdf#page=5), [limitations](three-marks.pdf#page=13) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` prints totals for 120 windows, 24 shears, 216 complement tests and 33 clock readings. The full script compares all 393 rows with the Rust executable. The finite calculations concern ordinary coefficient spaces. The paper explains the marked transfer.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.NT` — Number Theory
- **Secondary Subjects** `math.CV` — Complex Variables · `math.RA` — Rings and Algebras
- **[MSC2020](https://msc2020.org/)** Primary `11S99` · Secondary `06C05`, `15A21`, `30B30`, `60G15`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/three-marks>\
**Website** <https://vasja34.github.io/preprints/math-pure/three-marks/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Recovering Rank Distance from Residues — Factorization of Depth Profiles in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026threemarks,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Recovering Rank Distance from Residues --- Factorization of Depth Profiles in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
