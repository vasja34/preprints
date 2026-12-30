# [Can Exact Measurements Recognize Finite Preparation? —<br>A Factorization Obstruction in the Absolute Shtuka Ω′](finite-marks.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## What is the last lamp you can see?

Light one lamp at the beginning of a row. On a second row skip just that first lamp and light all the others. A meter with weights one half, one quarter, one eighth and so on gives the same answer on both rows.

![The one-flash row and the tail row](visualizations/drawing.svg)

A more careful observer asks to see the first three lamps. [Change the two rows](dashboard.html#lamps) so that both questions are still answered identically. The [companion](finite-marks-companion.pdf#page=2) shows why this step works and what it would take to handle a question about all the lamps.

## A statement about any continuous question

The theorem allows a different continuous measurement at every history. The [two blocks](dashboard.html#bands) let the proof choose a reply that keeps an entire tail available. The first few lamp settings may depend on how you fill the tail. Compactness rules out an infinite path when every input must stop. The [terminal fibre](finite-marks.pdf#page=3) therefore contains opposite answers. Its Lean proof takes the finite cube fixed-point theorem as a hypothesis.

## Why use the Absolute Shtuka?

An arithmetic mark can remember a change of tiny rank at enormous depth. Check [what survives](dashboard.html#survive) after a piece of mass 1/64 enters at depth 4096. A Lipschitz construction [prescribes the sets](finite-marks.pdf#page=10) on which this mark has a finite preparation and on which each prime has bounded loss. The [prime experiment](dashboard.html#primes) explains how those questions can have different answers.

## Which information is available?

Try [paying for a random choice](dashboard.html#chance). An exact real seed, a stream of bits used up to an almost surely finite time and a noisy observation are different experiments. The [two limits](dashboard.html#limits) illustrate what can be learned when individual answers may be approximated repeatedly. None of the finite runs decides an infinite tail by inspecting a finite prefix.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](finite-marks.pdf#page=3), [construction](finite-marks.pdf#page=6), [limitations](finite-marks.pdf#page=16) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` reports seven groups and compares 4,767 rows in the verification script. The introductory pair gives one half, the shifted pair gives five eighths and a half-sized overwrite reduces the guaranteed length from 24 to 12.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.GN` — General Topology
- **Secondary Subjects** `math.LO` — Logic · `math.IT` — Information Theory
- **[MSC2020](https://msc2020.org/)** Primary `54F45` · Secondary `03E15`, `62C20`, `94A17`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/finite-marks>\
**Website** <https://vasja34.github.io/preprints/math-pure/finite-marks/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Can Exact Measurements Recognize Finite Preparation? — A Factorization Obstruction in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026finitemarks,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Can Exact Measurements Recognize Finite Preparation? --- A Factorization Obstruction in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
