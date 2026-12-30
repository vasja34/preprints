# [Persistent Image Lengths from Fluctuations —<br>Boundary Factorization in the Absolute Shtuka Ω′](cycle-births.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Did the same loop survive?

Draw one loop at the start and one at the end. Is it the same loop? When the second path opens you can fill a trip that goes round the old loop once and the new loop twelve times. Count turns in threes. The old loop disappears while the new one still counts.

![One long interval and a pair of short intervals showing the same counts](visualizations/drawing.svg)

Read the [story of the two loops](cycle-births-companion.pdf#page=1). In the [interval experiment](dashboard.html#loops) choose **Five and two**. Pay two to shorten the long bar and two for the short one that is missing. Now change the turn count to one. Which payment disappears?

## Measuring the missing information

Two fair lights flash. Their sum has square four on agreement and zero otherwise. Hide the old coordinate and read the projected boundary. At prime two and depth three, **Recover one** in the [sign experiment](dashboard.html#signs) gives agreement 11/24. The rational prediction is 3/8. Subtract four times this difference times six from the possible length three. One unit survived. The [calibration](cycle-births.pdf#page=12) explains the minus sign and the units. Trial counts are editable examples. The sample theorem assumes fresh draws of the whole specified pair.

The [inverse experiment](dashboard.html#pattern) hides a difference at one depth. Compare two eights with four and sixteen. Even an exact observation at every other depth leaves a missing value. The [least relative torsion](cycle-births.pdf#page=15) follows from second differences. In the Absolute Shtuka, different cuts on [identical incidence matrices](cycle-births.pdf#page=17) can attain that price.

## What changes at the next scale?

Try the [negative middle bar](dashboard.html#warning), [subdivision of a graph](dashboard.html#graph) and [an impossible sequence of maxima](dashboard.html#order). A layer can have a negative signed entry. Keep the two positive diagrams and transport one into the other. The [ordered estimate](cycle-births.pdf#page=4) controls the sum of these movements. The graph example measures births only.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](cycle-births.pdf#page=4), [construction](cycle-births.pdf#page=5), [limitations](cycle-births.pdf#page=23) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` reports 2,779 distinct records. The full reader command compares the records with the Rust output. Twelve turns give 11/24 at depth three over two. The one-time split costs four for durations five and two. The apparent two-point schedule has attainable score one.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.AT` — Algebraic Topology
- **Secondary Subjects** `math.CO` — Combinatorics · `math.NT` — Number Theory
- **[MSC2020](https://msc2020.org/)** Primary `55N31` · Secondary `05C50`, `11G50`, `05B35`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/cycle-births>\
**Website** <https://vasja34.github.io/preprints/math-pure/cycle-births/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Persistent Image Lengths from Fluctuations — Boundary Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026cyclebirths,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Persistent Image Lengths from Fluctuations --- Boundary Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
