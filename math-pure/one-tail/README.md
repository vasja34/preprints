# [Can One Joint Tail Certify Independence? —<br>Rank Factorization in the Absolute Shtuka Ω′](one-tail.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can we reuse one reading?

Try two half-circle tests and a third fair switch. In [the lab](dashboard.html) rotate one half-circle towards the other. At 30 degrees, 240 of 720 cases pass both. The union has 480 and the repeated test has 420. The same arithmetic over two fields can have different reference ranks. Return to zero, switch to arithmetic modulo seven and check why the average drops by 1/8.

![Two half-circles share one third of the turn at 30 degrees](visualizations/drawing.svg)

The [companion](one-tail-companion.pdf#page=2) asks you to assign one label to a four-letter message without seeing an earlier answer. Move one word in group A to make the label independent. Moving a B word also repairs the total but leaves a hidden dependence. Longer blocks need a new assignment on each whole block.

The [uniform guarantee](one-tail.pdf#page=4) allows the formula to be chosen after the tail reading. Round every axis except one. An output coordinate changes at just one threshold along that remaining axis. Read the [rank comparison](one-tail.pdf#page=9) and try changing the number of occurrences in the lab. The price is independent of that number.

At a [preselected level](one-tail.pdf#page=4), a dependent system exceeds three times the independent reference. The required absolute precision can be very high. This is an exact rank experiment.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](one-tail.pdf#page=3), [construction](one-tail.pdf#page=6), [limitations](one-tail.pdf#page=14) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` checks 45 angles and 361 pairs of frequency rows. The full driver also compares both sets of rows against Rust.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.IT` — Information Theory · `math.ST` — Statistics Theory
- **[MSC2020](https://msc2020.org/)** Primary `60F10` · Secondary `94A17`, `06C05`, `60G15`, `68V20`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/one-tail>\
**Website** <https://vasja34.github.io/preprints/math-pure/one-tail/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Can One Joint Tail Certify Independence? — Rank Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026onetail,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Can One Joint Tail Certify Independence? --- Rank Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
