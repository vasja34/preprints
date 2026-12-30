# [Alignment Does Not Factor Through<br>the Internal Ranks of the Absolute Shtuka Ω′](internal-ranks.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can you exchange the readers with one shuffle?

Take 64 cards. One reader sees two letters, each numbered 0 to 3. The other sees a position, its letter and a spare bit. Make a second deck and switch the readers. Each reader sees 16 answers, all equally common. Would you bet that one shuffle of the second deck can make each reader’s old and new reports determine one another?

![Two reports from card 28 before any shuffle](visualizations/drawing.svg)

Try the letters 1 and 3 in binary, 01 and 11. Choose the first position and spare bit 0. The low digits agree, so write 0. Append the other letter’s high digit to get 01. The selected low digit and the spare bit give 10. Exchange 01 with 10. The selected letter becomes 00 and the other becomes 01, with spare bit 1. Card 28 becomes card 5. Swap again to get 28.

This rule halves the loss over the whole deck. Could a cleverer shuffle eliminate it? The internal ranks of the Absolute Shtuka agree at every word length. Still, even the best common shuffle leaves at least 4/33 bits per trial of combined variation on arbitrarily long words.

## Four tests of the claim

1. In the [Reader Lab](dashboard.html#shuffle), card 28 goes to card 5 and back. This shuffle costs four bits. Compare the [worked example](internal-ranks.pdf#page=11) with the [companion](internal-ranks-companion.pdf#page=2). The exact minimum is open.
2. The first reader can try a new binary question. [Count the choices](dashboard.html#partition) with equally many yes and no answers after any second report. There are 45 partitions one way and 129 the other. [Counting them](internal-ranks.pdf#page=11) uses new questions outside the internal record.
3. [Grow the alphabet](dashboard.html#rate). The price of the best possible shuffle approaches four bits per bit of position information. The [decoder argument](internal-ranks.pdf#page=7) allows every common relabelling, including those mixing the trials.
4. [Combine blocks](dashboard.html#grid) at different scales. An estimate using the largest total over a suffix of the list gives [a whole family](internal-ranks.pdf#page=4) of separated experiments with the same internal measurements. The infinite cube belongs to the completion.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](internal-ranks.pdf#page=4), [construction](internal-ranks.pdf#page=6), [limitations](internal-ranks.pdf#page=12) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` reports 45 and 129 partitions. The quick command below compares 114,097 exact records in order, then checks the local scripts and their tests.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.IT` — Information Theory
- **Secondary Subjects** `math.PR` — Probability · `math.MG` — Metric Geometry
- **[MSC2020](https://msc2020.org/)** Primary `94A17` · Secondary `60A10`, `06C05`, `60G15`, `94A15`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/internal-ranks>\
**Website** <https://vasja34.github.io/preprints/math-pure/internal-ranks/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Alignment Does Not Factor Through the Internal Ranks of the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026internalranks,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Alignment Does Not Factor Through the Internal Ranks of the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
