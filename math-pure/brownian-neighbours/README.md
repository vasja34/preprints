# [Can Brownian Neighbours Fit the Crossing Pairs? —<br>Scalar Factorization in the Absolute Shtuka Ω′](brownian-neighbours.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

Four observations have Brownian neighbours. Can every observed pair come from one random history? [Try the sign test](dashboard.html#album) or [read the four-picture example](brownian-neighbours-companion.pdf#page=1).

A gate in the Absolute Shtuka Ω′ can split the current score while hiding rank from an older cut. We characterize the simultaneous profiles of that hidden rank in closure. One complete crossing table predicts every positive lag in either direction. A nonzero profile rules out a common scalar history on sufficiently long geometric grids.

The [four-time example](brownian-neighbours.pdf#page=11) needs nine rank readings at fixed marginals. The sign gap exceeds 0.0049. In Euclidean transport cost one of the six two-variable laws has to move by more than 0.002. These are lower bounds. The best repair is unknown.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](brownian-neighbours.pdf#page=3), [construction](brownian-neighbours.pdf#page=5), [limitations](brownian-neighbours.pdf#page=12) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` reports the two four-time margins. The offline command below also compares 2614 lines with the Rust executable. Only the full command includes both Lean targets.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.ST` — Statistics Theory · `math.CA` — Classical Analysis and ODEs
- **[MSC2020](https://msc2020.org/)** Primary `60G15` · Secondary `60J65`, `60E05`, `42A38`, `06C05`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/brownian-neighbours>\
**Website** <https://vasja34.github.io/preprints/math-pure/brownian-neighbours/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Can Brownian Neighbours Fit the Crossing Pairs? — Scalar Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026brownianneighbours,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Can Brownian Neighbours Fit the Crossing Pairs? --- Scalar Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
