# [How the Absolute Shtuka Ω′ Hides<br>the Failure of Global Factorization from Local Tests](hidden-signs.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

One marked preparation in the Absolute Shtuka Ω′ gives a network of local probability laws. Every small group of laboratories can agree on all its reports. Every reported covariance fits the identity matrix. Even so, forcing one global probability law can change a link by almost 1/2 in total variation.

[Start with four laboratories](dashboard.html#vote) or [work the example on paper](hidden-signs-companion.pdf#page=1). Let the product at A be positive. Walking across three positive links forces B, C and D to be positive too. The last link asks for the opposite.

![Three solid positive links force equality, and the dashed negative link demands the opposite](visualizations/drawing.svg)

Choose one failed link uniformly and satisfy the other three. Every link fails one quarter of the time. A smaller worst failure is impossible. Change DA to positive and both errors disappear. With DA negative, the [colour table](hidden-signs.pdf#page=9) shows how to realize the original reports on one marked family with three rows. For the draw 2201, 0000, 0101 in order D A B C, the disagreement word of DA is 001. Every other link gets 101.

The [width theorem](hidden-signs.pdf#page=8) places the minimum on bipartite networks within one row. For a target price of 0.45, exactly eight rows are necessary and sufficient. [Change the price](dashboard.html#scale) to 0.49 and compare thirteen with fourteen. The count measures the rows of a specified preparation using three complementary choices and a common selector. The [larger construction](hidden-signs.pdf#page=10) improves strictly on the board at fixed width. The uniform leading coefficient of the best repair gap is still open.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](hidden-signs.pdf#page=4), [construction](hidden-signs.pdf#page=5), [limitations](hidden-signs.pdf#page=12) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` reports 4,312 finite records. The offline run adds a comparison with Rust. It does not sample the asymptotic sparse networks.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.CO` — Combinatorics · `math.OC` — Optimization and Control
- **[MSC2020](https://msc2020.org/)** Primary `60E05` · Secondary `05C50`, `05C80`, `51F99`, `90C27`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/hidden-signs>\
**Website** <https://vasja34.github.io/preprints/math-pure/hidden-signs/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *How the Absolute Shtuka Ω′ Hides the Failure of Global Factorization from Local Tests*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026hiddensigns,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {How the Absolute Shtuka {Ω′} Hides the Failure of Global Factorization from Local Tests},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
