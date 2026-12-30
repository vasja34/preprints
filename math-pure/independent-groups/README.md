# [What Can One Reference Cut Certify? —<br>Local Factorization in the Absolute Shtuka Ω′](independent-groups.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Who chose the fourth bit?

Toss three fair coins. Write 1 for heads and 0 for tails. Add a fourth digit, 1 exactly when there are an odd number of heads. Now hide a column. Do you still know all four answers?

![Eight input triples in order and their parity in the last column](visualizations/drawing.svg)

Every three columns show all eight triples once. Yet 0001 never occurs. The total number of ones must be even. Knowing three entries tells you the fourth. Try a different covered column in the [interactive table](dashboard.html#triple) or work through the [companion](independent-groups-companion.pdf#page=1).

The hard question is how much one extra observation can tell you about all the questions separately. In the [message experiment](dashboard.html#message), choose just 000. If the answer is yes, you know all the bits. This happens only one time in eight. Compare it with the message “the first coin was tails”. The two replies together now reveal one bit on average. The probability calculation applies to ordinary finite experiments.

In the Absolute Shtuka Ω′, a reference cut pays once for an entire group of questions, then pays for the part of each rare cut it missed. With an independent reference of size one quarter, one group costs 1. Splitting into overlapping triples costs 13/12. Can smarter groups do better? For long enough lists the paper finds the exact lowest certificate over all admissible lists and covers. On the actual join the certificate can be strictly wasteful. See the [information result](independent-groups.pdf#page=9) and [strict inequality](independent-groups.pdf#page=11).

## Can an ordinary union match the rank?

Choose 1024 cuts of rank 1/1024 with product laws on every seven. Any ordinary events with the same local laws have union probability at least 0.63212759. In the construction of [Section 6](independent-groups.pdf#page=5), a common reference puts the rank below 0.57. The proof on [page 12](independent-groups.pdf#page=12) uses inequalities alone. From the folder containing this file, run the following to compare the exact sixth Bonferroni sum with three numerical estimates of the certificate price.

```bash
python3 -IB - <<'PY'
from fractions import Fraction
from math import comb, sqrt
from runpy import run_path
n = 1024
bound = sum(Fraction((-1)**(j+1)*comb(n, j), n**j) for j in range(1, 7))
calculate = run_path('src/python/reference.py')['prices']
price = calculate(n, 1/sqrt(7))
print('Union lower bound', bound, float(bound))
print('Rank upper bound, three estimates', price)
PY
```

All three estimates are about 0.50845928. The exact join rank remains unknown.

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](independent-groups.pdf#page=3), [construction](independent-groups.pdf#page=5), [limitations](independent-groups.pdf#page=11) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` prints totals for 116 projected cells, 510 selections and 54 price comparisons. The full command also checks the Rust program's 626 integer records. Only the finite counts are exact. The three quadrature estimates must agree to absolute tolerance 1e-10 on the reference grid.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.IT` — Information Theory · `math.CO` — Combinatorics
- **[MSC2020](https://msc2020.org/)** Primary `60E15` · Secondary `94A17`, `05B15`, `51F99`, `60G15`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/independent-groups>\
**Website** <https://vasja34.github.io/preprints/math-pure/independent-groups/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *What Can One Reference Cut Certify? — Local Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026independentgroups,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {What Can One Reference Cut Certify? --- Local Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
