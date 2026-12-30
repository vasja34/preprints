# [Can One Subspace Attain the Best Coupling? —<br>Monotone Factorization in the Absolute Shtuka Ω′](common-factors.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Two uniform dials

Keep half the readings. Each dial still runs uniformly from zero to one. A reader of either dial should know which of three bins contains the other one. Try the bins from 0 to ½, from ½ to ¾ and from ¾ to 1. Could this give more agreement than keeping the best half of an ordinary independent square?

![The lower square has mass one half and independent readings. Two upper bins have mass one quarter each and uniform margins.](visualizations/drawing.svg)

The best ordinary selection with uniform margins gives covariance **12/192**. The graph construction on two sites guarantees **13/192**. At half mass a universal ceiling is **14/192**. Finer subdivisions approach it, yet no single measured subspace of the standard system attains it. [Try the dials](dashboard.html) or read the [short explanation](common-factors-companion.pdf).

## Work through a change

1. In sixteenths the two upper bins have widths 4 and 4. Their cubic charge is 128. The covariance loss from the ceiling is at most 128/24576, exactly 1/192 as a bound. A construction with at most 30 input columns suffices.
2. Slide the dividing line to 14/16. The widths become 6 and 2. The charge becomes 224 with the same column budget. The guarantee drops to 3136/49152. It still exceeds 1/16.
3. Delete the dividing line. The charge becomes 512 and the lower bound falls to 10/192. A guarantee below 12/192 cannot decide which method wins. Within a bin the graph may do better than the assumed worst coupling.
4. Restore the two equal bins. To exclude all unlisted shared thresholds, add a small independent component in each gap. This version uses up to 43 columns and a third site. At ⅝ the one-sided mismatch is at least 1/128. At ¾ it is zero.

## What the selection does

A selected subspace may contain a sum of two linked parts without containing either separately. The [two projections](common-factors.pdf#page=5) use the bit parity to build a legal link. [The algorithm](common-factors.pdf#page=5) turns the projection relations into a single matrix expression. The [alternative construction](common-factors.pdf#page=6) uses just the original sites and a rank limit for general closed null sets.

Make several copies of the whole expression and change only one last bit. On the large intersection that survives, the first dial must still agree with a common second dial. Follow the first moving dial. At each strip the upper endpoint alone consumes an extra error. This [one-sided charge](common-factors.pdf#page=9) bounds both the number of shared thresholds and the length on which the pair almost agrees.

## Evidence and scope

| Question | Where to check |
|---|---|
| Which shared lines are possible and what does width buy? | [Statements](common-factors.pdf#page=3), [common message](common-factors.pdf#page=10), [open cases](common-factors.pdf#page=13) |
| What does the kernel verify? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| Which calculations are independent? | [Direct cubes](src/python/reference.py), [interval integrals](src/rust/README.md) |
| How is the reading reconstructed? | [Lab sources](visualizations/README.md), [offline checks](tests/README.md) |

The classification and sharp asymptotic orders use the mathematical arguments in the paper. A comparison of grid bounds does not produce a measured basis, and a repeated column is charged on each occurrence.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` checks 32,767 subdivision certificates. The driver also compiles the independent Rust calculation of interval moments and compares the eight integer entries of every row.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.ST` — Statistics Theory · `math.IT` — Information Theory
- **[MSC2020](https://msc2020.org/)** Primary `60E05` · Secondary `62H20`, `06C05`, `94A17`, `68V20`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/common-factors>\
**Website** <https://vasja34.github.io/preprints/math-pure/common-factors/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Can One Subspace Attain the Best Coupling? — Monotone Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026commonfactors,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Can One Subspace Attain the Best Coupling? --- Monotone Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
