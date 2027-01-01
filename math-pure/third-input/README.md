# [Pair Tests Identify Strict Rank-Three Action Rings<br>Modulo Four Yet Admit a Spurious Operator](third-input.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

[Research PDF](third-input.pdf) · [Seven Matches for a Matrix That Does Not Belong](third-input-companion.pdf) · [Offline lab](dashboard.html) · [Proof index](src/lean/results.csv) · [Test guide](tests/README.md)

## A repair that changes every column

Two cards, 110 and 011, both call for the answer 002. Read the cards as columns and work modulo four. Add 202 to every column of the proposed rule. Both answers stay the same because each card uses two columns. The third coordinate card exposes the change. Build this calculation with [five strips](third-input-companion.pdf#page=1).

![One permitted correction on all three columns. Each card selects two and gains zero modulo four.](visualizations/planes.svg)

## What the pair record determines

A binary table gives two children for every name. The associated abelian group has rank three and is free. The mark is the subgroup of weighted sums for weights conserved by splitting. Every allowed substitution commutes with splitting and has nonempty images. We take all such substitutions. The observer knows the full sets of paired outputs in one basis.

For a prime power mark the [first depths](third-input.pdf#page=3) are as follows.

| Prime | A matrix outside the ring passes every pair | Two different strict rings give the same pair record |
| --- | --- | --- |
| Odd | 2 | 2 |
| Two | 2 | 3 |

The entries are exponents of the mark. At four, 203,632 rings survive the necessary filters. Exactly 168 have larger two-input hulls. Every surviving hull identifies its ring. These counts concern embedded rings for the [six fixed forms](third-input.pdf#page=7). At eight two rings agree on every pair, even over the integers. The [integral orders](third-input.pdf#page=9) are nonisomorphic.

![The size obstruction at four and the two lists of equal size at eight.](visualizations/lists.svg)

## Try the argument

1. In the [lab](dashboard.html) set the mask to 111. Change the correction from 202 to zero. Both input answers still agree. Check whether the trial is permitted.
2. Select Corner and 010. Every correction fails. The [worksheet](third-input-companion.pdf#page=3) explains the parity check. Zero is the control.
3. Compare the two lists at eight on each plane. Then use three coordinate cards. Explore the [exact census](tests/fixtures/exhaustive.csv) and [the two methods](third-input.pdf#page=9).

## Proof and computation

The article proves the general construction and reductions. The exclusion at four requires the exhaustive comparison. [Rust](src/rust/README.md) enumerates the rings and generates the tables. Python independently checks the census and the projected actions. The [Lean modules](src/lean/README.md) prove the record identities and selected finite examples. Formal coverage is partial. The general first-depth theorem and the full search are outside the Lean scope. This is a local research candidate.

Run from this directory.

```bash
python3 -IB src/python/reference.py --example
python3 -IB src/python/independent.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first two commands need only Python 3.11 or later. A quick run skips formal replay. The full run adds two fresh kernel replays and audits. See the [requirements and offline instructions](tests/README.md).

## Subject classification

- **Primary Subject** `math.RA` — Rings and Algebras
- **Secondary Subjects** `math.CO` — Combinatorics
- **[MSC2020](https://msc2020.org/)** Primary `16S50` · Secondary `15A30`, `16H05`

## Citation and corrections
Moldavsky, Vadim (2027). *Pair Tests Identify Strict Rank-Three Action Rings Modulo Four Yet Admit a Spurious Operator*. Splitting and Observation, research preprint, 1 January 2027. Codex GPT-6.3 Astra Max provided AI assistance. Please send corrections, including the page or a failing input, to [Vadim Moldavsky](mailto:vajsa34@gmail.com).

```bibtex
@misc{MoldavskyThirdInput2027,
  doi = {10.5281/zenodo.25875591},
  author = {Moldavsky, Vadim},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  title = {Pair Tests Identify Strict Rank-Three Action Rings Modulo Four Yet Admit a Spurious Operator},
  year = {2027},
  note = {Splitting and Observation, research preprint. AI assistance by Codex GPT-6.3 Astra Max}
}
```

Series addresses for the online edition upon deposit

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/third-input>\
**Website** <https://vasja34.github.io/preprints/math-pure/third-input/>\
**DOI** <https://doi.org/10.5281/zenodo.25875591>
