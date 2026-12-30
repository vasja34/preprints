# [Four Quantum Channels under Independent Repetition —<br>A Cyclic Shift Test on the Marked Tables of an Absolute Shtuka](four-quantum-channels.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can one tick change the odds?

Write the numbers 0 through 7 around a clock. Each number has its own setting of three switches worth 4, 2 and 1. For example, 5 is `101` because 4 + 1 = 5. Each switch draws once from its own bag of four equally likely tickets. One says flip and three say stay. Ask the device to start at 0 and land on 5. Then advance *both* numbers by one tick and try again, from 1 to 6. Each trip goes five places around the dial. Would you give them equal odds?

Predict the more likely trip. Write down the switches that must flip, then count the winning triples of tickets. One unequal pair will settle whether the rule treats a tick as a harmless change of names.

![The solid row needs flip, stay, flip and wins three triples. After the tick the dashed row needs three flips and wins just one.](visualizations/tickets.svg)

The middle switch decides it. The first trip, `000 → 101`, needs flip, stay, flip. It wins 1 × 3 × 1 = 3 of the 64 equally likely triples. The second, `001 → 110`, needs three flips. It wins once. Adding 1 to 5 carries into the middle switch. Adding 1 to 0 leaves it alone.

**Try to hide the difference.** Put two flip tickets in each bag and two stay tickets. Every trip now wins eight triples. Would you accept the device? A quantum channel also moves entries between different labels. Here a fixed pattern of flips acts on both indices of the same entry. Ask whether **one pattern** can take 2 to 0 and 3 to 1 simultaneously. Write 1 for a flip, 0 for a stay.

| Test | First trip | Second trip | Required patterns | Chance |
|---|---|---|---|---|
| Before | 010 → 000 | 011 → 001 | 010 and 010 | 1/8 |
| After | 011 → 001 | 100 → 010 | 010 and 110 | 0 |

The first switch now has two incompatible jobs. This rejects the fair flip even though every ordinary trip passed. Try 1 → 2 and 4 → 7 without looking at the [two-trip calculator](dashboard.html#pairs). An equal pair settles only that comparison.

[Research paper](four-quantum-channels.pdf) · [Illustrated companion](four-quantum-channels-companion.pdf) · [Offline Reader Lab](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduction guide](tests/README.md)

## What we found

Repeat a quantum channel independently in one fixed basis. On three bits or two digits of any larger alphabet, advance every word by one with wraparound. If every matrix entry is unchanged under this simultaneous renaming, the channel respects every renaming at every positive number of copies. Exactly four channels do this. They keep everything, erase coherences, prepare the maximally mixed state, or prepare the pure uniform superposition. The last two look identical if you see only output probabilities.

## Why does one shift suffice?

**[Theorem 4.2](four-quantum-channels.pdf#page=4)** applies to completely positive trace-preserving complex-linear maps. A single permutation test compares many entries. The basis, its order and independent copies of one map are supplied.

1. [Isolate an exchange](four-quantum-channels.pdf#page=9). Reordering digit positions costs nothing in a product of identical factors. On bits combine this with the carry to swap 000 and 001 alone. On a square obtain row and column moves. They match all configurations of up to four words, even when they generate only even permutations.
2. [Repeat a column](four-quantum-channels.pdf#page=11). Replacing a duplicate column x by zeros preserves equalities of rows. After cancelling a nonzero factor the product law gives T(x)² = T(x)T(0000). Every entry is zero or one common weight. Trace preservation and complete positivity leave four possible supports. Ordinary positivity would also allow [transposition](four-quantum-channels.pdf#page=12).
3. [Check the boundary](four-quantum-channels.pdf#page=12). With two bits the fair flip passes even all 24 permutations. With one copy in a larger alphabet, half identity and half dephasing also passes. [Sharing one coin](dashboard.html#independence) across a word gives a different family that respects every renaming. It violates independent multiplication.

A consequence for [continuous families](four-quantum-channels.pdf#page=15) is that a path of channels joining two distinct survivors must violate the test somewhere by an explicit positive amount. The [bound](dashboard.html#limits) uses maximum entry error and assumes exact independent composition.

## What does the absolute shtuka contribute?

Use the same numerical witness Ω′ for all comparisons. An ordered block of its marked coordinates names the words. Each permutation has a supported lift. On this block, ask whether the word is u and whether it is v. Keep both answers as a single partition. Passing to the filtration, realizing at one prime and reducing preserves the numerical rank. For eight words the class sizes are 1 + 7 or 1 + 1 + 6. The split strictly increases entropy and therefore increases the rank at every positive threshold. Separate singleton ranks would erase this distinction.

[The derivation](four-quantum-channels.pdf#page=5) and [Theorem 5.9](four-quantum-channels.pdf#page=7) give an equivalent criterion. At the tested level, products supplied by the device must agree whenever the same four rank readings agree. Ranks describe the labels. They cannot predict the device. The complex algebra, ordered basis and product law are choices of the experiment. The matrix argument can be used independently.

## Construction algorithm

Read the [complete procedure](four-quantum-channels.pdf#page=8) and [worked examples](four-quantum-channels.pdf#page=17). In address abij, the output position is (a,b) and the input is the matrix unit at (i,j).

| Goal | What to do | Check a different input |
|---|---|---|
| Compare the full table | Multiply one coefficient per digit. Compare with all four names advanced. Keep a failing tuple or complete the scan. | [Duplicate a column and scan](dashboard.html#columns). Compare the half-sum with the fair flip. |
| Name a promised member | Read 0000. On 1, ask 0101. On 1/d, ask 0100. | [Try the trap](dashboard.html#identify). Without the promise the fair flip can imitate mixed. |
| Decide membership | Cover each reversal pair off the output diagonal. For each unordered input pair cover all but at most one output diagonal, up to conjugation. | [Choose addresses](dashboard.html#addresses). Fourteen can miss a group. Seven well-chosen reads suffice for bits. |
| Use joint ranks | At size m ≥ 3 calibrate on one repeated name. Read ai, bj, ij, ab. Set A, B, C, D to 1 for the lower reading and 0 otherwise. | [Change one name](dashboard.html#ranks). The four values are AB, ABC, CD/m, C/m. Group equal flags to test an unknown table. |

An early rejection in the membership procedure suffices for a Boolean answer. To recover a shift witness without more queries, finish and retain the selected entries, reconstruct, then scan. The optimum worst-case verification count (d⁴ − d)/2 concerns exact complex entries. The two-query identification minimum assumes membership. The four-pair minimum concerns fixed subsets of six specific joint questions. These costs answer different questions. None counts laboratory shots.

## What was known and what changes here

| Earlier result | Role in the argument |
|---|---|
| [ULAM.AI, §§3–5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=8), [Moldavsky and Codex, Thm. 1.1](https://github.com/vasja34/preprints/blob/dd2d3d87cd04c056c924a025050191f1856f12f0/math-pure/absolute-shtuka/absolute-shtuka.pdf), [Thm. 10.4](https://github.com/vasja34/preprints/blob/dd2d3d87cd04c056c924a025050191f1856f12f0/math-pure/symplectic-tomography/symplectic-tomography.pdf) | The supported action and numerical model are prior inputs. Ω₀ and Ω′ name the same constructed witness here. We use joint questions to obtain a four-pair criterion for repeated channels. |
| [Choi, Thms. 1–2](https://doi.org/10.1016/0024-3795%2875%2990075-0) and [Maron et al., Thm. 1](https://arxiv.org/abs/1812.09902v2) | Complete positivity and the fixed-size permutation orbit description are established. The repeated product and prescribed successor select the four maps. |
| [Amano et al., §2.2](https://www.mdpi.com/1999-4893/5/1/18) and [Jordan's theorem in mathlib](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/GroupTheory/GroupAction/Jordan.lean#L407-L414) | The three-corner move and primitive-group implication are prior results. The carry generates the needed moves. |
| [Carmeli et al., §4.1](https://arxiv.org/abs/1611.04388v2) and [Gutoski and Johnston, §3](https://arxiv.org/abs/1309.0840v3) | Perturbations and fixed marginals motivate the lower bound. Here one can locate a missed set of at most four entries and preserve the full adaptive transcript. |

See [related work](four-quantum-channels.pdf#page=2) for comparisons including covariant channels. The result concerns the specified order of words. Which other cycles suffice remains open here. No claim of historical priority is needed.

## Technical abstract

In each dimension d ≥ 2, exactly four quantum channels pass a single cyclic covariance test on independent copies. Order words of length k as base-d integers. We ask when the kth tensor power of a channel on complex d by d matrices commutes with conjugation by the successor modulo d^k. Three copies for d = 2 and two for d ≥ 3 force identity, basis dephasing or replacement by the maximally mixed state or the pure uniform superposition. These copy counts are sharp. Each survivor respects every word permutation at every positive level.

On the marked tables of one numerical absolute shtuka, we obtain an equivalent criterion using ranks at any one prime and any positive threshold. A joint question tests the outcome against two word labels. Its rank detects whether they coincide. Four fixed pairs of indices suffice to evaluate all four coefficient formulas after calibration, and no three suffice. The complex matrix model and independent composition are additional data. We give an entrywise stability bound. With exact access to individual base coefficients, deterministic membership requires exactly (d^4 − d)/2 queries in the worst case. Identification under the promise of membership needs only two adaptive queries.

## Proof and computation

| Printed result | Lean source | Independent check |
|---|---|---|
| [One shift](four-quantum-channels.pdf#page=4) | [Classification](src/lean/FourChannels/Classification.lean), `matrix_test` and `cyclic_iff_four` | Compare direct shifts with coincidence patterns for d = 2, 3, 4. |
| [One prime](four-quantum-channels.pdf#page=7) | [RankTest](src/lean/FourChannels/RankTest.lean), [Cells](src/lean/FourChannels/Cells.lean) | Compare class sizes with all 64 pair subsets at m = 2, 3, 8, 9. |
| [Which queries suffice](four-quantum-channels.pdf#page=17) | [Decision](src/lean/FourChannels/Decision.lean), [Coverage](src/lean/FourChannels/Coverage.lean) | Enumerate 65,536 binary address sets and check seven alternative channels. |

The [Lean guide](src/lean/README.md) separates the two roots, assumptions, [original distribution](https://math.mit.edu/~drew/alpoge-anon-claude/), [licence](src/lean/Foundations/LICENSE) and [notices](src/lean/Foundations/NOTICE). Finite checks exercise the argument. The proofs establish the general statements. Real ranks are given by an analytic law. Only rounded illustrations use floating point.

## Reproduce the results

Extract the entire folder first. Open [dashboard.html](dashboard.html) directly in a browser. Some PDF viewers block links to neighbouring files. Open those files from the folder in that case. For the finite comparison, run in this directory with Python and Cargo installed.

```bash
python3 -IB src/python/reference.py
```

This builds the [locked Rust control](src/rust/README.md) offline and compares 42 records with an independent Python implementation. Expect 7 candidates for each full shift test before imposing positivity, 4 channels, and 5 channels on the binary square. The binary coverage total is 10,935, including 256 minimum sets.

For the whole check, install the [prerequisites](tests/README.md) and run the following command.

```bash
bash src/verify_results.sh
```

The driver prints the run directory and saves `formal-verification.txt` beside `stages.tsv`. Each PASS names completed evidence. FAIL identifies the error and log, preserves partial results and returns a nonzero exit. SKIP gives a mode or missing prerequisite. A successful `--quick` run ends with `FORMAL VERIFICATION SKIPPED (--quick)`. Full and `--lean` runs require fresh kernel replay of both roots and checked axiom dependencies limited to propositional extensionality, choice and quotient soundness. The report checks the formal development. Human comparison of theorem meanings with the manuscript remains essential.

## Subject classification

- **Primary Subject** `quant-ph` — Quantum Physics
- **Secondary Subjects** `math.GR` — Group Theory · `cs.CC` — Computational Complexity
- **[MSC2020](https://msc2020.org/)** Primary `81P47` · Secondary `20B15`, `15B48`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-physics/four-quantum-channels>\
**Website** <https://vasja34.github.io/preprints/math-physics/four-quantum-channels/>

```bibtex
@unpublished{MoldavskyCodexFourChannels,
  title = {Four Quantum Channels under Independent Repetition --- A Cyclic Shift Test on the Marked Tables of an Absolute Shtuka},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  year = {2026},
  note = {Research preprint, 27 December. Codex provided AI assistance.}
}
```

Codex provided AI assistance. Send corrections with a page or declaration name to [Vadim Moldavsky](mailto:vajsa34@gmail.com), [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785).
