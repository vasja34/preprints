# [A Sharp Weight Test Determines Which Leaf Pairs Distinguish<br>All Binary Trees with Prescribed Leaf Depths](leaf-pairs.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

[Research PDF](leaf-pairs.pdf) · [Two Measurements, Three Trees](leaf-pairs-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## Where would you spend the second measurement?

A wire branches in two at every fork. Count one step per edge. The tags A, B and C are two steps from the root, D and E three. The wiring is hidden. You may ask for the length of the path between two tags, twice. Your first choice is AB. Decide now whether to add DE or AC. You need a plan that works for every allowed wiring.

![Two trees. A shares a parent with C in the first. B shares a parent with C in the second. The whole DE branch trades places with C.](visualizations/switch.svg)

Trace the paths. AB takes four steps both times. DE takes two both times. AC takes two in I and four in II. Buying DE leaves a tie. In fact D and E must be siblings. Clip that fork to one tip and four tips remain at depth two. Exactly one pair among AB, AC and BC must be siblings.

## What we found

A list of pair measurements can be checked before collecting any distances. Use the given depths to assign each leaf a share of the root. For each pair at the same depth, total the small enough shares missed by both. If the shares can fill two spaces beside the pair, we can draw two matching answers. If every total falls short, the list always works. A failed list can still settle a particular case.

## Try it on paper

| Siblings | AB and DE in edges | AB and AC in edges |
|---|---|---|
| AC | 4, 2 | 4, 2 |
| BC | 4, 2 | 4, 4 |
| AB | 2, 2 | 2, 4 |

Now cover the drawings. Divide the root into eight squares. A, B and C take two each, D and E one each. At anchors A and B, two spaces need four squares. When we measure AB and DE, the untested neighbours C, D and E supply 2 + 1 + 1 = 4. Equality is enough for a tie. Replacing DE by AC removes C. The totals at AB, AC, BC and DE are now 2, 2, 2 and 0 against thresholds 4, 4, 4 and 2. All four pass.

Try [six tags](leaf-pairs-companion.pdf#page=3) with depths 2, 2, 3, 3, 3, 3. Will measuring AB, CD and CE work? In the [lab](dashboard.html#bench), choose **Six tips**, inspect **Build two matching answers**, toggle AB off and AC on. The first total drops from four to three and the six deeper rows pass too. **Reset all** restores the opening case.

## Construction algorithm

1. [Derive the threshold](leaf-pairs.pdf#page=3). At depth $d$ the available space is $2^{-d}$. Sort eligible pieces largest first. Any positive gap is a multiple of the next piece, so each space fills exactly when there is enough mass.
2. [Construct the two trees](leaf-pairs.pdf#page=4). Use only the profile and the proposed list. Choose an order of names to break ties. In [Python](src/python/reference.py), `pools` computes totals, `pack` fills the two spaces and `witness` swaps their contents. The repeated sorts in this small control can resolve ties differently.
3. [Prove necessity](leaf-pairs.pdf#page=4). At the first differing fork, the two child partitions make a two-by-two table. Equal row and column weights force an even multiplicity of a smallest piece on the diagonal with the larger minimum. After oversized pieces are removed from the other diagonal, a positive multiple of the required total remains.

Run `python3 src/python/reference.py --example`. The first row ends in `[2, 3, 4], 4, 4` with zero-based names, then two trees are printed. The repaired list gives `witness None`. Compare the [worked examples](leaf-pairs.pdf#page=6). All these steps are finite.

## Why it matters

A designer who learns about a tie after measurement may be unable to order another reading. [Theorem 4.1](leaf-pairs.pdf#page=3) diagnoses a bad list while it can still be changed. [Theorem 8.1](leaf-pairs.pdf#page=5) gives the smallest possible disagreement for arbitrary nonnegative prices, including zero prices. Charging once or per level gives the same minimum. Ordinary edge distances double the absolute cost. Finding the cheapest successful list remains a separate problem.

## What splitting and observation contribute

The two halves at every fork have equal weight. This is what makes the missing measurements add up to two actual subtrees. Without powers of two a total need not split exactly. Three pieces of size two cannot fill two spaces of size three. The argument is independent of any arithmetic shtuka theorem. It uses the question shared across this series of which observations survive a split.

## What was known and what changes here

| Earlier result | Change in question | Scope |
|---|---|---|
| [Cardona et al. (2013), Theorem 1 and Proposition 3](https://arxiv.org/pdf/1301.4640) | Full cophenetic reconstruction and global minimum four including depths for binary trees on at least three leaves | We fix the named depths and identify all minimal supports. The five-leaf minimum here is six. |
| [Huber and Popescu (2013, v2), Theorem 7.1](https://arxiv.org/pdf/1208.5594) | Topological lassos for a given rooted tree with proper equidistant weights | Our known depths may differ. The unit-edge design can omit names entirely. |
| [Huber, Moulton and Steel (2016), Theorem 1 and Proposition 4](https://arxiv.org/pdf/1610.07254) | Minimum triplet covers for a given unrooted binary tree and shellability | We test any list before learning the rooted tree. |

These are comparisons in [Section 2](leaf-pairs.pdf#page=2). The proof is self-contained. Priority beyond the results examined remains unresolved.

## Technical abstract

A list of leaf pairs can be certified for tree reconstruction before a single distance is measured. This lets an observer repair a flawed design while the choice of measurements is still open. We consider rooted full binary trees with unit edges, unordered children and known depths for all named leaves. Give a leaf at depth $d$ weight $2^{-d}$. Consider every pair of leaves of the same weight $c$, whether queried or unqueried. Add the weights of all other leaves of weight at most $c$ that are queried against neither member. The list distinguishes every tree with those depths exactly when each sum is strictly less than $2c$. At equality or above we construct two indistinguishable trees. The proof identifies every inclusion-minimal set of entries on which two complete records can differ. Each such set admits changes of just one level. Consequently weighted Hamming and absolute differences of common-ancestor depths have the same minimum for all nonnegative costs. A failing list can still identify a particular tree.

**The main result is [Theorem 4.1 on page 3](leaf-pairs.pdf#page=3).** The three steps above explain why the bound is strict. Dropping the restriction on piece size gives a false failure for depths 1, 2, 3, 3 with no queries.

## Proof and computation

| Printed claim | Lean result | Independent check |
|---|---|---|
| Theorem 4.1, p. 3 | [Canopy.separating_iff](src/lean/Canopy/Core.lean) and [scan_correct](src/lean/Canopy.lean) | All 167,050 lists through six leaves for representative profiles. |
| Theorem 7.1, pp. 4–5 | [Canopy.minimal_iff](src/lean/Canopy.lean) and the unit witnesses | Compare all supports from 53,181 pairs of trees with the rectangles. |
| Theorem 8.1, p. 5 | [Canopy.minima](src/lean/Canopy/All.lean) | Compare two direct minima and the rectangle formula on eight price arrays per profile. |

See the [formal scope and hypotheses](src/lean/README.md). Lean proves the results in a recursive model of binary forks. The paper gives the interpretation as unordered trees. The time bounds, executable implementations and census are outside the Lean theorems. [Python](src/python/reference.py) pairs deepest nodes. [Rust](src/rust/src/lib.rs) splits at the root. Both check the same [37 rows](tests/fixtures/profiles.csv) using exact integers. These finite ranges give no statistical extrapolation.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally with a current browser. No server is needed. For the full checks extract the entire directory and follow the [requirements and instructions](tests/README.md).

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first checks examples, source inventory, Rust, Python and Chromium. It reports formal verification as skipped. The second also builds the Lean proofs, checks the allowed foundations and replays both roots in fresh kernels. Each run prints its directory and saves `formal-verification.txt` there. Match PASS to the named completed stage and log, FAIL to the diagnostic and exit code, and SKIP to its mode or prerequisite. A failure returns nonzero and preserves the partial report.

## Subject classification

- **Primary Subject** `math.CO` — Combinatorics
- **Secondary Subjects** `math.IT` — Information Theory
- **[MSC2020](https://msc2020.org/)** Primary `05C05` · Secondary `05C12`, `05C85`

## Citation and corrections

Moldavsky, Vadim (2027). *A Sharp Weight Test Determines Which Leaf Pairs Distinguish All Binary Trees with Prescribed Leaf Depths*. Splitting and Observation, research preprint, 1 January 2027. Codex GPT-6.3 Astra Max provided AI assistance. Please send corrections, including the page or a failing input, to [Vadim Moldavsky](mailto:vajsa34@gmail.com).

```bibtex
@misc{MoldavskyLeafPairs2027,
  doi = {10.5281/zenodo.25875556},
  author = {Moldavsky, Vadim},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  title = {A Sharp Weight Test Determines Which Leaf Pairs Distinguish All Binary Trees with Prescribed Leaf Depths},
  year = {2027},
  note = {Splitting and Observation, research preprint. AI assistance by Codex GPT-6.3 Astra Max}
}
```

Series addresses for the online edition upon deposit

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/leaf-pairs>\
**Website** <https://vasja34.github.io/preprints/math-SO/leaf-pairs/>\
**DOI** <https://doi.org/10.5281/zenodo.25875556>
