# [Beyond Fixed Marks: Cantor Carrier Obstructions,<br>Depth Limits, and One-Prime Reductions (Part II)](beyond-fixed-marks.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can you spot an exact half without asking for a percentage?

I have a piece of unknown size. You can ask me to combine fresh copies of it, keeping either the overlap or everything covered. Give me instructions for an infinite list of such constructions. Keep everything covered so far at each step. I answer **yes** if the fraction still empty gets smaller than every positive number. Otherwise I answer **no**. Could two replies tell you whether my piece fills exactly half the space?

First see how a *fresh* copy works. For practice I will tell you the size is a half. Shade the left column of a square divided into four cells. Lay a second domino on two cells sharing an edge. The rule says that the overlap must be the product of the two sizes. **Predict how much stays empty.** Can you simply use the same column twice?

![On the left two dominoes share the whole left column, leaving half empty. On the right a row shares just one cell with that column, leaving a quarter empty. Solid and dashed edges distinguish the two pieces.](visualizations/halves.svg)

One half times one half is one quarter. The overlap must be **one cell**. Repeating the column counts two cells twice, and putting the domino on the right shares none. A row works. The gap is one quarter.

Now take four fresh pieces. Group them into two pairs and keep **only the overlap** in each pair. Join those two small blocks. Each misses three quarters, so together they miss 3/4 × 3/4 = **9/16**. You spent twice as many pieces and covered less.

Start at round *k* = 1. In each round make 2 raised to the power *k²* blocks on each list. Every block must be fresh against the entire part built so far. For list W put *k²* fresh pieces in each block. For S put *k² + k*. In each block keep only the intersection of all its pieces. At a half, the sum of the block sizes grows by **one** every round for W. For S it grows by **1/2, 1/4, 1/8, …**. That second sum tends to one. Could S still cover?

- **S always leaves at least 1/16 empty.** Its first round leaves 9/16. Even if all later blocks fell on unused space, they could fill at most 1/4 + 1/8 + … = 1/2.
- **W at least halves the gap every round.** A round with *m* blocks has size 1/*m* per block. Each one removes that fraction of the gap still there. Suppose more than half the starting gap survived. Each block would have removed more than 1/(2*m*) of the starting gap. Together they would have removed more than half, a contradiction.

So at a half you get **yes, no**. Below a half both say no. Above a half, for example at two thirds, both say yes. The general proof needs a further step. When each block has positive width and the piece is smaller than the whole, the gap tends to zero exactly when the sum of the fresh block sizes grows without bound. Try [the hidden pieces](dashboard.html#cut) with just the two replies.

## What we found

In an arithmetic Gaussian geometry we can prescribe how a cover answers at equality before choosing the geometry or the prime. A whole family of these answers determines the comparison of the named rational subspaces, even across primes. At a common prime a different kind of measurement recovers directed lengths. We show exactly what a fixed height limit hides and construct a piece that no single change of scale brings within reach of an exact presentation. Matching measurements can still leave the number of points undecided.

[Research paper](beyond-fixed-marks.pdf) · [Illustrated companion](beyond-fixed-marks-companion.pdf) · [Offline Reader Lab](dashboard.html) · [Proof index](src/lean/results.csv) · [Run the checks](tests/README.md)

## Try it on paper

The first piece in the theorem is a finite expression in named subspaces. Its size is its rank. The arithmetic half in [Example 1.2](beyond-fixed-marks.pdf#page=2) comes from the middle cut of a symmetric Gaussian distribution. Predict the next block counts before looking at the table. A block of width *n* has size *rⁿ*. A fresh block multiplies the remaining gap by *1 − rⁿ*.

| Size and target | List | Widths in rounds 1 and 2 | Blocks in rounds 1 and 2 | Gap after round 1 | Pieces used through round 2 |
|---|---|---|---|---|---|
| 1/2 and 1/2 | W | 1, 4 | 2, 16 | 1/4 | 2 + 16 × 4 = 66 |
| 1/2 and 1/2 | S | 2, 6 | 2, 16 | 9/16 | 4 + 16 × 6 = 100 |
| 2/3 and 1/2 | W | 1, 4 | 2, 16 | 1/9 | 66 |
| 2/3 and 1/2 | S | 2, 6 | 2, 16 | 25/81 | 100 |

The lists depend on the target. They stay put when the hidden size changes. Try [one third](beyond-fixed-marks-companion.pdf#page=5), then make a fresh example in the [Lab](dashboard.html#cut). Use **Changed example** to load inputs. **Reset** starts that experiment again.

## Construction algorithm

[Derivation](beyond-fixed-marks.pdf#page=6) · [Construction Algorithm](beyond-fixed-marks.pdf#page=15) · [Cost and precision](beyond-fixed-marks.pdf#page=17)

1. Choose a finite unary expression, its letter support, a target *c* strictly between zero and one, and a convention for ties. In round *k* round (1/*c*) raised to *k²* **up** to get the block count. Choose fresh letters for the whole next block, away from everything used so far. The [schedule](src/lean/BeyondFixedMarks/Cuts.lean) needs no rank. [`stage`](src/python/observe.py) computes its finite parameters for rational inputs.
2. Join the rational prefix **before** reducing at the chosen prime. A query concerns the increasing limit. For either convention ask about every unary expression and rational interior target. If every yes on the first side transfers, complementary ranks of fixed total force agreement. Identify names at distance zero and extend to the completed rational sorts.
3. For a directed length at one common prime, take a different input. Ask for the costs of two pieces against the same shifted integral images with a shared floor. Subtract the second cost from the first, stopping at zero, and take the supremum over tests and depths. The target must be approximable by integral words at every depth. The [short ruler](dashboard.html#ruler) shows why a single zero is inconclusive.

```bash
python3 -IB src/python/observe.py cut 1/2 1/2 2
```

Read the two first gaps and the cumulative counts above. The last line reads `Series criterion with given rank | at least True | strict False`. The checker is given the rank. The observer receives one bit per entire list. The proof uses limits, and its selection of close tests from exact real costs can be noncomputable.

## Why it matters

An observer who can test only up to a ceiling learns a trimmed piece and the **total** cost above the ceiling. Which columns hold that excess may remain hidden. Try X = (1, 1), Y = (2, 0), paying half per exposed cell. At height one every test costs at least as much from Y as from X. Is the cost from X to Y really zero?

Deduct the half that Y pays even against the biggest test. At test (1, 0) the readings become 1/2 and 0. Now the difference gives the missing half. Under the paper's approximation hypotheses this correction recovers both lengths whenever either piece fits. Raising the ceiling to two is necessary only for the *uncorrected* difference in this example. [Try both heights](dashboard.html#ceiling) or [draw the stacks](beyond-fixed-marks-companion.pdf#page=7).

## What the shtuka contributes

The fresh-copy calculation uses the rank product law on disjoint letter supports and the modular rank identity. The output coordinate stays the same. Reusing the first name can leave half the space uncovered forever. The passage to one prime uses preservation of rank under reduction of each **rational sum**. The local recovery instead uses specialization, the one-layer image identity, and division undone inside the unit. A rational comparison alone supplies no free identification of all local costs.

## What was known and what changes here

The comparison is with *Can Yes-or-No Questions Recover an Arithmetic Geometry?* by the same authors, 21 December 2026, 35 pages. The [earlier statements, assumptions and included proofs](src/lean/Predecessor.md) also document the two criteria from its accompanying note *Four comparison problems*.

| Earlier result | What this paper establishes |
|---|---|
| Proposition 10.2, p. 19, all unary lists. The note also uses selected windows. | [A uniform window construction](beyond-fixed-marks.pdf#page=7) and [two explicit schedules](beyond-fixed-marks.pdf#page=2) with [opposite answers at the endpoint](beyond-fixed-marks.pdf#page=8). Either family suffices. |
| Theorem 8.5 and Corollary 8.6, pp. 15–16, integral approximation and failure of unscaled presentation outside the unit | [Variable offsets](beyond-fixed-marks.pdf#page=11), [classification at a fixed ceiling](beyond-fixed-marks.pdf#page=12) and [separation after every real shift](beyond-fixed-marks.pdf#page=14). Exact presentation for every approximable target already inside the unit is [open here](beyond-fixed-marks.pdf#page=23). |
| Theorem 9.3, p. 17, one labelled quotient | [The quotient observer](beyond-fixed-marks.pdf#page=5) keeps the level fixed. Passing to all levels or all primes requires the stated extra data. |
| Theorem 11.10, Example 11.11 and Corollary 11.12, pp. 26–27, arbitrary depth profiles and finite menus | [Arbitrary menus](beyond-fixed-marks.pdf#page=19) and [adaptive stopping](beyond-fixed-marks.pdf#page=20). In this family precisely unbounded valuations detect all finite depths. An observer forced to stop even on an uncapped answer path cannot do it. |
| Theorem 11.13, p. 27, covered systems with different point counts. Its proof library already excludes a universal host. | [The local obstruction](beyond-fixed-marks.pdf#page=21) is recalled and compared with [the residue argument](beyond-fixed-marks.pdf#page=24). The forbidden maps go in different directions. |

## Technical abstract

Can two yes-or-no questions tell whether a hidden size is exactly half? Two tests of countable coverage at one prime suffice even when every finite stage leaves a gap. These tests compare marked rational systems across primes. Given a finite unary expression and an interior threshold, we specify two lists before choosing an arithmetic Gaussian geometry or a prime. We intersect fresh copies in blocks, then reduce rational prefix sums. A series criterion gives opposite answers at equality. For either list, one-way transfer over all unary expressions and rational interior thresholds forces a unique strict rational comparison. At a common prime, costs against variably shifted integral images with a floor recover directed lengths to targets approximable by integral words at every depth. At fixed depth and ceiling they reveal precisely the clipped mark and its excess. A unary lattice of height $\log 2$ has integral approximants with error at most $2^{-N}$ at step $N$. No thickening admits a literal presentation after any real rescaling. On a family with identical marked measurements we classify scalar menus detecting all finite depths. Cantor's obstruction to recovering points persists.

## Proof and computation

The main statement is [Theorem 1.1 on page 2](beyond-fixed-marks.pdf#page=2). [Move each copy](beyond-fixed-marks.pdf#page=6), [bound the remaining gap](beyond-fixed-marks.pdf#page=7), then [use the complementary ranks](beyond-fixed-marks.pdf#page=9). The argument assumes two existing geometries in the stated language. The precursor results used for comparison, normalization, completion, balance and the model families are [listed with their exact locations](src/lean/Predecessor.md).

The names below are relative to `BeyondFixedMarks` unless otherwise indicated. The [complete index](src/lean/results.csv) lists source lines and print addresses. The [proof guide](src/lean/README.md) explains the two roots and the hypotheses.

| Claim | Source | Independent finite check or boundary |
|---|---|---|
| [Schedules](beyond-fixed-marks.pdf#page=7) | [`series` and `exact_cut`](src/lean/BeyondFixedMarks/Covers.lean) | Count all losing assignments in a finite grid. At full rank a single active block covers. |
| [Two half-sized pieces](beyond-fixed-marks.pdf#page=2) | [`Exercises.weak_half` and `Exercises.strict_half`](src/lean/BeyondFixedMarks/Exercises.lean) | After *N* ≥ 1 rounds W misses at most 2⁻ᴺ and S misses at least 1/16 + 2⁻ᴺ. |
| [Fixed ceiling](beyond-fixed-marks.pdf#page=13) | [`Local.bounds` and `Local.selection`](src/lean/BeyondFixedMarks/Adjusted.lean) | Compare actual subgroups to clipped integer columns. Beyond the finite example a score may need infinitely many tests. |
| [Positive loss at every scale](beyond-fixed-marks.pdf#page=14) | [`Escape.separation`](src/lean/BeyondFixedMarks/Escape.lean), [`Escape.tail_cost`](src/lean/BeyondFixedMarks/Tail.lean) | On 24 columns the first three nested patches cost 16 cells. Disjoint patches cost 21. Only nesting on the chosen path yields this proof of the log 2 limit. |
| [Depth](beyond-fixed-marks.pdf#page=20) | [`Menus.complete_iff` and `Menus.cannot_identify`](src/lean/BeyondFixedMarks/Menus.lean) | Count preimages of zero and distinct outputs separately. Finite runs cannot exclude every adaptive strategy. |
| [Underlying points](beyond-fixed-marks.pdf#page=21) | [`CoveredGeometry.Copies.no_carrier`](src/lean/UnaryHeights/Rebuilding/Cantor.lean) | [Change the diagonal](dashboard.html#points). The full argument needs the power set and finite support. |

At the prime 3, announce 2 and 9. Depths three and four answer alike at 27. The first power that separates them is 81. Announce 81 **before** choosing the groups and the first separating power becomes 729. Check the [two timings](dashboard.html#menu) and the [two kinds of groups](beyond-fixed-marks-companion.pdf#page=10).

```bash
python3 -IB src/python/observe.py menu 3 2 9 81
CARGO_TARGET_DIR="$(mktemp -d)" cargo run --manifest-path src/rust/Cargo.toml --release --locked --offline -- menu 3 2 9 81
```

The Python heading gives cap 4 and depths 5 and 6. The final Rust row is `3,4,729,243,243,729,729`. Each pair gives the kernel size and image index before taking base-three exponents. The rebuilt groups in this family have zero exponents.

## Reproduce the results

Extract the directory intact. Open [dashboard.html](dashboard.html) directly, even without a network. [Lab instructions](visualizations/README.md) describe its fixed exercises, free inputs, print route and limits.

Use Bash on Linux, Python with the [pinned test packages](tests/requirements.txt), Chromium, Rust with Cargo and the [pinned Lean project](src/lean/lakefile.toml). See the [test guide](tests/README.md) for setup, ranges and error diagnostics. From this directory run the first command for a quick check or the second for the full check.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The quick route checks the proof sources, [Rust controls](src/rust/README.md), [Python comparison](src/python/reference.py), page bundle and reader tests. The exact comparison covers **189,970 rows in 16 tables**. Its tolerance is zero. The quick route omits compilation and replay of Lean proofs and must finish with `FORMAL VERIFICATION SKIPPED (--quick)`.

The full route adds a clean Lean build, rejection controls, two dependency audits, a separate axiom report for every indexed declaration and two fresh kernel replays. Use `--lean` for just the formal route. Add `--offline` to require local prerequisites and the pinned dependency cache. Only the full and formal routes can report `FORMAL VERIFICATION PASSED`. The allowed foundations are propositional extensionality, classical choice and quotient soundness. Independent mathematical review checks what the statements mean.

The driver prints and saves the formal report beside `stages.tsv` in a unique directory below `$XDG_CACHE_HOME/absolute-shtuka/beyond-fixed-marks/runs/`, using `$HOME/.cache` by default. Follow each PASS to the recorded operation and evidence. FAIL points to the diagnostic and log. SKIP names the mode or missing prerequisite. A failed run exits nonzero and retains its partial `formal-verification.txt`.

## References and source credits

- Vadim Moldavsky and Codex GPT-6.3 Astra Max, *Can Yes-or-No Questions Recover an Arithmetic Geometry? One-sided unary height tests and reconstruction of covered arithmetic systems*, 21 December 2026. See the [local comparison](src/lean/Predecessor.md) and the [proof library](src/lean/UnaryHeights.lean).
- Levent Alpöge, Anonymous and Claude, [Lean proofs, readable edition](https://math.mit.edu/~drew/alpoge-anon-claude/), edited by Andrew V. Sutherland. [Source correspondences](src/lean/Foundations/upstream.tsv) · [Notice](src/lean/Foundations/NOTICE) · [Apache License 2.0](src/lean/Foundations/LICENSE).
- ULAM.AI, [Shtukas over Spec ℤ](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf), Definitions 5.1–5.3, pp. 12–14. The systems are inputs to the comparison.
- Ryan O’Donnell, notes by Karl Wimmer, [Influences, Coalitions, and the Tribes Function](https://www.cs.cmu.edu/~odonnell/boolean-analysis/lecture14.pdf), Definition 4.1. Compare the finite block calculation.
- Rick Durrett, [Probability: Theory and Examples](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), Theorem 2.3.7. Our question concerns fullness of one join.
- F. William Lawvere, [Metric spaces, generalized logic, and closed categories](https://www.math.buffalo.edu/~sww/0papers/lawveres-metric-space-paper.pdf), p. 155. The restriction to arithmetic test destinations needs a separate approximation proof.

## Subject classification

- **Primary Subject** `math.RA` — Rings and Algebras
- **Secondary Subjects** `math.AG` — Algebraic Geometry · `math.GN` — General Topology
- **[MSC2020](https://msc2020.org/)** Primary `06C05` · Secondary `11G99`, `68V20`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/beyond-fixed-marks>\
**Website** <https://vasja34.github.io/preprints/math-pure/beyond-fixed-marks/>

Vadim Moldavsky and Codex GPT-6.3 Astra Max. *Beyond Fixed Marks: Cantor Carrier Obstructions, Depth Limits, and One-Prime Reductions (Part II).* Research preprint, 21 December 2026. Includes the illustrated companion *Can Two Questions Catch an Exact Tie?*

```bibtex
@misc{MoldavskyBeyondFixedMarks2026,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Beyond Fixed Marks: Cantor Carrier Obstructions, Depth Limits, and One-Prime Reductions (Part II)},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 21 December 2026. Codex provided AI assistance}
}
```

Codex provided AI assistance with research, writing, formalization and computation. Send corrections with a page, declaration or minimal example to [Vadim Moldavsky](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785).
