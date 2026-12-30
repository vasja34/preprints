# [Splitting and Observation:<br>Two Witnesses Together Can Rule Out Both Rivals](two-witnesses.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can one workshop do both jobs?

Write two signed numbers on a card. Three workshops will show you every card they could return after one stamp. Their lists agree for every input. They keep the stamps hidden. Would you bet that they can also meet the same requests about using a stamp twice?

Ask for a stamp that takes every card to three reversed copies after two uses. Then ask for one that gives 81 reversed copies. Before looking at the picture, predict whether meeting each request somewhere among the two rivals means one rival can meet both.

![Left can give minus 81, Right can give minus 3. Only the source in the middle can guarantee both, with separate stamps.](visualizations/stamps.svg)

Try (1, 0). Stamp U sends (r, t) to (−3t, r), so its path is (1, 0) → (0, 1) → (−3, 0). Stamp V sends (r, t) to (−9t, 9r), giving (1, 0) → (0, 9) → (−81, 0). Try (2, −1) instead. The final cards are (−6, 3) and (−162, 81). A workshop gets two choices, one for each guarantee.

Could a cleverer demand on *one* stamp rule out both rivals? A rival can change all the labels on the cards. Even a stamp whose entries fit neither rival can acquire an exact match. In the [relabelling experiment](dashboard.html#move), the numbers −162 and 216 are both multiples of 27. Set the lower left entry z to 3 while keeping q = 1. The upper right entry y becomes zero and the other rival takes the stamp unchanged. Extending this argument to every possible request takes a proof that every allowed comparison survives the change.

**[Research paper](two-witnesses.pdf) · [Illustrated Companion](two-witnesses-companion.pdf) · [Reader Lab](dashboard.html) · [Proof index](src/lean/results.csv)**

## What we found

Every successful test of one stamp at the source succeeds in some rival. The rival can depend on the stamp. Two independent choices in one workshop separate the source from both. We classify exactly which sets of workshops can pass one test on two ladders of rules. At height three there are four such sets using only scale, eight using one choice and ten using two. Longer single-stamp tests cannot close this gap.

## Try it on paper

Here we ask existential questions. We want some stamp that works. A workshop checks a stamp with rows [x, y] and [z, w] using the difference x − w and a second sum. Each must be a multiple of its block.

| Workshop | Second sum | Block | For [0, 6] [1, 0] | For [0, 0] [3, 0] |
|---|---|---:|---|---|
| Source | y + 3z | 9 | 9 passes | 9 passes |
| Left | y + 6z | 9 | 12 fails | 18 passes |
| Right | y + 3z | 27 | 9 fails | 9 fails |

For the first stamp, rename the cards by the table P with rows [7, 3] and [2, 1]. Its determinant is 7 − 6 = 1. Undo P, stamp, then redo P. The new rows are [−81, 285] and [−23, 81]. Check −81 − 81 = −162 and 285 − 69 = 216. Right takes it. The [worked multiplication](two-witnesses-companion.pdf#page=4) covers the inverse too. This trick preserves claims made only by adding, reversing, composing and comparing actions. Naming a specific card could betray the relabelling.

## Construction algorithm

For the strict record take a prime leaving remainder 3 on division by 4. Supply the height, that prime and the last passing rung on each ladder. The [derivation](two-witnesses.pdf#page=8) uses two cuts. Stop both ladders at the longer length. Keep the longer side and cut the shorter one. Intersect the two sets in the [Construction Algorithm](two-witnesses.pdf#page=8). No hidden action is an input. Reject a request that skips a rung and resumes higher up.

At prime 3 and height 4, try cutoffs (2, 3) in the [grid](dashboard.html#grid). A magnitude of 54 gives (2, 4) and 729 gives (3, 3). Drop the height to three and 54 works alone. Reset restores (2, 1) at height three. The [example at 27](two-witnesses.pdf#page=11) and the [finite data](src/data/comparisons.csv) show how a two-action law changes a transfer verdict.

## Why it matters

Anyone inferring laws from separate possibilities must decide whether the same world supplies both answers. This example rules out a shortcut even when every individual action, including all equations and inequations about it, has a match. The [four transfer directions](two-witnesses.pdf#page=4) specify when a class of worlds can replace another one. Neither the charge for obtaining an answer nor alternating quantifiers are covered.

## What the shtuka contributes

The three trades already give signed runs and instructions. We supply two argument places and a mark. Joining and substitution give the table operations. A [commutator test](two-witnesses.pdf#page=4) singles out the earlier scalar arithmetic without naming the unit. Exact commuting substitutions constrain which action rings can occur. Dropping that condition admits [orders of odd prime-power exponent in the index](two-witnesses.pdf#page=7) with the same lists.

## What was known and what changes here

| Earlier result | Role in this paper |
|---|---|
| [Foundations](https://doi.org/10.5281/zenodo.25772448), Sections 3–5 and [Arithmetic Laws](https://doi.org/10.5281/zenodo.25794293), Theorem 7.2 | Signed instructions are assumed. The cyclic quotient gives context for the two supplied places. |
| [A Quarter Turn](https://doi.org/10.5281/zenodo.25804788), Theorems 3.1, 5.1, 7.1 and Section 11.2 | The strict range is an input. The four orders at six and their verdicts are inherited. Here four explicit trees with 32 types each test [what reduction loses](two-witnesses.pdf#page=11). |
| *One Finite Sentence Can Rule Out Infinitely Many Arithmetics*, Theorems 5.1, 7.1, 9.1 and 13.1 | Scalar transfer is imported for the interpretation. The present sharp gap uses two rivals and classifies all profiles. |
| [El Maazouz, Nebe and Stanojkovski](https://arxiv.org/pdf/2111.11244v2#page=3), Example 2.6, and [Longo, Rotger and de Vera-Piquero](https://arxiv.org/pdf/1603.03554v1#page=11), Lemma 3.6 | Stable lattices can coincide. Ordinary and optimal embeddings differ. Our individual transport argument covers arbitrary Boolean bodies. Historical priority remains unresolved. |

## Technical abstract

Three arithmetics give the same set of outputs at every input. In the first, one action applied twice reverses and triples every input. A second action applied twice reverses it and multiplies it by 81. Each rival can do just one of these things. Every existential test of a single action, however long, succeeds in some rival whenever it succeeds in the first arithmetic. The rival may depend on the action. We classify the sets of worlds satisfying a sentence for strict rank-two actions with scalar mark \(p^h\), \(p\equiv3\pmod4\) prime, and one invariant line lost at the second digit. Scale alone gives \(h+1\) sets, one existential variable gives \(3h-1\), and two give all \(h^2+1\). The key step moves one witness by an integral change of basis. Without an invariant line at any prime of the mark, one variable suffices. At general fixed marks three variables witness failed transfers. We consider one quantifier block and leave the general bound's sharpness open.

**[Theorem 1.1](two-witnesses.pdf#page=2) gives the sharp example. [Theorem 12.1](two-witnesses.pdf#page=10) gives the classification.** First [derive the two chains](two-witnesses.pdf#page=8). Then [move one witness](two-witnesses.pdf#page=9) to the other branch or the top. Finally [intersect two tests](two-witnesses.pdf#page=8) to obtain every allowed pair.

## Proof and computation

| Result | Proof source | Independent check and boundary |
|---|---|---|
| [Three worlds](two-witnesses.pdf#page=2) | [ActionLaw.exact_boundary](src/lean/Splitting/ActionLaw.lean) and [Record.fork_record](src/lean/Splitting/Record.lean) | All unary bodies and a joint separator at 27. [Coverage](src/data/cover.csv) checks 6,561 source residues. The graph realization is on paper. |
| [General profiles](two-witnesses.pdf#page=10) | [Cutoffs.transfer](src/lean/Splitting/Cutoffs.lean) | [WitnessSpectrum](src/lean/Splitting/WitnessSpectrum.lean) proves all six premises on two fixed representatives. It needs a positive height, the prime inverse criterion and distinct unit square classes. [ScaleCount](src/lean/Splitting/ScaleCount.lean) proves 4, 8, 10 for actual formulas. [Finite intersections](tests/test_arithmetic.py) give a separate check. |
| [Scalar interpretation](two-witnesses.pdf#page=4) | [Scale](src/lean/Splitting/Scale.lean) and [Interpret](src/lean/Splitting/Interpret.lean) | Normalized direction and restricted image. [Guard](src/lean/Splitting/Guard.lean) assembles the existential guard for the two ladders. Arbitrary normalization is on paper. |
| [Four transfers](two-witnesses.pdf#page=4) | Written basis diagram and injectivity argument | [Independent enumeration](src/python/transfer.py) checks finite lists only. General three-slot optimality remains open. |

## Reproduce the results

Open `dashboard.html` locally. No server is needed. From the unpacked article folder, with the [listed prerequisites](tests/README.md), run

```bash
python3 -IB src/python/transfer.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command checks the supplied data, including 151 yes and 53 no cases, 1,186 class comparisons and 56 one-action discrepancies at 27. It does not run Rust or Lean. The [native commands](src/rust/README.md) rebuild the tables and verify exact columns. The finite results are exact. None replaces an unbounded proof.

Quick mode tests calculations, browser behaviour and source integrity, and marks formal verification SKIPPED. Full mode also builds the two [Lean roots](src/lean/README.md) with Lean 4.37.1 and replays them in fresh kernels. The permitted foundations are `propext`, `Classical.choice` and `Quot.sound`. Read the saved `formal-verification.txt` beside `stages.tsv` in the printed run directory. Each PASS names its check, FAIL identifies the diagnostic and exits nonzero, and SKIP gives the mode or missing prerequisite. Keep partial logs on failure. See [test evidence](tests/README.md) for the offline procedure.

## Subject classification

- **Primary Subject** `math.LO` — Logic
- **Secondary Subjects** `math.RA` — Rings and Algebras · `math.NT` — Number Theory
- **[MSC2020](https://msc2020.org/)** Primary `03C60` · Secondary `03C07`, `16H05`, `16S50`, `11A07`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/two-witnesses>\
**Website** <https://vasja34.github.io/preprints/math-SO/two-witnesses/>\
**DOI** <https://doi.org/10.5281/zenodo.25810588>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *Splitting and Observation: Two Witnesses Together Can Rule Out Both Rivals*. Research preprint, 2026. Codex provided AI assistance. Corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com), [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785).

```bibtex
@misc{MoldavskyTwoWitnesses2026,
  doi = {10.5281/zenodo.25810588},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  title = {{Splitting and Observation: Two Witnesses Together Can Rule Out Both Rivals}},
  year = {2026},
  url = {https://vasja34.github.io/preprints/math-SO/two-witnesses/},
  note = {Research preprint}
}
```
