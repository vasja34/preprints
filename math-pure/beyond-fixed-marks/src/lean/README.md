# Reading the proofs

**Website** <https://vasja34.github.io/preprints/math-pure/beyond-fixed-marks/>

Start with the [main question](../../beyond-fixed-marks.pdf#page=2) and the [result index](results.csv). Each row identifies a printed claim, its first page, the role of a declaration, the declaration name, kind, reader-relative source path, line and audit root. A single claim can need several intermediate results and an input can occur more than once. An entry marked **Input** or **Framework** indicates a dependency. The [comparison note](Predecessor.md) identifies earlier printed results.

## How to read one row

Open [Covers.lean](BeyondFixedMarks/Covers.lean) at `BeyondFixedMarks.exact_cut`. The Boolean flag selects a *strict* answer when true. In [Cuts.lean](BeyondFixedMarks/Cuts.lean), index zero is printed round one. In [Blocks.lean](BeyondFixedMarks/Blocks.lean), the support of the whole preceding expression is excluded before a new block is added. Neither the system nor the prime is an input of the syntactic sequence. The equivalence uses rank only to describe its behavior after evaluation. `Sees` tests the join of reductions of rational prefixes. [`Shadow`](UnaryHeights/Comparison/Shadow.lean) uses **all finite rational subsums**. The theorem `syntax_bridge` proves equivalence. Interchanging reduction and the finite rational sum would change the test.

An arithmetic Gaussian geometry is an input carrying the laws specified in [Definition 2.1](../../beyond-fixed-marks.pdf#page=3). [Ambient groups and comparisons](UnaryHeights.lean) provides the earlier reconstruction results and constructions of examples. The proof of comparison in [Comparison.lean](BeyondFixedMarks/Comparison.lean) uses one-way transfer with the same syntax on both sides. Its result concerns the rational order and marks. Changing the prime does not produce a local index comparison.

## Paths through the library

| Question | Files and key names | Boundary |
|---|---|---|
| Can we choose the behavior at a tie? | [Series](BeyondFixedMarks/Series.lean), [Cuts](BeyondFixedMarks/Cuts.lean), [Covers](BeyondFixedMarks/Covers.lean), [Windows](BeyondFixedMarks/Windows.lean) | For rank below one, summability of `Schedule.load` is equivalent to a uniform gap. Rank one needs an active block. The window test uses a common selector. |
| What do weak tests determine? | [Observers](BeyondFixedMarks/Observers.lean), [first layer](UnaryHeights/Finite/FirstDepth.lean), [fixed quotient](UnaryHeights/Finite/Local.lean) | The two reference conventions disagree at a tie. Compare the whole families at the same prime. See the hypotheses of `Local.weak_global` and `Local.all_shifts` before changing places or allowing extra shifts. |
| Where do actual test names suffice? | [Projection](BeyondFixedMarks/Projection.lean), [Recovery](BeyondFixedMarks/Recovery.lean), [Rescaling](BeyondFixedMarks/Rescaling.lean), [Shifts](BeyondFixedMarks/Shifts.lean) | `Near` is approximation in the symmetric distance. `Window` requires it after every thickening. `Raw` permits even unnamed rational submodules. The supremum reads a cost **to** the approximable target. |
| What does a fixed ceiling hide? | [Profile](BeyondFixedMarks/Profile.lean), [Adjusted](BeyondFixedMarks/Adjusted.lean), [Collision](BeyondFixedMarks/Collision.lean) | `Local.bounds` needs approximation of the second thickening. `Local.read_both` uses approximation of both and a disjunction saying one fits. The score reads the numerical row and mutual test costs. Selection uses choice. |
| Can a change of scale rescue literal images? | [Escape](BeyondFixedMarks/Escape.lean), [Tail](BeyondFixedMarks/Tail.lean) | Read `Escape.separation` with the real shift quantified **after** the witness. `Escape.move_first` handles the opposite order of scaling and thickening. Exact tail costs require nested patches on one path. The witness exceeds the unit. |
| Which multipliers suffice? | [Menus](BeyondFixedMarks/Menus.lean), [earlier family](UnaryHeights/Observations/Tower.lean) | `Menus.complete_iff` is on the specified family at a fixed prime. `Menus.cannot_identify` includes termination on the uncapped history. Zero is excluded. |
| Does a comparison identify points? | [Local copies](UnaryHeights/Rebuilding/Copies.lean), [Cantor](UnaryHeights/Rebuilding/Cantor.lean), [residue functions](UnaryHeights/Realization/Cardinality.lean) | Finite support gives coverage for the local construction. The residue obstruction uses all functions. Check the direction of each map. |
| What do the numbers certify? | [Cost](BeyondFixedMarks/Cost.lean), [Exercises](BeyondFixedMarks/Exercises.lean), [Grids](BeyondFixedMarks/Grids.lean), [Cyclic](BeyondFixedMarks/Cyclic.lean) | These are mathematical statements about counts, bounds and examples. The separate tests compare executions of the finite programs. |

## Scope and evidence

[Core](BeyondFixedMarks.lean) imports 1,308 project modules including itself. [Reader](BeyondFixedMarks/All.lean) adds nine, including its root. The union has 1,317 sources, of which 1,081 are part of the foundations, 213 belong to the earlier unary comparison library and 23 belong to this article. The roots overlap. The [inventory](../../tests/lean/sources.tsv) gives source digests. The [index](results.csv) has 800 references across 37 numbered statements. It assigns 721 distinct declarations to the core inspection, including 465 theorems, and 28 additional declarations to the reader inspection, including 23 theorems.

From the extracted article root use

```bash
python3 -IB tests/lean/verify.py --sources
bash src/verify_results.sh --lean
```

The first command checks sources and import counts only. The second uses the [pinned Lean toolchain](lean-toolchain), [Lake project](lakefile.toml) and [dependency manifest](lake-manifest.json). See [setup and offline checks](../../tests/README.md) before using `--offline`.

[check.py](../../tests/lean/check.py) starts from fresh project objects, records input hashes and checks the compiled objects, Git revisions and diagnostics. [Audit.lean](../../tests/lean/Audit.lean) follows transitive proof dependencies including types and values. [Inspect](../../tests/lean/Inspect.lean) and [InspectReader](../../tests/lean/InspectReader.lean) print the indexed types or definitions and individual axiom reports. Propositional extensionality, classical choice and quotient soundness form the allowed base. The [negative controls](../../tests/lean/negative_tests.py) live in a temporary directory and never enter either root.

Check `lean/core/` and `lean/reader/` separately. Each has `modules.txt`, `declarations.tsv`, `statements.log`, `axioms.tsv`, an audit log, a fresh replay log and `exits.tsv`. Confirm process exits and log hashes. A replay start line alone proves no completion. The kernel checks the encoded propositions. Matching hypotheses and conclusions to the paper requires mathematical review.

## Sources and licences

The [foundation provenance](Foundations/upstream.tsv), [notice](Foundations/NOTICE) and [Apache licence](Foundations/LICENSE) accompany the included portions of the [readable edition](https://math.mit.edu/~drew/alpoge-anon-claude/). The comparison results have their own [attribution table](Predecessor.md). [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) is an external dependency with its own licence.
