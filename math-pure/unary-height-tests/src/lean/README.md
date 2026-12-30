# Unary heights in Lean

**Website** <https://vasja34.github.io/preprints/math-pure/unary-height-tests/>

Begin at [the statement of reconstruction](UnaryHeights.lean). The word `rebuild` occurs twice. Try erasing it on just one side. At a prime p a new summand can give multiplication by p a kernel while leaving every marked question unchanged. This is why the statement about the original systems needs a further hypothesis.

## Read the claim from the inside out

1. [Word](UnaryHeights/Observations/Words.lean) is a typed expression. The terminal sort of a test has one coordinate. Its intermediate sorts can have arbitrary finite arity. A question includes its prime. [code](UnaryHeights/Observations/Theory.lean) records the strict positive answers. The same expression is interpreted in both systems.
2. [Entire](UnaryHeights/Comparison/Global.lean) includes the fixed ranks and the local requirements at each prime. [Minimal](UnaryHeights/Minimality/Minimum.lean) includes certification and internal minimality. This hypothesis concerns restrictions of the measured families. A minimum cardinality of the point set would be a different hypothesis.
3. [Embeds](UnaryHeights/Minimality/Assembly.lean) requires a single rational component compatible with residue and local components at each prime. [EquivalentAt](UnaryHeights/Rebuilding/Criterion.lean) also requires bijectivity on every local submodule sort. [Rebuilding](UnaryHeights/Rebuilding/Arithmetic.lean) retains the part covered by the designated closed marks. The theorem supplies one unique comparison of these systems. Even a comparison between fully covered systems can exist for different point cardinalities.
4. For `original_pair` inspect [Balanced](UnaryHeights/Rebuilding/Tests.lean). Its two scalar tests are required at every local prime p for every prime multiplier q. The source must be balanced. Under code inclusion the target is balanced exactly when the stated comparison of originals exists uniquely. For `covered_pair` both systems must be covered.
5. [blocks](UnaryHeights.lean) quantifies over primes, arities, words and **all** positive mesh parameters. Passing all blocks gives code inclusion by the finite estimates. Conversely, inclusion transfers each scheduled bit directly. A single failure at a finite position can refute a proposed direction. A fixed finite success gives only its own bound.

## Routes to the proof

| Question | First declarations | Where to look |
|---|---|---|
| Can every yes travel, yet a height change? | `HeightTest.finite_comparison`, `HeightTest.Search.adaptive` | [Fixed thresholds](UnaryHeights/Finite/Estimate.lean), [general bisection](UnaryHeights/Finite/Adaptive.lean) and [the symmetric bracket](UnaryHeights.lean) |
| What if the output is supposed to lie in a second submodule? | `HeightTest.insertion`, `HeightTest.containment` | [Directed lengths](UnaryHeights/Finite/Insertion.lean) |
| How many single-layer positions suffice? | `HeightTest.FirstDepth.positions` and `comparison` | [Integer shifts](UnaryHeights/Finite/FirstDepth.lean). Keep the outer rational threshold separate |
| What is recovered at one prime? | `HeightTest.FirstDepth.Window`, `recognition`, `one_place` | [Approximation](UnaryHeights/Finite/IntegerClosure.lean), [order isomorphism](UnaryHeights/Finite/Completion.lean), [local equivalences](UnaryHeights/Finite/Presented.lean) |
| Which lower cuts recover a formula table? | `HeightTest.Level.unary_table` | [One common level](UnaryHeights/Finite/Local.lean). The names of the subgroups stay attached |
| Where do the hypotheses have a witness? | `RankComparison.certified` | [Simultaneous construction](UnaryHeights/Comparison/Witness.lean) and its imports |
| Can the comparison miss an ambient distinction? | `HeightTest.Depth.examples` and `HeightTest.carriers` | [Examples](UnaryHeights/Observations/Examples.lean) on additional summands and point cardinalities |
| How do the pencil answers arise? | `HeightTest.Exercise.containment` and its neighbours | [Numerical traces](UnaryHeights/Finite/Readings.lean) |

The [proof index](results.csv) gives the numbered passage or opening of the relevant group, printed page, role, declaration, kind, source file, one-based line and audit target. Paths start at the unpacked root. Use the full declaration name to distinguish short names repeated in other namespaces. A direct row points to a statement or component of it. A role marked *Support* gives part of the construction. *Context* records related results kept for comparison. These labels describe how to read the paper. The checker follows actual dependencies independently.

## Two overlapping imports

| Import | Project modules reached | Theorems indexed here | Definitions | Inductive types |
|---|---:|---:|---:|---:|
| [UnaryHeights](UnaryHeights.lean) | 1,287 | 1,182 | 588 | 39 |
| [UnaryHeights.All](UnaryHeights/All.lean) | 1,297 | 65 additional | 80 additional | 0 additional |

The second import contains the first. Together there are 1,954 indexed names, of which 1,247 are theorems. The index addresses authored statements and definitions. Generated declarations and the underlying arithmetic library are also in the dependency audit. Some proofs are noncomputable. In particular the completion argument provides a mathematical map without an algorithm for computing arbitrary limits of real measurements.

## Sources and attribution

The [readable edition](https://math.mit.edu/~drew/alpoge-anon-claude/) of the Lean proofs by Alpöge, Anonymous and Claude, edited by Andrew V. Sutherland, supplies the arithmetic and tensor foundations. The 1,081 adapted modules live in [Foundations](Foundations/). The [upstream records](Foundations/upstream.tsv) retain file hashes, upstream paths and Git blob identifiers. The [source inventory](../../tests/lean/sources.tsv) links them to the distributed files and identifies 216 article modules. These include the underlying arithmetic construction, comparison results and examples as well as the finite bounds. See the [original notice](Foundations/NOTICE) and [Apache licence](Foundations/LICENSE). External libraries including Mathlib are separately distributed. The [Lake manifest](lake-manifest.json) pins their revisions.

[Earlier comparisons](Comparisons.md) states the closest preceding questions in this development. The [paper](../../unary-height-tests.pdf#page=3) distinguishes these inputs from the quantitative results and gives the external references. The proof imports do not rely on an earlier paper being accepted as an axiom.

## Reproduce the checks

From the unpacked article root run the following commands. The first checks the source inventory alone. The second performs the formal checks, including the clean build and separate replays. The [test guide](../../tests/README.md) gives requirements and the full command.

```bash
python3 -IB tests/lean/verify.py --sources
bash src/verify_results.sh --lean
```

[Audit.lean](../../tests/lean/Audit.lean) traverses the kernel declarations, including types and values, and records the generated runtime tag readers and recursive mirrors separately. A dependency reaching an unsafe or partial implementation fails. [Core statements](../../tests/lean/Inspect.lean) and [additional statements](../../tests/lean/InspectReader.lean) ask Lean to print the actual types and the axioms of each indexed name. Only `propext`, `Classical.choice` and `Quot.sound` are admitted. The two fresh kernel checks cover the two imports. Building with Lake alone leaves out the audits, controls and replays.

The kernel checks proof terms against the stated types. A mathematical reviewer must independently check that those types, including their definitions and hypotheses, express the claims on the page.
