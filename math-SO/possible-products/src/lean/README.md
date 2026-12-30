# Formal statements

**Website** <https://vasja34.github.io/preprints/math-SO/possible-products/>

The [research scope](../../possible-products.pdf#page=11) and [proof index](results.csv) distinguish definitions and auxiliary statements from the main theorems. Each row locates a declaration at a source line and gives its role, printed reference and audit root. The two roots overlap.

- [Splitting](Splitting.lean) closes over 22 project modules with 668 indexed declarations. This includes the earlier foundations, the invariant reader, the panel classification, orientation and the common reader for complete rows.
- [Splitting.All](Splitting/All.lean) extends that closure to 25 modules, with 789 declarations in all. These comprise 578 theorems, 191 definitions including abbreviations and an instance, and 20 inductive declarations including structures. The extra files concern returns and the long obstructions.

The [term definition](Splitting/Rules.lean) starts with nonempty syntax. Use [Names](Splitting/Names.lean) and [Device](Splitting/Device.lean) to see the local comparison and the fixed coefficient. Theorems on raw inputs use structural invariance, reversal and the forced zero at a neutral input. [Fibres](Splitting/Fibres.lean) compares complete families of two given panels. [Glue](Splitting/Glue.lean) allows repeated indices in the triple test. Each local witness is chosen once for all inputs. [Walk](Splitting/Walk.lean) works with cells expressed as displacements. [Return](Splitting/Return.lean) gives a threshold for a particular record, which supplies a lower bound.

The general count of necessary strips, validation of proposed signatures, component count, cycle-space width criterion, full three-row width, computational costs and arbitrary omission constructions have written proofs. There is no claim that the programs are verified in Lean.

From the paper directory run `bash src/verify_results.sh --lean --offline` with Lean 4.37.1 installed. No mathlib is required. The [driver](../../tests/lean/check.py) builds in an isolated copy with no Lake cache. It checks the source manifest, the two elaborated inventories, the permitted foundations `propext`, `Classical.choice`, `Quot.sound` and the independent fresh kernel replays. The [audit](../../tests/lean/Audit.lean) follows dependencies of declaration types and bodies. [Negative controls](../../tests/lean/negative_tests.py) include a false bound, admissions, an axiom imported through another module, a runtime dependency and a native proof shortcut. Plain `lake build` does not supply this evidence. See [the report guide](../../tests/README.md).

The base theory comes from the authors’ [Foundations](https://doi.org/10.5281/zenodo.25772448). This edition groups the subsequent proofs under the same namespace. Lean and its standard library are supplied by the separate Lean installation.
