# Formal statements

**Website** <https://vasja34.github.io/preprints/math-SO/shared-laws/>

[Formal scope](../../shared-laws.pdf#page=11) · [Indexed declarations](results.csv) · [Reproduction](../../tests/README.md)

- [Splitting](Splitting.lean) imports 25 modules counting the root, with 750 indexed declarations including 557 theorems. The chain ends in the unconditional [separator and transfer statements](Splitting/Closure.lean).
- [Splitting.All](Splitting/All.lean) extends the closure to 29 modules. The additional 72 declarations include 48 theorems. The combined 822 entries comprise 605 theorems, 201 definitions including abbreviations, and 16 inductive declarations including structures. The numbers include the basic assembly library.

Start at [Rules](Splitting/Rules.lean) for the trades. [Identities](Splitting/Identities.lean) defines terms with arbitrary variables. [Laws](Splitting/Laws.lean) introduces Boolean matrices, the interpretation of blocks and the target property `Barrier`. It is discharged by [Closure](Splitting/Closure.lean), combining signed prime-power arguments in [Barrier](Splitting/Barrier.lean) and [Roots](Splitting/Roots.lean) with the assembly translation in [Syntax](Splitting/Syntax.lean). `constructed_barrier` chooses a matrix before the coefficient is supplied. Both variables share one image. No external hypothesis about the existence of local roots remains.

[Consequence](Splitting/Consequence.lean) uses the actual comparison endpoints to scale a panel. [Profiles](Splitting/Profiles.lean) takes the exact threshold description as a hypothesis. [Arity](Splitting/Arity.lean) proves the dichotomy and price bounds with a supplied list of maximal representatives. [Gap](Splitting/Gap.lean) separates global class inclusion from finite imitation. Counting the visible groups to get the threshold is a prior result. Price on partially specified samples, Horner evaluation, the particular search order and its computational cost have written proofs.

Run `bash src/verify_results.sh --lean --offline` from the article directory. The [driver](../../tests/lean/check.py) builds a fresh project using Lean 4.37.1 with no mathlib. The [audit](../../tests/lean/Audit.lean) follows dependencies through types and bodies. It matches `propext`, `Classical.choice` and `Quot.sound` against Init. The [negative controls](../../tests/lean/negative_tests.py) include a false unary version of the separator, reversed statements, hidden axioms, admissions and an untrusted native shortcut. Inspect the actual elaborated statements, dependency checks and fresh kernel replay of each root. An ordinary build alone omits these checks.

The base theory comes from [Foundations](https://doi.org/10.5281/zenodo.25772448). The programs that compute examples are tested independently.
