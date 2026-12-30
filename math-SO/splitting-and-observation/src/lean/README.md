# From a printed result to its proof

**Website** <https://vasja34.github.io/preprints/math-SO/splitting-and-observation/>

Look up the number in [results.csv](results.csv). It gives the page of the research statement, the role of each declaration, its fully qualified name, kind, file, line and inspection root. A result may require several rows. The 389 distinct names include 278 theorems, 95 definitions and 16 inductive declarations. Intermediate lemmas count as theorems in this inventory.

## Why counting is intrinsic

Read [the arithmetic argument](../../splitting-and-observation.pdf#page=8) beside [Counting](Splitting/Counting.lean) and [Recursion](Splitting/Recursion.lean). A device is represented by a function on descriptions. Two devices agree when their outputs are structurally equivalent on every input. Start with the constant C and adjoin the input to each answer for a successor. `Number` is membership in **every** predicate containing the start and closed under successor and equivalence of devices. Leaving out that last condition would let a reader distinguish spellings of the same device.

`number_device` proves additivity for this family. `counting_recursion` gives a recursor for each target type, seed and step. The recursor must respect equivalence. Two solutions agree on the generated devices. Values elsewhere are unrestricted. The proofs use induction on finite syntax. The later comparison with integers has its own import path.

## Two import roots

| Root | Contents | Indexed names |
|---|---|---|
| [Splitting](Splitting.lean) | The 16 core modules, from trades to normal forms, devices, the two units, contextual records, pairs and alignment | 247 |
| [Splitting.All](Splitting/All.lean) | All 30 modules, including the core, changed sheets, general families, coordinates, procedures and examples | 142 further names |

- [Rules](Splitting/Rules.lean) checks every starting form. [Instructions](Splitting/Instructions.lean) and [Runs](Splitting/Runs.lean) justify copying. [Products](Splitting/Products.lean) and [Devices](Splitting/Devices.lean) distinguish an operation on objects from composition of maps.
- [Settings](Splitting/Settings.lean), [Pairs](Splitting/Pairs.lean) and [Arbitrary](Splitting/Arbitrary.lean) separate the binary witness from the conclusion for arbitrary answer types. [Alignment](Splitting/Alignment.lean) and [Identification](Splitting/Identification.lean) keep the answer labels fixed. [Adaptive](Splitting/Adaptive.lean) treats a finite blank history.
- [Construction](Splitting/Construction.lean) proves the output contract. [Finite](Splitting/Finite.lean) proves that the prefix list suffices for one membership query. [Comparison](Splitting/Comparison.lean) checks the whole four-period detector and specializes repetition to normalized joining. [Line](Splitting/Line.lean) verifies the coordinate description of the graph.

In the core arithmetic the nonempty runs are inductive shapes. Ordinary logic and finite recursion belong to the surrounding reasoning. The full library also uses natural and integer calculations for lengths, examples and comparison. The project permits only the standard dependencies `propext`, `Quot.sound` and `Classical.choice` as axioms. Dependency inspection is per declaration. Finite statements alone cannot establish the asymptotic costs or the program's runtime. Read the hand estimates in [§4.2](../../splitting-and-observation.pdf#page=6) and [§7.5](../../splitting-and-observation.pdf#page=14).

Follow the [verification guide](../../tests/README.md) to build in an isolated directory and replay both closures with the pinned Lean distribution.
