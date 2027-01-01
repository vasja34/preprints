**Website** <https://vasja34.github.io/preprints/math-SO/ternary-cost/>

# Formal scope

[The index](results.csv) links the printed locations and the declarations. [Ternary](Ternary.lean) contains the four-coordinate step, the integer feedback recurrence at all multiples of eight, and cancellation on the eight-coordinate state of values and first derivatives. [Ternary.All](Ternary/All.lean) imports the first root and adds the failed three-step closure, a delayed derivative and scalar loop tests.

The two roots have overlapping import closures. There are 17 core theorem entries and 8 additional theorem entries. The other indexed rows are definitions or data types. A theorem entry may cover one calculation inside a longer proof. The scope excludes the realization of arbitrary groups, the general wiring proof, volume and asymptotic bounds and the end-to-end implementation. For commands, assumptions and report interpretation see [the test guide](../../tests/README.md).
