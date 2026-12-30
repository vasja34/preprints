# Proofs for the entropy and Smith length paper

**Website** <https://vasja34.github.io/preprints/math-pure/smith-entropy/>

Use the [indexed declarations](results.csv) beside the [research paper](../../smith-entropy.pdf#page=16). The index binds printed claim, PDF page, role, declaration kind, source path relative to the article, line and inspection root. Multiple lines can support one printed statement. None of these counts include the declarations generated automatically for a structure.

## Correspondence

- [Gluing](SmithEntropy/Gluing.lean) fixes a common additive commutative group and two surjective maps. [Coordinates](SmithEntropy/Coordinates.lean) presents any subdirect subgroup in these coordinates. Coordinates for the two projected lattices are supplied by ordinary basis choice in [the projection lemma](../../smith-entropy.pdf#page=3). The index and entropy results separately require a finite group. Mere surjectivity of both projections of an arbitrary subgroup would allow the diagonal with infinite quotient.
- [Columns](SmithEntropy/Columns.lean), [Overlap](SmithEntropy/Overlap.lean), [Compare](SmithEntropy/Compare.lean) and [Product](SmithEntropy/Product.lean) keep the integral jump between successive saturations. Each rational flag starts with the appropriate unit columns. The product identity clears the power of D on the denominator side. [Matching and marginals](SmithEntropy/Marginals.lean), [Mix](SmithEntropy/Mix.lean), [Reserve](SmithEntropy/Reserve.lean) and [Sharp](SmithEntropy/Sharp.lean) produce the uniform bound for the whole ordered test. The slack can be negative.
- [Arithmetic](SmithEntropy/Arithmetic.lean) takes the numerical product law and, for the transfer, an additional comparison of costs. [Opposite](SmithEntropy/Opposite.lean) and [Witness](SmithEntropy/Witness.lean) give actual complementary half-rank cuts of the [earlier realization](AbsoluteShtuka/Results/Construction.lean). Check `ArithmeticTest.on_bit` separately from `ArithmeticTest.matching_pair`. No identification of all lattice examples with that witness is asserted.
- [StepKernel](SmithEntropy/StepKernel.lean), [Readout](SmithEntropy/Readout.lean), [ProbeTotal](SmithEntropy/ProbeTotal.lean) and [Distinguish](SmithEntropy/Distinguish.lean) treat the first and second indices and both indistinguishability relations. [Profile](SmithEntropy/Profile.lean) and [Realization](SmithEntropy/Realization.lean) use one group for the entire array. Lean depth k starts at zero and means printed depth k + 1.
- [Certificate](SmithEntropy/Certificate.lean) assumes a realizable profile. [Transcript](SmithEntropy/Transcript.lean) first tests whether the supplied partial replies can occur. [Counting](SmithEntropy/Counting.lean) counts prime powers. [Tree](SmithEntropy/Tree.lean), [Peel](SmithEntropy/Peel.lean), [Adaptive](SmithEntropy/Adaptive.lean) and [Classification](SmithEntropy/Classification.lean) concern the worst-case depth of a decision tree on width replies. A kernel order could carry more than one reply.
- [Limits](SmithEntropy/Limits.lean) and [Tail](SmithEntropy/Tail.lean) take pointwise limits at fixed addresses and primes. [Prescribe](SmithEntropy/Prescribe.lean), [Travel](SmithEntropy/Travel.lean), [ThreeLimits](SmithEntropy/ThreeLimits.lean) and [Unweighted](SmithEntropy/Unweighted.lean) treat one additional moving prime and the weighted and unweighted tails. The existential construction uses exact real targets. Finite decimal approximations need not determine the floors.
- [Examples](SmithEntropy/Examples.lean), [Small](SmithEntropy/Small.lean), [Signed](SmithEntropy/Signed.lean), [SignedBlocks](SmithEntropy/SignedBlocks.lean) and [SignedWeights](SmithEntropy/SignedWeights.lean) add the finite examples. The rank-eight calculation and the enumeration are also checked independently by [executable arithmetic](../python/reference.py).

## Roots and provenance

[SmithEntropy](SmithEntropy.lean) reaches 1139 project modules. [SmithEntropy.All](SmithEntropy/All.lean) includes that closure and reaches 1145. The index assigns 474 entries to the former, including 313 proofs, and 34 additional entries to the latter, including 23 proofs. The article adds 60 modules and two roots. All main results use only the core imports.

Use [Lean 4.37.1](lean-toolchain). [Lake](lakefile.toml) and the [manifest](lake-manifest.json) pin Mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and record all nine package revisions. External libraries are separate downloads.

The [previous absolute shtuka construction](https://github.com/vasja34/preprints/blob/dd2d3d87cd04c056c924a025050191f1856f12f0/math-pure/absolute-shtuka/absolute-shtuka.pdf) supplies 13 AbsoluteShtuka modules and 1070 adapted foundation modules. The [local inventory](../../tests/lean/sources.tsv) records the shipped hashes and earlier source hashes. Credit for the original formal development belongs to Alpöge–Anonymous–Claude and for the [readable edition](https://math.mit.edu/~drew/alpoge-anon-claude/) to Andrew V. Sutherland. Preserve the [upstream inventory](Foundations/upstream.tsv), [Apache licence](Foundations/LICENSE) and [notice](Foundations/NOTICE).

## Recheck

From the folder containing the PDFs run

```bash
bash src/verify_results.sh --lean
```

The [guide](../../tests/README.md) covers offline use. [Inspect](../../tests/lean/Inspect.lean) and [InspectReader](../../tests/lean/InspectReader.lean) expose types and axiom dependencies. The [audit](../../tests/lean/Audit.lean) inspects project declarations and traverses dependencies, including their types and bodies. The driver requires two successful `leanchecker --fresh` runs after one clean build. The allowed logical axioms are `propext`, `Classical.choice` and `Quot.sound`. Browser code, executable efficiency, attribution and the physical interpretation of a model lie outside kernel checking.
