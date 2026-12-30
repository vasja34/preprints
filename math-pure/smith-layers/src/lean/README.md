# Reading the proofs

**Website** <https://vasja34.github.io/preprints/math-pure/smith-layers/>

Open the [index](results.csv) and search by printed result, role or declaration. Each row names its exact source line and import root. [SmithLayers](SmithLayers.lean) has 1,679 article entries and [SmithLayers.All](SmithLayers/All.lean) adds 129. These counts exclude inherited library declarations. Names in this guide have the prefix `SmithLayers` unless otherwise stated.

## From the object to two inputs

1. Start at [the arithmetic presentation](AbsoluteShtuka/Construction/Specification.lean). The variable D has type `AbsoluteShtuka.Laws.Data` and h proves `Arithmetic D`. The [interval laws](SmithLayers/Law.lean), [purity](SmithLayers/Saturation.lean) and [transport](SmithLayers/Transport.lean) use its actual sorts. Finite lengths are checked before taking real values. [Repeated](SmithLayers/Repeated.lean) handles copies of a single mark.
2. [Complement](SmithLayers/Complement.lean) evaluates the mixed block. In [BasisChange](SmithLayers/BasisChange.lean), `QuotientRows J π` allows an integral presentation of the quotient with redundant rows. The canonical choice is 1 − JL for a left inverse L. The other injection K also has an integral left inverse. The Smith calculation applies to πK.
3. [SplitMeasure](SmithLayers/SplitMeasure.lean) and [OnePosition](SmithLayers/OnePosition.lean) handle the inverse image and each scalar test. [TwoMarks](SmithLayers/TwoMarks.lean) proves the finite and supremum formulas on distinguished inputs. [SmithLengths](SmithLayers/SmithLengths.lean) gives their Smith form in Theorem 7.3 and the residue gap. [Samples](SmithLayers/Samples.lean) states the data needed from the observer. [Counterexample](SmithLayers/Counterexample.lean) removes the left inverse.
4. [Maximum](SmithLayers/Maximum.lean), [FibreCount](SmithLayers/FibreCount.lean) and [KernelMaximum](SmithLayers/KernelMaximum.lean) prove the extremum and its finite count. [Fixed](SmithLayers/Fixed.lean) keeps the addition matrix fixed. In [NamedStep](SmithLayers/NamedStep.lean) the declaration `Tensor.on_object` applies the laws to the constructed example. The half-mass statement uses the specified threshold. The input copies and integer maps are external.

## Integral and observation proofs

- [Words](SmithLayers/Words.lean) and [Original](SmithLayers/Original.lean) give the integer rows and their additive actions. The heavy coefficient is minus y. [Bier](SmithLayers/Bier.lean) and [Coordinate](SmithLayers/Coordinate.lean) give integral basis changes and inverse coordinates. [Panel](SmithLayers/Panel.lean) is transposed for row equations. [IntegralCut](SmithLayers/IntegralCut.lean) restores the unit pivots and unused inputs. [Classification](SmithLayers/Classification.lean) evaluates the invariants, including small weights. [Permutation](SmithLayers/Permutation.lean) orders the diagonal by divisibility with zeros last.
- [Ambient](SmithLayers/Ambient.lean) identifies the quotient on the original tensor bases. [FlatCuts](SmithLayers/FlatCuts.lean) treats equal weights. [DefectGroup](SmithLayers/DefectGroup.lean) proves integral duality with both adjoints. [ExtraSmith](SmithLayers/ExtraSmith.lean) and [ExtraData](SmithLayers/ExtraData.lean) handle the additional column, including arbitrary scale. [AffineDelay](SmithLayers/AffineDelay.lean) locates the first different divided rank and the first different kernel count on the original augmented matrix. [ObservePins](SmithLayers/ObservePins.lean) connects the integral diagrams to reconstruction. [CatalanBasis](SmithLayers/CatalanBasis.lean) proves the relation basis. [StageWeights](SmithLayers/StageWeights.lean) and [SharpBound](SmithLayers/SharpBound.lean) give normalization and the exact local bound.
- [DvrLoop](SmithLayers/DvrLoop.lean) and [Trace](SmithLayers/Trace.lean) are the ordinary and measured computations. The ordinary model uses a rational prime that is a uniformizer. The observer needs prepared presentations and exact rank calls. The supremum in the arithmetic setting uses T8. [Represented](SmithLayers/Represented.lean) and [Completion](SmithLayers/Completion.lean) require the stated strict identification and agreement for extension on covered objects. T9 gives existence of the limit there.
- [Hand](SmithLayers/Hand.lean), [Signed](SmithLayers/Signed.lean), [PrimeTests](SmithLayers/PrimeTests.lean), [SquareTest](SmithLayers/SquareTest.lean) and [PinFixture](SmithLayers/PinFixture.lean) give checkable examples and theorems behind the computations. The formal statements concern the mathematics. The separate programs have their own checks.

## Reproduction and provenance

From the package root run the following command.

```bash
bash src/verify_results.sh --lean
```

This starts an empty local build, checks dependencies, runs positive and negative controls and invokes the [audit](../../tests/lean/Audit.lean) and a fresh kernel replay for each root. The [core](../../tests/lean/Inspect.lean) and [additional](../../tests/lean/InspectReader.lean) inspections print statements, definitions and axiom dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are admitted foundations. Mathematical correspondence also requires checking the definitions against the paper.

The [source register](../../tests/lean/sources.tsv) includes all 185 article modules and their 1,098 inherited modules. The latter are unchanged from *Absolute Shtukas over Spec ℤ. Which Data Determine the Object?* They include 17 construction and realization modules and 1,081 files from its adaptation of the [Alpöge, Anonymous and Claude proofs](https://math.mit.edu/~drew/alpoge-anon-claude/). The [upstream register](Foundations/upstream.tsv) records the original paths. The source register distinguishes unchanged and adapted files relative to that earlier upstream. See the [notice](Foundations/NOTICE) and [licence](Foundations/LICENSE). Mathlib is pinned separately in the [manifest](lake-manifest.json).
