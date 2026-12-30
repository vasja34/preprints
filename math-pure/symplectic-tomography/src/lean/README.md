# Following a proof

**Website** <https://vasja34.github.io/preprints/math-pure/symplectic-tomography/>

Open the [paper](../../symplectic-tomography.pdf#page=2) beside the [index](results.csv). Search for the printed label, then open the source at the given line. An equation can require several proofs. The page is the location of the printed statement or formula the declaration supports. The proof itself may continue on a later page. The last column gives the import under which the declaration is inspected.

Start with [SymplecticTomography.lean](SymplecticTomography.lean). Its theorem `budgets` states the five equivalences for four rows. The first row has two interchangeable observations. For every natural number `n` each statement is an **if and only if**. Thus, for example, at `n = g(g+1)` the energy problem is unsolvable and the mixed problem is solvable. All the general budget statements take a nonempty finite linearly ordered type `ι` of size `g`. Label indices are in `ι ⊕ ι`, first the x block and then the y block. The two copies are ordered internally. The displayed matrices use that order.

[SymplecticTomography.All](SymplecticTomography/All.lean) imports the core and adds worked examples, the Gaussian analysis at arbitrary thresholds, exact integer certificates for fixed designs and the construction inside an absolute shtuka. The underlying matrix model is the same. The target is the full Gram matrix except in the problem with original angles alone, where it is the normalized representative. The complete root includes all dependencies of the core.

## Check what the question means

1. [Geometry](SymplecticTomography/Geometry.lean) defines the model. [Correspondence](SymplecticTomography/Correspondence.lean) proves the conversions between conventions. In particular `model_convention` uses the matrix with upper right block +I. Mathlib uses the negative convention. [Frames](SymplecticTomography/Frames.lean) proves that every input occurs as a frame Gram matrix and identifies the ambiguity.
2. [Adversary](SymplecticTomography/Adversary.lean) defines `Solves read target n s`. At zero, any two inputs still possible have equal targets. A question must be chosen **before** its answer. Every real answer has a continuation on the entire set consistent with that answer. Empty branches place no constraint. Nothing requires the choice of the question to vary continuously with the previous answers. [Plans](SymplecticTomography/Plans.lean) defines a fixed list using equality of replies on its members and proves that such a list can be asked sequentially.
3. The target `id` distinguishes full matrices. [Normalization](SymplecticTomography/Normalization.lean) gives `orbit_iff` for the target `normalized`. The original-angle count concerns the second target. Substituting `id` changes the problem.
4. [Marked](SymplecticTomography/Marked.lean) first forms a meet of the two cuts, then specializes it once. The structure `Marking` takes the operations and their numerical laws as input. Its argument to `embed` is already the vector with the requested coefficients. `Marking.transfer` uses the full range of `gram`. A smaller promised family inherits the upper bound. The lower bound on the larger set alone would say nothing about such a restriction.

5. Compare [Marking.fixed_iff](SymplecticTomography/All.lean) with [Shtuka.fixed_iff](SymplecticTomography/ShtukaExperiment.lean). The former asks a question about calibrated frames. The latter starts from the hidden filtrations themselves and proves that the same prescribed list works in both directions.

## Where the absolute shtuka enters

Read [Theorem 10.4](../../symplectic-tomography.pdf#page=17) from the outside in. In [Shtuka.absolute](SymplecticTomography/ShtukaTomography.lean) the first line fixes `AbsoluteShtuka.witness`. Its arithmetic laws and Frobenius image ranks come before the quantifiers on the size, prime and budget. Follow [the witness](AbsoluteShtuka/Results/Construction.lean) back to [the assembly](AbsoluteShtuka/Construction/Assembly.lean). The working data include a geometry of marked paths. We make additional choices in that geometry.

1. **Choose a flat.** [MarkedPaths](SymplecticTomography/MarkedPaths.lean) chooses disjoint binary sites. [SignedAxes](SymplecticTomography/SignedAxes.lean) proves the pairing and isometry using opposite rays. See [ProdMkLeftHn](Foundations/ArithmeticFoundation/SubmoduleSystems/CAT0Geometry/ProdMkLeftHn.lean) for cancellation and [AddEqMatrix](Foundations/ArithmeticFoundation/PrimePowerFiltrations/GoodRuleTowers/AddEqMatrix.lean) for operations on an isometric image. The hidden columns can overlap in their supports.
2. **Prepare a label.** [NamedWalks](SymplecticTomography/NamedWalks.lean) builds a combination from those columns by scaling, taking the opposite in the chosen flat and doubling a midpoint. Compare `name` with `name_columns`. The first takes the hidden tuple. Only the proof of the second needs a representing matrix.
3. **Read a number.** In [FiltrationRanks](SymplecticTomography/FiltrationRanks.lean) inspect `layer`, `layer_rank` and `joint_rank`. For two columns form a rational meet first, then realize it at the prime. The local comparison identifies the relative index with the rational dimension. Second moments identify the coefficients of the joint normal law. The proof also handles dependent pairs. [FirstLayer](SymplecticTomography/FirstLayer.lean) verifies finiteness before conversion to a real number.
4. **Compare the experiments.** In [ShtukaExperiment](SymplecticTomography/ShtukaExperiment.lean), `image` supplies all matrices and `evaluate` supplies identical answers. Both are needed for the lower bounds. [ShtukaTomography](SymplecticTomography/ShtukaTomography.lean) transfers all five minima. In [FirstLayer](SymplecticTomography/FirstLayer.lean) inspect `threshold_places` to see why varying the prime cannot help in the two-threshold experiment.
5. **Find data that separate the inputs.** [Marginals](SymplecticTomography/Marginals.lean) proves equivalence with the diagonal and exhibits two hidden tuples. [IndividualRanks](SymplecticTomography/IndividualRanks.lean) derives the complete curves and rules out any decoder of a particular joint reading from all these separate observations.

The included arithmetic sources use the [readable edition of the Alpöge–Anonymous–Claude proofs](https://math.mit.edu/~drew/alpoge-anon-claude/) prepared by Andrew V. Sutherland. See the [source correspondence](Foundations/upstream.tsv), [credits](Foundations/NOTICE) and [licence](Foundations/LICENSE). The verified import includes the portion needed to construct the same witness and prove its properties.

## A route through the dependencies

| Printed argument | Formal route |
|---|---|
| Why the parameter count matters, §§3–4 | [Coordinates](SymplecticTomography/Coordinates.lean) gives the matrix chart. [SmoothBound](SymplecticTomography/SmoothBound.lean) proves the local bound for smooth readings. [Regular](SymplecticTomography/Regular.lean) proves the analytic level selection needed for the global argument. |
| Why one energy is missing, §5 | [EnergyLower](SymplecticTomography/EnergyLower.lean) uses the full surviving set. `Last.fails` includes the last direction when testing span. The nonspanning case admits a shear. The spanning case yields a minimum of the last energy and an arc through the minimizer. `energy_lower` rules out even real labels. |
| How an integer query finishes, §6 | [Prefix](SymplecticTomography/Prefix.lean), [Columns](SymplecticTomography/Columns.lean), [Branches](SymplecticTomography/Branches.lean) and [Separator](SymplecticTomography/Separator.lean) feed [EnergyUpper](SymplecticTomography/EnergyUpper.lean). The maximum of $2^g$ is for the specified prefix. The separator may depend on the surviving candidates. [Limits](SymplecticTomography/Limits.lean) also gives a longer fixed choice. |
| Image and uniqueness, §7 | [Image](SymplecticTomography/Image.lean), [Decoder](SymplecticTomography/Decoder.lean) and [Schur](SymplecticTomography/Schur.lean) handle the strict test, the recurrence and its block form. [Raw](SymplecticTomography/Raw.lean) proves the decoded and raw image tests. [Chart](SymplecticTomography/Chart.lean) gives the analytic inverse identities in raw probability coordinates. [Mixed](SymplecticTomography/Mixed.lean) and [Scope](SymplecticTomography/Scope.lean) compare the available queries. |
| What survives a change of lengths, §8 | [Original](SymplecticTomography/Original.lean) proves the quotient count by adding first lengths to a putative shorter protocol. [Sums](SymplecticTomography/Sums.lean) restores those lengths with one extra angle per pair. |
| Fixed measurements, §9 | [Secants](SymplecticTomography/Secants.lean), [Signature](SymplecticTomography/Signature.lean), [Stability](SymplecticTomography/Stability.lean) and [IndexBound](SymplecticTomography/IndexBound.lean) justify the real implications. [Checked](SymplecticTomography/Checked.lean) turns integer tests into those hypotheses. Each of the four Design files proves its tests by kernel reduction. [FixedDesigns](SymplecticTomography/FixedDesigns.lean) combines the upper bounds and the general lower bound. |
| Probability laws and transfer, §10 and Appendix A | [Calibration](SymplecticTomography/Calibration.lean), [SmoothRanks](SymplecticTomography/SmoothRanks.lean) and [Thresholds](SymplecticTomography/Thresholds.lean) cover the scalar conversions and the stronger two-threshold experiment. [Ambient](SymplecticTomography/Ambient.lean) relates those laws to cuts of one Gaussian vector, including degenerate pairs. This construction does not assume a shtuka. |
| Worked cases | [Plane](SymplecticTomography/Plane.lean), [Parabola](SymplecticTomography/Parabola.lean) and [Lab](SymplecticTomography/Lab.lean) give the slants, collision, change of scale and disk. [Four](SymplecticTomography/Four.lean), [Examples](SymplecticTomography/Examples.lean) and [Walks](SymplecticTomography/Walks.lean) prove the two four-way examples. |

## From the companion to Lean

The [exercises](SymplecticTomography/Practice.lean) supply the following links from the examples to their research counterparts in the [index](results.csv). A drawing here is a convenient choice of coordinates. The measurement problem asks for the Gram matrix.

| Try this | Inspect these statements |
|---|---|
| [Divide the turn into eighths](../../dashboard.html#plane) | `Plane.dial_slot` tests an arbitrary point inside each sector. `dial_arrows` relates the two positions to dot products. `dial_count` gives the exact joint fractions. |
| [Cancel the areas](../../dashboard.html#sheets) | `sheet_pairing` in [Correspondence](SymplecticTomography/Correspondence.lean) adds the oriented areas. `Four.signed_area` in [Examples](SymplecticTomography/Examples.lean) tests when the two off-diagonal steps give a symplectic frame. |
| [Predict a sealed length](../../dashboard.html#challenge) | `Four.message` contains only the six readings. `message_iff` gives both realization and uniqueness among **all** admissible tables. `endpoint` supplies one drawing for each walk. `envelope` gives the two predictions after moving the minus sign. |
| [Look above the disk](../../dashboard.html#disk) | `Four.hemisphere` and `slice` explain the positive rise. `Four.disk` in [Lab](SymplecticTomography/Lab.lean) connects the strict inequality to the existence and uniqueness of the full table. |
| [Tilt the axes](../../dashboard.html#tilt) | [Tilt](SymplecticTomography/Tilt.lean) ties the measured cosines to two concrete unit axes. `Four.tilted` gives existence and uniqueness. `projected` changes coordinates from the two scores to the top view. `tilted_grid` proves the integer test in fifths. |
| [Fill the three columns](../../symplectic-tomography-companion.pdf#page=13) | `Three.reconstruction` determines the matrix from the measured triangle with unit first block. `recover_order` verifies the three remainders, numerators and lengths. |
| [Superpose the two slips](../../dashboard.html#shtuka) | `Shtuka.curve` fixes the two profiles. `Shtuka.unseen` gives 3/8 and 1/8 for the same separate recordings at every prime. See `Shtuka.no_decoder` for the obstruction. |

[Consequences](SymplecticTomography/Consequences.lean) spells out closure of the selected level, the bound in another matrix norm, and the two-root bound on integer step counts. Its `Plane.decimal_collision` gives equal rounded replies and an arbitrarily large gap in a matrix entry for any positive number of decimal places.

## Reproduce and inspect

From the article directory run

```bash
bash src/verify_results.sh --lean
```

The [driver](../verify_results.sh) builds a clean copy under the user cache. [Requirements and outputs](../../tests/README.md) describe the pinned tools, control tests and replay logs. The core covers 32 modules and 446 indexed declarations. The complete root covers 75 tomography modules and 1,083 arithmetic dependency modules. It adds 426 indexed declarations. Of 872 distinct indexed declarations in the tomography library, 607 are theorem terms, including three proposition-valued instances. Automatically generated declarations such as recursors appear in the elaborated inventory separately.

[Audit.lean](../../tests/lean/Audit.lean) walks types and bodies of **all** elaborated project declarations and transitive dependencies, independently of the printed reports. The only admitted logical foundations are Lean’s propositional extensionality, classical choice and quotient soundness. Their names, types and origins are checked against Init. The [core](../../tests/lean/Inspect.lean) and [additional](../../tests/lean/InspectReader.lean) inspection files request full signatures and axiom reports for each source address. Fresh kernel replay is a separate step for each import. Look for the recorded exit status as well as the replay message.

The Lean library uses [Lean 4.37.1](https://github.com/leanprover/lean4/tree/v4.37.1) and [Mathlib 4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), both under Apache 2.0. The [manifest](lake-manifest.json) pins the other packages. The source contains no external tomography theorem. The general proofs use exact real arithmetic and classical existence. [Python](../python/README.md) gives a separate algorithmic implementation of the inverse.
