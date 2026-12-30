# The numerical absolute shtuka in Lean

**Website** <https://vasja34.github.io/preprints/math-pure/absolute-shtuka/>

Start with [the statement](AbsoluteShtuka/Results/Statement.lean) and [the proof of existence](AbsoluteShtuka/Results/Construction.lean). The witness is [Construction.omega](AbsoluteShtuka/Construction/Assembly.lean). The arithmetic laws and the Frobenius rank test apply to that very term. The theorem [simultaneous](AbsoluteShtuka.lean) also supplies a half step and calibrated readings.

For the inverse problem, start with [Thresholds](AbsoluteShtuka/Recognition/Thresholds.lean). Theorems `finite_panel`, `recognition` and `carrier_boundary` give the three headlines. Use `same_ranks` and [Comparisons](AbsoluteShtuka/Profiles/Comparisons.lean) for the data preserved along the family. Here a full comparison may consist of a finite chain of maps with either orientation. The predicate `Verified` is a collection of additional mathematical hypotheses on a presentation.

[Inside](AbsoluteShtuka/Realization/Inside.lean) proves support and order reflection on closed inputs, unique division by nonzero integers, the induced rational structure and the two trace identities. Its scope ends before a full reconstruction on the new carrier.

## Choose an import

| Import | What it gives |
|---|---|
| `import AbsoluteShtuka` | The numerical construction, the equivalence of formulations, calibration, finite-field control and loss estimates |
| `import AbsoluteShtuka.All` | The first import together with the second realization, additional comparisons and the reader's calculations |

The [Lake project](lakefile.toml) has one dependency lock. [Construction](AbsoluteShtuka/Construction/) builds the witness and spells out the laws. [Results](AbsoluteShtuka/Results/) connects these laws to the paper. [Realization](AbsoluteShtuka/Realization/) gives the second construction. The numerical theorem does not require that extension. The [source register](../../tests/lean/sources.tsv) identifies every module, including the two libraries in [Foundations](Foundations/).

## Parameterized families

[Alternatives](AbsoluteShtuka/Realization/Alternatives.lean) proves agreement of all specified matrix ranks and recovers the binary choices from generation. [Boundary](AbsoluteShtuka/Profiles/Boundary.lean) combines the local results. Follow the uniform bound, two-column interval, transport and restriction through [the profile modules](AbsoluteShtuka/Profiles/). The two real prescriptions use different carriers. The theorem named `spectrum` gives both conclusions and the measured comparison obstructions. [Multiplicity](AbsoluteShtuka/Recognition/Multiplicity.lean) computes the cardinality of the ranges, proves separation in both directions and gives uniqueness of a continuous lift for fixed specialization.

[Depth](AbsoluteShtuka/Profiles/Depth.lean) treats finite tests and deeper towers. [Recognition](AbsoluteShtuka/Recognition/Compare.lean) and [VectorGap](AbsoluteShtuka/Recognition/VectorGap.lean) explain what the complete marked observations recover and what they miss. Start the approximation argument at [FiniteTerms](AbsoluteShtuka/Approximation/FiniteTerms.lean) and follow it to [SpecialTerms](AbsoluteShtuka/Approximation/SpecialTerms.lean). The special case requires minimality.

[Coefficients](AbsoluteShtuka/Realization/Coefficients.lean) constructs the continuous action extending the finite coefficient cycles. [FiniteSupport](AbsoluteShtuka/Realization/FiniteSupport.lean) isolates the additive hypotheses in the obstruction. The hypotheses of Proposition 16.2 are formalized here. A motivic application is left open.

## Exact examples in the full import

[All.lean](AbsoluteShtuka/All.lean) contains the worked calculations. `Reader.clock_kernel` checks every residue of the nine-position example. `Reader.budget_exponents` and `Reader.panel_readings` connect the chosen integers to the scalar laws. `Ranks.exchange_table` computes both masses, the distance and the projections in Example 9.2. `Coefficients.joint_continuity` gives the finite agreement estimate, and `Coefficients.graph_cycle` proves a nonconstant two-cycle on actual distinguished subspaces at 2. These are downstream checks. None is an assumption of the original existence bridge.

## Reproduce the checks

From this directory, `lake build +AbsoluteShtuka.All` builds the complete import. For a source-only check from the article directory run `python3 -I -B tests/lean/verify.py --sources`. For the full audit run `bash src/verify_results.sh --lean` from the article directory. See [prerequisites and reports](../../tests/README.md).

The driver rebuilds the distributed sources in an empty project build directory and checks the compiler and pinned dependencies. It runs a [declaration audit](../../tests/lean/Audit.lean), inspects [core](../../tests/lean/Inspect.lean) and [additional](../../tests/lean/InspectReader.lean) statements, and invokes `leanchecker --fresh -v` for each import. The audit follows dependencies through values and types. It reports compiler-generated tag readers and recursive mirrors separately. The only permitted foundations are `propext`, `Classical.choice` and `Quot.sound`.

Use the [result index](results.csv) to match each statement to its page, Lean declaration, file and line. A result can use several declarations. Lean verifies the formal statements. Comparing the definitions and hypotheses to the paper still takes mathematical judgment.

[Source hashes and upstream paths](Foundations/upstream.tsv) · [Attribution](Foundations/NOTICE) · [Licence](Foundations/LICENSE)
