# [Why One More Measurement<br>Is Unavoidable with Lengths Alone](symplectic-tomography.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

Vadim Moldavsky is the corresponding author. Codex provided AI assistance.

## Can you tell which way the arrow leans?

Draw a blue arrow one square to the right. A friend draws a second arrow from the same starting point, then covers it. Its tip is one square up. Its squared length is two. **Does the tip lie to the left or right of where you started?**

Try one step left and one up. Then try one step right and one up. In both cases, Pythagoras gives **1² + 1² = 2**. Squaring the horizontal step erases its sign.

### Spend one more question

Walk along the blue arrow and then follow the hidden one. If the second step leans left, you end up straight above the start. If it leans right, you end up two squares across and one up. Ask for the square of the straight-line distance from start to finish. Which two answers are possible?

![The same two arrow lengths allow a left or right lean. The squared length of the combined walk is one on the left and five on the right.](visualizations/lean.svg)

**One or five.** That third measurement settles the bet. But could we have saved a question by asking for the combined walk *instead* of the second length?

Try it. Suppose the combined walk ends one square up and its squared length is two. Its tip could be one square left or one square right. Subtract the blue step. The hidden arrow could have gone **two squares left** or **straight up**. [Move the tie yourself](dashboard.html#tie).

### Is an extra question always necessary?

The paper asks for the whole table of lengths and angles of a hidden set of paired arrows. Mathematicians store this information in a **Gram matrix**, a table of dot products. For one pair with signed area one, the table has two free numbers. **Any strategy using only squared lengths needs three answers in the worst case**, even if it chooses the second question after hearing the first. Finding one unlucky pair of arrows would only rule out one strategy. The proof has to handle them all.

Now imagine a compass needle making one full turn. An arrow faces the needle when they point at most a right angle apart. That happens for half a turn. How much of that turn do they face it *together*? The left lean gives one eighth. The right lean gives three eighths. Keep the blue length and ask for that exact fraction. It tells you the angle. The fixed area then tells you how long the other arrow is. Two answers suffice. [Try the dial](dashboard.html#plane).

[Research PDF](symplectic-tomography.pdf) · [Illustrated companion](symplectic-tomography-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## From one pair to many

With $g$ pairs of arrows and the standard symplectic pairing, the table has $d=g(g+1)$ free parameters. Squared lengths of labelled walks cost exactly $d+1$ answers in the worst case, even when you can choose the next walk after each reply. An intersection changes the count. Pay once to learn how often two sign tests succeed together. With those probabilities and lengths, $d$ questions fixed in advance suffice. The model counts exact real numbers. The number of observations in a statistical experiment with repeated trials is a separate question.

Both measurement rules are realized inside one numerical absolute shtuka. The [local rank experiment](dashboard.html#shtuka) shows how one intersection can tell us something that all the separate readings miss.

## Check the two readings on paper

Write the blue arrow as $(1,0)$ and the plum arrow as $(b,1)$. The missing sign is the sign of $b$. Each row describes one possible drawing.

| Plum tip | Two squared lengths | Squared length of the sum | Shared fraction of a turn |
|---|---|---|---|
| $(1,1)$ | $1,2$ | $2^2+1=5$ | $135/360=3/8$ |
| $(-1,1)$ | $1,2$ | $0^2+1=1$ | $45/360=1/8$ |

[Compare the two tips](symplectic-tomography-companion.pdf#page=2). [Theorem 5.1](symplectic-tomography.pdf#page=7) handles **every** adaptive sequence of energy questions.

## Why it matters

An experimental design can select its measurements by the desired output. In the following table, an angle means the shared probability for two closed half-spaces at zero. A length can equally be supplied by a single Gaussian tail at one. Labels and exact arithmetic are free.

| Available readings | Exact minimum | Recovered object |
|---|---:|---|
| Squared lengths of integer combinations, or single tails | $d+1$ | The full matrix |
| Lengths and angles on the original vectors | $d$ | The full matrix |
| Angles on the original vectors | $g^2$ | One representative up to reciprocal stretches |
| Angles allowing sums | $d$ | The full matrix |

For example, two pairs require seven energies or six mixed answers. In the [six-energy example](dashboard.html#four) four candidates survive. A seventh walk separates them. The [mixed plan](dashboard.html#decode) instead recovers one missing length at a time and tests whether the readings are even compatible. For fully predetermined energy lists the optimum is $d+1$ for one through four pairs. [For larger sizes](symplectic-tomography.pdf#page=21) the proved bounds are $d+1$ and $d+g$.

### Try the inverse yourself

[Draw one vector on two sheets](dashboard.html#sheets). Work out why a horizontal step on one sheet forces a step on the other. Then [open an envelope](dashboard.html#challenge). Can you predict the squared length of a new walk from just six replies? The [paper worksheet](symplectic-tomography-companion.pdf#page=8) leaves the blanks to you. The [worked solution](symplectic-tomography-companion.pdf#page=10) explains which symmetry fills each one. The [three-pair puzzle](symplectic-tomography-companion.pdf#page=13) shows why the order of reconstruction matters.

Now [try two shadows of four fifths](dashboard.html#tilt). Keep both numbers. Change the angle between the first two arrows. Why can a pair of impossible readings become possible?

Take [one table by two routes](dashboard.html#workbench). In the first run, six energies leave two candidates on the tilted grid. Choose a seventh walk using their predictions. In the second run, start again with six local ranks. Check the sum you never bought. The [energy decoder](src/python/reconstruction.py) reproduces both cases from named readings. See [how the calculation works](src/python/README.md) for its rational arithmetic limits.

In **Bring six readings** at the [workbench](dashboard.html#workbench), cover the frame and try the trials below. Transfer the coefficient in $S=A^{-1}B$. Copying $B_{12}$ into $B_{21}$ already fails on the first row. The arithmetic and [the two setters](symplectic-tomography.pdf#page=25) let you check both routes independently.

| Six energies in order | Remaining squares | Prediction for the seventh walk |
|---|---|---|
| 1, 2, 5, 4, 6, 9 | 1 and −7 | 7 or 3 |
| 1, 2, 5, 7, 6, 11 | 4 and −4 | 12 or 4 |
| 1, 2, 5, 2, 6, 11 | −1 and −9 | Reject both branches |

## Construction algorithm

Start with [the derivation from the marked copy](symplectic-tomography.pdf#page=18). Keep the hidden frame covered. Follow [the two procedures](symplectic-tomography.pdf#page=19) and [the full calculation](symplectic-tomography.pdf#page=20) in parallel. In the energy run predict which branch dies before looking at column one. In the mixed run replace just the fourth reply, 1/3, by 1/6. Which prediction changes sign? Check your steps against [candidates and separator](src/python/reconstruction.py) and [decode](src/python/reference.py).

## What the shtuka contributes

Look inside one numerical absolute shtuka $\Omega'$. A height selects a subspace from a filtration. At any prime $p$, we can read its size as a local rank. We construct a marked Euclidean space of filtrations in this same object for each $g$. Every positive symplectic Gram matrix of order $2g$ occurs as the table of some hidden basis there.

1. Fix the space and its pairing. The labels are known. Directions, coordinates and subspaces are hidden. The device forms a named combination, using opposites within the chosen space and twice the midpoint for addition. This preparation is free.
2. Either take a single cut at height one, or form **one rational intersection** of two zero cuts. Only then specialize the result at $p$. Read the first relative index. This costs one answer.
3. A single positive cut measures a length. The intersection measures an angle. The same transcripts can be simulated in both directions, so **both** the upper and lower bounds transfer. Even varying the prime after every answer gives no advantage.

In the [four-step experiment](dashboard.html#shtuka), change the height, the prime and the lean. Watch which changes move the two dots. Both drawings give the same two individual rank curves. One intersection separates them. The slider lets you try 25 heights at primes 2, 3 and 5. [Corollary 10.5](symplectic-tomography.pdf#page=17) covers all real heights and all primes. The [companion](symplectic-tomography-companion.pdf#page=12) explains the two records on paper.

The matrix results stand independently. [Appendix A](symplectic-tomography.pdf#page=22) gives the probability calculation including arbitrary thresholds. The arithmetic theorem concerns this marked family, with this choice of allowed tests. It does not select a canonical marking or bound every possible experiment on the object. A [labelled frequency](symplectic-tomography.pdf#page=18) known to be $4\pi^2$ times an energy gives the energy upper bound on a promised subclass of Jacobians. Restricting the class may reduce its measurement cost.

## What was known and what changes here

| Earlier work | Connection to this question | Where to read |
|---|---|---|
| [Dirksen, Maly and Rauhut, version 2, equation (6)](https://arxiv.org/abs/2104.01280v2) | The classical Gaussian arcsine law recovers sign correlations. Here a chosen joint probability is an exact scalar input. | [Calibration and comparison](symplectic-tomography.pdf#page=3) |
| [Heinosaari, Mazzarella and Wolf, version 3, Proposition 6](https://arxiv.org/abs/1109.5478v3) | A fixed tomographic map on a compact prior set leads to an embedding problem. We impose no continuity on the choice of the next label. The last quadratic question has a global obstruction on a surviving set. | [Adaptive lower bound](symplectic-tomography.pdf#page=7) |
| [de Gosson, version 2, §3.3](https://arxiv.org/abs/2312.14823v2) | Partial covariance data along Lagrangian directions motivate recovery questions. Here the first block together with a normalized triangle of the cross block suffices. A strict inequality tests each column. | [Analytic inverse](symplectic-tomography.pdf#page=9) |
| [Parthasarathy and Sengupta](https://arxiv.org/abs/1504.07054v1) and [Kumar, Sengupta and Arvind](https://arxiv.org/abs/2004.06649v2) | Their resources include transformations and particle or photon counts. The budgets above concern labelled scalar queries. | [Observation models](symplectic-tomography.pdf#page=3) |

[ULAM.AI, Definitions 5.2–5.3 and Theorem 5.6(iii)](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf) describes the numerical object and prior existence. Our [arithmetic input](src/lean/AbsoluteShtuka/Results/Construction.lean) uses the [earlier Lean proofs of Alpöge, Anonymous and Claude](https://math.mit.edu/~drew/alpoge-anon-claude/) in the supplied libraries. The contribution here is the sharp cost comparison, its inverse with an exact response domain, and the construction of a family in that object realizing both experiments. Historical priority for the comparison remains unassessed.

## Technical abstract

How many measurements determine the table of inner products of a hidden symplectic basis? If we ask for lengths of labelled combinations, even the best adaptive strategy needs one answer more than the number of free parameters. A device that takes an intersection before reporting a local rank can save that answer with the entire list fixed in advance.

For positive symplectic Gram matrices of order $2g$, put $d=g(g+1)$. The deterministic minimum for exact quadratic readings is $d+1$. The lower bound allows real directions and the upper bound uses integer directions. Fixed lists attain it for $1\le g\le4$. In one numerical absolute shtuka $\Omega'$ we construct a marked family realizing every such matrix. At any prime, a positive cut measures length and a joint zero cut measures angle. On the original columns, $g$ lengths and $g^2$ angles give optimal analytic coordinates with an explicit image. Angles alone determine the class under reciprocal pairwise rescaling. Allowing sums restores the full table in $d$ answers. We prove the bounds and their arithmetic realization in Lean.

**Start with [Theorem 1.2](symplectic-tomography.pdf#page=2) for the sharp counts and [Theorem 10.4](symplectic-tomography.pdf#page=17) for their realization in one absolute shtuka.**

1. [Keep a branch alive](symplectic-tomography.pdf#page=6). Hold a positive-dimensional family of possibilities. One last energy still admits a collision.
2. [Limit and separate the candidates](symplectic-tomography.pdf#page=8). A particular fixed prefix leaves at most two choices per column. A single integer direction distinguishes the finite set.
3. [Recover columns from right to left](symplectic-tomography.pdf#page=10). Signed normalized entries determine a unique length from a positive remainder. The [rim of the disk](dashboard.html#disk) shows why the strict inequality matters.

## Proof and computation

| Claim | Lean entry point | Companion check |
|---|---|---|
| [All four minima](symplectic-tomography.pdf#page=2) | [budgets](src/lean/SymplecticTomography.lean) on the full positive symplectic model | [Plane collisions](dashboard.html#tie) illustrate the adaptive obstruction. |
| [Theorem 5.1](symplectic-tomography.pdf#page=7) and [Theorem 6.1](symplectic-tomography.pdf#page=8) | [energy_lower](src/lean/SymplecticTomography/EnergyLower.lean) and [energy_upper](src/lean/SymplecticTomography/EnergyUpper.lean) | [exhaustive Rust search](src/rust/controls/README.md) and [Rust walks](src/rust/README.md) check the two-pair examples. |
| [Theorem 7.1](symplectic-tomography.pdf#page=9) | [Mixed.global_coordinates](src/lean/SymplecticTomography/Chart.lean) for raw probabilities and [Mixed.dict_image](src/lean/SymplecticTomography/Raw.lean) for decoded data | [Python reconstruction](src/python/README.md) tests non-diagonal first blocks, vanishing prefixes and invalid inputs. |
| [Theorems 8.1 and 8.2](symplectic-tomography.pdf#page=11) | [original_optimal](src/lean/SymplecticTomography/Original.lean) and [sum_optimal](src/lean/SymplecticTomography/Sums.lean) | [The changing sum](dashboard.html#ruler) restores the missing ratio. |
| [Corollary 9.3](symplectic-tomography.pdf#page=14) and [Table 1](symplectic-tomography.pdf#page=14) | [small_optimal](src/lean/SymplecticTomography/FixedDesigns.lean) for $1\leq g\leq4$ and [the certificates](src/lean/SymplecticTomography/Checked.lean) | [Exact arithmetic](src/python/certificates.py) and [a second inverse](tests/test_calculations.py) verify the [directions](tests/data/designs.json) and both energy error scales. |
| [Lemma 10.1](symplectic-tomography.pdf#page=16) and [Lemma 10.2](symplectic-tomography.pdf#page=16) | [Build the flat](src/lean/SymplecticTomography/MarkedPaths.lean), [form labels](src/lean/SymplecticTomography/NamedWalks.lean) and [identify the local index](src/lean/SymplecticTomography/FiltrationRanks.lean) | The [common probability model](src/lean/SymplecticTomography/Ambient.lean) evaluates a pair at any two heights. |
| [Theorems 10.3 and 10.4](symplectic-tomography.pdf#page=17) | [Transfer](src/lean/SymplecticTomography/Marked.lean), [actual inputs](src/lean/SymplecticTomography/ShtukaExperiment.lean) and [one witness at all primes](src/lean/SymplecticTomography/ShtukaTomography.lean) | [Prime choices and fixed lists](src/lean/SymplecticTomography/FirstLayer.lean) and the [local rank experiment](dashboard.html#shtuka) |
| [Corollary 10.5](symplectic-tomography.pdf#page=17) | [Marginals](src/lean/SymplecticTomography/Marginals.lean) and [IndividualRanks](src/lean/SymplecticTomography/IndividualRanks.lean) | [The complete profiles](symplectic-tomography-companion.pdf#page=12) agree and the intersection ranks differ. |

See the [Lean guide](src/lean/README.md) for hypotheses, dependency paths and licences. The [bibliography](symplectic-tomography.pdf#page=26) gives sources and versions. The computations illustrate the proof and test implementations. Bounds in energy units concern differences between two valid energy lists. They need not be tight and do not imply a uniform bound in raw probabilities.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally after extraction. Keep the PDFs beside it. Browser source previews may disable scripts. Some PDF viewers ask for permission to open local links. The companion also prints page numbers.

The [instructions](tests/README.md) describe the dependencies for GNU/Linux, Python 3.12 with [pinned packages](tests/requirements.txt), Chromium, Rust with Cargo, and [Lean 4.37.1](src/lean/lean-toolchain) with [pinned Mathlib](src/lean/lake-manifest.json). Use the [local verification script](src/verify_results.sh) from this directory. Choose one command. For calculations and browser tests without compiling Lean use the quick check. For a full local verification including Lean omit the flag.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

Expect an exact match for 90 rational examples with one through nine pairs. For one through forty pairs all three floating-point checks require maximum entry error below $10^{-10}$ on the supplied cases. The driver checks the two PDFs, all five experiment tables and the offline controls. It builds the proofs in a fresh directory, audits dependencies and replays both imports with the kernel. Every requested stage must pass. The script prints the location of `stages.tsv` and the logs in your user cache.

For both routes on the tilted table run `python3 -IB src/python/reconstruction.py`. For the larger mixed examples use `python3 -IB src/python/reference.py`. For the finite certificates run `python3 -IB src/python/certificates.py`. These three commands use Python alone. The [browser notes](visualizations/README.md) specify the inputs and units for each scene.

### Formal verification report

Each run prints **FORMAL VERIFICATION REPORT** and writes `formal-verification.txt` beside `stages.tsv`. `PASS` identifies a completed check. `FAIL` gives its diagnostic. `SKIP` explains why the check did not run. Find individual records under `checks/` and inspect the cited logs. A failed check or missing required evidence produces a nonzero exit. An abrupt process kill may leave only partial records.

Only a complete default or `--lean` run can issue **FORMAL VERIFICATION PASSED**. The driver validates nine exits and log digests, the input manifest and the two axiom tables against Lean output. See `lean/core/axioms.tsv` and `lean/reader/axioms.tsv` for declaration details. A successful `--quick` run reports **FORMAL VERIFICATION SKIPPED**. Its source scans cannot certify proof dependencies. Review the match between the formal statements and the paper separately.

## Subject classification

- **Primary Subject** `math.SG` — Symplectic Geometry
- **Secondary Subjects** `math.RA` — Rings and Algebras · `math.OC` — Optimization and Control
- **[MSC2020](https://msc2020.org/)** Primary `15A29` · Secondary `15B48`, `68V20`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/symplectic-tomography>\
**Website** <https://vasja34.github.io/preprints/math-pure/symplectic-tomography/>

```bibtex
@misc{Moldavsky2026SymplecticTomography,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Why One More Measurement Is Unavoidable with Lengths Alone. Symplectic Tomography from Local Ranks in an Absolute Shtuka},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 21 December 2026. Codex is credited for AI assistance}
}
```

For the [companion](symplectic-tomography-companion.pdf) cite *Which Way Does the Arrow Lean?* with its page number, the same credits and date. The ORCID belongs to Vadim Moldavsky. Codex provided AI assistance with exposition, formalization, computation and verification. Send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) with a page, declaration or reproducible input.
