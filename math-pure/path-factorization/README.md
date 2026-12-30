# [When a Triangle Closes Later Than Rare Events Predict —<br>Factorization Through One Path of the Absolute Shtuka Ω′](path-factorization.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can the three sides tell you when the hole disappears?

Hide two fair coins U and V. An independent toss decides whether to tell you if they match. Write ★ for silence, 0 for a match and 1 for a mismatch. Call the report D. If you saw 1, would you bet that U is heads? Would your answer change if V turned up heads as well?

| Hidden UV | 00 | 01 | 10 | 11 |
|---|---|---|---|---|
| Referee silent | ★ | ★ | ★ | ★ |
| Referee speaks | 0 | 1 | 1 | 0 |

Two cases give 1. In only one of them U is heads. Now keep only the column with V heads and report 1. It must be 01, so U is tails. Any two of U, V and D are independent. The third can still tell you something new.

Suppose we charge for explaining the reports. One rule measures what survives all high thresholds at once. The other asks for one schedule of forgetting distinctions among the eight cases. Groups may merge but can never split again. A different schedule for each pair works perfectly. Will one schedule for all three cost exactly what the first rule predicts?

![At the first filling by rank the UVD triangle is filled on the left and the one-path triangle still has a hole on the right.](visualizations/triangle.svg)

## What we found

The triangle stays open longer under the one-schedule rule. This difference survives even if the schedule can use arbitrarily many extra independent coins. With the referee always speaking, the same mismatch calculation works and both rules fill the triangle immediately. Pairwise information alone cannot tell the two cases apart in the normalized geometry. The proof separates a measured event from its best explanation by a single path. It gives a lower bound for the delay, leaving the exact times open.

[Research PDF](path-factorization.pdf) · [Illustrated companion](path-factorization-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## Try it on paper

The time for a common score c is 1/c² − 1. Every edge has score 1/√2, hence time 1. Write R for the exponential cost obtained from the common cut. The measured time is R − 1.

| Third report | All edges | Measured face | One-path face |
|---|---|---|---|
| Always give parity | 1 | 1 | 1 |
| Give parity on heads | 1 | greater than 4/3 | strictly later, at most 5/3 |
| Report the referee's coin | 1 | 2 | 2 |

For the middle row pick the difficult boundary pairing k = 0.42. Hide the answer a second time when seven independent bits are all zero. Of 512 speaking cases, 4 more now go silent. The bracket in the gain estimate is 0.08 × 7/2 − 0.25 = 0.03. Multiplying by 0.48/128 gives **0.0001125**. With six bits the bracket becomes −0.01 and this estimate stops certifying improvement. The other construction covers this boundary too. This is a gain in a norm argument. The final time bound is smaller.

## Construction algorithm

[Derive the test](path-factorization.pdf#page=5) · [Build it](path-factorization.pdf#page=7) · [Check it](path-factorization.pdf#page=8) · [Work a complete example](path-factorization.pdf#page=13)

For m original unit paths with positive common score choose a separation ε in (0,1]. Use an input height at least 32(√(2 log(2m)) + 2)/ε². Measure the common rank p. Enumerate normalized original merger arrays on the paper's grid. A single probe level comes from the reported rank. For each probe measure the overlap y. Keep the first with twice the reported y at least the reported p. Each error must be at most p/8. Reject only after exhausting the list. If the required precision is missing, withhold the decision.

The [noisy probe](dashboard.html#noise) lets you try both extreme errors and a tie. On two letters with one positive input at height 128 the normalized overlaps are 0 and 1. Reverse the input to swap the two. Give both signs as inputs and the common positive cut has rank zero. The logarithm is unavailable. The exact decision assumes the optimal unit direction is an original path or at least ε away from all original unit paths. Without that promise use the bounds in [Theorem 7.1](path-factorization.pdf#page=8).

## Why it matters

A persistent cycle can have two death times on the **same** measured family. One can read a cost from joint ranks and still lack a single nested record meeting that cost. This gives a concrete test of when a topological summary loses information about how observations are made. The finite test counts calls to a rank oracle. Estimating tiny ranks from ordinary samples is a separate problem.

## What the shtuka contributes

The [simultaneous copy law](path-factorization.pdf#page=4) transports entire families of flags. Independent blocks yield a two-copy equation, and the measured lattice supplies the cuts. This gives the hull direction and the probes the required two-flag laws without postulating a joint scalar normal vector. The [entropy comparison](path-factorization.pdf#page=3) lets one freeze an arbitrary auxiliary word at controlled cost. Without that bound a succession of larger alphabets could evade an obstruction on eight letters.

## What was known and what changes here

| Precedent | Its role | Additional assertion here |
|---|---|---|
| [ULAM.AI, Definitions 2.6 and 4.1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf), [Moldavsky, §§2–3 and 5.1](https://github.com/vasja34/preprints/blob/6b44283926756029db8532364c091d21eb0c15e1/math-pure/absolute-shtuka/absolute-shtuka.pdf) | Marking, product and copy laws | Read the unrestricted cost from one meet of many cuts |
| [Rodgers, A16.1, A16.2 and A195.1](https://doi.org/10.5281/zenodo.25282862), [Brox, AP-007.23h §3](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/b8ddc360c0d1f6f7bbd5429804d5a378641b69da/research/foundations-rebuild/isometry-on-the-geodesic-hull-of-the-scores.md) | Information bounds and synchronous geometry | A reverse bound depending on the target alone, followed by descent to the original alphabet |
| [Adler, Moldavskaya and Samorodnitsky, 2014](https://arxiv.org/abs/1204.0206) | Excursions and minimum energy for Gaussian fields | Compare a lattice meet and one path even without a scalar joint law |
| [Chowdhury and Mémoli](https://arxiv.org/abs/1608.05432), [James and Crutchfield](https://arxiv.org/abs/1609.01233) | Witness relations and dependencies missed by simpler statistics | A strictly longer interval despite exact agreement on every proper face |

See [the comparison](path-factorization.pdf#page=2). Priority beyond the comparisons made here remains unresolved. Pairwise independence with joint dependence is classical.

## Technical abstract

Three tests can be independent in pairs and still resist a single explanation. In the rational filtration geometry of the Absolute Shtuka Ω′ we compare two times for a simplex to appear. Its vertices are a finite, nonempty list of unit paths admitting a positive common score. One comes from the decay of a measured intersection at high levels. The other requires factorization through one nested chain of partitions. We prove that the times agree exactly when the nearest direction of the closed hull already comes from a path on the original finite alphabet. A quantitative descent estimate is uniform over all finite independent auxiliary words. We derive the decay rate from two-flag laws and give a finite rank test at one prescribed input height under a separation promise. Three fair bits suffice for strict failure. Every edge has the predicted time, yet the triangular hole persists longer than the joint decay rate predicts. The argument uses the entropy comparison for marked paths. It requires no simultaneous scalar Gaussian model for the inputs.

**Theorem 4.1 on [page 4](path-factorization.pdf#page=4)** identifies the two times. First project onto the [closed hull](path-factorization.pdf#page=3). Then [freeze one auxiliary section](path-factorization.pdf#page=6). Finally use [fixed-support closure](path-factorization.pdf#page=7) to turn arbitrarily close witnesses into one original path. [Theorem 10.1](path-factorization.pdf#page=10) and [Corollary 10.3](path-factorization.pdf#page=12) give the strict example and quantitative delay.

## Proof and computation

| Printed claim | Formal source | Scope and cross-check |
|---|---|---|
| Rate and equality | [Measurement.lean](src/lean/PathFactorization/Measurement.lean) | `absolute_rate` on the numerical object, `path_factorization` assumes [TransportLaw](src/lean/PathFactorization/Omega.lean) |
| One-height decision | [RankData.lean](src/lean/PathFactorization/RankData.lean), `one_height` in Measurement | Cover and certified errors are inputs. [Vary all error signs](dashboard.html#noise) |
| Masked delay above 10⁻²⁷ | [Delay.lean](src/lean/PathFactorization/Delay.lean), [Edges.lean](src/lean/PathFactorization/Edges.lean) | `Mask.Experiment`, transport and independent-pair data. [Vary the witnesses](dashboard.html#branch) |
| From bits to hypotheses | [Article](path-factorization.pdf#page=9), [Python](src/python/reference.py), [Rust](src/rust/README.md) | Printed derivation and independent finite checks. The homology interpretation, mesh construction and complexity are also on paper |

[Proof scope and licences](src/lean/README.md) · [Browser sources](visualizations/README.md) · [Checks and evidence](tests/README.md)

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `python3 -IB src/python/reference.py` enumerates 4140 partitions, 14 invariant, and one entropy exception. The standalone calculation usually skips the Rust comparison. The driver builds both controls and checks every invariant tag, all 16 truth tables and 11 erasure counts.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.MG` — Metric Geometry
- **Secondary Subjects** `math.AT` — Algebraic Topology · `math.PR` — Probability
- **[MSC2020](https://msc2020.org/)** Primary `51F30` · Secondary `60G15`, `55N31`, `94A17`, `68V20`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/path-factorization>\
**Website** <https://vasja34.github.io/preprints/math-pure/path-factorization/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *When a Triangle Closes Later Than Rare Events Predict — Factorization Through One Path of the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026path,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {When a Triangle Closes Later Than Rare Events Predict --- Factorization Through One Path of the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
