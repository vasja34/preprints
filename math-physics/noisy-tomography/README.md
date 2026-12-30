# [Stable from Every Pure Signal, Unstable Between Noisy Readings<br>Convex Tomography on a Marked Absolute Shtuka](noisy-tomography.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## How far can a tiny swap move the answer?

Two arrows u and v are hidden. A meter estimates their squared lengths in windows A and B. Window S estimates the squared length of the arrow u + v. A calculator uses all three readings to fit a table of lengths and angles. It balances agreement with the meter against a score that favors pure signals. If A and B differ by 0.05 and we swap them, will either fitted squared length move by more than 0.05? Make a guess.

Try 2.5, 2 and 3. In this example the fitted arrows meet at a right angle. We can check that guess with two subtractions and two divisions.

![For S equal to three, subtract 2.5 and 2. The gaps are one half and one. Their reciprocals are two and one, which add back to three.](visualizations/exchange.svg)

The gaps from S are 1/2 and 1. Turn each fraction upside down. The answers 2 and 1 add to 3, so they pass the check. Swap 2.5 and 2 and the answers swap too. A change of 0.5 in each of the first two windows moved each answer by 1.

Now try 29.95, 29.90 and 30. The gaps are 1/20 and 1/10. Flipping gives 20 and 10. The change in one window is just 0.05, yet the change in its answer is ten. Why does the meter allow this? Can we trust the calculation if one of the two records is exact?

## What we found

For this calculator at its critical setting, two noisy records can be as close as we please while their fitted readings move arbitrarily far apart. Each record still has exactly one best table of squared lengths and dot products. If one record comes from an undisturbed signal satisfying the purity equation, the fitted readings move by at most twice the original change, measured in Euclidean distance. A guarantee against the true signal can coexist with extreme sensitivity between two experiments.

[Research PDF](noisy-tomography.pdf) · [Illustrated companion](noisy-tomography-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## Try it on paper

Write a and b for the squared lengths and c for the dot product. A pure signal satisfies ab − c² = 1. The fitted table (a, c, b) may miss this condition. The third fitted number is a + b + 2c. At penalty one, the two reciprocals give a and b precisely when both gaps are positive and the reciprocals add to S. In that case c = 0. Predict the outcome before reading the last column.

| Readings (A, B, S) | Check | Conclusion |
|---|---|---|
| 1, 1, 2 | 1 + 1 = 2 | This is a pure signal. The windows stay unchanged. |
| 5/2, 2, 3 | 2 + 1 = 3 | The fitted table is diagonal, with determinant 2. |
| 5/2, 2, 4 | 2/3 + 1/2 = 7/6 | The perpendicular guess fails. The unique fit has c ≈ 0.649572. |
| 11/3, 3, 4 | 3 + 1 = 4 | The shortcut works again, with a = 3 and b = 1. |
| 0, 0, 0 | Both gaps vanish | No pure signal gives three zeros. The calculator still returns (2/3, −1/3, 2/3). |

The original triple (5/2, 2, 3) could itself describe two arrows with c = −3/4. The calculator changes it because an exact match to the windows is only one part of its score.

Try the [one-dial experiment](dashboard.html#dial). For S = 4, A = 5/2 and B = 2, the unknown number a + b + c lies in (0, 5]. At dial setting m use the [three-entry rule](noisy-tomography-companion.pdf#page=2) to test a proposed inverse table. Its first entry is 2m − A − S. At 5/2 this is −3/2. Reject it and move right. At 15/4 the trial gives (24/23, 4/23, 16/23). Its sum 44/23 lies below the dial. Keep (5/2, 15/4]. The sum decreases as the dial rises on its valid interval. [The drawing](noisy-tomography-companion.pdf#page=3) and [the proof](noisy-tomography.pdf#page=13) explain the test. Use **Rewind** to make a new prediction.

## Construction algorithm

Read the [derivation](noisy-tomography.pdf#page=4), the [five steps](noisy-tomography.pdf#page=5) and the [worked examples](noisy-tomography.pdf#page=12). Given the public measurement labels, units and measured energies, form the matrix of squared symplectic pairings. For a strict design its inverse gives the critical penalty γ. At or above γ start with the identity, take a quadratic gradient step and replace each eigenvalue by a positive quadratic root. Check the error before returning a prediction. A separate [correction](dashboard.html#iteration) produces a pure table if desired.

A measured rank here is a noisy reading of a Gaussian tail probability. If only ranks are available, first choose scales using the promised error and target factor. For the worked example at factor two, write H if a report in thousandths exceeds 190 and L otherwise. The first high report followed by a low one **in index order** selects the scale. Try changing the reports, removing a crossing and resetting in the [rank experiment](dashboard.html#cuts). A missing crossing in five positions can mean we need a larger block.

Run from this directory with Python 3.11 or newer. The two commands use only the standard library.

```bash
python3 -IB src/python/reference.py cards
python3 -IB src/python/reference.py triple 5/2 2 4 --steps 2
```

The first prints HHL, LLLHL and HHHHL in arrival order, estimates 2, 81/128 and 32/9, then `Verified reports 13`. The second prints `Moment in (5/2, 15/4]` and the three fractions above. The [calculation notes](src/python/README.md) cover precision and other inputs. No finite table of tests establishes a universal guarantee.

## Why it matters

A designer choosing how much weight to give noisy readings needs two different error estimates. For two independent runs with penalty λ above threshold γ, the [optimal global prediction gain](noisy-tomography.pdf#page=9) is λ/(λ − γ). To compare a run with a known pure signal, the bound 2λ/(2λ − γ) remains useful right at the threshold. An inverse estimate restricted to exact data cannot justify extrapolating either guarantee off that set. Both conclusions depend on the chosen loss.

## What the shtuka contributes

A marked numerical absolute shtuka Ω′ supplies the actual observation. A vector names a filtration. Its cut at one has a real-valued local dimension at the first layer, the same at every prime in this experiment. This rank equals the upper tail at one of a centered normal variable whose variance is the energy. That identity converts a question about an arithmetic object into a calibration problem. Without it the energy solver still makes sense, but the guarantee for cuts on Ω′ disappears.

The paired Gaussian chart, the vectors, access to rescaled labels, purity and the rank error bound are supplied. They are not inferred from the unmarked object. The [same-object theorem](src/lean/NoisyTomography/Marked.lean) (line 127) joins the calibration criterion to the constructed witness and its arithmetic and image-rank laws. The [end-to-end result](noisy-tomography.pdf#page=11) passes the calibrated values to the solver.

## What was known and what changes here

| Precedent | Use and difference | Where to check |
|---|---|---|
| [ULAM.AI, §§3–5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf), [Alpöge–Anonymous–Claude proofs](https://math.mit.edu/~drew/alpoge-anon-claude/) and [Moldavsky and Codex, Theorem 1.1](https://github.com/vasja34/preprints/blob/7e3becf613dc805632721f4dff26be4e7a24e830/math-pure/absolute-shtuka/absolute-shtuka.pdf#page=2) | The numerical definition and witness are inherited. | [Observation](noisy-tomography.pdf#page=3) |
| [Moldavsky and Codex, Symplectic tomography, §§9–10 and 14](https://github.com/vasja34/preprints/blob/7e3becf613dc805632721f4dff26be4e7a24e830/math-pure/symplectic-tomography/symplectic-tomography.pdf#page=21) | Reuse the rank identity and four designs. The earlier minimization imposes exact equalities. Here the finite penalty accepts inconsistent records. | [Threshold](noisy-tomography.pdf#page=7) |
| [Villegas, §6, (8) and Theorem 4](https://hexagonmath.org/pdf/2612.04888v1#page=7) | Odd iteration, a clipped guarantee and a constrained inverse in a different kernel regime. [Supplement S6, p. 67](https://hexagonmath.org/pdf/2612.04888v1#page=67) gives the √2 upper bound for completion. We show sharpness even on positive inputs. | [Comparison](noisy-tomography.pdf#page=2) |
| [Pan, Zhang, Chen and Preskill, Algorithm 4](https://arxiv.org/pdf/2612.18669v1#page=12) | Odd projection and completion are prior tools. We prove that completion preserves this critical failure. | [Corrected separation](noisy-tomography.pdf#page=10) |
| [Parikh and Boyd, §§4.2 and 6.7.5](https://stanford.edu/~boyd/papers/prox_algs.html) | The proximal step is standard. The explicit geometric and residual estimates here include the critical penalty. | [Iteration](noisy-tomography.pdf#page=8) |

Priority beyond these comparisons is unresolved. Optimal stability over all decoders and the physical sample cost of a rank call remain open here.

## Technical abstract

At a critical penalty, two arbitrarily close lists of positive readings can give arbitrarily distant predictions, even though every list has a unique convex fit. If one list comes from a pure signal, the prediction error is at most twice the change in the readings. We prove both statements for a log-determinant decoder of symplectic energies. On a marked numerical absolute shtuka Ω′ we calibrate these energies from first-layer ranks of unary cuts.

For a fixed strict design the squared symplectic pairings determine an exact penalty threshold. Above it we compute the two optimal global gains. At the threshold the worst Euclidean prediction gain on a ball grows quadratically with its radius. Restoring purity preserves the instability. A spectral iteration has a geometric error bound even at equality. Three raw labels admit exact bisection for rational readings.

For errors bounded directly in the ranks, we identify the exact tolerance for recovering an unbounded one-mode energy within a prescribed factor. At the limiting tolerance even adaptive deterministic queries cannot guarantee a finite answer. The result assumes a paired Gaussian marking and counts unary calls in a real-arithmetic model.

**The central comparison is between [Theorem 7.8, p. 7](noisy-tomography.pdf#page=7) and [Theorem 8.3, p. 9](noisy-tomography.pdf#page=9).** The [rank threshold, Theorem 8.10, p. 11](noisy-tomography.pdf#page=11) is a second, independent statement.

1. [Subtract the stationarity equations](noisy-tomography.pdf#page=7). The inverse difference supplies a nonnegative term. A pure endpoint lets two trace bounds cancel their logarithms.
2. [Dilate in a critical direction](noisy-tomography.pdf#page=9). The inverse terms shrink and the fitted difference grows. This is the obstruction if neither endpoint is pure.
3. [Choose scales before fitting](noisy-tomography.pdf#page=10). At equality, use rational histories to avoid exact contact on every finite branch of a deterministic procedure.

## Proof and computation

| Printed result | Lean entry | Scope and independent check |
|---|---|---|
| [Design](noisy-tomography.pdf#page=4) | [design_threshold](src/lean/NoisyTomography/Design.lean) (line 90), [four_lists](src/lean/NoisyTomography/Lists.lean) (line 53) | Strict design. Compare eight rational intervals with Rust spectral values. |
| [Pure bound](noisy-tomography.pdf#page=7) and [sharpness](noisy-tomography.pdf#page=9) | [pure_gains](src/lean/NoisyTomography/Gains.lean) (line 78), [data_sharp](src/lean/NoisyTomography/Sharpness.lean) (line 12), [energy_sharp](src/lean/NoisyTomography/Sharpness.lean) (line 61) | The optimal constants concern arbitrary pairs above γ. The pure estimate is an upper bound. Try both swaps. |
| [Critical growth](noisy-tomography.pdf#page=9) | [critical_separation](src/lean/NoisyTomography/Boundary.lean) (line 12), [corrected_separation](src/lean/NoisyTomography/Consequences.lean) (line 35) | Positive records, including after pure correction. At scale t ≥ 1 use S = 3t and gaps 1/(2t), 1/t for gain 2t². |
| [Rank threshold](noisy-tomography.pdf#page=11) | [adaptive_obstruction](src/lean/NoisyTomography/RationalAnswers.lean) (line 59) | Deterministic, pointwise finite on the unbounded axis. The transition from rational histories to a running procedure is in the text. |
| [Triple](noisy-tomography.pdf#page=13) | [bracket_error](src/lean/NoisyTomography/Bisect.lean) (line 76) | Real theorem, rational examples. Compare the two implementations on 729 records and 26,244 decisions. |

The [verification scope](noisy-tomography.pdf#page=15) and [proof guide](src/lean/README.md) distinguish the 232 indexed theorems and 76 further declarations from floating-point programs. See the upstream [licence](src/lean/Foundations/LICENSE) and [notices](src/lean/Foundations/NOTICE).

## Reproduce the results

Extract the folder and open [dashboard.html](dashboard.html) directly. All exercises work offline. The fixed worksheet also works with scripts off. For the accompanying tests use [these prerequisites](tests/README.md) and the [public driver](src/verify_results.sh).

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The quick run compares [Python](src/python/README.md) with [Rust](src/rust/README.md), checks the sources and exercises the page. It reports `FORMAL VERIFICATION SKIPPED (--quick)`. A full run also builds the project from fresh objects, checks declaration dependencies against `propext`, `Classical.choice` and `Quot.sound` and replays both roots separately.

Each run prints its directory under `$XDG_CACHE_HOME/absolute-shtuka/noisy-tomography/runs/` (default `~/.cache` for the cache home). Read `formal-verification.txt` beside `stages.tsv`. Each PASS needs its own completed check and log. A FAIL names the diagnosis and causes a nonzero exit. A SKIP names the mode or the missing prerequisite. Partial evidence remains available. Only a validated full or proof-only report can confirm a replay.

## Subject classification

- **Primary Subject** `math.OC` — Optimization and Control
- **Secondary Subjects** `math.IT` — Information Theory · `quant-ph` — Quantum Physics
- **[MSC2020](https://msc2020.org/)** Primary `94A12` · Secondary `90C25`, `81P45`, `15B48`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-physics/noisy-tomography>\
**Website** <https://vasja34.github.io/preprints/math-physics/noisy-tomography/>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *Stable from Every Pure Signal, Unstable Between Noisy Readings — Convex Tomography on a Marked Absolute Shtuka.* Research preprint, 27 December 2026.

```bibtex
@misc{moldavsky2026noisytomography,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Stable from Every Pure Signal, Unstable Between Noisy Readings
           --- Convex Tomography on a Marked Absolute Shtuka},
  year = {2026},
  note = {Research preprint, 27 December. Codex provided AI assistance},
  orcid = {https://orcid.org/0009-0003-6223-4785}
}
```

[Contact Vadim Moldavsky](mailto:vajsa34@gmail.com) · [ORCID](https://orcid.org/0009-0003-6223-4785). Codex GPT-6.3 Astra Max provided AI assistance.
