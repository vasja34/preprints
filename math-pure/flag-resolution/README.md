# [One Grid Forces Unbounded Dimension<br>for the Flat Gaussian Flag Table](flag-resolution.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## How rarely can the machine use a large tray?

A machine picks a hidden tray at random. Turn the dial from 2 to 1 to 0. Each turn can reveal more marks, at most one per slot. The tray stays the same for the three readings. You are told the exact long-run averages of the **fraction** of slots showing a mark. They are 1/12 at 2, 1/4 at 1 and 1/2 at 0.

Here are three rules for every run.

1. The second count is at least twice the first.
2. The last count is at least the sum of the first two.
3. At least half the tray must remain empty.

One mark on a tray of four once every three runs would give the first average exactly. Can you finish such a run? Call any tray with six or more slots large. Predict the smallest possible fraction of runs that use a large tray. Then replace the first average by 1/16. Could it be 1/6 if both other averages stayed fixed?

![The dial drops from 2 to 1 to 0. The third visible mark crosses the halfway divider on a tray of four. It fits on a tray of six.](visualizations/opening.svg)

Read down each column. A starting mark forces at least two marks, then three. This rules out four slots and even five. With two starting marks you need at least twelve slots. In general **the starting fraction is at most 1/6**. It is zero on every small tray. So the chance of a large tray must be at least (1/12) ÷ (1/6) = **1/2**.

Can that bound be attained while keeping the other two averages? Put six tickets in a bag. Pick one at random, use the tray indicated and put the ticket back.

| Slots | Counts at 2, 1, 0 | Fraction at 2 | Fraction at 1 | Tickets in six | Tickets in eight for the changed case |
|---|---|---|---|---|---|
| 2 | 0, 0, 1 | 0 | 0 | 1 | 1 |
| 4 | 0, 1, 2 | 0 | 1/4 | 2 | 4 |
| 6 | 1, 2, 3 | 1/6 | 1/3 | 3 | 3 |

At setting 1 the six tickets give (2 × 1/4 + 3 × 1/3) ÷ 6 = 1/4. At 0 every tray is half full. Three tickets out of six use a large tray, so one half is the **minimum**. The averages need not tell us the actual frequency. For instance, doubling every tray and all its counts preserves every fraction.

With eight tickets read the last column. The first average becomes 1/16 and the minimum falls to 3/8. A first average of 1/6 is impossible. Doubling would force a second average of at least 1/3, above 1/4. [Try another fraction](dashboard.html#tickets) or [work through the construction](flag-resolution-companion.pdf#page=2).

## What we found

In the paper a slot represents one dimension. We know averages of the fractions of space shared by up to three subspaces. On the flat Gaussian table, one mixture of finite spaces can answer every question on a fixed grid exactly. Any such mixture must use arbitrarily large dimensions. We find how rarely it can do this, to leading order. Every finite list admits a bounded solution. These conclusions require the specified joint readings. The single averages alone would leave the growth rules unjustified.

[Research paper](flag-resolution.pdf) · [Illustrated companion](flag-resolution-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## From three rules to a dimension bound

A flag is a nested family of subspaces. As the threshold goes down the subspace can grow. A run chooses three flags on one finite space. The law of the run must be fixed before the question. Divide each intersection dimension by the dimension of that space before averaging.

The [two joint questions](dashboard.html#counts) charge what is missing from the growth rules. In the tray exercise the average excess in each test is zero, so the rules hold with probability one. In the Gaussian problem the excess can be positive. Keeping the counts integral **until after** charging each violation is what makes a rare large dimension detectable.

* At thresholds −1, 0, 1 even all 63 readings can be met with at most four dimensions. [Vary the mixture](dashboard.html#window) and see which intersection changes.
* Add −2 and 2. The two additions 1 + 1 and 1 + 2 charge the same tail Q(3), although 3 is never queried. Every matching law gives dimension six or more with probability at least 6[Q(2) − 2Q(3)], greater than 11.94%. [Set the tolerance to 1,000 millionths](dashboard.html#grid). The test still forces over 1%. Reset and try a larger tolerance. A zero bound means the test alone has lost its force.
* With a hard cap and all real thresholds, repeated cuts can move together. [Count the shared jumps](dashboard.html#phases) and [compare two guarantees](dashboard.html#budget). The optimum error decays like the inverse square of the cap. Its exact leading coefficient remains open.
* With a budget of observations [change the placement](dashboard.html#placement). At six cells move 25% and recover the shares in [Figure 3](flag-resolution.pdf#page=20). A small total change can still spoil the leading cost along a sequence of finer partitions.

## Construction algorithm

[Derivation](flag-resolution.pdf#page=5) · [Construction Algorithm](flag-resolution.pdf#page=5) · [Worked examples](flag-resolution.pdf#page=22) · [Cost and precision](flag-resolution.pdf#page=21)

1. Start with the threshold spacing and the target table. No hidden subspaces are supplied. Take the drops of the single profile between consecutive nonnegative grid points. Take differences of those drops. Multiply the kth such difference by 2k, starting at k = 1, to find the probability of a row of size 2k.
2. In a row, put one score halfway across every grid cell from −kh to kh. Count the scores strictly below each chosen threshold. Subtract these losses from the size of the row, replace negative results by zero, divide by the size, then average. Polynomial vanishing conditions realize these ranks over any chosen field.
3. The fourth argument of a triple is the negative sum of its cuts. On a grid it stays in the grid. This is why the same weights work for all the joint readings. For an arbitrary finite list of real cuts, step 4 gives an exact finite mixture. To approximate all real thresholds under a cap, use the random construction of step 5. Choose the resolution once for the entire run.

Run this small exact example from the extracted directory. Python prints the three weights, the two additions and the probability of a large tray.

```bash
python3 -IB - <<'PY'
from fractions import Fraction
from runpy import run_path
r = run_path("src/python/reference.py")
ladder, plan = r["ladder"], r["plan"]
w = ladder(Fraction(1, 16))
print(*(str(t) for t in w), plan(3), w[-1])
PY
```

Expect `1/8 1/2 3/8 [(1, 1), (1, 2)] 3/8`. This calculation uses the finite exercise profile. It does not sample the infinite Gaussian law. The latter uses ideal real probabilities and a terminating search with no deterministic step bound.

## What the absolute shtuka contributes

The motivating observation comes from three signed paths in a four-letter experiment for the absolute shtuka Ω′. The important datum is the **extra term in the triple reading**. It gives the exact mean penalty for every addition in the test. Matching only the pairs leaves that penalty unspecified. We take the flat table as an explicit input. These results do not assume that a full arithmetic object exists or that every candidate must produce the flat table.

## What was known and what changes here

| Earlier result | What it supplies | Question treated here |
|---|---|---|
| [Rodgers, Theorem 25.2](https://zenodo.org/records/25282862) | A bound on the three-cut defect under structural hypotheses | What does the explicit equality table cost to realize? |
| [Brox, flat triples, §§2–4][flat] and [CP107-R, §2][osculation] | The Gaussian cell law, polynomial strings and the limiting radius mixture | Can a law of ordinary finite flags match an infinite grid exactly? What tail is necessary? |
| [Jankowski and Wellner, (1.1)–(1.2)](https://arxiv.org/abs/0910.3221v1) | Discrete uniform mixture weights | Why do the same weights work on triples? |
| [Pagès and Wilbertz, (9) and Theorem 2](https://arxiv.org/abs/1010.4642v2) | Stationary randomized quantization and second-order estimates | How much does a moving corner cost when the same threshold occurs twice? |

[flat]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a2dac12d2334279304c16b7b2ff3ab3bec0abee5/research/intrinsic-comparison/flat-triples.md
[osculation]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a2dac12d2334279304c16b7b2ff3ab3bec0abee5/research/intrinsic-comparison/uniform-powers-and-wronskian-ranks.md

Our earlier notes contained the lattice mixture, the quadratic order and the placement limit. The [comparison with earlier work](flag-resolution.pdf#page=2) separates those from the tail equivalent, the exact three-cut region, the comparison of threshold sets, the strict improvement by mixing and the stability criterion. The [references](flag-resolution.pdf#page=24) give precise locations. The proofs here derive the required formulas from the definition of the target. They do not import a Gaussian equality theorem about the absolute shtuka. Historical priority beyond the sources compared is unresolved.

## Technical abstract

A finite mixture of triples of flags can reproduce any finite part of the flat Gaussian table arising from the absolute shtuka problem. Each entry is a mean normalized intersection dimension. A single probability law on finite flags can match every query on \(h\mathbb Z\) for fixed \(h>0\), yet every such law must use arbitrarily large dimensions. One grid detects what finite tests miss. Addition chains show that the infimum probability of dimension at least \(2(k+1)\) is asymptotic to \(2(k+1)Q(kh)\) as \(k\to\infty\), where \(Q\) is the standard normal upper tail. One explicit law attains this asymptotic. At \(-h,0,h\) we determine the joint range of two dimension tails and identify the frequency of an exceptional intersection on the efficient boundary. Under a cap \(D\) the optimal uniform error over real thresholds has order \(D^{-2}\), even with exact singles and pairs. We compute the leading error of one fixed dimension rule. Mixing dimensions lowers the asymptotic upper bound to \(63/64\) of that value. For a prescribed test of mean reciprocal dimension with \(6n\) entries, we characterize asymptotically optimal placements by squared discrepancies of cell masses.

**[Theorem 9.1 on page 8](flag-resolution.pdf#page=8)** gives the main tail comparison. [Construct one law](flag-resolution.pdf#page=7), [charge an addition chain](flag-resolution.pdf#page=8) and [compare neighboring Gaussian tails](flag-resolution.pdf#page=8). The estimates squeeze the infimum and the probability under the constructed law to the same leading term. The spacing stays fixed in this limit. On a dense set of thresholds [no exact law exists](flag-resolution.pdf#page=18).

## Proof and computation

The [proof index](src/lean/results.csv) matches printed locations to Lean names and source lines. The [guide to hypotheses](src/lean/README.md) covers the two imports and the distinction between sufficiency and necessity.

| Printed result | Lean source | What it proves | Finite check |
|---|---|---|---|
| [Fixed grid](flag-resolution.pdf#page=8) | [Tail](src/lean/FlagResolution/Tail.lean) | Ordinary finite draws, no uniform cap, precise equivalent | Compact profile and binary addition plans |
| [Three cuts](flag-resolution.pdf#page=11) | [Region](src/lean/FlagResolution/Region.lean) and [Reveal](src/lean/FlagResolution/Reveal.lean) | Necessary region, realization on any field, identifiable frequency on the efficient segment | Equation ranks for every query over three fields |
| [A smaller upper coefficient](flag-resolution.pdf#page=17) | [Improvement](src/lean/FlagResolution/Improvement.lean) | Strict asymptotic gain against the particular fixed rule, with one choice per draw | Exact phase enumeration, repeated cuts and a rejected resolution |
| [Efficient placements](flag-resolution.pdf#page=20) | [Optimal](src/lean/FlagResolution/Optimal.lean) | A limit and a converse for the specified 6n observations | Nine placements by independent series and quadrature |
| [Tray exercise](flag-resolution.pdf#page=22) | [Reader](src/lean/FlagResolution/Reader.lean) | Optimum on the entire lattice for 0 ≤ u ≤ 1/8, and a failed input | Weights, means and all short triples in the lab range |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. It includes its own illustrations, code and initial tables. With scripts disabled follow the static calculations. The [lab guide](visualizations/README.md) gives accepted inputs, numerical precision and limits.

From this directory, use Bash, Python 3.11 or later, Chromium, Rust with Cargo, rustfmt and Clippy. A full check also uses Lean 4.37.1, Lake, leanchecker and pinned Mathlib. See the [tested commands and dependencies](tests/README.md) and [native comparison](src/rust/README.md).

```bash
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The reference produces 42,756 records. The driver compares every byte with an independent Rust computation. See [Computational verification](flag-resolution.pdf#page=23) for ranges and units. Quick mode runs source, calculation, browser and report checks and explicitly skips formal verification. The full run also performs a clean proof build and two fresh kernel replays. The only allowed foundations are `propext`, `Classical.choice` and `Quot.sound`.

Read the final report on the terminal or in `formal-verification.txt` next to `stages.tsv` in the printed run directory. Each PASS has a check and a log. A FAIL includes a diagnostic, preserves partial results and exits nonzero. A SKIP explains the mode or missing prerequisite. Full success ends the report with `FORMAL VERIFICATION PASSED`. Proof checking covers the formal statements. It does not certify the software, attribution or applicability of the model.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.RA` — Rings and Algebras · `math.CA` — Classical Analysis and ODEs
- **[MSC2020](https://msc2020.org/)** Primary `60E05` · Secondary `15A03`, `41A25`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/flag-resolution>\
**Website** <https://vasja34.github.io/preprints/math-pure/flag-resolution/>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *One Grid Forces Unbounded Dimension for the Flat Gaussian Flag Table*. Research manuscript, 29 December 2026. Companion *The Cost of One More Threshold*. Codex provided AI assistance. Send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) · [ORCID](https://orcid.org/0009-0003-6223-4785).

```bibtex
@misc{Moldavsky2026FlagResolution,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {{One Grid Forces Unbounded Dimension for the Flat Gaussian Flag Table}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research manuscript. Codex provided AI assistance}
}
```
