# [Splitting and Observation: Prescribing the Whole Action<br>Leaves the Leading Cost Unchanged](prescribed-actions.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can a different tree cost you a swap?

A machine has twelve lines. Each line replaces one name by two. You want to exchange two colours while keeping the rules consistent. Your exchange has to work whether the machine splits before or after the substitution. Two machines differ only in how four leaves hang. Would you expect them to allow the same exchange?

![On the balanced tree the circles and squares each travel four steps. On the comb the circles travel four and the squares five.](visualizations/tree.svg)

Count the edges from the top dot. For this pair the exchange works exactly when the circles travel an even total and the squares an odd one. Only the comb passes. Now hang the circles first and second on the comb. Their total becomes $1+2=3$. The squares travel $3+3=6$. The exchange fails.

The [illustrated companion](prescribed-actions-companion.pdf#page=2) derives the test from the twelve lines. The [offline Reader Lab](dashboard.html) lets you move the leaves and ask for a different operation. The [two inclusions in the exchange test](prescribed-actions.pdf#page=12) compare a necessary equation with actual substitutions.

## What we found

Every name costs one line. Shared pieces can be used many times. A builder who knows which operations must survive can preserve the whole list without changing the leading cost of realizing the marked arithmetic alone. The saving holds uniformly for all possible orders in two free integer coordinates with a finite number of residue classes. Requiring different siblings changes the growth rate. The exact number of extra lines needed at a particular size remains open.

## Try it on paper

The mark records classes represented by lists unchanged by one round. In this example they are the even pairs. Sorting the rest by parity gives four bins. Two machines can have the same number of allowed operations on the bins and disagree on the exchange.

| Tree | Circle depths | Square depths | Swap |
|---|---|---|---|
| Balanced ABAB | 2 + 2 | 2 + 2 | No |
| Comb ABAB | 1 + 3 | 2 + 3 | Yes |
| Comb AABB | 1 + 2 | 3 + 3 | No |

At periods 16 and 64 the mark gives 1024 bins. The [specified action](prescribed-actions.pdf#page=12) lets us add four times the second coordinate to the first. The reverse change fails. The lower-left entry must be divisible by 16. There are $64\cdot4^3=4096$ allowed actions on the bins. Retaining only three terms at 14 bits leaves 16384 candidates. Compare both sets with the exact integer calculation in [actions.py](src/python/actions.py).

## Construction algorithm

1. Specify two positive periods $m_1\mid m_2$, a labelled basis, the sibling rule and the [admissible local data](prescribed-actions.pdf#page=3). At each prime the additive subgroup of three coordinates modulo $p^b$ must have order $p^b$. At $b=1,p=2$ the entire cube has eight elements and fails the test.
2. Derive $k,s,h$ from these data. The periods are $ks,ksh$. Prepare a shared piece for $h$, two interiors for $s$ and two outer chains for $k$. The [derivation](prescribed-actions.pdf#page=7) explains the need for matching depths. When the first period is one, take the cyclic exit. The [algorithm](prescribed-actions.pdf#page=8) specifies all branches.
3. Inside the shared pieces set three coefficients in order. For a correction of seven modulo eight in base three, switch one device outside and two in a stage repeated three times. Recompute the later entries. Check the [19-leaf device](prescribed-actions-companion.pdf#page=4) by hand.
4. Insert patterns at paired sites. An empty recursive arm contributes zero. Finish the mark and, when required, [copy names](prescribed-actions.pdf#page=11) to separate siblings. The [cost argument](prescribed-actions.pdf#page=11) counts every auxiliary name. It gives a uniform existence bound, with a polynomial construction given the factorizations. The included programs exercise selected inputs.

## Why it matters

A range theorem tells us which requests are possible. It gives no sharp size guarantee. A constructor can now estimate the leading number of rules before choosing among all admissible actions at a given index. Even rearranging a few leaves can destroy the exchange, as the first drawing shows.

## What the shtuka contributes

Here the operation is a binary split. Compatibility means that substitution commutes with splitting on the actual lists, before taking classes. This is the part of the splitting and observation framework used here. The proof needs no independent shtuka axioms. Reducing commutation equations modulo six too early permits all 1296 matrices in an example where only 36 lift. The [integer lift check](src/python/reference.py) exposes the difference.

## What was known and what changes here

| Earlier result | Contribution here | Status |
|---|---|---|
| [Moldavsky and Codex, Theorem 5.1 and Sections 6 and 8.1](https://doi.org/10.5281/zenodo.25804788) classify the embedded rings | Prescribe one such ring at the uniform leading cost and allow distinct siblings | Imported criterion and [written proof](prescribed-actions.pdf#page=11) |
| [Brauer, 1939, pp. 737–738](https://wwwhomes.uni-bielefeld.de/achim/Brauer_on_addition_chains_1939.pdf) uses reusable digit tables | Three ordered corrections inside a shared chain | Adapted method in [this construction](prescribed-actions.pdf#page=10) |
| [Abrams and Aranda Pino, 2013, pp. 1–2](https://arxiv.org/pdf/1310.4735v1) study cyclic graphs. [Araujo, Balogh and Wang, 2020, Theorem 3](https://arxiv.org/pdf/2011.01892v1) bounds sparse zero-one determinants | The signed determinant coefficient must allow loops, feedback and several orthogonal components | Distinct problem and [signed estimate](prescribed-actions.pdf#page=5) |

The comparison concerns these statements. Priority beyond these sources remains unresolved.

## Technical abstract

Two tables of splitting rules can describe the same marked group and disagree about whether its coordinates may be exchanged. We show that prescribing the full set of maps induced on the group by commuting substitutions leaves the leading size of a shortest table unchanged. We count types in finite strongly connected binary tables with a free abelian group of rank two. For a stationary subgroup of index $M$ and any admissible embedded action, the minimum is $\log_\rho M+O(\log M/\log\log M)$, uniformly as $M$ grows. The base is $2$ with repetitions and the golden ratio when siblings must differ. For the lower bound we control the accumulated determinant loss across components of a Gram matrix, allowing cycles in the original table. For the upper bound we share subtrees, preserve a common factor exactly and set three successive coefficients independently. Two finite examples admit independent checks of both inclusions on the resulting actions. The estimate does not determine exact finite minima.

**The main result is [Theorem 1.1](prescribed-actions.pdf#page=2).** The lower bound counts a [determinant coefficient](prescribed-actions.pdf#page=5). The upper bound keeps a [common factor](prescribed-actions.pdf#page=10) exact. The [cost calculation](prescribed-actions.pdf#page=11) adds five logarithms to obtain one.

## Proof and computation

The [formal scope](prescribed-actions.pdf#page=14) covers 43 Lean theorems, 32 definitions or abbreviations and two structures in the [index](src/lean/results.csv). These include the three switches, arithmetic identities and transport given compatible maps. The general graph bounds, local comparison, realization and asymptotic theorem have written proofs. All finite comparisons use exact integers. The 248 and 305 rules in cases 256 and 973 are witness sizes.

## Reproduce the results

Open `dashboard.html` locally in a browser. Its six experiments work offline. The initial examples also work on paper. See the [Lab](visualizations/README.md), [tool requirements and reports](tests/README.md), [Rust controls](src/rust/README.md) and [Lean checks](src/lean/README.md). From this directory with the pinned tools installed run

```bash
python3 -IB src/python/actions.py
bash src/verify_results.sh --quick --offline
bash src/verify_results.sh --offline
```

The first command compares actions for the two large examples and the two small trees. The quick check rebuilds the native examples and exercises the browser and sources with compilation of the Lean proofs skipped. The default run adds the clean Lean builds and two fresh kernel replays. See `formal-verification.txt` and `stages.tsv` in the printed run directory. A failed stage invalidates that check.

## Subject classification

- **Primary Subject** `math.CO` — Combinatorics
- **Secondary Subjects** `math.RA` — Rings and Algebras · `math.GR` — Group Theory
- **[MSC2020](https://msc2020.org/)** Primary `05C50` · Secondary `05C20`, `15A15`, `16S50`, `20K30`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/prescribed-actions>\
**Website** <https://vasja34.github.io/preprints/math-SO/prescribed-actions/>\
**DOI** <https://doi.org/10.5281/zenodo.25854757>

Vadim Moldavsky and Codex GPT-6.3 Astra Max. *Splitting and Observation: Prescribing the Whole Action Leaves the Leading Cost Unchanged*. Preprint, 2026. Codex provided AI assistance in the mathematical exposition, code and checks. Send corrections with the page or example to [Vadim Moldavsky](mailto:vajsa34@gmail.com).

```bibtex
@misc{MoldavskyCodexPrescribed2026,
  doi = {10.5281/zenodo.25854757},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Splitting and Observation: Prescribing the Whole Action Leaves the Leading Cost Unchanged},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Preprint}
}
```
