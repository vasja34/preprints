# [Exactly Three Parents per Name Preserve the Leading Cost<br>of Ternary Tables with Distinct Children](ternary-cost.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

[Research PDF](ternary-cost.pdf) · [Two Loops That Return the Same Value](ternary-cost-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Run the checks](tests/README.md)

## Can every name be used exactly three times?

Write one rule for each name. Its right side lists three different children. Each name occurs three times on average. If one name is needed a hundred times, can we reorganize the rules without losing what they describe? Copying a value can change something else.

![Two laps with the same starting value. Only a plus box changes the margin.](visualizations/lap.svg)

Start at 3 with margin 0. A plain box passes both through. A plus box adds twice the value to the margin. The second loop writes 6. If we try all integer starts, the first loop gives only zero and the second gives every even integer. That whole set is the mark here. The [hand calculation](ternary-cost-companion.pdf#page=2) derives the margin rule from the boxes.

## What the table records

Read each rule as an equation in an abelian group. Weight every line by an integer. Allow only assignments where the weight of each name equals the total from rules listing it as a child. The sums of the weighted names form a subgroup, the mark. The third datum is the parity of length. This is the role of splitting and observation here. A local substitution preserves a value. The global stationary weights can still detect a change.

## The result

For a finitely generated abelian group $G$, a subgroup $L$ and a given character $\chi:G/L\to C_2$, a strongly connected regular ternary realization with distinct siblings exists exactly when $d(L)\le\mathrm{rank}\,G$ and $\chi$ is onto. Write $\bar L$ for the projected subgroup in the free quotient. Put $H=|\mathrm{tors}\,G|[\mathrm{sat}\,\bar L:\bar L]$. For bounded generator number and $H\to\infty$, the minimum is $\log_{\sqrt{2+\sqrt3}}H+O(\log H/\log\log H)$. This leading cost is also attained without a parent cap and with a cap of four. The exact minima can still differ. Loops are allowed.

The determinant base also occurs in [Kuhlmann, Oertel and Wengiel](https://arxiv.org/pdf/2611.14140). Here the construction has to realize each prescribed group, mark and character with both degrees fixed. The [related work](ternary-cost.pdf#page=2) discusses the earlier group and binary realization problems.

## Build and test a return

1. In the [lab](dashboard.html), change only the second box. Try a negative start and zero.
2. In the strip, compare three and eight steps with $X=3,z=1$. Eight gives $y=11$. The last entry is $451$. Adding $2912$ gives $3363$. Three leaves $y$ undetermined. Set $X=1$ and three steps become impossible.
3. In the grid, start with one odd cell. Repair both row and column parity. The [construction](ternary-cost.pdf#page=4) uses this calculation to correct the derivative without changing the values.

![Input and output slots for a self-return and one request. The value matrix has all row and column sums one.](visualizations/ports.svg)

## Proof and computation

The research paper contains the general argument. The [Lean modules](src/lean/README.md) prove the integer recurrence and feedback identities, first-order cancellation and selected examples. The general realization theorem, lattice and analytic bounds and global size estimate remain outside the formal scope. The verification report applies to the indexed files and controls only. This is a local research candidate.

From this directory run

```bash
python3 src/python/reference.py --example
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The example uses only the standard library. The quick run checks the source inventory, lab, Rust and exact integer controls. It skips kernel replay. The full run adds both fresh Lean replays and theorem checks. See the [requirements and offline instructions](tests/README.md) first. A failed stage returns nonzero. Its log and the partial report remain outside the reader tree.

## Subject classification

- **Primary Subject** `math.CO` — Combinatorics
- **Secondary Subjects** `math.GR` — Group Theory
- **[MSC2020](https://msc2020.org/)** Primary `05C50` · Secondary `05C20`, `20K01`

## Citation and corrections

Moldavsky, Vadim (2027). *Exactly Three Parents per Name Preserve the Leading Cost of Ternary Tables with Distinct Children*. Splitting and Observation, research preprint, 1 January 2027. Codex GPT-6.3 Astra Max provided AI assistance. Please send corrections, including the page or a failing input, to [Vadim Moldavsky](mailto:vajsa34@gmail.com).

```bibtex
@misc{MoldavskyTernaryCost2027,
  doi = {10.5281/zenodo.25875583},
  author = {Moldavsky, Vadim},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  title = {Exactly Three Parents per Name Preserve the Leading Cost of Ternary Tables with Distinct Children},
  year = {2027},
  note = {Splitting and Observation, research preprint. AI assistance by Codex GPT-6.3 Astra Max}
}
```

Series addresses for the online edition upon deposit

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/ternary-cost>\
**Website** <https://vasja34.github.io/preprints/math-SO/ternary-cost/>\
**DOI** <https://doi.org/10.5281/zenodo.25875583>
