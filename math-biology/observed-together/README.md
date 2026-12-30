# [What Must Be Observed Together?<br>A Foundation for Splitting and Observation in Biology](observed-together.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Which cells lit up in both channels?

A colleague counts signals from two tagged gene copies in the same four plant cells. Two cells show a dot. Two show a stroke. Before you look at the drawing, decide how many cells must show both.

![One possible field of four cells. The first has both marks, the second a dot, the third a stroke and the fourth neither.](visualizations/cells.svg)

In this drawing the answer is one. Move the first stroke to the empty cell. Now the answer is zero. Put both strokes in cells with dots and the answer becomes two. The two entries in the notebook are unchanged. If three cells have dots instead, the strokes cannot avoid every dot. Try that change in the [cell experiment](dashboard.html#question).

The numbers are invented. [Berry and colleagues, Figure 3](https://doi.org/10.7554/eLife.07205) explain why two activities in **one** cell are worth distinguishing. Begin with the illustrated paper if you are new to the method.

[Illustrated companion](observed-together-companion.pdf) · [Explore offline](dashboard.html) · [Research PDF](observed-together.pdf) · [Proof index](src/lean/results.csv) · [Run the checks](tests/README.md)

## What we found

A pair of answers can matter even when each answer has already been counted. We ask how much pairing is enough for a known genetic code table. Look up each triplet at three cyclic starts. Separate counts can hide different mixtures. For 23 printed rows any one extra table of paired replies recovers all multiplicities. The other four need two such tables to guarantee recovery for every mixture. This tells us exactly which associations suffice under the stated rule. Cyclic lookup is a mathematical operation. Sequence order remains hidden.

## Try it on paper

A row of the catalogue lists the replies of one genetic code table. Start with the three DNA letters TTA. Move the first letter to the end to obtain TAT, then repeat to obtain ATT. Table 1 gives leucine (L), tyrosine (Y) and isoleucine (I). Writing LY means we kept the first two replies from the same copy. Each of the 27 rows supplies its own lookup rule.

Keep the first two replies together and the third separate. A table of counts is called a histogram. In table 1 each of the following six spellings joins a pair bin to a single bin. Other bins have zero counts. Cover the last column. If I occurs at just one end, where must its one copy go?

| Spelling | First pair | Third reply | Copies |
|---|---|---|---|
| TTA | LY | I | 1 |
| CTA | LY | T | 2 |
| TTG | LC | V | 2 |
| CTG | LC | A | 1 |
| CGG | RG | A | 1 |
| AGG | RG | E | 1 |

Start with LY 3, LC 3, RG 2 and I 1, T 2, V 2, A 2, E 1. The one I pays for one TTA. LY has two copies left, both CTA. The two V pay for two TTG. LC has one left, a CTG. That takes just one of the two A. The other goes to CGG. E accounts for AGG. Recount at both ends of every line.

| Change to the original | First effect | Conclusion |
|---|---|---|
| Move one T to I | Two TTA leave one LY | CTA falls from two to one |
| Move one A to I | I and T together need four LY | The total is still eight, but no mixture fits |
| Use table 15 and the two-copy case below | Each of four ends has two possible partners | One pair choice lacks a uniform guarantee |

In table 15, TTG with CAG and TAG with CTG both give LC and QS, with V and A separately. Pair the last two replies instead. One mixture gives CV and SA, the other SV and CA. What does the second association add? [Inspect the two possibilities](dashboard.html#mixtures), then [step through the eight-copy deduction](dashboard.html#recover). Each preset restores a complete input. Reset all returns to the first examples.

## Construction algorithm

The [derivation](observed-together.pdf#page=5) fixes the table, common orientation, starting position and pair choices before seeing the counts. For one chosen pair, draw its bin on one side and the remaining single on the other. For two, draw pairs on both sides. Insert every possible spelling as a line, even if few copies will be present. [Construct the graph and recover the counts](observed-together.pdf#page=7) by repeatedly reading an end that has one line left. Subtract its remaining total at both ends. Reject an underflow. Recount every input histogram to check the answer.

A cycle permits two assignments with the same totals. This defeats a guarantee for all reports. A given report can still be unique. [Follow the examples](observed-together.pdf#page=9) and run the independent reader calculation from this folder.

```bash
python3 -IB src/python/reference.py
```

Expect six positive deductions and `PASS 27 rows, 216 rational ranks, designs and exchanges, mass-three census, eight copies.` Eligible ends can be visited in different orders. [The source](src/python/reference.py) supplies only histograms and the known rule to `decode`. The finite checks do not enumerate populations of unbounded size.

## Why it matters

A biologist can test whether a proposed summary still answers a question. For two chromosome copies, [AC with GT and AT with GC](dashboard.html#phase) have the same separate site counts. One link to A resolves this example. For a protein with a known amino acid sequence, [what remains observable about the history of synthesis](observed-together.pdf#page=11)? A useful answer must specify which chemical states are held fixed. This is an open application.

## What Splitting and Observation contributes

The [signed replacements](observed-together.pdf#page=5) preserve displacement. Acting on ordered triplets by that displacement modulo three yields a common change of start. Equal current replies can separate after a change. By contrast, changing the common start only permutes the three separate histograms. Thus a tie in all three persists. Retaining a pair on the same copy changes the report itself. The period, the code table and the price per whole histogram are supplied. This analysis does not derive the sizes of biological alphabets.

## What was known and what changes here

| Earlier result | Use here | Scope |
|---|---|---|
| [Imai, Lu and Strauss, 2011, equations 2–3](https://imai.fas.harvard.edu/research/files/ecojss.pdf) | Integer bounds on a joint count and a contrast test | [Classical bounds in a cell example](observed-together.pdf#page=3) |
| [S&O rules, Definition 2.1 and Propositions 2.3–2.4](https://doi.org/10.5281/zenodo.25793604) and [Foundations, Proposition 7.2](https://doi.org/10.5281/zenodo.25772448) | Compare across the same allowed actions | [Derivation for this observation rule](observed-together.pdf#page=6) |
| [Rockafellar, §4F, p. 111](https://sites.math.washington.edu/~rtr/papers/rtr102-NetworkFlows.pdf#page=125) and [De Loera and Kim, Lemma 2.9](https://arxiv.org/abs/1307.0124) | Incidence independence on a forest and the support of a feasible vertex | [Here every possible spelling enters the graph](observed-together.pdf#page=7) |
| [NCBI, The Genetic Codes, printed AAs rows](https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi) | Fix the 27 rows and eight possible pair selections | [Exact prices and witnesses for this question](observed-together.pdf#page=8). Priority beyond this comparison remains unresolved |

## Technical abstract

Two signals are each present in two of the same four cells. The number of cells showing both could be zero, one or two. What matters is whether the two answers stay attached to the same cell before counting. We introduce Splitting and Observation through gene expression, the association of variants on chromosomes and a reconstruction problem for genetic code tables. We prove a sharp result for a mathematical reading of a fixed population of ordered triplets. A known table supplies one answer at each of three cyclic starts. These answers identify a single triplet, yet their three separate histograms can conceal different populations under every common change of start. For arbitrary multiplicities, any one additional histogram of paired replies suffices for 23 of the 27 printed tables. In each remaining table every single choice can fail and any two choices suffice. A leaf calculation recovers the counts. Balanced exchanges explain the failures. The cyclic lookups are mathematical questions. The result determines composition and leaves sequence order and physical history open.

**The main result is [Theorem 7.2 on page 8](observed-together.pdf#page=8).**

1. [Compare the same two alternatives under common changes](observed-together.pdf#page=6). Independent changes would lose the known common origin.
2. [Use a leaf to force one count](observed-together.pdf#page=7). An alternating exchange explains what can fail when no leaf remains.
3. [Check the complete rows](observed-together.pdf#page=8). The four exceptional identifiers are 6, 15, 27 and 28. Replacing row 1 with row 15 changes a single printed reply and changes the answer.

The arguments for the bounds, common contexts and graph criterion are included. The external input to the finite classification is the [transcription](src/python/tables.tsv). The [27 comparison rows](src/python/counts.csv) distinguish catalogue entries from the 25 distinct functions. Start codons, context-dependent recoding and cellular translation are outside the lookup model.

## Proof and computation

| Printed claim | Inspect | Limit or independent check |
|---|---|---|
| [Cell overlap](observed-together.pdf#page=3) and [report test](observed-together.pdf#page=4) | [Joint.interval, contrast, factor](src/lean/Joint/Cells.lean) | Exact counts and factorization. The lab lets you vary the counts |
| [Leaf recovery](observed-together.pdf#page=7) | [Joint.recover, separate, validate](src/lean/Joint/Peeling.lean) | Given a checked deletion order. The general cycle argument is on paper |
| [Prices](observed-together.pdf#page=8) and [complete records](observed-together.pdf#page=8) | [Catalogue](src/lean/Joint/Catalogue.lean), [Queries](src/lean/Joint/Queries.lean), [Shift](src/lean/Joint/Shift.lean) | Certificates on packed rows. Python compares text, signs of failure and rational ranks |
| [Changed and failed reports](observed-together.pdf#page=9) | [Worked](src/lean/Joint/Worked.lean) | Exact deductions on the displayed support. [Reader tests](tests/test_science.py) also exercise rejection |
| [Fixed total of three](observed-together.pdf#page=10) | [Python](src/python/reference.py) and [Rust](src/rust/src/lib.rs) | All 45,760 selections per row, compared exactly. Computational result |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. No server or external script is needed. The [test guide](tests/README.md) lists prerequisites and logs. The [Lean guide](src/lean/README.md) describes the two fresh kernel checks and the [Rust guide](src/rust/README.md) the independent finite comparison.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command skips proof compilation and replay. The second runs all stages. The terminal report is saved as `formal-verification.txt` in the printed run directory beside `stages.tsv`. PASS records a completed check. For FAIL inspect its diagnostic and log. A failure returns nonzero and preserves the partial report. SKIP identifies a mode or missing prerequisite. Only `propext`, `Classical.choice` and `Quot.sound` are allowed as axioms. The [index](src/lean/results.csv) gives the actual source lines. No implementation, empirical study or general biological law is certified by these checks.

## Subject classification

- **Primary Subject** `math.CO` — Combinatorics
- **Secondary Subjects** `math.IT` — Information Theory
- **[MSC2020](https://msc2020.org/)** Primary `05C50` · Secondary `05C90`, `92C40`, `92D10`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-biology/observed-together>\
**Website** <https://vasja34.github.io/preprints/math-biology/observed-together/>\
**DOI** <https://doi.org/10.5281/zenodo.25804796>

Moldavsky, Vadim, with Codex GPT-6.3 Astra Max. *What Must Be Observed Together? A Foundation for Splitting and Observation in Biology*. Research preprint, 2026. Codex provided AI assistance.

```bibtex
@misc{moldavsky2026observed,
  doi = {10.5281/zenodo.25804796},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  title = {What Must Be Observed Together? A Foundation for Splitting and Observation in Biology},
  year = {2026},
  url = {https://vasja34.github.io/preprints/math-biology/observed-together/},
  note = {Research preprint}
}
```

For corrections please send the page or file, the input and the conflicting answer to [Vadim Moldavsky](mailto:vajsa34@gmail.com). All examples are original illustrations. The factual table rows follow the [NCBI catalogue](https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi) and should be read with the [NLM copyright notice](https://www.nlm.nih.gov/copyright.html). The cited studies and software retain their respective rights and licences.
