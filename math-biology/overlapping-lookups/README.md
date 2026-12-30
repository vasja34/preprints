# [Splitting and Observation: Overlapping Lookups in the Standard Genetic Code<br>Leave at Most Eight Possible DNA Sequences](overlapping-lookups.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Two overlapping triplets determine the second DNA letter

Four letters are hidden. The first three give serine in the standard genetic code table. The last three give alanine. Both triplets include the second space. The same letter must fit both readings.

![Two lines occupy spaces 1 to 3 and 2 to 4. Both circles mark the same letter in space 2.](visualizations/windows.svg)

Serine can be TCT, TCC, TCA, TCG, AGT or AGC. Alanine begins with GC. Put G and C in spaces 2 and 3. Only AGC survives on the top line. The last base is free. Now change alanine to proline, whose spellings begin with CC. The first three letters become TCC. The answer under your finger has changed from G to C.

An ordinary peptide would give successive codons three spaces apart. Here we read the table at every consecutive start. The address of each base stays attached to both readings. This lets us check whether all the replies fit one DNA sequence.

[Illustrated companion](overlapping-lookups-companion.pdf) · [Explore offline](dashboard.html) · [Research PDF](overlapping-lookups.pdf) · [Proof index](src/lean/results.csv) · [Run the checks](tests/README.md)

## The eight-sequence bound

Two adjacent replies always fix the second letter for the standard table. Three at a time settle whether a longer report is possible. Each additional start brings a new base into the known interior. From two replies on, at most eight original spellings survive, however long the word becomes. With independent uniform bases, the mean loss about the entire word stays at about 1.638 bits.

Pooling amino acid names has a measurable cost. The aim is to retain one position chosen in advance. Keep stop separate. With four replies, four groups suffice. Shorten the record to three and then two replies. The optimal numbers become five and six if we can regroup, or six and eight if we can only split the earlier groups.

## Try it on paper

An isolated letter here names a reply. A string in the spelling column is written in DNA bases. A dot stands for an arbitrary base. A star is a stop. We keep consulting the table after it.

| Replies | Compatible DNA spellings | What you can check |
|---|---|---|
| SA | AGC. | The last base stays free |
| SP | TCC. | Proline forces the other middle base |
| RG | AGG. or CGG. | Every ending works with either start |
| ER | GAGA or GAGG | Arginine has to begin with A |
| RA | CGC. | Arginine has to begin with C |

The last two rows cannot come from a continuous ERA report. There is no common spelling of the arginine. Counting each pair separately would miss this conflict. [Try the impossible report](dashboard.html#recover), then [remove one reply](dashboard.html#gap).

For a fresh case, use SV. Valine codons all begin with GT. The serine codon must end in GT. Predict the four spellings and change V to glycine, which requires GG. [Check your answer](overlapping-lookups-companion.pdf#page=2) by following the two-space rule or run the commands below.

## Construction algorithm

Build a list of spellings for each reply pair. Check that each list has one second base, and that any first base in the list works with every listed tail. Mark every possible triple of replies. At one or two replies use the direct lists. On longer reports reject the first missing triple. Otherwise take one base from each adjacent pair. Combine every possible beginning of the first pair with that interior and every tail of the last pair. Check each completed word by reading it forward.

```bash
python3 -IB src/python/reference.py --record SV
python3 -IB src/python/reference.py --record SG
python3 -IB src/python/reference.py --record RGGG
python3 -IB src/python/reference.py
```

Expect `AGTA AGTC AGTG AGTT`, then `Impossible report`, then eight spellings. The final command compares the catalogue, grouping certificates and boundary counts. [The implementation](src/python/reference.py) accepts the replies alone with table 1 as its default. Malformed inputs and unsupported tables give separate errors. [The joining proof](overlapping-lookups.pdf#page=5) explains the step from three replies to any length.

## Biological significance

The same stretch of DNA can contribute to different triplets in different frames. In the human [CDKN2A example](https://doi.org/10.4161/auto.25831), two transcripts share exon 2. This motivates asking what stays compatible when the start changes. The model assumes a complete supplied list of lookups. A peptide alone cannot supply that list. A single missing start can hide a difference even if the surrounding replies are available.

## Splitting and Observation preserves the shared positions

[The foundation article](https://github.com/vasja34/preprints/tree/main/math-biology/observed-together) retained the identity of the object supplying two answers. Here we retain the identity of each shared position when splitting a word. A proposed answer must be the same for every spelling in a report. Two tests follow. Exchanging the first letter between local spellings tests whether the pieces can be joined. Comparing rival spellings at one chosen space tests whether a grouping preserves that base. The [general framework](https://doi.org/10.5281/zenodo.25772448) supplies the observation language. The finite results are derived here.

## Earlier work and the present contribution

| Earlier work | Existing question or tool | Present use and limit |
|---|---|---|
| [Lèbre and Gascuel](https://arxiv.org/abs/1602.04971) | Joint constraints on two overlapping reading frames | All starts on one open word, with explicit endpoints |
| [Sobottka and Gonçalves](https://arxiv.org/abs/1507.02180) and [Willson](https://content.wolfram.com/sites/13/2018/02/05-5-5.pdf) | Local maps and finite tests of injectivity | The [paired graph](overlapping-lookups.pdf#page=10) tracks a fixed base at any offset |
| [Solis](https://doi.org/10.1002/prot.24936) | Reduced alphabets for protein structure | Sharp costs for a nucleotide target under regrouping and refinement |

The contributions concern this preservation problem, the local test and the boundary law. Historical priority beyond the comparisons above remains unresolved. The question of which replies are present in an actual experiment requires additional evidence.

## Technical abstract

Overlapping lookups in the standard genetic code leave at most eight possible DNA sequences of any given length from three bases on. We apply Splitting and Observation to an ordered DNA sequence. Each consecutive triplet gives one table entry, and the two bases shared by neighbouring triplets keep their positions. A stop remains visible and the calculation continues. For three or more replies, checking each consecutive triple of replies decides whether the whole record is possible. For every possible record of at least two replies, adjacent pairs determine the interior. Only the first base and the final two can vary. Some records attain all eight possibilities at every such length. With independent uniform bases the mean uncertainty about the whole sequence stays at about 1.638 bits. We also group amino acid names while preserving one position chosen in advance for all sequences. With stop separate, shortening four replies to two requires six groups under redesign or eight by splitting an optimal four-group partition. Ordinary translation in a single frame supplies different evidence.

**The main result is [Theorem 7.1](overlapping-lookups.pdf#page=5), with the sharp bound in [Theorem 7.2](overlapping-lookups.pdf#page=5).**

1. [Recover the common space](overlapping-lookups.pdf#page=4). Serine and stop need one further answer.
2. [Join across two common replies](overlapping-lookups.pdf#page=5). Freedom to exchange starts makes the mixed triplet valid. [Table 12](dashboard.html#join) shows what can fail when that freedom is lost.
3. [Count the endpoints](overlapping-lookups.pdf#page=6). Their choices multiply, and the logarithms of the counts add.

## Proof and computation

| Printed claim | Source or declaration | Scope and separate check |
|---|---|---|
| [Pair test](overlapping-lookups.pdf#page=4) | [Sliding.fixed and Sliding.corners](src/lean/Sliding/Code.lean) | Standard table. [Python tests](tests/test_science.py) unpack its digits and compare the supplied letters |
| [Open intervals](overlapping-lookups.pdf#page=5) | [Sliding.triples and Sliding.independent_ends](src/lean/Sliding/Splice.lean) | Any triplet rule satisfying both local assumptions. Direct enumeration checks short inputs |
| [Eight spellings](overlapping-lookups.pdf#page=5) | [Sliding.limit and the attaining family](src/lean/Sliding/Boundary.lean) | Every width from two. Compare the [size counts](src/python/reference.py) through seven replies |
| [Hand inverse](overlapping-lookups.pdf#page=8) | [Sliding.grouped_inverse](src/lean/Sliding/Worked.lean) | One fixed grouping on all 4096 inputs. [Rust](src/rust/README.md) independently checks the full classification for row 1 |
| [Cost and census](overlapping-lookups.pdf#page=10) | [27 rows](src/python/catalogue.csv) and [236 candidates](src/python/partitions.csv) | Exact finite computations. Two graph algorithms compare successful counts. The paper supplies the pruning and stabilization arguments |

The [index](src/lean/results.csv) gives the scope of the 26 theorems and 18 definitions. Entropy, the Markov source extension, the minimality proofs, the catalogue census and the implementation are outside the kernel proofs. The [27 rows](src/python/tables.tsv) specify the input. Neither the observed alphabet nor any chemical mechanism is derived.


## Reproduce the results

Open [dashboard.html](dashboard.html) locally. No server or external script is needed. The [test guide](tests/README.md) lists prerequisites and logs. The [Lean guide](src/lean/README.md) describes the two fresh kernel checks and the [Rust guide](src/rust/README.md) the independent finite comparison.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command skips proof compilation and replay. The second runs all stages. The terminal report is saved as `formal-verification.txt` in the printed run directory beside `stages.tsv`. PASS records a completed check. For FAIL inspect its diagnostic and log. A failure returns nonzero and preserves the partial report. SKIP identifies a mode or missing prerequisite. Only `propext`, `Classical.choice` and `Quot.sound` are allowed as axioms. The [index](src/lean/results.csv) gives the actual source lines. No implementation, empirical study or general biological law is certified by these checks.

## Subject classification

- **Primary Subject** `math.IT` — Information Theory
- **Secondary Subjects** `math.CO` — Combinatorics · `math.DS` — Dynamical Systems
- **[MSC2020](https://msc2020.org/)** Primary `94A17` · Secondary `05A15`, `37B10`, `92D10`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-biology/overlapping-lookups>\
**Website** <https://vasja34.github.io/preprints/math-biology/overlapping-lookups/>\
**DOI** <https://doi.org/10.5281/zenodo.25808246>

Moldavsky, Vadim, with Codex GPT-6.3 Astra Max. *Splitting and Observation: Overlapping Lookups in the Standard Genetic Code Leave at Most Eight Possible DNA Sequences*. Research preprint, 2026. Codex provided AI assistance.

```bibtex
@misc{moldavsky2026overlap,
  doi = {10.5281/zenodo.25808246},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  title = {Splitting and Observation: Overlapping Lookups in the Standard Genetic Code Leave at Most Eight Possible DNA Sequences},
  year = {2026},
  url = {https://vasja34.github.io/preprints/math-biology/overlapping-lookups/},
  note = {Research preprint}
}
```

For corrections please send the page or file, the input and the conflicting answer to [Vadim Moldavsky](mailto:vajsa34@gmail.com). All examples are original illustrations. The factual table rows follow the [NCBI catalogue](https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi) and should be read with the [NLM copyright notice](https://www.nlm.nih.gov/copyright.html). The cited studies and software retain their respective rights and licences.
