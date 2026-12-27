# [The Absolute Shtuka Ω′ as a Microscope<br>and Telescope of Mathematics](microscope-telescope.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max  
[Vadim Moldavsky](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785) · Codex provided AI assistance.

## What can you tell from 72 squares?

Lay down four paper strips with 24 squares each. Someone covers 24 of the 96 squares. You are told how many squares are left in total. Guess how many are still visible on the first strip.

![Both plans leave 72 visible squares. The first strip keeps 21 in A and 20 in B. Their second strips keep 3 and 4.](visualizations/strips.svg)

Leave strips three and four untouched. Both 21 + 3 and 20 + 4 contribute the same 24. Counting the total again will never settle the question. You need a way to **follow the first strip**.

Now let each strip stand for one unit missing in an arithmetic calculation. The five successive totals are 1, 2, 3, 4, 3. The last operation offers a single input to every row. A reference in row one ensures that the input restores one unit in total. Would you assign a quarter of that gain to each row?

Give row one everything for free and count again. The remaining three rows start with three units missing. If the part all three already have is of size *t*, the input restores only 1 − *t* there. This leaves 3 − (1 − *t*) = 2 + *t*. The fall from 3 to 2 + *t* measures how much of the first shortage had survived. It is **1 − *t***.

In the first preparation *t* = 1/8. In the second, an auxiliary space of size 1/3 misses 1/18 against each row, giving *t* ≥ 1/3 − 3/18 = 1/6. That leaves exactly 21/24 in A and at most 20/24 in B. The drawing shows one possible allocation of paper squares. It illustrates a bound for B. A common rank is a size of an intersection of subspaces. Counting coin tosses with three yes answers can give the wrong result.

[Move the cover in the offline Reader Lab](dashboard.html#question) · [Work through the illustrated companion](microscope-telescope-companion.pdf#page=2) · [Read the proof](microscope-telescope.pdf#page=9)

## One revealing measurement among 408

Hide one A and one B behind two cables. See only the **sum** from the same test on both sides. Connect them AB or BA. With equal thresholds, even the surviving amounts give the same sum after a swap. Raise just the left threshold so each positive row shrinks from one half to one eighth. Keep all three positive questions and the reference, retain both arithmetic layers and follow stage 1 into stage 5.

One sum now distinguishes the two connections. If it reads 231/128, then 1536 × (2 − 231/128) = 300. AB requires a number between 259 and 387. BA requires 192 through 216. Only AB fits. An exact reading of 230 in those scaled units fits neither. The 408 labels count 102 combinations of list and stages at each of two depths and two settings. They include repeated and zero values. You can go straight to the useful one.

| Try a change | Consequence | Where to check |
|---|---|---|
| Give the observer the other 407 results together | Both connections have the same record | [Theorem 8.1](microscope-telescope.pdf#page=9) |
| Move the last column to depth three | Only one of 612 sums differs | [Calculation](microscope-telescope.pdf#page=16) |
| Reset to h = k = 2 at half mass and remove the reference | The final size alone gives 2 + *t* at depth two | [Change the rules](microscope-telescope.pdf#page=18) |
| Stop the left mass at 1/4 | Both orders can lose 35/192, even on one fixed pair of models | [Make the two cards](dashboard.html#scale) |
| Move one of three lines into a plane | The sum rank falls from 11/12 to 5/6 while the displayed lengths are unchanged | [Test the line](dashboard.html#lines) |
| Hide one B among five positions | Three chosen sums suffice and two cannot | [Try five](dashboard.html#search) |
| Move all three thresholds far out | The first position has logarithmic rate three in AB and two in BA, under the all-threshold law | [Theorem 13.1](microscope-telescope.pdf#page=15) |

## Abstract

Two channels feed a single display. In which channel do the first two answers determine the third? With two arithmetic layers, just one of 408 labelled sums identifies the wiring. Even the other 407 together leave it undecided. On a fixed marked presentation of the Absolute Shtuka we trace a loss from the first stage of a calculation to the last. The surviving length measures a three-way intersection in a residue field. We combine a known Gaussian comparison for parity with an integer column delayed to any prescribed depth. One must change a threshold on one cable, reach the last layer, keep all three questions and compare stages. How far must the threshold move? For the local laws at two levels we obtain a sharp boundary, including the exact tolerance to error. We construct nested subspaces that attain it. Changing the mass from one half to one quarter can leave every sum unchanged. One eighth always separates. For one parity channel among many we also give the exact query budget. With the additional laws at all thresholds the same identification predicts a logarithmic decay rate of two or three.

## When moving a threshold is enough

Write *p* for the left mass and *e* for the allowed absolute error on the entire reported sum. The [two-level theorem](microscope-telescope.pdf#page=10) gives the exact condition **2e < 1/24 − p²(1 − p)** under the local laws. With exact readings the dividing mass is between 0.233 and 0.234. At 1/8 an error as large as 43/3072 can hide the order. Any smaller bound works. With one B among *n* ≥ 2 positions, [the same test](microscope-telescope.pdf#page=14) also requires 2 to the power of the query count to be at least *n*.

The challenge is to make the two closest readings possible on the **same** marks. The [weight table](microscope-telescope.pdf#page=11) and [four-dimensional blocks](microscope-telescope.pdf#page=12) give two constructions. Only the second passes both central auxiliary tests. Even that second example fails a [mixed comparison](microscope-telescope.pdf#page=14) if its auxiliary cuts are kept fixed. The local boundary need not be sharp for a full absolute shtuka.

## What to reproduce

Start with [the derivation](microscope-telescope.pdf#page=5) and [the algorithm](microscope-telescope.pdf#page=7). The arguments assume a fixed marked presentation. The threshold comparison for the parity triple builds on the [sixteen-letter parity note](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/1531885579f2417ced366e55a14adaecd42443ff/research/intrinsic-comparison/sixteen-letter-parity-relabeling.md). The arithmetic test is deliberately delayed. Its depth is a property of the chosen columns. The proof of the rate uses comparisons at every threshold. Two calibration points alone do not determine a limit.

Open [dashboard.html](dashboard.html) directly in an up-to-date browser. It needs no server. From this folder, the following commands use only the Python standard library.

```bash
python3 -IB src/python/reference.py
python3 -IB src/python/reference.py --depth 3
python3 -IB src/python/reference.py --sum 231/128
python3 -IB src/python/flags.py --mass 1/4
python3 -IB src/python/flags.py --mass 1/8 --error 43/3072
```

The scans report 407 of 408 and 611 of 612 identical sums. The decoder prints `AB`. The last two commands exhibit an exact collision and the first unsafe error at 1/8. See the [rational calculation](src/python/README.md), the [independent modular computation](src/rust/README.md), the [lab notes](visualizations/README.md) and the [verification instructions](tests/README.md) for requirements and checks.

```bash
bash src/verify_results.sh --quick --offline
bash src/verify_results.sh --offline
```

The first run tests the calculations, dashboard and proof sources. It records formal verification as skipped. The second adds a clean proof build, dependency audits and two fresh kernel replays. These commands assume installed tools and cached dependencies. Omit `--offline` to permit fetching missing packages. See the [Lean guide](src/lean/README.md) and [statement index](src/lean/results.csv) for the precise hypotheses. The formal statements start at the local measured laws. They do not establish existence of a global shtuka.

## Citation

```bibtex
@misc{MoldavskyMicroscope2026,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  title = {The Absolute Shtuka {$\Omega'$} as a Microscope and Telescope of Mathematics. One Revealing Measurement among 408},
  year = {2026},
  month = dec,
  note = {Research preprint, 27 December. ORCID belongs to Vadim Moldavsky. Codex provided AI assistance.}
}
```
