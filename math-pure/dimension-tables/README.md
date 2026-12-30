# [Identical Entropy Tables, a Logarithmic Gap —<br>Channel Transfer and Tail Factorization in the Absolute Shtuka Ω′](dimension-tables.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can three slips give two answers to each of four pupils?

Write the names 12, 13, 14, 23, 24, 34 on six slips. Put an independent fair bit on each. Pupil 1 needs the three bits whose names contain 1, and likewise for the others. You may announce three bits of information to everyone at once. Could each pupil learn two of their bits?

![The slips 12, 13 and 24 give pupils 1 and 2 two bits each and pupils 3 and 4 one each.](visualizations/drawing.svg)

Count the check marks. Each slip helps twice. Three slips give six gains, and we need eight. Even a cleverly coded, randomized message cannot close this gap. Charge the message to each independent bit in turn, giving a pupil the earlier bits as extra clues. That can only increase the information credited to the next bit. Each credit appears twice, so the four gains still sum to at most twice the cost. A blank half the time and all six bits the rest of the time gives everyone exactly 1½ bits on average.

**Now change the answers.** Put a, b, c in one room and x, y, z in another. Use addition modulo two. Give the first three pupils the requests (a, y, z), (b, x, z), (c, x, y). The fourth needs (a+b+c, x+y, y+z). Every pair still sees five bits together and shares one. Every triple sees six and shares none. Yet the same announcement of x, y, z gives each pupil two bits. The complete table has missed a way to help them all at once.

Try [changing the slips](dashboard.html#question) or check the [two rooms on paper](dimension-tables-companion.pdf#page=2).

## How much of a lost message can one replace?

Suppose only the cost, the group entropies and the missing amounts are known. Put each missing amount on a ticket. Divide the ticket by the cost of including that pupil’s answer next. Admit the smallest ratio, recalculate the costs and repeat up to time one. Independently of the word choose one uniform time in [0, 1). Announce all names admitted by then and their answers. With four ones the first two times are 1/3 and 1/2. The cost is 0 × 1/3 + 3 × 1/6 + 5 × 1/2 = 3. Try tickets 1, 0, 1, 1. With only three units the first pair rules out the promise. With four it passes.

For any two finite systems with the same labelled joint entropies, one replacement respects the original mutual information budget. A receiver who used to get a fraction b gets at least b + (1 − b) log(1 − b), with value one at b = 1. Logarithms are natural. This holds simultaneously and is sharp as class size grows. The largest unavoidable loss has supremum 1/e. At fixed n the paper gives a stronger guarantee and leaves its optimality open. The claim concerns information delivered to each receiver. It does not reconstruct the vanished message.

## What changes for the Absolute Shtuka Ω′?

Replace each receiver by a path and intersect all its high cuts with the corresponding cuts of the others. The logarithm of the rank that survives at level u has leading term −R u²/2 in the marked model of the paper. Does R factor through the tables, so that identical entries force the same R? Multiplying the individual ranks is one particular proposal, predicting R = n. In the two four-pupil systems we obtain 2 and 9/5. For instance, square the six heights 1/3, 1/3, 1/3, 2/3, 2/3, 2/3 in the two rooms, add, and divide by three. This gives 5/9, the reciprocal of the second exponent.

The finite transfer theorem needs only the entropy table. The marked problem asks a different question about the same lists and leads to the examples that make transfer sharp. Even matching every join and meet and identifying each labelled triple separately over the binary field allows an exponent ratio growing like log n. The paper gives the expansion through order 1/log n and a necessary observation on the next random receiver. A typical gain by itself cannot certify a gap. Compare the same list with itself to see why.

| Reader’s question | Start here |
|---|---|
| Which message does the pointer send? | [Reader Lab](dashboard.html#clock) · [worked example](dimension-tables-companion.pdf#page=3) |
| How does the budget control all receivers? | [Nested subsets](dimension-tables.pdf#page=6) · [finite guarantee](dimension-tables.pdf#page=4) |
| Where does the curve become sharp? | [Buying rooms](dimension-tables.pdf#page=9) |
| Why do the squared heights give the reciprocal exponent? | [Marked model](dimension-tables.pdf#page=5) · [block proof](dimension-tables.pdf#page=8) |
| What is forced near the supremum? | [Expansion](dimension-tables.pdf#page=4) · [one new receiver](dimension-tables.pdf#page=4) |

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](dimension-tables.pdf#page=4), [construction](dimension-tables.pdf#page=6), [limitations](dimension-tables.pdf#page=17) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` reports 2,823 labelled records. Try these commands in this directory.

```bash
python3 src/python/reference.py prefix 3 1 1 1 1
python3 src/python/reference.py prefix 4 1 0 1 1
python3 src/python/reference.py blocks 8 3 2/3
python3 src/python/reference.py spaces
```

The first two costs are 3 and 4. For eight pupils the ratio is 1228/945 and 25 units buy the stated two thirds in the rooms. The final command checks 2,825 trial spaces per list. As a separate rejection test, `python3 src/python/reference.py prefix 3 0 0 0 0` must exit with a failed pair requirement. In the block calculator use 4 ≤ n ≤ 256 and 2 ≤ h ≤ n − 2.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.IT` — Information Theory
- **Secondary Subjects** `math.PR` — Probability · `math.CO` — Combinatorics
- **[MSC2020](https://msc2020.org/)** Primary `94A17` · Secondary `60F10`, `51E20`, `06C05`, `05B25`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/dimension-tables>\
**Website** <https://vasja34.github.io/preprints/math-pure/dimension-tables/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Identical Entropy Tables, a Logarithmic Gap — Channel Transfer and Tail Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026dimensiontables,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Identical Entropy Tables, a Logarithmic Gap --- Channel Transfer and Tail Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
