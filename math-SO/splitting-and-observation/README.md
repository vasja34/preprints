# [Mathematics of Splitting<br>and Observation — Foundations](splitting-and-observation.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can a card be zero?

Put two cards marked C on a desk. Finish with one C on the desk and nothing else. Nothing may go in the bin and the desk can never be empty. You may rearrange the cards and make these trades in either direction.

**A ↔ AC &nbsp; &nbsp; B ↔ BC &nbsp; &nbsp; C ↔ AB**

Why is the first move so hard to see? Every trade that would shorten the row needs an A or a B. You have neither. Predict a move, or [try it at the desk](dashboard.html#question), before reading on.

![CC becomes ABC when the first C splits. The underlined second C can now be traded with B for B. AB then becomes C.](visualizations/trade.svg)

Make the row **longer**. Split the first C. The spare C now sits beside B. Trade BC for B and trade AB for a single C. With AC you could have gone straight to A. With a lone C you can never get a blank desk.

Why call C zero? Pick any card in any nonempty hand. Whether that card is A, B or C, you can now show that putting an extra C beside it changes nothing you can trade for. **Zero is a job a card can do.** This is our first deduction.

This first paper lays the foundations for the Splitting and Observation series. The series asks how much mathematics we can build by specifying how things split and how we observe them. We start without numerical values, points or a line. We supply finite hands, joining, rearrangement and the rules for replacing a part. Change even one permission and the answer can change.

**Can two settings reveal a line?** [See the result in pictures](dashboard.html#first-reading) or [open the companion with a one-page guide](visualizations/companion-with-guide.pdf). The new opening leaf is numbered i. Printed page numbers in the [original companion](splitting-and-observation-companion.pdf) stay the same.

## Make a number before writing a numeral

Imagine a machine that gives back C whatever you hand it. Make the next machine by putting the original input beside the old answer. Keep the input fixed at BB. Predict the next two answers.

| Machine | On BB | On AB | On A |
|---|---|---|---|
| Start | C | C | C |
| After one change | BB | C | A |
| After the next | BBBB | C | AA |
| After one more | BBBBBB | C | AAA |

The column for AB hides every change. The column for A separates **all** these machines. [Try a fresh input](dashboard.html#count). To see why this produces counting, give me any starting value and any next-step rule. There is exactly one way to read the generated machines that respects that start and step. [Theorem 5.2](splitting-and-observation.pdf#page=8) proves this for the whole family. Joining answers adds machines. Passing an answer through another machine multiplies them.

Only after that construction do we [compare the results with integers](splitting-and-observation.pdf#page=9). The three trades and the infinite cyclic example come from Belk, Bleak, Quick and Skipper, Example 6.18, with two letters renamed. See the [sources and locations](splitting-and-observation.pdf#page=18). Adding the trade A ↔ AA [collapses the example](dashboard.html#scan). The original trades matter.

## Can an experiment draw a line?

Write a recipe. A writes the input, B writes a copy with A and B exchanged, and C writes C. Apply every letter to the same original input. [BAA on BB](dashboard.html#copy) writes **AA, BB, BB**, leaving BB. Turning BB end for end would give the wrong first copy.

We want multiplication to distribute over joining in **both** inputs. If you join two hands in one input, multiplying each separately and then joining the answers must give the same result. Exactly two such tables have a unit, a hand that returns the other input unchanged on either side. Box A uses the first input as a recipe on the second. Box B swaps A and B in the result. Someone seals one box. You may put a fixed extra row beside its finished answer, then read a light. Try a light that comes on only for C after reduction.

| Inputs | Extra row | Box A after the extra row | Box B after the extra row | Lights |
|---|---|---|---|---|
| A, A | C | A | B | off, off |
| A, A | B | C | BB | on, off |
| BAA, BB | BB | BBBB | C | off, on |

With this light the first trial tells you nothing. The second settles it. [Change the light](dashboard.html#boxes) to a switch that starts off and flips on reading A or B. It will miss the choice at **every** setting.

Pick two settings before anyone chooses the light. Join them by an edge if agreement on **every input** at both would force agreement everywhere, for **every** light that respects trades. [Try C and AA](dashboard.html#partners). A light that accepts C or whole groups of four after reduction misses the difference at both settings, yet catches it at A. With C and A no such light exists. [The complete test](splitting-and-observation.pdf#page=13) gives a discrete line without fixing which way is forward. No finite list of dark trials can replace a complete record.

## Choose a route

| I want to… | Start here |
|---|---|
| Work with paper and a pencil | [A Card That Does Nothing](splitting-and-observation-companion.pdf) · [Last challenge](splitting-and-observation-companion.pdf#page=7) |
| Run the experiments offline | [Reader Lab](dashboard.html) · [Unknown light](dashboard.html#labels) · [Controls and print](visualizations/README.md) |
| Read the argument | [Research paper](splitting-and-observation.pdf) · [First principles](splitting-and-observation.pdf#page=2) · [Construction Algorithm](splitting-and-observation.pdf#page=6) · [Line](splitting-and-observation.pdf#page=15) |
| Check the proofs | [Lean guide](src/lean/README.md) · [Index of declarations](src/lean/results.csv) |
| Compare the calculations | [Card procedure in Python](src/python/README.md) · [Signed calculation in Rust](src/rust/README.md) |

Keep the extracted folder together. Open the HTML file in a browser. For a hand check run `python3 -IB src/python/reference.py` from this folder. For local verification with the [prerequisites](tests/README.md) installed, run

```bash
bash src/verify_results.sh --offline
```

The command prints the path of a fresh report. Proofs, tests on finite inputs and the paper's cost analyses have different scopes. The [guide to the checks](tests/README.md) explains them.

## Subject classification

- **Primary Subject** `math.RA` — Rings and Algebras
- **Secondary Subjects** `math.LO` — Logic · `math.GR` — Group Theory
- **[MSC2020](https://msc2020.org/)** Primary `20M14` · Secondary `08A30`, `20K30`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/splitting-and-observation>\
**Website** <https://vasja34.github.io/preprints/math-SO/splitting-and-observation/>\
**DOI** <https://doi.org/10.5281/zenodo.25772448>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *Mathematics of Splitting and Observation — Foundations*. Research preprint, 2026. Accompanied by *A Card That Does Nothing*. Codex provided AI assistance. The ORCID belongs to Vadim Moldavsky, the corresponding author. Please send corrections to [vajsa34@gmail.com](mailto:vajsa34@gmail.com).

```bibtex
@misc{moldavsky2026splitting,
  doi = {10.5281/zenodo.25772448},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Mathematics of Splitting and Observation — Foundations},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint. ORCID for Vadim Moldavsky. Codex provided AI assistance.}
}
```
