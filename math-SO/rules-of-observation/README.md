# [Splitting and Observation:<br>The Rules of Splitting, Observation and Counting][paper]

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can you tell which card is hidden?

A friend hides A or B. A lamp stays dark for either card. The lamp lights exactly when the whole hand can become a single C. You may exchange neighbours, trade A for AC, B for BC or C for AB, and reverse each trade. Your friend will add one card of your choice to the hidden card. You get one more look at the lamp. **Would you choose B or C?**

Try B first. Against A it makes AB, which gives C. Against B it makes BB. To check that BB cannot become C, keep track of the number of A cards minus the number of B cards. Every trade preserves that difference. It is −2 for BB and 0 for C. Start over with the original hidden card. Adding C leaves AC or BC, and you can take the extra C straight back out.

![The initial lamp is off on A and B. Adding B to each gives AB, reducible to C with the lamp on, and BB with the lamp off.](visualizations/substitution.svg)

One pair of matching readings can hide two different objects. A single later disagreement exposes the difference. In the [first experiment](dashboard.html#question), change what the lamp reads. Try counting A and B cards together and lighting the lamp for an even total. Adding B now gives two lights. Can any common addition separate the two hands with this lamp?

**Can the same plan fit both budgets?** [See the result in pictures](dashboard.html#first-reading) or [open the companion with a one-page guide](visualizations/companion-with-guide.pdf). The new opening leaf is numbered i. Printed page numbers in the [original companion](rules-of-observation-companion.pdf) stay the same.

## Can you make the lamp?

The original game supplied one. Take it away. Start with a question that always gets a yes. Allow yourself to reverse or combine answers, add fixed pieces, or ask for two nonempty piles passing tests of their own. Every original assembly X can split into X and C. Two always-yes questions therefore give another always-yes question, and a split demanding the impossible always fails. Repeating the construction leaves every answer constant.

[Change the rules](dashboard.html#bags). C now marks a place in the bag and stays there. Retire the original three trades. With two or more C cards present, the helper may insert or remove any number of AB pairs. With fewer than two, no packet move is available.

Compare CC with CCAA. Ask whether the bag can split into two indivisible piles. CC can. CCAA has two extra A cards that no pairing removes. Now add CC to each possible bag. Both fail. To recognize CCCC against CCCCAA, ask for four indivisible piles. Why must you pay for all four? [Hold one pile fixed](rules-of-observation-companion.pdf#page=3). Put the extra A cards in the other pile. Then change sides. A successful split has to withstand both attempts. The proof follows this demand through the entire question.

The [joint price theorem](rules-of-observation.pdf#page=14) treats a finite menu covering every side letter. It assumes unrestricted fixed additions and distinct states on the same active level. One division of the markers into blocks must fit the width and the depth together. [Try twelve markers](dashboard.html#budget). A width of 15 and a depth of 4 each work with enough of the other resource. Taken together they fail.

## Choose a route

This is the second paper in the Splitting and Observation series. It takes the three trades and signed arithmetic from *Mathematics of Splitting and Observation — Foundations*. Here counting begins with the act of repeating a join. The numbers used to record how often we wrote something belong to our description of the game. Which repeated instructions still act differently depends on the allowed splits.

| To explore | Read or try |
| --- | --- |
| The two hidden bags, with paper and pencil | [Can Two Pieces Hide a Difference?](rules-of-observation-companion.pdf) |
| The rules, construction and lower bounds | [Research paper][paper] |
| Products that agree on every identity with only C named | [Find the witness](dashboard.html#counts) · [The first success](rules-of-observation.pdf#page=10) |
| Adding instructions and substituting one into another | [Counting](dashboard.html#counts) · [One expansion per type](rules-of-observation.pdf#page=30) |
| A missing witness or a lost address | [One pair](dashboard.html#records) · [Six handles](dashboard.html#handles) |
| A single test on arbitrarily long inputs | [A whole level](dashboard.html#answers) · [Three classes of answers](rules-of-observation.pdf#page=24) |
| A forbidden addition | [One more place](dashboard.html#extra) · [The next width](rules-of-observation.pdf#page=23) |
| The proofs behind the statements | [Lean guide](src/lean/README.md) · [Declaration index](src/lean/results.csv) |

Separating a named pair is a different task from giving one answer rule for a whole infinite level. With AB as the only packet and two markers required and present, pair separation first costs four places and two rounds. Detecting a positive excess needs seven places and four rounds. Every finite sample of parity can be fitted at the first price. No finite question detects parity on the whole level. See the [limits of the result](rules-of-observation.pdf#page=29) for the open problem with restricted additions.

## Reproduce the work

Keep the extracted folder intact. Open [the Reader Lab](dashboard.html) offline or use the [paper exercises](visualizations/README.md). To try one plan, use Python 3.12 from this folder.

```bash
python3 -IB src/python/reference.py --plan 5 12 15 4
python3 -IB src/python/reference.py --plan 5 12 16 4
```

The first row has no tree. Its three blocks of four need 24 slots. The second gives `((3+3)+(3+3))` and needs 16. These are exact calculations for the displayed bounds.

With the [prerequisites](tests/README.md) installed, run the full verification from the same folder.

```bash
bash src/verify_results.sh --offline
```

The driver prints a fresh run directory. Open `formal-verification.txt` beside `stages.tsv` there. The [Rust calculation](src/rust/README.md) and [Python comparison](src/python/README.md) cover nine tables with 44,626 data rows. The default driver also builds the proofs and replays both roots. Adding `--quick` skips those formal steps.

## Subject classification

- **Primary Subject** `math.RA` — Rings and Algebras
- **Secondary Subjects** `math.LO` — Logic · `cs.CC` — Computational Complexity
- **[MSC2020](https://msc2020.org/)** Primary `20M14` · Secondary `08A30`, `68Q17`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/rules-of-observation>\
**Website** <https://vasja34.github.io/preprints/math-SO/rules-of-observation/>\
**DOI** <https://doi.org/10.5281/zenodo.25793604>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *Splitting and Observation: The Rules of Splitting, Observation and Counting*. Research preprint, 2026. Accompanied by *Can Two Pieces Hide a Difference?* Codex provided AI assistance. The ORCID belongs to Vadim Moldavsky, the corresponding author. Please send corrections to [vajsa34@gmail.com](mailto:vajsa34@gmail.com).

```bibtex
@misc{moldavsky2026rules,
  doi = {10.5281/zenodo.25793604},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Splitting and Observation: The Rules of Splitting, Observation and Counting},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint. ORCID for Vadim Moldavsky. Codex provided AI assistance.}
}
```

[paper]: rules-of-observation.pdf
