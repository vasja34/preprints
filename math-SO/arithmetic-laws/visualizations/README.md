# Try it without a server

**Website** <https://vasja34.github.io/preprints/math-SO/arithmetic-laws/>

Open [dashboard.html](../dashboard.html) in a modern browser. The numbered index stays on the right. Select **Labels** on a small screen and use Escape to close it. Use Tab and Enter for the buttons. Undo and Redo work separately in each activity, keeping up to 50 changes. The reset in the index restores all the starting problems. Section links use the browser’s own history.

## Three paper routes

1. [Two boards](../dashboard.html#question). Start at (0,1). Can a second arrow three steps left ever get you one step left? Try another start. For a fresh bet take M = 6 and h = 2. A start of (1,−1) gives (2,18). Try (3,15), then (3,17). [Any start?](../dashboard.html#starts) extends the question to matrices outside this family.
2. [Two trays](../dashboard.html#trays). Put acc in pile Z, c on tray X and b on tray Y. Add o to tray X and check both comparisons again. In [Make a move](../dashboard.html#move), compare four copies of the neutral pile with five. Choose **My sheet** to enter a child list and two piles. [The empty box](../dashboard.html#box) keeps the unit and the two factors fixed while the proposed output changes.
3. [Hidden move](../dashboard.html#hidden). Deal A and deal B are repeatable. A fresh deal chooses a possible answer pattern at the selected bound. At scale two ask first at shift zero and then at three. Capture the answers before trying [the least price](../dashboard.html#price). The helper supplies replies. The reader receives no hidden matrix in the deduction. A change of bound starts a new round. The observer has to decide about the stated unit, even if another start might win.

Use [Read an order](../dashboard.html#order) to compare the two counting procedures and [Which level?](../dashboard.html#level) to change the information available to the observer. The [last section](../dashboard.html#map) points back to the proof of each claim.

## Scope and files

A preset supplies an example. Edit the fields to pose a different problem. The sheet editor accepts 12 names, the prepared chain up to 8 extra names, and the browser residue scan up to level 2500. Individual controls report their own integer ranges. These are limits of this tool. For larger cases use the [child-list program](../src/python/README.md) or the [derivation and algorithm](../arithmetic-laws.pdf#page=6). Input letters are case-sensitive. The board parameter M is the product of two jumps h and p. The sheet level m measures the marked row spacing.

The grid dots and integer readouts are exact at the indicated sampling step. Arrow lengths, tile shading and bars guide the eye. Text and tables give the values. The print and no-script routes retain the worked instances instead of the editable controls. Keep the PDFs beside the HTML file for page links.

[The arithmetic](tables.js) uses integer elimination and bounded searches. [The interaction code](reader.js) keeps controls, drawings and answers together. [The comparison drawing](boards.svg) is also in the article README. The [bundler](dashboard.py) checks the HTML against the local sources. From the reader folder run `python3 -IB visualizations/dashboard.py`. See the [tests](../tests/test_dashboard.py) for the experiment, history, keyboard, touch, print and failed-start checks.
