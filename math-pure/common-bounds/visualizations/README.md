# Reading one entry

**Website** <https://vasja34.github.io/preprints/math-pure/common-bounds/>

Open [the lab](../dashboard.html) directly after extraction. Use the numbered sections or the browser history. The first picture is also [a standalone drawing](opening.svg). All data stay on the page. Reset restores the starting examples. With scripting disabled, follow the printed calculations and the links to the two PDFs.

| Stop | Prediction to make | A check |
|---|---|---|
| [Map](../dashboard.html#question) | Does sharpness at one cut fix all entries? | The shaded square includes the solid diagonal corners. The two hollow corners give no information. |
| [Carry](../dashboard.html#carry) | How much excess reaches the center? | Starting with nine units at (7/16, 9/16) forces at least four. This conditional inequality does not build the page. |
| [Contacts](../dashboard.html#contacts) | Can a first chord attain the answer? | Two chords improve four units to 24/5. The limit is five. |
| [Rates](../dashboard.html#rates) | Does halving the width halve both readings? | Match the three pairs of exact data by the equations under the table. One width can be the cube of the other divided by 256. |
| [Inverse](../dashboard.html#inverse) | Is an accepted length sufficient? | With downward rounding the length accepted at step ten falls short. Retain the error allowance. |
| [Grid](../dashboard.html#grid) | Does a stationary table solve the continuous problem? | Change a reading. Then subtract 1/8 from all five. Even the value at the origin can be wrong. |
| [Two bounds](../dashboard.html#prices) | Can both entries keep their individual minima? | The two increases must sum to at least 15 units. Try 0 and 15, then 7.5 and 7.5. |
| [Scope](../dashboard.html#scope) | What did a test determine? | Compare the original pairing, the ceiling and the cover. |

The map uses a grid of sixteenths. The inverse panel tests the printed quadratic law on its stated cuts. The grid experiment takes editable readings in units of 1/64 and measures error against that known law. Those restrictions are properties of the exercises. The general theorems have their own hypotheses.

[The template](reader.html.in), [styles](reader.css), [experiments](reader.js), [navigation](navigation.js) and table support are local. From the root run `python3 -IB visualizations/dashboard.py` to reproduce the HTML in memory and compare bytes. The [browser tests](../tests/test_dashboard.py) run under `bash src/verify_results.sh --quick`. This mode omits Lean compilation and kernel replay.
