# Where did the five points land?

**Website** <https://vasja34.github.io/preprints/math-pure/cubic-lifts/>

Open [the Reader Lab](../dashboard.html) as a local file. No server, installation, font download or network request is needed. Predict a landing place before revealing the row. Use the numbered rail to move between experiments. On narrow screens **Labels** expands it and Escape closes it. **Reset all** restores the first experiment. Browser history recalls submitted records, including generated replies.

## Try three runs

1. At [Choose a tilt](../dashboard.html#tilt), keep **41 · I**. Before choosing a slope look for the same smaller tilt at two different horizontal coordinates. Request the guided record. Enter 350 as your first prediction. Compare the marked lines, the odd entries and the two clues before solving. Repeat with **41 · II**. Add 1 at a spare tick. The heights still read correctly, yet the regenerated record fails.
2. Try **5 · Last slot** and then **5 · Odd depth**. These are different lifts above the same small equation. In the second run the two largest counts tie. Ask which entry equals the mean. Use [the companion derivation](../cubic-lifts-companion.pdf#page=7) to explain it without the program. For **5 · Forged record**, replace `12=5` by `17=5`.
3. Change the reduction or depth and test it. Choose a fresh hidden lift, enter your own, or supply a list of `exponent=coefficient` terms. The solver receives the design and the record. Only a successful comparison reveals a pair. In the [37 experiment](../dashboard.html#obstruction), choose any of 1,406 representatives. A second slope separates the two lifts tied for the first direction.

The [zero control](../dashboard.html#zero) compares two equations. Both sums vanish but line 1 is empty for only one. [Count the tilts](../dashboard.html#count) separates finite data from the infinite argument. [Phase and precision](../dashboard.html#price) lets you rotate both labels or move a sample between the two closest replies. A separate [signed ruler](../dashboard.html#ruler) accepts a complex tip for the fixed tilt 13 at 41². Predict a row, compare the closest marks and try (10, 0). Estimates are illustrative and can misorder very close marks. The segment uses a linear scale, enlarged to the width of the drawing.

## Bounds and sources

- Free input requires a smooth short reduction with prime between 5 and 499, depth at least two and modulus at most 250,000. Slope `auto` searches for the first nonzero ordinary pair. A manually supplied slope can also be zero. A refusal of that search alone settles no other direction. These are calculator limits.
- [Arithmetic](arithmetic.js) uses exact integers within this range, with BigInt for the discriminant. The [interface](reader.js) uses floating point only for drawings, random exercise selection and the rounded projection and distance experiment. Half-distance comparisons use the exact segment parameter. The [tables](tables.js) give the census from [density](../tests/data/density.csv) and [coverage](../tests/data/coverage.csv).
- The [opening drawing](five-lines.svg) also appears in the main README. Counts and labels accompany the colors. Rings mark the selected points, triangles mark flexes, and the reference is marked in words. Wide numerical rows scroll within their own tables.
- With scripts off or data missing, the paper route supplies a fixed example and checks. Printing selects that route. The [template](reader.html.in), [style](reader.css) and common navigation files build the single page.

From the article root `python3 -IB visualizations/dashboard.py` checks byte identity. In a working copy `python3 -IB visualizations/dashboard.py --write` regenerates the local page and its content security hashes. See [browser tests](../tests/test_dashboard.py) for interaction and [setup](../tests/README.md) for the complete check.
