# The four-card experiment

**Website** <https://vasja34.github.io/preprints/math-pure/octahedral-orbits/>

Open [dashboard.html](../dashboard.html) locally. Hide a card, try the full list, then change the prime. The cards and drawings stay fixed to their labelled examples. Only the prime calculator changes with the input. It uses exact integer squares up to one million and verifies the small remainder tests independently. For every radicand with a root it takes the smaller positive root, constructs the six lifts, checks all sixteen incidences and filters the 24 motions in reverse card order. Each product is reduced before the next one. All sums of products are below 4 trillion in absolute value, within the exact integer range of JavaScript numbers. The [quaternion calculation](../src/python/reference.py) recomputes those counts. Without scripts the worked examples, explanations and vector drawings remain available.

[figures.py](figures.py) generates [the witnesses](witnesses.svg), [square remainders](squares.svg) and [the missing coordinate](geometry.svg). The first two show exact data. The height drawing is a Euclidean analogy. Read the equations on its right in the finite field. [reader.html.in](reader.html.in) embeds the SVGs with unique title and description identifiers. The tests compare them against the files.

From the article directory run `python3 -IB visualizations/figures.py` and `python3 -IB visualizations/dashboard.py` to verify the drawings and the offline bundle. Use `--write` after editing the corresponding sources. The HTML bundle contains its styles, navigation, tables and script hashes. The [browser checks](../tests/test_dashboard.py) cover keyboard controls, history, reset, invalid inputs, script failure, narrow displays and print.
