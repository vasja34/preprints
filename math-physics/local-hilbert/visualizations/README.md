# Offline experiments

**Website** <https://vasja34.github.io/preprints/math-physics/local-hilbert/>

Open [dashboard.html](../dashboard.html) in a browser. The HTML file contains its drawings, styles, navigation, data and calculations. Keep it beside the PDFs for page links. The [opening drawing](signs.svg) is also embedded in the [article README](../README.md). A circle or square containing 1 denotes a changed parity answer.

- [Six answers](../dashboard.html#question) and [the sphere](../dashboard.html#sphere) share the card and move. Click bits or choose a preset. The selected word changes the sample answers. All sixteen words determine the joint count. No single sample decides the distance.
- [Count a question](../dashboard.html#changes) lets you select any mask through order four. Each row counts actual changes. Try size four and the first two cells of the top row. The killed and fixed counts are 8 and 2, giving 36 changes.
- [Change the scale](../dashboard.html#budget) checks exact squares using small integers. Its bars are rounded pictures of lengths. Try equality before advancing by one.
- [Test a plane](../dashboard.html#axes) takes squared readings for a supplied signed frame. The result stays covered until you reveal both signs. A small rounded discrepancy cannot be interpreted as an exact contradiction.
- [Three shifts](../dashboard.html#family) is a fixed exercise. Choose a row and target to see its votes. Changing only the target orientation breaks the certificate. The display recomputes the 512 frequency checks on each orientation. The four-bit selector below it checks all 225 short steps and the mean and minimum of the three partner costs. Swapping the last sign leaves the partner lengths unchanged but breaks 60 short caps.

The whole-number input ranges are local calculator limits. The proofs quantify over their stated domains. Browser Back and Forward restore committed input states. Reset all returns to the initial data. On small screens use Labels, then Escape to return focus. Written exercises and the section index remain usable without scripts. For the mathematical instructions see the [companion](../local-hilbert-companion.pdf#page=3) and [algorithm](../local-hilbert.pdf#page=6).

Run `python3 -IB visualizations/dashboard.py` from the article directory to check exact regeneration. With `--write` the same command replaces the bundled page using [the template](reader.html.in), [reader styles](reader.css), [exercises](reader.js), [data](tables.js), [navigation styles](navigation.css) and [navigation script](navigation.js). The content policy is bound to the generated CSS and script hashes. The [browser tests](../tests/test_dashboard.py) use offline contexts.
