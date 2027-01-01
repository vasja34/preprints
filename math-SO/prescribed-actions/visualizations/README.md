# Six experiments in the Reader Lab

**Website** <https://vasja34.github.io/preprints/math-SO/prescribed-actions/>

Open [dashboard.html](../dashboard.html) offline. Trade places, test an arbitrary two-by-two parity matrix, compare chain growth, match depths, choose a correction and compare four saved precision settings. Each section has a reset. Back and Forward revisit changed selections. With scripts disabled the printed examples, equations and links remain visible. Print with the current selections to preserve the outcomes.

The order lists the colours of four leaves. The first occurrence is unprimed. In the correction experiment, raising the extra depth of the order-two device by one changes its third coefficient from 7 to 8. The second stays −1. In the final experiment use 14 bits and three terms to see 12288 excess candidates, then eight bits and four terms to remove them. These four comparisons in `tables.js` are verified in [actions.py](../src/python/actions.py). The browser recomputes the parity tests, chain sizes, site factors and device coefficients. Its last view reads stored results.

From the article root run `python3 -IB visualizations/dashboard.py` to compare the bundle or add `--write` to rebuild it after changing the template, data, styles or scripts. The [opening drawing](tree.svg) is a standalone rendering of the two initial shapes.
