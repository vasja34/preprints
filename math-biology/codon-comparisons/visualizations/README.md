# Exploring indexed comparisons offline

**Website** <https://vasja34.github.io/preprints/math-biology/codon-comparisons/>

Open [the laboratory](../dashboard.html) from the article folder. The two-pair example and the gap count share the CE comparison. The fixed and adaptive experiments each start from a fresh budget. In the adaptive experiment the selected ID supplies the answers. A mask chooses 32 pairs. The strategy reads their positions and filters the surviving IDs. Clear rows to start a new path. Use Reset all for the entire page. Browser history restores committed experiments.

[The first drawing](loops.svg) shows both states of the missing comparison. The [static branch table](../src/python/tree.csv), [profiles](../src/python/sites.csv) and [loss counts](../src/python/loss.csv) cover the other calculations. On the page a dashed inequality and an explicit sign reinforce the colour contrast. The text and worked values remain available with scripting off. The companion gives the [strategy calculation](../codon-comparisons-companion.pdf#page=3).

The [builder](dashboard.py) checks or rebuilds the page from the local HTML, CSS and JavaScript. Run `python3 -IB visualizations/dashboard.py` from the article root to compare bytes. Add `--write` only to rebuild a working copy. The scripts use the 27 table strings, reduced lists and strategy in [tables.js](tables.js). The [scientific tests](../tests/test_science.py) check them against the Python calculation. The browser never fetches data.
