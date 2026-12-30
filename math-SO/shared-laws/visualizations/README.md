# The Five Answers That Fooled Us

**Website** <https://vasja34.github.io/preprints/math-SO/shared-laws/>

Open the [Reader Lab](../dashboard.html) directly from disk. Keep the [companion](../shared-laws-companion.pdf) and [paper](../shared-laws.pdf) beside it. No server, network access or third-party scripts are needed.

Try a strip of length 7, then 15. In the moving-mark section change the setting to 7 and test t = 0, 3 and 4. Both 3 and 4 work. The paper scans even choices, so its first hit is 4. The Lab also allows odd trials. Look at the dots to see why no value of t can work at an even setting. In the final comparison exchange the two lists.

The [template](reader.html.in) includes fixed examples for script-free use. The [initial state](tables.js) and [calculations](reader.js) drive each interactive result. Each section has its own reset. Back and Forward restore the controls. Print retains the selected results. The [diagram](strip.svg) carries the first comparison into the article README.

After editing a local copy, rebuild with `python3 -IB visualizations/dashboard.py --write` from the reader directory. Omit `--write` to check the exact bundle, including its content security hashes. The [browser checks](../tests/test_dashboard.py) exercise live, static and print behavior.
