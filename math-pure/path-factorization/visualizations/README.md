# Rebuild the offline triangle

**Website** <https://vasja34.github.io/preprints/math-pure/path-factorization/>

Open [the lab](../dashboard.html) directly. The guided menu, four editable bits, pairing and word sliders and error controls are independent. Use Reset all to repeat the first state. The index and browser history retain the current experiment. Without scripts the page contains the default counts, failed estimate and both worst errors.

[reader.html.in](reader.html.in) supplies static alternatives and the diagram in [triangle.svg](triangle.svg). [tables.js](tables.js) records the printed conclusions for the guided examples. [reader.js](reader.js) counts the user table, computes a terminating decimal by integer division for the gain bound and compares signed integer eighths for the rank check. The range of k is 0.25 through 0.50 by hundredths. Word lengths run from 2 to 12. The gain estimate concerns a perturbation, while the diagram shows the final order. The diagram is schematic. Exact measured face times are unknown.

From the article root use `python3 -IB visualizations/dashboard.py` for a byte comparison. To regenerate your own copy append `--write`. CSS, scripts and their integrity values are embedded. [Browser tests](../tests/test_dashboard.py) exercise both script modes, navigation, narrow screens, print visibility, all free tables and all 81 combinations of probe settings. The full offline checks are in the [test guide](../tests/README.md).
