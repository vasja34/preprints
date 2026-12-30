# Reader Lab

**Website** <https://vasja34.github.io/preprints/math-pure/microscope-telescope/>

Open [the local Lab](../dashboard.html) directly. It needs neither a server nor an internet connection. The [template](reader.html.in) contains the worked run. The controls appear only after initialization. With scripts off the diagrams, intermediate tables and answers stay visible. The only random action is dealing four hidden scores in section 04. Use Reset all to restore the initial run.

* Sections 01 and 02 explore the line and the number of usable digits. Inputs include the slope, a positive integer multiplier through 90, one of four prime bases and a depth through four. Enumeration is exact. The list of residues is abbreviated when long.
* Sections 03 and 04 let the reader supply four integers from −12 to 24 and choose a balance. They show both sector readings and the repair terms. A tied gap contributes zero. Hidden trials use rank one and four integers drawn from −6 to 6. The fourth-price prediction always uses the visible deck.
* Section 05 varies signs, the diagonal and independent edge retention in tenths. Section 06 uses the actual depth from section 02 for its two boundaries. Moving the incoming image can invalidate the complex without changing either measured rank.
* Section 07 uses the two theoretical witness thresholds proved in the paper. Only the budget varies. In section 08 all 64 subsets can be tried. The expansion for the full matrix family uses the formula derived from the cited lower bound. Section 09 crosses the graph from section 05 with the visible scores from section 03, fixing the balance at one half. It reads the sign of each fundamental cycle by retaining the path and one extra edge. Reversing all signs at A preserves the readings.

[The calculations](tables.js) use bounded grids. The formatter verifies that each number is within the rounding tolerance of an integer in the stated units before reducing it. This is a display safeguard. The Python and Rust checks are separate exact comparisons. [The controls](reader.js) keep the current state during section changes. Reload to start again. An offline viewer that restricts history may disable backtracking between experiments.

The bundle has embedded styles, diagrams and scripts with a content policy tied to their hashes. From the article folder use these standard-library commands to rebuild after an edit and check the result.

```bash
python3 -IB visualizations/dashboard.py --write
python3 -IB visualizations/dashboard.py
```

The two scripts, the two stylesheets, the HTML template and the [static opening illustration](moves.svg) are included. [Browser checks](../tests/test_dashboard.py) exercise the active and printed versions. No interaction constructs the absolute shtuka or performs formal verification.
