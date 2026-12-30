# Reader Lab

**Website** <https://vasja34.github.io/preprints/math-SO/rules-of-observation/>

Open [dashboard.html](../dashboard.html) locally. The navigation index is numbered, and each entry is a real link. On a small screen use **Labels** to expand the names. Escape closes the index. The arrow controls undo and redo edits to one experiment. The index resets the whole page. The sealed bags and both resource calculations share four bounds. The positive-excess question always uses the sole packet AB. The restricted-addition experiment starts a separate setup.

The page has a paper route. With scripts disabled the worked problems, diagrams and PDF links remain available. Printing gives the fixed exercises, even if you changed the hidden device or selected just one of the two comparison rows.

## Try a case outside the guided sequence

In [Sealed bags](../dashboard.html#bags), take the menu AAB and the sides BAB and ABAA. Set the trigger to 9, markers to 24, width to 27 and depth to 5. The return word is AAABAA. One packet pairs two A cards with one B, so the two original states have values −3 and 1 on the scale counting A minus twice B. Adding the same return word makes their values 0 and 4.

In [Two bounds](../dashboard.html#budget), 27 places permit only three blocks. To hold 24 markers all three must have size eight. They take 48 slots. Five rounds allow 32. Raise the width by one. The first successful split uses 10 markers and 12 places on the left. Predict what happens if the left gets only 11 places. Compare the two child budgets before reading the final tree.

Try changing the menu to AB,A. Now all states are home. A feasible resource plan cannot make the two bags distinct. This is a failure of the promise. An input outside the displayed ranges instead gives an input message.

In [Counting](../dashboard.html#counts), try CBBABBCB for the coefficient of the product. Cancelling a pair and discarding C leaves BBBB. At length twelve only BBB works. Change every B in the reduced word to A. The witness reverses and the successful lengths stay the same. A search restricted to A-runs would have missed the first solution. The input limit of twelve is for this exercise. The theorem concerns every positive length.

## Sources

[The calculations](tables.js) use exact small integers. The [interface](reader.js) connects inputs, history and diagrams. [The page template](reader.html.in), [styles](reader.css), [navigation](navigation.js) and [index styles](navigation.css) are bundled into one offline page. The [opening illustration](substitution.svg) records the neutral-lamp experiment. Slot bars are proportional to the charged binary positions. The list below the bars gives the same data in words.

Check or rebuild the single file with Python from the reader folder. Rebuilding replaces the HTML with the result of the local sources.

```bash
python3 -IB visualizations/dashboard.py
python3 -IB visualizations/dashboard.py --write
```

The browser checks run under the [verification driver](../tests/README.md). They exercise the free inputs, rejected forks, diagrams, printed path, small screens, keyboard and navigation, and compare every row of the plan table.
