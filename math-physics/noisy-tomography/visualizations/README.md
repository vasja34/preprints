# Rebuilding the offline experiments

**Website** <https://vasja34.github.io/preprints/math-physics/noisy-tomography/>

Open [dashboard.html](../dashboard.html) directly. All styles, tables and scripts are embedded with content hashes. There are no network requests for calculations. The links to the two papers use files in the same folder. With scripts disabled or during printing the hand calculations remain.

From the extracted article directory run

```bash
python3 -IB visualizations/dashboard.py
```

The program regenerates the expected bytes in memory and compares them with the page. After intentionally editing the sources use `python3 -IB visualizations/dashboard.py --write` to produce a new copy. The [template](reader.html.in), [experiment logic](reader.js), [tables](tables.js), [styles](reader.css), [navigation](navigation.js) and [index styles](navigation.css) require no external libraries. The first diagram also appears as [exchange.svg](exchange.svg).

## Reading the controls

1. Predict the change, select **Try 10**, then exchange A and B. The blue solid and mauve dashed paths carry the two readings. Window decimals may be rounded. The fractional gaps are exact.
2. Enter three new values. The reciprocal test rules on a diagonal fit only. The dial uses integers, including strict positivity and the closed upper endpoint. Each step redraws the retained half of the last interval. Up to 64 bisections are available.
3. The spectral iteration shares the entered triple. Changing it restarts both solvers. Only the iteration has a variable penalty. Its residual is the norm of the stationarity equation in floating arithmetic. The pure table is separate.
4. Compare the order of arrival with the sorted row. H uses a solid line and L a dashed line. Underlining marks the first crossing in the earliest successful complete block. **Copy estimates** transfers the three decoded values once. Editing a row can violate the promise. **Check hidden signal** reveals the audit only on request.
5. The continuous area is drawn by numerical quadrature. Exact equality sets a symbolic error tied to the selected factor. A decimal too close for the guard gives an inconclusive answer.
6. The units exercise uses the eight fixed intervals and one exact threshold. An input inside an unresolved interval calls for refinement.
7. Check the all-zero example and the scope of the guarantees. Local resets, the common reset, Back and Forward allow repeated trials. A worksheet budget is not a lower bound.

Use [the offline browser tests](../tests/test_dashboard.py) through the [test guide](../tests/README.md) for independent values, keyboard navigation, history, failed initialization, narrow layouts and print.
