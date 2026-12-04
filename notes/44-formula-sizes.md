# 44 — Exact minimal De Morgan formula sizes for all functions on n ≤ 4

An exhaustive computation (in `formulaexp/`, committed with its scripts and results) gives the exact
minimum formula size of **every** Boolean function on `n ≤ 4` variables in two models. I re-ran the DP
independently: the recorded tables, histograms, maxima and parity values reproduce exactly, including
the per-function size tables for all 65,536 functions at `n = 4`.

## Models

* **B (leaf negation, De Morgan):** literals and constants are free leaves; `∧`/`∨` cost 1.
  `D(f) = 0` on seeds, else `min_{g∧h=f} D(g)+D(h)+1` and the dual for `∨`.
* **A (NOT counted):** variables/constants free; `∧`, `∨`, `¬` cost 1; the extra rule
  `D(f) ≤ D(¬f)+1` is not redundant (`¬(a∧b)` costs 2, pushing to leaves costs 3).

Both are least fixed points over all truth tables, computed level-by-level; no solution-space pruning.
Exactness of the recurrence rests on formulas being fanout-free trees (root decomposition), which is
argued in `RESULTS.md` §2 and is not machine-checked.

## Results

| n | funcs | max B | max A | parity B (gates) | parity B (leaves) | parity A | n² |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 0 | 1 | 0 | 1 | 0 | 1 |
| 2 | 16 | 3 | 4 | 3 | 4 | 4 | 4 |
| 3 | 256 | 9 | 12 | 9 | 10 | 11 | 9 |
| 4 | 65,536 | 15 | 19 | 15 | 16 | 18 | 16 |

The Model B leaf distributions for `n = 3, 4` match Towell's catalog entry for entry (max 10 and 16,
with exactly 114 functions at `L = 16` for `n = 4`), and parity's operator counts `3, 9, 15` match Russ
Cox's table. The exact parity leaf minima are `1, 4, 10, 16` — Khrapchenko's `n²` is attained at
`n = 1, 2, 4` and exceeded by one at `n = 3`, as expected.

## Validation

1. An independent brute force enumerating explicit formula trees (no recurrence) matches the DP for
   all 16 functions at `n = 2` (both models) and all functions of size ≤ 4 at `n = 3`, with the
   enumerated tree counts matching the closed forms.
2. An independent Dijkstra implementation agrees on every function at `n ≤ 3`.
3. Bellman optimality was re-enumerated over all root splits for every function at `n ≤ 3` and a
   sample at `n = 4` that includes all 114 + 60 hardest functions.
4. External comparison at the distribution level (Towell, Cox) — Model B only.

## Caveats

Model A at `n = 3, 4` has no external table; it rests on the same code path plus internal checks. No
witness formulas were materialised; the Bellman equality certifies existence. The DP-to-truth gap is
the fanout-free decomposition argument, not machine-verified.

Artifacts: `formulaexp/{dp.py, brute.py, check_bellman.py, RESULTS.md, results_n123.json,
results_n4.json, brute_results.json}`. Reproduce with `python3 dp.py 1 2 3` and `python3 dp.py 4`.
