# 68 — DJ at n=2 under bounded error, and two corrected premises

`PVNP/DJBounded.lean` (677 lines) analyses randomized classical algorithms for the n=2 Deutsch–Jozsa
promise. It refuted two constants I had asserted in the brief and proved the tight replacements.

## The corrected numbers

There are exactly **8** promised functions (2 constant + 6 balanced), and the exact optima are:

| queries | worst-case error | uniform-prior error |
|---|---|---|
| 1 | **1/2** (and attained) | 1/4 (always answering "balanced") |
| 2 | **1/4** (and attained) | 1/4 |

The textbook two-random-points algorithm (with replacement, tie-break 2/3 constant) has error exactly
1/3 on every promised function (`alg13_spec`) — correct but **not optimal**. Using distinct points with
tie-break 1/4 gives error exactly 1/4 (`alg14_spec`), and `alg14_beats_third` proves the 1/3 barrier
false. The one-query worst-case 1/2 is attained by a two-tree mixture (`alg1q_spec`); the claim that
one query has error ≥1/2 *on the uniform prior* is false — choosing "balanced" always has prior error
1/4 (`leafTrue_uniform`).

The lower bounds are finite adversary arguments: every depth-≤2 tree errs on at least 2 of the 8
instances (`errTotal_ge_two`), and every depth-≤1 tree on at least 2 of the four-function prior; the
randomized bounds `rand_lower_2`/`rand_lower_1` follow by weighting, and the constructions match, so
the constants are exact.

## The quantum comparison

```
quantum_vs_classical : one quantum oracle call, error 0 on the promise;
  classical 1 query worst-case ≥ 1/2; 2 queries ≥ 1/4 (matched);
  bounded error does not collapse the gap; exact classical still needs exactly 3 queries
```

## Model

Randomized algorithms are finite families of deterministic trees with `Nat` weights and explicit total
weight — rational probabilities, not an arbitrary probability space. All statements are exact integer
or rational inequalities. Footprints: standard kernel axioms; `leafTrue_uniform` is `[propext]`; no
`sorryAx`, no `native_decide`.

Main build: 172 jobs. [Note 57](57-quantum-query-targets.md)'s DJ constants are corrected: the 1/3
figure is the textbook algorithm's error, not the optimum.
