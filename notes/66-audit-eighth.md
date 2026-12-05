# 66 — Eighth audit: documentation only

The audit of the merged DJ, Khrapchenko, and `pinInputs` files found no correctness defects; three
documentation items were fixed:

1. `DeutschJozsa.probInput` now carries the same zero-rational-part caveat as `prob` (every use is on
   `circuit`, where `circuit_re_zero` holds).
2. The DJ header calls `Q(√2)` a ring, not a field — no inverse or `Field` instance is used.
3. Note 59 now says the n=2 gap is constant (1 vs 3), the smallest instance of DJ's *asymptotically*
   exponential separation.

The audit confirmed: DJ amplitude constants (`√2/8 = 1/(4√2)`), the promise definitions, the adversary's
respect for the promise; Khrapchenko's `leaves` convention, the distance-one `edges` count and polarity
bookkeeping, and `khrap_arith`; and `pinInputs` matching its definition at `b = |x|`. It also noted the
Khrapchenko lower bound was one-sided at its snapshot — since closed by [note 65](65-parity-upper.md).

Main build: 168 jobs.
