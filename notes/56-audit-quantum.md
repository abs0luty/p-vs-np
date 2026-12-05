# 56 — Quantum-track audit: one overreach, one loose definition, both fixed

An independent audit checked the two new quantum formalisations (`Deutsch.lean`,
`BernsteinVazirani.lean`). The theorems were sound; two pieces of prose were not.

## Fixed

**1. The Deutsch barrier claim was false as written.** The header and the separation docstring called
the result "the miniature of the relativisation obstruction to `P = BQP`". The promise problem is
decided by a deterministic two-query algorithm, so it belongs to `P^A` as well as `BQP^A`; this oracle
therefore separates *query complexities*, not the classes, and cannot ground the barrier. Both passages
now say exactly that, and point to Simon and recursive Fourier sampling for the superpolynomial
language-level separations. Notes 54 and 55 carried the same overreach and are corrected.

**2. `prob` in BV was described as the Born rule without its hypothesis.** `a² + 2b²` is the squared
modulus only when `a·b = 0`; every amplitude in the circuit has zero √2-part (proved in the file), so
the theorems are unaffected, but the general definition and header needed the caveat. Added, along with
a note that the `re`/`im` field names are historical (the second coordinate is the √2 coefficient).

## Checked clean

* `Q2` arithmetic, Hadamard signs and constants, hand-expanded outputs for two Deutsch functions and
  one BV secret — all match the theorems.
* The deletion-tree lower bounds are airtight (the adversary respects the promise; the query count at
  threshold 2 is equivalent to depth).
* Axiom hygiene: `propext`, `Classical.choice`, `Quot.sound` only; `one_query_insufficient` and
  `bvTree_correct` are axiom-free; `decide +kernel`, not `native_decide`.
* Packaging note: the `qdeutsch` clone lacked `import PVNP.Deutsch` in its aggregator, but the main
  repository imports it; Lake compiles the module either way.

Main build: 154 jobs.
