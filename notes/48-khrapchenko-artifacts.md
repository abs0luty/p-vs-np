# 48 — The Khrapchenko formalisations: what exists, and what it is worth

A scout inspected the external Lean artifacts related to the parity formula-size bound and the exact
minima computed in [note 44](44-formula-sizes.md). Key claims spot-checked at source.

## Zenodo record 24543150 (2026)

A genuine 413-line Lean 4 proof, not statement-only: base cases, a gate induction with the AM-GM
step, and the parity corollary are real proof terms. Theorem: for every fanout-free De Morgan formula
computing parity on `n` bits, `n² ≤ leaves`; tightness proved only at `n = 2`. Axioms reported as
`propext`, `Classical.choice`, `Quot.sound`. Dependencies: Lean 4.33.1 and Mathlib (commit
`0df444a3`), so it is not directly usable in this Mathlib-free repository. It is a preprint, not
refereed, and the bundle ships no lakefile, so its build was not independently replayed here.

The exact minima `1, 4, 10, 16` are **not** Lean-proved in that record; they come from a separate
unverified Rust enumeration, which the record itself states.

## Better prior art: cslib-frontier

`CslibFrontier/Computability/Circuit/Boolean/Khrapchenko.lean` (380 lines, Mathlib-based) was committed
2026-10-15, forty-one days before the Zenodo record. Spot-checked at source: it contains

```
sq_le_leafSize_of_computes_parity   : n^2 ≤ F.leafSize   (F computes parity)
isLeast_leafSize_parity_two_pow     : the minimum is (2^k)^2
```

with no `sorry` or `axiom`. Its `leafSize_const = 0` matches this repository's Model B exactly, and it
additionally proves threshold/majority bounds. The Zenodo record's "no earlier formalisation" claim is
therefore wrong as stated (it inspected `leanprover/cslib`, not `cslib-community/cslib-frontier`).

This is strong prior art for the `n²` bound, but it uses Mathlib, so it cannot be imported here; it is
evidence that a Mathlib-free port is feasible, not a substitute for one.

## Cross-check of the exact parity minima (leaves)

| n | repo DP | Zenodo | published |
|---:|---:|---:|---|
| 1 | 1 | 1 | trivial |
| 2 | 4 | 4 | Cox 3 operators → 4 |
| 3 | 10 | 10 | Towell 10; Cox 9 → 10 |
| 4 | 16 | 16 | Towell 16 (114 hardest); Cox 15 → 16 |

The DP was re-run and Zenodo's histogram equals Towell's after merging his two constants into `L = 1`.
All three independent sources agree.

## The cslib-frontier registry

`Entries.lean` is a 13k-line `register_result` registry, but the named theorems are real declarations
in an active Apache-2.0 library with CI. Its MCSP entries are randomized NP-hardness and magnification
results (`partial-mcsp-rp-hard`, `multi-mcsp-np-hard`, `gap-mcsp-magnification`,
`gap-mcsp-oracle-circuits`) plus formula magnification; there is **no unconditional MCSP circuit lower
bound**. Registered circuit lower bounds include Khrapchenko parity, Andreev, and Razborov's middle-slice
`AC⁰[2]`. The repository was not built by the scout.
