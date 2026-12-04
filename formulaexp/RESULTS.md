# Exact minimal De Morgan formula sizes for all functions on n ≤ 4

Computed 2026-12-04 in `formulaexp/` with Python 3.13.9 and numpy 2.3.5.
Every number here is the output of an exhaustive computation over all
`2^(2^n)` truth tables; no function was skipped (`complete = true` in the JSON
for all eight runs).

Truth tables are bitmasks: function `f` is the integer `sum_j f(j) * 2^j`
over the `2^n` assignments `j`, and variable `i` is bit `i` of `j`.  The
per-function tables are saved in the JSON as `size_table_hex`, one byte per
function, function `f` at byte offset `f`.

## 1. The two models, precisely

Let `D(f)` be the minimum gate count.

**Model B — leaf-negation (De Morgan).**  Leaves are literals `x_i`, `¬x_i`
and the constants; every leaf has size 0.  Each `∧` and `∨` costs 1.
`NOT` is free: by De Morgan duality a formula for `f` dualises to a formula of
the same size for `¬f`.  Recurrence:

```
D(f) = 0                                          if f ∈ {0,1,x_i,¬x_i}
D(f) = min( min_{g∧h=f} D(g)+D(h)+1 ,
            min_{g∨h=f} D(g)+D(h)+1 )
```

**Model A — NOT is a gate.**  Leaves are variables `x_i` and constants, size 0.
Each `∧`, `∨`, `¬` costs 1.  Recurrence:

```
D(f) = 0                                          if f ∈ {0,1,x_i}
D(f) = min( min_{g∧h=f} D(g)+D(h)+1 ,
            min_{g∨h=f} D(g)+D(h)+1 ,
            D(¬f)+1 )
```

The `D(¬f)+1` rule is *not* redundant in Model A: `¬(a∧b)` costs 2 as
`AND + NOT`, whereas pushing the negation to the leaves (`¬a∨¬b`) costs 3.
Model B is the relaxation of Model A in which every negated leaf is free, so
`D_A(f) ≥ D_B(f)` for every `f` (verified pointwise; see §5).

**Constants.**  As specified, constants have size 0 in both models.  This
affects only the two constant functions: a constant *subformula* is never
useful in a non-constant function (`c ∧ s ∈ {0,s}`, `c ∨ s ∈ {1,s}` can be
replaced by `s` or a constant, never increasing the size).  Hence all
non-constant sizes are unchanged if constants must instead be built
(`0 = x∧¬x` costs 1 in Model B, 2 in Model A).  For comparison with the
literature we also report the Model B **leaf count** `L = G+1` for
non-constant formulas (`L = 0` for the constants by convention), which is the
standard De Morgan formula size.

## 2. Algorithm and why the DP is exact

*State.*  The function (truth table) computed by a subformula.  Formulas are
trees (fanout-free), so the two children of any gate are independent
subformulas and the cost is additive; this is exactly what makes a DP over
functions sufficient.  (For circuits it would not be: shared subformulas are
the whole difficulty.)

*Exactness of the recurrence.*  Let `L(f)` be the true minimum formula size.
  - `L(f) ≤ D(f)`: every finite value produced by the rules is realised by an
    actual formula — seeds are leaves, and a binary rule combines two formulas
    for `g`,`h` with a gate; the `NOT` rule prepends a `NOT` gate.  By
    induction on the derivation, `D(f)` is the size of some formula for `f`.
  - `D(f) ≤ L(f)`: take an optimal formula for `f`.  If it is a leaf, `f` is a
    seed.  Otherwise its root is `∧`, `∨` (Model B) or `¬` (Model A, unary);
    its children compute `g`,`h` with `L(f) = L(g)+L(h)+1` (or `L(¬f)+1`), and
    induction gives `D(g) ≤ L(g)`, `D(h) ≤ L(h)`; the corresponding rule then
    gives `D(f) ≤ L(f)`.
  Thus `D = L`.  This is a mathematical argument, not machine-verified.

*Search.*  The recurrences are a monotone system of inequalities.  Starting
from the seeds (all at distance 0), a level-by-level BFS finalises functions in
non-decreasing distance: at level `s`, all pairs of already-finalised functions
with sizes `a+b = s` are combined with bitwise `AND`/`OR` (and, in Model A, the
complement rule is applied to level-`s` functions), producing distance `s+1`.
When the smallest unfinalised function `f` is finalised, every optimal root
split has children of size summing to `D(f)-1 < D(f)`, so both children are
already finalised and the split was examined.  The search space is *not*
pruned: only already-solved results are skipped/deduplicated.  For n = 4 the
pairwise `AND`/`OR` products are evaluated with chunked numpy outer products.

Implementation: `dp.py` (numpy BFS), cross-checked by an independent
priority-queue implementation `solve_dijkstra` in the same file.

## 3. Results

All eight runs (two models × four values of n) are complete: 4, 16, 256 and
65 536 functions for n = 1,2,3,4.

### Summary

| n | functions | max size B | max size A | parity B (gates) | parity A (gates) | parity leaves (B) | n² |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 0 | 1 | 0 | 0 | 1 | 1 |
| 2 | 16 | 3 | 4 | 3 | 4 | 4 | 4 |
| 3 | 256 | 9 | 12 | 9 | 11 | 10 | 9 |
| 4 | 65 536 | 15 | 19 | 15 | 18 | 16 | 16 |

`B = leaf-negation`, `A = NOT counted`.  "Parity" is the XOR of all `n`
variables.  Leaves = gates + 1 for the binary formulas of Model B.

### Full histograms (gate counts)

Model B (leaf-negation):

| n | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | | | | | | | | | | | | | | | |
| 2 | 6 | 8 | 0 | 2 | | | | | | | | | | | | |
| 3 | 8 | 24 | 64 | 30 | 80 | 32 | 0 | 16 | 0 | 2 | | | | | | |
| 4 | 10 | 48 | 256 | 940 | 2048 | 5248 | 8672 | 11768 | 10592 | 11536 | 5472 | 6304 | 960 | 1472 | 96 | 114 |

Model A (NOT counted):

| n | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 1 | | | | | | | | | | | | | | | | | | |
| 2 | 4 | 4 | 6 | 0 | 2 | | | | | | | | | | | | | | | |
| 3 | 5 | 9 | 26 | 44 | 37 | 70 | 35 | 6 | 16 | 6 | 0 | 1 | 1 | | | | | | | |
| 4 | 6 | 16 | 68 | 228 | 568 | 1368 | 3060 | 4702 | 7228 | 9506 | 10626 | 7894 | 7652 | 6128 | 3736 | 1428 | 908 | 318 | 36 | 60 |

Model B leaf-count histogram `L` (constants `L=0`, literals `L=1`, otherwise
`L = gates+1`):

| n | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | | | | | | | | | | | | | | | |
| 2 | 2 | 4 | 8 | 0 | 2 | | | | | | | | | | | | |
| 3 | 2 | 6 | 24 | 64 | 30 | 80 | 32 | 0 | 16 | 0 | 2 | | | | | | |
| 4 | 2 | 8 | 48 | 256 | 940 | 2048 | 5248 | 8672 | 11768 | 10592 | 11536 | 5472 | 6304 | 960 | 1472 | 96 | 114 |

The Model B leaf tables for n = 3 and n = 4 are **identical** to Tables 1 and 2
of Towell's catalog (see §5).

### Hardest functions

| n | Model B: count at max, which | Model A: count at max, which |
|---:|---|---|
| 1 | 4 at 0 (all) | 1 at 1 (`¬x`) |
| 2 | 2 at 3: XOR, XNOR | 2 at 4: XOR, XNOR |
| 3 | 2 at 9: XOR₃, XNOR₃ | 1 at 12: XNOR₃ (XOR₃ is 11) |
| 4 | 114 at 15 (incl. XOR₄ and XNOR₄) | 60 at 19 (XOR₄/XNOR₄ are 18) |

For n = 4 Model B the 114 hardest functions have Hamming weights
`6 (8 functions), 7 (16), 8 (66), 9 (16), 10 (8)`; this count 114 matches
Towell's remark that exactly 114 n = 4 functions attain `L = 16`.  For Model A
the 60 hardest have weights `7 (6), 8 (48), 9 (6)`.

### Cross-model gap `D_A(f) − D_B(f)`

| n | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| 1 | 3 | 1 | | | |
| 2 | 6 | 10 | | | |
| 3 | 20 | 183 | 46 | 7 | |
| 4 | 168 | 12 574 | 28 098 | 21 480 | 3 216 |

The maximum penalty for counting NOT is 4 gates at n = 4.  Also
`D_A(¬f) − D_A(f) ∈ {−1,0,1}` for every function (verified for all n).

## 4. Parity versus the n² bound

Exact values, both models, and the standard leaf count:

| n | Model B gates | Model B leaves | Model A gates | n² |
|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | 0 | 1 |
| 2 | 3 | 4 | 4 | 4 |
| 3 | 9 | 10 | 11 | 9 |
| 4 | 15 | 16 | 18 | 16 |

**What Khrapchenko's theorem says.**  De Morgan formula size is conventionally
the **number of leaves**, not gates.  Khrapchenko (1971) proved that every
De Morgan formula for PARITY on n variables has **at least n² leaves**
(`L(⊕_n) ≥ n²`).  It is a *lower* bound; the matching upper bound `O(n²)` comes
from constructions (Yablonskii's recursion, recorded as `≤ (9/8)n²` in Jukna's
book).  For `n = 2^ℓ + k` the classical construction gives
`L = 2^ℓ(2^ℓ + 3k)`, i.e. `n²` when n is a power of two, and `2(2+3) = 10` for
n = 3.  Rychkov refined the lower bound to `n²+3` for odd n ≥ 5 and `n²+2`
for even non-powers of two.

**Our exact values confirm this.**  Model B leaves are `1, 4, 10, 16` for
n = 1,2,3,4, exactly the known exact minima; all are `≥ n²`, with equality at
the powers of two n = 1,2,4 and one above the bound at n = 3 (10 vs 9).  In
gate counts that is `0, 3, 9, 15`.  The naive recursion
`T(n) = 2T(n-1)+3` (with `T(1)=0`) gives `3, 9, 21` at n = 2,3,4 (and 45 at
n = 5); the exact n = 4 value 15 is strictly better, so the DP is finding
formulas beyond the naive recursion.

Model A is a different measure (NOT gates add size).  Its parity gate counts
`4, 11, 18` (n = 2,3,4) are all at least the Model B counts, as they must be;
they also happen to exceed `n²`, but `n²` is a statement about leaves of
binary De Morgan formulas and is not a bound for this model.

## 5. Validation

1. **Explicit formula-tree brute force** (`brute.py`; enumerates every
   labelled formula tree with multiplicity, no use of the DP recurrence).
   - n = 2, K = 5 gates, both models: all 16 functions reached, and the
     minimal sizes agree with the DP **exactly** (0 discrepancies).
   - n = 3, K = 4 gates: all functions with DP size ≤ 4 (206 of 256 in Model B,
     121 of 256 in Model A) are reached with exactly the DP size (0
     discrepancies).
   - Completeness certificate: the enumerated tree counts equal the closed
     forms `Catalan(k)·2^k·(2n)^(k+1)` (Model B) and
     `T(k) = 2·Σ_i T(i)T(k−1−i) + T(k−1)` with `T(0) = n+2` (Model A), for
     every k enumerated.

2. **Independent search implementation.**  A priority-queue Dijkstra
   (`solve_dijkstra`, pure Python) reproduces the BFS table for every function
   at n = 1,2,3 in both models (`dijkstra_crosscheck_ok = true`).

3. **Bellman optimality re-enumeration** (`check_bellman.py`).  For each tested
   function, *all* root splits are re-enumerated (containment-pruned:
   `g ⊆ f` for OR and `g ⊇ f` for AND, which is exactly the proposed
   `3^{|f|} / 3^{2^n-|f|}` split count) and the equation
   `D(f) = min(seed, splits, D(¬f)+1)` is checked.  This verifies both that no
   split is cheaper than the reported size and that some split achieves it.
   - Exhaustive for every function at n = 2 and n = 3, both models: all OK.
   - n = 4: 314 sampled functions in Model B (including **all 114** hardest
     functions) and 260 in Model A (including all 60 hardest): all OK.

4. **External published data.**
   - Towell's catalog (Zenodo, 2026) gives the complete n = 3 and n = 4
     distributions in leaf count: n = 3 is `2,6,24,64,30,80,32,0,16,0,2` and
     n = 4 is `2,8,48,256,940,2048,5248,8672,11768,10592,11536,5472,6304,960,1472,96,114`,
     with maximum 10 (n = 3) and 16 (n = 4, 114 functions, including parity).
     After the documented conversion (`L = gates+1` for non-constants,
     `L = 0` for the two constants), our Model B tables match **entry for
     entry** at n = 3 and n = 4, and the 114 hardest count matches.
   - Russ Cox's "Minimal Boolean Formulas" reports the minimum AND/OR operator
     counts for parity `3, 9, 15` at n = 2,3,4, states that parity is a hardest
     function at each of n = 2,3,4, and gives the n = 4 maximum as 15
     operators — all exactly our Model B values.
   - The Zenodo record "Khrapchenko's Formula-Size Bound in Lean 4" states the
     exact parity minima as `1, 4, 10, 16` leaves for n = 1..4, and that the
     `n²` bound is attained at n = 1,2,4 and exceeded by one at n = 3 — exactly
     our values.  (That record says the minima themselves come from a separate
     Rust enumeration, not from the Lean proof.)

5. **Internal invariants, checked on all functions.**
   - Model B: `D(f) = D(¬f)` for every `f` at n = 1,2,3,4
     (`complement_symmetric = true`), as De Morgan duality requires.
   - Model A: `D(¬f) ≤ D(f)+1` for every `f` (`complement_plus1_ok = true`).
   - `D_A(f) ≥ D_B(f)` for every `f` at every n
     (`count_ge_free_pointwise = true`).

## 6. What is proved computationally, and what is assumed

**Proved computationally (exhaustive, no solution-space pruning).**  The saved
size tables are the least fixed point of the stated recurrences over *all*
`2^(2^n)` functions.  The runs cover every function (for n = 4, all 65 536),
the Bellman equation was re-verified by enumerating every root split at n ≤ 3
and a sample at n = 4, and the free-model distributions coincide with an
independent published catalog at n = 3 and n = 4.

**Depends on the recurrence being exact.**  The identification of these values
with *true minimal formula sizes* rests on the root-decomposition argument of
§2.  That argument is a proof for fanout-free formulas (formulas are trees, so
children are independent and cost is additive), but it is not machine-checked.
The brute force checks the definition directly at n = 2 (all functions, both
models) and n = 3 (all functions of size ≤ 4), and the external catalog checks
the resulting free-model numbers for all n = 3 and n = 4 functions at the
distribution level.

**Not externally validated.**  Model A (NOT counted) at n = 3 and n = 4 has no
published independent table that we found.  Its n = 4 values rest on the same
code path as the validated n ≤ 3 runs plus the Bellman sample and the
invariants above; treat them as computed, internally consistent, but not
cross-checked against an external source.

**Other caveats.**  (i) Constants are free by the task's convention; this
changes only the two constant functions' sizes, as argued in §1.  (ii) No
witness formulas were materialised; the Bellman equality certifies recursively
that a size-achieving root split exists, hence that a witness exists, but the
trees themselves are not printed.  (iii) Runtime varies by a factor of several
with machine load (one n = 4 Model B run took 19.7 s under heavy external CPU
contention versus 2.2 s otherwise); the output is identical and deterministic.

## 7. Runtime

| computation | time |
|---|---|
| n = 1,2,3, both models (`python3 dp.py 1 2 3`) | < 0.1 s total (each run ≤ 0.05 s) |
| n = 4, Model B | 2.19 s |
| n = 4, Model A | 2.07 s |
| n = 4, both models (wall) | 4.4 s |
| brute force n = 2 (K=5), n = 3 (K=4), both models | 0.14 s |
| Bellman re-check n = 2,3 exhaustive + n = 4 sample | 2.6 s |

## 8. Files and reproduction

```
dp.py                  DP (numpy bucket BFS) + independent Dijkstra cross-check
brute.py               explicit formula-tree enumeration at n = 2,3
check_bellman.py       exhaustive root-split (Bellman) verification
results_n123.json      n = 1,2,3 results, both models, incl. per-function tables
results_n4.json        n = 4 results, both models, incl. per-function tables
brute_results.json     brute-force outputs and tree-count certificates
n123.log, n4.log       verbose run logs (per-level bucket sizes and times)
refs/formula_size_note.pdf   downloaded reference (Towell catalog)
```

Reproduce from `formulaexp/`:

```
python3 dp.py 1 2 3 --out results_n123.json
python3 dp.py 4 --out results_n4.json
python3 brute.py
python3 check_bellman.py
```

Each JSON result contains: model, n, number of functions, completeness,
assigned/unassigned counts, maximum size, gate-count histogram, parity and
majority sizes, the invariant checks, per-level timings, and `size_table_hex`
(the complete per-function size table).

## References

- V. M. Khrapchenko, "Complexity of the realization of a linear function in the
  class of π-circuits", *Mathematical Notes of the Academy of Sciences of the
  USSR* 9 (1971), 21–23.  (De Morgan formula size of parity is ≥ n² leaves;
  equals n² when n is a power of two.)
- A. Towell, "De Morgan Formula Size Catalogs for Small Boolean Functions",
  Zenodo, DOI 10.5281/zenodo.20636170 (concept DOI 10.5281/zenodo.19211131),
  2026.  <https://zenodo.org/records/20636170>  (Complete n = 3 and n = 4
  leaf-count distributions; 114 hardest n = 4 functions; historical summary
  and references to Khrapchenko, Rychkov, Lee.)
- R. Cox, "Minimal Boolean Formulas", 2011.
  <https://research.swtch.com/boolean>  (AND/OR operator counts; parity
  3, 9, 15 at n = 2,3,4; parity hardest at n = 2,3,4; n = 4 maximum 15.)
- "Khrapchenko's Formula-Size Bound in Lean 4", Zenodo record 24543150, 2026.
  <https://zenodo.org/records/24543150>  (Statement of the leaf-count theorem;
  exact parity minima 1, 4, 10, 16 leaves for n = 1..4; tight at n = 1,2,4 and
  exceeded by one at n = 3; minima from a separate enumeration.)
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms
  and Combinatorics 27, Springer, 2012 (context for Khrapchenko's method and
  the Yablonskii/Rychkov/Lee bounds, as cited by Towell).
