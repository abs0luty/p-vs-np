# 49 — The `orCNF` guard-set algebra

`PVNP/CNFGuard.lean` (386 lines) gives the exact clause-set characterisation the outer selector
emitter needs, machine-free.

## The actual definitions (followed, not the sketch)

```
shiftCNF k C            — shift by k (no disjunct index)
guardedClauses i m C    = (shiftCNF m C).map (fun cl => ⟨i,false⟩ :: cl)
orCNF ds                = [big clause] ++ (range ds.length).flatMap (guardedClauses …)
```

with `bigClause ds` the single clause of positive selectors `y_0 ∨ … ∨ y_{m−1}`. `pinInputs` lives in
`padCNF` and is not part of this algebra.

## Exact characterisations

```
mem_orCNF_iff : cl ∈ orCNF ds ↔
  cl = bigClause ds ∨ ∃ i C, ds[i]? = some C ∧ ∃ c ∈ shiftCNF ds.length C, cl = (¬y_i :: c)
mem_orCNF_iff_getElem : the same with i < ds.length and ds[i]'hi
orCNF_eq_shape        : orCNF ds = bigClause ds :: guardPart ds   (exact list identity)
perm_orCNF_shape      : Perm (orCNF ds) (guardPart ds ++ [bigClause ds])
orCNF_length          : (orCNF ds).length = 1 + (ds.map List.length).sum
```

`guardPart` resolves the `Option` lookup by `getD`, so the `Perm` and membership statements are
index-free.

## Driver counterpart and freshness

`disjunct_driver_clauses_subset` is the machine-free form of `disjunctM_emits_guard`'s third conjunct.
Freshness is proved: shifted variables are `≥ ds.length` (`shiftCNF_var_ge`) while selector variables
are `< ds.length` (`selector_var_ne_shifted`), so every guard clause is `¬y_i` plus variables `≥ m`
(`guard_clause_vars`) and cannot equal the all-positive big clause. `bigLits_mem_orCNF_of_length`
re-states the big-clause membership under the `ds.length = B+1` hypothesis (renamed to avoid a clash
with `CNFBig.bigLits_mem_orCNF`).

Footprints: `bigLits_eq_bigClause` axiom-free; `bigLits_mem_orCNF_of_length` `[propext]`; the rest
`[propext, Quot.sound]` (from `List.mem_map` and `List.map_congr_left`, as elsewhere in the library).
No `Classical.choice`, no `sorryAx`. Main build: 146 jobs.
