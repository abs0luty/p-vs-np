# 67 — The pure `witnessLenCNF` decomposition

`PVNP/CNFWitnessDecomp.lean` (357 lines) proves that the CNF family `verifierCNF` denotes is exactly
what the verified emitter machines serialise — the bridge the machines were missing.

## The identity

`witnessLenCNF` is *definitionally* `orCNF` over the per-disjunct witness CNFs:

```
witnessLenDisjuncts M cT degT B x = (List.range (B x + 1)).map (fun ℓ => exactWitnessCNF M cT degT x ℓ)
witnessLenCNF_eq_orCNF : witnessLenCNF M cT degT B x = orCNF (witnessLenDisjuncts …) := rfl
```

No `Perm` or reindexing is needed: the selector/length bookkeeping lives entirely inside `orCNF`,
which only reads the list and its length.

## Clause set and length

```
witnessLenCNF_eq_shape : = bigClause ds :: (range (B x+1)).flatMap (guardedClauses ℓ (B x+1) (exactWitnessCNF … ℓ))
witnessLenCNF_eq_shape_bigLits : the head is bigLits (B x)
mem_witnessLenCNF_iff : cl ∈ witnessLenCNF ↔
  cl = bigClause ds ∨ ∃ ℓ < B x+1, ∃ c ∈ shiftCNF (B x+1) (exactWitnessCNF … x ℓ), cl = ¬y_ℓ :: c
witnessLenCNF_length : 1 + Σ_{ℓ ≤ B x} (exactWitnessCNF … x ℓ).length
```

plus lookup lemmas for `witnessLenDisjuncts` and membership corollaries for the big clause and guards.

## Machine-side agreement

```
orBlocks_witnessLenDisjuncts / blocksIn / blocksOut : the orIn/orOut block list is exactly
  the (y_ℓ, c) pairs of the decomposition
orIn_witnessLenDisjuncts : input = bigIn (B x) ++ the per-ℓ disjunctIn blocks
orOut_witnessLenDisjuncts : orOut ds = (witnessLenCNF …).flatMap encClause
encCNF_witnessLenCNF    : encCNF (witnessLenCNF …) = [true,true] ++ orOut ds ++ [false,false]
```

So the machine conventions and the pure CNF family agree clause for clause. Every theorem here is
machine-free and depends only on `[propext]` or `[propext, Quot.sound]`.

## Housekeeping

`CNFGuard` and `CNFBound` each declared `shiftCNF_length`/`guardedClauses_length`; the guard copies are
renamed `guard_*` so there is no ambiguous name across the imports.

Main build: 170 jobs.
