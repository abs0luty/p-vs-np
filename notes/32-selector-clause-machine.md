# 32 — The selector-clause machine

`PVNP/CNFSel.lean` (665 lines): `selClauseM : Machine 1` (18 states, one-way write) turns the
serialisations of a selector literal `y_i` and a clause `c` into the serialisation of the guard clause
`(¬y_i ∨ c)`. This is the per-clause workhorse of `orCNF`'s selector layer.

## Exact run

```
selClauseM_run : run selClauseM ((encLit y ++ encClause c).length + 5) (startCfg …) halts,
  work content = encClause (Lit.neg y :: c)
```

Exact time `|input| + 5`, linear, not just an upper bound; `selClauseM_run_canon` gives the same on the
canonical `selIn p v cl` layout, and `selClauseM_absorbing` completes the machine picture.

## Correspondence to the pure functions

```
selClause_enc_neg  : encClause (Lit.neg ⟨i,true⟩ :: cl) = encClause (⟨i,false⟩ :: cl)
encCNF_singleton   : encCNF [c] = [true,true] ++ encClause c ++ [false,false]
selClauseM_emits_guard : for cl ∈ shiftCNF ds.length C (with ds[i]? = some C),
  the run writes encClause (⟨i,false⟩ :: cl) and (⟨i,false⟩ :: cl) ∈ orCNF ds
```

So the machine's output is exactly `orCNF`'s guard literal, and the clause core sits inside the
formula frame by `encCNF_singleton`.

## A correction to the brief: the big clause is Θ(B²), not linear

I had asked for a big-clause emitter `(y_0 ∨ … ∨ y_B)` in time linear in `B`. That is impossible:
`encLit ⟨i,true⟩` has `i+4` bits, so `encCNF [[⟨0,true⟩,…,⟨B,true⟩]]` has `Σ_{i≤B}(i+4)+4 = Θ(B²)`
cells. Any machine must write `Ω(B²)` cells and so take `Ω(B²)` steps — still polynomial, and
`B = witnessBound` is polynomial in `|x|`, so `B²` is enough for the general Cook–Levin emitter. The
linear spec was wrong; the honest target is exactly-`Θ(B²)`.

## Remaining for the full selector emitter

(i) the Θ(B²) big-clause emitter; (ii) wrapping clause cores in the `[true,true]`/`[false,false]`
frame; (iii) an outer driver over the disjunct/clause list; (iv) the `pinInputs`/gate-list block.

Main build after merging: 120 jobs; footprints `[propext]`/`[propext, Quot.sound]`; no `sorryAx`.
