# 37 — The big-clause emitter: Θ(B²), as predicted

`PVNP/CNFBig.lean` (830 lines): `bigClauseM : Machine 1` (20 states) emits the serialisation of
`(y_0 ∨ … ∨ y_B)`.

```
bigLits B = (List.range (B+1)).map (fun i => (⟨i,true⟩ : Lit))
bigOut B  = encClause (bigLits B)

bigClauseM_run : after 3*(B*(B+1)/2) + 19*B + 25 steps (halt), work content = bigOut B
```

The exact time is `Θ(B²)` — the note-32 correction predicted precisely this, since the literal
`⟨i,true⟩` has an `i`-long unary variable index. Per-phase it is `(B+4) + Σ_{k≤B}(3k+18) + 3`, closed
by `S_closed : S n = 3*(n*(n+1)/2) + 18*(n+1)` (proved via `Nat.add_mul_div_left`). The claim was also
checked by `#eval` for `B = 0…7` (halt times 25, 47, 72, 100, 131, 165, 202, 242, matching the formula).

Correspondence to the pure functions:

```
bigOut_eq_encClause  : bigOut B = encClause (bigLits B)
bigLits_mem_orCNF    : ds.length = B+1 → bigLits B ∈ orCNF ds
encCNF_bigOut        : encCNF [bigLits B] = [true,true] ++ bigOut B ++ [false,false]
bigOut_length        : (bigOut B).length = 4 + Σ_{i≤B}(i+4)
```

The input convention is `bigIn B` (a leading `false` sentinel before the unary count), stated in the
file header. A design detail worth keeping: the input-head rewind couples left moves to a round trip
over the just-written block; the drag first moves the input right by three to avoid saturating below
position 0 near the last block.

## What remains

The dedicated framed-formula machine (`encCNF [bigLits B]`) is not built: by `encCNF_bigOut` its
content is `[true,true] ++ bigOut B ++ [false,false]`, and a 21-state near-verbatim copy of
`bigClauseM` would prove it in `3*(B*(B+1)/2) + 19*B + 27` steps. The correspondence is already
proved, so this is mechanical duplication of the step lemmas.

Footprints: `[propext]` for the pure correspondences, `[propext, Quot.sound]` for the runs. No
`sorryAx`. Main build: 130 jobs; no `unsafe`/`partial`.
