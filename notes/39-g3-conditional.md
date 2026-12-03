# 39 — The G3 phase: assembly, delimiter, and a machine-checked obstruction

`PVNP/GateG3Phase.lean` (475 lines) delivers the guard-relative G3 layer and proves that the obvious
reuse of the existing index pass is unsound.

## The assembly

```
G3PhaseClean M := CleanRunWhen M len2 (G1 ∘ args) (G3 ∘ args)
RestOKGateClean_of_cond2 : CleanRun M1 G1 → GateBudgetPhaseClean M2 → G3PhaseClean M3 →
  RestOKGateClean (seqM (seqM M1 M2) M3)
RestOKGateClean_of_cond_and : the same with the last stage taken directly as
  CleanRunWhen M3 len2 (G1 && G2) G3
```

derived from two applications of `CleanRun.comp_cond`, `gate_decomp`, and (in the first form)
`G3PhaseClean.guard_and`. Both forms are the same theorem with the guard hypothesis related; the
convolution is recorded so neither is mistaken for the other. `RestOKGateClean_of_cond2_polyTime2`
also lands.

## The computand and the delimiter

Under `G1`, `G3` is `allInpOK n (encTokList C)` / `inputsLt n C` for the parsed `C`
(`G3_eq_under_G1`, `G3_eq_inputsLt_under_G1`). A pure term delimiter is proved correct:

```
takeTerm_firstTerm : takeTerm 1 (encTokList C ++ rest) = encTokList C
```

so the first complete term of the encoded circuit is exactly `encTokList C`, independent of the trailing
table.

## The obstruction: a whole-remainder index walk is unsound even under G1

`G1` ignores trailing bits (`G1_accepts_trailing`), so running the index check over the whole witness
remainder would also fold the table. Formally:

```
full_remainder_walk_unsound : ∃ n C extra, inputsLt n C = true ∧ allInpOK n (encTokList C ++ extra) = false ∧ extra ≠ []
full_remainder_reachable_under_G1 : an honest G1-true witness with trailing table encToks [inp 2]
```

with `n = 1`, `C = inp 0`, `extra = [inp 2]`. So the delimiter is mandatory — a real correctness
constraint, not a convenience.

## The gap

No concrete `Machine 2` inhabits `G3PhaseClean`. The missing object interleaves `inpPassM`'s tag walk
and comparator with `scanTagM`'s slot counter, stops at the delimited term, and adds the tape-1 rewind
count and work erasure. Two structural obstacles are documented: `cmpResetM`'s reset scratch occupies
`work.left`, so the slot counter must sit below a `false` separator at which the reset stops; and an
input head cannot detect position 0, so the final tape-1 rewind needs a unary count of net right moves.
This is a multi-thousand-line tape-engineering job, not a corollary of `comp_cond`.

Main build: 134 jobs; no `sorryAx`.
