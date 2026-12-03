# 34 — Conditional clean-run composition and the G2 phase

A `CleanRun` decides its function on *all* inputs, so a `G2` phase would have to re-parse malformed
witnesses even though the `&&` composition only needs its verdict when `G1` holds. Two files fix the
interface.

## `CleanRunWhen` and its composition

`PVNP/CleanRunWhen.lean` (266 lines):

```
CleanRunWhen M len f g  :=  ∃ deg c, Absorbing M ∧ ∀ args, ∃ t,
  t ≤ c*(len args+1)^deg ∧ isHalt (run M t …) = true ∧
  (f args = true → accept (run M t …) = g args) ∧
  (∀ s < t, isHalt (run M s …) = false) ∧ CleanCfg (run M t …)

CleanRun.comp_cond : CleanRun M1 len f → CleanRunWhen M2 len f g →
  CleanRun (seqM M1 M2) len (fun a => f a && g a)
```

The guard enters only at the acceptance point (`bool_and_guard_congr`: `f && a = f && g` whenever
`f = true → a = g`). There is also an iterable form for two guard-relative phases and
`comp_cond_polyTimeK`; non-vacuity is witnessed by `acceptNowM_cleanRunWhen` and
`moveCleanM_cleanRunWhen`. Footprints `[propext]`/`[propext, Quot.sound]`.

## The G2 obligation, named exactly

`PVNP/GateBudgetPhase.lean` (256 lines):

```
GateBudgetPhaseClean M := CleanRunWhen M len2 (G1 ∘ args) (G2 ∘ args)
RestOKGateClean_of_cond : CleanRun M1 G1 → GateBudgetPhaseClean M2 → CleanRun M3 G3 →
  RestOKGateClean (seqM (seqM M1 M2) M3)
```

plus the pure computand: under `G1`, `G2 x w = decide (countGate (encTokList C) ≤ s)` for the parsed
`C` (`budgetPhase_computand`). So the remaining obligation is precisely: on `G1`-true inputs accept
iff `countGate (encTokList C) ≤ s`, and on all inputs halt cleanly within the polynomial bound.

## Why a phase chain cannot be `seqM`-composed

The audit's point, confirmed here: `instDecodeM`, `offsetEmitM`, `countGateM`, `cmpBudgetM` end with
staged work tapes and displaced heads, not the `CleanCfg` a `seqM` stage must present, and
`countGateM` folds greedily over tape 1 (it does not stop at the end of the first parsed term). The
hand-offs must be internalised by a single walker that parses the term with the arity stack, counts
gates, compares the budget, and cleans up. Everything else is proved; once that one machine exists,
`RestOKGateClean_of_cond` assembles it with the existing G1/G3 stages without further glue.

Main build: 124 jobs; no `sorryAx`.
