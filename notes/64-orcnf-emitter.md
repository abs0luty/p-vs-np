# 64 — The outer `orCNF` emitter

`PVNP/CNFOr.lean` (820 lines) assembles the selector layer: big clause plus every disjunct's guard
block, with one fenced residual.

## Layout and target

For `ds : List CNF` with `m = B+1`:

```
orIn ds B  = bigIn B ++ blocksIn (orBlocks ds)
orOut ds   = encClause (bigClause ds) ++ blocksOut (orBlocks ds)
encCNF (orCNF ds) = [true,true] ++ orOut ds ++ [false,false]
```

`orBlocks` is the heterogeneous list of `(y_i, c)` pairs for `c ∈ shiftCNF m (ds[i])`, each block in
the `disjunctIn` selector-spliced layout.

## What is proved unconditionally

* The guard half: `disjunctM` generalised to a heterogeneous block list
  (`disjunctM_run_blocks`, exact content `blocksOut bs ++ [false]`), so one run handles all disjuncts
  with different selectors. `disjunctM_emits_guardPart` emits `(guardPart ds).flatMap encClause`, and
  time is linear (`disjunctM_guard_time_le`).
* A tape-preserving sequencer `catM`: `CleanRun.seqM` writes `false` at the handoff cell, so it cannot
  append outputs; `catM` follows the first machine to its first halt and hands off writing the current
  cell back and moving N. `catM_run` gives the exact `tA + 1 + tB` run.
* The core assembly, conditional on the big-clause prefix:
  ```
  orCNF_core_emitted : EmitsBigPrefix B (blocksIn (orBlocks ds)) → EmitsOrCNFCore ds B
  orCNF_formula_emitted / orCNF_formula_of_bigPrefix : the framed identity
  ```
  with `EmitsOrCNFCore ds B` = "some machine halts with content `orOut ds ++ [false]`".

## The one residual

`EmitsBigPrefix B rest`: a *fenced* big-clause emitter — from `bigIn B ++ rest`, halt with the input
head at `|bigIn B|` and work `⟨(encClause (bigLits B)).reverse, false, []⟩`. `CNFBig.bigClauseM` emits
the clause but scans to end-of-tape (consuming `rest`), rewinds the input head to 0, and leaves the last
bit in the cell; a `framedBigM`-style sibling with a delimiter-bounded scan and one extra right move
satisfies the spec. `PVNP/CNFBigPrefix.lean` now proves its exact run
([note 71](71-big-prefix-run.md)); only the first-halt condition and the `EmitsBigPrefix` existential
remain.

Footprints `[propext, Quot.sound]` only; no `Classical.choice`, no `sorryAx`. Main build: 166 jobs.
