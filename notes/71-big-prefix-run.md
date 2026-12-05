# 71 — The fenced big-clause emitter: exact run proved, first-halt open

`PVNP/CNFBigPrefix.lean` (737 lines) builds `bigPrefixM B`, a 21-phase machine on `(p, phase)` states
that scans `bigIn B`, emits the clause, doubles the prefix, and stops at the end of `bigIn B` rather
than at end-of-tape. The exact run is proved:

```
bigPrefixM_run : on bigIn B ++ rest, halts after 3·B(B+1)/2 + 20B + 27 steps
  with input head at B+1 and work ⟨(encClause (bigLits B)).reverse, false, []⟩
bigPrefixM_absorbing
```

with the phase lemmas `bp_main_run` (block loop), `bp_rw_aux`/`bp_rw_run` (rewind), `bp_end_run`
(terminators), and the scan/drag pieces parameterised in time.

## What is not proved

`EmitsBigPrefix B rest` — the link that needs a **first-halt** condition. The machine's `isHalt` is
`phase = 20`; phase 20 is entered only at the final step (from 19, which comes from 18, from 17 at
`p = B+1`), but the symbolic proof that no earlier configuration has phase 20 is not done. The natural
route is a phase invariant: during the main run phases stay ≤ 16 with phase 3 only at `p ≥ 1` (phase 3
with `p = 0` is the finish trigger), and the finish walks 17 → 18 → 19 → 20. That proof is
substantial and was not completed (the subagent endpoint failed repeatedly with network errors; a
hand attempt foundered on the phase bookkeeping).

So the `orCNF` emitter remains conditional on `EmitsBigPrefix` as recorded in
[note 64](64-orcnf-emitter.md) — but the hardest constructive part, the exact fenced run, is now
proved and in the build. `bigPrefixM_run`'s footprint is `[propext, Classical.choice, Quot.sound]`;
no `sorryAx`. The axiom audit now runs in the default build, so any sorryAx in this file would fail
`lake build` — it does not.

Main build: 178 jobs.
