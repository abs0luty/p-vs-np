# 31 — The variable unary product is proved

The null result of note 27 is closed: `UnaryMulVariableExists` now has a proof, in
`PVNP/MulVariable.lean` (537 lines), for an explicit 8-state `mulVM : Machine 2`.

```
mulVM_halt_and_len : run mulVM (T m a + 1) (startCfg … (replicate a true) (replicate m true)) halts
                     with work.left.length = a * m
UnaryMulVariableExists_proof : UnaryMulVariableExists
```

`T` is the explicit loop time. Footprints are `[propext, Quot.sound]`; no `sorryAx`.

## The design that worked

Work-tape boundary invariant: `⟨replicate P true ++ [false], false, []⟩` — a sentinel `false` at the
west end, head on the blank east of the run. One outer cycle with tape 0 at position `i` and
`P = i·m`:

* OUTER reads tape 0; `some` advances it and enters EMIT; `none` halts after moving the work head one
  cell west, leaving exactly the `a·m` product cells.
* EMIT scans tape 1 from `0`, writing one `true` per symbol, stopping at `none` (position `m`).
* WEST pops the product run, dragging tape 1 left one cell per popped `true`; since
  `P' = (i+1)·m ≥ m`, the pops saturate tape 1 back to `0`.
* EAST scans east to the trailing `false`, restoring the boundary.

Two fixes over the failed first attempt: (1) positions are tracked through `InTape.pos` with
saturation, so no input-vector extensionality appears inside the loop; (2) the probe/check states
write the incoming cell back unchanged — the model writes the work cell every step, so the earlier
version was destroying popped `true`s.

Exact per-phase runs: `emit_total`, `west_run`, `east_run`, the cycle `cycle_run`, the loop invariant
`loop_run`, and the final theorem. Edge cases `a = 0`, `m = 0` are handled uniformly; the transition
table was also simulated directly for all `a, m ≤ 6`.

Main build after the merge: 118 jobs.
