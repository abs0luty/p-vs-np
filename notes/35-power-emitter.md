# 35 — A machine that emits `2^n` in unary, and the vacuity of `PowBoundExists`

`PVNP/PowMachine.lean` (694 lines) proves the meaningful power statement:

```
powVM_spec : ∃ t, isHalt (run powVM t (startCfg powVM (replicate n true, replicate n true))) = true ∧
             work.left.length = 2^n
PowExists_proof : PowExists
```

`powVM` has 11 states and reads only tape 0. The value is a unary run in `work.left`; each round reads
one tape-0 symbol and doubles the run in place, so after `i` rounds it is `2^i`. Doubling separates the
output (west) from the remaining units (east) with one blank marker cell: the marker probes east (one
unit consumed per `true`), each consumed unit is floated west across the output restoring every true
behind the head, and a fresh `true` is emitted at the far west end — two trues per unit. A prep pass
drags the head back west between rounds.

Exact configuration-to-configuration runs: `prep_reach`, `pw_west_aux`, `pw_east_aux`, `iter_reach`
(one round: output `o`, `r+1` remaining → `o+2`, `r`), `loop_reach` (`o + 2r`), `terminal_reach`,
`double_reach` (`PBnd n i → PBnd n (i+1)`), `outer_reach` (`PBnd n 0 → PBnd n i` for `i ≤ n`), and
`pow_halt_reach`. The design was also simulated step-accurately in Python for `n = 0…8`.

## The old Prop was vacuous

`PowBoundExists` (PVNP/LocalMulMachine.lean) asserts only that some machine halts on every pair of
unary inputs — it never mentions `2^n`. `PowBoundExists_trivial` proves it with a 2-state machine
that halts in one step, so the Prop carries no content. `PowExists` is the statement that should have
been used; the repository now has both, with the vacuity recorded rather than hidden.

Footprints: `[propext, Quot.sound]` for the power results, `[propext]` for the triviality. No
`sorryAx`. Main build: 126 jobs.
