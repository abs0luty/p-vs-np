# 40 — The framed big clause: 22 states, and why not 21

`PVNP/CNFFrame.lean` (677 lines): `framedBigM : Machine 1` emits the framed formula directly.

```
framedBigM_run : after 3*(B*(B+1)/2) + 19*B + 27 steps (halt),
                 work content = encCNF [bigLits B]
framedBigM_emits_encCNF : the same, stated via encCNF_bigOut / bigOut_succ
framedBigM_absorbing
```

Exact content and exact `Θ(B²)` time. Thirty `fstep_*` one-step lemmas and the phase lemmas
(`fseek_total`, `fscan_total`, `fdrag_run`, `fblock_run`, `fInit_run`, `ffinish_run`, `fmain_run`)
are ported verbatim with state numbers shifted by one; the arithmetic `S`/`SS`/`PT` is reused from
`CNFBig`. Footprints `[propext, Quot.sound]`.

## A correction to the brief

I asked for a "21-state copy" with time `+27`. Those are incompatible: the leading frame `[true,true]`
needs one more state than `bigClauseM`'s two-bit tag, and the four trailing `false`s need one more
ending state, so a verbatim core with time `+27` has `Q = 22`. A genuine `Fin 21` machine would have
time `+26` (fold the first trailing append into the block-dispatch step). The agent delivered the
time-correct 22-state machine and left the `Fin 21`/`+26` variant described as a mechanical edit.

## Empirical check

`#eval` (removed afterwards) confirmed for `B = 0..4`: halting at exactly `tB B = 3*(B*(B+1)/2) +
19*B + 27`, not halting at `tB B - 1`, and content `encCNF [bigLits B]`.

Main build: 136 jobs; no `sorryAx`.
