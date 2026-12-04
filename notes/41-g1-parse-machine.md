# 41 — The G1 parse phase is simulated on the tape

`PVNP/GateG1Parse.lean` (1607 lines): `g1ParseM : Machine 2` (20 states) realizes the proved `St`/`step`
algorithm on the zipper work tape, and the simulation is proved.

## The encoding

`framesFlat (f::fs) = f :: true :: framesFlat fs` — one two-cell frame per open gate, top-adjacent to
the head; empty stack reads `false`. The depth budget is `budget n = replicate n true ++ [false]`,
carried in `cell`/`work.right` as `budget (2*(L − frames.length))`; a two-cell frame entry consumes two
budget cells. The canonical rest tape is
`restWork L frames = g1mkWork (framesFlat frames) (budget (2*(L - frames.length)))`.

## Exact macros

Each transition of `St`/`step` is a bounded `stepCfg` sequence with exact counts: `run_parse_nil` (1),
`run_parse_true_nil` (2), `run_parse_true_true_nil` (3), `run_leaf` (`(takeUnary rest).1 + 2`),
`run_parse_not_ok` (4), `run_parse_not_rej` (3), `run_parse_gate_ok` (5), `run_parse_gate_rej` (4),
`run_compl_nil` (3), `run_compl_true` (6), `run_compl_false` (6), plus the exact tape lemmas
(`push_work`, `pop_work`, `flip_work`, `peek_restore`, `cell_moveL*`).

## The simulation theorem

```
G1Enc L w p s c   — c encodes the pure state s at tape-1 position p (with frames.length ≤ L)
g1ParseM_simulates : fuel L s ≤ n → G1Enc L w p s c →
  ∃ t, isHalt (run g1ParseM t c) = true ∧ accept (run g1ParseM t c) = step L s
```

by strong recursion on the explicit fuel `bs.length*(L+2) + frames.length`. Corollaries:
`g1ParseM_run_from_header`, `g1ParseM_run_after_header` (from position `L+1`), and

```
g1ParseM_run_after_header_G1 : accept = G1 x w
```

Tape 0 is never read or moved (`g1ParseM_inputs0`). Footprints `[propext]` / `[propext, Quot.sound]`;
no `Classical.choice`, no `sorryAx`.

## Remaining gap: the header handoff

The parse phase starts at control `sP0`, tape 1 at `L+1`, and `restWork L []`. `g1HdrM_run` ends with
`work = ⟨replicate L true, false, []⟩` and tape 1 at `L+1`. Two mismatches: the header's `L` trues sit in
`work.left` (a one-tape machine cannot find their left end), and the budget needs `2L` cells, not `L`.
A handoff phase must walk back over the emitted trues, double the unary count into the budget region,
and compose; `rewindEraseM_cleanCfg`, `counterMachine_first`, and `CleanRun.comp` supply the rest once
it exists. `G1CleanTarget` is not claimed.

Main build: 138 jobs.
