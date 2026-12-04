# 51 — G1 cleanup: the residual is pinned down, the sweep is proved

`PVNP/GateG1Clean.lean` (924 lines) does not close `G1CleanTarget`, but it eliminates the uncertainty:
the parse phase's halt configuration is characterized exactly, and an all-false sweep is a proved
`CleanRun`.

## The parse's exact residual

`g1ParseM_simulates_cfg` strengthens the simulation to return the halting configuration, and `ParseHalt`
characterizes it:

* reject: state `sRej`, work `restWork L frames` for the open-gate stack at rejection;
* accept: state `sAcc`, work `accWork L` (empty stack, full `2L` budget, head two cells left);
* both: input 1 at `p + q ≤ |w|`, input 0 unchanged.

With bounds `ParseHalt_work_win` (residual cells lie within `[-2L−2, 2L+2]`) and
`ParseHalt_input_pos`. So the cleanup window is input-dependent but explicitly known.

## The sweep

`sweepWinM k` clears any tape whose stored cells lie within `k` of the head: `k+1` left writes, then
`2k+2` right writes, in `3k+3` steps, inputs untouched. Proved `sweepWinM_allFalse`, `sweepWinM_first`,
and `sweepWinM_cleanRun` — a genuine `CleanRun` of the constant-true function from a blank start.

## The three remaining obligations (exact)

1. **Parse first-halt.** `g1ParseM_simulates_cfg` returns *a* halting time, not the first. It reduces
   mostly to per-macro interior-safety lemmas; on the composite, all header and handoff states are
   non-halting by value and `g1M.isHalt (embPs p) = g1ParseM.isHalt p`.
2. **Input-dependent eraser.** `sweepWinM k` fixes `k` at build time; the residual window is `2L+2`.
   The budget sentinel on the right and the alternating `framesFlat` layout on the left support local
   end-detectors; the `shiftL`/`shiftR` shape lemmas are the machinery. Not built.
3. **Rewind-count emission.** The input-1 head must reach 0, so a unary count of the consumed bits must
   be emitted during the run above a `false` marker; `rewindTo0M` then consumes it. Not implemented.

`G1CleanTarget` is not claimed; no `CleanRun` of a `G1`-deciding machine is asserted.

Main build: 150 jobs; footprints `[propext, Quot.sound]`; no `sorryAx`.

## Follow-up: the three obligations resisted

A further round attacked all three and closed none. What it added (and what blocked it):

* `accWork_eq`, `budget_drop_headD_lt`, `budget_drop_headD_eq` — the head-of-dropped-budget facts the
  edge eraser's loops need. These are merged; nothing else from the round was.
* **Edge eraser** — designed and ~95% proved in scratch. The accept path was blocked on two
  Lean-mechanical points: `Fin accEraseM.Q` does not reduce definitionally to `Fin 4` in application
  elaboration (explicit-config workarounds still break the final `stepCfg` application), and a
  `shiftR (shiftR t n) 1 = shiftR t (n+1)` bridge (`rfl`) is needed to close the loop. The reject path
  needs two `framesFlat` detector facts (no adjacent falses; ends in `true`) that were not finished.
* **Rewind count** — confirmed structural, not an add-on. An input head cannot report its position
  (left moves saturate), a pre-emitted counter cannot survive the parse's input-dependent window, and
  the handoff overwrites left-emitted runs. The count must be emitted by the parse itself (a re-proof
  with a parallel counter track) or by a wrapper mirroring each input-1 move. `rewindTo0M_pos_zero`
  is ready to consume it.
* **Parse first-halt** — mechanical but lengthy: six terminal macros (≤ 4 steps) and five returning
  macros with non-halting exposed states, plus the recursive composition. On the composite, header and
  handoff states are non-halting by value, so this is the last mechanical piece.

`G1CleanTarget` remains unclaimed. The honest summary: the G1 machine decides `G1` with a quadratic
bound, its residual is characterized, and the sweep is a proved `CleanRun`; the clean-run wrapper is
blocked on a parallel-counter re-proof of the parse and a lengthy first-halt induction.
