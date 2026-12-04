# 46 — The G1 header handoff

`PVNP/GateG1Handoff.lean` (1328 lines) closes the exact gap recorded at the end of the parse phase: the
header's emitted trues are walked back and doubled into the parse budget.

## The handoff machine

`g1HoM : Machine 2` (19 states) has three parts: a prelude that walks to the left end of the emitted
`L` trues and back; `L` doubling rounds, each erasing the leftmost source `true` and appending two
budget trues (`(a,b) ↦ (a−1,b+2)`, cost `2(a+1)+2b+14`, `hoRound`); and a finalise step onto the first
budget cell.

```
g1HoM_run : from ⟨replicate L true, false, []⟩ with tape 1 at L+1,
  after 2L + 4 + hoRSteps L 0 + 3 steps, state = hdon, inputs unchanged,
  and the work tape is Tape.Agree (restWork L [])
```

The conclusion is `Tape.Agree`, not equality: the zipper shape differs, and the parse phase is
`Agree`-invariant via `run_agree`/`Tape.agree_*`, so this is exactly what is needed. (`hoRSteps L 0`
is the recursive round count; the closed form `3L²+13L` is true but not machine-proved, since the line
is Mathlib-free and `omega` is linear.)

## The composite `g1M`

`g1M : Machine 2` (42 states) embeds the header (0/1/2), the handoff (3..21), and the parse phase
(22..41), with bridges at the handoff halt and the reject state.

```
g1M_absorbing
g1M_hdr_run : after L+1 steps, work = ⟨replicate L true, false, []⟩,
  state ok on a terminated header, reject if all-true, tape 1 at L+1
g1M_reject_all_true : the all-true witness halts and rejects
```

**Not yet proved:** the composed accept theorem `accept (run g1M …) = G1 x w` for the terminated path.
The precise missing lemma is a first-halt/state-range fact
`∀ t < T, (run g1HoM t c0).state ≠ hdon`; with it, run-agreement lifts the handoff to the parse start,
and `g1ParseM_run_after_header_G1` finishes. Both endpoint theorems are already in place.

## `G1CleanTarget`

Stated, not faked. Two obligations remain: erasing the parse phase's leftover budget to all-`false`
before the cleanup primitives apply, and proving the polynomial bound `2L+4+hoRSteps L 0+3 ≤
c·(len+1)^deg` by induction (no nonlinear arithmetic available).

Main build: 144 jobs; no `sorryAx`.
