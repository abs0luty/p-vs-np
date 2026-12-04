# 46 — The G1 header handoff and the composite machine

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

**The composite now decides `G1`.** The missing first-halt/state-range lemma is proved
(`g1HoM_first`), via a `hoSafe` predicate with chain combinators and two generic scan invariants, so
`hdon` is entered only at the final finalize. With step/run embeddings and the two bridges,
`g1M_hdr_accept` follows:

```
g1M_hdr_accept : w[L]? = some false →
  ∃ t, g1M.isHalt (run g1M t (startCfg g1M (x, w))) = true ∧
       g1M.accept (run g1M t …) = G1 x w
```

The rejected all-true header is `g1M_reject_all_true`. The time bound is also proved without nonlinear
tactics: `hoRSteps_le : hoRSteps n b ≤ n(4n+2b+14)`, `hoTime_self`, and
`g1M_hoTime_bound : 2L+4+hoRSteps L 0+3 ≤ 21·(|x|+|w|+1)²`.

## `G1CleanTarget`

Stated, not faked. The polynomial bound is now proved (`g1M_hoTime_bound`). Two obligations remain: a
bounded sweep to zero the parse phase's leftover budget (`rewindEraseM` only preserves an already
all-false tape, so it cannot erase the residual trues), and the composite first-halt (`g1ParseM` needs
a first-halt analogous to `g1HoM_first`) before assembling with `CleanRun.comp`.

Main build: 144 jobs; no `sorryAx`.
