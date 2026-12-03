# 36 — The G1 algorithm is proved; the tape encoding remains

`PVNP/GateG1Machine.lean` (599 lines) proves the exact algorithm a G1 tape machine must run.

## The decision algorithm

`parseGo` is `parseC` with the circuit projection dropped:

```
parseGo_eq_snd    : parseGo F bs = (parseC F bs).map Prod.snd
parseGo_some_iff  : (parseGo F bs).isSome = (parseC F bs).isSome
G1_eq_parseGo     : G1 x w = (parseGo ((takeUnary w).1 + 1) (takeUnary w).2).isSome
```

`St`/`step` is the frame-stack algorithm: `frames : List Bool` records, per open gate, whether it still
owes a second child; a gate may be entered only while `frames.length < L` (the depth budget is exactly
`parseC`'s fuel); a leaf accepts immediately with the permissive `takeUnary` remainder (prefix
acceptance, trailing bits ignored, runaway `inp` accepted); completion cascades. Termination is by the
lex measure `(bs.length, frames.length)`. The key invariant:

```
step_parse_lemma : frames.length ≤ L →
  step L (.parse bs frames) = match parseGo (L+1-frames.length) bs with
    | none => false | some rr => step L (.compl frames rr)
framesDecide     : step L (.parse bs []) = (parseGo (L+1) bs).isSome
G1_eq_step       : G1 x w = step ((takeUnary w).1) (.parse (takeUnary w).2 [])
```

So the algorithm provably decides `G1`, including the permissive cases.

## The header phase machine

`g1HdrM : Machine 2` (three states) scans the unary header and is verified:

```
g1HdrM_run : after L+1 steps, work = replicate L true, halted,
  state 1 on a terminating false, state 2 when w is all true (the reject case)
g1HdrM_run_inputs : input 1 ends at position L+1 (terminated) or L (unterminated)
```

## What remains for `G1CleanTarget`

1. The tape encoding of `St`/`step`: one 2-cell frame per open gate over a `false` bottom sentinel,
   depth budget as a unary run in `work.right`, enter = two `moveR` (each consuming budget, rejecting
   when it reads `false`), exit = two `moveL`, leaves reading their unary index permissively. The gap
   is the step-level simulation proof that each macro is a bounded sequence of `stepCfg`s.
2. Stitching `g1HdrM` → parse phase → cleanup into one `Machine 2` and discharging `CleanRun`:
   absorbing, first halt, polynomial bound, clean end. The cleanup pieces exist
   (`rewindEraseM_cleanCfg`, `counterMachine_first`).

Main build: 128 jobs; footprints `propext`/`Quot.sound`; `parseGo_eq_snd` and `parseGo_some_iff` are
axiom-free.
