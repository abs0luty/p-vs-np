# 42 — The term-delimited counter: the full C-induction is proved

`PVNP/TermCount.lean` (1751 lines): `termCountM : Machine 2` (27 states) delimits the first complete
circuit term from the tag bits and counts its gates. The per-token layer is fully proved; the
`C`-induction gluing it into one theorem is not.

## Layout

Two unary counters on the one work tape, `SW p g r`:

```
work.left = replicate p true ++ [false] ++ replicate g true,  cell = false,  right = replicate r false
```

`p` is the slot count (head-adjacent), `g` the gate count behind a `false` marker; slot ops happen at the
head, and a gate token drives a content-guided round trip across the marker.

## Exact cycles

`read_inp` (`i+2`), `read_not` (2), `read_and`/`read_or` (3), `read_idx` (`i+1`); `pop_*` (2 steps,
`SW p g r → SW (p−1) g (r+1)`); `push1`/`push2a`/`push2b` (1 step each, `p+1`); `check_pos` (2,
restore) and `check_zero` (2, halt at 23 with `work.left = replicate g true`); the marker round trip
`gateInc` (`SW p g r → SW p (g+1) r` in `2p + 2g + 5`); and the token compositions
`token_inp_cont` (`i+6`), `token_not` (`2p+2g+12`), `token_and`/`token_or` (`2p+2g+16`), plus
`pop_inp_underflow` — consuming at `p = 0` rejects in 2 steps, the machine analogue of `parseC`
returning `none`.

## The induction, proved

The structural `C`-induction is closed (file 2277 lines). `fuelC : Circuit → Nat → Nat → Nat` is the
opaque step count, recursing on `C`; per-token budgets depend only on `p` and `g`, never the scratch
index `r`. `fuelC_cont` composes a term's continuation from any slot count `p ≥ 2`, `fuelC_halt`
handles the final term at `p = 1`, and the list-level theorem is

```
termCountM_encC : from encC C ++ rest at position 0 with SW 1 0 r c,
  run (fuelC C 1 0) halts accepting at state 23, tape 1 after encC C,
  data unchanged, work.left = replicate C.numGates true
termCountM_encC_countGate : the same with countGate (encTokList C)
```

The earlier elaboration blowup was avoided by keeping `fuelC` opaque to `omega` (which then only sees
the linear atoms `fuelC a ..` and `a.numGates`) and by stating each per-token budget as a literal
function of the head token. One design detail is recorded in the file: the continuation carries the
scratch index existentially (`∃ r', SW (p−1) (g + numGates) r' …`) because `moveR` off an empty right
region floors at zero; the final theorem depends only on `work.left`, so nothing is lost.

## The G2 feed

The produced tape (`replicate (countGate (encTokList C)) true`, blank head cell) is exactly the
precondition of `cmpBudgetM_verdict_countGate`, so a G2 phase staging `encNat n`, `encNat s`, `tt` and
running `cmpBudgetM` accepts iff `numGates C ≤ s` — the computand of `budgetPhase_computand`. The
delimitation itself is unconditional at the token level; only the step-budget glue remains.

Main build: 140 jobs; no `sorryAx`.
