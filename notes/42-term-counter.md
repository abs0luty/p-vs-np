# 42 — The term-delimited counter: per-token cycles proved, the induction open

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

## The gap

The structural `C`-induction producing one theorem — from `encC C ++ rest`, halt at 23 with tape 1 after
`encC C` and `work.left = replicate C.numGates true` — is not proved. It is not a correctness problem:
the agent validated the whole token loop by exhaustive simulation over token sequences up to length 4
and over real circuits. The blocker is Lean elaboration: symbolic `run (termTime C p g) c` produced
nested `run`/`SW`/`List.length` terms whose `whnf`/`rw`/`omega` exceeded even
`maxHeartbeats 20000000`. A likely fix is a variable-fuel reformulation keeping `T` opaque to `whnf`;
that is the concrete next step, and the term layer (`termTime`, `termC_run`, `termCountM_encC`) is
named as the residual.

## The G2 feed

The produced tape (`replicate (countGate (encTokList C)) true`, blank head cell) is exactly the
precondition of `cmpBudgetM_verdict_countGate`, so a G2 phase staging `encNat n`, `encNat s`, `tt` and
running `cmpBudgetM` accepts iff `numGates C ≤ s` — the computand of `budgetPhase_computand`. The
delimitation itself is unconditional at the token level; only the step-budget glue remains.

Main build: 140 jobs; no `sorryAx`.
