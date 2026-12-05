# 62 — Hidden shift on Z₂², exactly — and a correction to the brief

`PVNP/HiddenShift.lean` (479 lines, standalone, Lean core only): the boolean hidden shift problem for
the bent function `f(x₁,x₂) = x₁·x₂`, with an exact one-query quantum algorithm and a three-query
classical bound.

## The algorithm my brief got wrong

I specified preparing `Σ_x f(x)|x⟩` (the Fourier state) before the shift query. That is **wrong** for
this phase-oracle circuit, and the agent proved it: for `s = 0`, `O₀|ψ_f⟩` is uniform, one Hadamard
gives `|0⟩`, any diagonal ±1 correction leaves it there, and the final Hadamard spreads it again.
The correct standard algorithm prepares the **uniform** state `|+⟩^{⊗2}`, applies `O_s`, one Hadamard,
corrects signs by `sign f̂`, and applies a final Hadamard. (The claimed variant's first Hadamard alone
returns a basis state encoding `s`, but the mandated correction plus second Hadamard destroys it.)

## What is proved

All amplitudes are rational (`Amp := Rat`), so `probOut ψ x = ψ x²` is the exact probability.

```
fval = (1,1,1,-1) on (00,01,10,11),  gshift s x = fval (x ⊕ s)
walsh_fval_abs    : every Walsh coefficient of fval is ±2 (bentness)
correctSign_fval_spec : the sign correction is fval itself (self-dual), computable from f alone
alg_correct       : alg s = basisState s      (exact final state |s⟩)
alg_prob / alg_prob_zero : probability 1 at s, 0 elsewhere
alg_one_oracle    : one syntactic oracle use
```

Classical: adaptive decision trees branching on the oracle's ±1 answer. `two_shifts_agree` shows any
two queried points admit two shifts agreeing there, so depth ≤ 2 cannot decide; the explicit depth-3
strategy queries 0, 1, 2 and certifies the shift from the first −1 (or concludes `s = 0` when all are
+1). Hence

```
classical_exactly_three : 3 ≤ depth for every correct tree, and a depth-3 tree exists
hidden_shift_separation : one exact quantum query ∧ |s⟩ with probability 1 ∧ classical exactly 3
```

Footprints: standard kernel axioms; `hsTree_depth` is `[propext]`; no `sorryAx`, no `native_decide`.
Main build: 162 jobs. [Note 57](57-quantum-query-targets.md)'s description of the preparation is
corrected to the uniform state.
