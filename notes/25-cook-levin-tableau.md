# 25 — The Cook–Levin tableau: the equivalence is proved

The machine→circuit step was the largest gap in the Lean development: `PVNP/CookLevin.lean` proves
the reduction of an `NP` language to CNF satisfiability *conditional* on `MachineToCircuit`, a
`Prop` that no file constructed. `PVNP/Tableau.lean` now constructs the tableau circuit for a fixed
input tuple and proves both directions of its correctness.

## What was built

`PVNP/Tableau.lean` (2414 lines), imported from `PVNP.lean`, `lake build` green at 36 jobs, no
`sorry`, no `axiom`, no `native_decide`.

Given `M : Machine k`, `args : Fin k → BinStr` and a budget `T`, the file encodes a candidate run of
length `T` as a fixed-width bit string — one row per configuration, `T+1` rows — and builds a
`Tseitin.Circuit` checking the three defining clauses:

* row `0` is `startCfg M args`;
* consecutive rows are related by `stepCfg M`;
* the final row is halting and accepting.

Bit layout: `bitIdx Q k T t f j = (t*(k+6)+f)*(Q+T+1)+j`, with one-hot fields for state, input head
positions and work-tape side lengths, and raw bits for the work cell and tape contents. Since a run
of `T` steps from a blank tape moves no head more than `T` cells, `T+1` slots suffice.

## What is proved

Encoding and decoding roundtrip:

* `decState_encSigma`, `decHead_encSigma`, `decLeftLen_encSigma`, `decRightLen_encSigma`,
  `decLeft_encSigma`, `decRight_encSigma`, and `decRow_encSigma` (the last needs the run bounds).

Config-level theory:

* definitions `Tableau` and `AcceptsWithin`;
* `tableau_forced` — any tableau is the `run` orbit;
* **`exists_tableau_iff`** — `(∃ cfg, Tableau M args T cfg) ↔ AcceptsWithin M args T`.

Soundness (satisfying assignment ⇒ accepting run):

* `start_sound`, `eval_rowNonempty`, `eval_ohShift`, `decLeft_shift`, `decRight_shift`;
* `nextRow_sound` — one `nextRowConstraint` forces the decoded next row;
* `step_sound` — `stepCircuit` forces `decRow (t+1) = stepCfg (decRow t)`;
* `final_sound`, `tableau_sound`, and **`sat_imp_acceptsWithin`**.

Completeness (accepting run ⇒ satisfying assignment):

* `eval_startCircuit_iff`, `eval_nextRowConstraint_iff`, `start_complete`, `tableau_bounds`,
  `rowNonempty_complete`, `final_complete`;
* `cons_getD`, `tapeSideUpdate_length`, `contShift_eval_left`, `contShift_eval_right`,
  `nextRow_complete`, `step_complete`;
* **`tableau_complete`** — `Tableau M args T cfg → eval (encSigma M cfg T) (tableauCircuit M args T) = true`.

**The main theorem:**

```
theorem sat_iff_run (M : Machine k) (args : Fin k → BinStr) (T : Nat) :
    (∃ σ, Circuit.eval σ (tableauCircuit M args T) = true) ↔ AcceptsWithin M args T
```

Axiom footprints: `sat_iff_run`, `tableau_complete`, `nextRow_complete`, `tableau_sound`,
`sat_imp_acceptsWithin`, `decRow_encSigma` depend on `[propext, Classical.choice, Quot.sound]`;
`exists_tableau_iff` and `start_complete` on `[propext, Quot.sound]`. No custom axioms, no
`sorryAx`.

## Why the equivalence matters

A soundness theorem for a circuit that is never satisfiable would be vacuous — the failure mode of
[note 23](23-model-degeneracy.md), one level up. The earlier revision of this file had only the
soundness direction, so satisfiability of `tableauCircuit` was not established in Lean. With
`sat_iff_run` both directions are proved: the circuit is satisfiable exactly when the machine
accepts, so the soundness half now has content. The vacuity caveat is removed.

## What is still not proved

**1. The gate-count bound.** Proved. For a machine with `Q` states, `k` input tapes and budget `T`,
with `sc = Q + T + 1` and the explicit closed-form sum `gateB = startGateB + rowGateB + stepGateB +
finalGateB`:

* `startGateB = (Q + k*sc + 4*sc + 1)*11 + 2`
* `rowGateB = (k+3)*((sc+2)+1) + 2`
* `finalGateB = Q + 3`
* `readGateB = k*(sc+3) + 2`, `activeGateB = readGateB + 3`
* `nextLenB = Q + k*sc + 4*sc + 1`, `nextGateB = nextLenB*((2*sc+12)+1) + 2`
* `transGateB = activeGateB + nextGateB + 2`
* `stepGateB = (Q*3^k*2)*(transGateB+1) + 2`,

the theorem

```
theorem numGates_tableauCircuit_le (M) (args) (T) :
    (tableauCircuit M args T).numGates ≤ (2*T + 3) * (gateB M.Q k T + 1) + 2
```

is proved with footprint `[propext, Quot.sound]`. For fixed `Q, k` this is `O(T³)`, with dominant
term `Q * 3^k * (k*sc + Q) * sc`. A `C*(T+1)³` monomial corollary is not stated: reducing the
explicit closed form to that monomial needs nonlinear arithmetic unavailable without Mathlib, so the
exact bound is the deliverable.

The assembly uses the helper lemmas `numGates_le_of_mem_map`, `numGates_le_of_mem_flatMap` and
`numGates_le_of_mem_append`. The earlier blocker was substituting a `∀ c ∈ L` binder after
`List.mem_*`; routing membership through those helpers avoids it.

**2. No `MachineToCircuit` instantiation in this file.** The tableau takes the run itself as the
witness, so the circuit family is indexed by `args` (input plus witness) rather than by the input
alone. A `CircVerifier` needs a circuit that *computes* `stepCfg` from the verifier's witness bits —
a deterministic-simulation circuit, not a run-checker. That gap has since been closed elsewhere:
`PVNP/PPTapeCircuit.lean` and `PVNP/PPTwoTapeCircuit.lean` build the compute-circuit and prove
`P ⊆ P/poly` unconditionally, and `PVNP/CNFBound.lean` bounds the gate-list length and the CNF size.
What remains on this thread is the `Machine 1` serialiser for the general `witnessLenCNF` family,
named exactly as `EmitsWitnessLenCNF` in `PVNP/CNFSerial.lean`.

## Status

| piece | status |
|---|---|
| tableau encoding / decoding | proved |
| `∃ tableau ↔ accepts within T` | proved |
| circuit soundness | proved |
| circuit completeness | proved |
| `sat_iff_run` (full equivalence) | proved |
| polynomial gate count | proved: explicit `O(T³)` bound, `[propext, Quot.sound]` |
| `MachineToCircuit` | compute-circuit proved in `PPTwoTapeCircuit`; CNF size in `CNFBound`; `Machine 1` serialiser open |
