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

**1. The gate-count bound.** Partial, and further than before. The structural toolkit is proved:
`sum_map_const`, `length_flatMap_le`, `allReads_length_le` (`(allReads k).length ≤ 3^k`), the
per-constructor bounds `numGates_mkAll_le`, `numGates_mkAny_le`, `numGates_mkEq_le`,
`numGates_mkAnd_le`, `numGates_mkImp_le`, `numGates_mkLit_le`, and now the gadget bounds:

* `numGates_ohShift_le` (≤ 2), `numGates_contShift_le` (≤ 2);
* `numGates_nonemptyLen_le` (≤ `sc+2`);
* `numGates_leftHeadD_le`, `numGates_rightHeadD_le` (≤ `sc+3`);
* `numGates_cellNext_le` (≤ `sc+3`), `numGates_readMatchTape_le` (≤ `sc+2`);
* `numGates_readMatch_le` (≤ `readGateB`), `numGates_workMatch_le` (≤ 1),
  `numGates_activeMatch_le` (≤ `activeGateB`),

together with closed-form bound functions `startGateB`, `rowGateB`, `finalGateB`, `readGateB`,
`activeGateB`, `nextLenB`, `nextGateB`, `transGateB`, `stepGateB`, `gateB`.

The single missing lemma is `numGates_nextRowConstraint_le`:
`(nextRowConstraint M T t q0 wv wd ids).numGates ≤ nextGateB M.Q k T`. It needs two facts about the
explicit clause list: (1) every element is ≤ `2*sc+12`, a seven-way split of a right-associated
concatenation of five `List.map`s, one nested `List.flatMap` and a singleton, each discharged by
`mkEq_inp_bound` plus the gadget bounds above; (2) `list.length ≤ Q + k*sc + 4*sc + 1`, using
`length_flatMap_le` on the head group. The obstruction is tactic-level list destructuring, not a
mathematical gap; the unfinished lemma was removed rather than left broken or weakened.

With it, the chain would be `numGates_transitionConstraint_le`, `numGates_stepCircuit_le`,
`numGates_startCircuit_le`, `numGates_rowNonempty_le`, `numGates_finalCircuit_le`, and finally
`numGates_tableauCircuit_le`: `(2T+3) * (gateB M.Q k T + 1) + 1`, with dominant term
`Q * 3^k * (k*sc+Q) * sc` where `sc = Q+T+1` — **degree 3 in `T`**, with a `3^k` factor. None of
those is claimed yet.

**Correction.** My brief suggested a degree-2 shape, `(T+1)*(Q+T+1)*(k+6)*C` with `C` depending only
on `Q,k`. That is wrong: `stepCircuit` has `Q*3^k*2` transitions, each carrying a
`nextRowConstraint` of about `k*(Q+T)` clauses of about `Q+T` gates, repeated for `T` steps. The
honest closed form is cubic in `T` and the constant must absorb `3^k`. No final `numGates` theorem
is claimed; the agent declined to assert an unproved bound, which is the right call.

**2. No `MachineToCircuit` instantiation.** The tableau takes the run itself as the witness, so the
circuit family is indexed by `args` (input plus witness) rather than by the input alone. A
`CircVerifier` needs a circuit that *computes* `stepCfg` from the verifier's witness bits — a
deterministic-simulation circuit, not a run-checker. That remains the real distance between this
file and `P ⊆ P/poly`.

## Status

| piece | status |
|---|---|
| tableau encoding / decoding | proved |
| `∃ tableau ↔ accepts within T` | proved |
| circuit soundness | proved |
| circuit completeness | proved |
| `sat_iff_run` (full equivalence) | proved |
| polynomial gate count | partial: toolkit proved, gadget bounds and assembly open |
| `MachineToCircuit` | open, needs a compute-circuit |
