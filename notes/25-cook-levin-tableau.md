# 25 — The Cook–Levin tableau, half formalised

The machine→circuit step was the largest gap in the Lean development: `PVNP/CookLevin.lean` proves
the reduction of an `NP` language to CNF satisfiability *conditional* on `MachineToCircuit`, a
`Prop` that no file constructed. This note records progress on it and states precisely what remains.

## What was built

`PVNP/Tableau.lean` (1930 lines), imported from `PVNP.lean`, `lake build` green at 36 jobs, no
`sorry`, no `axiom`.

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

Circuit semantics:

* `start_sound`, `eval_rowNonempty`, `eval_ohShift`, `decLeft_shift`, `decRight_shift`;
* `nextRow_sound` — one `nextRowConstraint` forces the decoded next row;
* `step_sound` — `stepCircuit` forces `decRow (t+1) = stepCfg (decRow t)`;
* `final_sound`, `tableau_sound`, and **`sat_imp_acceptsWithin`** — any satisfying assignment
  decodes to a genuine accepting run.

Axiom footprints: `sat_imp_acceptsWithin`, `tableau_sound`, `decRow_encSigma` depend on
`[propext, Classical.choice, Quot.sound]`; `exists_tableau_iff` on `[propext, Quot.sound]`. No
custom axioms, no `sorryAx`.

## What is not proved, and why it matters

**1. The converse.** `(∃ σ, eval σ (tableauCircuit M args T) = true) ↔ AcceptsWithin M args T` is
not proved; only the forward direction is. The precise obstruction, documented in the file: under
the induced assignment `encSigma cfg T`, the padding bits of each work-tape content field beyond the
decoded side length must be shown `false`, and the `contShift` clauses (which read slots `j±1`) must
be matched against `tapeSideUpdate` on the content list. The component lemmas exist; the missing
step is the assembly `Tableau M args T cfg → eval (encSigma M cfg T) (tableauCircuit M args T) = true`.

**This matters for the value of the soundness half.** A soundness theorem for a circuit that is
never satisfiable is vacuous — exactly the failure mode of [note 23](23-model-degeneracy.md), at one
remove. The config-level `exists_tableau_iff` is fully two-sided and non-vacuous, so the tableau
notion itself is meaningful; but until the converse is proved, satisfiability of `tableauCircuit` is
not established in Lean. The honest statement is: the circuit is a correct *checker* of a supplied
run, and the checker's soundness is proved; that it is also complete is open.

**2. No gate-count bound.** `numGates` and `numGates_le_size` exist, but no polynomial bound on
`tableauCircuit` is formalised. The construction is explicit and manifestly polynomial for fixed
`Q, k`, but the arithmetic is not in the file.

**3. No `MachineToCircuit` instantiation.** The tableau takes the run itself as the witness, so the
circuit family is indexed by `args` (input plus witness) rather than by the input alone. A
`CircVerifier` needs a circuit that *computes* `stepCfg` from the verifier's witness bits — a
deterministic-simulation circuit, not a run-checker. That is a distinct construction, and it is the
real distance between this file and `P ⊆ P/poly`.

## Status

| piece | status |
|---|---|
| tableau encoding / decoding | proved |
| `∃ tableau ↔ accepts within T` | proved |
| circuit soundness | proved |
| circuit completeness | open, precise obstruction recorded |
| polynomial gate count | open |
| `MachineToCircuit` | open, needs a compute-circuit |
