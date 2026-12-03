/-
The G2 (gate-budget) phase, assembled conditionally.

`PVNP/GateDecomp.lean` builds the gate verdict as a conjunction of three phases,
`restOKGateFn = (G1 && G2) && G3`, and `RestOKGateClean_of_three` composes three
*unconditional* `CleanRun` stages with `CleanRun.comp`.  That asks the `G2`
stage to decide `numGates ≤ s` on every witness, including the malformed ones on
which `G1` has already failed and the parse that defines the gate count does not
even exist.

This file records the sharper interface implied by `CleanRunWhen`
(`PVNP/CleanRunWhen.lean`): the `G2` stage only has to be right when `G1` holds.
`GateBudgetPhaseClean M2` says exactly that — `M2` cleanly halts within the
polynomial bound on every input, and under the guard `G1` its verdict is `G2`.
`RestOKGateClean_of_cond` then assembles the final gate engine with
`CleanRun.comp_cond` (for `G1` then `G2`) followed by `CleanRun.comp` (against
the unconditional `G3`), and the verdict is unchanged because `G1` failing
already falsifies the conjunction.

The second half of the file pins down the exact computand of the residual `G2`
machine.  On a `G1`-true input the instance decodes to `(n, s, tt)`, the witness
header splits as `(L, r)`, and `parseC (L+1) r = some (C, table)`; the machine
must then decide `C.numGates ≤ s`, which by `numGates_eq_countGate` is
`countGate (encTokList C) ≤ s` — a fold over the token prefix `encToks
(encTokList C) = encC C` of `r`.  What remains is the tape engineering that
delimits that first term and counts its gate tokens inside a single machine;
it is named precisely at the end of the file.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateG1` (which
brings `G1`, `G2`, `G3`, `gate_decomp`, `len2`, and the parser facts) and
`PVNP.CleanRunWhen`.
-/
import PVNP.GateG1
import PVNP.CleanRunWhen

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

/-! ### The conditional `G2` interface -/

/-- **The `G2` phase obligation.**  A machine that halts cleanly within the
polynomial bound on every input and decides `G2` whenever the structural parse
`G1` has succeeded.  On malformed witnesses the verdict is unconstrained; the
sequencer only ever consumes it behind an `&&` whose left factor is already
`false`. -/
def GateBudgetPhaseClean (M : Machine 2) : Prop :=
  CleanRunWhen M len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1))
    (fun a : Fin 2 → BinStr => G2 (a 0) (a 1))

/-- An unconditional clean run of `G2` is a `G2` phase in particular: the guard
only relaxes the obligation, so the conditional interface is implied by the
strong one.  (This is the direction needed to recover the existing
`RestOKGateClean_of_three` as a special case.) -/
theorem GateBudgetPhaseClean_of_cleanRun {M : Machine 2}
    (h : CleanRun M len2 (fun a : Fin 2 → BinStr => G2 (a 0) (a 1))) :
    GateBudgetPhaseClean M :=
  CleanRun.toCleanRunWhen h

/-! ### Assembly through the conditional composition lemma -/

/-- **Conditional gate-engine assembly (tree verdict).**  Given an
unconditional `G1` clean run, a guard-relative `G2` phase (guarded by `G1`), and
an unconditional `G3` clean run, the sequencer `seqM (seqM M1 M2) M3` is a clean
run of `restOKGateFn`.

The only difference from `RestOKGateClean_of_three` is the middle hypothesis:
`G2` is only accountable behind the `G1` guard, and `CleanRun.comp_cond` folds
that guard into the `&&` of the first composition.  The second composition is
ordinary `CleanRun.comp`, since `G1 && G2` is now a genuine clean-run computand. -/
theorem RestOKGateClean_of_cond (M1 M2 M3 : Machine 2)
    (h1 : CleanRun M1 len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1)))
    (h2 : GateBudgetPhaseClean M2)
    (h3 : CleanRun M3 len2 (fun a : Fin 2 → BinStr => G3 (a 0) (a 1))) :
    RestOKGateClean (seqM (seqM M1 M2) M3) := by
  have h12 : CleanRun (seqM M1 M2) len2
      (fun a : Fin 2 → BinStr => G1 (a 0) (a 1) && G2 (a 0) (a 1)) :=
    CleanRun.comp_cond h1 h2
  have h123 : CleanRun (seqM (seqM M1 M2) M3) len2
      (fun a : Fin 2 → BinStr =>
        (G1 (a 0) (a 1) && G2 (a 0) (a 1)) && G3 (a 0) (a 1)) :=
    CleanRun.comp h12 h3
  have hfun : (fun a : Fin 2 → BinStr =>
        (G1 (a 0) (a 1) && G2 (a 0) (a 1)) && G3 (a 0) (a 1))
      = (fun a : Fin 2 → BinStr => restOKGateFn (a 0) (a 1)) := by
    funext a
    exact gate_decomp (a 0) (a 1)
  rw [hfun] at h123
  exact h123

/-- **Conditional gate-engine assembly (token verdict).**  The same assembly
against the token-level computand `gateTokenFn`, which agrees with
`restOKGateFn` by `gateTokenFn_eq`. -/
theorem RestOKGateClean_token_of_cond (M1 M2 M3 : Machine 2)
    (h1 : CleanRun M1 len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1)))
    (h2 : GateBudgetPhaseClean M2)
    (h3 : CleanRun M3 len2 (fun a : Fin 2 → BinStr => G3 (a 0) (a 1))) :
    CleanRun (seqM (seqM M1 M2) M3) len2
      (fun a : Fin 2 → BinStr => gateTokenFn (a 0) (a 1)) := by
  have h12 : CleanRun (seqM M1 M2) len2
      (fun a : Fin 2 → BinStr => G1 (a 0) (a 1) && G2 (a 0) (a 1)) :=
    CleanRun.comp_cond h1 h2
  have h123 : CleanRun (seqM (seqM M1 M2) M3) len2
      (fun a : Fin 2 → BinStr =>
        (G1 (a 0) (a 1) && G2 (a 0) (a 1)) && G3 (a 0) (a 1)) :=
    CleanRun.comp h12 h3
  have hfun : (fun a : Fin 2 → BinStr =>
        (G1 (a 0) (a 1) && G2 (a 0) (a 1)) && G3 (a 0) (a 1))
      = (fun a : Fin 2 → BinStr => gateTokenFn (a 0) (a 1)) := by
    funext a
    exact gate_decomp_token (a 0) (a 1)
  rw [hfun] at h123
  exact h123

/-- **The polynomial-time payoff.**  The conditional assembly is a genuine
`PolyTime2` decision procedure for the gate stage: the relaxation of `G2` to a
guard-relative obligation loses nothing, because `G1` failing already falsifies
the verdict. -/
theorem RestOKGateClean_of_cond_polyTime2 (M1 M2 M3 : Machine 2)
    (h1 : CleanRun M1 len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1)))
    (h2 : GateBudgetPhaseClean M2)
    (h3 : CleanRun M3 len2 (fun a : Fin 2 → BinStr => G3 (a 0) (a 1))) :
    PolyTime2 (fun x w => restOKGateFn x w) :=
  (RestOKGateClean_of_cond M1 M2 M3 h1 h2 h3).toPolyTime2

/-- **Recovering the unconditional assembly.**  Three unconditional clean runs
are a special case, so `RestOKGateClean_of_three` follows from the conditional
version with the guard discharged by `GateBudgetPhaseClean_of_cleanRun`.  This
confirms the conditional interface is a strict weakening, not a different
statement. -/
theorem RestOKGateClean_of_three_cond (M1 M2 M3 : Machine 2)
    (h1 : CleanRun M1 len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1)))
    (h2 : CleanRun M2 len2 (fun a : Fin 2 → BinStr => G2 (a 0) (a 1)))
    (h3 : CleanRun M3 len2 (fun a : Fin 2 → BinStr => G3 (a 0) (a 1))) :
    RestOKGateClean (seqM (seqM M1 M2) M3) :=
  RestOKGateClean_of_cond M1 M2 M3 h1 (GateBudgetPhaseClean_of_cleanRun h2) h3

/-! ### The exact computand of the residual `G2` machine

The guard `G1` is strong enough to pin the whole parse: it forces the instance
decode `decInst x = some (n, s, tt)`, the header split `takeUnary w = (L, r)`,
and a successful parse `parseC (L + 1) r = some (C, table)`.  The `G2` phase must
then decide `C.numGates ≤ s` on precisely those inputs.  These are *specification*
facts about `G1`/`G2`, independent of any machine. -/

/-- **`G1` exposes the full parse.**  A `true` verdict is a certificate that the
instance decodes and the witness prefix parses, with the exact split. -/
theorem G1_spec (x w : BinStr) (h : G1 x w = true) :
    ∃ (n s : Nat) (tt : BinStr) (C : Circuit) (table : BinStr),
      decInst x = some (n, s, tt) ∧
        parseC ((takeUnary w).1 + 1) (takeUnary w).2 = some (C, table) := by
  obtain ⟨p, hp0⟩ := decInst_always_some x
  obtain ⟨n, q⟩ := p
  obtain ⟨s, tt⟩ := q
  rw [G1_eq_parseC] at h
  cases hp : parseC ((takeUnary w).1 + 1) (takeUnary w).2 with
  | none => rw [hp] at h; simp at h
  | some q =>
      obtain ⟨C, table⟩ := q
      exact ⟨n, s, tt, C, table, hp0, rfl⟩

/-- `G2` on a successfully-parsed witness is exactly the budget comparison on
the parsed circuit. -/
theorem G2_eq_of_parse (x w : BinStr) (n s : Nat) (tt : BinStr)
    (C : Circuit) (table : BinStr) (hx : decInst x = some (n, s, tt))
    (hp : parseC ((takeUnary w).1 + 1) (takeUnary w).2 = some (C, table)) :
    G2 x w = decide (C.numGates ≤ s) := by
  unfold G2
  rw [hx]
  cases hw : takeUnary w with
  | mk L r =>
      rw [hw] at hp
      simp only [hp]

/-- **The `G2` computand under the guard.**  When `G1` holds the phase must
decide `C.numGates ≤ s` for the circuit `C` parsed from the witness. -/
theorem G2_eq_under_G1 (x w : BinStr) (h : G1 x w = true) :
    ∃ (n s : Nat) (tt : BinStr) (C : Circuit) (table : BinStr),
      decInst x = some (n, s, tt) ∧
        parseC ((takeUnary w).1 + 1) (takeUnary w).2 = some (C, table) ∧
        G2 x w = decide (C.numGates ≤ s) := by
  obtain ⟨n, s, tt, C, table, hx, hp⟩ := G1_spec x w h
  exact ⟨n, s, tt, C, table, hx, hp, G2_eq_of_parse x w n s tt C table hx hp⟩

/-- **The `G2` computand as a token fold.**  Since `encC C = encToks (encTokList
C)` and `numGates = countGate ∘ encTokList`, the budget comparison is a fold
over the gate tokens of the parsed circuit's token list — exactly the form the
existing counter `countGateM` consumes.  (The bits `encC C` coincide with the
token concatenation `encToks (encTokList C)`; a permissive `parseC` can return
`C` from a body that is not literally `encC C ++ table`, which is why the
delimiting walk below, not a raw prefix count, is what the phase needs.) -/
theorem budgetPhase_computand (x w : BinStr) (h : G1 x w = true) :
    ∃ (n s : Nat) (tt : BinStr) (C : Circuit) (table : BinStr),
      decInst x = some (n, s, tt) ∧
        parseC ((takeUnary w).1 + 1) (takeUnary w).2 = some (C, table) ∧
        G2 x w = decide (countGate (encTokList C) ≤ s) := by
  obtain ⟨n, s, tt, C, table, hx, hp, he⟩ := G2_eq_under_G1 x w h
  exact ⟨n, s, tt, C, table, hx, hp, by rw [he, numGates_eq_countGate]⟩

/-! ### What the `G2` phase still needs

The conditional interface is fully specified and the assembly is proved.  The
one unbuilt object is a concrete `Machine 2` inhabiting `GateBudgetPhaseClean`.
Prerequisites that already exist, with their exact statements:

* `instDecodeM` (`PVNP/GateDecode.lean`): `instDecode_run` stages the unary `n`
  and `s` from `encInst n s tt` onto the work tape and leaves the instance head
  at `tt`'s start, in `n + s + 2` steps.
* `offsetEmitM` (`PVNP/GateOffset.lean`): `offsetEmit_run` emits
  `replicate (n+s+2) true`, the counter whose length dominates the budget
  compare's final tape-0 offset.
* `countGateM` (`PVNP/GateCount.lean`): `countGateM_run_start` emits one `true`
  per gate token over a token list, with per-token lemmas `countGateM_token` and
  the list invariant `countGateM_run`.
* `cmpBudgetM` (`PVNP/GateBudget.lean`, `PVNP/GateBudgetMarked.lean`):
  `cmpBudgetM_verdict_marked` / `budget_marked_then_rewind` decide
  `countGate (encTokList C) ≤ s` from the marked work layout and hand a counter
  to `rewindTo0M 0`.
* `rewindTo0M` (`PVNP/GateRewind.lean`) and `rewindEraseM`
  (`PVNP/GateMachine.lean`, `rewindEraseM_cleanCfg`): head rewind and
  work-erasure to a `CleanCfg`.

The missing link is the same one recorded for the whole gate engine in
`PVNP/GateParse.lean` (`GateTokenScanEngine`) and `PVNP/GateMachine.lean`: a
single machine that peruses the witness bit stream, tokenises the circuit
prefix `encC C`, delimits the first complete term with the arity counter, and
accumulates `countGate (encTokList C)` before handing off to the budget compare.
Tokenising and delimiting the first term is the step that cannot be assembled
from the per-token machines alone: `countGateM` consumes tape 1 greedily to its
end, so without a term delimiter it either folds in the trailing `table` or
runs off the end inside a token, and in neither case computes `numGates C` on
the first term.  The arity slot stack (`stackM_push_run` / `stackM_pop_run` /
`stackM_peek_run`, `PVNP/GateParse.lean`) is the primitive that supplies the
delimiter.  A second reason the phases cannot simply be chained with `seqM` is
`seqM`'s clean-handoff precondition: `instDecodeM`, `offsetEmitM`, `countGateM`
and `cmpBudgetM` all end with a staged work tape and displaced heads, not the
`CleanCfg` (all-false work, heads at `0`) a `seqM` stage must present.  The
monolithic walker internalises those hand-offs.  Once it exists,
`RestOKGateClean_of_cond` above turns it — together with the existing `G1` and
`G3` stages — into the gate stage with no further glue. -/

/-! ### Axiom footprints -/

#print axioms GateBudgetPhaseClean_of_cleanRun
#print axioms RestOKGateClean_of_cond
#print axioms RestOKGateClean_token_of_cond
#print axioms RestOKGateClean_of_cond_polyTime2
#print axioms RestOKGateClean_of_three_cond
#print axioms G1_spec
#print axioms G2_eq_of_parse
#print axioms G2_eq_under_G1
#print axioms budgetPhase_computand

end PVNP
