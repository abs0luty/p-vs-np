/-
Exact decomposition of the gate-stage verdict into three phases.

`G1` is the structural/parse factor (instance decodes, witness header parses,
`parseC` succeeds); `G2` is the gate-budget check `countGate ≤ s`; `G3` is the
input-index check `allInpOK n`.  Their conjunction is exactly `restOKGateFn`
(hence `gateTokenFn` by `gateTokenFn_eq`).  On a parse failure `G1 = false` and
the other two are neutral (`true`), so the conjunction is false there too.

The conditional assembly `RestOKGateClean_of_three` composes three `CleanRun`
phases with `CleanRun.comp`, yielding a clean-run machine for `restOKGateFn`.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateParse`.
-/
import PVNP.GateParse
import PVNP.RestOKParse
import PVNP.CleanRun

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

/-- Structural/parse factor. -/
def G1 (x w : BinStr) : Bool :=
  match decInst x with
  | none => false
  | some (n, s, tt) =>
      match takeUnary w with
      | (L, r) =>
          match parseC (L + 1) r with
          | none => false
          | some (C, table) => true

/-- Gate-budget factor (neutral on parse failure). -/
def G2 (x w : BinStr) : Bool :=
  match decInst x with
  | none => true
  | some (n, s, tt) =>
      match takeUnary w with
      | (L, r) =>
          match parseC (L + 1) r with
          | none => true
          | some (C, table) => decide (C.numGates ≤ s)

/-- Input-index factor (neutral on parse failure). -/
def G3 (x w : BinStr) : Bool :=
  match decInst x with
  | none => true
  | some (n, s, tt) =>
      match takeUnary w with
      | (L, r) =>
          match parseC (L + 1) r with
          | none => true
          | some (C, table) => inputsLt n C

/-- **Exact decomposition**: the three phases' conjunction is the gate verdict. -/
theorem gate_decomp (x w : BinStr) :
    ((G1 x w && G2 x w) && G3 x w) = restOKGateFn x w := by
  unfold G1 G2 G3 restOKGateFn
  cases hx : decInst x with
  | none => simp [hx]
  | some p =>
      obtain ⟨n, s, tt⟩ := p
      cases hw : takeUnary w with
      | mk L r =>
          cases hp : parseC (L + 1) r with
          | none => simp [hx, hw, hp]
          | some q =>
              obtain ⟨C, table⟩ := q
              simp [hx, hw, hp]

/-- The same decomposition against the token-level `gateTokenFn`. -/
theorem gate_decomp_token (x w : BinStr) :
    ((G1 x w && G2 x w) && G3 x w) = gateTokenFn x w := by
  rw [gateTokenFn_eq]
  exact gate_decomp x w

/-- **Conditional clean-run assembly.**  Given `CleanRun` phases deciding `G1`,
`G2`, `G3`, their `seqM`-composition cleanly decides `restOKGateFn`.  The phases
themselves (in particular the malformed-input-rejecting parser with final
cleanup) are the remaining obligation. -/
theorem RestOKGateClean_of_three (M1 M2 M3 : Machine 2)
    (h1 : CleanRun M1 len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1)))
    (h2 : CleanRun M2 len2 (fun a : Fin 2 → BinStr => G2 (a 0) (a 1)))
    (h3 : CleanRun M3 len2 (fun a : Fin 2 → BinStr => G3 (a 0) (a 1))) :
    RestOKGateClean (seqM (seqM M1 M2) M3) := by
  have h12 : CleanRun (seqM M1 M2) len2
      (fun a : Fin 2 → BinStr => G1 (a 0) (a 1) && G2 (a 0) (a 1)) :=
    CleanRun.comp h1 h2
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

/-- The assembly also gives a clean-run for the token-level function, since the
two functions agree by `gateTokenFn_eq`. -/
theorem RestOKGateClean_token_of_three (M1 M2 M3 : Machine 2)
    (h1 : CleanRun M1 len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1)))
    (h2 : CleanRun M2 len2 (fun a : Fin 2 → BinStr => G2 (a 0) (a 1)))
    (h3 : CleanRun M3 len2 (fun a : Fin 2 → BinStr => G3 (a 0) (a 1))) :
    CleanRun (seqM (seqM M1 M2) M3) len2
      (fun a : Fin 2 → BinStr => gateTokenFn (a 0) (a 1)) := by
  have h12 : CleanRun (seqM M1 M2) len2
      (fun a : Fin 2 → BinStr => G1 (a 0) (a 1) && G2 (a 0) (a 1)) :=
    CleanRun.comp h1 h2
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

/-! ### Axiom footprints -/

#print axioms gate_decomp
#print axioms gate_decomp_token
#print axioms RestOKGateClean_of_three
#print axioms RestOKGateClean_token_of_three

end PVNP
