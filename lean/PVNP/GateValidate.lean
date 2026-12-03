/-
Validation core for the G1 phase, and the exact phase targets.

`ValidTokens toks` is the arity/well-formedness check on a decoded token list:
starting from a single root slot, the stack must never underflow and must be
empty at the end (`runToks toks [1] = some []`).  It is proved true for every
`encTokList C` (complete circuits), and false for the empty list.

The remaining machine-level obligations (the arbitrary-bit validator, the
header/truncation check, and the `CleanRun` wrapper with decode, rewinds and
work erasure) are stated as the `Prop`s `G1ValidatorTarget`, `G1HeaderTarget`,
`G1CleanTarget`; they are not proved here.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateDecomp`.
-/
import PVNP.GateDecomp

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

/-- Arity/well-formedness of a decoded token list: one root slot, no underflow,
empty stack at the end. -/
def ValidTokens (toks : List UCTok) : Bool :=
  decide (runToks toks [1] = some [])

/-- Every encoded circuit's token list is valid. -/
theorem valid_encTokList (C : Circuit) : ValidTokens (encTokList C) = true := by
  unfold ValidTokens
  rw [runToks_encTokList C 1 [] (by omega), consume_cons_one]
  rfl

/-- The empty token list is not a complete circuit. -/
theorem valid_nil : ValidTokens [] = false := by
  unfold ValidTokens
  rfl

/-- Exact target for the validator machine (part 1): deciding
`(parseC fuel bs).isSome` on an arbitrary bit-string region, with underflow,
trailing bits and truncation all rejecting, and no looping. -/
def G1ValidatorTarget (M : Machine 2) : Prop :=
  ∀ (fuel : Nat) (bs : BinStr),
    M.isHalt (run M (bs.length + 1) (startCfg M (fun _ => bs))).state = true ∧
    M.accept (run M (bs.length + 1) (startCfg M (fun _ => bs))).state
      = (parseC fuel bs).isSome

/-- Exact target for the header machine (part 2): `takeUnary` present (the unary
length is terminated) and the circuit block has at least `L+1` bits, then hands
the block to the validator. -/
def G1HeaderTarget (M : Machine 2) : Prop :=
  ∀ (w : BinStr) (fuel : Nat),
    M.isHalt (run M (w.length + 1) (startCfg M (fun _ => w))).state = true ∧
    M.accept (run M (w.length + 1) (startCfg M (fun _ => w))).state
      = (match parseC fuel (takeUnary w).2 with
         | some _ => true
         | none => false)

/-- Exact target for the G1 clean phase (part 3): a `CleanRun` deciding `G1`. -/
def G1CleanTarget (M : Machine 2) : Prop :=
  CleanRun M len2 (fun a : Fin 2 → BinStr => G1 (a 0) (a 1))

/-- Exact targets for the other two phases, for completeness of the plan. -/
def G2CleanTarget (M : Machine 2) : Prop :=
  CleanRun M len2 (fun a : Fin 2 → BinStr => G2 (a 0) (a 1))

def G3CleanTarget (M : Machine 2) : Prop :=
  CleanRun M len2 (fun a : Fin 2 → BinStr => G3 (a 0) (a 1))

/-- **Assembly, restated**: three phase clean-runs give the gate-stage clean-run. -/
theorem RestOKGateClean_of_targets (M1 M2 M3 : Machine 2)
    (h1 : G1CleanTarget M1) (h2 : G2CleanTarget M2) (h3 : G3CleanTarget M3) :
    RestOKGateClean (seqM (seqM M1 M2) M3) :=
  RestOKGateClean_of_three M1 M2 M3 h1 h2 h3

/-! ### Axiom footprints -/

#print axioms valid_encTokList
#print axioms valid_nil
#print axioms RestOKGateClean_of_targets

end PVNP
