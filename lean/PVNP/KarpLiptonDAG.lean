/-
Karp–Lipton over netlists: the same fragment as `PVNP.KarpLipton`, but with the
hypothesis stated over the fanout syntax of `PVNP.CircuitDAG` (`PPoly`) instead
of the fanout-free formula syntax (`PFormula`).

`PVNP.PFormula` is the formula class; the hypothesis `NP ⊆ P/formula` of
`PVNP.KarpLipton` is *strictly stronger* than `NP ⊆ P/poly`.  The port below
restates every definition and theorem of that file with `Netlist` in place of
`Circuit`, so the hypothesis is the faithful nonuniform class.  The formula
form remains available: `NP_subset_PFormula_to_PPolyDAG` recovers the old
hypothesis as a special case (`PFormula_to_PPoly`).

Names carry a `DAG`/`_DAG` suffix (and the reduction step is
`pi2_universal_of_netlists`) because the formula versions of these names
already exist in `PVNP.KarpLipton`, which this module imports.

What is proved here, with no `sorry`, no new `axiom`, no `native_decide`:

1. `NP_subset_PPolyDAG` — the hypothesis `NP ⊆ P/poly` in circuit form.
2. `NP_subset_PPolyDAG_coNP` — `NP ⊆ P/poly` implies `coNP ⊆ P/poly`, by
   `PPoly_compl`.
3. `InCoNP_subset_Sigma2_DAG` — `coNP ⊆ Σ₂`, unconditional and independent of
   the circuit predicate.
4. `pi2_universal_of_netlists` — the reduction step: under `NP ⊆ P/poly`, every
   `Π₂` language is a polynomial-bounded universal quantifier over a fixed
   polynomial-size *netlist* family (bounded gates, well formed, inputs below
   `m + 1`, non-empty).
5. `KLVerificationDAG` and `karp_lipton_of_verification_DAG` — the isolated
   verification step and the assembly `NP ⊆ P/poly ∧ KLVerificationDAG ⟹
   PH = Σ₂`.

The axiom footprint is `propext` and `Classical.choice`, inherited from the
double-negation step in (2) and the witness selection in (4).
-/
import PVNP.CircuitDAG
import PVNP.KarpLipton

namespace PVNP

open Tseitin

/-! ## The hypothesis over netlists -/

/-- Karp–Lipton's hypothesis in faithful circuit form: every language in `NP`
has polynomial-size netlists.  This is `NP ⊆ P/poly` proper: `PPoly` uses the
fanout syntax `Netlist` of `PVNP.CircuitDAG`, whose `numGates` counts a shared
gate once.  It is *weaker* than the formula hypothesis
`PVNP.NP_subset_PFormula` (see `NP_subset_PFormula_to_PPolyDAG`). -/
def NP_subset_PPolyDAG : Prop := ∀ L : Language, InNP L → PPoly L

/-! ## `coNP ⊆ P/poly` under the hypothesis -/

/-- Under `NP ⊆ P/poly`, `coNP ⊆ P/poly`: complement the netlist family
(`PPoly_compl` appends one `not` gate) and remove the double negation. -/
theorem NP_subset_PPolyDAG_coNP (h : NP_subset_PPolyDAG) {L : Language}
    (hL : InCoNP L) : PPoly L :=
  PPoly_congr
    (fun _ => ⟨fun hnn => Classical.byContradiction hnn, fun hL hnn => hnn hL⟩)
    (PPoly_compl (h (fun x => ¬ L x) hL))

/-! ## `coNP ⊆ Σ₂` (independent of the circuit predicate) -/

/-- `coNP ⊆ Σ₂`, unconditionally: `Π₁ = coNP` sits in `Σ₂` with the existential
witness empty.  The proof mentions no circuit predicate; this is the statement
of `PVNP.InCoNP_subset_Sigma2` re-proved here so the netlist module is
self-contained. -/
theorem InCoNP_subset_Sigma2_DAG {L : Language} (h : InCoNP L) : Sigma 2 L := by
  refine ⟨L, ?_, 0, 0, ?_⟩
  · exact h
  · intro x
    constructor
    · intro hL
      exact ⟨[], by simp, by simpa using hL⟩
    · rintro ⟨w, hw, hR⟩
      have hw0 : w.length = 0 := by simpa using hw
      have hw' : w = [] := by
        cases w with
        | nil => rfl
        | cons b t => simp at hw0
      subst hw'
      simpa using hR

/-! ## The reduction step over netlists -/

/-- **The reduction step KL's proof performs, over netlists.**  Assume
`NP ⊆ P/poly`.  Then every `Π₂` language is a polynomial-bounded universal
quantifier over one fixed polynomial-size netlist family: for `|w|` up to the
`Π₂` bound, the answer on `x ++ w` is read from the family's netlist for that
length.

Compared with `PVNP.pi2_universal_of_circuits`, the family is a `Nat → Netlist`
with fanout, and its uniformity data now carries well-formedness, the input
bound, and non-emptiness, which is exactly what `PPoly` supplies.

This is the netlist port of `pi2_universal_of_circuits`.  What remains for
`Π₂ ⊆ Σ₂` is to *guess and verify* the family inside `Σ₂`
(`KLVerificationDAG` below). -/
theorem pi2_universal_of_netlists (h : NP_subset_PPolyDAG) {L : Language}
    (hL : Pi 2 L) :
    ∃ (a d c D : Nat) (Cfam : Nat → Netlist),
      (∀ m, (Cfam m).numGates ≤ a * (m + 1) ^ d ∧
        (Cfam m).WellFormed ∧
        (Cfam m).inputsBelow (m + 1) ∧
        (Cfam m).gates ≠ []) ∧
      ∀ x : BinStr, L x ↔
        ∀ w : BinStr, w.length ≤ c * (x.length + 1) ^ D →
          (Cfam (x.length + w.length)).eval (bitOf (x ++ w)) = true := by
  -- Unfold `Pi 2 L = Sigma 2 (¬L)`.
  unfold Pi at hL
  change ∃ R : Language, InNP (fun y => ¬ R y) ∧
      ∃ (deg c : Nat), ∀ x : BinStr,
        (¬ L x ↔ ∃ w : BinStr, w.length ≤ c * (x.length + 1) ^ deg ∧ R (x ++ w)) at hL
  obtain ⟨R, hNP, deg, c, hiff⟩ := hL
  -- `S := ¬R` is the `NP` relation on `x ++ w`.
  obtain ⟨a, d, hF⟩ := h (fun u => ¬ R u) hNP
  refine ⟨a, d, c, deg, fun m => Classical.choose (hF m), ?_, fun x => ?_⟩
  · intro m
    obtain ⟨hne, hnum, hwf, hinp, _⟩ := Classical.choose_spec (hF m)
    exact ⟨hnum, hwf, hinp, hne⟩
  · -- Correctness of the chosen family at length `m`, as a named hypothesis.
    have hcorr : ∀ (m : Nat) (u : BinStr), u.length = m →
        (¬ R u ↔ (Classical.choose (hF m)).eval (bitOf u) = true) := by
      intro m u hu
      obtain ⟨_, _, _, _, hc⟩ := Classical.choose_spec (hF m)
      exact hc u hu
    have hLx : L x ↔ ∀ w : BinStr,
        w.length ≤ c * (x.length + 1) ^ deg → ¬ R (x ++ w) := by
      constructor
      · intro hx w hw hR
        exact ((hiff x).mpr ⟨w, hw, hR⟩) hx
      · intro hall
        apply Classical.byContradiction
        intro hnotL
        obtain ⟨w, hw, hR⟩ := (hiff x).mp hnotL
        exact hall w hw hR
    rw [hLx]
    constructor
    · intro hall w hw
      exact (hcorr (x.length + w.length) (x ++ w) (by rw [List.length_append])).mp
        (hall w hw)
    · intro hall w hw
      exact (hcorr (x.length + w.length) (x ++ w) (by rw [List.length_append])).mpr
        (hall w hw)

/-! ## Verification and assembly -/

/-- The one step KL's proof still needs on top of `pi2_universal_of_netlists`:
a language of the form "for all `w` up to a polynomial bound, the fixed
polynomial-size netlist family evaluates to `true` on `x ++ w`" is in `Σ₂`.

This is *not* an axiom and nothing follows from it except through the explicit
theorem below.  In the textbook proof this step guesses the family and checks
it, which needs (i) a polynomial-time netlist evaluator and (ii) witness-finding
circuits (self-reduction).  Neither is available in this development. -/
def KLVerificationDAG : Prop :=
  ∀ L : Language,
    (∃ (a d c D : Nat) (Cfam : Nat → Netlist),
      (∀ m, (Cfam m).numGates ≤ a * (m + 1) ^ d ∧
        (Cfam m).WellFormed ∧
        (Cfam m).inputsBelow (m + 1) ∧
        (Cfam m).gates ≠ []) ∧
      ∀ x : BinStr, L x ↔
        ∀ w : BinStr, w.length ≤ c * (x.length + 1) ^ D →
          (Cfam (x.length + w.length)).eval (bitOf (x ++ w)) = true) →
    Sigma 2 L

/-- Karp–Lipton's conclusion: the second level collapses, `Π₂ ⊆ Σ₂`.  This is
`PVNP.PH_eq_Sigma2`, restated with a suffix for symmetry with the netlist
hypothesis; it mentions no circuit predicate. -/
def PH_eq_Sigma2_DAG : Prop := ∀ L : Language, Pi 2 L → Sigma 2 L

/-- `PH_eq_Sigma2_DAG` and `PH_eq_Sigma2` are the same proposition. -/
theorem PH_eq_Sigma2_DAG_iff : PH_eq_Sigma2_DAG ↔ PH_eq_Sigma2 := Iff.rfl

/-- **Karp–Lipton, assembled, over netlists.**  `NP ⊆ P/poly` together with the
isolated verification step yields `PH = Σ₂` (`Π₂ ⊆ Σ₂`). -/
theorem karp_lipton_of_verification_DAG (hV : KLVerificationDAG)
    (h : NP_subset_PPolyDAG) : PH_eq_Sigma2 :=
  fun L hL => hV L (pi2_universal_of_netlists h hL)

/-! ## The formula hypothesis is a special case

`PFormula ⊆ P/poly` (`PFormula_to_PPoly`), so the hypothesis of
`PVNP.KarpLipton` implies the one used here.  This records that the port is a
genuine strengthening, not a re-parametrisation.
-/

/-- `NP ⊆ P/formula` implies `NP ⊆ P/poly` in netlist form. -/
theorem NP_subset_PFormula_to_PPolyDAG (h : NP_subset_PFormula) :
    NP_subset_PPolyDAG :=
  fun L hL => PFormula_to_PPoly (h L hL)

/-- The two Karp–Lipton assemblies agree: the old hypothesis, the new
verification step and the new hypothesis derive `PH = Σ₂`. -/
theorem karp_lipton_of_verification_DAG_of_formula (hV : KLVerificationDAG)
    (h : NP_subset_PFormula) : PH_eq_Sigma2 :=
  karp_lipton_of_verification_DAG hV (NP_subset_PFormula_to_PPolyDAG h)

/-! ## Axiom footprints -/

#print axioms NP_subset_PPolyDAG_coNP
#print axioms InCoNP_subset_Sigma2_DAG
#print axioms pi2_universal_of_netlists
#print axioms karp_lipton_of_verification_DAG
#print axioms NP_subset_PFormula_to_PPolyDAG
#print axioms karp_lipton_of_verification_DAG_of_formula

end PVNP
