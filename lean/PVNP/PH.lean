/-
The polynomial hierarchy over the explicit machine model of `PVNP/Complexity.lean`.

Two things are done here.

* The hierarchy is defined: `Sigma 0 = P`, `Sigma 1 = NP`, and `Sigma (k+2)` is a
  polynomially bounded existential over a `Pi (k+1)` relation.  A relation is a
  `Language` read on the pair `x ++ w`.  `Pi k` is `Sigma k` on the complement,
  so `Pi 1` is exactly coNP.

* The collapse is proved.  Scope is recorded in the docstrings: the `P ⊆ Sigma k`
  half is unconditional; the `Sigma k ⊆ P` half is proved at `k = 1`
  unconditionally, and at every `k` from the one missing ingredient of this
  machine model, `PairBridge` (a two-tape machine can evaluate `f (x ++ w)`).
  That is exactly where the textbook proof simulates a one-tape machine on the
  concatenated input; the model of `Complexity.lean` has no composition lemma
  producing it, and none is assumed here as an axiom.

No `sorry`, no new `axiom`.  The only axioms in the footprint are Lean's own
`propext` / `Classical.choice`, from `InP_not_not` (`¬¬L x → L x`).
-/

import PVNP.Complexity

namespace PVNP

/-! ### coNP and complement closure of `P` -/

/-- coNP: `L` is in coNP when its complement is in NP. -/
def InCoNP (L : Language) : Prop := InNP (fun x => ¬ L x)

/-- The machine `M` with its accepting predicate negated.  The transition
function is unchanged, so the run is identical; only the final verdict flips. -/
def complM (M : Machine 1) : Machine 1 where
  Q      := M.Q
  start  := M.start
  isHalt := M.isHalt
  accept q := Bool.not (M.accept q)
  step   := M.step

/-- Absorption survives complementing acceptance: `complM` changes only the
verdict, never the transition, so a halting fixed point stays fixed. -/
theorem Absorbing.complM {M : Machine 1} (h : Absorbing M) : Absorbing (complM M) := by
  intro q σ w hq
  exact h q σ w hq

/-- Agreement of a `complM M`-configuration with an `M`-configuration on every
component.  The two configuration types differ (their `Machine` parameter
differs) even though `Q` is the same, so they are not definitionally equal. -/
def CAgree (M : Machine 1) (c2 : Config 1 (complM M)) (c1 : Config 1 M) : Prop :=
  c2.state = c1.state ∧ c2.inputs = c1.inputs ∧ c2.work = c1.work

theorem CAgree.start (M : Machine 1) (args : Fin 1 → BinStr) :
    CAgree M (startCfg (complM M) args) (startCfg M args) := by
  unfold CAgree startCfg
  exact ⟨rfl, rfl, rfl⟩

theorem CAgree.step (M : Machine 1) {c2 : Config 1 (complM M)} {c1 : Config 1 M}
    (h : CAgree M c2 c1) : CAgree M (stepCfg (complM M) c2) (stepCfg M c1) := by
  obtain ⟨hs, hi, hw⟩ := h
  unfold CAgree
  refine ⟨?_, ?_, ?_⟩ <;> simp only [stepCfg, complM, hs, hi, hw]

theorem CAgree.run (M : Machine 1) (args : Fin 1 → BinStr) :
    ∀ t : Nat,
      CAgree M (run (complM M) t (startCfg (complM M) args))
               (run M t (startCfg M args)) := by
  intro t
  induction t with
  | zero => exact CAgree.start M args
  | succ n ih => exact CAgree.step M ih

/-- Complementing acceptance does not change the control state reached. -/
theorem complM_run_state (M : Machine 1) (args : Fin 1 → BinStr) (t : Nat) :
    (run (complM M) t (startCfg (complM M) args)).state
      = (run M t (startCfg M args)).state :=
  (CAgree.run M args t).1

/-- `P` is closed under complement: flip the accepting state of a decider. -/
theorem InP_compl {L : Language} (h : InP L) : InP (fun x => ¬ L x) := by
  obtain ⟨f, hpoly, hdec⟩ := h
  obtain ⟨M, deg, c, hAbs, hb⟩ := hpoly
  refine ⟨fun x => Bool.not (f x), ⟨complM M, deg, c, Absorbing.complM hAbs, ?_⟩, ?_⟩
  · intro args
    obtain ⟨t, ht, hhalt, hout⟩ := hb args
    have hout' : M.accept (run M t (startCfg M args)).state = f (args 0) := hout
    refine ⟨t, ht, ?_, ?_⟩
    · rw [complM_run_state]; exact hhalt
    · rw [complM_run_state]
      show Bool.not (M.accept (run M t (startCfg M args)).state) = Bool.not (f (args 0))
      rw [hout']
  · intro x
    show ¬ L x ↔ Bool.not (f x) = true
    have hx := hdec x
    constructor
    · intro hL
      have hf : f x = false := by
        cases hv : f x with
        | false => rfl
        | true  => exact absurd (hx.2 hv) hL
      simp [hf]
    · intro hnot hL
      have hft : f x = true := hx.1 hL
      rw [hft] at hnot
      simp at hnot

/-- `InP` respects logical equivalence of languages. -/
theorem InP_congr {L₁ L₂ : Language} (h : ∀ x : BinStr, L₁ x ↔ L₂ x)
    (hP : InP L₁) : InP L₂ := by
  obtain ⟨f, hp, hd⟩ := hP
  exact ⟨f, hp, fun x => (h x).symm.trans (hd x)⟩

/-- `InP (¬L) → InP L`: complement the decider of `¬L` once more.  The one
genuinely classical step of the development (`¬¬L x → L x`). -/
theorem InP_not_not {L : Language} (h : InP (fun x => ¬ L x)) : InP L :=
  InP_congr
    (fun _ => ⟨fun hnn => Classical.byContradiction hnn, fun hL hnn => hnn hL⟩)
    (InP_compl h)

/-- `P` is closed under complement, both directions. -/
theorem InP_compl_iff (L : Language) : InP L ↔ InP (fun x => ¬ L x) :=
  ⟨InP_compl, InP_not_not⟩

/-! ### The hierarchy -/

/-- `Sigma 0 = P`, `Sigma 1 = NP`, and `Sigma (k+2) L` says: `L` is a
polynomially bounded existential over a relation in `Pi (k+1)`. -/
def Sigma : Nat → Language → Prop
  | 0, L => InP L
  | 1, L => InNP L
  | k + 2, L =>
      ∃ R : Language, Sigma (k + 1) (fun y => ¬ R y) ∧
        ∃ deg : Nat, ∃ c : Nat, ∀ x : BinStr,
          (L x ↔ ∃ w : BinStr, w.length ≤ c * (x.length + 1) ^ deg ∧ R (x ++ w))

/-- `Pi k` is `Sigma k` on the complement, so `Pi 1 = coNP`. -/
def Pi (k : Nat) (L : Language) : Prop := Sigma k (fun x => ¬ L x)

/-- `Sigma 1` is exactly `NP`. -/
theorem InNP_iff_Sigma_one (L : Language) : InNP L ↔ Sigma 1 L := Iff.rfl

/-- `Pi 1` is exactly `coNP`. -/
theorem InCoNP_iff_Pi_one (L : Language) : InCoNP L ↔ Pi 1 L := Iff.rfl

/-! ### `P ⊆ Sigma k` and `P ⊆ Pi k` (unconditional) -/

/-- `P` sits inside every level: take the relation `R := L`, exponent `0` and
coefficient `0`, so the only admissible witness is `[]` and `x ++ [] = x`. -/
theorem InP_subset_Sigma_and_Pi :
    ∀ n : Nat,
      (∀ L : Language, InP L → Sigma n L) ∧
      (∀ L : Language, InP L → Pi n L) := by
  intro n
  induction n with
  | zero =>
      refine ⟨fun L h => h, fun L h => ?_⟩
      show InP (fun x => ¬ L x)
      exact InP_compl h
  | succ n ih =>
      have hSigma : ∀ L : Language, InP L → Sigma (n + 1) L := by
        intro L hP
        match n with
        | 0 => exact P_subset_NP L hP
        | m + 1 =>
            refine ⟨L, ?_, 0, 0, ?_⟩
            · exact ih.2 L hP
            · intro x
              constructor
              · intro hx
                exact ⟨[], by simp, by simpa using hx⟩
              · rintro ⟨w, hw, hR⟩
                have hw0 : w.length = 0 := by
                  have : w.length ≤ 0 := by simpa using hw
                  omega
                have hw' : w = [] := by
                  cases w with
                  | nil => rfl
                  | cons b t => simp at hw0
                subst hw'
                simpa using hR
      refine ⟨hSigma, fun L hP => ?_⟩
      show Sigma (n + 1) (fun x => ¬ L x)
      exact hSigma (fun x => ¬ L x) (InP_compl hP)

/-- `P` sits inside every level `Sigma k`. -/
theorem InP_subset_Sigma (k : Nat) (L : Language) (h : InP L) : Sigma k L :=
  (InP_subset_Sigma_and_Pi k).1 L h

/-- `P` sits inside every level `Pi k`. -/
theorem InP_subset_Pi (k : Nat) (L : Language) (h : InP L) : Pi k L :=
  (InP_subset_Sigma_and_Pi k).2 L h

/-! ### The collapse

`PairBridge` is the missing simulation step: a polynomial-time decider on one
input tape becomes a two-tape verifier on the pair `x ++ w`.  It is true of any
real multi-tape machine (concatenate, then simulate), but the model of
`Complexity.lean` has no composition lemma producing it, so it is a hypothesis
of the collapse, never an axiom.  The theorem says this is the only gap. -/

/-- The pairing bridge, stated as a `Prop` (a hypothesis, not an axiom). -/
def PairBridge : Prop :=
  ∀ (f : BinStr → Bool), PolyTime f → PolyTime2 (fun x w => f (x ++ w))

/-- `Sigma k ⊆ P`, given the pairing bridge and `P = NP`. -/
theorem Sigma_subset_InP (bridge : PairBridge)
    (h : ∀ L : Language, InP L ↔ InNP L) :
    ∀ (n : Nat) (L : Language), Sigma n L → InP L := by
  intro n
  induction n with
  | zero => intro L hS; exact hS
  | succ n ih =>
      intro L hS
      match n with
      | 0 => exact (h L).2 hS
      | m + 1 =>
          obtain ⟨R, hPi, deg, c, hiff⟩ := hS
          have hnotR : InP (fun y => ¬ R y) := ih (fun y => ¬ R y) hPi
          have hR : InP R := InP_not_not hnotR
          obtain ⟨f, hf, hfdec⟩ := hR
          have hW : PolyTime2 (fun x w => f (x ++ w)) := bridge f hf
          have hNP : InNP L :=
            ⟨fun x w => f (x ++ w), hW, deg, c, fun x => by
              rw [hiff x]
              constructor
              · rintro ⟨w, hw, hRw⟩
                exact ⟨w, hw, (hfdec (x ++ w)).1 hRw⟩
              · rintro ⟨w, hw, hfw⟩
                exact ⟨w, hw, (hfdec (x ++ w)).2 hfw⟩⟩
          exact (h L).2 hNP

/-- **The collapse.**  If `P = NP`, then `Sigma k = P` at every level. -/
theorem p_eq_np_collapses (bridge : PairBridge)
    (h : ∀ L : Language, InP L ↔ InNP L) (k : Nat) (L : Language) :
    Sigma k L ↔ InP L :=
  ⟨Sigma_subset_InP bridge h k L, InP_subset_Sigma k L⟩

/-- **The collapse, `Pi` form.**  If `P = NP`, then `Pi k = P` at every level. -/
theorem p_eq_np_collapses_pi (bridge : PairBridge)
    (h : ∀ L : Language, InP L ↔ InNP L) (k : Nat) (L : Language) :
    Pi k L ↔ InP L := by
  show Sigma k (fun x => ¬ L x) ↔ InP L
  exact ⟨fun hS => InP_not_not (Sigma_subset_InP bridge h k (fun x => ¬ L x) hS),
    fun hP => InP_subset_Pi k L hP⟩

/-! ### Level one, unconditionally -/

/-- `Sigma 1 = P` when `P = NP`. -/
theorem p_eq_np_collapses_one (h : ∀ L : Language, InP L ↔ InNP L)
    (L : Language) : Sigma 1 L ↔ InP L := by
  show InNP L ↔ InP L
  exact (h L).symm

/-- `Pi 1 = P` when `P = NP`.  Uses only `P = NP` and complement closure. -/
theorem p_eq_np_collapses_pi_one (h : ∀ L : Language, InP L ↔ InNP L)
    (L : Language) : Pi 1 L ↔ InP L := by
  show InCoNP L ↔ InP L
  unfold InCoNP
  exact ⟨fun hnp => InP_not_not ((h (fun x => ¬ L x)).2 hnp),
    fun hP => (h (fun x => ¬ L x)).1 (InP_compl hP)⟩

end PVNP
