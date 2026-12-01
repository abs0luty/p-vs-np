/-
The degenerate polynomial-time model, recorded as a theorem.

`PolyTimeK` originally read

  ∃ M deg c, ∀ args, ∃ t ≤ c * (len args + 1) ^ deg,
      M halts at `t` and `M.accept` at `t` is `f args`

with no condition on what happens at a halting state afterwards.  Then a
two-state machine whose two halting states carry opposite verdicts and which
alternates between them satisfies the predicate for *every* Boolean function:
choose `t = 0` for one verdict and `t = 1` for the other.  Consequently `InP`
and `InNP` are the class of all languages, so every statement of the form
`InP L → Q L` or `InNP L → Q L` is vacuously true and the Karp–Lipton
hypothesis says only "every language has polynomial-size circuits".

`PolyTimeK` in `PVNP/Complexity.lean` now requires `Absorbing`, which forbids
that machine.  This file keeps the collapse as a theorem about the *old*
predicate (`PolyTimeWeakK`), so the defect is machine-checked rather than
asserted, and proves that the repaired predicate implies the old one.

The distinction matters methodologically: a formalisation whose class `P`
contains every language is worse than useless, because every conditional
theorem stated over it is true for the wrong reason.
-/
import PVNP.KarpLipton

namespace PVNP

/-! ### The old predicate, kept for the record -/

/-- Polynomial time *without* the absorption requirement.  This is exactly the
definition the development used before the defect below was found. -/
def PolyTimeWeakK {k : Nat} (len : (Fin k → BinStr) → Nat)
    (f : (Fin k → BinStr) → Bool) : Prop :=
  ∃ (M : Machine k) (deg c : Nat),
    ∀ args : Fin k → BinStr,
      ∃ t : Nat,
        t ≤ c * (len args + 1) ^ deg ∧
        M.isHalt (run M t (startCfg M args)).state = true ∧
        M.accept (run M t (startCfg M args)).state = f args

/-- The weak predicate on one binary string. -/
def PolyTimeWeak (f : BinStr → Bool) : Prop :=
  PolyTimeWeakK (fun a : Fin 1 → BinStr => (a 0).length) (fun a => f (a 0))

/-- The weak predicate on a string and a witness. -/
def PolyTime2Weak (V : BinStr → BinStr → Bool) : Prop :=
  PolyTimeWeakK (fun a : Fin 2 → BinStr => (a 0).length + (a 1).length)
    (fun a => V (a 0) (a 1))

/-- The weak `P`. -/
def InPWeak (L : Language) : Prop :=
  ∃ f : BinStr → Bool, PolyTimeWeak f ∧ ∀ x : BinStr, (L x ↔ f x = true)

/-- The weak `NP`. -/
def InNPWeak (L : Language) : Prop :=
  ∃ V : BinStr → BinStr → Bool, PolyTime2Weak V ∧
    ∃ (deg c : Nat),
      ∀ x : BinStr,
        (L x ↔ ∃ w : BinStr, w.length ≤ c * (x.length + 1) ^ deg ∧ V x w = true)

/-- The repaired predicate is stronger: forget the absorption hypothesis. -/
theorem PolyTime_to_weak {f : BinStr → Bool} (h : PolyTime f) : PolyTimeWeak f := by
  obtain ⟨M, deg, c, _habs, hb⟩ := h
  exact ⟨M, deg, c, hb⟩

/-! ### The alternating machine -/

/-- Two states, both halting; the control alternates between an accepting state
(`val = 0`) and a rejecting one (`val = 1`). -/
def loopM : Machine 1 where
  Q      := 2
  start  := ⟨0, by decide⟩
  isHalt := fun _ => true
  accept q := q.val == 0
  step q _ w :=
    if q.val == 0 then (⟨1, by decide⟩, w, Dir.N, fun _ => Dir.N)
    else (⟨0, by decide⟩, w, Dir.N, fun _ => Dir.N)

theorem loopM_accept_zero : loopM.accept (⟨0, by decide⟩ : Fin loopM.Q) = true := rfl

theorem loopM_accept_one : loopM.accept (⟨1, by decide⟩ : Fin loopM.Q) = false := rfl

/-- At time `0` the control is the start state. -/
theorem loopM_run_zero (args : Fin 1 → BinStr) :
    (run loopM 0 (startCfg loopM args)).state = (⟨0, by decide⟩ : Fin loopM.Q) := rfl

/-- At time `1` the control has moved to the rejecting halting state. -/
theorem loopM_run_one (args : Fin 1 → BinStr) :
    (run loopM 1 (startCfg loopM args)).state = (⟨1, by decide⟩ : Fin loopM.Q) := by
  show (stepCfg loopM (startCfg loopM args)).state = (⟨1, by decide⟩ : Fin loopM.Q)
  simp [stepCfg, loopM, startCfg]

/-- The alternating machine is not absorbing, so the repair excludes exactly the
witness that made the weak predicate degenerate. -/
theorem loopM_not_absorbing : ¬ Absorbing loopM := by
  intro h
  have hh := h ⟨0, by decide⟩ (fun _ => none) false rfl
  have hval := congrArg (fun q : Fin loopM.Q => q.val) hh
  simp [loopM] at hval

/-! ### The collapse -/

/-- **Every Boolean function is weak polynomial time.**  Choose `t = 0` when the
answer is `true` (the accepting halt state) and `t = 1` otherwise (the rejecting
halt state); both lie within the constant bound `1`. -/
theorem PolyTimeWeak_all (f : BinStr → Bool) : PolyTimeWeak f := by
  refine ⟨loopM, 0, 1, ?_⟩
  intro args
  by_cases hf : f (args 0) = true
  · refine ⟨0, ?_, ?_, ?_⟩
    · simp
    · rfl
    · show loopM.accept (run loopM 0 (startCfg loopM args)).state = f (args 0)
      rw [loopM_run_zero, hf, loopM_accept_zero]
  · have hff : f (args 0) = false := by
      cases hv : f (args 0) <;> simp_all
    refine ⟨1, ?_, ?_, ?_⟩
    · simp
    · rw [loopM_run_one]; rfl
    · show loopM.accept (run loopM 1 (startCfg loopM args)).state = f (args 0)
      rw [loopM_run_one, loopM_accept_one, hff]

/-- One deterministic machine is a weak polynomial-time decider of both constant
functions, so the weak predicate does not pin down a function. -/
theorem PolyTimeWeak_const_both :
    PolyTimeWeak (fun _ => true) ∧ PolyTimeWeak (fun _ => false) :=
  ⟨PolyTimeWeak_all _, PolyTimeWeak_all _⟩

/-- **The weak `P` is every language.**  Classically every predicate has a
Boolean indicator, and `PolyTimeWeak_all` decides it. -/
theorem InPWeak_all (L : Language) : InPWeak L := by
  classical
  exact ⟨fun x => decide (L x), PolyTimeWeak_all _, fun x => by simp⟩

/-- The same defect at arity two. -/
theorem PolyTime2Weak_all (V : BinStr → BinStr → Bool) : PolyTime2Weak V := by
  refine ⟨lift12 loopM, 0, 1, ?_⟩
  intro args
  by_cases hV : V (args 0) (args 1) = true
  · refine ⟨0, ?_, ?_, ?_⟩
    · simp
    · rw [lift12_run_state]; rfl
    · rw [lift12_run_state]
      show loopM.accept (run loopM 0 (startCfg loopM (fun _ : Fin 1 => args 0))).state
        = V (args 0) (args 1)
      rw [hV]; rfl
  · have hVf : V (args 0) (args 1) = false := by
      cases hv : V (args 0) (args 1) <;> simp_all
    refine ⟨1, ?_, ?_, ?_⟩
    · simp
    · rw [lift12_run_state, loopM_run_one]; rfl
    · rw [lift12_run_state]
      show loopM.accept (run loopM 1 (startCfg loopM (fun _ : Fin 1 => args 0))).state
        = V (args 0) (args 1)
      rw [loopM_run_one, loopM_accept_one, hVf]

/-- **The weak `NP` is every language as well.** -/
theorem InNPWeak_all (L : Language) : InNPWeak L := by
  classical
  refine ⟨fun x _ => decide (L x), PolyTime2Weak_all _, 0, 1, fun x => ?_⟩
  constructor
  · intro hL
    exact ⟨[], by simp, by simp [hL]⟩
  · rintro ⟨w, hw, hV⟩
    simpa using hV

/-- Under the weak predicate, the literal inclusion `P ⊆ P/formula` says only that
every language has polynomial-size formulas. -/
theorem InPWeak_subset_PFormula_iff_all :
    (∀ L : Language, InPWeak L → PFormula L) ↔ ∀ L : Language, PFormula L :=
  ⟨fun h L => h L (InPWeak_all L), fun h L _ => h L⟩

/-- The weak form of Karp–Lipton's hypothesis degenerates to the same statement. -/
theorem NPWeak_subset_PFormula_iff_all :
    (∀ L : Language, InNPWeak L → PFormula L) ↔ ∀ L : Language, PFormula L :=
  ⟨fun h L => h L (InNPWeak_all L), fun h L _ => h L⟩

/-! ## Axiom footprints -/

#print axioms PolyTime_to_weak
#print axioms loopM_not_absorbing
#print axioms PolyTimeWeak_all
#print axioms InPWeak_all
#print axioms PolyTime2Weak_all
#print axioms InNPWeak_all
#print axioms InPWeak_subset_PFormula_iff_all
#print axioms NPWeak_subset_PFormula_iff_all

end PVNP
