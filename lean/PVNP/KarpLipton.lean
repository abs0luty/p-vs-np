/-
A formal fragment of Karp–Lipton.  The circuit-form hypothesis here is
`NP ⊆ P/formula`, which implies `NP ⊆ P/poly`; the advice form below uses
`P/poly` directly.

The full theorem is out of reach of this machine model, because its proof needs
three Turing-machine constructions that this development does not contain:

* `P ⊆ P/poly` in circuit form (the tableau: every polynomial-time computation
  has a polynomial-size circuit family);
* circuit evaluation is polynomial time (a machine that decodes a circuit and
  evaluates it on its input);
* self-reduction (from decision circuits for an NP language to circuits that
  output witnesses).

What this file *does* prove, with no `sorry` and no new `axiom`:

1. Polynomial-size boolean **formulas**, over the fanout-free `Circuit` syntax
   of `PVNP.Tseitin` (`PFormula`).  The syntax is a tree, so this is the
   formula class, not P/poly: `PFormula ⊆ P/poly`, and the circuit-form
   hypothesis below is the stronger `NP ⊆ P/formula`.  Closure under
   complement, conjunction and disjunction is proved unconditionally
   (`PFormula_compl`, `PFormula_and`, `PFormula_or`), and the definition is
   instantiated by two explicit families (`PFormula_firstBit`,
   `PFormula_allBits`), so it is not vacuous.

2. `P/poly` in the advice form (`PAdvice`): a deterministic machine that reads
   the input on tape `0` and an advice string depending only on the input
   length on tape `1`.  `P ⊆ P/poly` in this form is proved unconditionally
   (`InP_subset_PAdvice`), and `PAdvice` is closed under complement
   (`PAdvice_compl`).

3. The exact *definitional gap* that makes `NP ⊆ P/formula` hard to use
   (`NP_subset_PFormula` vs `PH_eq_Sigma2` below):
   * `NP ⊆ P/formula` gives `coNP ⊆ P/formula` (`NP_subset_PFormula_coNP`) by
     formula complement;
   * `coNP ⊆ Σ₂` is unconditional in the hierarchy of `PVNP.PH`
     (`InCoNP_subset_Sigma2`);
   * under `NP ⊆ P/formula`, every `Π₂` language acquires the intermediate form
     "a polynomial-bounded universal quantifier over a fixed polynomial-size
     formula family" (`pi2_universal_of_circuits`).  This is the reduction
     step KL's proof actually performs;
   * the only remaining step is the *verification* of a guessed family inside
     `Σ₂`; it is isolated as the hypothesis `KLVerification`, and the assembly
     `NP ⊆ P/formula ∧ KLVerification ⟹ PH = Σ₂` is proved
     (`karp_lipton_of_verification`).  That hypothesis is not an axiom: nothing
     is proved from it except through the explicit argument.

4. A fixed-horizon normal form for the class `P` (`PolyTimeHorizon`,
   `InPHorizon`) and `InPHorizon ⊆ InP`.  An earlier version of this file also
   recorded a defect of the machine model: `PolyTimeK` did not require halting
   states to be absorbing, and an alternating two-state machine decided *every*
   Boolean function.  The repair (`Absorbing` in `PVNP/Complexity.lean`) makes
   that collapse unprovable, and the collapse itself is now a theorem about the
   old predicate in `PVNP.Degeneracy`.

Model notes: `Circuit` is the fanout-free AND/OR/NOT syntax of `PVNP.Tseitin`;
`bitOf` is the input-assignment map of `PVNP.CookLevin`; `Σ₂` and `Π₂` are the
language-level definitions of `PVNP.PH`, where `Σ₂ = ∃^p Π₁` reads a relation on
the pair `x ++ w`.  The axiom footprint is `propext` and `Classical.choice`,
from the double-negation and witness-selection steps.
-/

import PVNP.Complexity
import PVNP.PH
import PVNP.Tseitin
import PVNP.CookLevin

namespace PVNP

open Tseitin

/-! ## Polynomial-size formulas -/

/-- `PFormula L`: `L` is decided, on inputs of each length `n`, by a `Circuit`
with at most `a * (n + 1) ^ d` gates that reads only input variables below
`n + 1`.

**This is the formula class, not P/poly.**  The `Circuit` syntax of
`PVNP.Tseitin` is fanout-free: `and`/`or`/`not` take sub-*trees*, so a shared
sub-circuit is duplicated in `numGates`.  Hence `PFormula L` says that `L` has
polynomial-size formulas, and `PFormula ⊆ P/poly`.  The Karp–Lipton hypothesis
stated with this predicate is therefore the stronger `NP ⊆ P/formula`; the
implication to `PH = Σ₂` survives because `P/formula ⊆ P/poly`.  A faithful
`P/poly` would need a DAG syntax with a fanout construction.

A single `Circuit` is fixed per length, and its gate count is bounded by one
polynomial in the length.  The input variable `n` is allowed because a circuit
over an `n`-bit input may use the constant-false variable `n`. -/
def PFormula (L : Language) : Prop :=
  ∃ (a d : Nat), ∀ n : Nat, ∃ C : Circuit,
    C.numGates ≤ a * (n + 1) ^ d ∧
    (∀ i, Circuit.InpMember i C → i < n + 1) ∧
    ∀ x : BinStr, x.length = n → (L x ↔ Circuit.eval (bitOf x) C = true)

/-- `PFormula` respects logical equivalence of languages. -/
theorem PFormula_congr {L L' : Language} (h : ∀ x : BinStr, L x ↔ L' x) (hP : PFormula L) :
    PFormula L' := by
  obtain ⟨a, d, hF⟩ := hP
  refine ⟨a, d, fun n => ?_⟩
  obtain ⟨C, hg, hr, hc⟩ := hF n
  exact ⟨C, hg, hr, fun x hx => (h x).symm.trans (hc x hx)⟩

/-- `PFormula` is closed under complement: add one NOT gate. -/
theorem PFormula_compl {L : Language} (h : PFormula L) : PFormula (fun x => ¬ L x) := by
  obtain ⟨a, d, hF⟩ := h
  refine ⟨a + 1, d, fun n => ?_⟩
  obtain ⟨C, hg, hr, hc⟩ := hF n
  refine ⟨.not C, ?_, ?_, ?_⟩
  · -- `numGates (.not C) = C.numGates + 1 ≤ (a + 1) * (n + 1) ^ d`
    show C.numGates + 1 ≤ (a + 1) * (n + 1) ^ d
    have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have hstep : a * (n + 1) ^ d + 1 ≤ a * (n + 1) ^ d + (n + 1) ^ d :=
      Nat.add_le_add_left h1 _
    have heq : a * (n + 1) ^ d + (n + 1) ^ d = (a + 1) * (n + 1) ^ d := by
      rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_right hg 1) (heq ▸ hstep)
  · intro i hi
    exact hr i hi
  · intro x hx
    have hh := hc x hx
    show ¬ L x ↔ (!(Circuit.eval (bitOf x) C)) = true
    cases hv : Circuit.eval (bitOf x) C with
    | true =>
        constructor
        · intro hL
          exact absurd (hh.mpr hv) hL
        · intro hc
          exact False.elim (absurd hc Bool.false_ne_true)
    | false =>
        constructor
        · intro _
          rfl
        · intro _
          intro hL
          have h' := hh.mp hL
          rw [hv] at h'
          exact Bool.false_ne_true h'

/-- `PFormula` is closed under conjunction: one AND gate over the two families. -/
theorem PFormula_and {L₁ L₂ : Language} (h₁ : PFormula L₁) (h₂ : PFormula L₂) :
    PFormula (fun x => L₁ x ∧ L₂ x) := by
  obtain ⟨a₁, d₁, hF₁⟩ := h₁
  obtain ⟨a₂, d₂, hF₂⟩ := h₂
  refine ⟨a₁ + a₂ + 1, d₁ + d₂, fun n => ?_⟩
  obtain ⟨C₁, hg₁, hr₁, hc₁⟩ := hF₁ n
  obtain ⟨C₂, hg₂, hr₂, hc₂⟩ := hF₂ n
  refine ⟨.and C₁ C₂, ?_, ?_, ?_⟩
  · show C₁.numGates + C₂.numGates + 1 ≤ (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂)
    have hpos : 0 < n + 1 := Nat.succ_pos n
    have h₁' : (n + 1) ^ d₁ ≤ (n + 1) ^ (d₁ + d₂) :=
      Nat.pow_le_pow_right hpos (Nat.le_add_right d₁ d₂)
    have h₂' : (n + 1) ^ d₂ ≤ (n + 1) ^ (d₁ + d₂) :=
      Nat.pow_le_pow_right hpos (Nat.le_add_left d₂ d₁)
    have hm₁ : a₁ * (n + 1) ^ d₁ ≤ a₁ * (n + 1) ^ (d₁ + d₂) :=
      Nat.mul_le_mul_left a₁ h₁'
    have hm₂ : a₂ * (n + 1) ^ d₂ ≤ a₂ * (n + 1) ^ (d₁ + d₂) :=
      Nat.mul_le_mul_left a₂ h₂'
    have h1pow : 1 ≤ (n + 1) ^ (d₁ + d₂) := Nat.one_le_pow (d₁ + d₂) (n + 1) hpos
    have hs : C₁.numGates + C₂.numGates + 1
        ≤ (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1 := by
      have hsum : C₁.numGates + C₂.numGates ≤ a₁ * (n + 1) ^ (d₁ + d₂)
          + a₂ * (n + 1) ^ (d₁ + d₂) :=
        Nat.add_le_add (Nat.le_trans hg₁ hm₁) (Nat.le_trans hg₂ hm₂)
      calc C₁.numGates + C₂.numGates + 1
          ≤ (a₁ * (n + 1) ^ (d₁ + d₂) + a₂ * (n + 1) ^ (d₁ + d₂)) + 1 :=
            Nat.add_le_add_right hsum 1
        _ = (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1 := by rw [Nat.add_mul]
    have hfin : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1
        ≤ (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂) := by
      have hstep : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1
          ≤ (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + (n + 1) ^ (d₁ + d₂) :=
        Nat.add_le_add_left h1pow _
      have heq : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + (n + 1) ^ (d₁ + d₂)
          = (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂) := by
        rw [Nat.succ_mul]
      exact heq ▸ hstep
    exact Nat.le_trans hs hfin
  · intro i hi
    rcases hi with hi | hi
    · exact hr₁ i hi
    · exact hr₂ i hi
  · intro x hx
    have h1 := hc₁ x hx
    have h2 := hc₂ x hx
    show (L₁ x ∧ L₂ x) ↔ (Circuit.eval (bitOf x) C₁ && Circuit.eval (bitOf x) C₂) = true
    constructor
    · rintro ⟨hL₁, hL₂⟩
      rw [h1.mp hL₁, h2.mp hL₂]
      rfl
    · intro hboth
      rw [Bool.and_eq_true_iff] at hboth
      exact ⟨h1.mpr hboth.1, h2.mpr hboth.2⟩

/-- `PFormula` is closed under disjunction: one OR gate over the two families. -/
theorem PFormula_or {L₁ L₂ : Language} (h₁ : PFormula L₁) (h₂ : PFormula L₂) :
    PFormula (fun x => L₁ x ∨ L₂ x) := by
  obtain ⟨a₁, d₁, hF₁⟩ := h₁
  obtain ⟨a₂, d₂, hF₂⟩ := h₂
  refine ⟨a₁ + a₂ + 1, d₁ + d₂, fun n => ?_⟩
  obtain ⟨C₁, hg₁, hr₁, hc₁⟩ := hF₁ n
  obtain ⟨C₂, hg₂, hr₂, hc₂⟩ := hF₂ n
  refine ⟨.or C₁ C₂, ?_, ?_, ?_⟩
  · show C₁.numGates + C₂.numGates + 1 ≤ (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂)
    have hpos : 0 < n + 1 := Nat.succ_pos n
    have h₁' : (n + 1) ^ d₁ ≤ (n + 1) ^ (d₁ + d₂) :=
      Nat.pow_le_pow_right hpos (Nat.le_add_right d₁ d₂)
    have h₂' : (n + 1) ^ d₂ ≤ (n + 1) ^ (d₁ + d₂) :=
      Nat.pow_le_pow_right hpos (Nat.le_add_left d₂ d₁)
    have hm₁ : a₁ * (n + 1) ^ d₁ ≤ a₁ * (n + 1) ^ (d₁ + d₂) :=
      Nat.mul_le_mul_left a₁ h₁'
    have hm₂ : a₂ * (n + 1) ^ d₂ ≤ a₂ * (n + 1) ^ (d₁ + d₂) :=
      Nat.mul_le_mul_left a₂ h₂'
    have h1pow : 1 ≤ (n + 1) ^ (d₁ + d₂) := Nat.one_le_pow (d₁ + d₂) (n + 1) hpos
    have hs : C₁.numGates + C₂.numGates + 1
        ≤ (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1 := by
      have hsum : C₁.numGates + C₂.numGates ≤ a₁ * (n + 1) ^ (d₁ + d₂)
          + a₂ * (n + 1) ^ (d₁ + d₂) :=
        Nat.add_le_add (Nat.le_trans hg₁ hm₁) (Nat.le_trans hg₂ hm₂)
      calc C₁.numGates + C₂.numGates + 1
          ≤ (a₁ * (n + 1) ^ (d₁ + d₂) + a₂ * (n + 1) ^ (d₁ + d₂)) + 1 :=
            Nat.add_le_add_right hsum 1
        _ = (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1 := by rw [Nat.add_mul]
    have hfin : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1
        ≤ (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂) := by
      have hstep : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1
          ≤ (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + (n + 1) ^ (d₁ + d₂) :=
        Nat.add_le_add_left h1pow _
      have heq : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + (n + 1) ^ (d₁ + d₂)
          = (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂) := by
        rw [Nat.succ_mul]
      exact heq ▸ hstep
    exact Nat.le_trans hs hfin
  · intro i hi
    rcases hi with hi | hi
    · exact hr₁ i hi
    · exact hr₂ i hi
  · intro x hx
    have h1 := hc₁ x hx
    have h2 := hc₂ x hx
    show (L₁ x ∨ L₂ x) ↔ (Circuit.eval (bitOf x) C₁ || Circuit.eval (bitOf x) C₂) = true
    constructor
    · rintro (hL₁ | hL₂)
      · rw [h1.mp hL₁, Bool.or_eq_true_iff]; exact Or.inl rfl
      · rw [h2.mp hL₂, Bool.or_eq_true_iff]; exact Or.inr rfl
    · intro hboth
      rw [Bool.or_eq_true_iff] at hboth
      rcases hboth with h | h
      · exact Or.inl (h1.mpr h)
      · exact Or.inr (h2.mpr h)

/-! ## Two explicit families: the definition is inhabited -/

/-- "The first bit is `true`" (and `false` on the empty string). -/
def FirstBit (x : BinStr) : Prop := bitOf x 0 = true

/-- One input gate decides `FirstBit` at every length. -/
theorem PFormula_firstBit : PFormula FirstBit := by
  refine ⟨1, 0, fun n => ?_⟩
  refine ⟨.inp 0, ?_, ?_, ?_⟩
  · simp [Circuit.numGates]
  · intro i hi
    simp only [Circuit.InpMember] at hi
    omega
  · intro x _
    show (bitOf x 0 = true) ↔ Circuit.eval (bitOf x) (.inp 0) = true
    rfl

/-- The circuit "all of the first `n` bits are `true`".  The base case is the
tautology `inp 0 ∨ ¬inp 0` (the model has no constants); each step adds one AND
gate.  Its gate count is `n + 2`. -/
def andAll : Nat → Circuit
  | 0 => .or (.inp 0) (.not (.inp 0))
  | n + 1 => .and (.inp n) (andAll n)

/-- The gate count of `andAll n` is `n + 2`. -/
theorem andAll_numGates (n : Nat) : (andAll n).numGates = n + 2 := by
  induction n with
  | zero => simp [andAll, Circuit.numGates]
  | succ n ih => simp [andAll, Circuit.numGates, ih]

/-- The largest input index of `andAll n` is at most `n`. -/
theorem andAll_maxInput_le (n : Nat) : (andAll n).maxInput ≤ n := by
  induction n with
  | zero => simp [andAll, Circuit.maxInput]
  | succ n ih =>
      have h : (andAll (n + 1)).maxInput = max n (andAll n).maxInput := rfl
      rw [h]
      exact Nat.max_le.mpr ⟨Nat.le_succ n, Nat.le_trans ih (Nat.le_succ n)⟩

/-- `andAll n` reads only variables `< n + 1`. -/
theorem andAll_reads (n i : Nat) (hi : Circuit.InpMember i (andAll n)) : i < n + 1 := by
  have h := Circuit.InpMember_le_maxInput hi
  have h2 := andAll_maxInput_le n
  omega

/-- `andAll n` evaluates to `true` exactly when the first `n` input bits are
all `true`. -/
theorem andAll_eval_true (x : BinStr) (n : Nat) :
    Circuit.eval (bitOf x) (andAll n) = true ↔ ∀ i, i < n → bitOf x i = true := by
  induction n with
  | zero =>
      show (bitOf x 0 || !(bitOf x 0)) = true ↔ ∀ i, i < 0 → bitOf x i = true
      constructor
      · intro _ i hi; omega
      · intro _
        cases bitOf x 0 <;> rfl
  | succ n ih =>
      show (bitOf x n && Circuit.eval (bitOf x) (andAll n)) = true
        ↔ ∀ i, i < n + 1 → bitOf x i = true
      rw [Bool.and_eq_true_iff, ih]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h2 i hi
        · exact h1
      · intro h
        exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- "Every bit of the input is `true`." -/
def AllBits (x : BinStr) : Prop := ∀ i, i < x.length → bitOf x i = true

/-- `AllBits` is in `PFormula`, by the `n + 2`-gate family `andAll n`. -/
theorem PFormula_allBits : PFormula AllBits := by
  refine ⟨2, 1, fun n => ?_⟩
  refine ⟨andAll n, ?_, ?_, ?_⟩
  · rw [andAll_numGates, Nat.pow_one]
    omega
  · exact fun i hi => andAll_reads n i hi
  · intro x hx
    rw [andAll_eval_true]
    constructor
    · intro h i hi
      exact h i (by rw [hx]; exact hi)
    · intro h i hi
      exact h i (by rw [← hx]; exact hi)

/-! ## P/poly in advice form -/

/-- The two input tapes of an advice machine: tape `0` carries the input, tape
`1` carries the advice string for the input's length. -/
def adviceTapes (A : Nat → BinStr) (x : BinStr) : Fin 2 → BinStr :=
  fun i => if i = 0 then x else A x.length

/-- `PAdvice L`: a deterministic machine decides `L` in polynomial time reading
an advice string that depends only on the input length and has polynomial
length.  This is the "polynomial time with advice" rendering of `P/poly`. -/
def PAdvice (L : Language) : Prop :=
  ∃ (M : Machine 2) (degA cA degT cT : Nat) (A : Nat → BinStr),
    (∀ n : Nat, (A n).length ≤ cA * (n + 1) ^ degA) ∧
    ∀ x : BinStr,
      ∃ t : Nat,
        t ≤ cT * (x.length + 1) ^ degT ∧
        M.isHalt (run M t (startCfg M (adviceTapes A x))).state = true ∧
        (M.accept (run M t (startCfg M (adviceTapes A x))).state = true ↔ L x)

/-- `P ⊆ P/poly` in advice form: the advice is empty, and the one-tape decider
is lifted to two tapes (the same lift as in `P ⊆ NP`). -/
theorem InP_subset_PAdvice {L : Language} (h : InP L) : PAdvice L := by
  obtain ⟨f, hpoly, hdec⟩ := h
  obtain ⟨M, deg, c, _hAbs, hb⟩ := hpoly
  refine ⟨lift12 M, 0, 0, deg, c, fun _ => [], ?_, ?_⟩
  · intro n
    simp
  · intro x
    obtain ⟨t, ht, hhalt, hout⟩ := hb (fun _ : Fin 1 => x)
    refine ⟨t, ht, ?_, ?_⟩
    · have hstate := lift12_run_state M (adviceTapes (fun _ => ([] : BinStr)) x) t
      rw [hstate]
      exact hhalt
    · have hstate := lift12_run_state M (adviceTapes (fun _ => ([] : BinStr)) x) t
      rw [hstate]
      show M.accept (run M t (startCfg M (fun _ : Fin 1 => x))).state = true ↔ L x
      rw [hout]
      exact ⟨fun hh => (hdec x).mpr hh, fun hL => (hdec x).mp hL⟩

/-! ## `P/poly` in advice form is closed under complement -/

/-- The machine `M` with its accepting predicate negated, at any input arity. -/
def complMk {k : Nat} (M : Machine k) : Machine k where
  Q      := M.Q
  start  := M.start
  isHalt := M.isHalt
  accept q := Bool.not (M.accept q)
  step   := M.step

/-- Componentwise agreement of a `complMk M`-configuration and an `M`-configuration.
The configuration types have different `Machine` parameters, so they are not
definitionally equal. -/
def CAgreeK {k : Nat} (M : Machine k) (c2 : Config k (complMk M)) (c1 : Config k M) : Prop :=
  c2.state = c1.state ∧ c2.inputs = c1.inputs ∧ c2.work = c1.work

theorem CAgreeK.start {k : Nat} (M : Machine k) (args : Fin k → BinStr) :
    CAgreeK M (startCfg (complMk M) args) (startCfg M args) := by
  unfold CAgreeK startCfg
  exact ⟨rfl, rfl, rfl⟩

theorem CAgreeK.step {k : Nat} (M : Machine k) {c2 : Config k (complMk M)} {c1 : Config k M}
    (h : CAgreeK M c2 c1) : CAgreeK M (stepCfg (complMk M) c2) (stepCfg M c1) := by
  obtain ⟨hs, hi, hw⟩ := h
  unfold CAgreeK
  refine ⟨?_, ?_, ?_⟩ <;> simp only [stepCfg, complMk, hs, hi, hw]

theorem CAgreeK.run {k : Nat} (M : Machine k) (args : Fin k → BinStr) :
    ∀ t : Nat,
      CAgreeK M (run (complMk M) t (startCfg (complMk M) args))
               (run M t (startCfg M args)) := by
  intro t
  induction t with
  | zero => exact CAgreeK.start M args
  | succ n ih => exact CAgreeK.step M ih

/-- Complementing acceptance does not change the control state reached. -/
theorem complMk_run_state {k : Nat} (M : Machine k) (args : Fin k → BinStr) (t : Nat) :
    (run (complMk M) t (startCfg (complMk M) args)).state
      = (run M t (startCfg M args)).state :=
  (CAgreeK.run M args t).1

/-- `b = false` and `¬ (b = true)` agree. -/
theorem bool_eq_false_iff (b : Bool) : (b = false) ↔ ¬ (b = true) := by
  cases b <;> simp [Bool.false_eq_true]

/-- `P/poly` in advice form is closed under complement: negate the accepting
predicate; the run, the halt time and the advice are unchanged. -/
theorem PAdvice_compl {L : Language} (h : PAdvice L) : PAdvice (fun x => ¬ L x) := by
  obtain ⟨M, degA, cA, degT, cT, A, hA, hdec⟩ := h
  refine ⟨complMk M, degA, cA, degT, cT, A, hA, ?_⟩
  intro x
  obtain ⟨t, ht, hhalt, hacc⟩ := hdec x
  refine ⟨t, ht, ?_, ?_⟩
  · rw [complMk_run_state]
    exact hhalt
  · rw [complMk_run_state]
    show (Bool.not (M.accept (run M t (startCfg M (adviceTapes A x))).state) = true) ↔ ¬ L x
    rw [Bool.not_eq_true', bool_eq_false_iff]
    exact not_congr hacc

/-! ## Karp–Lipton: hypothesis, conclusion, and the isolation of the gap -/

/-- Karp–Lipton's hypothesis in formula form: every language in `NP` has
polynomial-size formulas.  This implies `NP ⊆ P/poly`, so the implication below
is a specialization of Karp–Lipton, not a weakening of its conclusion. -/
def NP_subset_PFormula : Prop := ∀ L : Language, InNP L → PFormula L

/-- Karp–Lipton's conclusion: the second level collapses, `Π₂ ⊆ Σ₂`. -/
def PH_eq_Sigma2 : Prop := ∀ L : Language, Pi 2 L → Sigma 2 L

/-- Under `NP ⊆ P/poly`, `coNP ⊆ P/poly`: complement the circuit family. -/
theorem NP_subset_PFormula_coNP (h : NP_subset_PFormula) {L : Language} (hL : InCoNP L) :
    PFormula L :=
  PFormula_congr (fun _ => ⟨fun hnn => Classical.byContradiction hnn, fun hL hnn => hnn hL⟩)
    (PFormula_compl (h (fun x => ¬ L x) hL))

/-- `coNP ⊆ Σ₂`, unconditionally: `Π₁ = coNP` sits in `Σ₂` with the existential
witness empty. -/
theorem InCoNP_subset_Sigma2 {L : Language} (h : InCoNP L) : Sigma 2 L := by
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

/-- **The reduction step KL's proof performs.**  Assume `NP ⊆ P/poly`.  Then
every `Π₂` language is a polynomial-bounded universal quantifier over one fixed
polynomial-size circuit family: for `|w|` up to the `Π₂` bound, the answer on
`x ++ w` is read from the family's circuit for that length.

This is fully proved.  What remains for `Π₂ ⊆ Σ₂` is to *guess and verify* the
family inside `Σ₂` (`KLVerification` below). -/
theorem pi2_universal_of_circuits (h : NP_subset_PFormula) {L : Language} (hL : Pi 2 L) :
    ∃ (a d c D : Nat) (Cfam : Nat → Circuit),
      (∀ m, (Cfam m).numGates ≤ a * (m + 1) ^ d ∧
        ∀ i, Circuit.InpMember i (Cfam m) → i < m + 1) ∧
      ∀ x : BinStr, L x ↔
        ∀ w : BinStr, w.length ≤ c * (x.length + 1) ^ D →
          Circuit.eval (bitOf (x ++ w)) (Cfam (x.length + w.length)) = true := by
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
    exact ⟨(Classical.choose_spec (hF m)).1, (Classical.choose_spec (hF m)).2.1⟩
  · have hfam : ∀ m, (Classical.choose (hF m)).numGates ≤ a * (m + 1) ^ d ∧
        (∀ i, Circuit.InpMember i (Classical.choose (hF m)) → i < m + 1) ∧
        ∀ u : BinStr, u.length = m →
          (¬ R u ↔ Circuit.eval (bitOf u) (Classical.choose (hF m)) = true) :=
      fun m => Classical.choose_spec (hF m)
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
      exact ((hfam (x.length + w.length)).2.2 (x ++ w) (by rw [List.length_append])).mp
        (hall w hw)
    · intro hall w hw
      exact ((hfam (x.length + w.length)).2.2 (x ++ w) (by rw [List.length_append])).mpr
        (hall w hw)

/-- The one step KL's proof still needs on top of `pi2_universal_of_circuits`:
a language of the form "for all `w` up to a polynomial bound, the fixed
polynomial-size family evaluates to `true` on `x ++ w`" is in `Σ₂`.

This is *not* an axiom and nothing follows from it except through the explicit
theorem below.  In the textbook proof this step guesses the family and checks
it, which needs (i) a polynomial-time circuit evaluator and (ii) witness-finding
circuits (self-reduction).  Neither is available in this development. -/
def KLVerification : Prop :=
  ∀ L : Language,
    (∃ (a d c D : Nat) (Cfam : Nat → Circuit),
      (∀ m, (Cfam m).numGates ≤ a * (m + 1) ^ d ∧
        ∀ i, Circuit.InpMember i (Cfam m) → i < m + 1) ∧
      ∀ x : BinStr, L x ↔
        ∀ w : BinStr, w.length ≤ c * (x.length + 1) ^ D →
          Circuit.eval (bitOf (x ++ w)) (Cfam (x.length + w.length)) = true) →
    Sigma 2 L

/-- **Karp–Lipton, assembled.**  `NP ⊆ P/poly` together with the isolated
verification step yields `PH = Σ₂` (`Π₂ ⊆ Σ₂`). -/
theorem karp_lipton_of_verification (hV : KLVerification) (h : NP_subset_PFormula) :
    PH_eq_Sigma2 :=
  fun L hL => hV L (pi2_universal_of_circuits h hL)

/-- A sanity check on the conclusion's vocabulary: `P ⊆ Σ₂` (`PVNP.PH` proves
`P ⊆ Σ_k` at every level). -/
theorem InP_subset_Sigma2 (L : Language) (h : InP L) : Sigma 2 L :=
  InP_subset_Sigma 2 L h

/-! ## A fixed-horizon normal form

`PolyTimeK` asks only that *some* halting time within the polynomial bound
carries the answer.  A construction that compares two machines wants the halting
time itself to be a fixed polynomial of the input length, so that both can be
inspected at one common horizon.  `PolyTimeHorizon` is that normal form, and
`InPHorizon ⊆ InP` recovers the class.

(The earlier version of `PolyTimeK` omitted the `Absorbing` hypothesis, which
made it degenerate: an alternating two-state machine decided every Boolean
function.  That collapse is now recorded separately, as a theorem about the old
predicate, in `PVNP.Degeneracy`.)
-/

/-- At the fixed horizon `c * (n + 1) ^ deg` the machine is halting with
`accept` equal to `f x`, for every input `x`. -/
def PolyTimeHorizon (f : BinStr → Bool) : Prop :=
  ∃ (M : Machine 1) (deg c : Nat), Absorbing M ∧
    ∀ x : BinStr,
      M.isHalt (run M (c * (x.length + 1) ^ deg)
        (startCfg M (fun _ : Fin 1 => x))).state = true ∧
      M.accept (run M (c * (x.length + 1) ^ deg)
        (startCfg M (fun _ : Fin 1 => x))).state = f x

/-- `L ∈ P` decided at a fixed horizon. -/
def InPHorizon (L : Language) : Prop :=
  ∃ f : BinStr → Bool, PolyTimeHorizon f ∧ ∀ x : BinStr, L x ↔ f x = true

/-- A fixed-horizon decider is a `PolyTime` decider: the horizon is a valid
halting time, and `Absorbing` makes the verdict independent of which halting
time is read. -/
theorem InPHorizon.subset_InP {L : Language} (h : InPHorizon L) : InP L := by
  obtain ⟨f, ⟨M, deg, c, habs, hrun⟩, hdec⟩ := h
  refine ⟨f, ⟨M, deg, c, habs, ?_⟩, hdec⟩
  intro args
  have hargs : args = (fun _ : Fin 1 => args 0) := by funext i; rw [fin1_eq i]
  rw [hargs]
  exact ⟨c * ((args 0).length + 1) ^ deg, Nat.le_refl _,
    (hrun (args 0)).1, (hrun (args 0)).2⟩

/-! ## Axiom footprints -/

#print axioms PFormula_compl
#print axioms PFormula_and
#print axioms PFormula_or
#print axioms PFormula_firstBit
#print axioms PFormula_allBits
#print axioms InP_subset_PAdvice
#print axioms PAdvice_compl
#print axioms NP_subset_PFormula_coNP
#print axioms InCoNP_subset_Sigma2
#print axioms pi2_universal_of_circuits
#print axioms karp_lipton_of_verification
#print axioms InP_subset_Sigma2
#print axioms InPHorizon.subset_InP

end PVNP
