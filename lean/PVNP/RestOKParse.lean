/-
Parsing the witness of the MCSP local verifier, and the exact reduction of
`restOK` on a canonical witness.

`PVNP/MCSPLocalMachine.lean` splits the local verifier as

  `mcspLocalVerify x w = lenOK x && restOK x w`

and leaves the machine obligation `MCSPLocalCorePolyTime := PolyTime2 restOK`.
`PVNP/MCSPLocalClean.lean` states the clean-run interface `RestOKClean M`.
This file discharges the *specification* half of that obligation:

* the witness `encNat L ++ encC C ++ table` is split by `takeUnary`/`parseC`
  back into `C` and `table` (the decoder's output on an encoded witness);
* on the honest witness `localWitness n C`, `restOK` reduces exactly to the
  three checks `decide (C.numGates ≤ s) && inputsLt n C && localCheck …`;
* consequently `restOK` accepts the honest witness iff the circuit meets the
  MCSP conditions.

The second half of the file builds a verified `Machine 2` for the *unary budget
comparison* `numGates ≤ s` — the arithmetic core of the gate-bound check —
using the lockstep technique of `witnessBoundM`.  The remaining machine work
(the prefix parser and the local checker) is stated precisely at the end.

No `sorry`, no `axiom`, no `native_decide`; imports are Lean 4 core plus
`PVNP.MCSPLocalClean`.
-/
import PVNP.MCSPLocalClean

namespace PVNP

open Tseitin

/-! ## The decoder on an encoded witness

A canonical witness is `encNat L ++ encC C ++ table` with `L = (encC C).length`.
`takeUnary` recovers `L` and the remainder `encC C ++ table`, and `parseC`
(with fuel `L + 1`) recovers `C` and `table`.  These are the two elementary
parse facts that every later machine phase must reproduce. -/

/-- `takeUnary` of the canonical witness header. -/
theorem takeUnary_encWitness (L : Nat) (C : Circuit) (table : BinStr) :
    takeUnary (encNat L ++ (encC C ++ table)) = (L, encC C ++ table) :=
  takeUnary_encNat L (encC C ++ table)

/-- `parseC` on the canonical witness body.  This is `parseC_enc` with the fuel
pinned to the header length. -/
theorem parseC_encWitness (C : Circuit) (table : BinStr) :
    parseC ((encC C).length + 1) (encC C ++ table) = some (C, table) :=
  parseC_enc C table

/-- **The decoder inverts the witness encoding.**  On the canonical witness the
parse-and-check engine returns exactly the three local checks. -/
theorem restOK_encWitness (n s : Nat) (tt : BinStr) (C : Circuit) (table : BinStr) :
    restOK (encInst n s tt) (encNat (encC C).length ++ (encC C ++ table))
      = (decide (C.numGates ≤ s) && inputsLt n C &&
          localCheck n (ofCircuit C).gates table tt) := by
  simp only [restOK, decInst_enc, takeUnary_encNat, parseC_enc]

/-- The `restOK` decomposition on an arbitrary witness that the decoder splits
as `(L, r)` and `parseC` splits as `(C, table)`.  This is the `restOK`
counterpart of `mcspLocalVerify_eq_true_iff`. -/
theorem restOK_eq_of_parse (x w : BinStr) (n s : Nat) (tt : BinStr)
    (L : Nat) (r : BinStr) (C : Circuit) (table : BinStr)
    (hx : decInst x = some (n, s, tt)) (hw : takeUnary w = (L, r))
    (hc : parseC (L + 1) r = some (C, table)) :
    restOK x w = (decide (C.numGates ≤ s) && inputsLt n C &&
        localCheck n (ofCircuit C).gates table tt) := by
  simp only [restOK, hx, hw, hc]

/-! ## The honest witness

`localWitness n C = encNat (encC C).length ++ (encC C ++ localTable …)` is the
witness on which the local check is complete.  On it `restOK` becomes the three
checks, so its acceptance is exactly the MCSP condition on `C`. -/

/-- **`restOK` on the honest witness.** -/
theorem restOK_localWitness (n s : Nat) (tt : BinStr) (C : Circuit) :
    restOK (encInst n s tt) (localWitness n C)
      = (decide (C.numGates ≤ s) && inputsLt n C &&
          localCheck n (ofCircuit C).gates (localTable n (ofCircuit C).gates) tt) := by
  unfold localWitness
  exact restOK_encWitness n s tt C (localTable n (ofCircuit C).gates)

/-- **Acceptance of the honest witness is exactly the three checks.** -/
theorem restOK_localWitness_eq_true_iff (n s : Nat) (tt : BinStr) (C : Circuit) :
    restOK (encInst n s tt) (localWitness n C) = true ↔
      C.numGates ≤ s ∧ inputsLt n C = true ∧
        localCheck n (ofCircuit C).gates (localTable n (ofCircuit C).gates) tt = true := by
  rw [restOK_localWitness]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hg, hi⟩, hl⟩; exact ⟨hg, hi, hl⟩
  · rintro ⟨hg, hi, hl⟩; exact ⟨⟨hg, hi⟩, hl⟩

/-- **Completeness at the witness level.**  A circuit meeting the MCSP

conditions makes the honest witness accepted by `restOK`. -/
theorem restOK_localWitness_true (n s : Nat) (tt : BinStr) (C : Circuit)
    (hg : C.numGates ≤ s)
    (hi : ∀ i, Circuit.InpMember i C → i < n)
    (he : ∀ σ, Circuit.eval σ C = bitOf tt (numOf n σ)) :
    restOK (encInst n s tt) (localWitness n C) = true := by
  rw [restOK_localWitness_eq_true_iff]
  exact ⟨hg, (inputsLt_correct n C).mpr hi, localCheck_complete n tt C he⟩

/-- **Soundness at the witness level.**  Acceptance of the honest witness
certifies the gate bound, the input range, and that `C` computes `tt`. -/
theorem restOK_localWitness_sound (n s : Nat) (tt : BinStr) (C : Circuit)
    (hv : restOK (encInst n s tt) (localWitness n C) = true) :
    C.numGates ≤ s ∧ (∀ i, Circuit.InpMember i C → i < n) ∧
      ∀ σ, Circuit.eval σ C = bitOf tt (numOf n σ) := by
  rw [restOK_localWitness_eq_true_iff] at hv
  obtain ⟨hg, hi, hl⟩ := hv
  exact ⟨hg, (inputsLt_correct n C).mp hi,
    localCheck_sound n tt C (localTable n (ofCircuit C).gates)
      ((inputsLt_correct n C).mp hi) hl⟩

/-! ### Axiom footprints (specification half) -/

#print axioms takeUnary_encWitness
#print axioms parseC_encWitness
#print axioms restOK_encWitness
#print axioms restOK_eq_of_parse
#print axioms restOK_localWitness
#print axioms restOK_localWitness_eq_true_iff
#print axioms restOK_localWitness_true
#print axioms restOK_localWitness_sound

/-! ## Facts about `takeUnary` as a prefix of `true`s

The unary budget comparator below scans a run of `true`s on each tape until the
first non-`true` symbol.  These two lemmas pin down what the head reads inside
the run (`some true`) and at its end (anything but `some true`). -/

/-- Equation lemmas for `takeUnary`, so the prefix reasoning is algebraic. -/
theorem takeUnary_nil : takeUnary ([] : BinStr) = (0, []) := rfl
theorem takeUnary_true (ys : BinStr) :
    takeUnary (true :: ys) = ((takeUnary ys).1 + 1, (takeUnary ys).2) := rfl
theorem takeUnary_false (ys : BinStr) :
    takeUnary (false :: ys) = (0, ys) := rfl

/-- Inside the leading run of `true`s, the tape reads `true`. -/
theorem getElem?_takeUnary_true : ∀ (x : BinStr) (t : Nat),
    t < (takeUnary x).1 → x[t]? = some true
  | [], t, h => by simp [takeUnary_nil] at h
  | true :: rest, t, h => by
      cases t with
      | zero => rfl
      | succ s =>
          rw [takeUnary_true] at h
          have hs : s < (takeUnary rest).1 := by omega
          have := getElem?_takeUnary_true rest s hs
          show rest[s]? = some true
          exact this
  | false :: rest, t, h => by simp [takeUnary_false] at h

/-- At the end of the leading run of `true`s, the tape no longer reads `true`
(it reads `some false` or `none`). -/
theorem getElem?_takeUnary_count_ne : ∀ (x : BinStr),
    x[(takeUnary x).1]? ≠ some true
  | [] => by simp [takeUnary_nil]
  | true :: rest => by
      rw [takeUnary_true]
      show rest[(takeUnary rest).1]? ≠ some true
      exact getElem?_takeUnary_count_ne rest
  | false :: rest => by
      rw [takeUnary_false]
      simp

/-! ## The unary budget comparator

`unaryLeM` decides `(takeUnary w).1 ≤ (takeUnary x).1`, i.e. whether the unary
count on tape 1 does not exceed the unary count on tape 0.  It is the arithmetic
core of the gate-bound test `C.numGates ≤ s` once the gate count has been
written in unary on one tape and the budget `s` sits on the other.

The machine advances both heads in lockstep while both read `true`.  The first
tape whose run of `true`s ends decides the comparison:

* tape 1 ends first (or both end together) — the witness count is `≤` the
  instance count, accept;
* tape 0 ends first while tape 1 still reads `true` — the instance count is
  strictly smaller, reject.

States: `0` scan, `1` halt-accept, `2` halt-reject. -/
def ulStep (q : Fin 3) (σ : Fin 2 → Option Bool) :
    Fin 3 × Bool × Dir × (Fin 2 → Dir) :=
  if q = (0 : Fin 3) then
    match σ 1 with
    | some true =>
        match σ 0 with
        | some true => (0, false, Dir.N, fun _ => Dir.R)
        | _ => (2, false, Dir.N, fun _ => Dir.N)
    | _ => (1, false, Dir.N, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

abbrev unaryLeM : Machine 2 where
  Q      := 3
  start  := 0
  isHalt q := decide (q = (1 : Fin 3) ∨ q = (2 : Fin 3))
  accept q := decide (q = (1 : Fin 3))
  step q σ _ := ulStep q σ

theorem ulStep_scan (σ : Fin 2 → Option Bool)
    (h0 : σ 0 = some true) (h1 : σ 1 = some true) :
    ulStep (0 : Fin 3) σ = (0, false, Dir.N, fun _ => Dir.R) := by
  simp [ulStep, h0, h1]

theorem ulStep_reject (σ : Fin 2 → Option Bool)
    (h0 : σ 0 ≠ some true) (h1 : σ 1 = some true) :
    ulStep (0 : Fin 3) σ = (2, false, Dir.N, fun _ => Dir.N) := by
  simp only [ulStep, h1]
  cases h : σ 0 with
  | none => rfl
  | some b => cases b with
      | false => rfl
      | true => exact absurd h h0

theorem ulStep_accept (σ : Fin 2 → Option Bool)
    (h1 : σ 1 ≠ some true) :
    ulStep (0 : Fin 3) σ = (1, false, Dir.N, fun _ => Dir.N) := by
  simp only [ulStep]
  cases h : σ 1 with
  | none => rfl
  | some b => cases b with
      | false => rfl
      | true => exact absurd h h1

theorem ulStep_write (q : Fin 3) (σ : Fin 2 → Option Bool) :
    (ulStep q σ).2.1 = false := by
  by_cases hq : q = 0
  · rw [ulStep, if_pos hq]
    cases h1 : σ 1 with
    | none => rfl
    | some b =>
        cases b with
        | false => rfl
        | true =>
            cases h0 : σ 0 with
            | none => rfl
            | some c => cases c <;> rfl
  · rw [ulStep, if_neg hq]

theorem ulStep_workDir (q : Fin 3) (σ : Fin 2 → Option Bool) :
    (ulStep q σ).2.2.1 = Dir.N := by
  by_cases hq : q = 0
  · rw [ulStep, if_pos hq]
    cases h1 : σ 1 with
    | none => rfl
    | some b =>
        cases b with
        | false => rfl
        | true =>
            cases h0 : σ 0 with
            | none => rfl
            | some c => cases c <;> rfl
  · rw [ulStep, if_neg hq]

theorem unaryLeM_accept_one : unaryLeM.accept (1 : Fin 3) = true := by decide
theorem unaryLeM_accept_two : unaryLeM.accept (2 : Fin 3) = false := by decide
theorem unaryLeM_halt_one : unaryLeM.isHalt (1 : Fin 3) = true := by decide
theorem unaryLeM_halt_two : unaryLeM.isHalt (2 : Fin 3) = true := by decide

theorem unaryLeM_absorbing : Absorbing unaryLeM := by
  intro q σ w hq
  have hq' : q = (1 : Fin 3) ∨ q = (2 : Fin 3) := by
    have := hq; unfold unaryLeM at this; exact of_decide_eq_true this
  rcases hq' with h | h
  · rw [h]
    show (ulStep (1 : Fin 3) σ).1 = 1
    rw [ulStep, if_neg (by decide)]
  · rw [h]
    show (ulStep (2 : Fin 3) σ).1 = 2
    rw [ulStep, if_neg (by decide)]

/-- Lockstep invariant: state `0`, both heads at position `t`, blank work tape. -/
def ULInv (x w : BinStr) (t : Nat) (c : Config 2 unaryLeM) : Prop :=
  c.state = (0 : Fin 3) ∧ c.inputs 0 = ⟨x, t⟩ ∧ c.inputs 1 = ⟨w, t⟩ ∧ c.work = Tape.blank

theorem ULInv_start (x w : BinStr) :
    ULInv x w 0 (startCfg unaryLeM (tpair x w)) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem ULInv_step (x w : BinStr) (t : Nat) (c : Config 2 unaryLeM)
    (ht : t < Nat.min (takeUnary x).1 (takeUnary w).1) (h : ULInv x w t c) :
    ULInv x w (t + 1) (stepCfg unaryLeM c) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := h
  have htx : t < (takeUnary x).1 := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have htw : t < (takeUnary w).1 := Nat.lt_of_lt_of_le ht (Nat.min_le_right _ _)
  have hxr : x[t]? = some true := getElem?_takeUnary_true x t htx
  have hwr : w[t]? = some true := getElem?_takeUnary_true w t htw
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some true := by
    show InTape.read (c.inputs 0) = some true
    rw [hi0]; exact hxr
  have hr1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true
    rw [hi1]; exact hwr
  have hstep : unaryLeM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell
      = (0, false, Dir.N, fun _ => Dir.R) := by
    rw [hst]
    exact ulStep_scan (fun i : Fin 2 => InTape.read (c.inputs i)) hr0 hr1
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (unaryLeM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).1 = _
    rw [hstep]
  · show InTape.move (c.inputs 0)
        ((unaryLeM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 0)
        = ⟨x, t + 1⟩
    rw [hstep]
    show InTape.move (c.inputs 0) Dir.R = ⟨x, t + 1⟩
    rw [hi0]; rfl
  · show InTape.move (c.inputs 1)
        ((unaryLeM.step c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 1)
        = ⟨w, t + 1⟩
    rw [hstep]
    show InTape.move (c.inputs 1) Dir.R = ⟨w, t + 1⟩
    rw [hi1]; rfl
  · simp only [stepCfg, ulStep_write, ulStep_workDir, hw]
    rfl

theorem unaryLeM_run_inv (x w : BinStr) :
    ∀ t, t ≤ Nat.min (takeUnary x).1 (takeUnary w).1 →
      ULInv x w t (run unaryLeM t (startCfg unaryLeM (tpair x w))) := by
  intro t
  induction t with
  | zero => intro _; exact ULInv_start x w
  | succ n ih =>
      intro hn
      exact ULInv_step x w n _ (by omega) (ih (by omega))

/-- **Correctness of the budget comparison.** -/
theorem unaryLeM_accept_run (x w : BinStr) :
    unaryLeM.accept
      (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1 + 1)
        (startCfg unaryLeM (tpair x w))).state
      = decide ((takeUnary w).1 ≤ (takeUnary x).1) := by
  have hinv := unaryLeM_run_inv x w (Nat.min (takeUnary x).1 (takeUnary w).1) (Nat.le_refl _)
  obtain ⟨hst, hi0, hi1, hw⟩ := hinv
  by_cases hc : (takeUnary w).1 ≤ (takeUnary x).1
  · have hmin : Nat.min (takeUnary x).1 (takeUnary w).1 = (takeUnary w).1 :=
      Nat.min_eq_right hc
    have hwr :  w[Nat.min (takeUnary x).1 (takeUnary w).1]? ≠ some true := by
      rw [hmin]; exact getElem?_takeUnary_count_ne w
    have hr1 : (fun i : Fin 2 => InTape.read
          ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs i)) 1 ≠ some true := by
      show InTape.read ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs 1) ≠ some true
      rw [hi1]; exact hwr
    have hstep : (unaryLeM.step
          (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).state
          (fun i : Fin 2 => InTape.read
            ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
              (startCfg unaryLeM (tpair x w))).inputs i))
          (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).work.cell)
        = (1, false, Dir.N, fun _ => Dir.N) := by
      rw [hst]; exact ulStep_accept (fun i : Fin 2 => InTape.read ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1) (startCfg unaryLeM (tpair x w))).inputs i)) hr1
    have hstate : (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1 + 1)
          (startCfg unaryLeM (tpair x w))).state = (1 : Fin 3) := by
      show (unaryLeM.step _ _ _).1 = (1 : Fin 3)
      rw [hstep]
    rw [hstate, unaryLeM_accept_one]
    simp [hc]
  · have hlt : (takeUnary x).1 < (takeUnary w).1 := by omega
    have hmin : Nat.min (takeUnary x).1 (takeUnary w).1 = (takeUnary x).1 :=
      Nat.min_eq_left (Nat.le_of_lt hlt)
    have hxr :  x[Nat.min (takeUnary x).1 (takeUnary w).1]? ≠ some true := by
      rw [hmin]; exact getElem?_takeUnary_count_ne x
    have hwr :  w[Nat.min (takeUnary x).1 (takeUnary w).1]? = some true := by
      rw [hmin]; exact getElem?_takeUnary_true w _ hlt
    have hr0 : (fun i : Fin 2 => InTape.read
          ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs i)) 0 ≠ some true := by
      show InTape.read ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs 0) ≠ some true
      rw [hi0]; exact hxr
    have hr1 : (fun i : Fin 2 => InTape.read
          ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs i)) 1 = some true := by
      show InTape.read ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs 1) = some true
      rw [hi1]; exact hwr
    have hstep : (unaryLeM.step
          (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).state
          (fun i : Fin 2 => InTape.read
            ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
              (startCfg unaryLeM (tpair x w))).inputs i))
          (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).work.cell)
        = (2, false, Dir.N, fun _ => Dir.N) := by
      rw [hst]; exact ulStep_reject (fun i : Fin 2 => InTape.read ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1) (startCfg unaryLeM (tpair x w))).inputs i)) hr0 hr1
    have hstate : (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1 + 1)
          (startCfg unaryLeM (tpair x w))).state = (2 : Fin 3) := by
      show (unaryLeM.step _ _ _).1 = (2 : Fin 3)
      rw [hstep]
    rw [hstate, unaryLeM_accept_two]
    simp [hc]

/-- **The budget comparison halts within the horizon.** -/
theorem unaryLeM_halt_run (x w : BinStr) :
    unaryLeM.isHalt
      (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1 + 1)
        (startCfg unaryLeM (tpair x w))).state = true := by
  have hinv := unaryLeM_run_inv x w (Nat.min (takeUnary x).1 (takeUnary w).1) (Nat.le_refl _)
  obtain ⟨hst, hi0, hi1, hw⟩ := hinv
  by_cases hc : (takeUnary w).1 ≤ (takeUnary x).1
  · have hmin : Nat.min (takeUnary x).1 (takeUnary w).1 = (takeUnary w).1 :=
      Nat.min_eq_right hc
    have hwr :  w[Nat.min (takeUnary x).1 (takeUnary w).1]? ≠ some true := by
      rw [hmin]; exact getElem?_takeUnary_count_ne w
    have hr1 : (fun i : Fin 2 => InTape.read
          ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs i)) 1 ≠ some true := by
      show InTape.read ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs 1) ≠ some true
      rw [hi1]; exact hwr
    have hstep : (unaryLeM.step
          (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).state
          (fun i : Fin 2 => InTape.read
            ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
              (startCfg unaryLeM (tpair x w))).inputs i))
          (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).work.cell)
        = (1, false, Dir.N, fun _ => Dir.N) := by
      rw [hst]; exact ulStep_accept (fun i : Fin 2 => InTape.read ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1) (startCfg unaryLeM (tpair x w))).inputs i)) hr1
    have hstate : (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1 + 1)
          (startCfg unaryLeM (tpair x w))).state = (1 : Fin 3) := by
      show (unaryLeM.step _ _ _).1 = (1 : Fin 3)
      rw [hstep]
    rw [hstate, unaryLeM_halt_one]
  · have hlt : (takeUnary x).1 < (takeUnary w).1 := by omega
    have hmin : Nat.min (takeUnary x).1 (takeUnary w).1 = (takeUnary x).1 :=
      Nat.min_eq_left (Nat.le_of_lt hlt)
    have hxr :  x[Nat.min (takeUnary x).1 (takeUnary w).1]? ≠ some true := by
      rw [hmin]; exact getElem?_takeUnary_count_ne x
    have hwr :  w[Nat.min (takeUnary x).1 (takeUnary w).1]? = some true := by
      rw [hmin]; exact getElem?_takeUnary_true w _ hlt
    have hr0 : (fun i : Fin 2 => InTape.read
          ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs i)) 0 ≠ some true := by
      show InTape.read ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs 0) ≠ some true
      rw [hi0]; exact hxr
    have hr1 : (fun i : Fin 2 => InTape.read
          ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs i)) 1 = some true := by
      show InTape.read ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).inputs 1) = some true
      rw [hi1]; exact hwr
    have hstep : (unaryLeM.step
          (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).state
          (fun i : Fin 2 => InTape.read
            ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
              (startCfg unaryLeM (tpair x w))).inputs i))
          (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1)
            (startCfg unaryLeM (tpair x w))).work.cell)
        = (2, false, Dir.N, fun _ => Dir.N) := by
      rw [hst]; exact ulStep_reject (fun i : Fin 2 => InTape.read ((run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1) (startCfg unaryLeM (tpair x w))).inputs i)) hr0 hr1
    have hstate : (run unaryLeM (Nat.min (takeUnary x).1 (takeUnary w).1 + 1)
          (startCfg unaryLeM (tpair x w))).state = (2 : Fin 3) := by
      show (unaryLeM.step _ _ _).1 = (2 : Fin 3)
      rw [hstep]
    rw [hstate, unaryLeM_halt_two]

/-- **The unary budget comparison is polynomial time.** -/
theorem unaryLe_polyTime2 :
    PolyTime2 (fun x w => decide ((takeUnary w).1 ≤ (takeUnary x).1)) := by
  refine ⟨unaryLeM, 1, 1, unaryLeM_absorbing, ?_⟩
  intro args
  refine ⟨Nat.min (takeUnary (args 0)).1 (takeUnary (args 1)).1 + 1, ?_, ?_, ?_⟩
  · have h0 : (takeUnary (args 0)).1 ≤ (args 0).length := takeUnary_fst_le _
    have hm : Nat.min (takeUnary (args 0)).1 (takeUnary (args 1)).1
        ≤ (args 0).length + (args 1).length :=
      Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans h0 (Nat.le_add_right _ _))
    show Nat.min (takeUnary (args 0)).1 (takeUnary (args 1)).1 + 1
        ≤ 1 * ((args 0).length + (args 1).length + 1) ^ 1
    rw [Nat.pow_one, Nat.one_mul]
    omega
  · rw [← tpair_eta args]
    exact unaryLeM_halt_run (args 0) (args 1)
  · rw [← tpair_eta args]
    exact unaryLeM_accept_run (args 0) (args 1)

/-! ### Axiom footprints (machine half) -/

#print axioms unaryLeM_absorbing
#print axioms unaryLeM_run_inv
#print axioms unaryLeM_accept_run
#print axioms unaryLeM_halt_run
#print axioms unaryLe_polyTime2

/-! ## Splitting `restOK` into the gate stage and the local stage

`restOK` performs one parse and then three checks.  Steps 1–2 of the task are
the parse together with the gate-bound and input-range checks; step 3 is the
local check on the recovered table.  The two pure functions below make that
split explicit, and `restOK_eq_gate_and_local` proves it is exact.  This is the
correctness statement whose *machines* are the two remaining engines: a
`Machine 2` for `restOKGateFn` (the parser plus the two scans) and a `Machine 2`
for `restOKLocalFn` (the value-table checker). -/

/-- Steps 1–2: parse the witness, recover `C`, and check `numGates ≤ s` and
`inputsLt n C`.  The value table is parsed but not inspected. -/
def restOKGateFn (x w : BinStr) : Bool :=
  match decInst x with
  | none => false
  | some (n, s, _tt) =>
      match takeUnary w with
      | (L, r) =>
          match parseC (L + 1) r with
          | none => false
          | some (C, _table) => decide (C.numGates ≤ s) && inputsLt n C

/-- Step 3: the local check on the parsed value table. -/
def restOKLocalFn (x w : BinStr) : Bool :=
  match decInst x with
  | none => false
  | some (n, _s, tt) =>
      match takeUnary w with
      | (L, r) =>
          match parseC (L + 1) r with
          | none => false
          | some (C, table) => localCheck n (ofCircuit C).gates table tt

/-- **`restOK` is the conjunction of the gate stage and the local stage.** -/
theorem restOK_eq_gate_and_local (x w : BinStr) :
    restOK x w = (restOKGateFn x w && restOKLocalFn x w) := by
  cases hx : decInst x with
  | none => simp [restOK, restOKGateFn, restOKLocalFn, hx]
  | some p =>
      obtain ⟨n, s, tt⟩ := p
      cases hw : takeUnary w with
      | mk L r =>
          cases hp : parseC (L + 1) r with
          | none => simp [restOK, restOKGateFn, restOKLocalFn, hx, hw, hp]
          | some q =>
              obtain ⟨C, table⟩ := q
              simp [restOK, restOKGateFn, restOKLocalFn, hx, hw, hp, Bool.and_assoc]

/-- The gate stage on the honest witness: exactly the two scans. -/
theorem restOKGateFn_localWitness (n s : Nat) (tt : BinStr) (C : Circuit) :
    restOKGateFn (encInst n s tt) (localWitness n C)
      = (decide (C.numGates ≤ s) && inputsLt n C) := by
  simp only [restOKGateFn, localWitness, decInst_enc, takeUnary_encNat, parseC_enc]

/-- The local stage on the honest witness: exactly `localCheck`. -/
theorem restOKLocalFn_localWitness (n s : Nat) (tt : BinStr) (C : Circuit) :
    restOKLocalFn (encInst n s tt) (localWitness n C)
      = localCheck n (ofCircuit C).gates (localTable n (ofCircuit C).gates) tt := by
  simp only [restOKLocalFn, localWitness, decInst_enc, takeUnary_encNat, parseC_enc]

/-! ## The precise invariant of the local-check machine

The local check reads, for every assignment index `a < 2^n` and gate index
`j < M` (`M = gs.length`), the value bit at table position `a * M + j` and
compares it with the gate equation on the earlier bits of the same block.
`localIterOK` is that single read-and-compare; `outOK` is the output equation.

`localCheck_eq_forall` states exactly what a local-check machine must maintain
on its unary `(a, j)` counters: at every counter value it must confirm
`localIterOK`, and at the end of each block it must confirm `outOK`.  This is
the residual invariant referred to in the report. -/

/-- The single gate equation at block `a`, gate `j`, read directly from the
table (random access position `a * M + j`). -/
def localIterOK (n : Nat) (gs : List Gate) (table : BinStr) (a j : Nat) : Bool :=
  (valBlock table gs.length a).getD j false
    == Gate.eval ((valBlock table gs.length a).take j) (assignOf n a)
         (gs.getD j (Gate.const false))

/-- The output equation for block `a`. -/
def outOK (n : Nat) (gs : List Gate) (table tt : BinStr) (a : Nat) : Bool :=
  (valBlock table gs.length a).getD (gs.length - 1) false
    == bitOf tt (numOf n (assignOf n a))

theorem gateOK_eq_all_localIterOK (n : Nat) (gs : List Gate) (table : BinStr) (a : Nat) :
    gateOK gs (valBlock table gs.length a) (assignOf n a)
      = (List.range gs.length).all (fun j => localIterOK n gs table a j) := by
  unfold gateOK localIterOK
  rfl

theorem assignOK_eq_gateOK_and_outOK (n : Nat) (gs : List Gate) (table tt : BinStr) (a : Nat) :
    assignOK n gs table tt a
      = (gateOK gs (valBlock table gs.length a) (assignOf n a) && outOK n gs table tt a) := by
  unfold assignOK gateOK outOK
  rfl

/-- **The exact per-counter obligation of the local-check machine.** -/
theorem localCheck_eq_forall (n : Nat) (gs : List Gate) (table tt : BinStr) :
    localCheck n gs table tt = true ↔
      ∀ a, a < 2 ^ n →
        (∀ j, j < gs.length → localIterOK n gs table a j = true) ∧
        outOK n gs table tt a = true := by
  unfold localCheck
  rw [List.all_eq_true]
  constructor
  · intro h a ha
    have ha' : a ∈ List.range (2 ^ n) := List.mem_range.mpr ha
    have haOK := h a ha'
    rw [assignOK_eq_gateOK_and_outOK] at haOK
    rw [Bool.and_eq_true] at haOK
    obtain ⟨hg, ho⟩ := haOK
    rw [gateOK_eq_all_localIterOK, List.all_eq_true] at hg
    refine ⟨?_, ho⟩
    intro j hj
    exact hg j (List.mem_range.mpr hj)
  · intro h a ha'
    have ha : a < 2 ^ n := List.mem_range.mp ha'
    obtain ⟨hg, ho⟩ := h a ha
    rw [assignOK_eq_gateOK_and_outOK, Bool.and_eq_true]
    refine ⟨?_, ho⟩
    rw [gateOK_eq_all_localIterOK, List.all_eq_true]
    intro j hj
    exact hg j (List.mem_range.mp hj)

/-! ## Packaging: two clean-run engines reassemble `RestOKClean`

`RestOKGateClean M` and `RestOKLocalClean M` are the two engine obligations.
`RestOKClean_of_parts` sequences them with `seqM` and obtains a clean-run
machine for the full `restOK` in `CleanRun.comp`'s sum time bound.  The
`RestOKLocalClean` obligation is the one whose invariant is spelled out by
`localCheck_eq_forall`. -/

/-- A clean-run machine deciding the gate stage `restOKGateFn`. -/
def RestOKGateClean (M : Machine 2) : Prop :=
  CleanRun M len2 (fun a : Fin 2 → BinStr => restOKGateFn (a 0) (a 1))

/-- A clean-run machine deciding the local stage `restOKLocalFn`. -/
def RestOKLocalClean (M : Machine 2) : Prop :=
  CleanRun M len2 (fun a : Fin 2 → BinStr => restOKLocalFn (a 0) (a 1))

/-- **Steps 1–2 and step 3 reassemble into `restOK`.**  Given clean-run engines
for the two stages, `seqM` is a clean-run engine for the full verifier. -/
theorem RestOKClean_of_parts (Mg Ml : Machine 2)
    (hg : RestOKGateClean Mg) (hl : RestOKLocalClean Ml) :
    RestOKClean (seqM Mg Ml) := by
  obtain ⟨deg, c, hAbs, hb⟩ := CleanRun.comp hg hl
  refine ⟨deg, c, hAbs, ?_⟩
  intro args
  obtain ⟨t, ht, hhalt, hacc, hfirst, hclean⟩ := hb args
  refine ⟨t, ht, hhalt, ?_, hfirst, hclean⟩
  rw [hacc]
  show (restOKGateFn (args 0) (args 1) && restOKLocalFn (args 0) (args 1))
      = restOK (args 0) (args 1)
  rw [restOK_eq_gate_and_local]

/-- **The reassembled verifier's core obligation, from the two stages.** -/
theorem MCSPLocalCorePolyTime_of_parts (Mg Ml : Machine 2)
    (hg : RestOKGateClean Mg) (hl : RestOKLocalClean Ml) :
    MCSPLocalCorePolyTime :=
  MCSPLocalCorePolyTime_of_clean (seqM Mg Ml) (RestOKClean_of_parts Mg Ml hg hl)

/-! ## A verified first parser phase: reading the unary header

The very first step of the parser is to consume the leading unary number `L` of
the witness `encNat L ++ encC C ++ table` and record it as a unary counter on
the work tape.  `hdrCountM` does exactly that: it scans tape 1 through the
leading `true`s, writing one `true` per symbol on the work tape, and halts on
the first non-`true` symbol.

`hdrCountM_run` proves that after `L + 1` steps the machine is halted with the
work tape holding exactly `L` `true`s.  This is the concrete parser invariant
the later phases (circuit decode, gate scan, local check) build on.  Note that
the machine does not rewind the input head or erase the tape, so it is a bare
phase, not yet a clean-run stage; the rewind/erase wrapper is part of the
remaining work recorded in the report.

States: `0` scan, `1` halt-accept. -/
def hdrStep (q : Fin 2) (σ : Fin 2 → Option Bool) :
    Fin 2 × Bool × Dir × (Fin 2 → Dir) :=
  if q = (0 : Fin 2) then
    match σ 1 with
    | some true => (0, true, Dir.R, fun j => if j = 1 then Dir.R else Dir.N)
    | _ => (1, false, Dir.N, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

abbrev hdrCountM : Machine 2 where
  Q      := 2
  start  := 0
  isHalt q := decide (q = (1 : Fin 2))
  accept q := decide (q = (1 : Fin 2))
  step q σ _ := hdrStep q σ

theorem hdrStep_scan (σ : Fin 2 → Option Bool) (h1 : σ 1 = some true) :
    hdrStep (0 : Fin 2) σ = (0, true, Dir.R, fun j => if j = 1 then Dir.R else Dir.N) := by
  simp [hdrStep, h1]

theorem hdrStep_halt (σ : Fin 2 → Option Bool) (h1 : σ 1 ≠ some true) :
    hdrStep (0 : Fin 2) σ = (1, false, Dir.N, fun _ => Dir.N) := by
  simp only [hdrStep]
  cases h : σ 1 with
  | none => rfl
  | some b => cases b with
      | false => rfl
      | true => exact absurd h h1

theorem hdrCountM_halt_one : hdrCountM.isHalt (1 : Fin 2) = true := by decide
theorem hdrCountM_accept_one : hdrCountM.accept (1 : Fin 2) = true := by decide

theorem hdrCountM_absorbing : Absorbing hdrCountM := by
  intro q σ w hq
  have hq' : q = (1 : Fin 2) := by
    have := hq; unfold hdrCountM at this; exact of_decide_eq_true this
  rw [hq']
  show (hdrStep (1 : Fin 2) σ).1 = 1
  rw [hdrStep, if_neg (by decide)]

/-- Phase invariant: scanning state, input `1` at position `t`, input `0` fixed,
work tape holding `t` `true`s under the head and blank thereafter. -/
def HInv (x w : BinStr) (t : Nat) (c : Config 2 hdrCountM) : Prop :=
  c.state = (0 : Fin 2) ∧ c.inputs 0 = ⟨x, 0⟩ ∧ c.inputs 1 = ⟨w, t⟩ ∧
    c.work = ⟨List.replicate t true, false, []⟩

theorem HInv_start (x w : BinStr) :
    HInv x w 0 (startCfg hdrCountM (tpair x w)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rfl

theorem HInv_step (x w : BinStr) (t : Nat) (c : Config 2 hdrCountM)
    (ht : t < (takeUnary w).1) (h : HInv x w t c) :
    HInv x w (t + 1) (stepCfg hdrCountM c) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := h
  have hwr : w[t]? = some true := getElem?_takeUnary_true w t ht
  have hr1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true
    rw [hi1]; exact hwr
  have hstep : hdrStep c.state (fun i : Fin 2 => InTape.read (c.inputs i))
      = (0, true, Dir.R, fun j => if j = 1 then Dir.R else Dir.N) := by
    rw [hst]
    exact hdrStep_scan (fun i : Fin 2 => InTape.read (c.inputs i)) hr1
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (hdrStep c.state (fun i : Fin 2 => InTape.read (c.inputs i))).1 = _
    rw [hstep]
  · show InTape.move (c.inputs 0)
        ((hdrStep c.state (fun i : Fin 2 => InTape.read (c.inputs i))).2.2.2 0)
        = ⟨x, 0⟩
    rw [hstep]
    show InTape.move (c.inputs 0) Dir.N = ⟨x, 0⟩
    rw [hi0]; rfl
  · show InTape.move (c.inputs 1)
        ((hdrStep c.state (fun i : Fin 2 => InTape.read (c.inputs i))).2.2.2 1)
        = ⟨w, t + 1⟩
    rw [hstep]
    show InTape.move (c.inputs 1) Dir.R = ⟨w, t + 1⟩
    rw [hi1]; rfl
  · show (stepCfg hdrCountM c).work = ⟨List.replicate (t + 1) true, false, []⟩
    simp only [stepCfg]
    rw [hstep, hw, List.replicate_succ]
    rfl

theorem hdrCountM_run_inv (x w : BinStr) :
    ∀ t, t ≤ (takeUnary w).1 →
      HInv x w t (run hdrCountM t (startCfg hdrCountM (tpair x w))) := by
  intro t
  induction t with
  | zero => intro _; exact HInv_start x w
  | succ n ih =>
      intro hn
      exact HInv_step x w n _ (by omega) (ih (by omega))

/-- **The header parser phase.**  After `L + 1` steps (`L = (takeUnary w).1`)
`hdrCountM` is halted with the work tape holding `L` `true`s. -/
theorem hdrCountM_run (x w : BinStr) :
    (run hdrCountM ((takeUnary w).1 + 1) (startCfg hdrCountM (tpair x w))).state = (1 : Fin 2)
    ∧ (run hdrCountM ((takeUnary w).1 + 1) (startCfg hdrCountM (tpair x w))).work
        = ⟨List.replicate (takeUnary w).1 true, false, []⟩ := by
  have hinv := hdrCountM_run_inv x w (takeUnary w).1 (Nat.le_refl _)
  obtain ⟨hst, hi0, hi1, hw⟩ := hinv
  have hwr : w[(takeUnary w).1]? ≠ some true := getElem?_takeUnary_count_ne w
  have hr1 : (fun i : Fin 2 => InTape.read
        ((run hdrCountM (takeUnary w).1 (startCfg hdrCountM (tpair x w))).inputs i)) 1
        ≠ some true := by
    show InTape.read ((run hdrCountM (takeUnary w).1 (startCfg hdrCountM (tpair x w))).inputs 1)
        ≠ some true
    rw [hi1]; exact hwr
  have hstep : (hdrStep
        (run hdrCountM (takeUnary w).1 (startCfg hdrCountM (tpair x w))).state
        (fun i : Fin 2 => InTape.read
          ((run hdrCountM (takeUnary w).1 (startCfg hdrCountM (tpair x w))).inputs i)))
      = (1, false, Dir.N, fun _ => Dir.N) := by
    rw [hst]
    exact hdrStep_halt (fun i : Fin 2 => InTape.read
      ((run hdrCountM (takeUnary w).1 (startCfg hdrCountM (tpair x w))).inputs i)) hr1
  refine ⟨?_, ?_⟩
  · show (hdrStep
        (run hdrCountM (takeUnary w).1 (startCfg hdrCountM (tpair x w))).state
        (fun i : Fin 2 => InTape.read
          ((run hdrCountM (takeUnary w).1 (startCfg hdrCountM (tpair x w))).inputs i))).1
        = (1 : Fin 2)
    rw [hstep]
  · show (stepCfg hdrCountM
        (run hdrCountM (takeUnary w).1 (startCfg hdrCountM (tpair x w)))).work
        = ⟨List.replicate (takeUnary w).1 true, false, []⟩
    simp only [stepCfg]
    rw [hstep, hw]
    rfl

/-! ### Axiom footprints (header phase) -/

#print axioms hdrCountM_absorbing
#print axioms hdrCountM_run_inv
#print axioms hdrCountM_run

end PVNP
