/-
The index pass: `inpPassM`.

One control interleaves the tag reader with the self-timed comparator: non-`inp`
tokens consume their 2- or 3-bit tag; an `inp i` token consumes the tag then runs
the lockstep comparison of the unary index on tape 1 against the `n` block on
tape 0 (position 0), with the probe/pop reset, returning to the tag reader; a
failing index (`i ≥ n`) halts rejecting; the end of input halts accepting.  The
verdict is `allInpOK n rest`.

States: `0` read first tag bit; `1` second; `2` third; `3` comparator lockstep;
`4` reset probe; `5` probe check; `6` move tape 0; `7` halt-accept; `8`
halt-reject.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateInp`.
-/
import PVNP.GateInp

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

@[simp] theorem fin9_val_0 : ((0 : Fin 9)).val = 0 := rfl
@[simp] theorem fin9_val_1 : ((1 : Fin 9)).val = 1 := rfl
@[simp] theorem fin9_val_2 : ((2 : Fin 9)).val = 2 := rfl
@[simp] theorem fin9_val_3 : ((3 : Fin 9)).val = 3 := rfl
@[simp] theorem fin9_val_4 : ((4 : Fin 9)).val = 4 := rfl
@[simp] theorem fin9_val_5 : ((5 : Fin 9)).val = 5 := rfl
@[simp] theorem fin9_val_6 : ((6 : Fin 9)).val = 6 := rfl
@[simp] theorem fin9_val_7 : ((7 : Fin 9)).val = 7 := rfl
@[simp] theorem fin9_val_8 : ((8 : Fin 9)).val = 8 := rfl

/-- An input tape with its head at `0` is its data paired with `0`. -/
theorem inTape_eq_mk_zero (t : InTape) (h : t.pos = 0) : t = ⟨t.data, 0⟩ := by
  cases t with
  | mk d p => simp_all

/-- Transition of the index pass. -/
def passStep (q : Fin 9) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 9 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 =>
      match σ 1 with
      | none       => ((7 : Fin 9), false, Dir.N, fun _ => Dir.N)
      | some false => ((3 : Fin 9), false, Dir.N, dir1R)
      | some true  => ((1 : Fin 9), false, Dir.N, dir1R)
  | 1 =>
      match σ 1 with
      | none       => ((8 : Fin 9), false, Dir.N, fun _ => Dir.N)
      | some false => ((0 : Fin 9), false, Dir.N, dir1R)
      | some true  => ((2 : Fin 9), false, Dir.N, dir1R)
  | 2 =>
      match σ 1 with
      | none       => ((8 : Fin 9), false, Dir.N, fun _ => Dir.N)
      | some false => ((0 : Fin 9), false, Dir.N, dir1R)
      | some true  => ((0 : Fin 9), false, Dir.N, dir1R)
  | 3 =>
      match σ 0 with
      | some true =>
          match σ 1 with
          | some true  => ((3 : Fin 9), true, Dir.R, fun _ => Dir.R)
          | some false => ((4 : Fin 9), false, Dir.N, dir1R)
          | none       => ((8 : Fin 9), false, Dir.N, fun _ => Dir.N)
      | _ => ((8 : Fin 9), false, Dir.N, fun _ => Dir.N)
  | 4 => ((5 : Fin 9), false, Dir.L, fun _ => Dir.N)
  | 5 => (if w then (6 : Fin 9) else (0 : Fin 9), false, Dir.N, fun _ => Dir.N)
  | 6 => ((4 : Fin 9), false, Dir.N, dir0L)
  | 7 => (q, false, Dir.N, fun _ => Dir.N)
  | _ => (q, false, Dir.N, fun _ => Dir.N)

/-- The index pass. -/
abbrev inpPassM : Machine 2 where
  Q      := 9
  start  := (0 : Fin 9)
  isHalt q := decide (q.val = 7 ∨ q.val = 8)
  accept q := decide (q.val = 7)
  step q σ w := passStep q σ w

theorem inpPassM_absorbing : Absorbing inpPassM := by
  intro q σ w hq
  have hq' : q.val = 7 ∨ q.val = 8 := by
    have := hq; simp only [inpPassM, decide_eq_true_eq] at this; exact this
  rcases hq' with h | h
  · have hq7 : q = (7 : Fin 9) := Fin.ext h
    subst hq7; show (passStep (7 : Fin 9) σ w).1 = (7 : Fin 9); rfl
  · have hq8 : q = (8 : Fin 9) := Fin.ext h
    subst hq8; show (passStep (8 : Fin 9) σ w).1 = (8 : Fin 9); rfl

/-! ## Tag-reader phases -/

/-- End of input: 1 step to halt-accept. -/
theorem pass_end (c : Config 2 inpPassM) (hc : c.state = 0)
    (h0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = none) :
    (run inpPassM 1 c).state = (7 : Fin 9) ∧
      inpPassM.accept (run inpPassM 1 c).state = true := by
  have hs : passStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((7 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc]; simp [passStep, h0]
  have hc1 : (run inpPassM 1 c).state = (7 : Fin 9) := by
    show (stepCfg inpPassM c).state = _; simp only [stepCfg]; rw [hs]
  refine ⟨hc1, ?_⟩
  show inpPassM.accept (run inpPassM 1 c).state = true
  rw [hc1]; decide

/-- One `not` tag: 2 steps, back to the read state, tape 0 untouched. -/
theorem pass_not (pre suf : BinStr) (c : Config 2 inpPassM) (hc : c.state = 0)
    (hin : c.inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length⟩) :
    (run inpPassM 2 c).state = (0 : Fin 9) ∧
    (run inpPassM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length + 2⟩ ∧
    (run inpPassM 2 c).inputs 0 = c.inputs 0 ∧
    (run inpPassM 2 c).work.left = c.work.left := by
  have hb0 : (pre ++ tokBits UCTok.not ++ suf)[pre.length + 0]? = some true := by
    rw [read_mid pre (tokBits UCTok.not) suf 0 (by simp [tokBits])]; rfl
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true; rw [hin]; exact hb0
  have hs1 : passStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 9), false, Dir.N, dir1R) := by rw [hc]; simp [passStep, hr0]
  have hc1 : (run inpPassM 1 c).state = (1 : Fin 9) := by
    show (stepCfg inpPassM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run inpPassM 1 c).inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length + 1⟩ := by
    show (stepCfg inpPassM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hb1 : (pre ++ tokBits UCTok.not ++ suf)[pre.length + 1]? = some false := by
    rw [read_mid pre (tokBits UCTok.not) suf 1 (by simp [tokBits])]; rfl
  have hr1 : (fun i => InTape.read ((run inpPassM 1 c).inputs i)) 1 = some false := by
    show InTape.read ((run inpPassM 1 c).inputs 1) = some false; rw [hi1]; exact hb1
  have hs2 : passStep (run inpPassM 1 c).state
        (fun i => InTape.read ((run inpPassM 1 c).inputs i)) (run inpPassM 1 c).work.cell
      = ((0 : Fin 9), false, Dir.N, dir1R) := by rw [hc1]; simp [passStep, hr1]
  have hc2 : (run inpPassM 2 c).state = (0 : Fin 9) := by
    show (stepCfg inpPassM (run inpPassM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hi2 : (run inpPassM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length + 2⟩ := by
    show (stepCfg inpPassM (run inpPassM 1 c)).inputs 1 = _; simp only [stepCfg]; rw [hs2]
    show InTape.move ((run inpPassM 1 c).inputs 1) Dir.R = _; rw [hi1]; rfl
  have hi0 : (run inpPassM 2 c).inputs 0 = c.inputs 0 := by
    have e1 : (run inpPassM 1 c).inputs 0 = c.inputs 0 := by
      show (stepCfg inpPassM c).inputs 0 = _
      simp only [stepCfg]; rw [hs1]
      show InTape.move (c.inputs 0) Dir.N = _; rfl
    show (stepCfg inpPassM (run inpPassM 1 c)).inputs 0 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run inpPassM 1 c).inputs 0) Dir.N = _
    rw [e1]; rfl
  have hw2 : (run inpPassM 2 c).work.left = c.work.left := by
    have e1 : (run inpPassM 1 c).work.left = c.work.left := by
      show (stepCfg inpPassM c).work.left = _
      simp only [stepCfg]; rw [hs1]; simp [Tape.move, Tape.write]
    show (stepCfg inpPassM (run inpPassM 1 c)).work.left = _
    simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, e1]
  exact ⟨hc2, hi2, hi0, hw2⟩

/-- One `and`/`or` tag: 3 steps (bits `true,true,b2`), back to the read state. -/
theorem pass_andor (b2 : Bool) (pre suf : BinStr) (c : Config 2 inpPassM) (hc : c.state = 0)
    (hin : c.inputs 1 = ⟨pre ++ [true, true, b2] ++ suf, pre.length⟩) :
    (run inpPassM 3 c).state = (0 : Fin 9) ∧
    (run inpPassM 3 c).inputs 1 = ⟨pre ++ [true, true, b2] ++ suf, pre.length + 3⟩ ∧
    (run inpPassM 3 c).inputs 0 = c.inputs 0 ∧
    (run inpPassM 3 c).work.left = c.work.left := by
  have hb0 : (pre ++ [true, true, b2] ++ suf)[pre.length + 0]? = some true := by
    rw [read_mid pre [true, true, b2] suf 0 (by simp)]; rfl
  have hb1 : (pre ++ [true, true, b2] ++ suf)[pre.length + 1]? = some true := by
    rw [read_mid pre [true, true, b2] suf 1 (by simp)]; rfl
  have hb2x : (pre ++ [true, true, b2] ++ suf)[pre.length + 2]? = some b2 := by
    rw [read_mid pre [true, true, b2] suf 2 (by simp)]; rfl
  -- step 1
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true; rw [hin]; exact hb0
  have hs1 : passStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 9), false, Dir.N, dir1R) := by rw [hc]; simp [passStep, hr0]
  have hc1 : (run inpPassM 1 c).state = (1 : Fin 9) := by
    show (stepCfg inpPassM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run inpPassM 1 c).inputs 1
      = ⟨pre ++ [true, true, b2] ++ suf, pre.length + 1⟩ := by
    show (stepCfg inpPassM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hi0_1 : (run inpPassM 1 c).inputs 0 = c.inputs 0 := by
    show (stepCfg inpPassM c).inputs 0 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 0) Dir.N = _; rfl
  have hw1 : (run inpPassM 1 c).work.left = c.work.left := by
    show (stepCfg inpPassM c).work.left = _
    simp only [stepCfg]; rw [hs1]; simp [Tape.move, Tape.write]
  -- step 2
  have hr1 : (fun i => InTape.read ((run inpPassM 1 c).inputs i)) 1 = some true := by
    show InTape.read ((run inpPassM 1 c).inputs 1) = some true; rw [hi1]; exact hb1
  have hs2 : passStep (run inpPassM 1 c).state
        (fun i => InTape.read ((run inpPassM 1 c).inputs i)) (run inpPassM 1 c).work.cell
      = ((2 : Fin 9), false, Dir.N, dir1R) := by rw [hc1]; simp [passStep, hr1]
  have hc2 : (run inpPassM 2 c).state = (2 : Fin 9) := by
    show (stepCfg inpPassM (run inpPassM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hi2 : (run inpPassM 2 c).inputs 1
      = ⟨pre ++ [true, true, b2] ++ suf, pre.length + 2⟩ := by
    show (stepCfg inpPassM (run inpPassM 1 c)).inputs 1 = _; simp only [stepCfg]; rw [hs2]
    show InTape.move ((run inpPassM 1 c).inputs 1) Dir.R = _; rw [hi1]; rfl
  have hi0_2 : (run inpPassM 2 c).inputs 0 = c.inputs 0 := by
    show (stepCfg inpPassM (run inpPassM 1 c)).inputs 0 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run inpPassM 1 c).inputs 0) Dir.N = _
    rw [hi0_1]; rfl
  have hw2 : (run inpPassM 2 c).work.left = c.work.left := by
    show (stepCfg inpPassM (run inpPassM 1 c)).work.left = _
    simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hw1]
  -- step 3
  have hr2 : (fun i => InTape.read ((run inpPassM 2 c).inputs i)) 1 = some b2 := by
    show InTape.read ((run inpPassM 2 c).inputs 1) = some b2; rw [hi2]; exact hb2x
  have hs3 : passStep (run inpPassM 2 c).state
        (fun i => InTape.read ((run inpPassM 2 c).inputs i)) (run inpPassM 2 c).work.cell
      = ((0 : Fin 9), false, Dir.N, dir1R) := by
    rw [hc2]
    cases b2 with
    | false => simp [passStep, hr2]
    | true => simp [passStep, hr2]
  have hc3 : (run inpPassM 3 c).state = (0 : Fin 9) := by
    show (stepCfg inpPassM (run inpPassM 2 c)).state = _; simp only [stepCfg]; rw [hs3]
  have hi3 : (run inpPassM 3 c).inputs 1
      = ⟨pre ++ [true, true, b2] ++ suf, pre.length + 3⟩ := by
    show (stepCfg inpPassM (run inpPassM 2 c)).inputs 1 = _; simp only [stepCfg]; rw [hs3]
    show InTape.move ((run inpPassM 2 c).inputs 1) Dir.R = _; rw [hi2]; rfl
  have hi0_3 : (run inpPassM 3 c).inputs 0 = c.inputs 0 := by
    show (stepCfg inpPassM (run inpPassM 2 c)).inputs 0 = _
    simp only [stepCfg]; rw [hs3]
    show InTape.move ((run inpPassM 2 c).inputs 0) Dir.N = _
    rw [hi0_2]; rfl
  have hw3 : (run inpPassM 3 c).work.left = c.work.left := by
    show (stepCfg inpPassM (run inpPassM 2 c)).work.left = _
    simp only [stepCfg]; rw [hs3]; simp [Tape.move, Tape.write, hw2]
  exact ⟨hc3, hi3, hi0_3, hw3⟩

/-! ## Comparator phases inside the pass -/

/-- Lockstep invariant with the unary advance count (state `3`). -/
def PassInv (i n : Nat) (pre suf r0 : BinStr) (t : Nat) (c : Config 2 inpPassM) : Prop :=
  c.state = (3 : Fin 9) ∧
    c.inputs 0 = ⟨encNat n ++ r0, t⟩ ∧
    c.inputs 1 = ⟨pre ++ encNat i ++ suf, pre.length + t⟩ ∧
    c.work.left = List.replicate t true

theorem PassInv_step (i n : Nat) (pre suf r0 : BinStr) (t : Nat) (c : Config 2 inpPassM)
    (ht : t < Nat.min i n) (h : PassInv i n pre suf r0 t c) :
    PassInv i n pre suf r0 (t + 1) (stepCfg inpPassM c) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := h
  have htn : t < n := Nat.lt_of_lt_of_le ht (Nat.min_le_right _ _)
  have hti : t < i := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have h0read : (encNat n ++ r0)[t]? = some true := encNat_append_true n t r0 htn
  have h1read : (pre ++ encNat i ++ suf)[pre.length + t]? = some true := by
    rw [idx_read pre suf i t (by omega)]
    exact encNat_getElem?_lt i t hti
  have hr0 : (fun j : Fin 2 => InTape.read (c.inputs j)) 0 = some true := by
    show InTape.read (c.inputs 0) = some true; rw [hi0]; exact h0read
  have hr1 : (fun j : Fin 2 => InTape.read (c.inputs j)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true; rw [hi1]; exact h1read
  have hs : passStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
      = ((3 : Fin 9), true, Dir.R, fun _ => Dir.R) := by rw [hst]; simp [passStep, hr0, hr1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (stepCfg inpPassM c).state = (3 : Fin 9)
    simp only [stepCfg]; rw [hs]
  · show (stepCfg inpPassM c).inputs 0 = ⟨encNat n ++ r0, t + 1⟩
    simp only [stepCfg]; rw [hs]
    show InTape.move (c.inputs 0) Dir.R = _
    rw [hi0]; rfl
  · show (stepCfg inpPassM c).inputs 1 = ⟨pre ++ encNat i ++ suf, pre.length + (t + 1)⟩
    simp only [stepCfg]; rw [hs]
    show InTape.move (c.inputs 1) Dir.R = _
    rw [hi1]
    show ({ data := pre ++ encNat i ++ suf, pos := pre.length + t } : InTape).move Dir.R = _
    simp only [InTape.move, InTape.moveR]
    congr 1
  · show (stepCfg inpPassM c).work.left = List.replicate (t + 1) true
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw, List.replicate_succ]

theorem PassInv_run (i n : Nat) (pre suf r0 : BinStr) (c : Config 2 inpPassM)
    (h : PassInv i n pre suf r0 0 c) :
    ∀ t, t ≤ Nat.min i n → PassInv i n pre suf r0 t (run inpPassM t c) := by
  intro t
  induction t with
  | zero => intro _; exact h
  | succ t ih =>
      intro ht
      show PassInv i n pre suf r0 (t + 1) (stepCfg inpPassM (run inpPassM t c))
      exact PassInv_step i n pre suf r0 t _ (by omega) (ih (by omega))

/-- **Accept reset inside the pass.**  From the probe state `4` with `r` emitted
`true`s and tape 0 at position `r`, `3r + 2` steps return to the read state `0`
with the work tape blank again and tape 1 untouched; tape 0's data is unchanged
and its head is back at `0`. -/
theorem passResetA_run (r : Nat) (c : Config 2 inpPassM) (hc : c.state = (4 : Fin 9))
    (hw : c.work.left = List.replicate r true) (hpos : (c.inputs 0).pos = r) :
    (run inpPassM (3 * r + 2) c).state = (0 : Fin 9) ∧
    (run inpPassM (3 * r + 2) c).inputs 0 = ⟨(c.inputs 0).data, 0⟩ ∧
    (run inpPassM (3 * r + 2) c).inputs 1 = c.inputs 1 ∧
    (run inpPassM (3 * r + 2) c).work.left = [] := by
  induction r generalizing c with
  | zero =>
      have hs1 : passStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
          = ((5 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hc]; rfl
      have hc1 : (run inpPassM 1 c).state = (5 : Fin 9) := by
        show (stepCfg inpPassM c).state = _; simp only [stepCfg]; rw [hs1]
      have hw1 : (run inpPassM 1 c).work.left = [] := by
        show (stepCfg inpPassM c).work.left = _
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw]; rfl
      have hcell1 : (run inpPassM 1 c).work.cell = false := by
        show (stepCfg inpPassM c).work.cell = false
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw]; rfl
      have hs2 : passStep (run inpPassM 1 c).state
            (fun j => InTape.read ((run inpPassM 1 c).inputs j)) (run inpPassM 1 c).work.cell
          = ((0 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
      have hc2 : (run inpPassM 2 c).state = (0 : Fin 9) := by
        show (stepCfg inpPassM (run inpPassM 1 c)).state = _
        simp only [stepCfg]; rw [hs2]
      have hi1_1 : (run inpPassM 1 c).inputs 0 = c.inputs 0 := by
        show (stepCfg inpPassM c).inputs 0 = _
        simp only [stepCfg]; rw [hs1]
        show InTape.move (c.inputs 0) Dir.N = _; rfl
      have hi0_2 : (run inpPassM 2 c).inputs 0 = ⟨(c.inputs 0).data, 0⟩ := by
        show (stepCfg inpPassM (run inpPassM 1 c)).inputs 0 = ⟨(c.inputs 0).data, 0⟩
        simp only [stepCfg]; rw [hs2]
        show InTape.move ((run inpPassM 1 c).inputs 0) Dir.N = _
        rw [hi1_1]
        show InTape.move (c.inputs 0) Dir.N = ⟨(c.inputs 0).data, 0⟩
        rw [show InTape.move (c.inputs 0) Dir.N = c.inputs 0 from rfl]
        exact inTape_eq_mk_zero _ hpos
      have hI1_1 : (run inpPassM 1 c).inputs 1 = c.inputs 1 := by
        show (stepCfg inpPassM c).inputs 1 = _
        simp only [stepCfg]; rw [hs1]
        show InTape.move (c.inputs 1) Dir.N = _; rfl
      have hI1_2 : (run inpPassM 2 c).inputs 1 = c.inputs 1 := by
        show (stepCfg inpPassM (run inpPassM 1 c)).inputs 1 = _
        simp only [stepCfg]; rw [hs2]
        show InTape.move ((run inpPassM 1 c).inputs 1) Dir.N = _
        rw [hI1_1]; rfl
      have hw2 : (run inpPassM 2 c).work.left = [] := by
        show (stepCfg inpPassM (run inpPassM 1 c)).work.left = _
        simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hw1]
      show (run inpPassM (3 * 0 + 2) c).state = (0 : Fin 9) ∧ _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · show (run inpPassM 2 c).state = (0 : Fin 9); exact hc2
      · show (run inpPassM 2 c).inputs 0 = ⟨(c.inputs 0).data, 0⟩; exact hi0_2
      · show (run inpPassM 2 c).inputs 1 = c.inputs 1; exact hI1_2
      · show (run inpPassM 2 c).work.left = []; exact hw2
  | succ r ih =>
      -- step 1: probe (move work left)
      have hs1 : passStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
          = ((5 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hc]; rfl
      have hc1 : (run inpPassM 1 c).state = (5 : Fin 9) := by
        show (stepCfg inpPassM c).state = _; simp only [stepCfg]; rw [hs1]
      have hw1 : (run inpPassM 1 c).work.left = List.replicate r true := by
        show (stepCfg inpPassM c).work.left = _
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw, replicate_true_tail]; rfl
      have hcell1 : (run inpPassM 1 c).work.cell = true := by
        show (stepCfg inpPassM c).work.cell = true
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw, replicate_true_headD]
        simp [show 0 < r + 1 by omega]
      -- step 2: sees true, go to move tape 0
      have hs2 : passStep (run inpPassM 1 c).state
            (fun j => InTape.read ((run inpPassM 1 c).inputs j)) (run inpPassM 1 c).work.cell
          = ((6 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
      have hc2 : (run inpPassM 2 c).state = (6 : Fin 9) := by
        show (stepCfg inpPassM (run inpPassM 1 c)).state = _
        simp only [stepCfg]; rw [hs2]
      have hw2 : (run inpPassM 2 c).work.left = List.replicate r true := by
        show (stepCfg inpPassM (run inpPassM 1 c)).work.left = _
        simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hw1]
      -- step 3: move tape 0 left
      have hs3 : passStep (run inpPassM 2 c).state
            (fun j => InTape.read ((run inpPassM 2 c).inputs j)) (run inpPassM 2 c).work.cell
          = ((4 : Fin 9), false, Dir.N, dir0L) := by rw [hc2]; rfl
      have hc3 : (run inpPassM 3 c).state = (4 : Fin 9) := by
        show (stepCfg inpPassM (run inpPassM 2 c)).state = _
        simp only [stepCfg]; rw [hs3]
      have hw3 : (run inpPassM 3 c).work.left = List.replicate r true := by
        show (stepCfg inpPassM (run inpPassM 2 c)).work.left = _
        simp only [stepCfg]; rw [hs3]; simp [Tape.move, Tape.write, hw2]
      have hpos3 : ((run inpPassM 3 c).inputs 0).pos = r := by
        show ((stepCfg inpPassM (run inpPassM 2 c)).inputs 0).pos = r
        simp only [stepCfg]; rw [hs3]
        show (InTape.move ((run inpPassM 2 c).inputs 0) Dir.L).pos = r
        simp only [InTape.move, InTape.moveL]
        have h2 : ((run inpPassM 2 c).inputs 0).pos = r + 1 := by
          show ((stepCfg inpPassM (run inpPassM 1 c)).inputs 0).pos = r + 1
          simp only [stepCfg]; rw [hs2]
          show ((run inpPassM 1 c).inputs 0).pos = r + 1
          have h1 : ((run inpPassM 1 c).inputs 0).pos = r + 1 := by
            show ((stepCfg inpPassM c).inputs 0).pos = r + 1
            simp only [stepCfg]; rw [hs1]
            show (InTape.move (c.inputs 0) Dir.N).pos = r + 1
            show (c.inputs 0).pos = r + 1
            exact hpos
          exact h1
        rw [h2]; omega
      -- tape 1 and tape 0 data are untouched through the three steps
      have hI1_1 : (run inpPassM 1 c).inputs 1 = c.inputs 1 := by
        show (stepCfg inpPassM c).inputs 1 = _
        simp only [stepCfg]; rw [hs1]
        show InTape.move (c.inputs 1) Dir.N = _; rfl
      have hI1_2 : (run inpPassM 2 c).inputs 1 = c.inputs 1 := by
        show (stepCfg inpPassM (run inpPassM 1 c)).inputs 1 = _
        simp only [stepCfg]; rw [hs2]
        show InTape.move ((run inpPassM 1 c).inputs 1) Dir.N = _
        rw [hI1_1]; rfl
      have hI1_3 : (run inpPassM 3 c).inputs 1 = c.inputs 1 := by
        show (stepCfg inpPassM (run inpPassM 2 c)).inputs 1 = _
        simp only [stepCfg]; rw [hs3]
        show InTape.move ((run inpPassM 2 c).inputs 1) Dir.N = _
        rw [hI1_2]; rfl
      have hI0_1 : (run inpPassM 1 c).inputs 0 = c.inputs 0 := by
        show (stepCfg inpPassM c).inputs 0 = _
        simp only [stepCfg]; rw [hs1]
        show InTape.move (c.inputs 0) Dir.N = _; rfl
      have hI0_2 : (run inpPassM 2 c).inputs 0 = c.inputs 0 := by
        show (stepCfg inpPassM (run inpPassM 1 c)).inputs 0 = _
        simp only [stepCfg]; rw [hs2]
        show InTape.move ((run inpPassM 1 c).inputs 0) Dir.N = _
        rw [hI0_1]; rfl
      have hI0_3 : ((run inpPassM 3 c).inputs 0).data = (c.inputs 0).data := by
        show ((stepCfg inpPassM (run inpPassM 2 c)).inputs 0).data = (c.inputs 0).data
        simp only [stepCfg]; rw [hs3]
        show (InTape.move ((run inpPassM 2 c).inputs 0) Dir.L).data = (c.inputs 0).data
        show ((run inpPassM 2 c).inputs 0).data = (c.inputs 0).data
        rw [hI0_2]
      have hIH := ih (run inpPassM 3 c) hc3 hw3 hpos3
      show (run inpPassM (3 * (r + 1) + 2) c).state = (0 : Fin 9) ∧ _ ∧ _ ∧ _
      rw [show 3 * (r + 1) + 2 = 3 + (3 * r + 2) by omega, run_add]
      -- final: state, tape-0 data with pos 0, tape 1, work
      refine ⟨hIH.1, ?_, ?_, hIH.2.2.2⟩
      · rw [hIH.2.1, hI0_3]
      · rw [hIH.2.2.1, hI1_3]

/-- Entering the comparator on an `inp` token: 1 step from the read state to the
lockstep state with the index starting at `pre.length + 1`. -/
theorem pass_enter_inp (i n : Nat) (pre suf r0 : BinStr) (c : Config 2 inpPassM)
    (hc : c.state = 0)
    (_h0 : c.inputs 0 = ⟨encNat n ++ r0, 0⟩)
    (h1 : c.inputs 1 = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length⟩)
    (hw : c.work.left = []) :
    (run inpPassM 1 c).state = (3 : Fin 9) ∧
    (run inpPassM 1 c).inputs 0 = c.inputs 0 ∧
    (run inpPassM 1 c).inputs 1
      = ⟨(pre ++ [false]) ++ encNat i ++ suf, (pre ++ [false]).length⟩ ∧
    (run inpPassM 1 c).work.left = [] := by
  have hb0 : (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 0]? = some false := by
    rw [read_mid pre (tokBits (UCTok.inp i)) suf 0 (by simp [tokBits])]
    rfl
  have hr0 : (fun j : Fin 2 => InTape.read (c.inputs j)) 1 = some false := by
    show InTape.read (c.inputs 1) = some false; rw [h1]; exact hb0
  have hs : passStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
      = ((3 : Fin 9), false, Dir.N, dir1R) := by rw [hc]; simp [passStep, hr0]
  have hc1 : (run inpPassM 1 c).state = (3 : Fin 9) := by
    show (stepCfg inpPassM c).state = _; simp only [stepCfg]; rw [hs]
  have hi0 : (run inpPassM 1 c).inputs 0 = c.inputs 0 := by
    show (stepCfg inpPassM c).inputs 0 = _
    simp only [stepCfg]; rw [hs]
    show InTape.move (c.inputs 0) Dir.N = _; rfl
  have hi1 : (run inpPassM 1 c).inputs 1
      = ⟨(pre ++ [false]) ++ encNat i ++ suf, (pre ++ [false]).length⟩ := by
    show (stepCfg inpPassM c).inputs 1 = _
    simp only [stepCfg]; rw [hs]
    show InTape.move (c.inputs 1) Dir.R = _
    rw [h1]
    show ({ data := pre ++ tokBits (UCTok.inp i) ++ suf, pos := pre.length } : InTape).move Dir.R
      = ⟨(pre ++ [false]) ++ encNat i ++ suf, (pre ++ [false]).length⟩
    simp only [InTape.move, InTape.moveR]
    have hd : pre ++ tokBits (UCTok.inp i) ++ suf = (pre ++ [false]) ++ encNat i ++ suf := by
      simp [tokBits, List.append_assoc]
    have hp : pre.length + 1 = (pre ++ [false]).length := by simp
    rw [hd, hp]
  have hw1 : (run inpPassM 1 c).work.left = [] := by
    show (stepCfg inpPassM c).work.left = _
    simp only [stepCfg]; rw [hs]; simp [Tape.move, Tape.write, hw]
  exact ⟨hc1, hi0, hi1, hw1⟩

/-- A successful `inp i` token (`i < n`): 1 tag step, `i` lockstep steps, 1
verdict step, and `3i + 2` reset steps — `4i + 4` in all — returning to the read
state with tape 0 back at `0` and tape 1 just past the token. -/
theorem pass_inp_ok (i n : Nat) (hlt : i < n) (pre suf r0 : BinStr) (c : Config 2 inpPassM)
    (hc : c.state = 0)
    (h0 : c.inputs 0 = ⟨encNat n ++ r0, 0⟩)
    (h1 : c.inputs 1 = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length⟩)
    (hw : c.work.left = []) :
    (run inpPassM (4 * i + 4) c).state = (0 : Fin 9) ∧
    (run inpPassM (4 * i + 4) c).inputs 0 = c.inputs 0 ∧
    (run inpPassM (4 * i + 4) c).inputs 1
      = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + (i + 2)⟩ ∧
    (run inpPassM (4 * i + 4) c).work.left = [] := by
  have he := pass_enter_inp i n pre suf r0 c hc h0 h1 hw
  obtain ⟨hc1, hi0_1, hi1_1, hw1⟩ := he
  -- lockstep invariant from c1 with pre' = pre ++ [false]
  have hinv0 : PassInv i n (pre ++ [false]) suf r0 0 (run inpPassM 1 c) :=
    ⟨hc1, by rw [hi0_1]; exact h0, by rw [hi1_1]; rfl, by rw [hw1]; rfl⟩
  have hmin : Nat.min i n = i := Nat.min_eq_left (Nat.le_of_lt hlt)
  have hinv := PassInv_run i n (pre ++ [false]) suf r0 (run inpPassM 1 c) hinv0 i
    (by omega)
  obtain ⟨hstm, hi0m, hi1m, hwm⟩ := hinv
  -- verdict step at t = i: tape 0 true, tape 1 false
  have h0read : (encNat n ++ r0)[i]? = some true := encNat_append_true n i r0 hlt
  have h1read : ((pre ++ [false]) ++ encNat i ++ suf)[(pre ++ [false]).length + i]?
      = some false := by
    rw [idx_read (pre ++ [false]) suf i i (by omega)]
    exact encNat_self i
  have hr0 : (fun j : Fin 2 => InTape.read ((run inpPassM i (run inpPassM 1 c)).inputs j)) 0
      = some true := by
    show InTape.read ((run inpPassM i (run inpPassM 1 c)).inputs 0) = some true
    rw [hi0m]; exact h0read
  have hr1 : (fun j : Fin 2 => InTape.read ((run inpPassM i (run inpPassM 1 c)).inputs j)) 1
      = some false := by
    show InTape.read ((run inpPassM i (run inpPassM 1 c)).inputs 1) = some false
    rw [hi1m]; exact h1read
  have hs : passStep (run inpPassM i (run inpPassM 1 c)).state
        (fun j => InTape.read ((run inpPassM i (run inpPassM 1 c)).inputs j))
        (run inpPassM i (run inpPassM 1 c)).work.cell
      = ((4 : Fin 9), false, Dir.N, dir1R) := by rw [hstm]; simp [passStep, hr0, hr1]
  have hcA : (stepCfg inpPassM (run inpPassM i (run inpPassM 1 c))).state = (4 : Fin 9) := by
    simp only [stepCfg]; rw [hs]
  have hwA : (stepCfg inpPassM (run inpPassM i (run inpPassM 1 c))).work.left
      = List.replicate i true := by
    simp only [stepCfg]; rw [hs]; simp [Tape.move, Tape.write, hwm]
  have hi0A : (stepCfg inpPassM (run inpPassM i (run inpPassM 1 c))).inputs 0
      = ⟨encNat n ++ r0, i⟩ := by
    show (stepCfg inpPassM (run inpPassM i (run inpPassM 1 c))).inputs 0 = _
    simp only [stepCfg]; rw [hs]
    show InTape.move ((run inpPassM i (run inpPassM 1 c)).inputs 0) Dir.N = _
    rw [hi0m]; rfl
  have hposA : ((stepCfg inpPassM (run inpPassM i (run inpPassM 1 c))).inputs 0).pos = i := by
    rw [hi0A]
  have hi1A : (stepCfg inpPassM (run inpPassM i (run inpPassM 1 c))).inputs 1
      = ⟨(pre ++ [false]) ++ encNat i ++ suf, (pre ++ [false]).length + i + 1⟩ := by
    show (stepCfg inpPassM (run inpPassM i (run inpPassM 1 c))).inputs 1 = _
    simp only [stepCfg]; rw [hs]
    show InTape.move ((run inpPassM i (run inpPassM 1 c)).inputs 1) Dir.R = _
    rw [hi1m]
    show ({ data := (pre ++ [false]) ++ encNat i ++ suf,
            pos := (pre ++ [false]).length + i } : InTape).move Dir.R = _
    simp only [InTape.move, InTape.moveR]
  have hreset := passResetA_run i (stepCfg inpPassM (run inpPassM i (run inpPassM 1 c)))
    hcA hwA hposA
  obtain ⟨hstR, hi0R, hi1R, hwR⟩ := hreset
  -- assemble the time
  have htime : 4 * i + 4 = 1 + (i + (1 + (3 * i + 2))) := by omega
  have hrunEq : run inpPassM (4 * i + 4) c
      = run inpPassM (3 * i + 2) (stepCfg inpPassM (run inpPassM i (run inpPassM 1 c))) := by
    rw [htime, run_add, run_add, run_add]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrunEq]; exact hstR
  · rw [hrunEq, hi0R]
    have hdata : ((stepCfg inpPassM (run inpPassM i (run inpPassM 1 c))).inputs 0).data
        = encNat n ++ r0 := by rw [hi0A]
    rw [hdata]
    rw [h0]
  · rw [hrunEq, hi1R, hi1A]
    simp [List.length_append, tokBits] <;> omega
  · rw [hrunEq]; exact hwR

/-- A failing `inp i` token (`¬ i < n`): 1 tag step, `n` lockstep steps and 1
rejecting verdict step — `min i n + 2` steps — halting in the reject state. -/
theorem pass_inp_fail (i n : Nat) (hn : ¬ i < n) (pre suf r0 : BinStr) (c : Config 2 inpPassM)
    (hc : c.state = 0)
    (h0 : c.inputs 0 = ⟨encNat n ++ r0, 0⟩)
    (h1 : c.inputs 1 = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length⟩)
    (hw : c.work.left = []) :
    inpPassM.isHalt (run inpPassM (Nat.min i n + 2) c).state = true ∧
    inpPassM.accept (run inpPassM (Nat.min i n + 2) c).state = false := by
  have he := pass_enter_inp i n pre suf r0 c hc h0 h1 hw
  obtain ⟨hc1, hi0_1, hi1_1, hw1⟩ := he
  have hinv0 : PassInv i n (pre ++ [false]) suf r0 0 (run inpPassM 1 c) :=
    ⟨hc1, by rw [hi0_1]; exact h0, by rw [hi1_1]; rfl, by rw [hw1]; rfl⟩
  have hinv := PassInv_run i n (pre ++ [false]) suf r0 (run inpPassM 1 c) hinv0
    (Nat.min i n) (Nat.le_refl _)
  obtain ⟨hstm, hi0m, hi1m, hwm⟩ := hinv
  have hmin : Nat.min i n = n := Nat.min_eq_right (by omega)
  have h0read : (encNat n ++ r0)[n]? = some false := encNat_getElem?_self n r0
  have hr0 : (fun j : Fin 2 => InTape.read
      ((run inpPassM (Nat.min i n) (run inpPassM 1 c)).inputs j)) 0 = some false := by
    show InTape.read ((run inpPassM (Nat.min i n) (run inpPassM 1 c)).inputs 0) = some false
    rw [hi0m]
    show (encNat n ++ r0)[Nat.min i n]? = some false
    rw [hmin]; exact h0read
  have hs : passStep (run inpPassM (Nat.min i n) (run inpPassM 1 c)).state
        (fun j => InTape.read ((run inpPassM (Nat.min i n) (run inpPassM 1 c)).inputs j))
        (run inpPassM (Nat.min i n) (run inpPassM 1 c)).work.cell
      = ((8 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hstm]; simp [passStep, hr0]
  have hcR : (stepCfg inpPassM (run inpPassM (Nat.min i n) (run inpPassM 1 c))).state
      = (8 : Fin 9) := by
    simp only [stepCfg]; rw [hs]
  have htime : Nat.min i n + 2 = 1 + (Nat.min i n + 1) := by omega
  have hrunEq : run inpPassM (Nat.min i n + 2) c
      = stepCfg inpPassM (run inpPassM (Nat.min i n) (run inpPassM 1 c)) := by
    rw [htime, run_add, run_add]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hrunEq, hcR]; decide
  · rw [hrunEq, hcR]; decide

/-! ## The iteration over the token list -/

/-- Per-token step count of the pass. -/
def passSteps (n : Nat) : UCTok → Nat
  | .inp i => 4 * Nat.min i n + 4
  | .not   => 2
  | .and   => 3
  | .or    => 3

/-- Total step count of the pass over a token list. -/
def passSum (n : Nat) (l : List UCTok) : Nat := (l.map (passSteps n)).sum

theorem passSum_cons (n : Nat) (t : UCTok) (ts : List UCTok) :
    passSum n (t :: ts) = passSteps n t + passSum n ts := by
  simp [passSum]

/-- **The pass verdict.**  From the read state with tape 1 holding `rest` after
`pre`, tape 0 holding `encNat n` at position 0, and a blank work tape, after
`passSum n rest + 1` steps the pass accepts iff every input index in `rest` is
below `n`. -/
theorem inpPass_verdict_gen (n : Nat) (rest : List UCTok) :
    ∀ (pre r0 : BinStr) (c : Config 2 inpPassM),
      c.state = 0 →
      c.inputs 0 = ⟨encNat n ++ r0, 0⟩ →
      c.inputs 1 = ⟨pre ++ encToks rest, pre.length⟩ →
      c.work.left = [] →
      inpPassM.accept (run inpPassM (passSum n rest + 1) c).state
        = allInpOK n rest := by
  induction rest with
  | nil =>
      intro pre r0 c hc h0 hin hw
      have h0none : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = none := by
        show InTape.read (c.inputs 1) = none
        rw [hin]
        rw [show encToks ([] : List UCTok) = [] from rfl, List.append_nil]
        exact List.getElem?_eq_none (by simp)
      have he := pass_end c hc h0none
      show inpPassM.accept (run inpPassM (passSum n [] + 1) c).state = allInpOK n []
      show inpPassM.accept (run inpPassM 1 c).state = allInpOK n []
      rw [he.2]
      rfl
  | cons t ts ih =>
      intro pre r0 c hc h0 hin hw
      have hin' : c.inputs 1 = ⟨pre ++ tokBits t ++ encToks ts, pre.length⟩ := by
        rw [hin]; simp [encToks, List.append_assoc]
      cases t with
      | inp i =>
          by_cases hlt : i < n
          · -- success
            have hp := pass_inp_ok i n hlt pre (encToks ts) r0 c hc h0 hin' hw
            obtain ⟨hc', hi0', hi1', hw'⟩ := hp
            have h0'' : (run inpPassM (4 * i + 4) c).inputs 0 = ⟨encNat n ++ r0, 0⟩ := by
              rw [hi0']; exact h0
            have hi1'' : (run inpPassM (4 * i + 4) c).inputs 1
                = ⟨(pre ++ tokBits (UCTok.inp i)) ++ encToks ts,
                    (pre ++ tokBits (UCTok.inp i)).length⟩ := by
              rw [hi1']
              congr 1
              simp [List.length_append, tokBits, encNat] <;> omega
            have hIH := ih (pre ++ tokBits (UCTok.inp i)) r0 (run inpPassM (4 * i + 4) c)
              hc' h0'' hi1'' hw'
            have htime : passSum n (UCTok.inp i :: ts) + 1 = (4 * i + 4) + (passSum n ts + 1) := by
              rw [passSum_cons]
              have hmin_i : Nat.min i n = i := Nat.min_eq_left (Nat.le_of_lt hlt)
              have hs : passSteps n (UCTok.inp i) = 4 * i + 4 := by
                show 4 * Nat.min i n + 4 = 4 * i + 4
                omega
              rw [hs]; omega
            rw [htime, run_add, hIH]
            have htrue : decide (i < n) = true := by simp [hlt]
            simp [allInpOK, tokInpOK, htrue]
          · -- failure
            have hf := pass_inp_fail i n (by omega) pre (encToks ts) r0 c hc h0 hin' hw
            have hhalt : inpPassM.isHalt (run inpPassM (Nat.min i n + 2) c).state = true := hf.1
            have hacc : inpPassM.accept (run inpPassM (Nat.min i n + 2) c).state = false := hf.2
            have hle : Nat.min i n + 2 ≤ passSum n (UCTok.inp i :: ts) + 1 := by
              have h1 : Nat.min i n ≤ i := Nat.min_le_left _ _
              rw [passSum_cons]
              have hs : passSteps n (UCTok.inp i) = 4 * Nat.min i n + 4 := rfl
              rw [hs]
              omega
            rw [show passSum n (UCTok.inp i :: ts) + 1
                  = (Nat.min i n + 2) + (passSum n (UCTok.inp i :: ts) + 1 - (Nat.min i n + 2))
                  by omega]
            rw [Absorbing.accept_stable inpPassM_absorbing c (Nat.min i n + 2) hhalt
              (passSum n (UCTok.inp i :: ts) + 1 - (Nat.min i n + 2))]
            rw [hacc]
            have hfalse : decide (i < n) = false := by simp [hlt]
            simp [allInpOK, tokInpOK, hfalse]
      | not =>
          have hp := pass_not pre (encToks ts) c hc hin'
          obtain ⟨hc', hi1', hi0', hw'⟩ := hp
          have h0'' : (run inpPassM 2 c).inputs 0 = ⟨encNat n ++ r0, 0⟩ := by rw [hi0']; exact h0
          have hi1'' : (run inpPassM 2 c).inputs 1
              = ⟨(pre ++ tokBits UCTok.not) ++ encToks ts, (pre ++ tokBits UCTok.not).length⟩ := by
            rw [hi1']
            congr 1
            simp [List.length_append, tokBits] <;> omega
          have hw'' : (run inpPassM 2 c).work.left = [] := by rw [hw', hw]
          have hIH := ih (pre ++ tokBits UCTok.not) r0 (run inpPassM 2 c) hc' h0'' hi1'' hw''
          have htime : passSum n (UCTok.not :: ts) + 1 = 2 + (passSum n ts + 1) := by
            rw [passSum_cons]; simp [passSteps]; omega
          rw [htime, run_add, hIH]
          simp [allInpOK, tokInpOK]
      | and =>
          have hp := pass_andor false pre (encToks ts) c hc hin'
          obtain ⟨hc', hi1', hi0', hw'⟩ := hp
          have h0'' : (run inpPassM 3 c).inputs 0 = ⟨encNat n ++ r0, 0⟩ := by rw [hi0']; exact h0
          have hi1'' : (run inpPassM 3 c).inputs 1
              = ⟨(pre ++ tokBits UCTok.and) ++ encToks ts, (pre ++ tokBits UCTok.and).length⟩ := by
            rw [hi1']
            congr 1
            simp [List.length_append, tokBits] <;> omega
          have hw'' : (run inpPassM 3 c).work.left = [] := by rw [hw', hw]
          have hIH := ih (pre ++ tokBits UCTok.and) r0 (run inpPassM 3 c) hc' h0'' hi1'' hw''
          have htime : passSum n (UCTok.and :: ts) + 1 = 3 + (passSum n ts + 1) := by
            rw [passSum_cons]; simp [passSteps]; omega
          rw [htime, run_add, hIH]
          simp [allInpOK, tokInpOK]
      | or =>
          have hp := pass_andor true pre (encToks ts) c hc hin'
          obtain ⟨hc', hi1', hi0', hw'⟩ := hp
          have h0'' : (run inpPassM 3 c).inputs 0 = ⟨encNat n ++ r0, 0⟩ := by rw [hi0']; exact h0
          have hi1'' : (run inpPassM 3 c).inputs 1
              = ⟨(pre ++ tokBits UCTok.or) ++ encToks ts, (pre ++ tokBits UCTok.or).length⟩ := by
            rw [hi1']
            congr 1
            simp [List.length_append, tokBits] <;> omega
          have hw'' : (run inpPassM 3 c).work.left = [] := by rw [hw', hw]
          have hIH := ih (pre ++ tokBits UCTok.or) r0 (run inpPassM 3 c) hc' h0'' hi1'' hw''
          have htime : passSum n (UCTok.or :: ts) + 1 = 3 + (passSum n ts + 1) := by
            rw [passSum_cons]; simp [passSteps]; omega
          rw [htime, run_add, hIH]
          simp [allInpOK, tokInpOK]

/-- **The pass on its start configuration.**  Starting from `startCfg inpPassM`
on `⟨encNat n ++ r0, 0⟩` and `⟨encToks ts, 0⟩` (blank work tape), the pass
accepts after `passSum n ts + 1` steps iff `allInpOK n ts`. -/
theorem inpPass_start (n : Nat) (ts : List UCTok) (r0 : BinStr) :
    inpPassM.accept
        (run inpPassM (passSum n ts + 1)
          (startCfg inpPassM
            (fun i : Fin 2 => if i = 0 then encNat n ++ r0 else encToks ts))).state
      = allInpOK n ts := by
  have hst : (startCfg inpPassM
      (fun i : Fin 2 => if i = 0 then encNat n ++ r0 else encToks ts)).state
      = (0 : Fin 9) := rfl
  have h0 : (startCfg inpPassM
      (fun i : Fin 2 => if i = 0 then encNat n ++ r0 else encToks ts)).inputs 0
      = ⟨encNat n ++ r0, 0⟩ := rfl
  have h1 : (startCfg inpPassM
      (fun i : Fin 2 => if i = 0 then encNat n ++ r0 else encToks ts)).inputs 1
      = ⟨[] ++ encToks ts, ([] : BinStr).length⟩ := rfl
  have hw : (startCfg inpPassM
      (fun i : Fin 2 => if i = 0 then encNat n ++ r0 else encToks ts)).work.left
      = [] := rfl
  exact inpPass_verdict_gen n ts [] r0 _ hst h0 h1 hw

/-! ### Axiom footprints -/

#print axioms inpPassM_absorbing
#print axioms pass_inp_ok
#print axioms pass_inp_fail
#print axioms inpPass_verdict_gen
#print axioms inpPass_start

end PVNP
