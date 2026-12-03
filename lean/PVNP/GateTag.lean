/-
The tag-reading scan: `scanTagM`.

This file continues `PVNP/GateScan.lean`.  Instead of staging masks, the scan
reads the tag bits of `encToks ts` directly from tape `1` (read-only) and keeps
the slot counter as a run of `true`s strictly left of the work head (`p` `true`s
= `p` unfilled slots).  Push = write `true`, move right; pop = move left (the
cell exposed is the stack top; if the stack was empty the exposed cell is
`false` and the machine rejects).

Token tags (`tokBits`): `inp i = false :: encNat i`,
`not = [true,false]`, `and = [true,true,false]`, `or = [true,true,true]`.
The machine reads the tag, consumes an input index for `inp`, applies
`p ↦ p - 1 + tokArity t`, and returns to the read state.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateScan`.
-/
import PVNP.GateScan
import PVNP.GateDecode

namespace PVNP

set_option maxHeartbeats 2000000

@[simp] theorem fin17_val_0 : ((0 : Fin 17)).val = 0 := rfl
@[simp] theorem fin17_val_1 : ((1 : Fin 17)).val = 1 := rfl
@[simp] theorem fin17_val_2 : ((2 : Fin 17)).val = 2 := rfl
@[simp] theorem fin17_val_3 : ((3 : Fin 17)).val = 3 := rfl
@[simp] theorem fin17_val_4 : ((4 : Fin 17)).val = 4 := rfl
@[simp] theorem fin17_val_5 : ((5 : Fin 17)).val = 5 := rfl
@[simp] theorem fin17_val_6 : ((6 : Fin 17)).val = 6 := rfl
@[simp] theorem fin17_val_7 : ((7 : Fin 17)).val = 7 := rfl
@[simp] theorem fin17_val_8 : ((8 : Fin 17)).val = 8 := rfl
@[simp] theorem fin17_val_9 : ((9 : Fin 17)).val = 9 := rfl
@[simp] theorem fin17_val_10 : ((10 : Fin 17)).val = 10 := rfl
@[simp] theorem fin17_val_11 : ((11 : Fin 17)).val = 11 := rfl
@[simp] theorem fin17_val_12 : ((12 : Fin 17)).val = 12 := rfl
@[simp] theorem fin17_val_13 : ((13 : Fin 17)).val = 13 := rfl
@[simp] theorem fin17_val_14 : ((14 : Fin 17)).val = 14 := rfl
@[simp] theorem fin17_val_15 : ((15 : Fin 17)).val = 15 := rfl
@[simp] theorem fin17_val_16 : ((16 : Fin 17)).val = 16 := rfl

open Tseitin

/-! ## Reading from the middle of a string -/

/-- The direction vector that moves input `1` right and leaves input `0` fixed. -/
def dir1R : Fin 2 → Dir := fun j => if j = 1 then Dir.R else Dir.N

@[simp] theorem dir1R_zero : dir1R 0 = Dir.N := by
  show (if (0 : Fin 2) = 1 then Dir.R else Dir.N) = Dir.N
  rw [if_neg (by decide)]

@[simp] theorem dir1R_one : dir1R 1 = Dir.R := rfl

/-- Reading inside the middle block `X` of `pre ++ X ++ suf`, at offset `j < |X|`. -/
theorem read_mid (pre X suf : BinStr) (j : Nat) (hj : j < X.length) :
    (pre ++ X ++ suf)[pre.length + j]? = X[j]? := by
  rw [List.append_assoc]
  rw [show pre.length + j = pre.length + j from rfl]
  rw [List.getElem?_append_right (by omega)]
  rw [show pre.length + j - pre.length = j by omega]
  rw [List.getElem?_append_left (by simpa using hj)]

/-! ## The scan machine -/

/-- The scan transition.  States: `0` read first tag bit; `1` second; `2` third;
`3` input-index loop; `4,5,6` decrement; `7,8,9` check; `10` one increment;
`11,12` two increments; `13` final move-left; `14` final check; `15` accept;
`16` reject. -/
def tagStep (q : Fin 17) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 17 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 =>
      match σ 1 with
      | none       => ((13 : Fin 17), false, Dir.N, fun _ => Dir.N)
      | some false => ((3 : Fin 17), false, Dir.N, dir1R)
      | some true  => ((1 : Fin 17), false, Dir.N, dir1R)
  | 1 =>
      match σ 1 with
      | none       => ((16 : Fin 17), false, Dir.N, fun _ => Dir.N)
      | some false => ((5 : Fin 17), false, Dir.N, dir1R)
      | some true  => ((2 : Fin 17), false, Dir.N, dir1R)
  | 2 =>
      match σ 1 with
      | none       => ((16 : Fin 17), false, Dir.N, fun _ => Dir.N)
      | some false => ((6 : Fin 17), false, Dir.N, dir1R)
      | some true  => ((6 : Fin 17), false, Dir.N, dir1R)
  | 3 =>
      match σ 1 with
      | none       => ((16 : Fin 17), false, Dir.N, fun _ => Dir.N)
      | some true  => ((3 : Fin 17), false, Dir.N, dir1R)
      | some false => ((4 : Fin 17), false, Dir.N, dir1R)
  | 4 => ((7 : Fin 17), false, Dir.L, fun _ => Dir.N)
  | 5 => ((8 : Fin 17), false, Dir.L, fun _ => Dir.N)
  | 6 => ((9 : Fin 17), false, Dir.L, fun _ => Dir.N)
  | 7 => (if w then (0 : Fin 17) else (16 : Fin 17), false, Dir.N, fun _ => Dir.N)
  | 8 => (if w then (10 : Fin 17) else (16 : Fin 17), false, Dir.N, fun _ => Dir.N)
  | 9 => (if w then (11 : Fin 17) else (16 : Fin 17), false, Dir.N, fun _ => Dir.N)
  | 10 => ((0 : Fin 17), true, Dir.R, fun _ => Dir.N)
  | 11 => ((12 : Fin 17), true, Dir.R, fun _ => Dir.N)
  | 12 => ((0 : Fin 17), true, Dir.R, fun _ => Dir.N)
  | 13 => ((14 : Fin 17), false, Dir.L, fun _ => Dir.N)
  | 14 => (if w then (16 : Fin 17) else (15 : Fin 17), false, Dir.N, fun _ => Dir.N)
  | 15 => (q, false, Dir.N, fun _ => Dir.N)
  | _ => (q, false, Dir.N, fun _ => Dir.N)

/-- The tag-reading scan machine. -/
abbrev scanTagM : Machine 2 where
  Q      := 17
  start  := (0 : Fin 17)
  isHalt q := decide (q.val = 15 ∨ q.val = 16)
  accept q := decide (q.val = 15)
  step q σ w := tagStep q σ w

theorem scanTagM_absorbing : Absorbing scanTagM := by
  intro q σ w hq
  have hq' : q.val = 15 ∨ q.val = 16 := by
    have := hq; simp only [scanTagM, decide_eq_true_eq] at this; exact this
  rcases hq' with h | h
  · have hq15 : q = (15 : Fin 17) := Fin.ext h
    subst hq15
    show (tagStep (15 : Fin 17) σ w).1 = (15 : Fin 17)
    rfl
  · have hq16 : q = (16 : Fin 17) := Fin.ext h
    subst hq16
    show (tagStep (16 : Fin 17) σ w).1 = (16 : Fin 17)
    rfl


/-! ## Bit facts for the tags -/

theorem tokBits_not_zero : (tokBits UCTok.not)[0]? = some true := rfl
theorem tokBits_not_one : (tokBits UCTok.not)[1]? = some false := rfl
theorem tokBits_not_len : (tokBits UCTok.not).length = 2 := rfl
theorem tokBits_and_zero : (tokBits UCTok.and)[0]? = some true := rfl
theorem tokBits_and_one : (tokBits UCTok.and)[1]? = some true := rfl
theorem tokBits_and_two : (tokBits UCTok.and)[2]? = some false := rfl
theorem tokBits_or_zero : (tokBits UCTok.or)[0]? = some true := rfl
theorem tokBits_or_one : (tokBits UCTok.or)[1]? = some true := rfl
theorem tokBits_or_two : (tokBits UCTok.or)[2]? = some true := rfl

/-- **One `not` token.**  Reads `true,false`, decrements then increments once, and
returns to the read state after 5 steps; the input head advances by 2 and the
counter is unchanged (`p - 1 + 1 = p`). -/
theorem scanTagM_not (pre suf : BinStr) (p : Nat) (hp : 1 ≤ p) (c : Config 2 scanTagM)
    (hc : c.state = 0)
    (hin : c.inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run scanTagM 5 c).state = (0 : Fin 17) ∧
    (run scanTagM 5 c).inputs 1
      = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length + (tokBits UCTok.not).length⟩ ∧
    (run scanTagM 5 c).work.left = List.replicate p true := by
  have hbit0 : (pre ++ tokBits UCTok.not ++ suf)[pre.length + 0]? = some true := by
    rw [read_mid pre (tokBits UCTok.not) suf 0 (by simp [tokBits])]
    rfl
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true
    rw [hin]; exact hbit0
  have hs1 : tagStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 17), false, Dir.N, dir1R) := by
    rw [hc]; simp [tagStep, hr0]
  have hc1 : (run scanTagM 1 c).state = (1 : Fin 17) := by
    show (stepCfg scanTagM c).state = _
    simp only [stepCfg]; rw [hs1]
  have hi1 : (run scanTagM 1 c).inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length + 1⟩ := by
    show (stepCfg scanTagM c).inputs 1 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _
    rw [hin]; rfl
  have hw1 : (run scanTagM 1 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM c).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hbit1 : (pre ++ tokBits UCTok.not ++ suf)[pre.length + 1]? = some false := by
    rw [read_mid pre (tokBits UCTok.not) suf 1 (by simp [tokBits])]
    rfl
  have hr1 : (fun i => InTape.read ((run scanTagM 1 c).inputs i)) 1 = some false := by
    show InTape.read ((run scanTagM 1 c).inputs 1) = some false
    rw [hi1]; exact hbit1
  have hs2 : tagStep (run scanTagM 1 c).state
        (fun i => InTape.read ((run scanTagM 1 c).inputs i)) (run scanTagM 1 c).work.cell
      = ((5 : Fin 17), false, Dir.N, dir1R) := by
    rw [hc1]; simp [tagStep, hr1]
  have hc2 : (run scanTagM 2 c).state = (5 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 1 c)).state = _
    simp only [stepCfg]; rw [hs2]
  have hi2 : (run scanTagM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length + 2⟩ := by
    show (stepCfg scanTagM (run scanTagM 1 c)).inputs 1 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run scanTagM 1 c).inputs 1) Dir.R = _
    rw [hi1]; rfl
  have hw2 : (run scanTagM 2 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM (run scanTagM 1 c)).work.left = _
    simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.write, hw1]
  have hs3 : tagStep (run scanTagM 2 c).state
        (fun i => InTape.read ((run scanTagM 2 c).inputs i)) (run scanTagM 2 c).work.cell
      = ((8 : Fin 17), false, Dir.L, fun _ => Dir.N) := by
    rw [hc2]; rfl
  have hc3 : (run scanTagM 3 c).state = (8 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 2 c)).state = _
    simp only [stepCfg]; rw [hs3]
  have hw3 : (run scanTagM 3 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanTagM (run scanTagM 2 c)).work.left = _
    simp only [stepCfg]; rw [hs3]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw2, replicate_true_tail]
  have hcell3 : (run scanTagM 3 c).work.cell = true := by
    show (stepCfg scanTagM (run scanTagM 2 c)).work.cell = true
    simp only [stepCfg]; rw [hs3]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw2, replicate_true_headD]
    simp [show 0 < p by omega]
  have hs4 : tagStep (run scanTagM 3 c).state
        (fun i => InTape.read ((run scanTagM 3 c).inputs i)) (run scanTagM 3 c).work.cell
      = ((10 : Fin 17), false, Dir.N, fun _ => Dir.N) := by
    rw [hc3, hcell3]; rfl
  have hc4 : (run scanTagM 4 c).state = (10 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 3 c)).state = _
    simp only [stepCfg]; rw [hs4]
  have hw4 : (run scanTagM 4 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanTagM (run scanTagM 3 c)).work.left = _
    simp only [stepCfg]; rw [hs4]
    simp [Tape.move, Tape.write, hw3]
  have hs5 : tagStep (run scanTagM 4 c).state
        (fun i => InTape.read ((run scanTagM 4 c).inputs i)) (run scanTagM 4 c).work.cell
      = ((0 : Fin 17), true, Dir.R, fun _ => Dir.N) := by
    rw [hc4]; rfl
  have hc5 : (run scanTagM 5 c).state = (0 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 4 c)).state = _
    simp only [stepCfg]; rw [hs5]
  have hw5 : (run scanTagM 5 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM (run scanTagM 4 c)).work.left = _
    simp only [stepCfg]; rw [hs5]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw4]
    conv => rhs; rw [show p = (p - 1) + 1 by omega]
    rw [List.replicate_succ]
  have hi3 : (run scanTagM 3 c).inputs 1 = (run scanTagM 2 c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM 2 c)).inputs 1 = _
    simp only [stepCfg]; rw [hs3]
    show InTape.move ((run scanTagM 2 c).inputs 1) Dir.N = _
    rfl
  have hi4 : (run scanTagM 4 c).inputs 1 = (run scanTagM 3 c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM 3 c)).inputs 1 = _
    simp only [stepCfg]; rw [hs4]
    show InTape.move ((run scanTagM 3 c).inputs 1) Dir.N = _
    rfl
  have hi5 : (run scanTagM 5 c).inputs 1 = (run scanTagM 4 c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM 4 c)).inputs 1 = _
    simp only [stepCfg]; rw [hs5]
    show InTape.move ((run scanTagM 4 c).inputs 1) Dir.N = _
    rfl
  refine ⟨hc5, ?_, hw5⟩
  rw [hi5, hi4, hi3]
  simpa [tokBits] using hi2

/-- **One `and` token.**  7 steps, input advance 3, counter `p + 1`. -/
theorem scanTagM_and (pre suf : BinStr) (p : Nat) (hp : 1 ≤ p) (c : Config 2 scanTagM)
    (hc : c.state = 0)
    (hin : c.inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run scanTagM 7 c).state = (0 : Fin 17) ∧
    (run scanTagM 7 c).inputs 1
      = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length + (tokBits UCTok.and).length⟩ ∧
    (run scanTagM 7 c).work.left = List.replicate (p + 1) true := by
  have hbit0 : (pre ++ tokBits UCTok.and ++ suf)[pre.length + 0]? = some true := by
    rw [read_mid pre (tokBits UCTok.and) suf 0 (by simp [tokBits])]; rfl
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true; rw [hin]; exact hbit0
  have hs1 : tagStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 17), false, Dir.N, dir1R) := by rw [hc]; simp [tagStep, hr0]
  have hc1 : (run scanTagM 1 c).state = (1 : Fin 17) := by
    show (stepCfg scanTagM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run scanTagM 1 c).inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length + 1⟩ := by
    show (stepCfg scanTagM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hw1 : (run scanTagM 1 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hbit1 : (pre ++ tokBits UCTok.and ++ suf)[pre.length + 1]? = some true := by
    rw [read_mid pre (tokBits UCTok.and) suf 1 (by simp [tokBits])]; rfl
  have hr1 : (fun i => InTape.read ((run scanTagM 1 c).inputs i)) 1 = some true := by
    show InTape.read ((run scanTagM 1 c).inputs 1) = some true; rw [hi1]; exact hbit1
  have hs2 : tagStep (run scanTagM 1 c).state
        (fun i => InTape.read ((run scanTagM 1 c).inputs i)) (run scanTagM 1 c).work.cell
      = ((2 : Fin 17), false, Dir.N, dir1R) := by rw [hc1]; simp [tagStep, hr1]
  have hc2 : (run scanTagM 2 c).state = (2 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hi2 : (run scanTagM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length + 2⟩ := by
    show (stepCfg scanTagM (run scanTagM 1 c)).inputs 1 = _; simp only [stepCfg]; rw [hs2]
    show InTape.move ((run scanTagM 1 c).inputs 1) Dir.R = _; rw [hi1]; rfl
  have hw2 : (run scanTagM 2 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM (run scanTagM 1 c)).work.left = _; simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.write, hw1]
  have hbit2 : (pre ++ tokBits UCTok.and ++ suf)[pre.length + 2]? = some false := by
    rw [read_mid pre (tokBits UCTok.and) suf 2 (by simp [tokBits])]; rfl
  have hr2 : (fun i => InTape.read ((run scanTagM 2 c).inputs i)) 1 = some false := by
    show InTape.read ((run scanTagM 2 c).inputs 1) = some false; rw [hi2]; exact hbit2
  have hs3 : tagStep (run scanTagM 2 c).state
        (fun i => InTape.read ((run scanTagM 2 c).inputs i)) (run scanTagM 2 c).work.cell
      = ((6 : Fin 17), false, Dir.N, dir1R) := by rw [hc2]; simp [tagStep, hr2]
  have hc3 : (run scanTagM 3 c).state = (6 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 2 c)).state = _; simp only [stepCfg]; rw [hs3]
  have hi3 : (run scanTagM 3 c).inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length + 3⟩ := by
    show (stepCfg scanTagM (run scanTagM 2 c)).inputs 1 = _; simp only [stepCfg]; rw [hs3]
    show InTape.move ((run scanTagM 2 c).inputs 1) Dir.R = _; rw [hi2]; rfl
  have hw3 : (run scanTagM 3 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM (run scanTagM 2 c)).work.left = _; simp only [stepCfg]; rw [hs3]
    simp [Tape.move, Tape.write, hw2]
  have hs4 : tagStep (run scanTagM 3 c).state
        (fun i => InTape.read ((run scanTagM 3 c).inputs i)) (run scanTagM 3 c).work.cell
      = ((9 : Fin 17), false, Dir.L, fun _ => Dir.N) := by rw [hc3]; rfl
  have hc4 : (run scanTagM 4 c).state = (9 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 3 c)).state = _; simp only [stepCfg]; rw [hs4]
  have hw4 : (run scanTagM 4 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanTagM (run scanTagM 3 c)).work.left = _; simp only [stepCfg]; rw [hs4]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hw3, replicate_true_tail]
  have hcell4 : (run scanTagM 4 c).work.cell = true := by
    show (stepCfg scanTagM (run scanTagM 3 c)).work.cell = true; simp only [stepCfg]; rw [hs4]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hw3, replicate_true_headD]
    simp [show 0 < p by omega]
  have hs5 : tagStep (run scanTagM 4 c).state
        (fun i => InTape.read ((run scanTagM 4 c).inputs i)) (run scanTagM 4 c).work.cell
      = ((11 : Fin 17), false, Dir.N, fun _ => Dir.N) := by rw [hc4, hcell4]; rfl
  have hc5 : (run scanTagM 5 c).state = (11 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 4 c)).state = _; simp only [stepCfg]; rw [hs5]
  have hw5 : (run scanTagM 5 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanTagM (run scanTagM 4 c)).work.left = _; simp only [stepCfg]; rw [hs5]
    simp [Tape.move, Tape.write, hw4]
  have hs6 : tagStep (run scanTagM 5 c).state
        (fun i => InTape.read ((run scanTagM 5 c).inputs i)) (run scanTagM 5 c).work.cell
      = ((12 : Fin 17), true, Dir.R, fun _ => Dir.N) := by rw [hc5]; rfl
  have hc6 : (run scanTagM 6 c).state = (12 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 5 c)).state = _; simp only [stepCfg]; rw [hs6]
  have hw6 : (run scanTagM 6 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM (run scanTagM 5 c)).work.left = _; simp only [stepCfg]; rw [hs6]
    simp only [Tape.move, Tape.moveR, Tape.write]; rw [hw5]
    conv => rhs; rw [show p = (p - 1) + 1 by omega]
    rw [List.replicate_succ]
  have hs7 : tagStep (run scanTagM 6 c).state
        (fun i => InTape.read ((run scanTagM 6 c).inputs i)) (run scanTagM 6 c).work.cell
      = ((0 : Fin 17), true, Dir.R, fun _ => Dir.N) := by rw [hc6]; rfl
  have hc7 : (run scanTagM 7 c).state = (0 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 6 c)).state = _; simp only [stepCfg]; rw [hs7]
  have hw7 : (run scanTagM 7 c).work.left = List.replicate (p + 1) true := by
    show (stepCfg scanTagM (run scanTagM 6 c)).work.left = _; simp only [stepCfg]; rw [hs7]
    simp only [Tape.move, Tape.moveR, Tape.write]; rw [hw6, List.replicate_succ]
  have hi4 : (run scanTagM 4 c).inputs 1 = (run scanTagM 3 c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM 3 c)).inputs 1 = _; simp only [stepCfg]; rw [hs4]
    show InTape.move ((run scanTagM 3 c).inputs 1) Dir.N = _; rfl
  have hi5 : (run scanTagM 5 c).inputs 1 = (run scanTagM 4 c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM 4 c)).inputs 1 = _; simp only [stepCfg]; rw [hs5]
    show InTape.move ((run scanTagM 4 c).inputs 1) Dir.N = _; rfl
  have hi6 : (run scanTagM 6 c).inputs 1 = (run scanTagM 5 c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM 5 c)).inputs 1 = _; simp only [stepCfg]; rw [hs6]
    show InTape.move ((run scanTagM 5 c).inputs 1) Dir.N = _; rfl
  have hi7 : (run scanTagM 7 c).inputs 1 = (run scanTagM 6 c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM 6 c)).inputs 1 = _; simp only [stepCfg]; rw [hs7]
    show InTape.move ((run scanTagM 6 c).inputs 1) Dir.N = _; rfl
  refine ⟨hc7, ?_, hw7⟩
  rw [hi7, hi6, hi5, hi4, hi3]
  simpa [tokBits] using hi3

/-- **One `or` token.**  7 steps, input advance 3, counter `p + 1`. -/
theorem scanTagM_or (pre suf : BinStr) (p : Nat) (hp : 1 ≤ p) (c : Config 2 scanTagM)
    (hc : c.state = 0)
    (hin : c.inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run scanTagM 7 c).state = (0 : Fin 17) ∧
    (run scanTagM 7 c).inputs 1
      = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length + (tokBits UCTok.or).length⟩ ∧
    (run scanTagM 7 c).work.left = List.replicate (p + 1) true := by
  have hbit0 : (pre ++ tokBits UCTok.or ++ suf)[pre.length + 0]? = some true := by
    rw [read_mid pre (tokBits UCTok.or) suf 0 (by simp [tokBits])]; rfl
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true; rw [hin]; exact hbit0
  have hs1 : tagStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 17), false, Dir.N, dir1R) := by rw [hc]; simp [tagStep, hr0]
  have hc1 : (run scanTagM 1 c).state = (1 : Fin 17) := by
    show (stepCfg scanTagM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run scanTagM 1 c).inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length + 1⟩ := by
    show (stepCfg scanTagM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hw1 : (run scanTagM 1 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hbit1 : (pre ++ tokBits UCTok.or ++ suf)[pre.length + 1]? = some true := by
    rw [read_mid pre (tokBits UCTok.or) suf 1 (by simp [tokBits])]; rfl
  have hr1 : (fun i => InTape.read ((run scanTagM 1 c).inputs i)) 1 = some true := by
    show InTape.read ((run scanTagM 1 c).inputs 1) = some true; rw [hi1]; exact hbit1
  have hs2 : tagStep (run scanTagM 1 c).state
        (fun i => InTape.read ((run scanTagM 1 c).inputs i)) (run scanTagM 1 c).work.cell
      = ((2 : Fin 17), false, Dir.N, dir1R) := by rw [hc1]; simp [tagStep, hr1]
  have hc2 : (run scanTagM 2 c).state = (2 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hi2 : (run scanTagM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length + 2⟩ := by
    show (stepCfg scanTagM (run scanTagM 1 c)).inputs 1 = _; simp only [stepCfg]; rw [hs2]
    show InTape.move ((run scanTagM 1 c).inputs 1) Dir.R = _; rw [hi1]; rfl
  have hw2 : (run scanTagM 2 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM (run scanTagM 1 c)).work.left = _; simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.write, hw1]
  have hbit2 : (pre ++ tokBits UCTok.or ++ suf)[pre.length + 2]? = some true := by
    rw [read_mid pre (tokBits UCTok.or) suf 2 (by simp [tokBits])]; rfl
  have hr2 : (fun i => InTape.read ((run scanTagM 2 c).inputs i)) 1 = some true := by
    show InTape.read ((run scanTagM 2 c).inputs 1) = some true; rw [hi2]; exact hbit2
  have hs3 : tagStep (run scanTagM 2 c).state
        (fun i => InTape.read ((run scanTagM 2 c).inputs i)) (run scanTagM 2 c).work.cell
      = ((6 : Fin 17), false, Dir.N, dir1R) := by rw [hc2]; simp [tagStep, hr2]
  have hc3 : (run scanTagM 3 c).state = (6 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 2 c)).state = _; simp only [stepCfg]; rw [hs3]
  have hi3 : (run scanTagM 3 c).inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length + 3⟩ := by
    show (stepCfg scanTagM (run scanTagM 2 c)).inputs 1 = _; simp only [stepCfg]; rw [hs3]
    show InTape.move ((run scanTagM 2 c).inputs 1) Dir.R = _; rw [hi2]; rfl
  have hw3 : (run scanTagM 3 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM (run scanTagM 2 c)).work.left = _; simp only [stepCfg]; rw [hs3]
    simp [Tape.move, Tape.write, hw2]
  have hs4 : tagStep (run scanTagM 3 c).state
        (fun i => InTape.read ((run scanTagM 3 c).inputs i)) (run scanTagM 3 c).work.cell
      = ((9 : Fin 17), false, Dir.L, fun _ => Dir.N) := by rw [hc3]; rfl
  have hc4 : (run scanTagM 4 c).state = (9 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 3 c)).state = _; simp only [stepCfg]; rw [hs4]
  have hw4 : (run scanTagM 4 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanTagM (run scanTagM 3 c)).work.left = _; simp only [stepCfg]; rw [hs4]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hw3, replicate_true_tail]
  have hcell4 : (run scanTagM 4 c).work.cell = true := by
    show (stepCfg scanTagM (run scanTagM 3 c)).work.cell = true; simp only [stepCfg]; rw [hs4]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hw3, replicate_true_headD]
    simp [show 0 < p by omega]
  have hs5 : tagStep (run scanTagM 4 c).state
        (fun i => InTape.read ((run scanTagM 4 c).inputs i)) (run scanTagM 4 c).work.cell
      = ((11 : Fin 17), false, Dir.N, fun _ => Dir.N) := by rw [hc4, hcell4]; rfl
  have hc5 : (run scanTagM 5 c).state = (11 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 4 c)).state = _; simp only [stepCfg]; rw [hs5]
  have hw5 : (run scanTagM 5 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanTagM (run scanTagM 4 c)).work.left = _; simp only [stepCfg]; rw [hs5]
    simp [Tape.move, Tape.write, hw4]
  have hs6 : tagStep (run scanTagM 5 c).state
        (fun i => InTape.read ((run scanTagM 5 c).inputs i)) (run scanTagM 5 c).work.cell
      = ((12 : Fin 17), true, Dir.R, fun _ => Dir.N) := by rw [hc5]; rfl
  have hc6 : (run scanTagM 6 c).state = (12 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 5 c)).state = _; simp only [stepCfg]; rw [hs6]
  have hw6 : (run scanTagM 6 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM (run scanTagM 5 c)).work.left = _; simp only [stepCfg]; rw [hs6]
    simp only [Tape.move, Tape.moveR, Tape.write]; rw [hw5]
    conv => rhs; rw [show p = (p - 1) + 1 by omega]
    rw [List.replicate_succ]
  have hs7 : tagStep (run scanTagM 6 c).state
        (fun i => InTape.read ((run scanTagM 6 c).inputs i)) (run scanTagM 6 c).work.cell
      = ((0 : Fin 17), true, Dir.R, fun _ => Dir.N) := by rw [hc6]; rfl
  have hc7 : (run scanTagM 7 c).state = (0 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 6 c)).state = _; simp only [stepCfg]; rw [hs7]
  have hw7 : (run scanTagM 7 c).work.left = List.replicate (p + 1) true := by
    show (stepCfg scanTagM (run scanTagM 6 c)).work.left = _; simp only [stepCfg]; rw [hs7]
    simp only [Tape.move, Tape.moveR, Tape.write]; rw [hw6, List.replicate_succ]
  have hi4 : (run scanTagM 4 c).inputs 1 = (run scanTagM 3 c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM 3 c)).inputs 1 = _; simp only [stepCfg]; rw [hs4]
    show InTape.move ((run scanTagM 3 c).inputs 1) Dir.N = _; rfl
  have hi5 : (run scanTagM 5 c).inputs 1 = (run scanTagM 4 c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM 4 c)).inputs 1 = _; simp only [stepCfg]; rw [hs5]
    show InTape.move ((run scanTagM 4 c).inputs 1) Dir.N = _; rfl
  have hi6 : (run scanTagM 6 c).inputs 1 = (run scanTagM 5 c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM 5 c)).inputs 1 = _; simp only [stepCfg]; rw [hs6]
    show InTape.move ((run scanTagM 5 c).inputs 1) Dir.N = _; rfl
  have hi7 : (run scanTagM 7 c).inputs 1 = (run scanTagM 6 c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM 6 c)).inputs 1 = _; simp only [stepCfg]; rw [hs7]
    show InTape.move ((run scanTagM 6 c).inputs 1) Dir.N = _; rfl
  refine ⟨hc7, ?_, hw7⟩
  rw [hi7, hi6, hi5, hi4, hi3]
  simpa [tokBits] using hi3

theorem tokBits_inp_len (i : Nat) : (tokBits (UCTok.inp i)).length = i + 2 := by
  simp [tokBits, encNat]

theorem inp_true_read (pre suf : BinStr) (i r : Nat) (hr : r < i) :
    (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 1 + r]? = some true := by
  have hlen : 1 + r < (tokBits (UCTok.inp i)).length := by
    rw [tokBits_inp_len]; omega
  rw [show pre.length + 1 + r = pre.length + (1 + r) by omega]
  rw [read_mid pre (tokBits (UCTok.inp i)) suf (1 + r) hlen]
  rw [show tokBits (UCTok.inp i) = false :: encNat i from rfl]
  rw [show 1 + r = r + 1 by omega, List.getElem?_cons_succ]
  exact encNat_getElem?_lt i r hr

theorem inp_false_read (pre suf : BinStr) (i : Nat) :
    (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 1 + i]? = some false := by
  have hlen : 1 + i < (tokBits (UCTok.inp i)).length := by
    rw [tokBits_inp_len]; omega
  rw [show pre.length + 1 + i = pre.length + (1 + i) by omega]
  rw [read_mid pre (tokBits (UCTok.inp i)) suf (1 + i) hlen]
  rw [show tokBits (UCTok.inp i) = false :: encNat i from rfl]
  rw [show 1 + i = i + 1 by omega, List.getElem?_cons_succ]
  have := encNat_getElem?_self i []
  simpa using this

/-- The index-loop invariant: state `3`, input at offset `r` into the unary
index, counter unchanged. -/
def TagIdxInv (pre suf : BinStr) (i p r : Nat) (c : Config 2 scanTagM) : Prop :=
  c.state = (3 : Fin 17) ∧
    c.inputs 1 = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + 1 + r⟩ ∧
    c.work.left = List.replicate p true

/-- **One `inp` token.**  `i + 4` steps: consume `false`, the unary index, the
terminating `false`, decrement, check; counter `p - 1` (arity 0); input advances
by `i + 2 = |tokBits (inp i)|`. -/
theorem scanTagM_inp (i : Nat) (pre suf : BinStr) (p : Nat) (hp : 1 ≤ p) (c : Config 2 scanTagM)
    (hc : c.state = 0)
    (hin : c.inputs 1 = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run scanTagM (i + 4) c).state = (0 : Fin 17) ∧
    (run scanTagM (i + 4) c).inputs 1
      = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + (tokBits (UCTok.inp i)).length⟩ ∧
    (run scanTagM (i + 4) c).work.left = List.replicate (p - 1) true := by
  -- initial `false`
  have hbit0 : (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 0]? = some false := by
    rw [read_mid pre (tokBits (UCTok.inp i)) suf 0 (by rw [tokBits_inp_len]; omega)]
    rfl
  have hr0 : (fun j : Fin 2 => InTape.read (c.inputs j)) 1 = some false := by
    show InTape.read (c.inputs 1) = some false; rw [hin]; exact hbit0
  have hs1 : tagStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
      = ((3 : Fin 17), false, Dir.N, dir1R) := by rw [hc]; simp [tagStep, hr0]
  have hc1 : (run scanTagM 1 c).state = (3 : Fin 17) := by
    show (stepCfg scanTagM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run scanTagM 1 c).inputs 1
      = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + 1 + 0⟩ := by
    show (stepCfg scanTagM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hw1 : (run scanTagM 1 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  -- index loop
  have idx_step : ∀ r, r < i → TagIdxInv pre suf i p r
      (run scanTagM r (run scanTagM 1 c)) → TagIdxInv pre suf i p (r + 1) (run scanTagM (r + 1) (run scanTagM 1 c)) := by
    intro r hr h
    obtain ⟨hst, hidx, hwl⟩ := h
    have hbit : (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 1 + r]? = some true :=
      inp_true_read pre suf i r hr
    have hr1 : (fun j => InTape.read ((run scanTagM r (run scanTagM 1 c)).inputs j)) 1 = some true := by
      show InTape.read ((run scanTagM r (run scanTagM 1 c)).inputs 1) = some true
      rw [hidx]; exact hbit
    have hs : tagStep (run scanTagM r (run scanTagM 1 c)).state
          (fun j => InTape.read ((run scanTagM r (run scanTagM 1 c)).inputs j))
          (run scanTagM r (run scanTagM 1 c)).work.cell
        = ((3 : Fin 17), false, Dir.N, dir1R) := by
      rw [hst]; simp [tagStep, hr1]
    refine ⟨?_, ?_, ?_⟩
    · show (stepCfg scanTagM (run scanTagM r (run scanTagM 1 c))).state = (3 : Fin 17)
      simp only [stepCfg]; rw [hs]
    · show (stepCfg scanTagM (run scanTagM r (run scanTagM 1 c))).inputs 1 = _
      simp only [stepCfg]; rw [hs]
      show InTape.move ((run scanTagM r (run scanTagM 1 c)).inputs 1) Dir.R = _
      rw [hidx]
      show ({ data := pre ++ tokBits (UCTok.inp i) ++ suf, pos := pre.length + 1 + r } : InTape).move Dir.R
        = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + 1 + (r + 1)⟩
      simp only [InTape.move, InTape.moveR]
      congr 1
    · show (stepCfg scanTagM (run scanTagM r (run scanTagM 1 c))).work.left = _
      simp only [stepCfg]; rw [hs]
      simp [Tape.move, Tape.write, hwl]
  have idx_run : ∀ r, r ≤ i → TagIdxInv pre suf i p r (run scanTagM r (run scanTagM 1 c)) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨hc1, hi1, hw1⟩
    | succ r ih =>
        intro hr
        show TagIdxInv pre suf i p (r + 1) (run scanTagM (r + 1) (run scanTagM 1 c))
        exact idx_step r (by omega) (ih (by omega))
  obtain ⟨hstI, hidxI, hwlI⟩ := idx_run i (Nat.le_refl i)
  have hbitI : (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 1 + i]? = some false :=
    inp_false_read pre suf i
  have hrI : (fun j => InTape.read ((run scanTagM i (run scanTagM 1 c)).inputs j)) 1 = some false := by
    show InTape.read ((run scanTagM i (run scanTagM 1 c)).inputs 1) = some false
    rw [hidxI]; exact hbitI
  have hsI : tagStep (run scanTagM i (run scanTagM 1 c)).state
        (fun j => InTape.read ((run scanTagM i (run scanTagM 1 c)).inputs j))
        (run scanTagM i (run scanTagM 1 c)).work.cell
      = ((4 : Fin 17), false, Dir.N, dir1R) := by
      rw [hstI]; simp [tagStep, hrI]
  -- the config at DEC0 is run (i+1) c1; DEC0 then CHK0
  have htime1 : i + 4 = (i + 2) + 2 := by omega
  have hrunDec : run scanTagM (i + 2) c = run scanTagM 1 (run scanTagM i (run scanTagM 1 c)) := by
    rw [show i + 2 = 1 + (i + 1) by omega, run_add]
    rfl
  have hDecState : (run scanTagM (i + 2) c).state = (4 : Fin 17) := by
    rw [hrunDec]
    show (stepCfg scanTagM (run scanTagM i (run scanTagM 1 c))).state = (4 : Fin 17)
    simp only [stepCfg]; rw [hsI]
  have hDecIn : (run scanTagM (i + 2) c).inputs 1
      = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + 1 + (i + 1)⟩ := by
    rw [hrunDec]
    show (stepCfg scanTagM (run scanTagM i (run scanTagM 1 c))).inputs 1 = _
    simp only [stepCfg]; rw [hsI]
    show InTape.move ((run scanTagM i (run scanTagM 1 c)).inputs 1) Dir.R = _
    rw [hidxI]
    show ({ data := pre ++ tokBits (UCTok.inp i) ++ suf, pos := pre.length + 1 + i } : InTape).move Dir.R = _
    simp only [InTape.move, InTape.moveR]
    congr 1
  have hDecWl : (run scanTagM (i + 2) c).work.left = List.replicate p true := by
    rw [hrunDec]
    show (stepCfg scanTagM (run scanTagM i (run scanTagM 1 c))).work.left = _
    simp only [stepCfg]; rw [hsI]
    simp [Tape.move, Tape.write, hwlI]
  -- DEC0
  have hsD : tagStep (run scanTagM (i + 2) c).state
        (fun j => InTape.read ((run scanTagM (i + 2) c).inputs j))
        (run scanTagM (i + 2) c).work.cell
      = ((7 : Fin 17), false, Dir.L, fun _ => Dir.N) := by rw [hDecState]; rfl
  have hDec2State : (run scanTagM (i + 3) c).state = (7 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM (i + 2) c)).state = _
    simp only [stepCfg]; rw [hsD]
  have hDec2Wl : (run scanTagM (i + 3) c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanTagM (run scanTagM (i + 2) c)).work.left = _
    simp only [stepCfg]; rw [hsD]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hDecWl, replicate_true_tail]
  have hDec2Cell : (run scanTagM (i + 3) c).work.cell = true := by
    show (stepCfg scanTagM (run scanTagM (i + 2) c)).work.cell = true
    simp only [stepCfg]; rw [hsD]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hDecWl, replicate_true_headD]
    simp [show 0 < p by omega]
  -- CHK0
  have hsC : tagStep (run scanTagM (i + 3) c).state
        (fun j => InTape.read ((run scanTagM (i + 3) c).inputs j))
        (run scanTagM (i + 3) c).work.cell
      = ((0 : Fin 17), false, Dir.N, fun _ => Dir.N) := by rw [hDec2State, hDec2Cell]; rfl
  have hCState : (run scanTagM (i + 4) c).state = (0 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM (i + 3) c)).state = _
    simp only [stepCfg]; rw [hsC]
  have hCWl : (run scanTagM (i + 4) c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanTagM (run scanTagM (i + 3) c)).work.left = _
    simp only [stepCfg]; rw [hsC]
    simp [Tape.move, Tape.write, hDec2Wl]
  have hDec2In : (run scanTagM (i + 3) c).inputs 1 = (run scanTagM (i + 2) c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM (i + 2) c)).inputs 1 = _
    simp only [stepCfg]; rw [hsD]
    show InTape.move ((run scanTagM (i + 2) c).inputs 1) Dir.N = _; rfl
  have hCIn : (run scanTagM (i + 4) c).inputs 1 = (run scanTagM (i + 3) c).inputs 1 := by
    show (stepCfg scanTagM (run scanTagM (i + 3) c)).inputs 1 = _
    simp only [stepCfg]; rw [hsC]
    show InTape.move ((run scanTagM (i + 3) c).inputs 1) Dir.N = _; rfl
  refine ⟨hCState, ?_, hCWl⟩
  rw [hCIn, hDec2In, hDecIn]
  simp only [InTape.mk.injEq]
  refine ⟨trivial, ?_⟩
  rw [tokBits_inp_len]; omega

/-- Step count of one token cycle. -/
def tagSteps : UCTok → Nat
  | .inp i => i + 4
  | .not   => 5
  | .and   => 7
  | .or    => 7

/-- **The unified per-token lemma.**  One token of any constructor: the machine
returns to the read state after `tagSteps t` steps, the input head advances by
`|tokBits t|`, and the counter becomes `p - 1 + tokArity t`. -/
theorem scanTagM_token (t : UCTok) (pre suf : BinStr) (p : Nat) (hp : 1 ≤ p)
    (c : Config 2 scanTagM) (hc : c.state = 0)
    (hin : c.inputs 1 = ⟨pre ++ tokBits t ++ suf, pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run scanTagM (tagSteps t) c).state = (0 : Fin 17) ∧
    (run scanTagM (tagSteps t) c).inputs 1
      = ⟨pre ++ tokBits t ++ suf, pre.length + (tokBits t).length⟩ ∧
    (run scanTagM (tagSteps t) c).work.left
      = List.replicate (p - 1 + tokArity t) true := by
  cases t with
  | inp i =>
      simpa [tagSteps, tokArity] using scanTagM_inp i pre suf p hp c hc hin hw
  | not =>
      have hp1 : p - 1 + 1 = p := by omega
      simpa [tagSteps, tokArity, hp1] using scanTagM_not pre suf p hp c hc hin hw
  | and =>
      have hp2 : p - 1 + 2 = p + 1 := by omega
      simpa [tagSteps, tokArity, hp2] using scanTagM_and pre suf p hp c hc hin hw
  | or =>
      have hp2 : p - 1 + 2 = p + 1 := by omega
      simpa [tagSteps, tokArity, hp2] using scanTagM_or pre suf p hp c hc hin hw



/-! ### Axiom footprints -/

#print axioms read_mid
#print axioms scanTagM_absorbing
#print axioms scanTagM_not
#print axioms scanTagM_and
#print axioms scanTagM_or
#print axioms scanTagM_inp
#print axioms scanTagM_token

/-! ## End phase and underflow -/

/-- **End phase.**  Read state, input exhausted, counter `p`: after 3 steps the
state is accept iff `p = 0`. -/
theorem scanTagM_end (c : Config 2 scanTagM) (hc : c.state = 0)
    (h0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = none)
    (p : Nat) (hw : c.work.left = List.replicate p true) :
    (run scanTagM 3 c).state = (if p = 0 then (15 : Fin 17) else (16 : Fin 17)) := by
  have hs1 : tagStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((13 : Fin 17), false, Dir.N, fun _ => Dir.N) := by rw [hc]; simp [tagStep, h0]
  have hc1 : (run scanTagM 1 c).state = (13 : Fin 17) := by
    show (stepCfg scanTagM c).state = _; simp only [stepCfg]; rw [hs1]
  have hw1 : (run scanTagM 1 c).work.left = List.replicate p true := by
    show (stepCfg scanTagM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hs2 : tagStep (run scanTagM 1 c).state
        (fun i => InTape.read ((run scanTagM 1 c).inputs i)) (run scanTagM 1 c).work.cell
      = ((14 : Fin 17), false, Dir.L, fun _ => Dir.N) := by rw [hc1]; rfl
  have hc2 : (run scanTagM 2 c).state = (14 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hcell2 : (run scanTagM 2 c).work.cell = decide (0 < p) := by
    show (stepCfg scanTagM (run scanTagM 1 c)).work.cell = decide (0 < p)
    simp only [stepCfg]; rw [hs2]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hw1]
    exact replicate_true_headD p
  have hs3 : tagStep (run scanTagM 2 c).state
        (fun i => InTape.read ((run scanTagM 2 c).inputs i)) (run scanTagM 2 c).work.cell
      = (if p = 0 then ((15 : Fin 17), false, Dir.N, fun _ => Dir.N)
          else ((16 : Fin 17), false, Dir.N, fun _ => Dir.N)) := by
    rw [hc2, hcell2]
    by_cases hp : p = 0
    · have hnp : ¬ (0 < p) := by omega
      rw [show decide (0 < p) = false from by simp [hnp]]
      simp [tagStep, hp]
    · have hp0 : 0 < p := Nat.pos_of_ne_zero hp
      rw [show decide (0 < p) = true from by simp [hp0]]
      simp [tagStep, hp]
  show (tagStep (run scanTagM 2 c).state
    (fun i => InTape.read ((run scanTagM 2 c).inputs i)) (run scanTagM 2 c).work.cell).1 = _
  rw [hs3]
  by_cases hp : p = 0 <;> simp [hp]

/-- Underflow, `not`: 4 steps to the reject state. -/
theorem scanTagM_underflow_not (pre suf : BinStr) (c : Config 2 scanTagM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length⟩)
    (hw : c.work.left = []) :
    (run scanTagM 4 c).state = (16 : Fin 17) ∧
      scanTagM.accept (run scanTagM 4 c).state = false := by
  have hbit0 : (pre ++ tokBits UCTok.not ++ suf)[pre.length + 0]? = some true := by
    rw [read_mid pre (tokBits UCTok.not) suf 0 (by simp [tokBits])]; rfl
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true; rw [hin]; exact hbit0
  have hs1 : tagStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 17), false, Dir.N, dir1R) := by rw [hc]; simp [tagStep, hr0]
  have hc1 : (run scanTagM 1 c).state = (1 : Fin 17) := by
    show (stepCfg scanTagM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run scanTagM 1 c).inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length + 1⟩ := by
    show (stepCfg scanTagM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hw1 : (run scanTagM 1 c).work.left = [] := by
    show (stepCfg scanTagM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hbit1 : (pre ++ tokBits UCTok.not ++ suf)[pre.length + 1]? = some false := by
    rw [read_mid pre (tokBits UCTok.not) suf 1 (by simp [tokBits])]; rfl
  have hr1 : (fun i => InTape.read ((run scanTagM 1 c).inputs i)) 1 = some false := by
    show InTape.read ((run scanTagM 1 c).inputs 1) = some false; rw [hi1]; exact hbit1
  have hs2 : tagStep (run scanTagM 1 c).state
        (fun i => InTape.read ((run scanTagM 1 c).inputs i)) (run scanTagM 1 c).work.cell
      = ((5 : Fin 17), false, Dir.N, dir1R) := by rw [hc1]; simp [tagStep, hr1]
  have hc2 : (run scanTagM 2 c).state = (5 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hi2 : (run scanTagM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length + 2⟩ := by
    show (stepCfg scanTagM (run scanTagM 1 c)).inputs 1 = _; simp only [stepCfg]; rw [hs2]
    show InTape.move ((run scanTagM 1 c).inputs 1) Dir.R = _; rw [hi1]; rfl
  have hw2 : (run scanTagM 2 c).work.left = [] := by
    show (stepCfg scanTagM (run scanTagM 1 c)).work.left = _; simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.write, hw1]
  have hs3 : tagStep (run scanTagM 2 c).state
        (fun i => InTape.read ((run scanTagM 2 c).inputs i)) (run scanTagM 2 c).work.cell
      = ((8 : Fin 17), false, Dir.L, fun _ => Dir.N) := by rw [hc2]; rfl
  have hc3 : (run scanTagM 3 c).state = (8 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 2 c)).state = _; simp only [stepCfg]; rw [hs3]
  have hw3 : (run scanTagM 3 c).work.left = [] := by
    show (stepCfg scanTagM (run scanTagM 2 c)).work.left = _; simp only [stepCfg]; rw [hs3]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hw2]; rfl
  have hcell3 : (run scanTagM 3 c).work.cell = false := by
    show (stepCfg scanTagM (run scanTagM 2 c)).work.cell = false; simp only [stepCfg]; rw [hs3]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hw2]; rfl
  have hs4 : tagStep (run scanTagM 3 c).state
        (fun i => InTape.read ((run scanTagM 3 c).inputs i)) (run scanTagM 3 c).work.cell
      = ((16 : Fin 17), false, Dir.N, fun _ => Dir.N) := by rw [hc3, hcell3]; rfl
  have hc4 : (run scanTagM 4 c).state = (16 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 3 c)).state = _; simp only [stepCfg]; rw [hs4]
  refine ⟨hc4, ?_⟩
  show scanTagM.accept (run scanTagM 4 c).state = false
  rw [hc4]; decide

/-- Underflow, `and`: 5 steps to the reject state. -/
theorem scanTagM_underflow_and (pre suf : BinStr) (c : Config 2 scanTagM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length⟩)
    (hw : c.work.left = []) :
    (run scanTagM 5 c).state = (16 : Fin 17) ∧
      scanTagM.accept (run scanTagM 5 c).state = false := by
  have hbit0 : (pre ++ tokBits UCTok.and ++ suf)[pre.length + 0]? = some true := by
    rw [read_mid pre (tokBits UCTok.and) suf 0 (by simp [tokBits])]; rfl
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true; rw [hin]; exact hbit0
  have hs1 : tagStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 17), false, Dir.N, dir1R) := by rw [hc]; simp [tagStep, hr0]
  have hc1 : (run scanTagM 1 c).state = (1 : Fin 17) := by
    show (stepCfg scanTagM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run scanTagM 1 c).inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length + 1⟩ := by
    show (stepCfg scanTagM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hw1 : (run scanTagM 1 c).work.left = [] := by
    show (stepCfg scanTagM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hbit1 : (pre ++ tokBits UCTok.and ++ suf)[pre.length + 1]? = some true := by
    rw [read_mid pre (tokBits UCTok.and) suf 1 (by simp [tokBits])]; rfl
  have hr1 : (fun i => InTape.read ((run scanTagM 1 c).inputs i)) 1 = some true := by
    show InTape.read ((run scanTagM 1 c).inputs 1) = some true; rw [hi1]; exact hbit1
  have hs2 : tagStep (run scanTagM 1 c).state
        (fun i => InTape.read ((run scanTagM 1 c).inputs i)) (run scanTagM 1 c).work.cell
      = ((2 : Fin 17), false, Dir.N, dir1R) := by rw [hc1]; simp [tagStep, hr1]
  have hc2 : (run scanTagM 2 c).state = (2 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hi2 : (run scanTagM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length + 2⟩ := by
    show (stepCfg scanTagM (run scanTagM 1 c)).inputs 1 = _; simp only [stepCfg]; rw [hs2]
    show InTape.move ((run scanTagM 1 c).inputs 1) Dir.R = _; rw [hi1]; rfl
  have hw2 : (run scanTagM 2 c).work.left = [] := by
    show (stepCfg scanTagM (run scanTagM 1 c)).work.left = _; simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.write, hw1]
  have hbit2 : (pre ++ tokBits UCTok.and ++ suf)[pre.length + 2]? = some false := by
    rw [read_mid pre (tokBits UCTok.and) suf 2 (by simp [tokBits])]; rfl
  have hr2 : (fun i => InTape.read ((run scanTagM 2 c).inputs i)) 1 = some false := by
    show InTape.read ((run scanTagM 2 c).inputs 1) = some false; rw [hi2]; exact hbit2
  have hs3 : tagStep (run scanTagM 2 c).state
        (fun i => InTape.read ((run scanTagM 2 c).inputs i)) (run scanTagM 2 c).work.cell
      = ((6 : Fin 17), false, Dir.N, dir1R) := by rw [hc2]; simp [tagStep, hr2]
  have hc3 : (run scanTagM 3 c).state = (6 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 2 c)).state = _; simp only [stepCfg]; rw [hs3]
  have hi3 : (run scanTagM 3 c).inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length + 3⟩ := by
    show (stepCfg scanTagM (run scanTagM 2 c)).inputs 1 = _; simp only [stepCfg]; rw [hs3]
    show InTape.move ((run scanTagM 2 c).inputs 1) Dir.R = _; rw [hi2]; rfl
  have hw3 : (run scanTagM 3 c).work.left = [] := by
    show (stepCfg scanTagM (run scanTagM 2 c)).work.left = _; simp only [stepCfg]; rw [hs3]
    simp [Tape.move, Tape.write, hw2]
  have hs4 : tagStep (run scanTagM 3 c).state
        (fun i => InTape.read ((run scanTagM 3 c).inputs i)) (run scanTagM 3 c).work.cell
      = ((9 : Fin 17), false, Dir.L, fun _ => Dir.N) := by rw [hc3]; rfl
  have hc4 : (run scanTagM 4 c).state = (9 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 3 c)).state = _; simp only [stepCfg]; rw [hs4]
  have hw4 : (run scanTagM 4 c).work.left = [] := by
    show (stepCfg scanTagM (run scanTagM 3 c)).work.left = _; simp only [stepCfg]; rw [hs4]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hw3]; rfl
  have hcell4 : (run scanTagM 4 c).work.cell = false := by
    show (stepCfg scanTagM (run scanTagM 3 c)).work.cell = false; simp only [stepCfg]; rw [hs4]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hw3]; rfl
  have hs5 : tagStep (run scanTagM 4 c).state
        (fun i => InTape.read ((run scanTagM 4 c).inputs i)) (run scanTagM 4 c).work.cell
      = ((16 : Fin 17), false, Dir.N, fun _ => Dir.N) := by rw [hc4, hcell4]; rfl
  have hc5 : (run scanTagM 5 c).state = (16 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 4 c)).state = _; simp only [stepCfg]; rw [hs5]
  refine ⟨hc5, ?_⟩
  show scanTagM.accept (run scanTagM 5 c).state = false
  rw [hc5]; decide

/-- Underflow, `or`: 5 steps to the reject state. -/
theorem scanTagM_underflow_or (pre suf : BinStr) (c : Config 2 scanTagM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length⟩)
    (hw : c.work.left = []) :
    (run scanTagM 5 c).state = (16 : Fin 17) ∧
      scanTagM.accept (run scanTagM 5 c).state = false := by
  have hbit0 : (pre ++ tokBits UCTok.or ++ suf)[pre.length + 0]? = some true := by
    rw [read_mid pre (tokBits UCTok.or) suf 0 (by simp [tokBits])]; rfl
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true; rw [hin]; exact hbit0
  have hs1 : tagStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 17), false, Dir.N, dir1R) := by rw [hc]; simp [tagStep, hr0]
  have hc1 : (run scanTagM 1 c).state = (1 : Fin 17) := by
    show (stepCfg scanTagM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run scanTagM 1 c).inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length + 1⟩ := by
    show (stepCfg scanTagM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hw1 : (run scanTagM 1 c).work.left = [] := by
    show (stepCfg scanTagM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hbit1 : (pre ++ tokBits UCTok.or ++ suf)[pre.length + 1]? = some true := by
    rw [read_mid pre (tokBits UCTok.or) suf 1 (by simp [tokBits])]; rfl
  have hr1 : (fun i => InTape.read ((run scanTagM 1 c).inputs i)) 1 = some true := by
    show InTape.read ((run scanTagM 1 c).inputs 1) = some true; rw [hi1]; exact hbit1
  have hs2 : tagStep (run scanTagM 1 c).state
        (fun i => InTape.read ((run scanTagM 1 c).inputs i)) (run scanTagM 1 c).work.cell
      = ((2 : Fin 17), false, Dir.N, dir1R) := by rw [hc1]; simp [tagStep, hr1]
  have hc2 : (run scanTagM 2 c).state = (2 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hi2 : (run scanTagM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length + 2⟩ := by
    show (stepCfg scanTagM (run scanTagM 1 c)).inputs 1 = _; simp only [stepCfg]; rw [hs2]
    show InTape.move ((run scanTagM 1 c).inputs 1) Dir.R = _; rw [hi1]; rfl
  have hw2 : (run scanTagM 2 c).work.left = [] := by
    show (stepCfg scanTagM (run scanTagM 1 c)).work.left = _; simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.write, hw1]
  have hbit2 : (pre ++ tokBits UCTok.or ++ suf)[pre.length + 2]? = some true := by
    rw [read_mid pre (tokBits UCTok.or) suf 2 (by simp [tokBits])]; rfl
  have hr2 : (fun i => InTape.read ((run scanTagM 2 c).inputs i)) 1 = some true := by
    show InTape.read ((run scanTagM 2 c).inputs 1) = some true; rw [hi2]; exact hbit2
  have hs3 : tagStep (run scanTagM 2 c).state
        (fun i => InTape.read ((run scanTagM 2 c).inputs i)) (run scanTagM 2 c).work.cell
      = ((6 : Fin 17), false, Dir.N, dir1R) := by rw [hc2]; simp [tagStep, hr2]
  have hc3 : (run scanTagM 3 c).state = (6 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 2 c)).state = _; simp only [stepCfg]; rw [hs3]
  have hi3 : (run scanTagM 3 c).inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length + 3⟩ := by
    show (stepCfg scanTagM (run scanTagM 2 c)).inputs 1 = _; simp only [stepCfg]; rw [hs3]
    show InTape.move ((run scanTagM 2 c).inputs 1) Dir.R = _; rw [hi2]; rfl
  have hw3 : (run scanTagM 3 c).work.left = [] := by
    show (stepCfg scanTagM (run scanTagM 2 c)).work.left = _; simp only [stepCfg]; rw [hs3]
    simp [Tape.move, Tape.write, hw2]
  have hs4 : tagStep (run scanTagM 3 c).state
        (fun i => InTape.read ((run scanTagM 3 c).inputs i)) (run scanTagM 3 c).work.cell
      = ((9 : Fin 17), false, Dir.L, fun _ => Dir.N) := by rw [hc3]; rfl
  have hc4 : (run scanTagM 4 c).state = (9 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 3 c)).state = _; simp only [stepCfg]; rw [hs4]
  have hw4 : (run scanTagM 4 c).work.left = [] := by
    show (stepCfg scanTagM (run scanTagM 3 c)).work.left = _; simp only [stepCfg]; rw [hs4]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hw3]; rfl
  have hcell4 : (run scanTagM 4 c).work.cell = false := by
    show (stepCfg scanTagM (run scanTagM 3 c)).work.cell = false; simp only [stepCfg]; rw [hs4]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hw3]; rfl
  have hs5 : tagStep (run scanTagM 4 c).state
        (fun i => InTape.read ((run scanTagM 4 c).inputs i)) (run scanTagM 4 c).work.cell
      = ((16 : Fin 17), false, Dir.N, fun _ => Dir.N) := by rw [hc4, hcell4]; rfl
  have hc5 : (run scanTagM 5 c).state = (16 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM 4 c)).state = _; simp only [stepCfg]; rw [hs5]
  refine ⟨hc5, ?_⟩
  show scanTagM.accept (run scanTagM 5 c).state = false
  rw [hc5]; decide

/-- Underflow during an `inp` index loop: state `3`, offset `r`, empty stack. -/
def TagIdxInvU (pre suf : BinStr) (i r : Nat) (c : Config 2 scanTagM) : Prop :=
  c.state = (3 : Fin 17) ∧
    c.inputs 1 = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + 1 + r⟩ ∧
    c.work.left = []

/-- Underflow, `inp`: `i + 4` steps to the reject state (the index is skipped,
then the empty-stack check rejects). -/
theorem scanTagM_underflow_inp (i : Nat) (pre suf : BinStr) (c : Config 2 scanTagM)
    (hc : c.state = 0)
    (hin : c.inputs 1 = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length⟩)
    (hw : c.work.left = []) :
    (run scanTagM (i + 4) c).state = (16 : Fin 17) ∧
      scanTagM.accept (run scanTagM (i + 4) c).state = false := by
  have hbit0 : (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 0]? = some false := by
    rw [read_mid pre (tokBits (UCTok.inp i)) suf 0 (by rw [tokBits_inp_len]; omega)]; rfl
  have hr0 : (fun j : Fin 2 => InTape.read (c.inputs j)) 1 = some false := by
    show InTape.read (c.inputs 1) = some false; rw [hin]; exact hbit0
  have hs1 : tagStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
      = ((3 : Fin 17), false, Dir.N, dir1R) := by rw [hc]; simp [tagStep, hr0]
  have hc1 : (run scanTagM 1 c).state = (3 : Fin 17) := by
    show (stepCfg scanTagM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run scanTagM 1 c).inputs 1 = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + 1 + 0⟩ := by
    show (stepCfg scanTagM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hw1 : (run scanTagM 1 c).work.left = [] := by
    show (stepCfg scanTagM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have idx_step : ∀ r, r < i → TagIdxInvU pre suf i r
      (run scanTagM r (run scanTagM 1 c)) → TagIdxInvU pre suf i (r + 1) (run scanTagM (r + 1) (run scanTagM 1 c)) := by
    intro r hr h
    obtain ⟨hst, hidx, hwl⟩ := h
    have hbit : (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 1 + r]? = some true :=
      inp_true_read pre suf i r hr
    have hr1 : (fun j => InTape.read ((run scanTagM r (run scanTagM 1 c)).inputs j)) 1 = some true := by
      show InTape.read ((run scanTagM r (run scanTagM 1 c)).inputs 1) = some true
      rw [hidx]; exact hbit
    have hs : tagStep (run scanTagM r (run scanTagM 1 c)).state
          (fun j => InTape.read ((run scanTagM r (run scanTagM 1 c)).inputs j))
          (run scanTagM r (run scanTagM 1 c)).work.cell
        = ((3 : Fin 17), false, Dir.N, dir1R) := by
      rw [hst]; simp [tagStep, hr1]
    refine ⟨?_, ?_, ?_⟩
    · show (stepCfg scanTagM (run scanTagM r (run scanTagM 1 c))).state = (3 : Fin 17)
      simp only [stepCfg]; rw [hs]
    · show (stepCfg scanTagM (run scanTagM r (run scanTagM 1 c))).inputs 1 = _
      simp only [stepCfg]; rw [hs]
      show InTape.move ((run scanTagM r (run scanTagM 1 c)).inputs 1) Dir.R = _
      rw [hidx]
      show ({ data := pre ++ tokBits (UCTok.inp i) ++ suf, pos := pre.length + 1 + r } : InTape).move Dir.R
        = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + 1 + (r + 1)⟩
      simp only [InTape.move, InTape.moveR]
      congr 1
    · show (stepCfg scanTagM (run scanTagM r (run scanTagM 1 c))).work.left = _
      simp only [stepCfg]; rw [hs]
      simp [Tape.move, Tape.write, hwl]
  have idx_run : ∀ r, r ≤ i → TagIdxInvU pre suf i r (run scanTagM r (run scanTagM 1 c)) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨hc1, hi1, hw1⟩
    | succ r ih =>
        intro hr
        show TagIdxInvU pre suf i (r + 1) (run scanTagM (r + 1) (run scanTagM 1 c))
        exact idx_step r (by omega) (ih (by omega))
  obtain ⟨hstI, hidxI, hwlI⟩ := idx_run i (Nat.le_refl i)
  have hbitI : (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 1 + i]? = some false :=
    inp_false_read pre suf i
  have hrI : (fun j => InTape.read ((run scanTagM i (run scanTagM 1 c)).inputs j)) 1 = some false := by
    show InTape.read ((run scanTagM i (run scanTagM 1 c)).inputs 1) = some false
    rw [hidxI]; exact hbitI
  have hsI : tagStep (run scanTagM i (run scanTagM 1 c)).state
        (fun j => InTape.read ((run scanTagM i (run scanTagM 1 c)).inputs j))
        (run scanTagM i (run scanTagM 1 c)).work.cell
      = ((4 : Fin 17), false, Dir.N, dir1R) := by rw [hstI]; simp [tagStep, hrI]
  have hrunDec : run scanTagM (i + 2) c = run scanTagM 1 (run scanTagM i (run scanTagM 1 c)) := by
    rw [show i + 2 = 1 + (i + 1) by omega, run_add]; rfl
  have hDecState : (run scanTagM (i + 2) c).state = (4 : Fin 17) := by
    rw [hrunDec]; show (stepCfg scanTagM (run scanTagM i (run scanTagM 1 c))).state = _
    simp only [stepCfg]; rw [hsI]
  have hDecWl : (run scanTagM (i + 2) c).work.left = [] := by
    rw [hrunDec]; show (stepCfg scanTagM (run scanTagM i (run scanTagM 1 c))).work.left = _
    simp only [stepCfg]; rw [hsI]
    simp [Tape.move, Tape.write, hwlI]
  have hsD : tagStep (run scanTagM (i + 2) c).state
        (fun j => InTape.read ((run scanTagM (i + 2) c).inputs j))
        (run scanTagM (i + 2) c).work.cell
      = ((7 : Fin 17), false, Dir.L, fun _ => Dir.N) := by rw [hDecState]; rfl
  have hDec2State : (run scanTagM (i + 3) c).state = (7 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM (i + 2) c)).state = _
    simp only [stepCfg]; rw [hsD]
  have hDec2Wl : (run scanTagM (i + 3) c).work.left = [] := by
    show (stepCfg scanTagM (run scanTagM (i + 2) c)).work.left = _
    simp only [stepCfg]; rw [hsD]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hDecWl]; rfl
  have hDec2Cell : (run scanTagM (i + 3) c).work.cell = false := by
    show (stepCfg scanTagM (run scanTagM (i + 2) c)).work.cell = false
    simp only [stepCfg]; rw [hsD]
    simp only [Tape.move, Tape.moveL, Tape.write]; rw [hDecWl]; rfl
  have hsC : tagStep (run scanTagM (i + 3) c).state
        (fun j => InTape.read ((run scanTagM (i + 3) c).inputs j))
        (run scanTagM (i + 3) c).work.cell
      = ((16 : Fin 17), false, Dir.N, fun _ => Dir.N) := by rw [hDec2State, hDec2Cell]; rfl
  have hCState : (run scanTagM (i + 4) c).state = (16 : Fin 17) := by
    show (stepCfg scanTagM (run scanTagM (i + 3) c)).state = _
    simp only [stepCfg]; rw [hsC]
  refine ⟨hCState, ?_⟩
  show scanTagM.accept (run scanTagM (i + 4) c).state = false
  rw [hCState]; decide


/-! ## The iteration and the full verdict -/

/-- Total steps of a token list. -/
def tagSum (ts : List UCTok) : Nat := (ts.map tagSteps).sum

theorem tagSum_cons (t : UCTok) (ts : List UCTok) :
    tagSum (t :: ts) = tagSteps t + tagSum ts := by simp [tagSum]

/-- Underflow step count of one token. -/
def tagUnderSteps : UCTok → Nat
  | .inp i => i + 4
  | .not   => 4
  | .and   => 5
  | .or    => 5

/-- **Underflow of any token.**  From the read state with an empty stack, the
machine reaches the reject state in `tagUnderSteps t` steps. -/
theorem scanTagM_underflow_token (t : UCTok) (pre suf : BinStr) (c : Config 2 scanTagM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ tokBits t ++ suf, pre.length⟩)
    (hw : c.work.left = []) :
    (run scanTagM (tagUnderSteps t) c).state = (16 : Fin 17) ∧
      scanTagM.accept (run scanTagM (tagUnderSteps t) c).state = false := by
  cases t with
  | inp i => exact scanTagM_underflow_inp i pre suf c hc hin hw
  | not => exact scanTagM_underflow_not pre suf c hc hin hw
  | and => exact scanTagM_underflow_and pre suf c hc hin hw
  | or => exact scanTagM_underflow_or pre suf c hc hin hw

/-- **The iteration invariant.**  From the read state at the start of
`pre ++ encToks rest`, with counter `p`, the accept bit after `tagSum rest + 3`
steps is `machineVerdict rest p`. -/
theorem scanTagM_verdict_gen (rest : List UCTok) :
    ∀ (p : Nat) (pre : BinStr) (c : Config 2 scanTagM),
      c.state = 0 →
      c.inputs 1 = ⟨pre ++ encToks rest, pre.length⟩ →
      c.work.left = List.replicate p true →
      scanTagM.accept (run scanTagM (tagSum rest + 3) c).state
        = machineVerdict rest p := by
  induction rest with
  | nil =>
      intro p pre c hc hin hw
      have h0none : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = none := by
        show InTape.read (c.inputs 1) = none
        rw [hin]
        rw [show encToks ([] : List UCTok) = [] from rfl, List.append_nil]
        exact List.getElem?_eq_none (by simp)
      show scanTagM.accept (run scanTagM (tagSum [] + 3) c).state = machineVerdict [] p
      show scanTagM.accept (run scanTagM 3 c).state = machineVerdict [] p
      rw [scanTagM_end c hc h0none p hw]
      by_cases hp : p = 0
      · rw [if_pos hp]
        show scanTagM.accept (15 : Fin 17) = machineVerdict [] p
        have h1 : scanTagM.accept (15 : Fin 17) = true := by decide
        have h2 : machineVerdict [] p = true := by
          rw [show machineVerdict [] p = decide (p = 0) from rfl]; simp [hp]
        rw [h1, h2]
      · rw [if_neg hp]
        show scanTagM.accept (16 : Fin 17) = machineVerdict [] p
        have h1 : scanTagM.accept (16 : Fin 17) = false := by decide
        have h2 : machineVerdict [] p = false := by
          rw [show machineVerdict [] p = decide (p = 0) from rfl]; simp [hp]
        rw [h1, h2]
  | cons t ts ih =>
      intro p pre c hc hin hw
      have hin' : c.inputs 1 = ⟨pre ++ tokBits t ++ encToks ts, pre.length⟩ := by
        rw [hin]; simp [encToks, List.append_assoc]
      by_cases hp : p = 0
      · have hleft : c.work.left = [] := by rw [hw, hp]; rfl
        have hu := scanTagM_underflow_token t pre (encToks ts) c hc hin' hleft
        have hhalt : scanTagM.isHalt (run scanTagM (tagUnderSteps t) c).state = true := by
          rw [hu.1]; decide
        show scanTagM.accept (run scanTagM (tagSum (t :: ts) + 3) c).state = machineVerdict (t :: ts) p
        rw [hp]
        show scanTagM.accept (run scanTagM (tagSum (t :: ts) + 3) c).state = machineVerdict (t :: ts) 0
        rw [show machineVerdict (t :: ts) 0 = false by simp [machineVerdict]]
        have hle : tagUnderSteps t ≤ tagSum (t :: ts) + 3 := by
          rw [tagSum_cons]
          cases t <;> simp [tagUnderSteps, tagSteps] <;> omega
        rw [show tagSum (t :: ts) + 3
              = tagUnderSteps t + (tagSum (t :: ts) + 3 - tagUnderSteps t) by omega]
        rw [Absorbing.accept_stable scanTagM_absorbing c (tagUnderSteps t) hhalt
          (tagSum (t :: ts) + 3 - tagUnderSteps t)]
        exact hu.2
      · have hpk : 1 ≤ p := Nat.pos_of_ne_zero hp
        have htok := scanTagM_token t pre (encToks ts) p hpk c hc hin' hw
        have hc' : (run scanTagM (tagSteps t) c).state = (0 : Fin 17) := htok.1
        have hi' : (run scanTagM (tagSteps t) c).inputs 1
            = ⟨(pre ++ tokBits t) ++ encToks ts, (pre ++ tokBits t).length⟩ := by
          rw [htok.2.1, List.length_append]
        have hw' : (run scanTagM (tagSteps t) c).work.left
            = List.replicate (p - 1 + tokArity t) true := htok.2.2
        have hIH := ih (p - 1 + tokArity t) (pre ++ tokBits t) (run scanTagM (tagSteps t) c)
          hc' hi' hw'
        show scanTagM.accept (run scanTagM (tagSum (t :: ts) + 3) c).state = machineVerdict (t :: ts) p
        rw [show machineVerdict (t :: ts) p = machineVerdict ts (p - 1 + tokArity t) by
              simp only [machineVerdict, if_neg hp]]
        rw [tagSum_cons, Nat.add_assoc, run_add]
        exact hIH

/-- The starting configuration of the scan on `encToks ts`. -/
def tagStart (ts : List UCTok) : Config 2 scanTagM :=
  { state := (0 : Fin 17)
    inputs := fun i => if i = 0 then ⟨[], 0⟩ else ⟨encToks ts, 0⟩
    work := (⟨[true], false, []⟩ : Tape) }

/-- **The scan's acceptance at the horizon.**  On `encToks ts`, after `tagSum ts + 3` steps
the accept bit is `decide (runPend ts 1 = some 0)`.  The proof fixes the halting state per branch
(`scanTagM_end`, the underflow lemmas), but the `isHalt` conjunct is not exported here. -/
theorem TagScanVerdict :
    ∀ ts : List UCTok,
      scanTagM.accept (run scanTagM (tagSum ts + 3) (tagStart ts)).state
        = decide (runPend ts 1 = some 0) := by
  intro ts
  have hgen := scanTagM_verdict_gen ts 1 [] (tagStart ts) rfl (by rfl) (by rfl)
  rw [machineVerdict_eq ts 1] at hgen
  simpa [tagSum, tagStart] using hgen

/-- **Machine verdict is the arity-stack verdict.** -/
theorem scanTagM_verdict_eq_runToks (ts : List UCTok) :
    scanTagM.accept (run scanTagM (tagSum ts + 3) (tagStart ts)).state
      = decide (runToks ts [1] = some []) := by
  rw [TagScanVerdict ts]
  have hiff := runPend_one_iff ts
  by_cases h : runPend ts 1 = some 0
  · have h' : runToks ts [1] = some [] := hiff.mp h
    simp [h, h']
  · have h' : ¬ (runToks ts [1] = some []) := fun hh => h (hiff.mpr hh)
    simp [h, h']

/-! ### Axiom footprints (verdict) -/

#print axioms scanTagM_end
#print axioms scanTagM_underflow_not
#print axioms scanTagM_underflow_and
#print axioms scanTagM_underflow_or
#print axioms scanTagM_underflow_inp
#print axioms scanTagM_underflow_token
#print axioms scanTagM_verdict_gen
#print axioms TagScanVerdict
#print axioms scanTagM_verdict_eq_runToks

end PVNP
