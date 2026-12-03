/-
The gate counter: `countGateM`.

Reads tag bits from tape `1` (as `scanTagM` does) and emits one `true` on the
work tape per **gate** token (`not`, `and`, `or`); an `inp i` token consumes its
tag and unary index without emitting.  The emitted run extends the same work-tape
run as the stack: from `left = replicate p true` the machine ends with
`left = replicate (p + countGate ts) true`.

Tags: `inp i = false :: encNat i`, `not = [true,false]`,
`and = [true,true,false]`, `or = [true,true,true]`.  Steps per token equal the
token bit length, so a whole list takes `|encToks ts|` steps; one final step at
the exhausted input halts accepting.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateTag`.
-/
import PVNP.GateTag

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

@[simp] theorem fin6_val_0 : ((0 : Fin 6)).val = 0 := rfl
@[simp] theorem fin6_val_1 : ((1 : Fin 6)).val = 1 := rfl
@[simp] theorem fin6_val_2 : ((2 : Fin 6)).val = 2 := rfl
@[simp] theorem fin6_val_3 : ((3 : Fin 6)).val = 3 := rfl
@[simp] theorem fin6_val_4 : ((4 : Fin 6)).val = 4 := rfl
@[simp] theorem fin6_val_5 : ((5 : Fin 6)).val = 5 := rfl

/-! ## The counter machine -/

/-- Transition of the gate counter.  States: `0` first bit; `1` second; `2`
third; `3` input-index loop; `4` halt-accept; `5` halt-reject. -/
def countStep (q : Fin 6) (σ : Fin 2 → Option Bool) (_w : Bool) :
    Fin 6 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 =>
      match σ 1 with
      | none       => ((4 : Fin 6), false, Dir.N, fun _ => Dir.N)
      | some false => ((3 : Fin 6), false, Dir.N, dir1R)
      | some true  => ((1 : Fin 6), false, Dir.N, dir1R)
  | 1 =>
      match σ 1 with
      | none       => ((5 : Fin 6), false, Dir.N, fun _ => Dir.N)
      | some false => ((0 : Fin 6), true, Dir.R, dir1R)
      | some true  => ((2 : Fin 6), false, Dir.N, dir1R)
  | 2 =>
      match σ 1 with
      | none       => ((5 : Fin 6), false, Dir.N, fun _ => Dir.N)
      | some false => ((0 : Fin 6), true, Dir.R, dir1R)
      | some true  => ((0 : Fin 6), true, Dir.R, dir1R)
  | 3 =>
      match σ 1 with
      | none       => ((5 : Fin 6), false, Dir.N, fun _ => Dir.N)
      | some true  => ((3 : Fin 6), false, Dir.N, dir1R)
      | some false => ((0 : Fin 6), false, Dir.N, dir1R)
  | 4 => (q, false, Dir.N, fun _ => Dir.N)
  | _ => (q, false, Dir.N, fun _ => Dir.N)

/-- The gate counter. -/
abbrev countGateM : Machine 2 where
  Q      := 6
  start  := (0 : Fin 6)
  isHalt q := decide (q.val = 4 ∨ q.val = 5)
  accept q := decide (q.val = 4)
  step q σ w := countStep q σ w

theorem countGateM_absorbing : Absorbing countGateM := by
  intro q σ w hq
  have hq' : q.val = 4 ∨ q.val = 5 := by
    have := hq; simp only [countGateM, decide_eq_true_eq] at this; exact this
  rcases hq' with h | h
  · have hq4 : q = (4 : Fin 6) := Fin.ext h
    subst hq4
    show (countStep (4 : Fin 6) σ w).1 = (4 : Fin 6)
    rfl
  · have hq5 : q = (5 : Fin 6) := Fin.ext h
    subst hq5
    show (countStep (5 : Fin 6) σ w).1 = (5 : Fin 6)
    rfl

/-! ## Per-token cycles -/

/-- One `not`: 2 steps, one emission. -/
theorem countGateM_not (pre suf : BinStr) (p : Nat) (c : Config 2 countGateM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run countGateM 2 c).state = (0 : Fin 6) ∧
    (run countGateM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length + 2⟩ ∧
    (run countGateM 2 c).work.left = List.replicate (p + 1) true := by
  have hbit0 : (pre ++ tokBits UCTok.not ++ suf)[pre.length + 0]? = some true := by
    rw [read_mid pre (tokBits UCTok.not) suf 0 (by simp [tokBits])]; rfl
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true; rw [hin]; exact hbit0
  have hs1 : countStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 6), false, Dir.N, dir1R) := by rw [hc]; simp [countStep, hr0]
  have hc1 : (run countGateM 1 c).state = (1 : Fin 6) := by
    show (stepCfg countGateM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run countGateM 1 c).inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length + 1⟩ := by
    show (stepCfg countGateM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hw1 : (run countGateM 1 c).work.left = List.replicate p true := by
    show (stepCfg countGateM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hbit1 : (pre ++ tokBits UCTok.not ++ suf)[pre.length + 1]? = some false := by
    rw [read_mid pre (tokBits UCTok.not) suf 1 (by simp [tokBits])]; rfl
  have hr1 : (fun i => InTape.read ((run countGateM 1 c).inputs i)) 1 = some false := by
    show InTape.read ((run countGateM 1 c).inputs 1) = some false; rw [hi1]; exact hbit1
  have hs2 : countStep (run countGateM 1 c).state
        (fun i => InTape.read ((run countGateM 1 c).inputs i)) (run countGateM 1 c).work.cell
      = ((0 : Fin 6), true, Dir.R, dir1R) := by rw [hc1]; simp [countStep, hr1]
  have hc2 : (run countGateM 2 c).state = (0 : Fin 6) := by
    show (stepCfg countGateM (run countGateM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hi2 : (run countGateM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.not ++ suf, pre.length + 2⟩ := by
    show (stepCfg countGateM (run countGateM 1 c)).inputs 1 = _; simp only [stepCfg]; rw [hs2]
    show InTape.move ((run countGateM 1 c).inputs 1) Dir.R = _; rw [hi1]; rfl
  have hw2 : (run countGateM 2 c).work.left = List.replicate (p + 1) true := by
    show (stepCfg countGateM (run countGateM 1 c)).work.left = _
    simp only [stepCfg]; rw [hs2]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw1, List.replicate_succ]
  exact ⟨hc2, hi2, hw2⟩

/-- One `and`: 3 steps, one emission. -/
theorem countGateM_and (pre suf : BinStr) (p : Nat) (c : Config 2 countGateM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run countGateM 3 c).state = (0 : Fin 6) ∧
    (run countGateM 3 c).inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length + 3⟩ ∧
    (run countGateM 3 c).work.left = List.replicate (p + 1) true := by
  have hbit0 : (pre ++ tokBits UCTok.and ++ suf)[pre.length + 0]? = some true := by
    rw [read_mid pre (tokBits UCTok.and) suf 0 (by simp [tokBits])]; rfl
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true; rw [hin]; exact hbit0
  have hs1 : countStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 6), false, Dir.N, dir1R) := by rw [hc]; simp [countStep, hr0]
  have hc1 : (run countGateM 1 c).state = (1 : Fin 6) := by
    show (stepCfg countGateM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run countGateM 1 c).inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length + 1⟩ := by
    show (stepCfg countGateM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hw1 : (run countGateM 1 c).work.left = List.replicate p true := by
    show (stepCfg countGateM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hbit1 : (pre ++ tokBits UCTok.and ++ suf)[pre.length + 1]? = some true := by
    rw [read_mid pre (tokBits UCTok.and) suf 1 (by simp [tokBits])]; rfl
  have hr1 : (fun i => InTape.read ((run countGateM 1 c).inputs i)) 1 = some true := by
    show InTape.read ((run countGateM 1 c).inputs 1) = some true; rw [hi1]; exact hbit1
  have hs2 : countStep (run countGateM 1 c).state
        (fun i => InTape.read ((run countGateM 1 c).inputs i)) (run countGateM 1 c).work.cell
      = ((2 : Fin 6), false, Dir.N, dir1R) := by rw [hc1]; simp [countStep, hr1]
  have hc2 : (run countGateM 2 c).state = (2 : Fin 6) := by
    show (stepCfg countGateM (run countGateM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hi2 : (run countGateM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length + 2⟩ := by
    show (stepCfg countGateM (run countGateM 1 c)).inputs 1 = _; simp only [stepCfg]; rw [hs2]
    show InTape.move ((run countGateM 1 c).inputs 1) Dir.R = _; rw [hi1]; rfl
  have hw2 : (run countGateM 2 c).work.left = List.replicate p true := by
    show (stepCfg countGateM (run countGateM 1 c)).work.left = _; simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.write, hw1]
  have hbit2 : (pre ++ tokBits UCTok.and ++ suf)[pre.length + 2]? = some false := by
    rw [read_mid pre (tokBits UCTok.and) suf 2 (by simp [tokBits])]; rfl
  have hr2 : (fun i => InTape.read ((run countGateM 2 c).inputs i)) 1 = some false := by
    show InTape.read ((run countGateM 2 c).inputs 1) = some false; rw [hi2]; exact hbit2
  have hs3 : countStep (run countGateM 2 c).state
        (fun i => InTape.read ((run countGateM 2 c).inputs i)) (run countGateM 2 c).work.cell
      = ((0 : Fin 6), true, Dir.R, dir1R) := by rw [hc2]; simp [countStep, hr2]
  have hc3 : (run countGateM 3 c).state = (0 : Fin 6) := by
    show (stepCfg countGateM (run countGateM 2 c)).state = _; simp only [stepCfg]; rw [hs3]
  have hi3 : (run countGateM 3 c).inputs 1 = ⟨pre ++ tokBits UCTok.and ++ suf, pre.length + 3⟩ := by
    show (stepCfg countGateM (run countGateM 2 c)).inputs 1 = _; simp only [stepCfg]; rw [hs3]
    show InTape.move ((run countGateM 2 c).inputs 1) Dir.R = _; rw [hi2]; rfl
  have hw3 : (run countGateM 3 c).work.left = List.replicate (p + 1) true := by
    show (stepCfg countGateM (run countGateM 2 c)).work.left = _
    simp only [stepCfg]; rw [hs3]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw2, List.replicate_succ]
  exact ⟨hc3, hi3, hw3⟩

/-- One `or`: 3 steps, one emission (third bit is `true`). -/
theorem countGateM_or (pre suf : BinStr) (p : Nat) (c : Config 2 countGateM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run countGateM 3 c).state = (0 : Fin 6) ∧
    (run countGateM 3 c).inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length + 3⟩ ∧
    (run countGateM 3 c).work.left = List.replicate (p + 1) true := by
  have hbit0 : (pre ++ tokBits UCTok.or ++ suf)[pre.length + 0]? = some true := by
    rw [read_mid pre (tokBits UCTok.or) suf 0 (by simp [tokBits])]; rfl
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true; rw [hin]; exact hbit0
  have hs1 : countStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 6), false, Dir.N, dir1R) := by rw [hc]; simp [countStep, hr0]
  have hc1 : (run countGateM 1 c).state = (1 : Fin 6) := by
    show (stepCfg countGateM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run countGateM 1 c).inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length + 1⟩ := by
    show (stepCfg countGateM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hw1 : (run countGateM 1 c).work.left = List.replicate p true := by
    show (stepCfg countGateM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hbit1 : (pre ++ tokBits UCTok.or ++ suf)[pre.length + 1]? = some true := by
    rw [read_mid pre (tokBits UCTok.or) suf 1 (by simp [tokBits])]; rfl
  have hr1 : (fun i => InTape.read ((run countGateM 1 c).inputs i)) 1 = some true := by
    show InTape.read ((run countGateM 1 c).inputs 1) = some true; rw [hi1]; exact hbit1
  have hs2 : countStep (run countGateM 1 c).state
        (fun i => InTape.read ((run countGateM 1 c).inputs i)) (run countGateM 1 c).work.cell
      = ((2 : Fin 6), false, Dir.N, dir1R) := by rw [hc1]; simp [countStep, hr1]
  have hc2 : (run countGateM 2 c).state = (2 : Fin 6) := by
    show (stepCfg countGateM (run countGateM 1 c)).state = _; simp only [stepCfg]; rw [hs2]
  have hi2 : (run countGateM 2 c).inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length + 2⟩ := by
    show (stepCfg countGateM (run countGateM 1 c)).inputs 1 = _; simp only [stepCfg]; rw [hs2]
    show InTape.move ((run countGateM 1 c).inputs 1) Dir.R = _; rw [hi1]; rfl
  have hw2 : (run countGateM 2 c).work.left = List.replicate p true := by
    show (stepCfg countGateM (run countGateM 1 c)).work.left = _; simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.write, hw1]
  have hbit2 : (pre ++ tokBits UCTok.or ++ suf)[pre.length + 2]? = some true := by
    rw [read_mid pre (tokBits UCTok.or) suf 2 (by simp [tokBits])]; rfl
  have hr2 : (fun i => InTape.read ((run countGateM 2 c).inputs i)) 1 = some true := by
    show InTape.read ((run countGateM 2 c).inputs 1) = some true; rw [hi2]; exact hbit2
  have hs3 : countStep (run countGateM 2 c).state
        (fun i => InTape.read ((run countGateM 2 c).inputs i)) (run countGateM 2 c).work.cell
      = ((0 : Fin 6), true, Dir.R, dir1R) := by rw [hc2]; simp [countStep, hr2]
  have hc3 : (run countGateM 3 c).state = (0 : Fin 6) := by
    show (stepCfg countGateM (run countGateM 2 c)).state = _; simp only [stepCfg]; rw [hs3]
  have hi3 : (run countGateM 3 c).inputs 1 = ⟨pre ++ tokBits UCTok.or ++ suf, pre.length + 3⟩ := by
    show (stepCfg countGateM (run countGateM 2 c)).inputs 1 = _; simp only [stepCfg]; rw [hs3]
    show InTape.move ((run countGateM 2 c).inputs 1) Dir.R = _; rw [hi2]; rfl
  have hw3 : (run countGateM 3 c).work.left = List.replicate (p + 1) true := by
    show (stepCfg countGateM (run countGateM 2 c)).work.left = _
    simp only [stepCfg]; rw [hs3]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw2, List.replicate_succ]
  exact ⟨hc3, hi3, hw3⟩

/-- The index-loop invariant for `inp`: state `3`, offset `r`, counter unchanged. -/
def CountIdxInv (pre suf : BinStr) (i p r : Nat) (c : Config 2 countGateM) : Prop :=
  c.state = (3 : Fin 6) ∧
    c.inputs 1 = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + 1 + r⟩ ∧
    c.work.left = List.replicate p true

/-- One `inp i`: `i + 2` steps, no emission. -/
theorem countGateM_inp (i : Nat) (pre suf : BinStr) (p : Nat) (c : Config 2 countGateM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run countGateM (i + 2) c).state = (0 : Fin 6) ∧
    (run countGateM (i + 2) c).inputs 1
      = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + (i + 2)⟩ ∧
    (run countGateM (i + 2) c).work.left = List.replicate p true := by
  have hbit0 : (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 0]? = some false := by
    rw [read_mid pre (tokBits (UCTok.inp i)) suf 0 (by rw [tokBits_inp_len]; omega)]; rfl
  have hr0 : (fun j : Fin 2 => InTape.read (c.inputs j)) 1 = some false := by
    show InTape.read (c.inputs 1) = some false; rw [hin]; exact hbit0
  have hs1 : countStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
      = ((3 : Fin 6), false, Dir.N, dir1R) := by rw [hc]; simp [countStep, hr0]
  have hc1 : (run countGateM 1 c).state = (3 : Fin 6) := by
    show (stepCfg countGateM c).state = _; simp only [stepCfg]; rw [hs1]
  have hi1 : (run countGateM 1 c).inputs 1 = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + 1 + 0⟩ := by
    show (stepCfg countGateM c).inputs 1 = _; simp only [stepCfg]; rw [hs1]
    show InTape.move (c.inputs 1) Dir.R = _; rw [hin]; rfl
  have hw1 : (run countGateM 1 c).work.left = List.replicate p true := by
    show (stepCfg countGateM c).work.left = _; simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have idx_step : ∀ r, r < i → CountIdxInv pre suf i p r
      (run countGateM r (run countGateM 1 c)) →
      CountIdxInv pre suf i p (r + 1) (run countGateM (r + 1) (run countGateM 1 c)) := by
    intro r hr h
    obtain ⟨hst, hidx, hwl⟩ := h
    have hbit : (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 1 + r]? = some true :=
      inp_true_read pre suf i r hr
    have hr1 : (fun j => InTape.read ((run countGateM r (run countGateM 1 c)).inputs j)) 1 = some true := by
      show InTape.read ((run countGateM r (run countGateM 1 c)).inputs 1) = some true
      rw [hidx]; exact hbit
    have hs : countStep (run countGateM r (run countGateM 1 c)).state
          (fun j => InTape.read ((run countGateM r (run countGateM 1 c)).inputs j))
          (run countGateM r (run countGateM 1 c)).work.cell
        = ((3 : Fin 6), false, Dir.N, dir1R) := by rw [hst]; simp [countStep, hr1]
    refine ⟨?_, ?_, ?_⟩
    · show (stepCfg countGateM (run countGateM r (run countGateM 1 c))).state = (3 : Fin 6)
      simp only [stepCfg]; rw [hs]
    · show (stepCfg countGateM (run countGateM r (run countGateM 1 c))).inputs 1 = _
      simp only [stepCfg]; rw [hs]
      show InTape.move ((run countGateM r (run countGateM 1 c)).inputs 1) Dir.R = _
      rw [hidx]
      show ({ data := pre ++ tokBits (UCTok.inp i) ++ suf, pos := pre.length + 1 + r } : InTape).move Dir.R
        = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + 1 + (r + 1)⟩
      simp only [InTape.move, InTape.moveR]
      congr 1
    · show (stepCfg countGateM (run countGateM r (run countGateM 1 c))).work.left = _
      simp only [stepCfg]; rw [hs]
      simp [Tape.move, Tape.write, hwl]
  have idx_run : ∀ r, r ≤ i → CountIdxInv pre suf i p r (run countGateM r (run countGateM 1 c)) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨hc1, hi1, hw1⟩
    | succ r ih =>
        intro hr
        show CountIdxInv pre suf i p (r + 1) (run countGateM (r + 1) (run countGateM 1 c))
        exact idx_step r (by omega) (ih (by omega))
  obtain ⟨hstI, hidxI, hwlI⟩ := idx_run i (Nat.le_refl i)
  have hbitI : (pre ++ tokBits (UCTok.inp i) ++ suf)[pre.length + 1 + i]? = some false :=
    inp_false_read pre suf i
  have hrI : (fun j => InTape.read ((run countGateM i (run countGateM 1 c)).inputs j)) 1 = some false := by
    show InTape.read ((run countGateM i (run countGateM 1 c)).inputs 1) = some false
    rw [hidxI]; exact hbitI
  have hsI : countStep (run countGateM i (run countGateM 1 c)).state
        (fun j => InTape.read ((run countGateM i (run countGateM 1 c)).inputs j))
        (run countGateM i (run countGateM 1 c)).work.cell
      = ((0 : Fin 6), false, Dir.N, dir1R) := by rw [hstI]; simp [countStep, hrI]
  have hrunEnd : run countGateM (i + 2) c = run countGateM 1 (run countGateM i (run countGateM 1 c)) := by
    rw [show i + 2 = 1 + (i + 1) by omega, run_add]; rfl
  have hEndState : (run countGateM (i + 2) c).state = (0 : Fin 6) := by
    rw [hrunEnd]; show (stepCfg countGateM (run countGateM i (run countGateM 1 c))).state = _
    simp only [stepCfg]; rw [hsI]
  have hEndIn : (run countGateM (i + 2) c).inputs 1
      = ⟨pre ++ tokBits (UCTok.inp i) ++ suf, pre.length + 1 + (i + 1)⟩ := by
    rw [hrunEnd]; show (stepCfg countGateM (run countGateM i (run countGateM 1 c))).inputs 1 = _
    simp only [stepCfg]; rw [hsI]
    show InTape.move ((run countGateM i (run countGateM 1 c)).inputs 1) Dir.R = _
    rw [hidxI]
    show ({ data := pre ++ tokBits (UCTok.inp i) ++ suf, pos := pre.length + 1 + i } : InTape).move Dir.R = _
    simp only [InTape.move, InTape.moveR]
    congr 1
  have hEndWl : (run countGateM (i + 2) c).work.left = List.replicate p true := by
    rw [hrunEnd]; show (stepCfg countGateM (run countGateM i (run countGateM 1 c))).work.left = _
    simp only [stepCfg]; rw [hsI]
    simp [Tape.move, Tape.write, hwlI]
  refine ⟨hEndState, ?_, hEndWl⟩
  rw [hEndIn]
  congr 1
  omega

/-- Steps of one token = its bit length. -/
def countSteps (t : UCTok) : Nat := (tokBits t).length

/-- **The unified per-token cycle.**  One token: back to the read state after
`countSteps t` steps, input advanced by `|tokBits t|`, and one emission iff the
token is a gate. -/
theorem countGateM_token (t : UCTok) (pre suf : BinStr) (p : Nat) (c : Config 2 countGateM)
    (hc : c.state = 0) (hin : c.inputs 1 = ⟨pre ++ tokBits t ++ suf, pre.length⟩)
    (hw : c.work.left = List.replicate p true) :
    (run countGateM (countSteps t) c).state = (0 : Fin 6) ∧
    (run countGateM (countSteps t) c).inputs 1
      = ⟨pre ++ tokBits t ++ suf, pre.length + (tokBits t).length⟩ ∧
    (run countGateM (countSteps t) c).work.left
      = List.replicate (p + (if tokIsGate t then 1 else 0)) true := by
  cases t with
  | inp i =>
      simpa [countSteps, tokBits_inp_len, tokIsGate] using countGateM_inp i pre suf p c hc hin hw
  | not =>
      simpa [countSteps, tokBits, tokIsGate] using countGateM_not pre suf p c hc hin hw
  | and =>
      simpa [countSteps, tokBits, tokIsGate] using countGateM_and pre suf p c hc hin hw
  | or =>
      simpa [countSteps, tokBits, tokIsGate] using countGateM_or pre suf p c hc hin hw

/-- Total steps over a token list. -/
def countLen (ts : List UCTok) : Nat := (ts.map countSteps).sum

theorem countLen_cons (t : UCTok) (ts : List UCTok) :
    countLen (t :: ts) = countSteps t + countLen ts := by simp [countLen]

theorem countLen_eq_encToks (ts : List UCTok) : countLen ts = (encToks ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      have ih' : (List.map countSteps ts).sum = (encToks ts).length := by
        rw [← ih]; rfl
      simp [countLen, encToks, countSteps, ih']

/-- **The list run.**  From the read state at `pre ++ encToks rest` with counter
`p`, after `countLen rest` steps the machine is back in the read state, the
input is advanced by `countLen rest`, and the work run has length
`p + countGate rest`. -/
theorem countGateM_run (rest : List UCTok) :
    ∀ (p : Nat) (pre : BinStr) (c : Config 2 countGateM),
      c.state = 0 →
      c.inputs 1 = ⟨pre ++ encToks rest, pre.length⟩ →
      c.work.left = List.replicate p true →
      (run countGateM (countLen rest) c).state = (0 : Fin 6) ∧
      (run countGateM (countLen rest) c).inputs 1
        = ⟨pre ++ encToks rest, pre.length + countLen rest⟩ ∧
      (run countGateM (countLen rest) c).work.left
        = List.replicate (p + countGate rest) true := by
  induction rest with
  | nil =>
      intro p pre c hc hin hw
      refine ⟨?_, ?_, ?_⟩
      · show (run countGateM (countLen ([] : List UCTok)) c).state = (0 : Fin 6)
        rw [show countLen ([] : List UCTok) = 0 from rfl]
        show c.state = (0 : Fin 6); exact hc
      · show (run countGateM (countLen ([] : List UCTok)) c).inputs 1 = _
        rw [show countLen ([] : List UCTok) = 0 from rfl]
        show c.inputs 1 = ⟨pre ++ encToks ([] : List UCTok), pre.length + countLen ([] : List UCTok)⟩
        rw [hin]
        simp [countLen, encToks, List.append_nil]
      · show (run countGateM (countLen ([] : List UCTok)) c).work.left = _
        rw [show countLen ([] : List UCTok) = 0 from rfl]
        show c.work.left = List.replicate (p + countGate ([] : List UCTok)) true
        rw [hw]; simp [countGate]
  | cons t ts ih =>
      intro p pre c hc hin hw
      have hin' : c.inputs 1 = ⟨pre ++ tokBits t ++ encToks ts, pre.length⟩ := by
        rw [hin]; simp [encToks, List.append_assoc]
      have htok := countGateM_token t pre (encToks ts) p c hc hin' hw
      have hc1 : (run countGateM (countSteps t) c).state = (0 : Fin 6) := htok.1
      have hi1 : (run countGateM (countSteps t) c).inputs 1
          = ⟨(pre ++ tokBits t) ++ encToks ts, (pre ++ tokBits t).length⟩ := by
        rw [htok.2.1, List.length_append]
      have hw1 : (run countGateM (countSteps t) c).work.left
          = List.replicate (p + (if tokIsGate t then 1 else 0)) true := htok.2.2
      have hIH := ih (p + (if tokIsGate t then 1 else 0)) (pre ++ tokBits t)
        (run countGateM (countSteps t) c) hc1 hi1 hw1
      have hcount : countGate (t :: ts) = (if tokIsGate t then 1 else 0) + countGate ts := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [countLen_cons, run_add]; exact hIH.1
      · rw [countLen_cons, run_add, hIH.2.1]
        simp only [InTape.mk.injEq]
        refine ⟨?_, ?_⟩
        · rw [show encToks (t :: ts) = tokBits t ++ encToks ts from rfl, List.append_assoc]
        · rw [List.length_append, show countSteps t = (tokBits t).length from rfl]
          omega
      · rw [countLen_cons, run_add, hIH.2.2, hcount]
        congr 1
        omega

/-- The list run with the explicit `|encToks rest|` time. -/
theorem countGateM_run_encToks (rest : List UCTok) :
    ∀ (p : Nat) (pre : BinStr) (c : Config 2 countGateM),
      c.state = 0 →
      c.inputs 1 = ⟨pre ++ encToks rest, pre.length⟩ →
      c.work.left = List.replicate p true →
      (run countGateM (encToks rest).length c).state = (0 : Fin 6) ∧
      (run countGateM (encToks rest).length c).inputs 1
        = ⟨pre ++ encToks rest, pre.length + (encToks rest).length⟩ ∧
      (run countGateM (encToks rest).length c).work.left
        = List.replicate (p + countGate rest) true := by
  intro p pre c hc hin hw
  simpa [countLen_eq_encToks rest] using countGateM_run rest p pre c hc hin hw

/-- **Halt.**  At the read state with the input exhausted, one step reaches the
halting accept state. -/
theorem countGateM_halt (c : Config 2 countGateM) (hc : c.state = 0)
    (h0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = none) :
    (run countGateM 1 c).state = (4 : Fin 6) ∧
      countGateM.accept (run countGateM 1 c).state = true := by
  have hs : countStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((4 : Fin 6), false, Dir.N, fun _ => Dir.N) := by rw [hc]; simp [countStep, h0]
  have hc1 : (run countGateM 1 c).state = (4 : Fin 6) := by
    show (stepCfg countGateM c).state = _; simp only [stepCfg]; rw [hs]
  refine ⟨hc1, ?_⟩
  show countGateM.accept (run countGateM 1 c).state = true
  rw [hc1]; decide

/-- The starting configuration of the counter on `encToks ts`. -/
def countStart (ts : List UCTok) : Config 2 countGateM :=
  { state := (0 : Fin 6)
    inputs := fun i => if i = 0 then ⟨[], 0⟩ else ⟨encToks ts, 0⟩
    work := Tape.blank }

/-- **The gate counter on `encToks ts`.**  After `|encToks ts| + 1` steps the
machine has halted accepting, the work tape holds exactly `countGate ts` `true`s,
and tape 1's head is at the end of the token region. -/
theorem countGateM_run_start (ts : List UCTok) :
    (run countGateM ((encToks ts).length + 1) (countStart ts)).state = (4 : Fin 6) ∧
    countGateM.accept (run countGateM ((encToks ts).length + 1) (countStart ts)).state = true ∧
    (run countGateM ((encToks ts).length + 1) (countStart ts)).inputs 1
      = ⟨encToks ts, (encToks ts).length⟩ ∧
    (run countGateM ((encToks ts).length + 1) (countStart ts)).work.left
      = List.replicate (countGate ts) true := by
  have hrun := countGateM_run_encToks ts 0 [] (countStart ts) rfl (by rfl) (by rfl)
  have hstate : (run countGateM (encToks ts).length (countStart ts)).state = (0 : Fin 6) := hrun.1
  have hin1 : (run countGateM (encToks ts).length (countStart ts)).inputs 1
      = ⟨encToks ts, (encToks ts).length⟩ := by
    rw [hrun.2.1]; simp
  have hw1 : (run countGateM (encToks ts).length (countStart ts)).work.left
      = List.replicate (countGate ts) true := by
    rw [hrun.2.2]; simp
  have h0 : (fun i : Fin 2 => InTape.read ((run countGateM (encToks ts).length (countStart ts)).inputs i)) 1 = none := by
    show InTape.read ((run countGateM (encToks ts).length (countStart ts)).inputs 1) = none
    rw [hin1]
    exact List.getElem?_eq_none (by simp)
  have hhalt := countGateM_halt (run countGateM (encToks ts).length (countStart ts)) hstate h0
  have hsH : countStep (run countGateM (encToks ts).length (countStart ts)).state
      (fun i => InTape.read ((run countGateM (encToks ts).length (countStart ts)).inputs i))
      (run countGateM (encToks ts).length (countStart ts)).work.cell
      = ((4 : Fin 6), false, Dir.N, fun _ => Dir.N) := by
    rw [hstate]; simp [countStep, h0]
  have hInH : (run countGateM 1 (run countGateM (encToks ts).length (countStart ts))).inputs 1
      = (run countGateM (encToks ts).length (countStart ts)).inputs 1 := by
    show (stepCfg countGateM (run countGateM (encToks ts).length (countStart ts))).inputs 1 = _
    simp only [stepCfg]; rw [hsH]; rfl
  have hWkH : (run countGateM 1 (run countGateM (encToks ts).length (countStart ts))).work.left
      = (run countGateM (encToks ts).length (countStart ts)).work.left := by
    show (stepCfg countGateM (run countGateM (encToks ts).length (countStart ts))).work.left = _
    simp only [stepCfg]; rw [hsH]; simp [Tape.move, Tape.write]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [run_add]; exact hhalt.1
  · rw [run_add]; exact hhalt.2
  · rw [run_add, hInH]; exact hin1
  · rw [run_add, hWkH]; exact hw1

/-! ### Axiom footprints -/

#print axioms countGateM_absorbing
#print axioms countGateM_not
#print axioms countGateM_and
#print axioms countGateM_or
#print axioms countGateM_inp
#print axioms countGateM_token
#print axioms countLen_eq_encToks
#print axioms countGateM_run
#print axioms countGateM_run_encToks
#print axioms countGateM_halt
#print axioms countGateM_run_start

end PVNP
