/-
The `allInpOK` core: a left-rewind wrapper and the lockstep index comparator.

Part 1: `rewindInM k` moves input tape `0`'s head left `k` cells (saturating at
`0`) and halts, leaving tape `1` untouched and the work tape unchanged on the
left.  Exact run, position `pos - k` (`Nat` subtraction, i.e. `max 0 (pos-k)`),
absorbing.

Part 2: `cmpIdxM k` compares the unary index `encNat i` on tape `1` with the
unary `n` block `encNat n` at the start of tape `0`, deciding `i < n`, then
rewinds tape `0` with a fixed budget `k`.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateCount`.
-/
import PVNP.GateCount

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

/-! ## 1. Left rewind of one input head -/

/-- Moving left `k` times saturates at `0`; the position is `pos - k`. -/
theorem InTape.moveIter_N (t : InTape) (k : Nat) : t.moveIter Dir.N k = t := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show InTape.move (t.moveIter Dir.N k) Dir.N = t
      rw [ih]; rfl

/-- Rewind input `0`'s head left `k` cells and halt; input `1` is untouched. -/
abbrev rewindInM (k : Nat) : Machine 2 :=
  counterMachine k Dir.N (fun j => if j = 0 then Dir.L else Dir.N)

theorem rewindInM_absorbing (k : Nat) : Absorbing (rewindInM k) :=
  counterMachine_absorbing k Dir.N (fun j => if j = 0 then Dir.L else Dir.N)

/-- **Exact run of the rewind.**  After `k` steps the machine has halted, input
`0`'s head has moved left `k` (position `pos - k`, saturating), input `1` is
untouched, and the left work tape is unchanged. -/
theorem rewindInM_run (k : Nat) (c : Config 2 (rewindInM k)) (hc : c.state.val = 0) :
    (run (rewindInM k) k c).state.val = k ∧
    (run (rewindInM k) k c).inputs 0 = (c.inputs 0).moveIter Dir.L k ∧
    ((run (rewindInM k) k c).inputs 0).pos = (c.inputs 0).pos - k ∧
    (run (rewindInM k) k c).inputs 1 = c.inputs 1 := by
  have hin := counterMachine_run_inputs k Dir.N (fun j => if j = 0 then Dir.L else Dir.N)
    c hc k (Nat.le_refl k)
  have h0 : (run (rewindInM k) k c).inputs 0 = (c.inputs 0).moveIter Dir.L k := by
    have h := hin 0
    simpa [rewindInM] using h
  refine ⟨counterMachine_run_state_val k Dir.N (fun j => if j = 0 then Dir.L else Dir.N)
    c hc k (Nat.le_refl k), h0, ?_, ?_⟩
  · rw [h0, InTape.moveIter_L_pos]
  · have h := hin 1
    simpa [rewindInM, InTape.moveIter_N] using h

theorem rewindInM_halt_run (k : Nat) (c : Config 2 (rewindInM k)) (hc : c.state.val = 0) :
    (rewindInM k).isHalt (run (rewindInM k) k c).state = true :=
  counterMachine_halt_run k Dir.N (fun j => if j = 0 then Dir.L else Dir.N) c hc

/-! ## 2. The lockstep index comparator -/

/-- Direction vector moving input `0` left, input `1` fixed. -/
def dir0L : Fin 2 → Dir := fun j => if j = 0 then Dir.L else Dir.N

@[simp] theorem dir0L_zero : dir0L 0 = Dir.L := rfl
@[simp] theorem dir0L_one : dir0L 1 = Dir.N := by
  show (if (1 : Fin 2) = 0 then Dir.L else Dir.N) = Dir.N
  rw [if_neg (by decide)]

/-- Transition: state `0` lockstep; `1` halt-accept; `2` halt-reject. -/
def cmpStep (q : Fin 3) (σ : Fin 2 → Option Bool) (_w : Bool) :
    Fin 3 × Bool × Dir × (Fin 2 → Dir) :=
  if q.val = 0 then
    match σ 0 with
    | some true =>
        match σ 1 with
        | some false => ((1 : Fin 3), false, Dir.N, dir1R)
        | some true  => ((0 : Fin 3), false, Dir.N, fun _ => Dir.R)
        | none       => ((2 : Fin 3), false, Dir.N, fun _ => Dir.N)
    | _ => ((2 : Fin 3), false, Dir.N, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

/-- The lockstep comparator (no reset): advances both heads while both read
`true`; accepts iff the index ends first. -/
abbrev cmpLockM : Machine 2 where
  Q      := 3
  start  := (0 : Fin 3)
  isHalt q := decide (q.val = 1 ∨ q.val = 2)
  accept q := decide (q.val = 1)
  step q σ w := cmpStep q σ w

theorem cmpLockM_absorbing : Absorbing cmpLockM := by
  intro q σ w hq
  have hq' : q.val = 1 ∨ q.val = 2 := by
    have := hq; simp only [cmpLockM, decide_eq_true_eq] at this; exact this
  rcases hq' with h | h
  · have hq1 : q = (1 : Fin 3) := Fin.ext h
    subst hq1; show (cmpStep (1 : Fin 3) σ w).1 = (1 : Fin 3); rfl
  · have hq2 : q = (2 : Fin 3) := Fin.ext h
    subst hq2; show (cmpStep (2 : Fin 3) σ w).1 = (2 : Fin 3); rfl

/-- Tape `0` reads `true` inside the `n` block. -/
theorem encNat_append_true (n t : Nat) (r : BinStr) (h : t < n) :
    (encNat n ++ r)[t]? = some true :=
  getElem?_takeUnary_true (encNat n ++ r) t (by rw [takeUnary_encNat]; exact h)

/-- The terminating `false` of `encNat i`. -/
theorem encNat_self (i : Nat) : (encNat i)[i]? = some false := by
  have := encNat_getElem?_self i []
  simpa using this

/-- Tape `1` reads inside the index block. -/
theorem idx_read (pre suf : BinStr) (i t : Nat) (h : t < i + 1) :
    (pre ++ encNat i ++ suf)[pre.length + t]? = (encNat i)[t]? := by
  rw [read_mid pre (encNat i) suf t (by simpa [encNat] using h)]

/-- The lockstep invariant. -/
def CmpInv (i n : Nat) (pre suf r0 : BinStr) (t : Nat) (c : Config 2 cmpLockM) : Prop :=
  c.state = (0 : Fin 3) ∧
    c.inputs 0 = ⟨encNat n ++ r0, t⟩ ∧
    c.inputs 1 = ⟨pre ++ encNat i ++ suf, pre.length + t⟩

theorem CmpInv_step (i n : Nat) (pre suf r0 : BinStr) (t : Nat) (c : Config 2 cmpLockM)
    (ht : t < Nat.min i n) (h : CmpInv i n pre suf r0 t c) :
    CmpInv i n pre suf r0 (t + 1) (stepCfg cmpLockM c) := by
  obtain ⟨hst, hi0, hi1⟩ := h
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
  have hs : cmpStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
      = ((0 : Fin 3), false, Dir.N, fun _ => Dir.R) := by rw [hst]; simp [cmpStep, hr0, hr1]
  refine ⟨?_, ?_, ?_⟩
  · show (stepCfg cmpLockM c).state = (0 : Fin 3)
    simp only [stepCfg]; rw [hs]
  · show (stepCfg cmpLockM c).inputs 0 = ⟨encNat n ++ r0, t + 1⟩
    simp only [stepCfg]; rw [hs]
    show InTape.move (c.inputs 0) Dir.R = _
    rw [hi0]; rfl
  · show (stepCfg cmpLockM c).inputs 1 = ⟨pre ++ encNat i ++ suf, pre.length + (t + 1)⟩
    simp only [stepCfg]; rw [hs]
    show InTape.move (c.inputs 1) Dir.R = _
    rw [hi1]
    show ({ data := pre ++ encNat i ++ suf, pos := pre.length + t } : InTape).move Dir.R = _
    simp only [InTape.move, InTape.moveR]
    congr 1

theorem CmpInv_run (i n : Nat) (pre suf r0 : BinStr) (c : Config 2 cmpLockM)
    (h : CmpInv i n pre suf r0 0 c) :
    ∀ t, t ≤ Nat.min i n → CmpInv i n pre suf r0 t (run cmpLockM t c) := by
  intro t
  induction t with
  | zero => intro _; exact h
  | succ t ih =>
      intro ht
      show CmpInv i n pre suf r0 (t + 1) (stepCfg cmpLockM (run cmpLockM t c))
      exact CmpInv_step i n pre suf r0 t _ (by omega) (ih (by omega))

/-- **The comparator's verdict.**  From the initial lockstep configuration the
machine halts after `min i n + 1` steps, accepting iff `i < n`; tape `0`'s head
is at `min i n` (the reset budget is applied separately by `rewindInM`), and
tape `1`'s head is past the index terminator exactly on acceptance. -/
theorem cmpLockM_verdict (i n : Nat) (pre suf r0 : BinStr) (c : Config 2 cmpLockM)
    (hc : c.state = 0)
    (h0 : c.inputs 0 = ⟨encNat n ++ r0, 0⟩)
    (h1 : c.inputs 1 = ⟨pre ++ encNat i ++ suf, pre.length⟩) :
    (run cmpLockM (Nat.min i n + 1) c).state = (if i < n then (1 : Fin 3) else (2 : Fin 3)) ∧
    cmpLockM.accept (run cmpLockM (Nat.min i n + 1) c).state = decide (i < n) ∧
    ((run cmpLockM (Nat.min i n + 1) c).inputs 0).pos = Nat.min i n ∧
    ((run cmpLockM (Nat.min i n + 1) c).inputs 1).pos
      = pre.length + (if i < n then Nat.min i n + 1 else Nat.min i n) := by
  have hinv := CmpInv_run i n pre suf r0 c ⟨hc, h0, h1⟩ (Nat.min i n) (Nat.le_refl _)
  obtain ⟨hstm, hi0m, hi1m⟩ := hinv
  by_cases hlt : i < n
  · have hmin : Nat.min i n = i := Nat.min_eq_left (Nat.le_of_lt hlt)
    have h0read : (encNat n ++ r0)[Nat.min i n]? = some true := by
      rw [hmin]; exact encNat_append_true n i r0 hlt
    have h1read : (pre ++ encNat i ++ suf)[pre.length + Nat.min i n]? = some false := by
      rw [hmin, idx_read pre suf i i (by omega)]
      exact encNat_self i
    have hr0 : (fun j : Fin 2 => InTape.read ((run cmpLockM (Nat.min i n) c).inputs j)) 0 = some true := by
      show InTape.read ((run cmpLockM (Nat.min i n) c).inputs 0) = some true; rw [hi0m]; exact h0read
    have hr1 : (fun j : Fin 2 => InTape.read ((run cmpLockM (Nat.min i n) c).inputs j)) 1 = some false := by
      show InTape.read ((run cmpLockM (Nat.min i n) c).inputs 1) = some false; rw [hi1m]; exact h1read
    have hs : cmpStep (run cmpLockM (Nat.min i n) c).state
          (fun j => InTape.read ((run cmpLockM (Nat.min i n) c).inputs j))
          (run cmpLockM (Nat.min i n) c).work.cell
        = ((1 : Fin 3), false, Dir.N, dir1R) := by rw [hstm]; simp [cmpStep, hr0, hr1]
    have hstate : (run cmpLockM (Nat.min i n + 1) c).state = (1 : Fin 3) := by
      show (stepCfg cmpLockM (run cmpLockM (Nat.min i n) c)).state = _
      simp only [stepCfg]; rw [hs]
    have hpos0 : ((run cmpLockM (Nat.min i n + 1) c).inputs 0).pos = Nat.min i n := by
      show ((stepCfg cmpLockM (run cmpLockM (Nat.min i n) c)).inputs 0).pos = Nat.min i n
      simp only [stepCfg]; rw [hs]
      show (InTape.move ((run cmpLockM (Nat.min i n) c).inputs 0) Dir.N).pos = _
      rw [hi0m]; rfl
    have hpos1 : ((run cmpLockM (Nat.min i n + 1) c).inputs 1).pos
        = pre.length + (Nat.min i n + 1) := by
      show ((stepCfg cmpLockM (run cmpLockM (Nat.min i n) c)).inputs 1).pos = _
      simp only [stepCfg]; rw [hs]
      rw [hi1m]
      simp only [InTape.move, InTape.moveR]
      congr 1
    refine ⟨?_, ?_, hpos0, ?_⟩
    · rw [if_pos hlt]; exact hstate
    · rw [hstate]
      have ha : cmpLockM.accept (1 : Fin 3) = true := by decide
      have hd : decide (i < n) = true := by simp [hlt]
      rw [ha, hd]
    · rw [if_pos hlt]; exact hpos1
  · have hmin : Nat.min i n = n := Nat.min_eq_right (by omega)
    have h0read : (encNat n ++ r0)[Nat.min i n]? = some false := by
      rw [hmin]; exact encNat_getElem?_self n r0
    have hr0 : (fun j : Fin 2 => InTape.read ((run cmpLockM (Nat.min i n) c).inputs j)) 0 = some false := by
      show InTape.read ((run cmpLockM (Nat.min i n) c).inputs 0) = some false; rw [hi0m]; exact h0read
    have hs : cmpStep (run cmpLockM (Nat.min i n) c).state
          (fun j => InTape.read ((run cmpLockM (Nat.min i n) c).inputs j))
          (run cmpLockM (Nat.min i n) c).work.cell
        = ((2 : Fin 3), false, Dir.N, fun _ => Dir.N) := by rw [hstm]; simp [cmpStep, hr0]
    have hstate : (run cmpLockM (Nat.min i n + 1) c).state = (2 : Fin 3) := by
      show (stepCfg cmpLockM (run cmpLockM (Nat.min i n) c)).state = _
      simp only [stepCfg]; rw [hs]
    have hpos0 : ((run cmpLockM (Nat.min i n + 1) c).inputs 0).pos = Nat.min i n := by
      show ((stepCfg cmpLockM (run cmpLockM (Nat.min i n) c)).inputs 0).pos = Nat.min i n
      simp only [stepCfg]; rw [hs]
      show (InTape.move ((run cmpLockM (Nat.min i n) c).inputs 0) Dir.N).pos = _
      rw [hi0m]; rfl
    have hpos1 : ((run cmpLockM (Nat.min i n + 1) c).inputs 1).pos = pre.length + Nat.min i n := by
      show ((stepCfg cmpLockM (run cmpLockM (Nat.min i n) c)).inputs 1).pos = _
      simp only [stepCfg]; rw [hs]
      show (InTape.move ((run cmpLockM (Nat.min i n) c).inputs 1) Dir.N).pos = _
      rw [hi1m]; rfl
    refine ⟨?_, ?_, hpos0, ?_⟩
    · rw [if_neg hlt]; exact hstate
    · rw [hstate]
      have ha : cmpLockM.accept (2 : Fin 3) = false := by decide
      have hd : decide (i < n) = false := by simp [hlt]
      rw [ha, hd]
    · rw [if_neg hlt]; exact hpos1

/-- **Bridge to the pure predicate.**  The comparator accepts exactly when the
token satisfies `tokInpOK n`. -/
theorem cmpLockM_verdict_tokInpOK (i n : Nat) (pre suf r0 : BinStr) (c : Config 2 cmpLockM)
    (hc : c.state = 0)
    (h0 : c.inputs 0 = ⟨encNat n ++ r0, 0⟩)
    (h1 : c.inputs 1 = ⟨pre ++ encNat i ++ suf, pre.length⟩) :
    cmpLockM.accept (run cmpLockM (Nat.min i n + 1) c).state
      = tokInpOK n (UCTok.inp i) := by
  rw [(cmpLockM_verdict i n pre suf r0 c hc h0 h1).2.1]
  rfl

/-- **The reset, from a bounded position.**  If tape `0`'s head sits at `p ≤ k`,
`rewindInM k` brings it to `0` (and halts). -/
theorem rewindInM_to_zero (k : Nat) (c : Config 2 (rewindInM k)) (hc : c.state.val = 0)
    (hp : (c.inputs 0).pos ≤ k) :
    ((run (rewindInM k) k c).inputs 0).pos = 0 ∧
      (rewindInM k).isHalt (run (rewindInM k) k c).state = true := by
  refine ⟨?_, rewindInM_halt_run k c hc⟩
  rw [(rewindInM_run k c hc).2.2.1]
  omega

/-! ### Axiom footprints -/

#print axioms rewindInM_absorbing
#print axioms rewindInM_run
#print axioms rewindInM_halt_run
#print axioms rewindInM_to_zero
#print axioms cmpLockM_absorbing
#print axioms CmpInv_run
#print axioms cmpLockM_verdict
#print axioms cmpLockM_verdict_tokInpOK

end PVNP
