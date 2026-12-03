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

/-! ## 3. Self-timed comparator with reset -/

/-- Transition of `cmpResetM`.  States: `0` lockstep (emitting a `true` per
advance); `1` accept-probe; `2` accept-probe check; `3` accept move tape 0;
`4` halt-accept; `5,6,7,8` the reject counterparts. -/
def cmpResetStep (q : Fin 9) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 9 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 =>
      match σ 0 with
      | some true =>
          match σ 1 with
          | some true  => ((0 : Fin 9), true, Dir.R, fun _ => Dir.R)
          | some false => ((1 : Fin 9), false, Dir.N, dir1R)
          | none       => ((5 : Fin 9), false, Dir.N, fun _ => Dir.N)
      | _ => ((5 : Fin 9), false, Dir.N, fun _ => Dir.N)
  | 1 => ((2 : Fin 9), false, Dir.L, fun _ => Dir.N)
  | 2 => (if w then (3 : Fin 9) else (4 : Fin 9), false, Dir.N, fun _ => Dir.N)
  | 3 => ((1 : Fin 9), false, Dir.N, dir0L)
  | 4 => (q, false, Dir.N, fun _ => Dir.N)
  | 5 => ((6 : Fin 9), false, Dir.L, fun _ => Dir.N)
  | 6 => (if w then (7 : Fin 9) else (8 : Fin 9), false, Dir.N, fun _ => Dir.N)
  | 7 => ((5 : Fin 9), false, Dir.N, dir0L)
  | _ => (q, false, Dir.N, fun _ => Dir.N)

/-- The self-timed comparator. -/
abbrev cmpResetM : Machine 2 where
  Q      := 9
  start  := (0 : Fin 9)
  isHalt q := decide (q.val = 4 ∨ q.val = 8)
  accept q := decide (q.val = 4)
  step q σ w := cmpResetStep q σ w

theorem cmpResetM_absorbing : Absorbing cmpResetM := by
  intro q σ w hq
  have hq' : q.val = 4 ∨ q.val = 8 := by
    have := hq; simp only [cmpResetM, decide_eq_true_eq] at this; exact this
  rcases hq' with h | h
  · have hq4 : q = (4 : Fin 9) := Fin.ext h
    subst hq4; show (cmpResetStep (4 : Fin 9) σ w).1 = (4 : Fin 9); rfl
  · have hq8 : q = (8 : Fin 9) := Fin.ext h
    subst hq8; show (cmpResetStep (8 : Fin 9) σ w).1 = (8 : Fin 9); rfl

/-- Lockstep invariant with the unary advance count. -/
def CmpInv2 (i n : Nat) (pre suf r0 : BinStr) (t : Nat) (c : Config 2 cmpResetM) : Prop :=
  c.state = (0 : Fin 9) ∧
    c.inputs 0 = ⟨encNat n ++ r0, t⟩ ∧
    c.inputs 1 = ⟨pre ++ encNat i ++ suf, pre.length + t⟩ ∧
    c.work.left = List.replicate t true

theorem CmpInv2_step (i n : Nat) (pre suf r0 : BinStr) (t : Nat) (c : Config 2 cmpResetM)
    (ht : t < Nat.min i n) (h : CmpInv2 i n pre suf r0 t c) :
    CmpInv2 i n pre suf r0 (t + 1) (stepCfg cmpResetM c) := by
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
  have hs : cmpResetStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
      = ((0 : Fin 9), true, Dir.R, fun _ => Dir.R) := by rw [hst]; simp [cmpResetStep, hr0, hr1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (stepCfg cmpResetM c).state = (0 : Fin 9)
    simp only [stepCfg]; rw [hs]
  · show (stepCfg cmpResetM c).inputs 0 = ⟨encNat n ++ r0, t + 1⟩
    simp only [stepCfg]; rw [hs]
    show InTape.move (c.inputs 0) Dir.R = _
    rw [hi0]; rfl
  · show (stepCfg cmpResetM c).inputs 1 = ⟨pre ++ encNat i ++ suf, pre.length + (t + 1)⟩
    simp only [stepCfg]; rw [hs]
    show InTape.move (c.inputs 1) Dir.R = _
    rw [hi1]
    show ({ data := pre ++ encNat i ++ suf, pos := pre.length + t } : InTape).move Dir.R = _
    simp only [InTape.move, InTape.moveR]
    congr 1
  · show (stepCfg cmpResetM c).work.left = List.replicate (t + 1) true
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw, List.replicate_succ]

theorem CmpInv2_run (i n : Nat) (pre suf r0 : BinStr) (c : Config 2 cmpResetM)
    (h : CmpInv2 i n pre suf r0 0 c) :
    ∀ t, t ≤ Nat.min i n → CmpInv2 i n pre suf r0 t (run cmpResetM t c) := by
  intro t
  induction t with
  | zero => intro _; exact h
  | succ t ih =>
      intro ht
      show CmpInv2 i n pre suf r0 (t + 1) (stepCfg cmpResetM (run cmpResetM t c))
      exact CmpInv2_step i n pre suf r0 t _ (by omega) (ih (by omega))

/-- **Accept reset.**  From the accept-probe state with `r` emitted `true`s and
tape 0 at position `r`, `3r + 2` steps reach halt-accept with tape 0 at `0`. -/
theorem resetA_run (r : Nat) (c : Config 2 cmpResetM) (hc : c.state = (1 : Fin 9))
    (hw : c.work.left = List.replicate r true) (hpos : (c.inputs 0).pos = r) :
    (run cmpResetM (3 * r + 2) c).state = (4 : Fin 9) ∧
    cmpResetM.accept (run cmpResetM (3 * r + 2) c).state = true ∧
    ((run cmpResetM (3 * r + 2) c).inputs 0).pos = 0 := by
  induction r generalizing c with
  | zero =>
      have hs1 : cmpResetStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
          = ((2 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hc]; rfl
      have hc1 : (run cmpResetM 1 c).state = (2 : Fin 9) := by
        show (stepCfg cmpResetM c).state = _; simp only [stepCfg]; rw [hs1]
      have hw1 : (run cmpResetM 1 c).work.left = [] := by
        show (stepCfg cmpResetM c).work.left = _
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw]; rfl
      have hcell1 : (run cmpResetM 1 c).work.cell = false := by
        show (stepCfg cmpResetM c).work.cell = false
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw]; rfl
      have hs2 : cmpResetStep (run cmpResetM 1 c).state
            (fun j => InTape.read ((run cmpResetM 1 c).inputs j)) (run cmpResetM 1 c).work.cell
          = ((4 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
      have hc2 : (run cmpResetM 2 c).state = (4 : Fin 9) := by
        show (stepCfg cmpResetM (run cmpResetM 1 c)).state = _
        simp only [stepCfg]; rw [hs2]
      have hi1 : (run cmpResetM 1 c).inputs 0 = c.inputs 0 := by
        show (stepCfg cmpResetM c).inputs 0 = _
        simp only [stepCfg]; rw [hs1]
        show InTape.move (c.inputs 0) Dir.N = _
        rfl
      have hpos2 : ((run cmpResetM 2 c).inputs 0).pos = 0 := by
        show ((stepCfg cmpResetM (run cmpResetM 1 c)).inputs 0).pos = 0
        simp only [stepCfg]; rw [hs2]
        show ((run cmpResetM 1 c).inputs 0).pos = 0
        rw [hi1]; exact hpos
      show (run cmpResetM (3 * 0 + 2) c).state = (4 : Fin 9) ∧ _ ∧ _
      refine ⟨?_, ?_, ?_⟩
      · show (run cmpResetM 2 c).state = (4 : Fin 9); exact hc2
      · show cmpResetM.accept (run cmpResetM 2 c).state = true; rw [hc2]; decide
      · show ((run cmpResetM 2 c).inputs 0).pos = 0; exact hpos2
  | succ r ih =>
      -- PA step
      have hs1 : cmpResetStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
          = ((2 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hc]; rfl
      have hc1 : (run cmpResetM 1 c).state = (2 : Fin 9) := by
        show (stepCfg cmpResetM c).state = _; simp only [stepCfg]; rw [hs1]
      have hw1 : (run cmpResetM 1 c).work.left = List.replicate r true := by
        show (stepCfg cmpResetM c).work.left = _
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw, replicate_true_tail]
        rfl
      have hcell1 : (run cmpResetM 1 c).work.cell = true := by
        show (stepCfg cmpResetM c).work.cell = true
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw, replicate_true_headD]
        simp [show 0 < r + 1 by omega]
      have hs2 : cmpResetStep (run cmpResetM 1 c).state
            (fun j => InTape.read ((run cmpResetM 1 c).inputs j)) (run cmpResetM 1 c).work.cell
          = ((3 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
      have hc2 : (run cmpResetM 2 c).state = (3 : Fin 9) := by
        show (stepCfg cmpResetM (run cmpResetM 1 c)).state = _
        simp only [stepCfg]; rw [hs2]
      have hw2 : (run cmpResetM 2 c).work.left = List.replicate r true := by
        show (stepCfg cmpResetM (run cmpResetM 1 c)).work.left = _
        simp only [stepCfg]; rw [hs2]
        simp [Tape.move, Tape.write, hw1]
      have hs3 : cmpResetStep (run cmpResetM 2 c).state
            (fun j => InTape.read ((run cmpResetM 2 c).inputs j)) (run cmpResetM 2 c).work.cell
          = ((1 : Fin 9), false, Dir.N, dir0L) := by rw [hc2]; rfl
      have hc3 : (run cmpResetM 3 c).state = (1 : Fin 9) := by
        show (stepCfg cmpResetM (run cmpResetM 2 c)).state = _
        simp only [stepCfg]; rw [hs3]
      have hw3 : (run cmpResetM 3 c).work.left = List.replicate r true := by
        show (stepCfg cmpResetM (run cmpResetM 2 c)).work.left = _
        simp only [stepCfg]; rw [hs3]
        simp [Tape.move, Tape.write, hw2]
      have hpos3 : ((run cmpResetM 3 c).inputs 0).pos = r := by
        show ((stepCfg cmpResetM (run cmpResetM 2 c)).inputs 0).pos = r
        simp only [stepCfg]; rw [hs3]
        show (InTape.move ((run cmpResetM 2 c).inputs 0) Dir.L).pos = r
        simp only [InTape.move, InTape.moveL]
        have h2 : ((run cmpResetM 2 c).inputs 0).pos = r + 1 := by
          show ((stepCfg cmpResetM (run cmpResetM 1 c)).inputs 0).pos = r + 1
          simp only [stepCfg]; rw [hs2]
          show ((run cmpResetM 1 c).inputs 0).pos = r + 1
          have h1 : ((run cmpResetM 1 c).inputs 0).pos = r + 1 := by
            show ((stepCfg cmpResetM c).inputs 0).pos = r + 1
            simp only [stepCfg]; rw [hs1]
            show (InTape.move (c.inputs 0) Dir.N).pos = r + 1
            show (c.inputs 0).pos = r + 1
            exact hpos
          exact h1
        rw [h2]; omega
      have hIH := ih (run cmpResetM 3 c) hc3 hw3 hpos3
      show (run cmpResetM (3 * (r + 1) + 2) c).state = (4 : Fin 9) ∧ _ ∧ _
      rw [show 3 * (r + 1) + 2 = 3 + (3 * r + 2) by omega, run_add]
      exact hIH

/-- **Reject reset.**  Same with halt-reject and `accept = false`. -/
theorem resetR_run (r : Nat) (c : Config 2 cmpResetM) (hc : c.state = (5 : Fin 9))
    (hw : c.work.left = List.replicate r true) (hpos : (c.inputs 0).pos = r) :
    (run cmpResetM (3 * r + 2) c).state = (8 : Fin 9) ∧
    cmpResetM.accept (run cmpResetM (3 * r + 2) c).state = false ∧
    ((run cmpResetM (3 * r + 2) c).inputs 0).pos = 0 := by
  induction r generalizing c with
  | zero =>
      have hs1 : cmpResetStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
          = ((6 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hc]; rfl
      have hc1 : (run cmpResetM 1 c).state = (6 : Fin 9) := by
        show (stepCfg cmpResetM c).state = _; simp only [stepCfg]; rw [hs1]
      have hw1 : (run cmpResetM 1 c).work.left = [] := by
        show (stepCfg cmpResetM c).work.left = _
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw]; rfl
      have hcell1 : (run cmpResetM 1 c).work.cell = false := by
        show (stepCfg cmpResetM c).work.cell = false
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw]; rfl
      have hs2 : cmpResetStep (run cmpResetM 1 c).state
            (fun j => InTape.read ((run cmpResetM 1 c).inputs j)) (run cmpResetM 1 c).work.cell
          = ((8 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
      have hc2 : (run cmpResetM 2 c).state = (8 : Fin 9) := by
        show (stepCfg cmpResetM (run cmpResetM 1 c)).state = _
        simp only [stepCfg]; rw [hs2]
      have hi1 : (run cmpResetM 1 c).inputs 0 = c.inputs 0 := by
        show (stepCfg cmpResetM c).inputs 0 = _
        simp only [stepCfg]; rw [hs1]
        show InTape.move (c.inputs 0) Dir.N = _
        rfl
      have hpos2 : ((run cmpResetM 2 c).inputs 0).pos = 0 := by
        show ((stepCfg cmpResetM (run cmpResetM 1 c)).inputs 0).pos = 0
        simp only [stepCfg]; rw [hs2]
        show ((run cmpResetM 1 c).inputs 0).pos = 0
        rw [hi1]; exact hpos
      show (run cmpResetM (3 * 0 + 2) c).state = (8 : Fin 9) ∧ _ ∧ _
      refine ⟨?_, ?_, ?_⟩
      · show (run cmpResetM 2 c).state = (8 : Fin 9); exact hc2
      · show cmpResetM.accept (run cmpResetM 2 c).state = false; rw [hc2]; decide
      · show ((run cmpResetM 2 c).inputs 0).pos = 0; exact hpos2
  | succ r ih =>
      have hs1 : cmpResetStep c.state (fun j => InTape.read (c.inputs j)) c.work.cell
          = ((6 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hc]; rfl
      have hc1 : (run cmpResetM 1 c).state = (6 : Fin 9) := by
        show (stepCfg cmpResetM c).state = _; simp only [stepCfg]; rw [hs1]
      have hw1 : (run cmpResetM 1 c).work.left = List.replicate r true := by
        show (stepCfg cmpResetM c).work.left = _
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw, replicate_true_tail]
        rfl
      have hcell1 : (run cmpResetM 1 c).work.cell = true := by
        show (stepCfg cmpResetM c).work.cell = true
        simp only [stepCfg]; rw [hs1]
        simp only [Tape.move, Tape.moveL, Tape.write]
        rw [hw, replicate_true_headD]
        simp [show 0 < r + 1 by omega]
      have hs2 : cmpResetStep (run cmpResetM 1 c).state
            (fun j => InTape.read ((run cmpResetM 1 c).inputs j)) (run cmpResetM 1 c).work.cell
          = ((7 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
      have hc2 : (run cmpResetM 2 c).state = (7 : Fin 9) := by
        show (stepCfg cmpResetM (run cmpResetM 1 c)).state = _
        simp only [stepCfg]; rw [hs2]
      have hw2 : (run cmpResetM 2 c).work.left = List.replicate r true := by
        show (stepCfg cmpResetM (run cmpResetM 1 c)).work.left = _
        simp only [stepCfg]; rw [hs2]
        simp [Tape.move, Tape.write, hw1]
      have hs3 : cmpResetStep (run cmpResetM 2 c).state
            (fun j => InTape.read ((run cmpResetM 2 c).inputs j)) (run cmpResetM 2 c).work.cell
          = ((5 : Fin 9), false, Dir.N, dir0L) := by rw [hc2]; rfl
      have hc3 : (run cmpResetM 3 c).state = (5 : Fin 9) := by
        show (stepCfg cmpResetM (run cmpResetM 2 c)).state = _
        simp only [stepCfg]; rw [hs3]
      have hw3 : (run cmpResetM 3 c).work.left = List.replicate r true := by
        show (stepCfg cmpResetM (run cmpResetM 2 c)).work.left = _
        simp only [stepCfg]; rw [hs3]
        simp [Tape.move, Tape.write, hw2]
      have hpos3 : ((run cmpResetM 3 c).inputs 0).pos = r := by
        show ((stepCfg cmpResetM (run cmpResetM 2 c)).inputs 0).pos = r
        simp only [stepCfg]; rw [hs3]
        show (InTape.move ((run cmpResetM 2 c).inputs 0) Dir.L).pos = r
        simp only [InTape.move, InTape.moveL]
        have h2 : ((run cmpResetM 2 c).inputs 0).pos = r + 1 := by
          show ((stepCfg cmpResetM (run cmpResetM 1 c)).inputs 0).pos = r + 1
          simp only [stepCfg]; rw [hs2]
          show ((run cmpResetM 1 c).inputs 0).pos = r + 1
          have h1 : ((run cmpResetM 1 c).inputs 0).pos = r + 1 := by
            show ((stepCfg cmpResetM c).inputs 0).pos = r + 1
            simp only [stepCfg]; rw [hs1]
            show (InTape.move (c.inputs 0) Dir.N).pos = r + 1
            show (c.inputs 0).pos = r + 1
            exact hpos
          exact h1
        rw [h2]; omega
      have hIH := ih (run cmpResetM 3 c) hc3 hw3 hpos3
      show (run cmpResetM (3 * (r + 1) + 2) c).state = (8 : Fin 9) ∧ _ ∧ _
      rw [show 3 * (r + 1) + 2 = 3 + (3 * r + 2) by omega, run_add]
      exact hIH

/-- **The self-timed comparator's verdict.**  From `⟨encNat n ++ r0, 0⟩` on tape
0 and `⟨pre ++ encNat i ++ suf, pre.length⟩` on tape 1, with a blank work tape,
the machine halts after `4 * min i n + 3` steps, accepting iff `i < n`, with
tape 0's head back at `0` (self-timed reset, no external budget). -/
theorem cmpResetM_verdict (i n : Nat) (pre suf r0 : BinStr) (c : Config 2 cmpResetM)
    (hc : c.state = 0)
    (h0 : c.inputs 0 = ⟨encNat n ++ r0, 0⟩)
    (h1 : c.inputs 1 = ⟨pre ++ encNat i ++ suf, pre.length⟩)
    (hw : c.work.left = []) :
    (run cmpResetM (4 * Nat.min i n + 3) c).state
        = (if i < n then (4 : Fin 9) else (8 : Fin 9)) ∧
    cmpResetM.accept (run cmpResetM (4 * Nat.min i n + 3) c).state = decide (i < n) ∧
    ((run cmpResetM (4 * Nat.min i n + 3) c).inputs 0).pos = 0 := by
  have hinv := CmpInv2_run i n pre suf r0 c ⟨hc, h0, h1, by simpa using hw⟩
    (Nat.min i n) (Nat.le_refl _)
  obtain ⟨hstm, hi0m, hi1m, hwm⟩ := hinv
  by_cases hlt : i < n
  · have hmin : Nat.min i n = i := Nat.min_eq_left (Nat.le_of_lt hlt)
    have h0read : (encNat n ++ r0)[Nat.min i n]? = some true := by
      rw [hmin]; exact encNat_append_true n i r0 hlt
    have h1read : (pre ++ encNat i ++ suf)[pre.length + Nat.min i n]? = some false := by
      rw [hmin, idx_read pre suf i i (by omega)]
      exact encNat_self i
    have hr0 : (fun j : Fin 2 => InTape.read ((run cmpResetM (Nat.min i n) c).inputs j)) 0 = some true := by
      show InTape.read ((run cmpResetM (Nat.min i n) c).inputs 0) = some true; rw [hi0m]; exact h0read
    have hr1 : (fun j : Fin 2 => InTape.read ((run cmpResetM (Nat.min i n) c).inputs j)) 1 = some false := by
      show InTape.read ((run cmpResetM (Nat.min i n) c).inputs 1) = some false; rw [hi1m]; exact h1read
    have hs : cmpResetStep (run cmpResetM (Nat.min i n) c).state
          (fun j => InTape.read ((run cmpResetM (Nat.min i n) c).inputs j))
          (run cmpResetM (Nat.min i n) c).work.cell
        = ((1 : Fin 9), false, Dir.N, dir1R) := by rw [hstm]; simp [cmpResetStep, hr0, hr1]
    have hcA : (stepCfg cmpResetM (run cmpResetM (Nat.min i n) c)).state = (1 : Fin 9) := by
      simp only [stepCfg]; rw [hs]
    have hwA : (stepCfg cmpResetM (run cmpResetM (Nat.min i n) c)).work.left
        = List.replicate (Nat.min i n) true := by
      simp only [stepCfg]; rw [hs]
      simp [Tape.move, Tape.write, hwm]
    have hposA : ((stepCfg cmpResetM (run cmpResetM (Nat.min i n) c)).inputs 0).pos
        = Nat.min i n := by
      show ((stepCfg cmpResetM (run cmpResetM (Nat.min i n) c)).inputs 0).pos = Nat.min i n
      simp only [stepCfg]; rw [hs]
      show (InTape.move ((run cmpResetM (Nat.min i n) c).inputs 0) Dir.N).pos = Nat.min i n
      rw [hi0m]; rfl
    have hreset := resetA_run (Nat.min i n) (stepCfg cmpResetM (run cmpResetM (Nat.min i n) c))
      hcA hwA hposA
    have htime : 4 * Nat.min i n + 3 = Nat.min i n + (1 + (3 * Nat.min i n + 2)) := by omega
    have hrunEq : run cmpResetM (4 * Nat.min i n + 3) c
        = run cmpResetM (3 * Nat.min i n + 2)
            (stepCfg cmpResetM (run cmpResetM (Nat.min i n) c)) := by
      rw [htime, run_add, run_add]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hrunEq, if_pos hlt]; exact hreset.1
    · rw [hrunEq, hreset.2.1]
      have hd : decide (i < n) = true := by simp [hlt]
      rw [hd]
    · rw [hrunEq]; exact hreset.2.2
  · have hmin : Nat.min i n = n := Nat.min_eq_right (by omega)
    have h0read : (encNat n ++ r0)[Nat.min i n]? = some false := by
      rw [hmin]; exact encNat_getElem?_self n r0
    have hr0 : (fun j : Fin 2 => InTape.read ((run cmpResetM (Nat.min i n) c).inputs j)) 0 = some false := by
      show InTape.read ((run cmpResetM (Nat.min i n) c).inputs 0) = some false; rw [hi0m]; exact h0read
    have hs : cmpResetStep (run cmpResetM (Nat.min i n) c).state
          (fun j => InTape.read ((run cmpResetM (Nat.min i n) c).inputs j))
          (run cmpResetM (Nat.min i n) c).work.cell
        = ((5 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hstm]; simp [cmpResetStep, hr0]
    have hcR : (stepCfg cmpResetM (run cmpResetM (Nat.min i n) c)).state = (5 : Fin 9) := by
      simp only [stepCfg]; rw [hs]
    have hwR : (stepCfg cmpResetM (run cmpResetM (Nat.min i n) c)).work.left
        = List.replicate (Nat.min i n) true := by
      simp only [stepCfg]; rw [hs]
      simp [Tape.move, Tape.write, hwm]
    have hposR : ((stepCfg cmpResetM (run cmpResetM (Nat.min i n) c)).inputs 0).pos
        = Nat.min i n := by
      show ((stepCfg cmpResetM (run cmpResetM (Nat.min i n) c)).inputs 0).pos = Nat.min i n
      simp only [stepCfg]; rw [hs]
      show (InTape.move ((run cmpResetM (Nat.min i n) c).inputs 0) Dir.N).pos = Nat.min i n
      rw [hi0m]; rfl
    have hreset := resetR_run (Nat.min i n) (stepCfg cmpResetM (run cmpResetM (Nat.min i n) c))
      hcR hwR hposR
    have htime : 4 * Nat.min i n + 3 = Nat.min i n + (1 + (3 * Nat.min i n + 2)) := by omega
    have hrunEq : run cmpResetM (4 * Nat.min i n + 3) c
        = run cmpResetM (3 * Nat.min i n + 2)
            (stepCfg cmpResetM (run cmpResetM (Nat.min i n) c)) := by
      rw [htime, run_add, run_add]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hrunEq, if_neg hlt]; exact hreset.1
    · rw [hrunEq, hreset.2.1]
      have hd : decide (i < n) = false := by simp [hlt]
      rw [hd]
    · rw [hrunEq]; exact hreset.2.2

/-- **Bridge to `tokInpOK`.** -/
theorem cmpResetM_verdict_tokInpOK (i n : Nat) (pre suf r0 : BinStr) (c : Config 2 cmpResetM)
    (hc : c.state = 0)
    (h0 : c.inputs 0 = ⟨encNat n ++ r0, 0⟩)
    (h1 : c.inputs 1 = ⟨pre ++ encNat i ++ suf, pre.length⟩)
    (hw : c.work.left = []) :
    cmpResetM.accept (run cmpResetM (4 * Nat.min i n + 3) c).state
      = tokInpOK n (UCTok.inp i) := by
  rw [(cmpResetM_verdict i n pre suf r0 c hc h0 h1 hw).2.1]
  rfl

/-! ### Axiom footprints -/

#print axioms cmpResetM_absorbing
#print axioms CmpInv2_run
#print axioms resetA_run
#print axioms resetR_run
#print axioms cmpResetM_verdict
#print axioms cmpResetM_verdict_tokInpOK

end PVNP
