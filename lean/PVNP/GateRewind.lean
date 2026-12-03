/-
Measurement and rewind primitives.

* `lenM j`: scan input tape `j` from position `0` to its end, emitting one `true`
  on the work tape per symbol; it halts after `|data| + 1` steps with
  `work.left = replicate |data| true` and the head at the end.

* `rewindTo0M j`: using the unary run `replicate k true` on the work tape as a
  counter, move input `j`'s head left `k` times (positions saturate at `0`); it
  halts after `2k + 2` steps, and if the head was at `p ≤ k` it ends at `0`.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateBudget`.
-/
import PVNP.GateBudget

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

/-! ## `lenM j` -/

/-- Transition of `lenM j`.  State `0` scans and emits; state `1` halts. -/
def lenStep (j : Fin 2) (q : Fin 3) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 3 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 =>
      match σ j with
      | none   => ((1 : Fin 3), false, Dir.N, fun _ => Dir.N)
      | some b => ((0 : Fin 3), true, Dir.R, fun i => if i = j then Dir.R else Dir.N)
  | _ => (q, false, Dir.N, fun _ => Dir.N)

/-- Length measurement of input `j`. -/
abbrev lenM (j : Fin 2) : Machine 2 where
  Q      := 3
  start  := (0 : Fin 3)
  isHalt q := decide (q.val = 1)
  accept q := decide (q.val = 1)
  step q σ w := lenStep j q σ w

theorem lenM_absorbing (j : Fin 2) : Absorbing (lenM j) := by
  intro q σ w hq
  have hq' : q.val = 1 := by
    have := hq; simp only [lenM, decide_eq_true_eq] at this; exact this
  have hq1 : q = (1 : Fin 3) := Fin.ext hq'
  subst hq1; show (lenStep j (1 : Fin 3) σ w).1 = (1 : Fin 3); rfl

/-- Invariant while scanning input `j`: absolute position and emitted count `t`. -/
def LenInv (j : Fin 2) (data : BinStr) (t : Nat) (cfg : Config 2 (lenM j)) : Prop :=
  cfg.state = (0 : Fin 3) ∧
    cfg.inputs j = ⟨data, t⟩ ∧
    cfg.work.left = List.replicate t true ∧
    cfg.work.cell = false ∧
    cfg.work.right = []

theorem LenInv_step (j : Fin 2) (data : BinStr) (t : Nat) (cfg : Config 2 (lenM j))
    (ht : t < data.length) (h : LenInv j data t cfg) :
    LenInv j data (t + 1) (stepCfg (lenM j) cfg) := by
  obtain ⟨hst, hi, hw, hcell, hright⟩ := h
  have hread : (fun i : Fin 2 => InTape.read (cfg.inputs i)) j = some (data[t]'ht) := by
    show InTape.read (cfg.inputs j) = some (data[t]'ht)
    rw [hi]; exact List.getElem?_eq_getElem ht
  have hs : lenStep j cfg.state (fun i => InTape.read (cfg.inputs i)) cfg.work.cell
      = ((0 : Fin 3), true, Dir.R, fun i => if i = j then Dir.R else Dir.N) := by
    rw [hst]; simp [lenStep, hread]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (stepCfg (lenM j) cfg).state = (0 : Fin 3)
    simp only [stepCfg]; rw [hs]
  · show (stepCfg (lenM j) cfg).inputs j = ⟨data, t + 1⟩
    simp only [stepCfg]; rw [hs]
    change InTape.move (cfg.inputs j) (if j = j then Dir.R else Dir.N) = ⟨data, t + 1⟩
    rw [if_pos rfl, hi]
    simp only [InTape.move, InTape.moveR]
  · show (stepCfg (lenM j) cfg).work.left = List.replicate (t + 1) true
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw, List.replicate_succ]
  · show (stepCfg (lenM j) cfg).work.cell = false
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hright]; rfl
  · show (stepCfg (lenM j) cfg).work.right = []
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hright]; rfl

theorem LenInv_run (j : Fin 2) (data : BinStr) (cfg : Config 2 (lenM j))
    (h : LenInv j data 0 cfg) :
    ∀ t, t ≤ data.length → LenInv j data t (run (lenM j) t cfg) := by
  intro t
  induction t with
  | zero => intro _; exact h
  | succ t ih =>
      intro ht
      show LenInv j data (t + 1) (stepCfg (lenM j) (run (lenM j) t cfg))
      exact LenInv_step j data t _ (by omega) (ih (by omega))

/-- **Exact `lenM` run.**  From position `0` and a blank work tape, after
`|data| + 1` steps the machine halts with the input head at the end and
`|data|` emitted trues. -/
theorem lenM_run (j : Fin 2) (data : BinStr) (cfg : Config 2 (lenM j))
    (hs : cfg.state = 0)
    (hin : cfg.inputs j = ⟨data, 0⟩)
    (hwl : cfg.work.left = []) (hwc : cfg.work.cell = false) (hwr : cfg.work.right = []) :
    (run (lenM j) (data.length + 1) cfg).state = (1 : Fin 3) ∧
    (lenM j).isHalt (run (lenM j) (data.length + 1) cfg).state = true ∧
    (lenM j).accept (run (lenM j) (data.length + 1) cfg).state = true ∧
    (run (lenM j) (data.length + 1) cfg).inputs j = ⟨data, data.length⟩ ∧
    (run (lenM j) (data.length + 1) cfg).work.left = List.replicate data.length true ∧
    (run (lenM j) (data.length + 1) cfg).work.cell = false ∧
    (run (lenM j) (data.length + 1) cfg).work.right = [] := by
  have hinv0 : LenInv j data 0 cfg :=
    ⟨hs, by rw [hin], by rw [hwl]; rfl, hwc, hwr⟩
  have hinv := LenInv_run j data cfg hinv0 data.length (Nat.le_refl _)
  obtain ⟨hst, hi, hw, hcell, hright⟩ := hinv
  have hnone : (fun i : Fin 2 => InTape.read ((run (lenM j) data.length cfg).inputs i)) j = none := by
    show InTape.read ((run (lenM j) data.length cfg).inputs j) = none
    rw [hi]; exact List.getElem?_eq_none (by simp)
  have hs' : lenStep j (run (lenM j) data.length cfg).state
        (fun i => InTape.read ((run (lenM j) data.length cfg).inputs i))
        (run (lenM j) data.length cfg).work.cell
      = ((1 : Fin 3), false, Dir.N, fun _ => Dir.N) := by
    rw [hst]; simp [lenStep, hnone]
  have hrunEq : run (lenM j) (data.length + 1) cfg
      = stepCfg (lenM j) (run (lenM j) data.length cfg) := by
    rw [run_add]; rfl
  have hc1 : (stepCfg (lenM j) (run (lenM j) data.length cfg)).state = (1 : Fin 3) := by
    show (stepCfg (lenM j) (run (lenM j) data.length cfg)).state = _
    simp only [stepCfg]; rw [hs']
  have hi1 : (stepCfg (lenM j) (run (lenM j) data.length cfg)).inputs j
      = ⟨data, data.length⟩ := by
    show (stepCfg (lenM j) (run (lenM j) data.length cfg)).inputs j = _
    simp only [stepCfg]; rw [hs']
    show InTape.move ((run (lenM j) data.length cfg).inputs j) Dir.N = _
    rw [hi]; rfl
  have hw1 : (stepCfg (lenM j) (run (lenM j) data.length cfg)).work.left
      = List.replicate data.length true := by
    show (stepCfg (lenM j) (run (lenM j) data.length cfg)).work.left = _
    simp only [stepCfg]; rw [hs']; simp [Tape.move, Tape.write, hw]
  have hcell1 : (stepCfg (lenM j) (run (lenM j) data.length cfg)).work.cell = false := by
    show (stepCfg (lenM j) (run (lenM j) data.length cfg)).work.cell = false
    simp only [stepCfg]; rw [hs']; simp [Tape.move, Tape.write]
  have hright1 : (stepCfg (lenM j) (run (lenM j) data.length cfg)).work.right = [] := by
    show (stepCfg (lenM j) (run (lenM j) data.length cfg)).work.right = _
    simp only [stepCfg]; rw [hs']; simp [Tape.move, Tape.write, hright]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrunEq]; exact hc1
  · rw [hrunEq, hc1]; rfl
  · rw [hrunEq, hc1]; rfl
  · rw [hrunEq]; exact hi1
  · rw [hrunEq]; exact hw1
  · rw [hrunEq]; exact hcell1
  · rw [hrunEq]; exact hright1

/-! ## `rewindTo0M j` -/

/-- Transition of `rewindTo0M j`.  State `0` probes the work run (move left);
state `1` checks the probe: a `true` moves input `j` left and loops, a `false`
halts. -/
def rewindStep (j : Fin 2) (q : Fin 3) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 3 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 => ((1 : Fin 3), false, Dir.L, fun _ => Dir.N)
  | 1 => if w then ((0 : Fin 3), false, Dir.N, fun i => if i = j then Dir.L else Dir.N)
              else ((2 : Fin 3), false, Dir.N, fun _ => Dir.N)
  | _ => (q, false, Dir.N, fun _ => Dir.N)

/-- Unary-count rewind of input `j`. -/
abbrev rewindTo0M (j : Fin 2) : Machine 2 where
  Q      := 3
  start  := (0 : Fin 3)
  isHalt q := decide (q.val = 2)
  accept q := decide (q.val = 2)
  step q σ w := rewindStep j q σ w

theorem rewindTo0M_absorbing (j : Fin 2) : Absorbing (rewindTo0M j) := by
  intro q σ w hq
  have hq' : q.val = 2 := by
    have := hq; simp only [rewindTo0M, decide_eq_true_eq] at this; exact this
  have hq2 : q = (2 : Fin 3) := Fin.ext hq'
  subst hq2; show (rewindStep j (2 : Fin 3) σ w).1 = (2 : Fin 3); rfl

/-- Invariant at state `0` after `t` popped work trues: `t` input moves done. -/
def RewInv (j : Fin 2) (d : BinStr) (k p t : Nat) (cfg : Config 2 (rewindTo0M j)) : Prop :=
  cfg.state = (0 : Fin 3) ∧
    cfg.inputs j = ⟨d, p - t⟩ ∧
    cfg.work.left = List.replicate (k - t) true

theorem RewInv_step (j : Fin 2) (d : BinStr) (k p t : Nat) (cfg : Config 2 (rewindTo0M j))
    (ht : t < k) (h : RewInv j d k p t cfg) :
    RewInv j d k p (t + 1) (run (rewindTo0M j) 2 cfg) := by
  obtain ⟨hst, hi, hw⟩ := h
  have hs0 : rewindStep j cfg.state (fun i => InTape.read (cfg.inputs i)) cfg.work.cell
      = ((1 : Fin 3), false, Dir.L, fun _ => Dir.N) := by rw [hst]; rfl
  have hc1 : (run (rewindTo0M j) 1 cfg).state = (1 : Fin 3) := by
    show (stepCfg (rewindTo0M j) cfg).state = _
    simp only [stepCfg]; rw [hs0]
  have hw1 : (run (rewindTo0M j) 1 cfg).work.left = List.replicate (k - t - 1) true := by
    show (stepCfg (rewindTo0M j) cfg).work.left = _
    simp only [stepCfg]; rw [hs0]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, replicate_true_tail]
  have hcell1 : (run (rewindTo0M j) 1 cfg).work.cell = true := by
    show (stepCfg (rewindTo0M j) cfg).work.cell = true
    simp only [stepCfg]; rw [hs0]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, replicate_true_headD]
    simp [show 0 < k - t by omega]
  have hi1 : (run (rewindTo0M j) 1 cfg).inputs j = ⟨d, p - t⟩ := by
    show (stepCfg (rewindTo0M j) cfg).inputs j = _
    simp only [stepCfg]; rw [hs0]
    show InTape.move (cfg.inputs j) Dir.N = _
    rw [hi]; rfl
  have hs1 : rewindStep j (run (rewindTo0M j) 1 cfg).state
        (fun i => InTape.read ((run (rewindTo0M j) 1 cfg).inputs i))
        (run (rewindTo0M j) 1 cfg).work.cell
      = ((0 : Fin 3), false, Dir.N, fun i => if i = j then Dir.L else Dir.N) := by
    rw [hc1, hcell1]; rfl
  refine ⟨?_, ?_, ?_⟩
  · show (run (rewindTo0M j) 2 cfg).state = (0 : Fin 3)
    show (stepCfg (rewindTo0M j) (run (rewindTo0M j) 1 cfg)).state = _
    simp only [stepCfg]; rw [hs1]
  · show (run (rewindTo0M j) 2 cfg).inputs j = ⟨d, p - (t + 1)⟩
    show (stepCfg (rewindTo0M j) (run (rewindTo0M j) 1 cfg)).inputs j = _
    simp only [stepCfg]; rw [hs1]
    change InTape.move ((run (rewindTo0M j) 1 cfg).inputs j)
      (if j = j then Dir.L else Dir.N) = ⟨d, p - (t + 1)⟩
    rw [if_pos rfl, hi1]
    simp only [InTape.move, InTape.moveL]
    congr 1
  · show (run (rewindTo0M j) 2 cfg).work.left = List.replicate (k - (t + 1)) true
    show (stepCfg (rewindTo0M j) (run (rewindTo0M j) 1 cfg)).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.write]
    rw [hw1, show k - (t + 1) = k - t - 1 from (Nat.sub_sub k t 1).symm]

theorem RewInv_run (j : Fin 2) (d : BinStr) (k p : Nat) (cfg : Config 2 (rewindTo0M j))
    (h : RewInv j d k p 0 cfg) :
    ∀ t, t ≤ k → RewInv j d k p t (run (rewindTo0M j) (2 * t) cfg) := by
  intro t
  induction t with
  | zero => intro _; exact h
  | succ t ih =>
      intro ht
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, run_add]
      exact RewInv_step j d k p t (run (rewindTo0M j) (2 * t) cfg) (by omega) (ih (by omega))

/-- **Exact `rewindTo0M` run.**  From `k` emitted trues on the work tape and input
head at `p`, after `2k + 2` steps the machine halts with the input head moved
left `k` (saturating) and the work run popped. -/
theorem rewindTo0M_run (j : Fin 2) (d : BinStr) (k p : Nat) (cfg : Config 2 (rewindTo0M j))
    (hs : cfg.state = 0)
    (hin : cfg.inputs j = ⟨d, p⟩)
    (hw : cfg.work.left = List.replicate k true) :
    (run (rewindTo0M j) (2 * k + 2) cfg).state = (2 : Fin 3) ∧
    (rewindTo0M j).isHalt (run (rewindTo0M j) (2 * k + 2) cfg).state = true ∧
    (rewindTo0M j).accept (run (rewindTo0M j) (2 * k + 2) cfg).state = true ∧
    (run (rewindTo0M j) (2 * k + 2) cfg).inputs j = ⟨d, p - k⟩ ∧
    (run (rewindTo0M j) (2 * k + 2) cfg).work.left = [] := by
  have hinv0 : RewInv j d k p 0 cfg := ⟨hs, by rw [hin]; simp, by rw [hw]; simp⟩
  have hinv := RewInv_run j d k p cfg hinv0 k (Nat.le_refl _)
  obtain ⟨hst, hi, hw⟩ := hinv
  have hs0 : rewindStep j (run (rewindTo0M j) (2 * k) cfg).state
        (fun i => InTape.read ((run (rewindTo0M j) (2 * k) cfg).inputs i))
        (run (rewindTo0M j) (2 * k) cfg).work.cell
      = ((1 : Fin 3), false, Dir.L, fun _ => Dir.N) := by rw [hst]; rfl
  have hc1 : (run (rewindTo0M j) 1 (run (rewindTo0M j) (2 * k) cfg)).state = (1 : Fin 3) := by
    show (stepCfg (rewindTo0M j) (run (rewindTo0M j) (2 * k) cfg)).state = _
    simp only [stepCfg]; rw [hs0]
  have hw1 : (run (rewindTo0M j) 1 (run (rewindTo0M j) (2 * k) cfg)).work.left = [] := by
    show (stepCfg (rewindTo0M j) (run (rewindTo0M j) (2 * k) cfg)).work.left = _
    simp only [stepCfg]; rw [hs0]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, show k - k = 0 by omega]; simp
  have hcell1 : (run (rewindTo0M j) 1 (run (rewindTo0M j) (2 * k) cfg)).work.cell = false := by
    show (stepCfg (rewindTo0M j) (run (rewindTo0M j) (2 * k) cfg)).work.cell = false
    simp only [stepCfg]; rw [hs0]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, show k - k = 0 by omega]; simp
  have hi1 : (run (rewindTo0M j) 1 (run (rewindTo0M j) (2 * k) cfg)).inputs j
      = ⟨d, p - k⟩ := by
    show (stepCfg (rewindTo0M j) (run (rewindTo0M j) (2 * k) cfg)).inputs j = _
    simp only [stepCfg]; rw [hs0]
    show InTape.move ((run (rewindTo0M j) (2 * k) cfg).inputs j) Dir.N = _
    rw [hi]; rfl
  have hs1 : rewindStep j (run (rewindTo0M j) 1 (run (rewindTo0M j) (2 * k) cfg)).state
        (fun i => InTape.read ((run (rewindTo0M j) 1 (run (rewindTo0M j) (2 * k) cfg)).inputs i))
        (run (rewindTo0M j) 1 (run (rewindTo0M j) (2 * k) cfg)).work.cell
      = ((2 : Fin 3), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
  have hcF : (run (rewindTo0M j) 2 (run (rewindTo0M j) (2 * k) cfg)).state = (2 : Fin 3) := by
    show (stepCfg (rewindTo0M j)
      (run (rewindTo0M j) 1 (run (rewindTo0M j) (2 * k) cfg))).state = _
    simp only [stepCfg]; rw [hs1]
  have hiF : (run (rewindTo0M j) 2 (run (rewindTo0M j) (2 * k) cfg)).inputs j = ⟨d, p - k⟩ := by
    show (stepCfg (rewindTo0M j)
      (run (rewindTo0M j) 1 (run (rewindTo0M j) (2 * k) cfg))).inputs j = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move ((run (rewindTo0M j) 1 (run (rewindTo0M j) (2 * k) cfg)).inputs j) Dir.N = _
    rw [hi1]; rfl
  have hwF : (run (rewindTo0M j) 2 (run (rewindTo0M j) (2 * k) cfg)).work.left = [] := by
    show (stepCfg (rewindTo0M j)
      (run (rewindTo0M j) 1 (run (rewindTo0M j) (2 * k) cfg))).work.left = _
    simp only [stepCfg]; rw [hs1]; simp [Tape.move, Tape.write, hw1]
  have hrunEq : run (rewindTo0M j) (2 * k + 2) cfg
      = run (rewindTo0M j) 2 (run (rewindTo0M j) (2 * k) cfg) := by
    rw [show 2 * k + 2 = 2 * k + 2 from rfl, run_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrunEq]; exact hcF
  · rw [hrunEq, hcF]; rfl
  · rw [hrunEq, hcF]; rfl
  · rw [hrunEq]; exact hiF
  · rw [hrunEq]; exact hwF

/-- If the count covers the head position, the rewind lands at `0`. -/
theorem rewindTo0M_pos_zero (j : Fin 2) (d : BinStr) (k p : Nat) (cfg : Config 2 (rewindTo0M j))
    (hs : cfg.state = 0) (hin : cfg.inputs j = ⟨d, p⟩)
    (hw : cfg.work.left = List.replicate k true) (hp : p ≤ k) :
    ((run (rewindTo0M j) (2 * k + 2) cfg).inputs j).pos = 0 := by
  have hr := (rewindTo0M_run j d k p cfg hs hin hw).2.2.2.1
  rw [hr]
  show p - k = 0
  omega

/-- **Two-phase chain: measure then rewind.**  Running `lenM` on a blank work
tape and input at `0`, then re-initialising the control to `rewindTo0M` on the
resulting tapes, returns the same input head to `0`.  This is the reusable
"measure the position, then rewind it" phase chain; the tape handoff is exact. -/
theorem lenM_then_rewind (j : Fin 2) (data : BinStr) (cfg : Config 2 (lenM j))
    (hs : cfg.state = 0) (hin : cfg.inputs j = ⟨data, 0⟩)
    (hwl : cfg.work.left = []) (hwc : cfg.work.cell = false) (hwr : cfg.work.right = []) :
    ((run (rewindTo0M j) (2 * data.length + 2)
        ({ state := (0 : Fin 3),
           inputs := (run (lenM j) (data.length + 1) cfg).inputs,
           work := (run (lenM j) (data.length + 1) cfg).work } : Config 2 (rewindTo0M j))).inputs j).pos
      = 0 := by
  have hl := lenM_run j data cfg hs hin hwl hwc hwr
  have hin2 : (run (lenM j) (data.length + 1) cfg).inputs j
      = ⟨data, data.length⟩ := hl.2.2.2.1
  have hw2 : (run (lenM j) (data.length + 1) cfg).work.left
      = List.replicate data.length true := hl.2.2.2.2.1
  exact rewindTo0M_pos_zero j data data.length data.length _ rfl hin2 hw2 (Nat.le_refl _)

/-! ## Route A: counter-augmented scan + rewind on tape 1 -/

/-- The counter-augmented scan pass on tape 1: `lenM 1` emits one `true` per
consumed tape-1 bit, so at the end the emitted counter is exactly
`replicate (encToks rest).length true`; the handoff to `rewindTo0M 1` consumes
that counter and returns tape 1 to `0`. -/
theorem counter_scan_rewind (rest : List UCTok) (cfg : Config 2 (lenM 1))
    (hs : cfg.state = 0) (hin : cfg.inputs 1 = ⟨encToks rest, 0⟩)
    (hwl : cfg.work.left = []) (hwc : cfg.work.cell = false) (hwr : cfg.work.right = []) :
    (run (lenM 1) ((encToks rest).length + 1) cfg).work.left
        = List.replicate (encToks rest).length true ∧
    ((run (rewindTo0M 1) (2 * (encToks rest).length + 2)
        ({ state := (0 : Fin 3),
           inputs := (run (lenM 1) ((encToks rest).length + 1) cfg).inputs,
           work := (run (lenM 1) ((encToks rest).length + 1) cfg).work }
          : Config 2 (rewindTo0M 1))).inputs 1).pos = 0 := by
  refine ⟨(lenM_run 1 (encToks rest) cfg hs hin hwl hwc hwr).2.2.2.2.1, ?_⟩
  exact lenM_then_rewind 1 (encToks rest) cfg hs hin hwl hwc hwr

/-! ## Budget tape-0 offset -/

/-- The number of tape-0 left moves during the budget compare is `2 + min c s`;
with the start `n+s+2`, the final offset `n + (s − min)` is recoverable. -/
theorem budget_offset_arith (n s c : Nat) :
    n + s + 2 - (n + (s - Nat.min c s)) = 2 + Nat.min c s := by
  have h1 : Nat.min c s ≤ s := Nat.min_le_right _ _
  omega

theorem budget_offset_arith2 (n s c : Nat) :
    n + s + 2 - (2 + Nat.min c s) = n + (s - Nat.min c s) := by
  have h1 : Nat.min c s ≤ s := Nat.min_le_right _ _
  omega

/-- If a unary run of length `n + (s − min)` is supplied on the work tape, then
`rewindTo0M 0` on the budget's final tape 0 returns its head to `0`.  Producing
that run from the budget's own state is the remaining link. -/
theorem budget_rewind_zero (n s c : Nat) (tt : BinStr) (cfg : Config 2 cmpBudgetM)
    (hc : cfg.state = 0)
    (h0 : cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + s + 2⟩)
    (hw : cfg.work.left = List.replicate c true)
    (cnt : BinStr) (hcnt : cnt = List.replicate (n + (s - Nat.min c s)) true) :
    ((run (rewindTo0M 0) (2 * (n + (s - Nat.min c s)) + 2)
        ({ state := (0 : Fin 3),
           inputs := (run cmpBudgetM (2 * Nat.min c s + 4) cfg).inputs,
           work := { left := cnt, cell := false, right := [] } }
          : Config 2 (rewindTo0M 0))).inputs 0).pos = 0 := by
  have hv := cmpBudgetM_verdict n s c tt cfg hc h0 hw
  have hp := hv.2.2.1
  have hd := hv.2.2.2.1
  have hin0 : (run cmpBudgetM (2 * Nat.min c s + 4) cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + (s - Nat.min c s)⟩ := by
    cases hx : (run cmpBudgetM (2 * Nat.min c s + 4) cfg).inputs 0 with
    | mk d p => simp_all
  exact rewindTo0M_pos_zero 0 (encNat n ++ encNat s ++ tt)
    (n + (s - Nat.min c s)) (n + (s - Nat.min c s)) _ rfl hin0
    (by rw [hcnt]) (Nat.le_refl _)

/-! ### Axiom footprints -/

#print axioms counter_scan_rewind
#print axioms budget_offset_arith
#print axioms budget_offset_arith2
#print axioms budget_rewind_zero
#print axioms lenM_absorbing
#print axioms lenM_run
#print axioms rewindTo0M_absorbing
#print axioms rewindTo0M_run
#print axioms rewindTo0M_pos_zero
#print axioms lenM_then_rewind

end PVNP
