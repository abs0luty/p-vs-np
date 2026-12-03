/-
The budget comparison: `cmpBudgetM`.  After the count pass, tape 0 holds
`encInst n s tt` with its head at the start of `tt` (`n + s + 2`), and the work
tape holds `replicate c true` with a blank head cell.  The machine shifts left
over `tt[0]` and the `s`-terminator, then walks the `s` trues leftwards in
lockstep with the work run, popping pairs; an exhausted work run accepts
(`c < s`), an exhausted tape-0 block leaves the remaining work trues to decide
`c = s` (accept) or `c > s` (reject).  In all cases `accept = decide (c ≤ s)` in
exactly `2 * min c s + 4` steps.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GatePass`.
-/
import PVNP.GatePass
import PVNP.GateCount

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

/-- Transition of `cmpBudgetM`. -/
def budgetStep (q : Fin 9) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 9 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 => ((1 : Fin 9), false, Dir.N, dir0L)
  | 1 => ((2 : Fin 9), false, Dir.N, dir0L)
  | 2 =>
      match σ 0 with
      | some true => ((3 : Fin 9), false, Dir.L, fun _ => Dir.N)
      | _         => ((4 : Fin 9), false, Dir.L, fun _ => Dir.N)
  | 3 => if w then ((2 : Fin 9), false, Dir.N, dir0L)
              else ((7 : Fin 9), false, Dir.N, fun _ => Dir.N)
  | 4 => if w then ((8 : Fin 9), false, Dir.N, fun _ => Dir.N)
              else ((7 : Fin 9), false, Dir.N, fun _ => Dir.N)
  | 7 => (q, false, Dir.N, fun _ => Dir.N)
  | _ => (q, false, Dir.N, fun _ => Dir.N)

/-- The budget comparison machine. -/
abbrev cmpBudgetM : Machine 2 where
  Q      := 9
  start  := (0 : Fin 9)
  isHalt q := decide (q.val = 7 ∨ q.val = 8)
  accept q := decide (q.val = 7)
  step q σ w := budgetStep q σ w

theorem cmpBudgetM_absorbing : Absorbing cmpBudgetM := by
  intro q σ w hq
  have hq' : q.val = 7 ∨ q.val = 8 := by
    have := hq; simp only [cmpBudgetM, decide_eq_true_eq] at this; exact this
  rcases hq' with h | h
  · have hq7 : q = (7 : Fin 9) := Fin.ext h
    subst hq7; show (budgetStep (7 : Fin 9) σ w).1 = (7 : Fin 9); rfl
  · have hq8 : q = (8 : Fin 9) := Fin.ext h
    subst hq8; show (budgetStep (8 : Fin 9) σ w).1 = (8 : Fin 9); rfl

/-- The two-step entry. -/
theorem budget_enter (n s c : Nat) (tt : BinStr) (cfg : Config 2 cmpBudgetM)
    (hc : cfg.state = 0)
    (h0 : cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + s + 2⟩)
    (hw : cfg.work.left = List.replicate c true) :
    (run cmpBudgetM 2 cfg).state = (2 : Fin 9) ∧
    (run cmpBudgetM 2 cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + s⟩ ∧
    (run cmpBudgetM 2 cfg).work.left = List.replicate c true ∧
    (run cmpBudgetM 2 cfg).inputs 1 = cfg.inputs 1 := by
  have hs0 : budgetStep cfg.state (fun j => InTape.read (cfg.inputs j)) cfg.work.cell
      = ((1 : Fin 9), false, Dir.N, dir0L) := by rw [hc]; rfl
  have hc1 : (run cmpBudgetM 1 cfg).state = (1 : Fin 9) := by
    show (stepCfg cmpBudgetM cfg).state = _; simp only [stepCfg]; rw [hs0]
  have hi0_1 : (run cmpBudgetM 1 cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + s + 1⟩ := by
    show (stepCfg cmpBudgetM cfg).inputs 0 = _
    simp only [stepCfg]; rw [hs0]
    show InTape.move (cfg.inputs 0) Dir.L = _
    rw [h0]
    show ({ data := encNat n ++ encNat s ++ tt, pos := n + s + 2 } : InTape).move Dir.L = _
    simp only [InTape.move, InTape.moveL]; congr 1
  have hw1 : (run cmpBudgetM 1 cfg).work.left = List.replicate c true := by
    show (stepCfg cmpBudgetM cfg).work.left = _
    simp only [stepCfg]; rw [hs0]; simp [Tape.move, Tape.write, hw]
  have hi1_1 : (run cmpBudgetM 1 cfg).inputs 1 = cfg.inputs 1 := by
    show (stepCfg cmpBudgetM cfg).inputs 1 = _
    simp only [stepCfg]; rw [hs0]
    show InTape.move (cfg.inputs 1) Dir.N = _; rfl
  have hs1 : budgetStep (run cmpBudgetM 1 cfg).state
        (fun j => InTape.read ((run cmpBudgetM 1 cfg).inputs j)) (run cmpBudgetM 1 cfg).work.cell
      = ((2 : Fin 9), false, Dir.N, dir0L) := by rw [hc1]; rfl
  have hc2 : (run cmpBudgetM 2 cfg).state = (2 : Fin 9) := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).state = _
    simp only [stepCfg]; rw [hs1]
  have hi0_2 : (run cmpBudgetM 2 cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + s⟩ := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 0 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 0) Dir.L = _
    rw [hi0_1]
    show ({ data := encNat n ++ encNat s ++ tt, pos := n + s + 1 } : InTape).move Dir.L = _
    simp only [InTape.move, InTape.moveL]; congr 1
  have hw2 : (run cmpBudgetM 2 cfg).work.left = List.replicate c true := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.left = _
    simp only [stepCfg]; rw [hs1]; simp [Tape.move, Tape.write, hw1]
  have hi1_2 : (run cmpBudgetM 2 cfg).inputs 1 = cfg.inputs 1 := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 1 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 1) Dir.N = _
    rw [hi1_1]; rfl
  exact ⟨hc2, hi0_2, hw2, hi1_2⟩

/-! ## Lockstep invariant -/

def BudgetInv (n s c : Nat) (tt : BinStr) (t : Nat) (u : InTape)
    (cfg : Config 2 cmpBudgetM) : Prop :=
  cfg.state = (2 : Fin 9) ∧
    cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + (s - t)⟩ ∧
    cfg.work.left = List.replicate (c - t) true ∧
    cfg.inputs 1 = u

/-- One lockstep cycle: pop a tape-0 true and a work true (2 steps). -/
theorem BudgetInv_step (n s c : Nat) (tt : BinStr) (t : Nat) (u : InTape)
    (cfg : Config 2 cmpBudgetM)
    (ht : t < Nat.min c s) (h : BudgetInv n s c tt t u cfg) :
    BudgetInv n s c tt (t + 1) u (run cmpBudgetM 2 cfg) := by
  obtain ⟨hst, hi0, hw, hi1⟩ := h
  have htn : t < s := Nat.lt_of_lt_of_le ht (Nat.min_le_right _ _)
  have htc : t < c := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have hpos_eq : (encNat n).length + (s - t - 1) = n + (s - t) := by
    rw [show (encNat n).length = n + 1 by simp [encNat, List.length_replicate]]
    omega
  have h0read : (encNat n ++ encNat s ++ tt)[n + (s - t)]? = some true := by
    rw [← hpos_eq, idx_read (encNat n) tt s (s - t - 1) (by omega)]
    exact encNat_getElem?_lt s (s - t - 1) (by omega)
  have hr0 : (fun j : Fin 2 => InTape.read (cfg.inputs j)) 0 = some true := by
    show InTape.read (cfg.inputs 0) = some true; rw [hi0]; exact h0read
  have hs1 : budgetStep cfg.state (fun j => InTape.read (cfg.inputs j)) cfg.work.cell
      = ((3 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hst]; simp [budgetStep, hr0]
  have hc1 : (run cmpBudgetM 1 cfg).state = (3 : Fin 9) := by
    show (stepCfg cmpBudgetM cfg).state = _
    simp only [stepCfg]; rw [hs1]
  have hw1 : (run cmpBudgetM 1 cfg).work.left = List.replicate (c - t - 1) true := by
    show (stepCfg cmpBudgetM cfg).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, replicate_true_tail]
  have hcell1 : (run cmpBudgetM 1 cfg).work.cell = true := by
    show (stepCfg cmpBudgetM cfg).work.cell = true
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, replicate_true_headD]
    simp [show 0 < c - t by omega]
  have hi0_1 : (run cmpBudgetM 1 cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + (s - t)⟩ := by
    show (stepCfg cmpBudgetM cfg).inputs 0 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (cfg.inputs 0) Dir.N = _
    rw [hi0]; rfl
  have hi1_1 : (run cmpBudgetM 1 cfg).inputs 1 = u := by
    show (stepCfg cmpBudgetM cfg).inputs 1 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (cfg.inputs 1) Dir.N = _
    rw [hi1]; rfl
  have hs2 : budgetStep (run cmpBudgetM 1 cfg).state
        (fun j => InTape.read ((run cmpBudgetM 1 cfg).inputs j)) (run cmpBudgetM 1 cfg).work.cell
      = ((2 : Fin 9), false, Dir.N, dir0L) := by rw [hc1, hcell1]; rfl
  have hcF : (run cmpBudgetM 2 cfg).state = (2 : Fin 9) := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).state = _
    simp only [stepCfg]; rw [hs2]
  have hi0F : (run cmpBudgetM 2 cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + (s - (t + 1))⟩ := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 0 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 0) Dir.L = _
    rw [hi0_1]
    show ({ data := encNat n ++ encNat s ++ tt, pos := n + (s - t) } : InTape).move Dir.L = _
    simp only [InTape.move, InTape.moveL]; congr 1
    rw [Nat.add_sub_assoc (by omega : 1 ≤ s - t), ← Nat.sub_sub]
  have hwF : (run cmpBudgetM 2 cfg).work.left
      = List.replicate (c - (t + 1)) true := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.left = _
    simp only [stepCfg]; rw [hs2]
    simp only [Tape.move, Tape.write, hw1]
    congr 1
  have hi1F : (run cmpBudgetM 2 cfg).inputs 1 = u := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 1 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 1) Dir.N = _
    rw [hi1_1]; rfl
  exact ⟨hcF, hi0F, hwF, hi1F⟩

theorem BudgetInv_run (n s c : Nat) (tt : BinStr) (u : InTape)
    (cfg : Config 2 cmpBudgetM) (h : BudgetInv n s c tt 0 u cfg) :
    ∀ t, t ≤ Nat.min c s → BudgetInv n s c tt t u (run cmpBudgetM (2 * t) cfg) := by
  intro t
  induction t with
  | zero => intro _; exact h
  | succ t ih =>
      intro ht
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, run_add]
      exact BudgetInv_step n s c tt t u (run cmpBudgetM (2 * t) cfg) (by omega) (ih (by omega))

/-! ## The final two-step check -/

/-- `c < s`: tape 0 still reads `true`, the work run is empty: accept. -/
theorem budget_finish_lt (n s c : Nat) (tt : BinStr) (u : InTape)
    (cfg : Config 2 cmpBudgetM) (hlt : c < s) (h : BudgetInv n s c tt c u cfg) :
    (run cmpBudgetM 2 cfg).state = (7 : Fin 9) ∧
    cmpBudgetM.accept (run cmpBudgetM 2 cfg).state = true ∧
    (run cmpBudgetM 2 cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + (s - c)⟩ ∧
    (run cmpBudgetM 2 cfg).inputs 1 = u ∧
    (run cmpBudgetM 2 cfg).work.left = [] ∧
    (run cmpBudgetM 2 cfg).work.cell = false := by
  obtain ⟨hst, hi0, hw, hi1⟩ := h
  have hpos_eq : (encNat n).length + (s - c - 1) = n + (s - c) := by
    rw [show (encNat n).length = n + 1 by simp [encNat, List.length_replicate]]; omega
  have h0read : (encNat n ++ encNat s ++ tt)[n + (s - c)]? = some true := by
    rw [← hpos_eq, idx_read (encNat n) tt s (s - c - 1) (by omega)]
    exact encNat_getElem?_lt s (s - c - 1) (by omega)
  have hr0 : (fun j : Fin 2 => InTape.read (cfg.inputs j)) 0 = some true := by
    show InTape.read (cfg.inputs 0) = some true; rw [hi0]; exact h0read
  have hs1 : budgetStep cfg.state (fun j => InTape.read (cfg.inputs j)) cfg.work.cell
      = ((3 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hst]; simp [budgetStep, hr0]
  have hc1 : (run cmpBudgetM 1 cfg).state = (3 : Fin 9) := by
    show (stepCfg cmpBudgetM cfg).state = _; simp only [stepCfg]; rw [hs1]
  have hw1 : (run cmpBudgetM 1 cfg).work.left = [] := by
    show (stepCfg cmpBudgetM cfg).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, show c - c = 0 by omega]; rfl
  have hcell1 : (run cmpBudgetM 1 cfg).work.cell = false := by
    show (stepCfg cmpBudgetM cfg).work.cell = false
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, show c - c = 0 by omega]; rfl
  have hi0_1 : (run cmpBudgetM 1 cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + (s - c)⟩ := by
    show (stepCfg cmpBudgetM cfg).inputs 0 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (cfg.inputs 0) Dir.N = _; rw [hi0]; rfl
  have hi1_1 : (run cmpBudgetM 1 cfg).inputs 1 = u := by
    show (stepCfg cmpBudgetM cfg).inputs 1 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (cfg.inputs 1) Dir.N = _; rw [hi1]; rfl
  have hs2 : budgetStep (run cmpBudgetM 1 cfg).state
        (fun j => InTape.read ((run cmpBudgetM 1 cfg).inputs j)) (run cmpBudgetM 1 cfg).work.cell
      = ((7 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
  have hcF : (run cmpBudgetM 2 cfg).state = (7 : Fin 9) := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).state = _
    simp only [stepCfg]; rw [hs2]
  have hi0F : (run cmpBudgetM 2 cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + (s - c)⟩ := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 0 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 0) Dir.N = _; rw [hi0_1]; rfl
  have hi1F : (run cmpBudgetM 2 cfg).inputs 1 = u := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 1 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 1) Dir.N = _; rw [hi1_1]; rfl
  have hwF : (run cmpBudgetM 2 cfg).work.left = [] := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.left = _
    simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hw1]
  have hcellF : (run cmpBudgetM 2 cfg).work.cell = false := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.cell = false
    simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hcell1]
  refine ⟨hcF, ?_, hi0F, hi1F, hwF, hcellF⟩
  rw [hcF]; decide

/-- `c = s`: tape 0 reads the `n`-terminator, the work run is empty: accept. -/
theorem budget_finish_eq (n s c : Nat) (tt : BinStr) (u : InTape)
    (cfg : Config 2 cmpBudgetM) (he : c = s) (h : BudgetInv n s c tt s u cfg) :
    (run cmpBudgetM 2 cfg).state = (7 : Fin 9) ∧
    cmpBudgetM.accept (run cmpBudgetM 2 cfg).state = true ∧
    (run cmpBudgetM 2 cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n⟩ ∧
    (run cmpBudgetM 2 cfg).inputs 1 = u ∧
    (run cmpBudgetM 2 cfg).work.left = [] ∧
    (run cmpBudgetM 2 cfg).work.cell = false := by
  obtain ⟨hst, hi0, hw, hi1⟩ := h
  have h0read : (encNat n ++ encNat s ++ tt)[n]? = some false := by
    rw [List.append_assoc]; exact encNat_getElem?_self n (encNat s ++ tt)
  have hread : (encNat n ++ encNat s ++ tt)[n + (s - s)]? = some false := by
    rw [show n + (s - s) = n by omega]; exact h0read
  have hr0 : (fun j : Fin 2 => InTape.read (cfg.inputs j)) 0 = some false := by
    show InTape.read (cfg.inputs 0) = some false; rw [hi0]; exact hread
  have hs1 : budgetStep cfg.state (fun j => InTape.read (cfg.inputs j)) cfg.work.cell
      = ((4 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hst]; simp [budgetStep, hr0]
  have hc1 : (run cmpBudgetM 1 cfg).state = (4 : Fin 9) := by
    show (stepCfg cmpBudgetM cfg).state = _; simp only [stepCfg]; rw [hs1]
  have hw1 : (run cmpBudgetM 1 cfg).work.left = [] := by
    show (stepCfg cmpBudgetM cfg).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw]; rw [he]; rw [show s - s = 0 by omega]; rfl
  have hcell1 : (run cmpBudgetM 1 cfg).work.cell = false := by
    show (stepCfg cmpBudgetM cfg).work.cell = false
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw]; rw [he]; rw [show s - s = 0 by omega]; rfl
  have hi0_1 : (run cmpBudgetM 1 cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n⟩ := by
    show (stepCfg cmpBudgetM cfg).inputs 0 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (cfg.inputs 0) Dir.N = _
    rw [hi0]
    show InTape.move ({ data := encNat n ++ encNat s ++ tt, pos := n + (s - s) } : InTape) Dir.N = _
    rw [show n + (s - s) = n by omega]; rfl
  have hi1_1 : (run cmpBudgetM 1 cfg).inputs 1 = u := by
    show (stepCfg cmpBudgetM cfg).inputs 1 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (cfg.inputs 1) Dir.N = _; rw [hi1]; rfl
  have hs2 : budgetStep (run cmpBudgetM 1 cfg).state
        (fun j => InTape.read ((run cmpBudgetM 1 cfg).inputs j)) (run cmpBudgetM 1 cfg).work.cell
      = ((7 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
  have hcF : (run cmpBudgetM 2 cfg).state = (7 : Fin 9) := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).state = _
    simp only [stepCfg]; rw [hs2]
  have hi0F : (run cmpBudgetM 2 cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n⟩ := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 0 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 0) Dir.N = _; rw [hi0_1]; rfl
  have hi1F : (run cmpBudgetM 2 cfg).inputs 1 = u := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 1 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 1) Dir.N = _; rw [hi1_1]; rfl
  have hwF : (run cmpBudgetM 2 cfg).work.left = [] := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.left = _
    simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hw1]
  have hcellF : (run cmpBudgetM 2 cfg).work.cell = false := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.cell = false
    simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hcell1]
  refine ⟨hcF, ?_, hi0F, hi1F, hwF, hcellF⟩
  rw [hcF]; decide

/-- `s < c`: tape 0 reads the `n`-terminator, a work true remains: reject. -/
theorem budget_finish_gt (n s c : Nat) (tt : BinStr) (u : InTape)
    (cfg : Config 2 cmpBudgetM) (hgt : s < c) (h : BudgetInv n s c tt s u cfg) :
    (run cmpBudgetM 2 cfg).state = (8 : Fin 9) ∧
    cmpBudgetM.accept (run cmpBudgetM 2 cfg).state = false ∧
    (run cmpBudgetM 2 cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n⟩ ∧
    (run cmpBudgetM 2 cfg).inputs 1 = u ∧
    (run cmpBudgetM 2 cfg).work.left = List.replicate (c - s - 1) true ∧
    (run cmpBudgetM 2 cfg).work.cell = false := by
  obtain ⟨hst, hi0, hw, hi1⟩ := h
  have h0read : (encNat n ++ encNat s ++ tt)[n]? = some false := by
    rw [List.append_assoc]; exact encNat_getElem?_self n (encNat s ++ tt)
  have hread : (encNat n ++ encNat s ++ tt)[n + (s - s)]? = some false := by
    rw [show n + (s - s) = n by omega]; exact h0read
  have hr0 : (fun j : Fin 2 => InTape.read (cfg.inputs j)) 0 = some false := by
    show InTape.read (cfg.inputs 0) = some false; rw [hi0]; exact hread
  have hs1 : budgetStep cfg.state (fun j => InTape.read (cfg.inputs j)) cfg.work.cell
      = ((4 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hst]; simp [budgetStep, hr0]
  have hc1 : (run cmpBudgetM 1 cfg).state = (4 : Fin 9) := by
    show (stepCfg cmpBudgetM cfg).state = _; simp only [stepCfg]; rw [hs1]
  have hw1 : (run cmpBudgetM 1 cfg).work.left = List.replicate (c - s - 1) true := by
    show (stepCfg cmpBudgetM cfg).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, replicate_true_tail]
  have hcell1 : (run cmpBudgetM 1 cfg).work.cell = true := by
    show (stepCfg cmpBudgetM cfg).work.cell = true
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, replicate_true_headD]
    simp [show 0 < c - s by omega]
  have hi0_1 : (run cmpBudgetM 1 cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n⟩ := by
    show (stepCfg cmpBudgetM cfg).inputs 0 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (cfg.inputs 0) Dir.N = _
    rw [hi0]
    show InTape.move ({ data := encNat n ++ encNat s ++ tt, pos := n + (s - s) } : InTape) Dir.N = _
    rw [show n + (s - s) = n by omega]; rfl
  have hi1_1 : (run cmpBudgetM 1 cfg).inputs 1 = u := by
    show (stepCfg cmpBudgetM cfg).inputs 1 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move (cfg.inputs 1) Dir.N = _; rw [hi1]; rfl
  have hs2 : budgetStep (run cmpBudgetM 1 cfg).state
        (fun j => InTape.read ((run cmpBudgetM 1 cfg).inputs j)) (run cmpBudgetM 1 cfg).work.cell
      = ((8 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
  have hcF : (run cmpBudgetM 2 cfg).state = (8 : Fin 9) := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).state = _
    simp only [stepCfg]; rw [hs2]
  have hi0F : (run cmpBudgetM 2 cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n⟩ := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 0 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 0) Dir.N = _; rw [hi0_1]; rfl
  have hi1F : (run cmpBudgetM 2 cfg).inputs 1 = u := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 1 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 1) Dir.N = _; rw [hi1_1]; rfl
  have hwF : (run cmpBudgetM 2 cfg).work.left = List.replicate (c - s - 1) true := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.left = _
    simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hw1]
  have hcellF : (run cmpBudgetM 2 cfg).work.cell = false := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.cell = false
    simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write]
  refine ⟨hcF, ?_, hi0F, hi1F, hwF, hcellF⟩
  rw [hcF]; decide

/-- **The budget verdict.** -/
theorem cmpBudgetM_verdict (n s c : Nat) (tt : BinStr) (cfg : Config 2 cmpBudgetM)
    (hc : cfg.state = 0)
    (h0 : cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + s + 2⟩)
    (hw : cfg.work.left = List.replicate c true) :
    (run cmpBudgetM (2 * Nat.min c s + 4) cfg).state
        = (if c ≤ s then (7 : Fin 9) else (8 : Fin 9)) ∧
    cmpBudgetM.accept (run cmpBudgetM (2 * Nat.min c s + 4) cfg).state = decide (c ≤ s) ∧
    ((run cmpBudgetM (2 * Nat.min c s + 4) cfg).inputs 0).pos = n + (s - Nat.min c s) ∧
    ((run cmpBudgetM (2 * Nat.min c s + 4) cfg).inputs 0).data = encNat n ++ encNat s ++ tt ∧
    (run cmpBudgetM (2 * Nat.min c s + 4) cfg).inputs 1 = cfg.inputs 1 := by
  have he := budget_enter n s c tt cfg hc h0 hw
  obtain ⟨hc2, hi0_2, hw2, hi1_2⟩ := he
  have hinv0 : BudgetInv n s c tt 0 (cfg.inputs 1) (run cmpBudgetM 2 cfg) :=
    ⟨hc2, by rw [hi0_2]; simp, by rw [hw2]; simp, hi1_2⟩
  have hinv := BudgetInv_run n s c tt (cfg.inputs 1) (run cmpBudgetM 2 cfg) hinv0
    (Nat.min c s) (Nat.le_refl _)
  have hrunEq : run cmpBudgetM (2 * Nat.min c s + 4) cfg
      = run cmpBudgetM 2 (run cmpBudgetM (2 * Nat.min c s) (run cmpBudgetM 2 cfg)) := by
    rw [show 2 * Nat.min c s + 4 = (2 * Nat.min c s + 2) + 2 by omega, run_add]
    rw [show 2 * Nat.min c s + 2 = 2 + 2 * Nat.min c s by omega, run_add]
  rw [hrunEq]
  by_cases hle : c ≤ s
  · by_cases hlt : c < s
    · have hmin : Nat.min c s = c := Nat.min_eq_left hle
      have hinv_c : BudgetInv n s c tt c (cfg.inputs 1)
          (run cmpBudgetM (2 * Nat.min c s) (run cmpBudgetM 2 cfg)) := by
        simpa [hmin] using hinv
      have hfin := budget_finish_lt n s c tt (cfg.inputs 1) _ hlt hinv_c
      obtain ⟨a1, a2, a3, a4, _, _⟩ := hfin
      have hdec : decide (c ≤ s) = true := by simp [hle]
      have hif : (if c ≤ s then (7 : Fin 9) else (8 : Fin 9)) = 7 := by simp [hle]
      refine ⟨?_, ?_, ?_, ?_, a4⟩
      · rw [hif]; exact a1
      · rw [hdec]; exact a2
      · rw [a3]; simp [hmin]
      · rw [a3]
    · have heq : c = s := by omega
      have hmin : Nat.min c s = c := Nat.min_eq_left hle
      have hinv_s : BudgetInv n s c tt s (cfg.inputs 1)
          (run cmpBudgetM (2 * Nat.min c s) (run cmpBudgetM 2 cfg)) := by
        simpa [hmin, heq] using hinv
      have hfin := budget_finish_eq n s c tt (cfg.inputs 1) _ heq hinv_s
      obtain ⟨a1, a2, a3, a4, _, _⟩ := hfin
      have hdec : decide (c ≤ s) = true := by simp [hle]
      have hif : (if c ≤ s then (7 : Fin 9) else (8 : Fin 9)) = 7 := by simp [hle]
      refine ⟨?_, ?_, ?_, ?_, a4⟩
      · rw [hif]; exact a1
      · rw [hdec]; exact a2
      · rw [a3]; simp [hmin, heq]
      · rw [a3]
  · have hmin : Nat.min c s = s := Nat.min_eq_right (by omega)
    have hinv_s : BudgetInv n s c tt s (cfg.inputs 1)
        (run cmpBudgetM (2 * Nat.min c s) (run cmpBudgetM 2 cfg)) := by
      simpa [hmin] using hinv
    have hfin := budget_finish_gt n s c tt (cfg.inputs 1) _ (by omega) hinv_s
    obtain ⟨a1, a2, a3, a4, _, _⟩ := hfin
    have hdec : decide (c ≤ s) = false := by simp [hle]
    have hif : (if c ≤ s then (7 : Fin 9) else (8 : Fin 9)) = 8 := by simp [hle]
    refine ⟨?_, ?_, ?_, ?_, a4⟩
    · rw [hif]; exact a1
    · rw [hdec]; exact a2
    · rw [a3]; simp [hmin]
    · rw [a3]

/-- Instance form with `c = countGate ts`. -/
theorem cmpBudgetM_verdict_countGate (n s : Nat) (ts : List UCTok) (tt : BinStr)
    (cfg : Config 2 cmpBudgetM)
    (hc : cfg.state = 0)
    (h0 : cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + s + 2⟩)
    (hw : cfg.work.left = List.replicate (countGate ts) true) :
    cmpBudgetM.accept
        (run cmpBudgetM (2 * Nat.min (countGate ts) s + 4) cfg).state
      = decide (countGate ts ≤ s) :=
  (cmpBudgetM_verdict n s (countGate ts) tt cfg hc h0 hw).2.1

/-- The composite budget time after `countGateM`. -/
def countThenBudgetTime (ts : List UCTok) (s : Nat) : Nat :=
  ((encToks ts).length + 1) + (2 * Nat.min (countGate ts) s + 4)

/-- Residual composite: the five verdict machines are not yet transplanted into
one `Machine 2`.  The transplant needs (a) a tape-1 rewind to `0` after the arity
scan and again after the gate count, (b) a tape-0 rewind to `0` after the budget
comparison, and (c) a `CleanRun` branch combining the five verdict bits. -/
def GateEngineResidual (Mg : Machine 2) : Prop :=
  ∀ (_n s : Nat) (_tt : BinStr) (ts : List UCTok),
    Mg.isHalt (run Mg (countThenBudgetTime ts s) (startCfg Mg (fun _ => []))).state = true

#print axioms cmpBudgetM_absorbing
#print axioms budget_enter
#print axioms BudgetInv_run
#print axioms budget_finish_lt
#print axioms budget_finish_eq
#print axioms budget_finish_gt
#print axioms cmpBudgetM_verdict
#print axioms cmpBudgetM_verdict_countGate

end PVNP
