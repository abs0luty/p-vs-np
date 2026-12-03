/-
Two-region budget compare.

`cmpBudgetM` is re-analysed with the marked work layout

  `work.left = replicate m true ++ [false] ++ counter`

(head-first: the count run `replicate m true` is nearest the head, then a `false`
marker, then an arbitrary preserved run `counter`).  The budget only inspects the
head of the count run and moves left, so the verdict is unchanged; the marker
stops exhaustion before the counter is touched, and `counter` survives intact.
When `counter = replicate (n+s+2) true` (the `offsetEmitM` output), the length
exceeds the final tape-0 offset, so a following `rewindTo0M 0` lands at `0`.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateBudget`.
-/
import PVNP.GateBudget
import PVNP.GateRewind

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

/-- Tail of the marked layout when the count run is nonempty. -/
theorem marked_tail (m : Nat) (counter : BinStr) (hm : 0 < m) :
    (List.replicate m true ++ [false] ++ counter).tail
      = List.replicate (m - 1) true ++ [false] ++ counter := by
  rw [show m = (m - 1) + 1 by omega, List.replicate_succ]
  simp

/-- Head of the marked layout when the count run is nonempty. -/
theorem marked_headD (m : Nat) (counter : BinStr) (hm : 0 < m) :
    (List.replicate m true ++ [false] ++ counter).headD false = true := by
  rw [show m = (m - 1) + 1 by omega, List.replicate_succ]
  rfl

/-- Lockstep invariant with the marked layout. -/
def MInv (n s c : Nat) (tt counter : BinStr) (t : Nat) (u : InTape)
    (cfg : Config 2 cmpBudgetM) : Prop :=
  cfg.state = (2 : Fin 9) ∧
    cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + (s - t)⟩ ∧
    cfg.work.left = List.replicate (c - t) true ++ [false] ++ counter ∧
    cfg.inputs 1 = u

theorem MInv_step (n s c : Nat) (tt counter : BinStr) (t : Nat) (u : InTape)
    (cfg : Config 2 cmpBudgetM)
    (ht : t < Nat.min c s) (h : MInv n s c tt counter t u cfg) :
    MInv n s c tt counter (t + 1) u (run cmpBudgetM 2 cfg) := by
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
  have hw1 : (run cmpBudgetM 1 cfg).work.left
      = List.replicate (c - t - 1) true ++ [false] ++ counter := by
    show (stepCfg cmpBudgetM cfg).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, marked_tail (c - t) counter (by omega)]
  have hcell1 : (run cmpBudgetM 1 cfg).work.cell = true := by
    show (stepCfg cmpBudgetM cfg).work.cell = true
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, marked_headD (c - t) counter (by omega)]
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
    simp only [InTape.move, InTape.moveL]
    congr 1
    rw [Nat.add_sub_assoc (by omega : 1 ≤ s - t), ← Nat.sub_sub]
  have hwF : (run cmpBudgetM 2 cfg).work.left
      = List.replicate (c - (t + 1)) true ++ [false] ++ counter := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.left = _
    simp only [stepCfg]; rw [hs2]
    simp only [Tape.move, Tape.write]
    rw [hw1]
    rw [show c - (t + 1) = c - t - 1 from (Nat.sub_sub c t 1).symm]
  have hi1F : (run cmpBudgetM 2 cfg).inputs 1 = u := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 1 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 1) Dir.N = _
    rw [hi1_1]; rfl
  exact ⟨hcF, hi0F, hwF, hi1F⟩

theorem MInv_run (n s c : Nat) (tt counter : BinStr) (u : InTape)
    (cfg : Config 2 cmpBudgetM) (h : MInv n s c tt counter 0 u cfg) :
    ∀ t, t ≤ Nat.min c s → MInv n s c tt counter t u (run cmpBudgetM (2 * t) cfg) := by
  intro t
  induction t with
  | zero => intro _; exact h
  | succ t ih =>
      intro ht
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, run_add]
      exact MInv_step n s c tt counter t u (run cmpBudgetM (2 * t) cfg) (by omega) (ih (by omega))

/-- Entry with the marked layout (2 steps). -/
theorem marked_enter (n s c : Nat) (tt counter : BinStr) (cfg : Config 2 cmpBudgetM)
    (hc : cfg.state = 0)
    (h0 : cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + s + 2⟩)
    (hw : cfg.work.left = List.replicate c true ++ [false] ++ counter) :
    (run cmpBudgetM 2 cfg).state = (2 : Fin 9) ∧
    (run cmpBudgetM 2 cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + s⟩ ∧
    (run cmpBudgetM 2 cfg).work.left = List.replicate c true ++ [false] ++ counter ∧
    (run cmpBudgetM 2 cfg).inputs 1 = cfg.inputs 1 := by
  have hs0 : budgetStep cfg.state (fun j => InTape.read (cfg.inputs j)) cfg.work.cell
      = ((1 : Fin 9), false, Dir.N, dir0L) := by rw [hc]; rfl
  have hc1 : (run cmpBudgetM 1 cfg).state = (1 : Fin 9) := by
    show (stepCfg cmpBudgetM cfg).state = _
    simp only [stepCfg]; rw [hs0]
  have hi0_1 : (run cmpBudgetM 1 cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + s + 1⟩ := by
    show (stepCfg cmpBudgetM cfg).inputs 0 = _
    simp only [stepCfg]; rw [hs0]
    show InTape.move (cfg.inputs 0) Dir.L = _
    rw [h0]
    show ({ data := encNat n ++ encNat s ++ tt, pos := n + s + 2 } : InTape).move Dir.L = _
    simp only [InTape.move, InTape.moveL]; congr 1
  have hw1 : (run cmpBudgetM 1 cfg).work.left = List.replicate c true ++ [false] ++ counter := by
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
  have hw2 : (run cmpBudgetM 2 cfg).work.left = List.replicate c true ++ [false] ++ counter := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.left = _
    simp only [stepCfg]; rw [hs1]; simp [Tape.move, Tape.write, hw1]
  have hi1_2 : (run cmpBudgetM 2 cfg).inputs 1 = cfg.inputs 1 := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 1 = _
    simp only [stepCfg]; rw [hs1]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 1) Dir.N = _
    rw [hi1_1]; rfl
  exact ⟨hc2, hi0_2, hw2, hi1_2⟩

/-- `c ≤ s`: the count run is exhausted (or exactly matches the s-block); the
marker is consumed and the counter is exposed intact; accept. -/
theorem marked_finish_le (n s c : Nat) (tt counter : BinStr) (u : InTape)
    (cfg : Config 2 cmpBudgetM) (hle : c ≤ s) (h : MInv n s c tt counter (Nat.min c s) u cfg) :
    (run cmpBudgetM 2 cfg).state = (7 : Fin 9) ∧
    cmpBudgetM.accept (run cmpBudgetM 2 cfg).state = true ∧
    (run cmpBudgetM 2 cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + (s - Nat.min c s)⟩ ∧
    (run cmpBudgetM 2 cfg).inputs 1 = u ∧
    (run cmpBudgetM 2 cfg).work.left = counter ∧
    (run cmpBudgetM 2 cfg).work.cell = false := by
  obtain ⟨hst, hi0, hw, hi1⟩ := h
  have hmin : Nat.min c s = c := Nat.min_eq_left hle
  by_cases hlt : c < s
  · -- tape 0 still true; state 3; work exhausted (marker)
    have hpos_eq : (encNat n).length + (s - c - 1) = n + (s - c) := by
      rw [show (encNat n).length = n + 1 by simp [encNat, List.length_replicate]]; omega
    have h0read : (encNat n ++ encNat s ++ tt)[n + (s - c)]? = some true := by
      rw [← hpos_eq, idx_read (encNat n) tt s (s - c - 1) (by omega)]
      exact encNat_getElem?_lt s (s - c - 1) (by omega)
    have hr0 : (fun j : Fin 2 => InTape.read (cfg.inputs j)) 0 = some true := by
      show InTape.read (cfg.inputs 0) = some true; rw [hi0, hmin]; exact h0read
    have hs1 : budgetStep cfg.state (fun j => InTape.read (cfg.inputs j)) cfg.work.cell
        = ((3 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hst]; simp [budgetStep, hr0]
    have hc1 : (run cmpBudgetM 1 cfg).state = (3 : Fin 9) := by
      show (stepCfg cmpBudgetM cfg).state = _
      simp only [stepCfg]; rw [hs1]
    have hw1 : (run cmpBudgetM 1 cfg).work.left = counter := by
      show (stepCfg cmpBudgetM cfg).work.left = _
      simp only [stepCfg]; rw [hs1]
      simp only [Tape.move, Tape.moveL, Tape.write]
      rw [hw, hmin, show c - c = 0 by omega]
      rfl
    have hcell1 : (run cmpBudgetM 1 cfg).work.cell = false := by
      show (stepCfg cmpBudgetM cfg).work.cell = false
      simp only [stepCfg]; rw [hs1]
      simp only [Tape.move, Tape.moveL, Tape.write]
      rw [hw, hmin, show c - c = 0 by omega]
      rfl
    have hi0_1 : (run cmpBudgetM 1 cfg).inputs 0
        = ⟨encNat n ++ encNat s ++ tt, n + (s - c)⟩ := by
      show (stepCfg cmpBudgetM cfg).inputs 0 = _
      simp only [stepCfg]; rw [hs1, hi0, hmin]; rfl
    have hi1_1 : (run cmpBudgetM 1 cfg).inputs 1 = u := by
      show (stepCfg cmpBudgetM cfg).inputs 1 = _
      simp only [stepCfg]; rw [hs1, hi1]; rfl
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
      show InTape.move ((run cmpBudgetM 1 cfg).inputs 0) Dir.N = _
      rw [hi0_1]; rfl
    have hi1F : (run cmpBudgetM 2 cfg).inputs 1 = u := by
      show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 1 = _
      simp only [stepCfg]; rw [hs2]
      show InTape.move ((run cmpBudgetM 1 cfg).inputs 1) Dir.N = _
      rw [hi1_1]; rfl
    have hwF : (run cmpBudgetM 2 cfg).work.left = counter := by
      show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.left = _
      simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hw1]
    have hcellF : (run cmpBudgetM 2 cfg).work.cell = false := by
      show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.cell = false
      simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hcell1]
    refine ⟨hcF, ?_, ?_, hi1F, hwF, hcellF⟩
    · rw [hcF]; rfl
    · rw [hi0F, hmin]
  · -- c = s: tape 0 reads the n-terminator; marker; accept
    have heq : c = s := by omega
    have h0read : (encNat n ++ encNat s ++ tt)[n]? = some false := by
      rw [List.append_assoc]; exact encNat_getElem?_self n (encNat s ++ tt)
    have hr0 : (fun j : Fin 2 => InTape.read (cfg.inputs j)) 0 = some false := by
      show InTape.read (cfg.inputs 0) = some false
      rw [hi0, hmin, heq]
      rw [show n + (s - s) = n by omega]
      exact h0read
    have hs1 : budgetStep cfg.state (fun j => InTape.read (cfg.inputs j)) cfg.work.cell
        = ((4 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hst]; simp [budgetStep, hr0]
    have hc1 : (run cmpBudgetM 1 cfg).state = (4 : Fin 9) := by
      show (stepCfg cmpBudgetM cfg).state = _
      simp only [stepCfg]; rw [hs1]
    have hw1 : (run cmpBudgetM 1 cfg).work.left = counter := by
      show (stepCfg cmpBudgetM cfg).work.left = _
      simp only [stepCfg]; rw [hs1]
      simp only [Tape.move, Tape.moveL, Tape.write]
      rw [hw, hmin, heq, show s - s = 0 by omega]
      rfl
    have hcell1 : (run cmpBudgetM 1 cfg).work.cell = false := by
      show (stepCfg cmpBudgetM cfg).work.cell = false
      simp only [stepCfg]; rw [hs1]
      simp only [Tape.move, Tape.moveL, Tape.write]
      rw [hw, hmin, heq, show s - s = 0 by omega]
      rfl
    have hi0_1 : (run cmpBudgetM 1 cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n⟩ := by
      show (stepCfg cmpBudgetM cfg).inputs 0 = _
      simp only [stepCfg]; rw [hs1, hi0, hmin, heq]
      show InTape.move ({ data := encNat n ++ encNat s ++ tt, pos := n + (s - s) } : InTape) Dir.N = _
      rw [show n + (s - s) = n by omega]; rfl
    have hi1_1 : (run cmpBudgetM 1 cfg).inputs 1 = u := by
      show (stepCfg cmpBudgetM cfg).inputs 1 = _
      simp only [stepCfg]; rw [hs1, hi1]; rfl
    have hs2 : budgetStep (run cmpBudgetM 1 cfg).state
          (fun j => InTape.read ((run cmpBudgetM 1 cfg).inputs j)) (run cmpBudgetM 1 cfg).work.cell
        = ((7 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
    have hcF : (run cmpBudgetM 2 cfg).state = (7 : Fin 9) := by
      show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).state = _
      simp only [stepCfg]; rw [hs2]
    have hi0F : (run cmpBudgetM 2 cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n⟩ := by
      show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 0 = _
      simp only [stepCfg]; rw [hs2]
      show InTape.move ((run cmpBudgetM 1 cfg).inputs 0) Dir.N = _
      rw [hi0_1]; rfl
    have hi1F : (run cmpBudgetM 2 cfg).inputs 1 = u := by
      show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 1 = _
      simp only [stepCfg]; rw [hs2]
      show InTape.move ((run cmpBudgetM 1 cfg).inputs 1) Dir.N = _
      rw [hi1_1]; rfl
    have hwF : (run cmpBudgetM 2 cfg).work.left = counter := by
      show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.left = _
      simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hw1]
    have hcellF : (run cmpBudgetM 2 cfg).work.cell = false := by
      show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.cell = false
      simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hcell1]
    refine ⟨hcF, ?_, ?_, hi1F, hwF, hcellF⟩
    · rw [hcF]; rfl
    · rw [hi0F, hmin, heq]; simp

/-- `s < c`: a count true remains beyond the s-block; reject, counter intact
behind the remaining count run and the marker. -/
theorem marked_finish_gt (n s c : Nat) (tt counter : BinStr) (u : InTape)
    (cfg : Config 2 cmpBudgetM) (hgt : s < c) (h : MInv n s c tt counter (Nat.min c s) u cfg) :
    (run cmpBudgetM 2 cfg).state = (8 : Fin 9) ∧
    cmpBudgetM.accept (run cmpBudgetM 2 cfg).state = false ∧
    (run cmpBudgetM 2 cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n⟩ ∧
    (run cmpBudgetM 2 cfg).inputs 1 = u ∧
    (run cmpBudgetM 2 cfg).work.left
      = List.replicate (c - s - 1) true ++ [false] ++ counter ∧
    (run cmpBudgetM 2 cfg).work.cell = false := by
  obtain ⟨hst, hi0, hw, hi1⟩ := h
  have hmin : Nat.min c s = s := Nat.min_eq_right (by omega)
  have h0read : (encNat n ++ encNat s ++ tt)[n]? = some false := by
    rw [List.append_assoc]; exact encNat_getElem?_self n (encNat s ++ tt)
  have hr0 : (fun j : Fin 2 => InTape.read (cfg.inputs j)) 0 = some false := by
    show InTape.read (cfg.inputs 0) = some false
    rw [hi0, hmin]
    rw [show n + (s - s) = n by omega]
    exact h0read
  have hs1 : budgetStep cfg.state (fun j => InTape.read (cfg.inputs j)) cfg.work.cell
      = ((4 : Fin 9), false, Dir.L, fun _ => Dir.N) := by rw [hst]; simp [budgetStep, hr0]
  have hc1 : (run cmpBudgetM 1 cfg).state = (4 : Fin 9) := by
    show (stepCfg cmpBudgetM cfg).state = _
    simp only [stepCfg]; rw [hs1]
  have hw1 : (run cmpBudgetM 1 cfg).work.left
      = List.replicate (c - s - 1) true ++ [false] ++ counter := by
    show (stepCfg cmpBudgetM cfg).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, hmin, marked_tail (c - s) counter (by omega)]
  have hcell1 : (run cmpBudgetM 1 cfg).work.cell = true := by
    show (stepCfg cmpBudgetM cfg).work.cell = true
    simp only [stepCfg]; rw [hs1]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw, hmin, marked_headD (c - s) counter (by omega)]
  have hi0_1 : (run cmpBudgetM 1 cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n⟩ := by
    show (stepCfg cmpBudgetM cfg).inputs 0 = _
    simp only [stepCfg]; rw [hs1, hi0, hmin]
    show InTape.move ({ data := encNat n ++ encNat s ++ tt, pos := n + (s - s) } : InTape) Dir.N
      = ⟨encNat n ++ encNat s ++ tt, n⟩
    rw [show n + (s - s) = n by omega]
    rfl
  have hi1_1 : (run cmpBudgetM 1 cfg).inputs 1 = u := by
    show (stepCfg cmpBudgetM cfg).inputs 1 = _
    simp only [stepCfg]; rw [hs1, hi1]; rfl
  have hs2 : budgetStep (run cmpBudgetM 1 cfg).state
        (fun j => InTape.read ((run cmpBudgetM 1 cfg).inputs j)) (run cmpBudgetM 1 cfg).work.cell
      = ((8 : Fin 9), false, Dir.N, fun _ => Dir.N) := by rw [hc1, hcell1]; rfl
  have hcF : (run cmpBudgetM 2 cfg).state = (8 : Fin 9) := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).state = _
    simp only [stepCfg]; rw [hs2]
  have hi0F : (run cmpBudgetM 2 cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n⟩ := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 0 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 0) Dir.N = _
    rw [hi0_1]; rfl
  have hi1F : (run cmpBudgetM 2 cfg).inputs 1 = u := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).inputs 1 = _
    simp only [stepCfg]; rw [hs2]
    show InTape.move ((run cmpBudgetM 1 cfg).inputs 1) Dir.N = _
    rw [hi1_1]; rfl
  have hwF : (run cmpBudgetM 2 cfg).work.left
      = List.replicate (c - s - 1) true ++ [false] ++ counter := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.left = _
    simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write, hw1]
  have hcellF : (run cmpBudgetM 2 cfg).work.cell = false := by
    show (stepCfg cmpBudgetM (run cmpBudgetM 1 cfg)).work.cell = false
    simp only [stepCfg]; rw [hs2]; simp [Tape.move, Tape.write]
  refine ⟨hcF, ?_, hi0F, hi1F, hwF, hcellF⟩
  · rw [hcF]; rfl

/-- **The marked budget verdict.** -/
theorem cmpBudgetM_verdict_marked (n s c : Nat) (tt counter : BinStr) (cfg : Config 2 cmpBudgetM)
    (hc : cfg.state = 0)
    (h0 : cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + s + 2⟩)
    (hw : cfg.work.left = List.replicate c true ++ [false] ++ counter) :
    (run cmpBudgetM (2 * Nat.min c s + 4) cfg).state
        = (if c ≤ s then (7 : Fin 9) else (8 : Fin 9)) ∧
    cmpBudgetM.accept (run cmpBudgetM (2 * Nat.min c s + 4) cfg).state = decide (c ≤ s) ∧
    (run cmpBudgetM (2 * Nat.min c s + 4) cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + (s - Nat.min c s)⟩ ∧
    (run cmpBudgetM (2 * Nat.min c s + 4) cfg).inputs 1 = cfg.inputs 1 ∧
    (run cmpBudgetM (2 * Nat.min c s + 4) cfg).work.left
      = (if c ≤ s then counter
          else List.replicate (c - (Nat.min c s + 1)) true ++ [false] ++ counter) := by
  have he := marked_enter n s c tt counter cfg hc h0 hw
  obtain ⟨hc2, hi0_2, hw2, hi1_2⟩ := he
  have hinv0 : MInv n s c tt counter 0 (cfg.inputs 1) (run cmpBudgetM 2 cfg) :=
    ⟨hc2, by rw [hi0_2]; simp, by rw [hw2]; simp, hi1_2⟩
  have hinv := MInv_run n s c tt counter (cfg.inputs 1) (run cmpBudgetM 2 cfg) hinv0
    (Nat.min c s) (Nat.le_refl _)
  have hrunEq : run cmpBudgetM (2 * Nat.min c s + 4) cfg
      = run cmpBudgetM 2 (run cmpBudgetM (2 * Nat.min c s) (run cmpBudgetM 2 cfg)) := by
    rw [show 2 * Nat.min c s + 4 = (2 * Nat.min c s + 2) + 2 by omega, run_add]
    rw [show 2 * Nat.min c s + 2 = 2 + 2 * Nat.min c s by omega, run_add]
  rw [hrunEq]
  by_cases hle : c ≤ s
  · have hmin : Nat.min c s = c := Nat.min_eq_left hle
    have hfin := marked_finish_le n s c tt counter (cfg.inputs 1) _ hle hinv
    have hdec : decide (c ≤ s) = true := by simp [hle]
    have hif : (if c ≤ s then (7 : Fin 9) else (8 : Fin 9)) = 7 := by simp [hle]
    obtain ⟨a1, a2, a3, a4, a5, _⟩ := hfin
    refine ⟨?_, ?_, ?_, a4, ?_⟩
    · rw [hif]; exact a1
    · rw [hdec]; exact a2
    · rw [a3]
    · rw [a5]; simp [hle]
  · have hmin : Nat.min c s = s := Nat.min_eq_right (by omega)
    have hfin := marked_finish_gt n s c tt counter (cfg.inputs 1) _ (by omega) hinv
    have hdec : decide (c ≤ s) = false := by simp [hle]
    have hif : (if c ≤ s then (7 : Fin 9) else (8 : Fin 9)) = 8 := by simp [hle]
    obtain ⟨a1, a2, a3, a4, a5, _⟩ := hfin
    refine ⟨?_, ?_, ?_, a4, ?_⟩
    · rw [hif]; exact a1
    · rw [hdec]; exact a2
    · rw [a3, hmin]; simp
    · rw [a5, hmin]; simp [hle]; omega

/-- **Tape-0 leg: marked compare then rewind.**  With counter
`replicate (n+s+2) true`, after the compare (`2 * min + 4` steps) the verdict is
`decide (c ≤ s)`; on the accepting branch the counter is intact (length `n+s+2`,
at least the final offset `n+(s-min)`), and the handed-off `rewindTo0M 0` returns
tape 0's head to `0` in `2*(n+s+2)+2` further steps. -/
theorem budget_marked_then_rewind (n s c : Nat) (tt : BinStr) (cfg : Config 2 cmpBudgetM)
    (hc : cfg.state = 0)
    (h0 : cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + s + 2⟩)
    (hw : cfg.work.left = List.replicate c true ++ [false] ++ List.replicate (n + s + 2) true) :
    cmpBudgetM.accept
        (run cmpBudgetM (2 * Nat.min c s + 4) cfg).state = decide (c ≤ s) ∧
    (c ≤ s →
      ((run (rewindTo0M 0) (2 * (n + s + 2) + 2)
          ({ state := (0 : Fin 3),
             inputs := (run cmpBudgetM (2 * Nat.min c s + 4) cfg).inputs,
             work := (run cmpBudgetM (2 * Nat.min c s + 4) cfg).work }
            : Config 2 (rewindTo0M 0))).inputs 0).pos = 0) := by
  have hv := cmpBudgetM_verdict_marked n s c tt (List.replicate (n + s + 2) true) cfg hc h0 hw
  refine ⟨hv.2.1, ?_⟩
  intro hle
  have h1 : Nat.min c s ≤ s := Nat.min_le_right _ _
  have hin0 := hv.2.2.1
  have hwl : (run cmpBudgetM (2 * Nat.min c s + 4) cfg).work.left
      = List.replicate (n + s + 2) true := by
    rw [hv.2.2.2.2]; simp [hle]
  exact rewindTo0M_pos_zero 0 (encNat n ++ encNat s ++ tt)
    (n + s + 2) (n + (s - Nat.min c s)) _ rfl hin0 hwl (by omega)

/-! ### Axiom footprints -/

#print axioms marked_tail
#print axioms MInv_run
#print axioms marked_finish_le
#print axioms marked_finish_gt
#print axioms cmpBudgetM_verdict_marked
#print axioms budget_marked_then_rewind

end PVNP
