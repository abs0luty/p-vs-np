/-
The absolute-offset emitter `offsetEmitM`.

From tape 0 at position `0` holding `encNat n ++ encNat s ++ tt`, it walks right
through the `n` block, the `n`-terminator, the `s` block and the `s`-terminator,
emitting one `true` on the work tape per cell traversed, and halts at position
`n + s + 2` (the start of `tt`) with `work.left = replicate (n+s+2) true`.  Thus
the emitted run length is exactly the head offset of the budget staging.

States: `0` in the `n` block (no `false` seen yet); `1` in the `s` block (one
`false` seen); `2` halt (second `false` just traversed).

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateRewind`.
-/
import PVNP.GateRewind

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000

/-- Transition of `offsetEmitM`. -/
def emitStep (q : Fin 3) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 3 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 =>
      match σ 0 with
      | some true  => ((0 : Fin 3), true, Dir.R, dir0R)
      | some false => ((1 : Fin 3), true, Dir.R, dir0R)
      | none       => ((2 : Fin 3), false, Dir.N, fun _ => Dir.N)
  | 1 =>
      match σ 0 with
      | some true  => ((1 : Fin 3), true, Dir.R, dir0R)
      | some false => ((2 : Fin 3), true, Dir.R, dir0R)
      | none       => ((2 : Fin 3), false, Dir.N, fun _ => Dir.N)
  | _ => (q, false, Dir.N, fun _ => Dir.N)

/-- The absolute-offset emitter. -/
abbrev offsetEmitM : Machine 2 where
  Q      := 3
  start  := (0 : Fin 3)
  isHalt q := decide (q.val = 2)
  accept q := decide (q.val = 2)
  step q σ w := emitStep q σ w

theorem offsetEmitM_absorbing : Absorbing offsetEmitM := by
  intro q σ w hq
  have hq' : q.val = 2 := by
    have := hq; simp only [offsetEmitM, decide_eq_true_eq] at this; exact this
  have hq2 : q = (2 : Fin 3) := Fin.ext hq'
  subst hq2; show (emitStep (2 : Fin 3) σ w).1 = (2 : Fin 3); rfl

/-- Phase A invariant: `t` cells into the `n` block. -/
def EmitA (n s : Nat) (tt : BinStr) (t : Nat) (cfg : Config 2 offsetEmitM) : Prop :=
  cfg.state = (0 : Fin 3) ∧
    cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, t⟩ ∧
    cfg.work.left = List.replicate t true ∧
    cfg.work.cell = false ∧
    cfg.work.right = []

theorem EmitA_step (n s : Nat) (tt : BinStr) (t : Nat) (cfg : Config 2 offsetEmitM)
    (ht : t < n) (h : EmitA n s tt t cfg) :
    EmitA n s tt (t + 1) (stepCfg offsetEmitM cfg) := by
  obtain ⟨hst, hi, hw, hcell, hright⟩ := h
  have hread : (fun i : Fin 2 => InTape.read (cfg.inputs i)) 0 = some true := by
    show InTape.read (cfg.inputs 0) = some true
    rw [hi, List.append_assoc]
    exact encNat_append_true n t (encNat s ++ tt) ht
  have hs : emitStep cfg.state (fun i => InTape.read (cfg.inputs i)) cfg.work.cell
      = ((0 : Fin 3), true, Dir.R, dir0R) := by rw [hst]; simp [emitStep, hread]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (stepCfg offsetEmitM cfg).state = (0 : Fin 3)
    simp only [stepCfg]; rw [hs]
  · show (stepCfg offsetEmitM cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, t + 1⟩
    simp only [stepCfg]; rw [hs]
    change InTape.move (cfg.inputs 0) (if (0 : Fin 2) = 0 then Dir.R else Dir.N)
      = ⟨encNat n ++ encNat s ++ tt, t + 1⟩
    rw [if_pos rfl, hi]
    simp only [InTape.move, InTape.moveR]
  · show (stepCfg offsetEmitM cfg).work.left = List.replicate (t + 1) true
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw, List.replicate_succ]
  · show (stepCfg offsetEmitM cfg).work.cell = false
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hright]; rfl
  · show (stepCfg offsetEmitM cfg).work.right = []
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hright]; rfl

theorem EmitA_run (n s : Nat) (tt : BinStr) (cfg : Config 2 offsetEmitM)
    (h : EmitA n s tt 0 cfg) :
    ∀ t, t ≤ n → EmitA n s tt t (run offsetEmitM t cfg) := by
  intro t
  induction t with
  | zero => intro _; exact h
  | succ t ih =>
      intro ht
      show EmitA n s tt (t + 1) (stepCfg offsetEmitM (run offsetEmitM t cfg))
      exact EmitA_step n s tt t _ (by omega) (ih (by omega))

/-- The step onto the `n`-terminator: `n`-block finished, enter the `s` block. -/
theorem emitA_stop (n s : Nat) (tt : BinStr) (cfg : Config 2 offsetEmitM)
    (h : EmitA n s tt n cfg) :
    (stepCfg offsetEmitM cfg).state = (1 : Fin 3) ∧
    (stepCfg offsetEmitM cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + 1⟩ ∧
    (stepCfg offsetEmitM cfg).work.left = List.replicate (n + 1) true ∧
    (stepCfg offsetEmitM cfg).work.cell = false ∧
    (stepCfg offsetEmitM cfg).work.right = [] := by
  obtain ⟨hst, hi, hw, hcell, hright⟩ := h
  have hread : (fun i : Fin 2 => InTape.read (cfg.inputs i)) 0 = some false := by
    show InTape.read (cfg.inputs 0) = some false
    rw [hi, List.append_assoc]
    exact encNat_getElem?_self n (encNat s ++ tt)
  have hs : emitStep cfg.state (fun i => InTape.read (cfg.inputs i)) cfg.work.cell
      = ((1 : Fin 3), true, Dir.R, dir0R) := by rw [hst]; simp [emitStep, hread]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (stepCfg offsetEmitM cfg).state = (1 : Fin 3)
    simp only [stepCfg]; rw [hs]
  · show (stepCfg offsetEmitM cfg).inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + 1⟩
    simp only [stepCfg]; rw [hs]
    change InTape.move (cfg.inputs 0) (if (0 : Fin 2) = 0 then Dir.R else Dir.N)
      = ⟨encNat n ++ encNat s ++ tt, n + 1⟩
    rw [if_pos rfl, hi]
    simp only [InTape.move, InTape.moveR]
  · show (stepCfg offsetEmitM cfg).work.left = List.replicate (n + 1) true
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw, List.replicate_succ]
  · show (stepCfg offsetEmitM cfg).work.cell = false
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hright]; rfl
  · show (stepCfg offsetEmitM cfg).work.right = []
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hright]; rfl

/-- Phase B invariant: `t` cells into the `s` block. -/
def EmitB (n s : Nat) (tt : BinStr) (t : Nat) (cfg : Config 2 offsetEmitM) : Prop :=
  cfg.state = (1 : Fin 3) ∧
    cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, n + 1 + t⟩ ∧
    cfg.work.left = List.replicate (n + 1 + t) true ∧
    cfg.work.cell = false ∧
    cfg.work.right = []

theorem EmitB_step (n s : Nat) (tt : BinStr) (t : Nat) (cfg : Config 2 offsetEmitM)
    (ht : t < s) (h : EmitB n s tt t cfg) :
    EmitB n s tt (t + 1) (stepCfg offsetEmitM cfg) := by
  obtain ⟨hst, hi, hw, hcell, hright⟩ := h
  have hidx : (encNat n).length + t = n + 1 + t := by
    rw [show (encNat n).length = n + 1 by simp [encNat, List.length_replicate]]
  have hread : (fun i : Fin 2 => InTape.read (cfg.inputs i)) 0 = some true := by
    show InTape.read (cfg.inputs 0) = some true
    rw [hi]
    change (encNat n ++ encNat s ++ tt)[n + 1 + t]? = some true
    rw [← hidx, idx_read (encNat n) tt s t (by omega)]
    exact encNat_getElem?_lt s t ht
  have hs : emitStep cfg.state (fun i => InTape.read (cfg.inputs i)) cfg.work.cell
      = ((1 : Fin 3), true, Dir.R, dir0R) := by rw [hst]; simp [emitStep, hread]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (stepCfg offsetEmitM cfg).state = (1 : Fin 3)
    simp only [stepCfg]; rw [hs]
  · show (stepCfg offsetEmitM cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + 1 + (t + 1)⟩
    simp only [stepCfg]; rw [hs]
    change InTape.move (cfg.inputs 0) (if (0 : Fin 2) = 0 then Dir.R else Dir.N) = _
    rw [if_pos rfl, hi]
    simp only [InTape.move, InTape.moveR]
    rfl
  · show (stepCfg offsetEmitM cfg).work.left = List.replicate (n + 1 + (t + 1)) true
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw]
    rw [show n + 1 + (t + 1) = (n + 1 + t) + 1 by omega, List.replicate_succ]
  · show (stepCfg offsetEmitM cfg).work.cell = false
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hright]; rfl
  · show (stepCfg offsetEmitM cfg).work.right = []
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hright]; rfl

theorem EmitB_run (n s : Nat) (tt : BinStr) (cfg : Config 2 offsetEmitM)
    (h : EmitB n s tt 0 cfg) :
    ∀ t, t ≤ s → EmitB n s tt t (run offsetEmitM t cfg) := by
  intro t
  induction t with
  | zero => intro _; exact h
  | succ t ih =>
      intro ht
      show EmitB n s tt (t + 1) (stepCfg offsetEmitM (run offsetEmitM t cfg))
      exact EmitB_step n s tt t _ (by omega) (ih (by omega))

/-- The step onto the `s`-terminator: halt at the `tt` start. -/
theorem emitB_stop (n s : Nat) (tt : BinStr) (cfg : Config 2 offsetEmitM)
    (h : EmitB n s tt s cfg) :
    (stepCfg offsetEmitM cfg).state = (2 : Fin 3) ∧
    (stepCfg offsetEmitM cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + 1 + s + 1⟩ ∧
    (stepCfg offsetEmitM cfg).work.left = List.replicate (n + 1 + s + 1) true ∧
    (stepCfg offsetEmitM cfg).work.cell = false ∧
    (stepCfg offsetEmitM cfg).work.right = [] := by
  obtain ⟨hst, hi, hw, hcell, hright⟩ := h
  have hidx : (encNat n).length + s = n + 1 + s := by
    rw [show (encNat n).length = n + 1 by simp [encNat, List.length_replicate]]
  have hread : (fun i : Fin 2 => InTape.read (cfg.inputs i)) 0 = some false := by
    show InTape.read (cfg.inputs 0) = some false
    rw [hi]
    change (encNat n ++ encNat s ++ tt)[n + 1 + s]? = some false
    rw [← hidx, idx_read (encNat n) tt s s (by omega)]
    exact encNat_self s
  have hs : emitStep cfg.state (fun i => InTape.read (cfg.inputs i)) cfg.work.cell
      = ((2 : Fin 3), true, Dir.R, dir0R) := by rw [hst]; simp [emitStep, hread]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (stepCfg offsetEmitM cfg).state = (2 : Fin 3)
    simp only [stepCfg]; rw [hs]
  · show (stepCfg offsetEmitM cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + 1 + s + 1⟩
    simp only [stepCfg]; rw [hs]
    change InTape.move (cfg.inputs 0) (if (0 : Fin 2) = 0 then Dir.R else Dir.N) = _
    rw [if_pos rfl, hi]
    simp only [InTape.move, InTape.moveR]
  · show (stepCfg offsetEmitM cfg).work.left = List.replicate (n + 1 + s + 1) true
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw]
    rw [show n + 1 + s + 1 = (n + 1 + s) + 1 by omega, List.replicate_succ]
  · show (stepCfg offsetEmitM cfg).work.cell = false
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hright]; rfl
  · show (stepCfg offsetEmitM cfg).work.right = []
    simp only [stepCfg]; rw [hs]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hright]; rfl

/-- **Exact `offsetEmitM` run.**  From tape 0 at `0` with `encInst n s tt` and a
blank work tape, after `n+s+2` steps the machine halts at `tt`'s start with
`n+s+2` emitted trues. -/
theorem offsetEmit_run (n s : Nat) (tt : BinStr) (cfg : Config 2 offsetEmitM)
    (hs : cfg.state = 0)
    (hin : cfg.inputs 0 = ⟨encNat n ++ encNat s ++ tt, 0⟩)
    (hwl : cfg.work.left = []) (hwc : cfg.work.cell = false) (hwr : cfg.work.right = []) :
    (run offsetEmitM (n + 1 + s + 1) cfg).state = (2 : Fin 3) ∧
    offsetEmitM.isHalt (run offsetEmitM (n + 1 + s + 1) cfg).state = true ∧
    offsetEmitM.accept (run offsetEmitM (n + 1 + s + 1) cfg).state = true ∧
    (run offsetEmitM (n + 1 + s + 1) cfg).inputs 0
      = ⟨encNat n ++ encNat s ++ tt, n + 1 + s + 1⟩ ∧
    (run offsetEmitM (n + 1 + s + 1) cfg).work.left
      = List.replicate (n + 1 + s + 1) true ∧
    (run offsetEmitM (n + 1 + s + 1) cfg).work.cell = false ∧
    (run offsetEmitM (n + 1 + s + 1) cfg).work.right = [] := by
  -- phase A: n steps
  have hA0 : EmitA n s tt 0 cfg :=
    ⟨hs, by rw [hin], by rw [hwl]; rfl, hwc, hwr⟩
  have hA := EmitA_run n s tt cfg hA0 n (Nat.le_refl _)
  have hstopA := emitA_stop n s tt (run offsetEmitM n cfg) hA
  have hB0 : EmitB n s tt 0 (stepCfg offsetEmitM (run offsetEmitM n cfg)) :=
    ⟨hstopA.1, hstopA.2.1, hstopA.2.2.1, hstopA.2.2.2.1, hstopA.2.2.2.2⟩
  have hB := EmitB_run n s tt (stepCfg offsetEmitM (run offsetEmitM n cfg)) hB0 s (Nat.le_refl _)
  have hstopB := emitB_stop n s tt
    (run offsetEmitM s (stepCfg offsetEmitM (run offsetEmitM n cfg))) hB
  have hrunEq : run offsetEmitM (n + 1 + s + 1) cfg
      = stepCfg offsetEmitM
          (run offsetEmitM s (stepCfg offsetEmitM (run offsetEmitM n cfg))) := by
    rw [show n + 1 + s + 1 = (n + 1) + (s + 1) by omega, run_add, run_add]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrunEq]; exact hstopB.1
  · rw [hrunEq, hstopB.1]; rfl
  · rw [hrunEq, hstopB.1]; rfl
  · rw [hrunEq]; exact hstopB.2.1
  · rw [hrunEq]; exact hstopB.2.2.1
  · rw [hrunEq]; exact hstopB.2.2.2.1
  · rw [hrunEq]; exact hstopB.2.2.2.2

/-! ### Axiom footprints -/

#print axioms offsetEmitM_absorbing
#print axioms offsetEmit_run

end PVNP
