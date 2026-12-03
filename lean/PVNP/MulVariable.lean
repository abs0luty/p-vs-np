/-
An explicit two-tape machine computing the product `a * m` in unary.

Input tape `0` carries `List.replicate a true`, input tape `1` carries
`List.replicate m true`.  The machine writes `a * m` `true`s to its single work
tape and halts.  This proves `UnaryMulVariableExists` (`PVNP.LocalMulMachine`).

Strategy.  A sentinel `false` sits at the far (west) end of the work tape and is
never counted: at every outer-cycle boundary the work tape is

  `⟨List.replicate P true ++ [false], false, []⟩`

(P = product so far, head on the blank east of the run).  One outer cycle, with
the tape-0 head at position `i` and `P = i * m`:

* `OUTER` reads tape 0.  On `some` it advances the tape-0 head and enters
  `EMIT`; on `none` (after `a` cycles) it halts, moving the work head one cell
  west so that exactly `a * m` cells lie in `work.left`.
* `EMIT` scans tape 1 from position `0`, writing one `true` per symbol and
  advancing the work head east.  It stops on `none` (position `m`) with `P + m`
  product trues.
* `WEST` then pops the whole product run (signal: the sentinel `false`), dragging
  the tape-1 head left one cell per popped `true`; positions saturate at `0`, so
  after `P + m ≥ m` pops tape 1 is back at `0`.  The head ends west of the run.
* `EAST` scans back east across the product until the trailing `false`, restoring
  the cycle-boundary tape and leaving tape 1 at `0`.

No time bound is claimed (none is needed for the existence statement).  There is
no `sorry`, no `axiom`, no `native_decide`.
-/
import PVNP.LocalMulMachine
import PVNP.CookLevinLang

namespace PVNP

open Tseitin

set_option maxHeartbeats 4000000

/-! ## The state set -/

def mvINIT : Fin 8 := ⟨0, by omega⟩
def mvOUT  : Fin 8 := ⟨1, by omega⟩
def mvEMIT : Fin 8 := ⟨2, by omega⟩
def mvW0   : Fin 8 := ⟨3, by omega⟩
def mvWC   : Fin 8 := ⟨4, by omega⟩
def mvE0   : Fin 8 := ⟨5, by omega⟩
def mvEC   : Fin 8 := ⟨6, by omega⟩
def mvHALT : Fin 8 := ⟨7, by omega⟩

/-- The transition.  States: 0 init, 1 outer read, 2 emit, 3 west probe,
4 west check, 5 east probe, 6 east check, 7 halt.  Cells are written back
unchanged (`w`) except when a product `true` is emitted. -/
def mulVStep (q : Fin 8) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 8 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 => (mvOUT, false, Dir.R, fun _ => Dir.N)
  | 1 =>
      match σ 0 with
      | some _ => (mvEMIT, w, Dir.N, fun i => if i = 0 then Dir.R else Dir.N)
      | none   => (mvHALT, w, Dir.L, fun _ => Dir.N)
  | 2 =>
      match σ 1 with
      | some _ => (mvEMIT, true, Dir.R, fun i => if i = 1 then Dir.R else Dir.N)
      | none   => (mvW0, w, Dir.N, fun _ => Dir.N)
  | 3 => (mvWC, w, Dir.L, fun _ => Dir.N)
  | 4 =>
      if w then (mvW0, w, Dir.N, fun i => if i = 1 then Dir.L else Dir.N)
      else (mvE0, w, Dir.N, fun _ => Dir.N)
  | 5 => (mvEC, w, Dir.R, fun _ => Dir.N)
  | 6 =>
      if w then (mvE0, w, Dir.N, fun _ => Dir.N)
      else (mvOUT, w, Dir.N, fun _ => Dir.N)
  | _ => (mvHALT, w, Dir.N, fun _ => Dir.N)

/-- The unary product machine. -/
def mulVM : Machine 2 where
  Q      := 8
  start  := mvINIT
  isHalt q := decide (q.val = 7)
  accept q := decide (q.val = 7)
  step q σ w := mulVStep q σ w

/-! ## Transition evaluation lemmas -/

theorem mulVStep_init (σ : Fin 2 → Option Bool) (w : Bool) :
    mulVStep mvINIT σ w = (mvOUT, false, Dir.R, fun _ => Dir.N) := by
  simp [mulVStep, Fin.val_mk, mvINIT, mvOUT]

theorem mulVStep_out_some (σ : Fin 2 → Option Bool) (w : Bool) (b : Bool)
    (h : σ 0 = some b) :
    mulVStep mvOUT σ w = (mvEMIT, w, Dir.N, fun i => if i = 0 then Dir.R else Dir.N) := by
  simp [mulVStep, Fin.val_mk, mvOUT, mvEMIT, h]

theorem mulVStep_out_none (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 0 = none) :
    mulVStep mvOUT σ w = (mvHALT, w, Dir.L, fun _ => Dir.N) := by
  simp [mulVStep, Fin.val_mk, mvOUT, mvHALT, h]

theorem mulVStep_emit_some (σ : Fin 2 → Option Bool) (w : Bool) (b : Bool)
    (h : σ 1 = some b) :
    mulVStep mvEMIT σ w = (mvEMIT, true, Dir.R, fun i => if i = 1 then Dir.R else Dir.N) := by
  simp [mulVStep, Fin.val_mk, mvEMIT, h]

theorem mulVStep_emit_none (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = none) :
    mulVStep mvEMIT σ w = (mvW0, w, Dir.N, fun _ => Dir.N) := by
  simp [mulVStep, Fin.val_mk, mvEMIT, mvW0, h]

theorem mulVStep_w0 (σ : Fin 2 → Option Bool) (w : Bool) :
    mulVStep mvW0 σ w = (mvWC, w, Dir.L, fun _ => Dir.N) := by
  simp only [mulVStep, Fin.val_mk, mvW0]
  try simp

theorem mulVStep_wc_true (σ : Fin 2 → Option Bool) :
    mulVStep mvWC σ true = (mvW0, true, Dir.N, fun i => if i = 1 then Dir.L else Dir.N) := by
  simp only [mulVStep, Fin.val_mk, mvWC]
  try simp

theorem mulVStep_wc_false (σ : Fin 2 → Option Bool) :
    mulVStep mvWC σ false = (mvE0, false, Dir.N, fun _ => Dir.N) := by
  simp only [mulVStep, Fin.val_mk, mvWC]
  try simp

theorem mulVStep_e0 (σ : Fin 2 → Option Bool) (w : Bool) :
    mulVStep mvE0 σ w = (mvEC, w, Dir.R, fun _ => Dir.N) := by
  simp only [mulVStep, Fin.val_mk, mvE0]
  try simp

theorem mulVStep_ec_true (σ : Fin 2 → Option Bool) :
    mulVStep mvEC σ true = (mvE0, true, Dir.N, fun _ => Dir.N) := by
  simp only [mulVStep, Fin.val_mk, mvEC]
  try simp

theorem mulVStep_ec_false (σ : Fin 2 → Option Bool) :
    mulVStep mvEC σ false = (mvOUT, false, Dir.N, fun _ => Dir.N) := by
  simp only [mulVStep, Fin.val_mk, mvEC]
  try simp


/-! ## A uniform configuration constructor -/

/-- `C st x y p0 p1 wl wc wr` is the configuration with state `st`, input 0
`⟨x, p0⟩`, input 1 `⟨y, p1⟩`, and work tape `⟨wl, wc, wr⟩`. -/
def C (st : Fin 8) (x y : BinStr) (p0 p1 : Nat) (wl : List Bool) (wc : Bool) (wr : List Bool) :
    Config 2 mulVM :=
  { state := st, inputs := fun j => if j = 0 then (⟨x, p0⟩ : InTape) else ⟨y, p1⟩,
    work := ⟨wl, wc, wr⟩ }

theorem C_inputs0 (st : Fin 8) (x y : BinStr) (p0 p1 : Nat) (wl : List Bool) (wc : Bool)
    (wr : List Bool) : (C st x y p0 p1 wl wc wr).inputs 0 = ⟨x, p0⟩ := by
  simp [C]

theorem C_inputs1 (st : Fin 8) (x y : BinStr) (p0 p1 : Nat) (wl : List Bool) (wc : Bool)
    (wr : List Bool) : (C st x y p0 p1 wl wc wr).inputs 1 = ⟨y, p1⟩ := by
  simp [C]

/-! ## Phase `EMIT`: scan tape 1, emitting one `true` per symbol -/

/-- Emit-phase invariant: state `sEMIT`, tape-0 head at `i`, tape-1 head at `p`,
work tape holding `P` product trues over the sentinel `false`. -/
def EmInv (a m i P p : Nat) : Config 2 mulVM :=
  C mvEMIT (List.replicate a true) (List.replicate m true) i p
    (List.replicate P true ++ [false]) false []

/-- One emission step (when tape 1 has not been exhausted). -/
theorem emit_stepCfg (a m i P p : Nat) (hp : p < m) :
    stepCfg mulVM (EmInv a m i P p) = EmInv a m i (P + 1) (p + 1) := by
  unfold EmInv C
  simp only [stepCfg, mulVM, mulVStep, mvEMIT, Fin.val_mk, InTape.read, List.getElem?_replicate,
    if_pos hp, if_neg (by decide : ¬ ((1 : Fin 2) = 0)),
    List.replicate_succ, List.cons_append, Tape.write, Tape.move, Tape.moveR,
    InTape.move, InTape.moveR, List.headD_nil, List.tail_nil]
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  funext j
  by_cases hj : j = (0 : Fin 2)
  · subst hj; simp
  · have hj1 : j = (1 : Fin 2) := by have := j.isLt; omega
    subst hj1; simp

/-- The emission step reading past the end of tape 1. -/
theorem emit_termCfg (a m i P : Nat) :
    stepCfg mulVM (EmInv a m i P m) =
      C mvW0 (List.replicate a true) (List.replicate m true) i m
        (List.replicate P true ++ [false]) false [] := by
  unfold EmInv C
  simp only [stepCfg, mulVM, mulVStep, mvEMIT, mvW0, Fin.val_mk, InTape.read,
    List.getElem?_replicate,
    if_neg (by decide : ¬ ((1 : Fin 2) = 0)), Nat.lt_irrefl, if_false,
    Tape.write, Tape.move, InTape.move]

/-- Phase `EMIT`, invariant form: after `n ≤ m` steps, `P0 + n` trues emitted,
tape-1 head at `n`. -/
theorem emit_run (a m i P0 : Nat) :
    ∀ n, n ≤ m → run mulVM n (EmInv a m i P0 0) = EmInv a m i (P0 + n) n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hn
      have hn' : n < m := by omega
      show stepCfg mulVM (run mulVM n (EmInv a m i P0 0)) = EmInv a m i (P0 + (n + 1)) (n + 1)
      rw [ih (by omega), emit_stepCfg a m i (P0 + n) n hn']
      rw [show P0 + n + 1 = P0 + (n + 1) by omega]

/-- Executing the whole `EMIT` phase: `m + 1` steps reach the west probe with
`P0 + m` product trues and tape 1 at position `m`. -/
theorem emit_total (a m i P0 : Nat) :
    run mulVM (m + 1) (EmInv a m i P0 0) =
      C mvW0 (List.replicate a true) (List.replicate m true) i m
        (List.replicate (P0 + m) true ++ [false]) false [] := by
  rw [run_add mulVM m 1, emit_run a m i P0 m (Nat.le_refl m)]
  exact emit_termCfg a m i (P0 + m)


/-! ## Phase `WEST`: pop the product run, dragging tape 1 left -/

/-- Cell value after `t` pops: `false` at `t = 0`, else `true`. -/
def wCell : Nat → Bool
  | 0 => false
  | _ + 1 => true

/-- Right-of-head cells after `t` pops. -/
def wRight : Nat → List Bool
  | 0 => []
  | k + 1 => List.replicate k true ++ [false]

theorem wRight_succ (t : Nat) : wCell t :: wRight t = wRight (t + 1) := by
  cases t with
  | zero => rfl
  | succ k =>
      show true :: (List.replicate k true ++ [false]) = List.replicate (k + 1) true ++ [false]
      rw [List.replicate_succ, List.cons_append]

theorem wCell_succ (t : Nat) : wCell (t + 1) = true := by
  cases t <;> rfl

theorem rep_headD (r : Nat) :
    (List.replicate (r + 1) true ++ [false]).headD false = true := by
  rw [List.replicate_succ]; rfl

theorem rep_tail (r : Nat) :
    (List.replicate (r + 1) true ++ [false]).tail = List.replicate r true ++ [false] := by
  rw [List.replicate_succ]; rfl

/-- West-phase invariant: state `sW0`, `r` product trues still to pop, `t` pops
done, tape-1 head at `q - t`. -/
def WInv2 (a m i q r t : Nat) : Config 2 mulVM :=
  C mvW0 (List.replicate a true) (List.replicate m true) i (q - t)
    (List.replicate r true ++ [false]) (wCell t) (wRight t)

/-- East-phase start: state `sE0`, empty left, the whole product run (plus the
trailing `false`) to the right, tape-1 head at `q - P`. -/
def ECfg (a m i q P : Nat) : Config 2 mulVM :=
  C mvE0 (List.replicate a true) (List.replicate m true) i (q - P)
    [] false (List.replicate P true ++ [false])

/-- One pop (two steps): `r + 1` trues to `r`, one more tape-1 left move. -/
theorem winv_step (a m i q r t : Nat) :
    run mulVM 2 (WInv2 a m i q (r + 1) t) = WInv2 a m i q r (t + 1) := by
  show stepCfg mulVM (stepCfg mulVM (WInv2 a m i q (r + 1) t)) = WInv2 a m i q r (t + 1)
  unfold WInv2 C
  simp only [stepCfg, mulVM, mulVStep, mvW0, mvWC, Fin.val_mk, InTape.read,
    Tape.write, Tape.move, Tape.moveL, InTape.move, InTape.moveL,
    rep_headD, rep_tail, wRight_succ, wCell_succ, reduceIte, List.headD_cons,
    List.tail_cons]
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  funext j
  by_cases hj : j = (0 : Fin 2)
  · subst hj; simp
  · have hj1 : j = (1 : Fin 2) := by have := j.isLt; omega
    subst hj1; simp [InTape.move, InTape.moveL, Nat.sub_sub]

/-- West phase, invariant form: after `2 * r` steps, `r` pops done. -/
theorem west_aux (a m i q : Nat) :
    ∀ r t, run mulVM (2 * r) (WInv2 a m i q r t) = WInv2 a m i q 0 (t + r) := by
  intro r
  induction r with
  | zero => intro t; rfl
  | succ r ih =>
      intro t
      rw [show 2 * (r + 1) = 2 + 2 * r by omega, run_add mulVM 2 (2 * r)]
      rw [winv_step a m i q r t]
      rw [ih (t + 1)]
      congr 1
      omega

/-- The two terminating steps: from `WInv2 q 0 P` to the east-phase start. -/
theorem winv_term (a m i q P : Nat) :
    run mulVM 2 (WInv2 a m i q 0 P) = ECfg a m i q P := by
  show stepCfg mulVM (stepCfg mulVM (WInv2 a m i q 0 P)) = ECfg a m i q P
  unfold WInv2 ECfg C
  simp only [stepCfg, mulVM, mulVStep, mvW0, mvWC, mvE0, Fin.val_mk, InTape.read,
    Tape.write, Tape.move, Tape.moveL, InTape.move, InTape.moveL,
    List.replicate_zero, List.nil_append, List.headD_cons, List.tail_cons,
    wRight_succ]
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  funext j; simp

/-- Executing the whole `WEST` phase: `2 * P + 2` steps drag tape 1 left `P`
positions (saturating) and restore the work run for the east phase. -/
theorem west_run (a m i q P : Nat) :
    run mulVM (2 * P + 2) (WInv2 a m i q P 0) = ECfg a m i q P := by
  rw [show 2 * P + 2 = 2 * P + 2 by rfl, run_add mulVM (2 * P) 2]
  rw [show run mulVM (2 * P) (WInv2 a m i q P 0) = WInv2 a m i q 0 (0 + P) from
    west_aux a m i q P 0]
  rw [show 0 + P = P by omega]
  exact winv_term a m i q P


/-! ## Phase `EAST`: scan back across the product, restoring the tape -/

/-- Left-of-head cells after `t` east moves. -/
def eLeft : Nat → List Bool
  | 0 => []
  | k + 1 => List.replicate k true ++ [false]

/-- Cell value after `t` east moves. -/
def eCell : Nat → Bool
  | 0 => false
  | _ + 1 => true

theorem eLeft_succ (t : Nat) : eCell t :: eLeft t = eLeft (t + 1) := by
  cases t with
  | zero => rfl
  | succ k =>
      show true :: (List.replicate k true ++ [false]) = List.replicate (k + 1) true ++ [false]
      rw [List.replicate_succ, List.cons_append]

theorem eCell_succ (t : Nat) : eCell (t + 1) = true := by
  cases t <;> rfl

/-- East-phase invariant: state `sE0`, `s` product trues still to the right,
`t` east moves done, tape-1 head fixed at `p1`. -/
def EInv (a m i p1 s t : Nat) : Config 2 mulVM :=
  C mvE0 (List.replicate a true) (List.replicate m true) i p1
    (eLeft t) (eCell t) (List.replicate s true ++ [false])

/-- One east move (two steps): `s + 1` trues to the right become `s`. -/
theorem einv_step (a m i p1 s t : Nat) :
    run mulVM 2 (EInv a m i p1 (s + 1) t) = EInv a m i p1 s (t + 1) := by
  show stepCfg mulVM (stepCfg mulVM (EInv a m i p1 (s + 1) t)) = EInv a m i p1 s (t + 1)
  unfold EInv C
  simp only [stepCfg, mulVM, mulVStep, mvE0, mvEC, Fin.val_mk, InTape.read,
    Tape.write, Tape.move, Tape.moveR, InTape.move,
    rep_headD, rep_tail, eLeft_succ, eCell_succ, reduceIte]

/-- East phase, invariant form: after `2 * s` steps, `s` east moves done. -/
theorem east_aux (a m i p1 : Nat) :
    ∀ s t, run mulVM (2 * s) (EInv a m i p1 s t) = EInv a m i p1 0 (t + s) := by
  intro s
  induction s with
  | zero => intro t; rfl
  | succ s ih =>
      intro t
      rw [show 2 * (s + 1) = 2 + 2 * s by omega, run_add mulVM 2 (2 * s)]
      rw [einv_step a m i p1 s t]
      rw [ih (t + 1)]
      congr 1
      omega

/-- Boundary configuration: outer state, tape-0 head at `i`, tape-1 head at `p1`,
`P` product trues over the sentinel. -/
def Bnd (a m i P p1 : Nat) : Config 2 mulVM :=
  C mvOUT (List.replicate a true) (List.replicate m true) i p1
    (List.replicate P true ++ [false]) false []

/-- The two terminating east steps: from `EInv p1 0 t` to the boundary with `P = t`. -/
theorem einv_term (a m i p1 t : Nat) :
    run mulVM 2 (EInv a m i p1 0 t) = Bnd a m i t p1 := by
  show stepCfg mulVM (stepCfg mulVM (EInv a m i p1 0 t)) = Bnd a m i t p1
  unfold EInv Bnd C
  simp only [stepCfg, mulVM, mulVStep, mvE0, mvEC, mvOUT, Fin.val_mk, InTape.read,
    Tape.write, Tape.move, Tape.moveR, InTape.move,
    List.replicate_zero, List.nil_append, List.headD_cons, List.tail_cons,
    eLeft_succ]
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  funext j; simp

/-- Executing the whole `EAST` phase: `2 * P + 2` steps restore the boundary with
tape-1 head at `q - P`. -/
theorem east_run (a m i q P : Nat) :
    run mulVM (2 * P + 2) (ECfg a m i q P) = Bnd a m i P (q - P) := by
  rw [show ECfg a m i q P = EInv a m i (q - P) P 0 from by
    unfold ECfg EInv C eLeft eCell; rfl]
  rw [show 2 * P + 2 = 2 * P + 2 by rfl, run_add mulVM (2 * P) 2]
  rw [show run mulVM (2 * P) (EInv a m i (q - P) P 0) = EInv a m i (q - P) 0 (0 + P) from
    east_aux a m i (q - P) P 0]
  rw [show 0 + P = P by omega]
  exact einv_term a m i (q - P) P


/-! ## The outer loop and the product theorem -/

/-- `m ≤ (i + 1) * m`. -/
theorem le_succ_mul (i m : Nat) : m ≤ (i + 1) * m := by
  have h : 1 * m ≤ (i + 1) * m := Nat.mul_le_mul_right m (by omega)
  simpa using h

/-- Bridge: the `EMIT` output is the `WEST`-phase start (`P = i * m + m`). -/
theorem emit_to_winv (a m i : Nat) :
    C mvW0 (List.replicate a true) (List.replicate m true) (i + 1) m
        (List.replicate (i * m + m) true ++ [false]) false []
      = WInv2 a m (i + 1) m ((i + 1) * m) 0 := by
  unfold WInv2 C wCell wRight
  rw [← Nat.succ_mul i m]
  simp

/-- One outer step: `OUTER` reads tape 0 at position `i < a`, advances, and
enters `EMIT`. -/
theorem outer_step (a m i : Nat) (hi : i < a) :
    run mulVM 1 (Bnd a m i (i * m) 0) = EmInv a m (i + 1) (i * m) 0 := by
  show stepCfg mulVM (Bnd a m i (i * m) 0) = EmInv a m (i + 1) (i * m) 0
  unfold Bnd EmInv C
  simp only [stepCfg, mulVM, mulVStep, mvOUT, mvEMIT, Fin.val_mk, InTape.read,
    List.getElem?_replicate, if_pos hi, if_true, Tape.write, Tape.move, InTape.move, InTape.moveR]
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  funext j
  by_cases hj : j = (0 : Fin 2)
  · subst hj; simp [Bnd, C]
  · have hj1 : j = (1 : Fin 2) := by have := j.isLt; omega
    subst hj1; simp [Bnd, C]

/-- Time of one cycle: `OUTER` (1) + `EMIT` (`m+1`) + `WEST` + `EAST`. -/
def cycleTime (m i : Nat) : Nat :=
  1 + ((m + 1) + ((2 * ((i + 1) * m) + 2) + (2 * ((i + 1) * m) + 2)))

/-- One full cycle: `Bnd i` with `P = i * m` reaches `Bnd (i+1)` with
`P = (i+1) * m`. -/
theorem cycle_run (a m i : Nat) (hi : i < a) :
    run mulVM (cycleTime m i) (Bnd a m i (i * m) 0) =
      Bnd a m (i + 1) ((i + 1) * m) 0 := by
  unfold cycleTime
  rw [run_add mulVM 1 ((m + 1) + ((2 * ((i + 1) * m) + 2) + (2 * ((i + 1) * m) + 2)))]
  rw [outer_step a m i hi]
  rw [run_add mulVM (m + 1) ((2 * ((i + 1) * m) + 2) + (2 * ((i + 1) * m) + 2))]
  rw [emit_total a m (i + 1) (i * m)]
  rw [emit_to_winv a m i]
  rw [run_add mulVM (2 * ((i + 1) * m) + 2) (2 * ((i + 1) * m) + 2)]
  rw [west_run a m (i + 1) m ((i + 1) * m)]
  rw [east_run a m (i + 1) m ((i + 1) * m)]
  rw [show m - ((i + 1) * m) = 0 from Nat.sub_eq_zero_of_le (le_succ_mul i m)]

/-- Total time after `i` cycles: `1` for `INIT` plus the cycle times. -/
def T (m : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => T m i + cycleTime m i

/-- The `INIT` step creates the sentinel and reaches the boundary at `i = 0`. -/
theorem mvInit_run (a m : Nat) :
    run mulVM 1 (startCfg mulVM (tpair (List.replicate a true) (List.replicate m true))) =
      Bnd a m 0 0 0 := by
  show stepCfg mulVM (startCfg mulVM (tpair (List.replicate a true) (List.replicate m true)))
      = Bnd a m 0 0 0
  unfold startCfg Bnd C
  simp only [stepCfg, mulVM, mulVStep, mvINIT, mvOUT, Fin.val_mk, InTape.read,
    Tape.blank, Tape.write, Tape.move, Tape.moveR, List.replicate_zero, List.nil_append,
    List.headD_nil, List.tail_nil, InTape.move]
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  funext j
  by_cases hj : j = (0 : Fin 2)
  · subst hj; simp [tpair]
  · have hj1 : j = (1 : Fin 2) := by have := j.isLt; omega
    subst hj1; simp [tpair]

/-- The loop invariant: after `T m i` steps, the boundary config with tape-0 head
at `i` and `P = i * m`. -/
theorem loop_run (a m : Nat) :
    ∀ i, i ≤ a → run mulVM (T m i) (startCfg mulVM (tpair (List.replicate a true) (List.replicate m true)))
      = Bnd a m i (i * m) 0 := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [show T m 0 = 1 from rfl, Nat.zero_mul]
      exact mvInit_run a m
  | succ i ih =>
      intro hi
      rw [show T m (i + 1) = T m i + cycleTime m i from rfl,
        run_add mulVM (T m i) (cycleTime m i)]
      rw [ih (by omega)]
      exact cycle_run a m i (by omega)

/-- The halting step from the final boundary: `OUTER` reads `none`, moves the
work head one cell west, and halts; `work.left` loses exactly the sentinel. -/
theorem halt_cfg (a m : Nat) :
    (stepCfg mulVM (Bnd a m a (a * m) 0)).state = mvHALT ∧
    (stepCfg mulVM (Bnd a m a (a * m) 0)).work.left
      = (List.replicate (a * m) true ++ [false]).tail := by
  unfold Bnd C
  simp only [stepCfg, mulVM, mulVStep, mvOUT, mvHALT, Fin.val_mk, InTape.read,
    List.getElem?_replicate, Nat.lt_irrefl, if_true, if_false, Tape.write, Tape.move,
    Tape.moveL, InTape.move]
  exact ⟨trivial, trivial⟩

/-- **The product machine halts with `a * m` cells in `work.left`.** -/
theorem mulVM_halt_and_len (a m : Nat) :
    mulVM.isHalt
        (run mulVM (T m a + 1)
          (startCfg mulVM (tpair (List.replicate a true) (List.replicate m true)))).state = true ∧
    (run mulVM (T m a + 1)
          (startCfg mulVM (tpair (List.replicate a true) (List.replicate m true)))).work.left.length
        = a * m := by
  have hloop := loop_run a m a (Nat.le_refl a)
  have hrun : run mulVM (T m a + 1)
        (startCfg mulVM (tpair (List.replicate a true) (List.replicate m true)))
      = stepCfg mulVM (Bnd a m a (a * m) 0) := by
    rw [run_add mulVM (T m a) 1, hloop]
    rfl
  obtain ⟨hst, hleft⟩ := halt_cfg a m
  constructor
  · rw [hrun, hst]; rfl
  · rw [hrun, hleft, List.length_tail, List.length_append, List.length_replicate,
      List.length_singleton]
    omega

private theorem rep_true_snoc (s : Nat) :
    List.replicate s true ++ [true, false]
      = true :: (List.replicate s true ++ [false]) := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [List.replicate_succ]
      simp only [List.cons_append]
      rw [ih]

/-- **The halted work tape is the product in unary.**  `work.left` also counts the sentinel
`false`, so the semantic statement is about the tape content: a sentinel, then `a * m` trues,
then the sentinel on the east side. -/
theorem mulVM_halt_content (a m : Nat) :
    Tape.content (run mulVM (T m a + 1)
      (startCfg mulVM (tpair (List.replicate a true) (List.replicate m true)))).work
      = [false] ++ List.replicate (a * m) true ++ [false] := by
  have hloop := loop_run a m a (Nat.le_refl a)
  have hrun : run mulVM (T m a + 1)
        (startCfg mulVM (tpair (List.replicate a true) (List.replicate m true)))
      = stepCfg mulVM (Bnd a m a (a * m) 0) := by
    rw [run_add mulVM (T m a) 1, hloop]
    rfl
  rw [hrun]
  unfold Bnd C
  simp only [stepCfg, mulVM, mulVStep, mvOUT, mvHALT, Fin.val_mk, InTape.read,
    List.getElem?_replicate, Nat.lt_irrefl, if_true, if_false, Tape.write, Tape.move,
    Tape.moveL, InTape.move, Tape.content]
  cases h : a * m with
  | zero => simp
  | succ s =>
      rw [show (List.replicate (s + 1) true ++ [false]).tail
            = List.replicate s true ++ [false] from by
          rw [List.replicate_succ, List.cons_append, List.tail_cons]]
      rw [show (List.replicate (s + 1) true ++ [false]).headD false = true from by
          rw [List.replicate_succ, List.cons_append]; rfl]
      simp [List.reverse_append, rep_true_snoc, List.append_assoc]
      rw [List.replicate_succ, List.cons_append]

/-- **The variable unary product exists.**  An explicit `Machine 2` computes
`a * m` in unary on its work tape and halts. -/
theorem UnaryMulVariableExists_proof : UnaryMulVariableExists := by
  refine ⟨mulVM, fun a m => ⟨T m a + 1, ?_, ?_⟩⟩
  · exact (mulVM_halt_and_len a m).1
  · exact (mulVM_halt_and_len a m).2

/-! ### Axiom footprints -/

#print axioms mulVM_halt_and_len
#print axioms mulVM_halt_content
#print axioms UnaryMulVariableExists_proof
#print axioms emit_total
#print axioms west_run
#print axioms east_run
#print axioms cycle_run
#print axioms loop_run

end PVNP
