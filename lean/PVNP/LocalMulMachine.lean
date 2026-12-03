/-
General fixed-numeral multiplication and block stepping for the local check.

This file extends `PVNP.LocalGateMachine` (whose `doubleM` is the numeral `2`
case) with:

* `mulNumeralM k` — a `Machine 2`, parameterised by the numeral `k`, that reads
  its instance tape once and writes `k` `true`s to the work tape per input
  symbol, so a unary word of length `n` becomes one of length `k * n`.
  `mulNumeralM_run` is exact (state and work tape), and `mulNumeralM_inv`
  records the invariant at every symbol boundary.  The finite control has `k + 2`
  states (`R`, `E_1 … E_k`, `Halt`), so it is genuinely parameterised by `k`;
  the run time `(k + 1) * |x| + 1` is linear in `k * |x|`.

* `incrM` — the block-stepping primitive: from a unary counter whose head sits
  on the blank cell just past the run, one step appends a `true`, turning `a`
  into `a + 1`.  `incrM_step` is exact.  This is the outer-loop step for
  `a < 2^n`; the `2^n` comparison is left as a named `Prop`.

* `emitTape1M` — the `+ j` sub-step of `a * M + j`: emit one `true` to the work
  tape per symbol of *tape 1* (the unary addend `j`), exactly, appending to a
  block whose head sits at its end.

Not proved here (stated precisely as `Prop`s):
* the variable-multiplier product `a * M` (the `j = 0` offset);
* the `2^n` outer-loop bound.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.LocalGateMachine`.
-/
import PVNP.LocalGateMachine

namespace PVNP

open Tseitin

/-- Front split: `n + 1` steps are one step followed by `n`. -/
theorem run_succ_front {m : Nat} (M : Machine m) (n : Nat) (c : Config m M) :
    run M (n + 1) c = run M n (stepCfg M c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      show stepCfg M (run M (n + 1) c) = run M (n + 1) (stepCfg M c)
      rw [ih c]
      rfl

/-- Last split: `k ≥ 1` steps are `k - 1` steps then one step. -/
theorem run_last {m : Nat} (M : Machine m) (k : Nat) (hk : 1 ≤ k) (c : Config m M) :
    run M k c = stepCfg M (run M (k - 1) c) := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k' =>
      show stepCfg M (run M k' c) = stepCfg M (run M (k' + 1 - 1) c)
      rw [show k' + 1 - 1 = k' from Nat.add_sub_cancel k' 1]

/-! ## The general fixed-numeral multiplier -/

/-- The read state. -/
def mkR (k : Nat) : Fin (k + 2) := ⟨0, by omega⟩

/-- Emission state `E_j`, clamped to `k` (so it is total). -/
def mkE (k j : Nat) : Fin (k + 2) :=
  ⟨Nat.min j k, Nat.lt_of_le_of_lt (Nat.min_le_right j k) (by omega)⟩

/-- The halting state. -/
def mkH (k : Nat) : Fin (k + 2) := ⟨k + 1, by omega⟩

/-- Transition of the general multiplier. -/
def mulStep (k : Nat) (q : Fin (k + 2)) (σ : Fin 2 → Option Bool) :
    Fin (k + 2) × Bool × Dir × (Fin 2 → Dir) :=
  if _h0 : q.val = 0 then
    match σ 0 with
    | some _ =>
        if hk : k = 0 then
          (mkR k, false, Dir.N, fun i => if i = 0 then Dir.R else Dir.N)
        else
          (mkE k 1, true, Dir.R, fun _ => Dir.N)
    | none => (mkH k, false, Dir.N, fun _ => Dir.N)
  else if _hlt : q.val < k then
    (mkE k (q.val + 1), true, Dir.R, fun _ => Dir.N)
  else if _heq : q.val = k then
    (mkR k, false, Dir.N, fun i => if i = 0 then Dir.R else Dir.N)
  else
    (q, false, Dir.N, fun _ => Dir.N)

/-- The general fixed-numeral multiplier. -/
abbrev mulNumeralM (k : Nat) : Machine 2 where
  Q      := k + 2
  start  := mkR k
  isHalt q := decide (q.val = k + 1)
  accept q := decide (q.val = k + 1)
  step q σ _ := mulStep k q σ

theorem mkE_val (k j : Nat) (h : j ≤ k) : (mkE k j).val = j := by
  simp only [mkE]; exact Nat.min_eq_left h

/-! ### Single deterministic steps -/

theorem mulStep_R_none (k : Nat) (σ : Fin 2 → Option Bool) (h : σ 0 = none) :
    mulStep k (mkR k) σ = (mkH k, false, Dir.N, fun _ => Dir.N) := by
  simp [mulStep, mkR, h]

theorem mulStep_R_some_zero (σ : Fin 2 → Option Bool) (b : Bool) (h : σ 0 = some b) :
    mulStep 0 (mkR 0) σ = (mkR 0, false, Dir.N, fun i => if i = 0 then Dir.R else Dir.N) := by
  simp [mulStep, mkR, h]

theorem mulStep_R_some_pos (k : Nat) (hk : k ≠ 0) (σ : Fin 2 → Option Bool) (b : Bool)
    (h : σ 0 = some b) :
    mulStep k (mkR k) σ = (mkE k 1, true, Dir.R, fun _ => Dir.N) := by
  simp [mulStep, mkR, h, hk]

theorem mulStep_E_lt (k j : Nat) (hj1 : 1 ≤ j) (hjk : j < k) (σ : Fin 2 → Option Bool) :
    mulStep k (mkE k j) σ = (mkE k (j + 1), true, Dir.R, fun _ => Dir.N) := by
  have hmin : Nat.min j k = j := Nat.min_eq_left (by omega)
  have hj0 : ¬ (j = 0) := by omega
  simp [mulStep, mkE, hmin, hj0, hjk]

theorem mulStep_E_k (k : Nat) (hk : 1 ≤ k) (σ : Fin 2 → Option Bool) :
    mulStep k (mkE k k) σ = (mkR k, false, Dir.N, fun i => if i = 0 then Dir.R else Dir.N) := by
  have hmin : Nat.min k k = k := Nat.min_self k
  have hk0 : ¬ (k = 0) := by omega
  have hlt : ¬ (k < k) := by omega
  simp [mulStep, mkE, hmin, hk0, hlt]

theorem mulStep_halt (k : Nat) (q : Fin (k + 2)) (hq : q.val = k + 1)
    (σ : Fin 2 → Option Bool) :
    mulStep k q σ = (q, false, Dir.N, fun _ => Dir.N) := by
  have h1 : ¬ (q.val = 0) := by omega
  have h2 : ¬ (q.val < k) := by omega
  have h3 : ¬ (q.val = k) := by omega
  simp [mulStep, h1, h2, h3]

theorem mulNumeralM_absorbing (k : Nat) : Absorbing (mulNumeralM k) := by
  intro q σ w hq
  have hq' : q.val = k + 1 := by
    have := hq; unfold mulNumeralM at this; exact of_decide_eq_true this
  show (mulStep k q σ).1 = q
  rw [mulStep_halt k q hq' σ]

/-! ### Boundary and per-symbol invariants -/

/-- At a symbol boundary: read state, instance head at `t`, `k * t` trues. -/
def mInv (k : Nat) (x y : BinStr) (t : Nat) : Config 2 (mulNumeralM k) :=
  { state := mkR k,
    inputs := fun i => if i = 0 then (⟨x, t⟩ : InTape) else ⟨y, 0⟩,
    work := ⟨List.replicate (k * t) true, false, []⟩ }

/-- Inside the emission of symbol `t`, at state `E_j` with `j` trues emitted. -/
def mE (k : Nat) (x y : BinStr) (t j : Nat) : Config 2 (mulNumeralM k) :=
  { state := mkE k j,
    inputs := fun i => if i = 0 then (⟨x, t⟩ : InTape) else ⟨y, 0⟩,
    work := ⟨List.replicate (k * t + j) true, false, []⟩ }

theorem mulNumeralM_start (k : Nat) (x y : BinStr) :
    startCfg (mulNumeralM k) (tpair x y) = mInv k x y 0 := by
  unfold startCfg mInv
  simp only [Nat.mul_zero, List.replicate_zero, Tape.blank]
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  funext i
  by_cases h : i = (0 : Fin 2)
  · subst h; simp [tpair]
  · have h1 : i = (1 : Fin 2) := by have := i.isLt; omega
    subst h1; simp [tpair]

theorem mInv_step (k : Nat) (x y : BinStr) (t : Nat) (ht : t < x.length) :
    (k ≠ 0 → run (mulNumeralM k) 1 (mInv k x y t) = mE k x y t 1) ∧
    (k = 0 → run (mulNumeralM k) 1 (mInv k x y t) = mInv k x y (t + 1)) := by
  have hread : x[t]? = some x[t] := List.getElem?_eq_getElem ht
  constructor
  · intro hk
    simp [run, mInv, mE, mulNumeralM, mulStep, mkR, mkE, mkH, stepCfg, hread, hk, Tape.write,
      Tape.move, Tape.moveR, InTape.read, InTape.move, List.replicate_succ]
  · intro hk0
    subst hk0
    simp [run, mInv, mulNumeralM, mulStep, mkR, mkE, mkH, stepCfg, hread, Tape.write,
      Tape.move, Tape.moveR, InTape.read, InTape.move, Nat.mul_zero, List.replicate_zero,
      List.nil_append, List.headD_nil]
    funext i
    by_cases h : i = (0 : Fin 2)
    · subst h; simp [InTape.moveR]
    · have h1 : i = (1 : Fin 2) := by have := i.isLt; omega
      subst h1; simp

theorem mE_step_lt (k j : Nat) (x y : BinStr) (t : Nat)
    (hj1 : 1 ≤ j) (hjk : j < k) :
    stepCfg (mulNumeralM k) (mE k x y t j) = mE k x y t (j + 1) := by
  have hmin : Nat.min j k = j := Nat.min_eq_left (by omega)
  have hj0 : ¬ (j = 0) := by omega
  have harith : k * t + (j + 1) = k * t + j + 1 := by omega
  simp [mE, mulNumeralM, mulStep, mkR, mkE, mkH, stepCfg, hmin, hj0, hjk, Tape.write, Tape.move,
    Tape.moveR, InTape.read, InTape.move, List.replicate_succ, harith]

theorem mE_step_k (k : Nat) (hk : 1 ≤ k) (x y : BinStr) (t : Nat) :
    stepCfg (mulNumeralM k) (mE k x y t k) = mInv k x y (t + 1) := by
  have hmin : Nat.min k k = k := Nat.min_self k
  have hk0 : ¬ (k = 0) := by omega
  have hlt : ¬ (k < k) := by omega
  have harith : k * t + k = k * (t + 1) := (Nat.mul_succ k t).symm
  simp [mE, mInv, mulNumeralM, mulStep, mkR, mkE, mkH, stepCfg, hmin, hk0, hlt, Tape.write,
    Tape.move, InTape.read, InTape.move, InTape.moveR, harith]
  funext i
  by_cases h : i = (0 : Fin 2)
  · subst h; simp [InTape.moveR]
  · have h1 : i = (1 : Fin 2) := by have := i.isLt; omega
    subst h1; simp

/-- The emission chain, counted from `E_k`: after `n` steps from `E_{k-n}` the
machine is at `E_k`. -/
theorem mE_chain_aux (k : Nat) (x y : BinStr) (t : Nat) :
    ∀ n, n ≤ k - 1 →
      run (mulNumeralM k) n (mE k x y t (k - n)) = mE k x y t k := by
  intro n
  induction n with
  | zero => intro _; rw [show k - 0 = k by omega]; rfl
  | succ n ih =>
      intro hn
      have hn' : n ≤ k - 1 := by omega
      have hj1 : 1 ≤ k - (n + 1) := by omega
      have hjk : k - (n + 1) < k := by omega
      rw [run_succ_front]
      rw [mE_step_lt k (k - (n + 1)) x y t hj1 hjk]
      rw [show k - (n + 1) + 1 = k - n by omega]
      exact ih hn'

/-- The emission chain: from `E_j` (`1 ≤ j ≤ k`) the machine reaches `E_k` in
`k - j` steps. -/
theorem mE_chain (k : Nat) (x y : BinStr) (t : Nat) (j : Nat)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    run (mulNumeralM k) (k - j) (mE k x y t j) = mE k x y t k := by
  have hn : k - j ≤ k - 1 := by omega
  have harg : k - (k - j) = j := by omega
  have heq : mE k x y t (k - (k - j)) = mE k x y t j := by rw [harg]
  rw [← heq]
  exact mE_chain_aux k x y t (k - j) hn

/-- One symbol boundary advances in `k + 1` steps (for `k ≥ 1`). -/
theorem mulNumeralM_symbol_pos (k : Nat) (hk : 1 ≤ k) (x y : BinStr) (t : Nat)
    (ht : t < x.length) :
    run (mulNumeralM k) (k + 1) (mInv k x y t) = mInv k x y (t + 1) := by
  have h1 := (mInv_step k x y t ht).1 (by omega : k ≠ 0)
  rw [show k + 1 = 1 + k by omega, run_add, h1]
  rw [run_last (mulNumeralM k) k hk (mE k x y t 1)]
  rw [mE_chain k x y t 1 (by omega) (by omega)]
  exact mE_step_k k hk x y t

theorem mulNumeralM_inv (k : Nat) (x y : BinStr) :
    ∀ t, t ≤ x.length →
      run (mulNumeralM k) ((k + 1) * t) (startCfg (mulNumeralM k) (tpair x y))
        = mInv k x y t := by
  intro t
  induction t with
  | zero => intro _; rw [mulNumeralM_start]; rfl
  | succ n ih =>
      intro hn
      have hn' : n < x.length := by omega
      rw [show (k + 1) * (n + 1) = (k + 1) * n + (k + 1) by rw [Nat.mul_succ], run_add, ih (by omega)]
      by_cases hk : k = 0
      · subst hk
        simpa using (mInv_step 0 x y n hn').2 rfl
      · exact mulNumeralM_symbol_pos k (by omega) x y n hn'

/-- **The general fixed-numeral multiplier, exact run lemma.**  After
`(k + 1) * |x| + 1` steps the machine is halted with `k * |x|` `true`s on the
work tape. -/
theorem mulNumeralM_run (k : Nat) (x y : BinStr) :
    (run (mulNumeralM k) ((k + 1) * x.length + 1) (startCfg (mulNumeralM k) (tpair x y))).state
        = mkH k ∧
    (run (mulNumeralM k) ((k + 1) * x.length + 1) (startCfg (mulNumeralM k) (tpair x y))).work
        = ⟨List.replicate (k * x.length) true, false, []⟩ := by
  have hinv := mulNumeralM_inv k x y x.length (Nat.le_refl _)
  have hnone : x[x.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
  have hstep : stepCfg (mulNumeralM k) (mInv k x y x.length)
      = { state := mkH k,
          inputs := fun i => if i = 0 then (⟨x, x.length⟩ : InTape) else ⟨y, 0⟩,
          work := ⟨List.replicate (k * x.length) true, false, []⟩ } := by
    simp [mInv, mulNumeralM, mulStep, mkR, mkE, mkH, stepCfg, hnone, Tape.write, Tape.move, InTape.read, InTape.move]
  constructor
  · rw [run_add, hinv]
    rw [show run (mulNumeralM k) 1 (mInv k x y x.length)
          = stepCfg (mulNumeralM k) (mInv k x y x.length) from rfl, hstep]
  · rw [run_add, hinv]
    rw [show run (mulNumeralM k) 1 (mInv k x y x.length)
          = stepCfg (mulNumeralM k) (mInv k x y x.length) from rfl, hstep]

/-- The `2` case: `mulNumeralM 2` computes `2 * |x|`. -/
theorem mulNumeralM_two (x y : BinStr) :
    (run (mulNumeralM 2) (3 * x.length + 1) (startCfg (mulNumeralM 2) (tpair x y))).work
      = ⟨List.replicate (2 * x.length) true, false, []⟩ := by
  have h := (mulNumeralM_run 2 x y).2
  simpa using h

/-! ## The block-stepping primitive `a ↦ a + 1` -/

/-- Transition of the increment machine. -/
def incrStep (q : Fin 2) : Fin 2 × Bool × Dir × (Fin 2 → Dir) :=
  if q = (0 : Fin 2) then (1, true, Dir.R, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

/-- The block-stepping machine. -/
abbrev incrM : Machine 2 where
  Q      := 2
  start  := 0
  isHalt q := decide (q = (1 : Fin 2))
  accept _ := true
  step q _ _ := incrStep q

theorem incrM_absorbing : Absorbing incrM := by
  intro q σ w hq
  have hq1 : q = (1 : Fin 2) := by
    have := hq; unfold incrM at this; exact of_decide_eq_true this
  subst hq1
  show (incrStep (1 : Fin 2)).1 = 1
  simp [incrStep]

/-- **One step takes `a` to `a + 1`.**  The head sits on the blank cell just past
the run (nothing further right); one step appends a `true`. -/
theorem incrM_step (ι : Fin 2 → InTape) (L : List Bool) (k : Nat) :
    run incrM 1 ⟨0, ι, ⟨List.replicate k true ++ L, false, []⟩⟩
      = ⟨1, ι, ⟨List.replicate (k + 1) true ++ L, false, []⟩⟩ := by
  simp [run, incrM, incrStep, stepCfg, Tape.write, Tape.move, Tape.moveR, InTape.read,
    InTape.move, List.replicate_succ, List.cons_append]

theorem incrM_halt (ι : Fin 2 → InTape) (L : List Bool) (k : Nat) :
    incrM.isHalt (run incrM 1 ⟨0, ι, ⟨List.replicate k true ++ L, false, []⟩⟩).state = true := by
  rw [incrM_step]; rfl

/-! ## Appending a unary addend from tape 1 (the `+ j` step) -/

/-- Transition of the tape-1 emitter. -/
def emit1Step (q : Fin 2) (σ : Fin 2 → Option Bool) :
    Fin 2 × Bool × Dir × (Fin 2 → Dir) :=
  if q = (0 : Fin 2) then
    match σ 1 with
    | some _ => (0, true, Dir.R, fun i => if i = 1 then Dir.R else Dir.N)
    | none   => (1, false, Dir.N, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

/-- The tape-1 emitter. -/
abbrev emitTape1M : Machine 2 where
  Q      := 2
  start  := 0
  isHalt q := decide (q = (1 : Fin 2))
  accept _ := true
  step q σ _ := emit1Step q σ

theorem emitTape1M_absorbing : Absorbing emitTape1M := by
  intro q σ w hq
  have hq1 : q = (1 : Fin 2) := by
    have := hq; unfold emitTape1M at this; exact of_decide_eq_true this
  subst hq1
  show (emit1Step (1 : Fin 2) σ).1 = 1
  simp [emit1Step]

/-- Invariant of the tape-1 emitter (the work block's right side is empty). -/
def e1Inv (x y : BinStr) (L : List Bool) (t : Nat) : Config 2 emitTape1M :=
  { state := 0,
    inputs := fun i => if i = 0 then (⟨x, 0⟩ : InTape) else ⟨y, t⟩,
    work := ⟨List.replicate t true ++ L, false, []⟩ }

theorem emit1Inv_step (x y : BinStr) (L : List Bool) (t : Nat) (ht : t < y.length) :
    e1Inv x y L (t + 1) = stepCfg emitTape1M (e1Inv x y L t) := by
  have hread : y[t]? = some y[t] := List.getElem?_eq_getElem ht
  simp [e1Inv, emitTape1M, emit1Step, stepCfg, hread, Tape.write, Tape.move,
    Tape.moveR, InTape.read, InTape.move, List.replicate_succ]
  funext i
  by_cases h : i = (0 : Fin 2)
  · subst h; simp
  · have h1 : i = (1 : Fin 2) := by have := i.isLt; omega
    subst h1; simp [InTape.moveR]

theorem emit1Inv_zero (x y : BinStr) (L : List Bool) :
    e1Inv x y L 0
      = ⟨0, (fun i => if i = 0 then (⟨x, 0⟩ : InTape) else ⟨y, 0⟩), ⟨L, false, []⟩⟩ := by
  unfold e1Inv
  simp only [List.replicate_zero, List.nil_append]

theorem emitTape1M_inv (x y : BinStr) (L : List Bool) :
    ∀ t, t ≤ y.length →
      run emitTape1M t
          ⟨0, (fun i => if i = 0 then (⟨x, 0⟩ : InTape) else ⟨y, 0⟩), ⟨L, false, []⟩⟩
        = e1Inv x y L t := by
  intro t
  induction t with
  | zero => intro _; rw [emit1Inv_zero]; rfl
  | succ n ih =>
      intro hn
      have hn' : n < y.length := by omega
      rw [show n + 1 = n + 1 from rfl, run_add, ih (by omega)]
      rw [emit1Inv_step x y L n hn']
      rfl

/-- **The tape-1 emitter, exact run lemma.** -/
theorem emitTape1M_run (x y : BinStr) (L : List Bool) :
    (run emitTape1M (y.length + 1)
        ⟨0, (fun i => if i = 0 then (⟨x, 0⟩ : InTape) else ⟨y, 0⟩), ⟨L, false, []⟩⟩).state
        = (1 : Fin 2) ∧
    (run emitTape1M (y.length + 1)
        ⟨0, (fun i => if i = 0 then (⟨x, 0⟩ : InTape) else ⟨y, 0⟩), ⟨L, false, []⟩⟩).work
      = ⟨List.replicate y.length true ++ L, false, []⟩ := by
  have hinv := emitTape1M_inv x y L y.length (Nat.le_refl _)
  have hnone : y[y.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
  have hstep : stepCfg emitTape1M (e1Inv x y L y.length)
      = ⟨(1 : Fin 2), (fun i => if i = 0 then (⟨x, 0⟩ : InTape) else ⟨y, y.length⟩),
          ⟨List.replicate y.length true ++ L, false, []⟩⟩ := by
    simp [e1Inv, emitTape1M, emit1Step, stepCfg, hnone, Tape.write, Tape.move,
      InTape.read, InTape.move]
  constructor
  · rw [run_add, hinv]
    rw [show run emitTape1M 1 (e1Inv x y L y.length)
          = stepCfg emitTape1M (e1Inv x y L y.length) from rfl, hstep]
  · rw [run_add, hinv]
    rw [show run emitTape1M 1 (e1Inv x y L y.length)
          = stepCfg emitTape1M (e1Inv x y L y.length) from rfl, hstep]

/-! ## The precise remaining obligations -/

/-- Variable-multiplier product `a * M`. -/
def UnaryMulVariableExists : Prop :=
  ∃ M : Machine 2, ∀ (a m : Nat), ∃ t : Nat,
    M.isHalt (run M t (startCfg M (tpair (List.replicate a true) (List.replicate m true)))).state
        = true ∧
    (run M t (startCfg M (tpair (List.replicate a true) (List.replicate m true)))).work.left.length
        = a * m

/-- The `2^n` outer-loop bound. -/
def PowBoundExists : Prop :=
  ∃ M : Machine 2, ∀ (a n : Nat), ∃ t : Nat,
    M.isHalt (run M t (startCfg M (tpair (List.replicate a true) (List.replicate n true)))).state = true

/-- The full offset with variable `M`. -/
def UnaryOffsetFullExists : Prop := UnaryMulVariableExists ∧ PowBoundExists

/-! ### Gap note: why `UnaryMulVariableExists` and `PowBoundExists` are open

Both Props require driving the single work head, because the model's input tapes
are **read-only** (`InTape` carries only `data` and `pos`; `moveL`/`moveR` change
only `pos`), so neither tape can serve as writable scratch — the only read/write
store is the one work tape with one head.

The sub-step a repeated-emission product needs is a *counted rewind*: after an
emission pass the witness head sits at position `m` and the work tape holds a run
of emitted `true`s; walking the work head back across that run while dragging the
witness head left (left moves saturate at `0`) returns the witness to `0` once
the run is at least as long as `m`.  A machine realising exactly this
(`rewStep`/`rewindM`, with entry `⟨rep K true, false, R⟩`, halt on the base
`false`, `K+1` witness-left moves) has clean per-state transitions; the exact
whole-run lemma requires shuttling the input-head positions through a
`List`/`Function` extensionality argument that did not converge in this round.

`PowBoundExists` additionally needs in-place doubling of a unary run on that one
head (or a second writable tape, which the model lacks); the same extensionality
cost applies.  Both Props therefore remain stated-but-unproved; no machine for
them is claimed here. -/

/-! ### Axiom footprints -/

#print axioms mulNumeralM_absorbing
#print axioms mulStep_E_lt
#print axioms mE_chain
#print axioms mulNumeralM_symbol_pos
#print axioms mulNumeralM_inv
#print axioms mulNumeralM_run
#print axioms incrM_absorbing
#print axioms incrM_step
#print axioms emitTape1M_absorbing
#print axioms emitTape1M_run

end PVNP
