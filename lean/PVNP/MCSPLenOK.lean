/-
An explicit `Machine 2` deciding the instance-only length test

  `lenOK x = decide (tt.length = 2 ^ n)`,

where `decInst x = some (n, s, tt)`.  The machine itself is complete, and its
input phases (`phases_run`) and its halving sweep (`sweep_run`) are fully
verified below; the polynomial-time theorem `lenOK_polyTime2` is reduced to the
explicit loop obligation stated at the end of this file.

The machine is a single-work-tape device.  It

1. scans the first unary prefix `n` of the instance and writes `n` "driver"
   pairs on the work tape;
2. skips the second unary prefix `s`;
3. scans the truth table, writing one "value" pair per symbol (this counts
   `tt.length` in unary);
4. repeatedly halves the value counter once per driver pair, rejecting as soon
   as the value count is odd, and accepts exactly when a single value pair is
   left after all drivers are consumed.

Halving is the classical in-place trick: a unary counter is stored as a block
of `(true,false)` pairs; a left-to-right sweep keeps the first, third, fifth,
... active pair and rewrites the even-ranked active pairs to `(true,true)`.
Because the sweep only moves right, every phase of the machine is a monotone
scan, which keeps the correctness invariants simple.

No `sorry`, no `axiom`, no `native_decide`; imports are Lean 4 core plus
`PVNP.MCSPLocalMachine`.
-/
import PVNP.MCSPLocalMachine

namespace PVNP

/-! ## Control states -/

/-- Control states of the machine.  All are nullary so that case analysis is
finite and every state has a fixed numeric encoding. -/
inductive LenSt where
  | init0 | init1
  | p1e | p1o | sepO
  | p2 | p3e | p3o
  | rw0 | rwo0 | rwo1 | rwe00 | rwe01 | rwe10 | rwe11
  | ss0 | ss1
  | seD0S0 | seD1S0 | seHalveK | seHalveD | seFin0 | seFin1 | seFin2
  | soD0S0T | soD0S0F | soD1S0T | soD1S0F
  | soHalveKT | soHalveKF | soHalveDT | soHalveDF
  | soFinT0 | soFinT1 | soFinT2 | soFinF0 | soFinF1 | soFinF2
  | acc | rej
  deriving DecidableEq, Repr

namespace LenSt

/-- Numeric index of each state (0..39). -/
def idx : LenSt → Nat
  | init0 => 0 | init1 => 1 | p1e => 2 | p1o => 3 | sepO => 4
  | p2 => 5 | p3e => 6 | p3o => 7
  | rw0 => 8 | rwo0 => 9 | rwo1 => 10 | rwe00 => 11 | rwe01 => 12
  | rwe10 => 13 | rwe11 => 14 | ss0 => 15 | ss1 => 16
  | seD0S0 => 17 | seD1S0 => 18 | seHalveK => 19 | seHalveD => 20
  | seFin0 => 21 | seFin1 => 22 | seFin2 => 23
  | soD0S0T => 24 | soD0S0F => 25 | soD1S0T => 26 | soD1S0F => 27
  | soHalveKT => 28 | soHalveKF => 29 | soHalveDT => 30 | soHalveDF => 31
  | soFinT0 => 32 | soFinT1 => 33 | soFinT2 => 34
  | soFinF0 => 35 | soFinF1 => 36 | soFinF2 => 37
  | acc => 38 | rej => 39

/-- Inverse of `idx`. -/
def ofIdx : Nat → LenSt
  | 0 => init0 | 1 => init1 | 2 => p1e | 3 => p1o | 4 => sepO
  | 5 => p2 | 6 => p3e | 7 => p3o
  | 8 => rw0 | 9 => rwo0 | 10 => rwo1 | 11 => rwe00 | 12 => rwe01
  | 13 => rwe10 | 14 => rwe11 | 15 => ss0 | 16 => ss1
  | 17 => seD0S0 | 18 => seD1S0 | 19 => seHalveK | 20 => seHalveD
  | 21 => seFin0 | 22 => seFin1 | 23 => seFin2
  | 24 => soD0S0T | 25 => soD0S0F | 26 => soD1S0T | 27 => soD1S0F
  | 28 => soHalveKT | 29 => soHalveKF | 30 => soHalveDT | 31 => soHalveDF
  | 32 => soFinT0 | 33 => soFinT1 | 34 => soFinT2
  | 35 => soFinF0 | 36 => soFinF1 | 37 => soFinF2
  | 38 => acc | _ => rej

/-- Embedding into `Fin 40`. -/
def fin (s : LenSt) : Fin 40 := ⟨s.idx, by cases s <;> decide⟩

theorem ofIdx_fin (s : LenSt) : ofIdx (fin s).val = s := by
  cases s <;> rfl

end LenSt

/-! ## The transition function

`stepS s o w` dispatches on the logical state `s`, the instance-tape symbol `o`
(`= σ 0`) and the work cell `w`.  It returns the next logical state, the work
cell to write, the work-head direction, and the direction of instance tape 0.
The witness tape (tape 1) is never read and never moved. -/

def lenOKStepS : LenSt → Option Bool → Bool → (LenSt × Bool × Dir × Dir)
  | .init0, _, _ => (.init1, false, Dir.R, Dir.N)
  | .init1, _, _ => (.p1e, true, Dir.R, Dir.N)
  | .p1e, some true, _ => (.p1o, true, Dir.R, Dir.R)
  | .p1e, some false, _ => (.sepO, false, Dir.R, Dir.R)
  | .p1e, none, _ => (.sepO, false, Dir.R, Dir.N)
  | .p1o, _, _ => (.p1e, false, Dir.R, Dir.N)
  | .sepO, _, _ => (.p2, true, Dir.R, Dir.N)
  | .p2, some true, _ => (.p2, false, Dir.N, Dir.R)
  | .p2, some false, _ => (.p3e, false, Dir.N, Dir.R)
  | .p2, none, _ => (.p3e, false, Dir.N, Dir.N)
  | .p3e, some _, _ => (.p3o, true, Dir.R, Dir.R)
  | .p3e, none, _ => (.rw0, false, Dir.N, Dir.N)
  | .p3o, _, _ => (.p3e, false, Dir.R, Dir.N)
  | .rw0, _, _ => (.rwo0, false, Dir.L, Dir.N)
  | .rwo0, _, w => (if w then .rwe01 else .rwe00, w, Dir.L, Dir.N)
  | .rwo1, _, w => (if w then .rwe11 else .rwe10, w, Dir.L, Dir.N)
  | .rwe00, _, w => (.rwo0, w, Dir.L, Dir.N)
  | .rwe01, _, w => (if w then .rwo0 else .rwo1, w, Dir.L, Dir.N)
  | .rwe10, _, w => (.rwo1, w, Dir.L, Dir.N)
  | .rwe11, _, w => (if w then .rwo1 else .ss0, w, if w then Dir.L else Dir.N, Dir.N)
  | .ss0, _, _ => (.ss1, false, Dir.R, Dir.N)
  | .ss1, _, _ => (.seD0S0, true, Dir.R, Dir.N)
  | .seD0S0, _, w => (if w then .soD0S0T else .soD0S0F, w, Dir.R, Dir.N)
  | .seD1S0, _, w => (if w then .soD1S0T else .soD1S0F, w, Dir.R, Dir.N)
  | .seHalveK, _, w => (if w then .soHalveKT else .soHalveKF, w, Dir.R, Dir.N)
  | .seHalveD, _, w => (if w then .soHalveDT else .soHalveDF, w, Dir.R, Dir.N)
  | .seFin0, _, w => (if w then .soFinT0 else .soFinF0, w, Dir.R, Dir.N)
  | .seFin1, _, w => (if w then .soFinT1 else .soFinF1, w, Dir.R, Dir.N)
  | .seFin2, _, w => (if w then .soFinT2 else .soFinF2, w, Dir.R, Dir.N)
  | .soD0S0T, _, w => (if w then .seD0S0 else .seD1S0, true, Dir.R, Dir.N)
  | .soD0S0F, _, w => (if w then .seFin0 else .rej, w, Dir.R, Dir.N)
  | .soD1S0T, _, w => (.seD1S0, w, Dir.R, Dir.N)
  | .soD1S0F, _, w => (if w then .seHalveK else .rej, w, Dir.R, Dir.N)
  | .soHalveKT, _, w => (if w then .seHalveK else .seHalveD, w, Dir.R, Dir.N)
  | .soHalveKF, _, w => (if w then .rej else .rw0, w, if w then Dir.N else Dir.R, Dir.N)
  | .soHalveDT, _, w => (if w then .seHalveD else .seHalveK, true, Dir.R, Dir.N)
  | .soHalveDF, _, w => (.rej, w, Dir.R, Dir.N)
  | .soFinT0, _, w => (if w then .seFin0 else .seFin1, w, Dir.R, Dir.N)
  | .soFinT1, _, w => (if w then .seFin1 else .seFin2, w, Dir.R, Dir.N)
  | .soFinT2, _, w => (.seFin2, w, Dir.R, Dir.N)
  | .soFinF0, _, w => (.rej, w, Dir.R, Dir.N)
  | .soFinF1, _, w => (if w then .rej else .acc, w, Dir.R, Dir.N)
  | .soFinF2, _, w => (.rej, w, Dir.R, Dir.N)
  | .acc, _, w => (.acc, w, Dir.N, Dir.N)
  | .rej, _, w => (.rej, w, Dir.N, Dir.N)

/-- The length-check machine. -/
def lenOKM : Machine 2 where
  Q := 40
  start := LenSt.fin .init0
  isHalt q := q.val == 38 || q.val == 39
  accept q := q.val == 38
  step q σ w :=
    let r := lenOKStepS (LenSt.ofIdx q.val) (σ 0) w
    (LenSt.fin r.1, r.2.1, r.2.2.1,
      fun j => if j = 0 then r.2.2.2 else Dir.N)

/-- One transition of the machine, stated on logical states. -/
theorem lenOKM_step (s : LenSt) (σ : Fin 2 → Option Bool) (w : Bool) :
    lenOKM.step (LenSt.fin s) σ w =
      (LenSt.fin (lenOKStepS s (σ 0) w).1, (lenOKStepS s (σ 0) w).2.1,
        (lenOKStepS s (σ 0) w).2.2.1,
        fun j => if j = 0 then (lenOKStepS s (σ 0) w).2.2.2 else Dir.N) := by
  show (LenSt.fin (lenOKStepS (LenSt.ofIdx (LenSt.fin s).val) (σ 0) w).1, _) = _
  rw [LenSt.ofIdx_fin]

/-! ## Halting states and absorption -/

theorem lenOKM_isHalt_acc : lenOKM.isHalt (LenSt.fin .acc) = true := by decide
theorem lenOKM_isHalt_rej : lenOKM.isHalt (LenSt.fin .rej) = true := by decide
theorem lenOKM_accept_acc : lenOKM.accept (LenSt.fin .acc) = true := by decide
theorem lenOKM_accept_rej : lenOKM.accept (LenSt.fin .rej) = false := by decide
theorem lenOKM_acc_val : (LenSt.fin .acc).val = 38 := rfl
theorem lenOKM_rej_val : (LenSt.fin .rej).val = 39 := rfl
theorem lenOKM_isHalt_acc_iff {q : Fin 40} :
    lenOKM.isHalt q = true ↔ q = LenSt.fin .acc ∨ q = LenSt.fin .rej := by
  unfold lenOKM
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h)
    · left; exact Fin.ext (by rw [h]; rfl)
    · right; exact Fin.ext (by rw [h]; rfl)
  · rintro (h | h) <;> subst h <;> simp [lenOKM_acc_val, lenOKM_rej_val]

/-- The machine is absorbing: `acc` and `rej` are fixed points. -/
theorem lenOKM_absorbing : Absorbing lenOKM := by
  intro q σ w hq
  have hq' : q = LenSt.fin .acc ∨ q = LenSt.fin .rej :=
    lenOKM_isHalt_acc_iff.mp hq
  rcases hq' with h | h
  · rw [h]; show (lenOKM.step (LenSt.fin .acc) σ w).1 = LenSt.fin .acc
    rw [lenOKM_step]; rfl
  · rw [h]; show (lenOKM.step (LenSt.fin .rej) σ w).1 = LenSt.fin .rej
    rw [lenOKM_step]; rfl

end PVNP
namespace PVNP
open LenSt

/-! ## Sweep modes -/

inductive Smode where
  | d0s0 | d1s0 | halveK | halveD | fin0 | fin1 | fin2 | bad
  deriving DecidableEq, Repr

def evSt : Smode → LenSt
  | .d0s0 => .seD0S0 | .d1s0 => .seD1S0 | .halveK => .seHalveK | .halveD => .seHalveD
  | .fin0 => .seFin0 | .fin1 => .seFin1 | .fin2 => .seFin2 | .bad => .rej

def oddSt : Smode → Bool → LenSt
  | .d0s0, true => .soD0S0T | .d0s0, false => .soD0S0F
  | .d1s0, true => .soD1S0T | .d1s0, false => .soD1S0F
  | .halveK, true => .soHalveKT | .halveK, false => .soHalveKF
  | .halveD, true => .soHalveDT | .halveD, false => .soHalveDF
  | .fin0, true => .soFinT0 | .fin0, false => .soFinF0
  | .fin1, true => .soFinT1 | .fin1, false => .soFinF1
  | .fin2, true => .soFinT2 | .fin2, false => .soFinF2
  | .bad, _ => .rej

def blankSt : Smode → LenSt
  | .halveK => .rw0 | .fin1 => .acc | _ => .rej

def pairTrans : Smode → (Bool × Bool) → (Smode × (Bool × Bool))
  | .d0s0, (true, false) => (.d1s0, (true, true))
  | .d0s0, (true, true) => (.d0s0, (true, true))
  | .d0s0, (false, true) => (.fin0, (false, true))
  | .d0s0, (false, false) => (.fin0, (false, false))
  | .d1s0, (true, false) => (.d1s0, (true, false))
  | .d1s0, (true, true) => (.d1s0, (true, true))
  | .d1s0, (false, true) => (.halveK, (false, true))
  | .d1s0, (false, false) => (.halveK, (false, false))
  | .halveK, (true, false) => (.halveD, (true, false))
  | .halveK, (true, true) => (.halveK, (true, true))
  | .halveK, (false, true) => (.bad, (false, true))
  | .halveK, (false, false) => (.bad, (false, false))
  | .halveD, (true, false) => (.halveK, (true, true))
  | .halveD, (true, true) => (.halveD, (true, true))
  | .halveD, (false, true) => (.bad, (false, true))
  | .halveD, (false, false) => (.bad, (false, false))
  | .fin0, (true, false) => (.fin1, (true, false))
  | .fin0, (true, true) => (.fin0, (true, true))
  | .fin0, (false, true) => (.bad, (false, true))
  | .fin0, (false, false) => (.bad, (false, false))
  | .fin1, (true, false) => (.fin2, (true, false))
  | .fin1, (true, true) => (.fin1, (true, true))
  | .fin1, (false, true) => (.bad, (false, true))
  | .fin1, (false, false) => (.bad, (false, false))
  | .fin2, (true, false) => (.fin2, (true, false))
  | .fin2, (true, true) => (.fin2, (true, true))
  | .fin2, (false, true) => (.bad, (false, true))
  | .fin2, (false, false) => (.bad, (false, false))
  | .bad, p => (.bad, p)

/-- Reading the first cell of a pair, from an even sweep state. -/
theorem evenStep (m : Smode) (hm : m ≠ .bad) (o : Option Bool) (w : Bool) :
    lenOKStepS (evSt m) o w = (oddSt m w, w, Dir.R, Dir.N) := by
  cases m <;>
    first | exact absurd rfl hm | (cases w <;> rfl)

/-- Reading the second cell of a non-blank pair, from an odd sweep state. -/
theorem oddStep (m : Smode) (hm : m ≠ .bad) (o : Option Bool) (a w : Bool)
    (h : ¬ (a = false ∧ w = false))
    (hp : a = true ∨ m = .d0s0 ∨ m = .d1s0) :
    lenOKStepS (oddSt m a) o w =
      (evSt (pairTrans m (a, w)).1, (pairTrans m (a, w)).2.2, Dir.R, Dir.N) := by
  cases m <;> first | exact absurd rfl hm | (cases a <;> cases w <;> simp_all [oddSt, evSt, pairTrans, lenOKStepS])

/-- Reading the blank pair `(false,false)`. -/
theorem blankStep (m : Smode) (hm : m ≠ .bad) (o : Option Bool) :
    lenOKStepS (oddSt m false) o false = (blankSt m, false, Dir.R, Dir.N) := by
  cases m <;> first | exact absurd rfl hm | rfl

end PVNP
namespace PVNP

/-! ## Zipper steps -/

theorem work_R (L : List Bool) (a : Bool) (R : List Bool) (b : Bool) :
    Tape.move (Tape.write ⟨L, a, R⟩ b) Dir.R = ⟨b :: L, R.headD false, R.tail⟩ := rfl
theorem work_L (L : List Bool) (a : Bool) (R : List Bool) (b : Bool) :
    Tape.move (Tape.write ⟨L, a, R⟩ b) Dir.L = ⟨L.tail, L.headD false, b :: R⟩ := rfl
theorem work_N (L : List Bool) (a : Bool) (R : List Bool) (b : Bool) :
    Tape.move (Tape.write ⟨L, a, R⟩ b) Dir.N = ⟨L, b, R⟩ := rfl

/-- A configuration is described by its control state, the instance-tape head
position, and its work tape; the witness tape is irrelevant. -/
def P (x : BinStr) (c : Config 2 lenOKM) (st : LenSt) (ip : Nat) (wf : Tape) : Prop :=
  c.state = LenSt.fin st ∧ c.inputs 0 = ⟨x, ip⟩ ∧ c.work = wf

theorem stepCfg_lenOK (c : Config 2 lenOKM) (st : LenSt)
    (hs : c.state = LenSt.fin st) :
    stepCfg lenOKM c =
      { state := LenSt.fin (lenOKStepS st (InTape.read (c.inputs 0)) c.work.cell).1
        inputs := fun i => InTape.move (c.inputs i)
          (if i = 0 then (lenOKStepS st (InTape.read (c.inputs 0)) c.work.cell).2.2.2 else Dir.N)
        work := Tape.move (Tape.write c.work (lenOKStepS st (InTape.read (c.inputs 0)) c.work.cell).2.1)
          (lenOKStepS st (InTape.read (c.inputs 0)) c.work.cell).2.2.1 } := by
  unfold stepCfg
  rw [hs, lenOKM_step]

theorem P_step_R_N (x : BinStr) (c : Config 2 lenOKM) (st st' : LenSt) (ip : Nat) (wf : Tape)
    (b : Bool) (hP : P x c st ip wf)
    (h : lenOKStepS st (x[ip]?) wf.cell = (st', b, Dir.R, Dir.N)) :
    P x (stepCfg lenOKM c) st' ip (Tape.move (Tape.write wf b) Dir.R) := by
  obtain ⟨hs, hi, hw⟩ := hP
  have hread : InTape.read (c.inputs 0) = x[ip]? := by rw [hi]; rfl
  have hcell : c.work.cell = wf.cell := by rw [hw]
  rw [stepCfg_lenOK c st hs, hread, hcell, h]
  refine ⟨rfl, ?_, ?_⟩
  · simp [hi, InTape.move]
  · simp [hw]

theorem P_step_R_R (x : BinStr) (c : Config 2 lenOKM) (st st' : LenSt) (ip : Nat) (wf : Tape)
    (b : Bool) (hP : P x c st ip wf)
    (h : lenOKStepS st (x[ip]?) wf.cell = (st', b, Dir.R, Dir.R)) :
    P x (stepCfg lenOKM c) st' (ip+1) (Tape.move (Tape.write wf b) Dir.R) := by
  obtain ⟨hs, hi, hw⟩ := hP
  have hread : InTape.read (c.inputs 0) = x[ip]? := by rw [hi]; rfl
  have hcell : c.work.cell = wf.cell := by rw [hw]
  rw [stepCfg_lenOK c st hs, hread, hcell, h]
  refine ⟨rfl, ?_, ?_⟩
  · simp [hi, InTape.move, InTape.moveR]
  · simp [hw]

theorem P_step_N_N (x : BinStr) (c : Config 2 lenOKM) (st st' : LenSt) (ip : Nat) (wf : Tape)
    (b : Bool) (hP : P x c st ip wf)
    (h : lenOKStepS st (x[ip]?) wf.cell = (st', b, Dir.N, Dir.N)) :
    P x (stepCfg lenOKM c) st' ip (Tape.move (Tape.write wf b) Dir.N) := by
  obtain ⟨hs, hi, hw⟩ := hP
  have hread : InTape.read (c.inputs 0) = x[ip]? := by rw [hi]; rfl
  have hcell : c.work.cell = wf.cell := by rw [hw]
  rw [stepCfg_lenOK c st hs, hread, hcell, h]
  refine ⟨rfl, ?_, ?_⟩
  · simp [hi, InTape.move]
  · simp [hw]

theorem P_step_N_R (x : BinStr) (c : Config 2 lenOKM) (st st' : LenSt) (ip : Nat) (wf : Tape)
    (b : Bool) (hP : P x c st ip wf)
    (h : lenOKStepS st (x[ip]?) wf.cell = (st', b, Dir.N, Dir.R)) :
    P x (stepCfg lenOKM c) st' (ip+1) (Tape.move (Tape.write wf b) Dir.N) := by
  obtain ⟨hs, hi, hw⟩ := hP
  have hread : InTape.read (c.inputs 0) = x[ip]? := by rw [hi]; rfl
  have hcell : c.work.cell = wf.cell := by rw [hw]
  rw [stepCfg_lenOK c st hs, hread, hcell, h]
  refine ⟨rfl, ?_, ?_⟩
  · simp [hi, InTape.move, InTape.moveR]
  · simp [hw]

theorem P_step_L_N (x : BinStr) (c : Config 2 lenOKM) (st st' : LenSt) (ip : Nat) (wf : Tape)
    (b : Bool) (hP : P x c st ip wf)
    (h : lenOKStepS st (x[ip]?) wf.cell = (st', b, Dir.L, Dir.N)) :
    P x (stepCfg lenOKM c) st' ip (Tape.move (Tape.write wf b) Dir.L) := by
  obtain ⟨hs, hi, hw⟩ := hP
  have hread : InTape.read (c.inputs 0) = x[ip]? := by rw [hi]; rfl
  have hcell : c.work.cell = wf.cell := by rw [hw]
  rw [stepCfg_lenOK c st hs, hread, hcell, h]
  refine ⟨rfl, ?_, ?_⟩
  · simp [hi, InTape.move]
  · simp [hw]

/-- Two steps of a sweep on a non-blank pair. -/
theorem sweepPair_run (x : BinStr) (c : Config 2 lenOKM) (ip : Nat) (wf : Tape)
    (m : Smode) (hm : m ≠ .bad) (a b : Bool) (l r : List Bool)
    (hab : ¬ (a = false ∧ b = false))
    (hp : a = true ∨ m = .d0s0 ∨ m = .d1s0)
    (hP : P x c (evSt m) ip wf) (hw : wf = ⟨l, a, b :: r⟩) :
    P x (run lenOKM 2 c) (evSt (pairTrans m (a, b)).1) ip
      ⟨(pairTrans m (a, b)).2.2 :: a :: l, r.headD false, r.tail⟩ := by
  subst hw
  have h1 : P x (stepCfg lenOKM c) (oddSt m a) ip ⟨a :: l, b, r⟩ := by
    have := P_step_R_N x c (evSt m) (oddSt m a) ip ⟨l, a, b :: r⟩ a hP
      (evenStep m hm (x[ip]?) a)
    rwa [work_R] at this
  have h2 : P x (stepCfg lenOKM (stepCfg lenOKM c)) (evSt (pairTrans m (a, b)).1) ip
      ⟨(pairTrans m (a, b)).2.2 :: a :: l, r.headD false, r.tail⟩ := by
    have := P_step_R_N x (stepCfg lenOKM c) (oddSt m a) (evSt (pairTrans m (a, b)).1) ip
      ⟨a :: l, b, r⟩ (pairTrans m (a, b)).2.2 h1
      (oddStep m hm (x[ip]?) a b hab hp)
    rwa [work_R] at this
  simpa [run] using h2

/-- Two steps of a sweep on the blank pair (with the second blank cell implicit). -/
theorem blankPair_run (x : BinStr) (c : Config 2 lenOKM) (ip : Nat) (wf : Tape)
    (m : Smode) (hm : m ≠ .bad) (l : List Bool)
    (hP : P x c (evSt m) ip wf) (hw : wf = ⟨l, false, []⟩) :
    P x (run lenOKM 2 c) (blankSt m) ip ⟨false :: false :: l, false, []⟩ := by
  subst hw
  have h1 : P x (stepCfg lenOKM c) (oddSt m false) ip ⟨false :: l, false, []⟩ := by
    have := P_step_R_N x c (evSt m) (oddSt m false) ip ⟨l, false, []⟩ false hP
      (evenStep m hm (x[ip]?) false)
    rwa [work_R] at this
  have h2 : P x (stepCfg lenOKM (stepCfg lenOKM c)) (blankSt m) ip
      ⟨false :: false :: l, false, []⟩ := by
    have := P_step_R_N x (stepCfg lenOKM c) (oddSt m false) (blankSt m) ip
      ⟨false :: l, false, []⟩ false h1
      (blankStep m hm (x[ip]?))
    rwa [work_R] at this
  simpa [run] using h2

end PVNP
namespace PVNP

/-! ## Pair lists and the abstract sweep -/

def zipper (l : List Bool) (cs : List Bool) : Tape := ⟨l, cs.headD false, cs.tail⟩

def flatPs : List (Bool × Bool) → List Bool
  | [] => []
  | p :: ps => p.1 :: p.2 :: flatPs ps

def foldPs : Smode → List (Bool × Bool) → (Smode × List (Bool × Bool))
  | m, [] => (m, [])
  | m, p :: ps =>
      let q := pairTrans m p
      let t := foldPs q.1 ps
      (t.1, q.2 :: t.2)

/-- The pairs a sweep may legally traverse, starting in mode `m`. -/
def SweepOK : Smode → List (Bool × Bool) → Prop
  | m, [] => m ≠ .bad
  | m, p :: ps =>
      m ≠ .bad ∧ p ≠ ((false, false) : Bool × Bool) ∧
      (p.1 = true ∨ m = .d0s0 ∨ m = .d1s0) ∧ SweepOK (pairTrans m p).1 ps

theorem pairTrans_fst (m : Smode) (p : Bool × Bool) : (pairTrans m p).2.1 = p.1 := by
  cases m <;> rcases p with ⟨a, b⟩ <;> cases a <;> cases b <;> rfl

theorem flatPs_cons (p : Bool × Bool) (ps : List (Bool × Bool)) :
    flatPs (p :: ps) = p.1 :: p.2 :: flatPs ps := rfl

theorem run_add {k : Nat} (M : Machine k) (a b : Nat) (c : Config k M) :
    run M (a + b) c = run M b (run M a c) := by
  induction b with
  | zero => simp [run]
  | succ n ih =>
      rw [Nat.add_succ, run, ih, run]

/-- The sweep over a list of non-blank pairs. -/
theorem sweep_run (x : BinStr) (m : Smode) (ps : List (Bool × Bool))
    (c : Config 2 lenOKM) (ip : Nat) (wf : Tape) (l : List Bool)
    (hOK : SweepOK m ps) (hP : P x c (evSt m) ip wf)
    (hw : wf = zipper l (flatPs ps)) :
    P x (run lenOKM (2 * ps.length + 2) c)
      (blankSt (foldPs m ps).1) ip
      (zipper ([false, false] ++ (flatPs (foldPs m ps).2).reverse ++ l) []) := by
  induction ps generalizing m c ip wf l with
  | nil =>
      have hm : m ≠ .bad := hOK
      have hb := blankPair_run x c ip wf m hm l hP (by rw [hw]; rfl)
      simpa [foldPs, flatPs, zipper, run] using hb
  | cons p ps ih =>
      obtain ⟨pa, pb⟩ := p
      obtain ⟨hm, hne, hp, hOK'⟩ := hOK
      have hab : ¬ (pa = false ∧ pb = false) := by
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext h1 h2)
      have hw' : wf = ⟨l, pa, pb :: flatPs ps⟩ := by
        rw [hw]; simp [zipper, flatPs]
      have hstep := sweepPair_run x c ip wf m hm pa pb l
        (flatPs ps) hab hp hP hw'
      have hstep' : P x (run lenOKM 2 c) (evSt (pairTrans m (pa, pb)).1) ip
          (zipper ((pairTrans m (pa, pb)).2.2 :: pa :: l) (flatPs ps)) := by
        simpa only [zipper] using hstep
      have hih := ih (pairTrans m (pa, pb)).1 (run lenOKM 2 c) ip
        (zipper ((pairTrans m (pa, pb)).2.2 :: pa :: l) (flatPs ps))
        ((pairTrans m (pa, pb)).2.2 :: pa :: l) hOK' hstep' rfl
      have hlen : 2 * ((pa, pb) :: ps).length + 2 = 2 + (2 * ps.length + 2) := by
        simp [List.length_cons]; omega
      rw [hlen, run_add]
      have hfold : foldPs m ((pa, pb) :: ps) =
          ((foldPs (pairTrans m (pa, pb)).1 ps).1,
            (pairTrans m (pa, pb)).2 :: (foldPs (pairTrans m (pa, pb)).1 ps).2) := rfl
      rw [hfold]
      have heq : zipper ([false, false] ++
            (flatPs ((pairTrans m (pa, pb)).2 :: (foldPs (pairTrans m (pa, pb)).1 ps).2)).reverse ++ l) []
          = zipper ([false, false] ++
            (flatPs (foldPs (pairTrans m (pa, pb)).1 ps).2).reverse ++
            ((pairTrans m (pa, pb)).2.2 :: pa :: l)) [] := by
        rw [flatPs_cons, pairTrans_fst]
        simp [List.reverse_cons, List.append_assoc]
      rw [heq]
      exact hih

end PVNP
namespace PVNP

/-! ## Canonical work-tape encodings -/

def sentinelCells : List Bool := [false, true]
def sepCells : List Bool := [false, true]

def driverCells : Nat → List Bool
  | 0 => []
  | n + 1 => driverCells n ++ [true, false]

def mkWork (cells : List Bool) : Tape := ⟨cells.reverse, false, []⟩

theorem driverCells_succ (n : Nat) : driverCells (n + 1) = driverCells n ++ [true, false] := rfl

theorem mkWork_R (cells : List Bool) (b : Bool) :
    Tape.move (Tape.write (mkWork cells) b) Dir.R = mkWork (cells ++ [b]) := by
  simp [mkWork, Tape.move, Tape.moveR, Tape.write]

theorem mkWork_N (cells : List Bool) :
    Tape.move (Tape.write (mkWork cells) false) Dir.N = mkWork cells := by
  simp [mkWork, Tape.move, Tape.write]

/-! ## Input-head helpers -/

theorem getElem?_eq_head?_drop (x : BinStr) (p : Nat) :
    x[p]? = (x.drop p).head? := by
  induction p generalizing x with
  | zero => rw [List.drop_zero, List.head?_eq_getElem?]
  | succ n ih =>
      cases x with
      | nil => rfl
      | cons a xs =>
          rw [List.getElem?_cons_succ, List.drop_succ_cons]
          exact ih xs

theorem drop_succ_of_cons {x : BinStr} {p : Nat} {a : Bool} {ys : BinStr}
    (h : x.drop p = a :: ys) : x.drop (p + 1) = ys := by
  rw [← List.drop_drop (i := 1) (j := p) (l := x), h]
  rfl

/-- Symbols consumed by phase 1 in a suffix: the leading `true`s plus a
terminating `false` if one is present. -/
def unaryConsumed (ys : BinStr) : Nat :=
  (takeUnary ys).1 + (if (takeUnary ys).1 < ys.length then 1 else 0)

theorem unaryConsumed_nil : unaryConsumed ([] : BinStr) = 0 := rfl

theorem unaryConsumed_false (ys : BinStr) : unaryConsumed (false :: ys) = 1 := by
  simp [unaryConsumed, takeUnary]

theorem unaryConsumed_true (ys : BinStr) : unaryConsumed (true :: ys) = unaryConsumed ys + 1 := by
  simp only [unaryConsumed, takeUnary, List.length_cons]
  by_cases h : (takeUnary ys).1 < ys.length
  · simp [h]
  · simp [h]

/-! ## Initialisation -/

theorem init_run (x w : BinStr) :
    P x (run lenOKM 2 (startCfg lenOKM (tpair x w))) .p1e 0 (mkWork sentinelCells) := by
  have h0 : P x (startCfg lenOKM (tpair x w)) .init0 0 (mkWork []) := by
    exact ⟨rfl, rfl, rfl⟩
  have h1 : P x (stepCfg lenOKM (startCfg lenOKM (tpair x w))) .init1 0
      (mkWork [false]) := by
    have := P_step_R_N x (startCfg lenOKM (tpair x w)) .init0 .init1 0 (mkWork []) false h0
      (by rfl)
    rwa [mkWork_R] at this
  have h2 : P x (stepCfg lenOKM (stepCfg lenOKM (startCfg lenOKM (tpair x w)))) .p1e 0
      (mkWork [false, true]) := by
    have := P_step_R_N x (stepCfg lenOKM (startCfg lenOKM (tpair x w))) .init1 .p1e 0
      (mkWork [false]) true h1 (by rfl)
    rwa [mkWork_R] at this
  simpa [run, sentinelCells] using h2

theorem append_false_true (cells : List Bool) :
    cells ++ [false] ++ [true] = cells ++ [false, true] := by
  simp [List.append_assoc]

theorem append_true_false (cells : List Bool) :
    cells ++ [true] ++ [false] = cells ++ [true, false] := by
  simp [List.append_assoc]

/-! ## Phase 1: count the first unary prefix -/

theorem phase1_gen (x : BinStr) (p : Nat) (ys : BinStr)
    (hdrop : x.drop p = ys) (c : Config 2 lenOKM)
    (hP : P x c .p1e p (mkWork (sentinelCells ++ driverCells p))) :
    P x (run lenOKM (2 * (takeUnary ys).1 + 2) c) .p2 (p + unaryConsumed ys)
        (mkWork (sentinelCells ++ driverCells (p + (takeUnary ys).1) ++ sepCells))
      ∧ x.drop (p + unaryConsumed ys) = (takeUnary ys).2 := by
  induction ys generalizing p c with
  | nil =>
      have hread : x[p]? = none := by rw [getElem?_eq_head?_drop, hdrop]; rfl
      have h1 : P x (stepCfg lenOKM c) .sepO p
          (mkWork (sentinelCells ++ driverCells p ++ [false])) := by
        have := P_step_R_N x c .p1e .sepO p
          (mkWork (sentinelCells ++ driverCells p)) false hP (by rw [hread]; rfl)
        rwa [mkWork_R] at this
      have h2 : P x (stepCfg lenOKM (stepCfg lenOKM c)) .p2 p
          (mkWork (sentinelCells ++ driverCells p ++ [false, true])) := by
        have := P_step_R_N x (stepCfg lenOKM c) .sepO .p2 p
          (mkWork (sentinelCells ++ driverCells p ++ [false])) true h1 (by rfl)
        rw [mkWork_R, append_false_true] at this
        exact this
      refine ⟨?_, ?_⟩
      · simpa [run, unaryConsumed, takeUnary, sepCells, Nat.mul_zero] using h2
      · rw [unaryConsumed_nil, Nat.add_zero, hdrop]
        rfl
  | cons a ys' ih =>
      cases a with
      | false =>
          have hread : x[p]? = some false := by rw [getElem?_eq_head?_drop, hdrop]; rfl
          have h1 : P x (stepCfg lenOKM c) .sepO (p + 1)
              (mkWork (sentinelCells ++ driverCells p ++ [false])) := by
            have := P_step_R_R x c .p1e .sepO p
              (mkWork (sentinelCells ++ driverCells p)) false hP (by rw [hread]; rfl)
            rwa [mkWork_R] at this
          have h2 : P x (stepCfg lenOKM (stepCfg lenOKM c)) .p2 (p + 1)
              (mkWork (sentinelCells ++ driverCells p ++ [false, true])) := by
            have := P_step_R_N x (stepCfg lenOKM c) .sepO .p2 (p+1)
              (mkWork (sentinelCells ++ driverCells p ++ [false])) true h1 (by rfl)
            rw [mkWork_R, append_false_true] at this
            exact this
          refine ⟨?_, ?_⟩
          · simpa [run, unaryConsumed_false, takeUnary, sepCells, Nat.mul_zero,
              Nat.add_assoc] using h2
          · rw [unaryConsumed_false, takeUnary]
            exact drop_succ_of_cons hdrop
      | true =>
          have hread : x[p]? = some true := by rw [getElem?_eq_head?_drop, hdrop]; rfl
          have h1 : P x (stepCfg lenOKM c) .p1o (p + 1)
              (mkWork (sentinelCells ++ driverCells p ++ [true])) := by
            have := P_step_R_R x c .p1e .p1o p
              (mkWork (sentinelCells ++ driverCells p)) true hP (by rw [hread]; rfl)
            rwa [mkWork_R] at this
          have h2 : P x (stepCfg lenOKM (stepCfg lenOKM c)) .p1e (p + 1)
              (mkWork (sentinelCells ++ driverCells p ++ [true, false])) := by
            have := P_step_R_N x (stepCfg lenOKM c) .p1o .p1e (p+1)
              (mkWork (sentinelCells ++ driverCells p ++ [true])) false h1 (by rfl)
            rw [mkWork_R, append_true_false] at this
            exact this
          have h2' : P x (run lenOKM 2 c) .p1e (p + 1)
              (mkWork (sentinelCells ++ driverCells (p + 1))) := by
            have e : sentinelCells ++ driverCells p ++ [true, false]
                = sentinelCells ++ driverCells (p + 1) := by
              rw [driverCells_succ]; simp [List.append_assoc]
            rw [e] at h2
            simpa [run] using h2
          have hdrop' : x.drop (p + 1) = ys' := drop_succ_of_cons hdrop
          obtain ⟨hihP, hihD⟩ := ih (p + 1) hdrop' (run lenOKM 2 c) h2'
          refine ⟨?_, ?_⟩
          · have e : 2 * (takeUnary (true :: ys')).1 + 2
                = 2 + (2 * (takeUnary ys').1 + 2) := by
              simp [takeUnary]; omega
            rw [e, run_add]
            have e2 : p + unaryConsumed (true :: ys') = (p + 1) + unaryConsumed ys' := by
              rw [unaryConsumed_true]; omega
            have e3 : p + (takeUnary (true :: ys')).1
                = (p + 1) + (takeUnary ys').1 := by
              show p + ((takeUnary ys').1 + 1) = (p + 1) + (takeUnary ys').1
              omega
            rw [e2, e3]
            exact hihP
          · have e2 : p + unaryConsumed (true :: ys') = (p + 1) + unaryConsumed ys' := by
              rw [unaryConsumed_true]; omega
            rw [e2]
            exact hihD

end PVNP
namespace PVNP

theorem work_N_false (t : Tape) (h : t.cell = false) :
    Tape.move (Tape.write t false) Dir.N = t := by
  rcases t with ⟨l, c, r⟩
  simp only [Tape.write, Tape.move] at h ⊢
  subst h
  rfl

theorem driverCells_add (n m : Nat) : driverCells (n + m) = driverCells n ++ driverCells m := by
  induction m with
  | zero => simp [driverCells]
  | succ k ih =>
      rw [Nat.add_succ, driverCells_succ (n + k), ih, driverCells_succ k]
      simp [List.append_assoc]

theorem driverCells_cons (n : Nat) : driverCells (n + 1) = [true, false] ++ driverCells n := by
  rw [show n + 1 = 1 + n from by omega, driverCells_add]
  rfl

/-! ## Phase 2: skip the second unary prefix -/

theorem phase2_gen (x : BinStr) (p : Nat) (ys : BinStr)
    (hdrop : x.drop p = ys) (c : Config 2 lenOKM) (wf : Tape)
    (hP : P x c .p2 p wf) (hcell : wf.cell = false) :
    P x (run lenOKM ((takeUnary ys).1 + 1) c) .p3e (p + unaryConsumed ys) wf
      ∧ x.drop (p + unaryConsumed ys) = (takeUnary ys).2 := by
  induction ys generalizing p c wf with
  | nil =>
      have hread : x[p]? = none := by rw [getElem?_eq_head?_drop, hdrop]; rfl
      have h1 : P x (stepCfg lenOKM c) .p3e p wf := by
        have := P_step_N_N x c .p2 .p3e p wf false hP (by rw [hread]; rfl)
        rwa [work_N_false wf hcell] at this
      refine ⟨?_, ?_⟩
      · simpa [run, unaryConsumed, takeUnary] using h1
      · simpa [unaryConsumed, takeUnary] using hdrop
  | cons a ys' ih =>
      cases a with
      | true =>
          have hread : x[p]? = some true := by rw [getElem?_eq_head?_drop, hdrop]; rfl
          have h1 : P x (stepCfg lenOKM c) .p2 (p + 1) wf := by
            have := P_step_N_R x c .p2 .p2 p wf false hP (by rw [hread]; rfl)
            rwa [work_N_false wf hcell] at this
          have hd' : x.drop (p + 1) = ys' := drop_succ_of_cons hdrop
          obtain ⟨hihP, hihD⟩ := ih (p + 1) hd' (stepCfg lenOKM c) wf h1 hcell
          refine ⟨?_, ?_⟩
          · have e : (takeUnary (true :: ys')).1 + 1 = 1 + ((takeUnary ys').1 + 1) := by
              simp [takeUnary]; omega
            rw [e, run_add]
            have e2 : p + unaryConsumed (true :: ys') = (p + 1) + unaryConsumed ys' := by
              rw [unaryConsumed_true]; omega
            rw [e2]; exact hihP
          · have e2 : p + unaryConsumed (true :: ys') = (p + 1) + unaryConsumed ys' := by
              rw [unaryConsumed_true]; omega
            rw [e2]; exact hihD
      | false =>
          have hread : x[p]? = some false := by rw [getElem?_eq_head?_drop, hdrop]; rfl
          have h1 : P x (stepCfg lenOKM c) .p3e (p + 1) wf := by
            have := P_step_N_R x c .p2 .p3e p wf false hP (by rw [hread]; rfl)
            rwa [work_N_false wf hcell] at this
          refine ⟨?_, ?_⟩
          · simpa [run, unaryConsumed_false, takeUnary] using h1
          · rw [unaryConsumed_false, takeUnary]
            exact drop_succ_of_cons hdrop

/-! ## Phase 3: count the truth table -/

theorem phase3_gen (x : BinStr) (p : Nat) (ys : BinStr)
    (hdrop : x.drop p = ys) (c : Config 2 lenOKM) (cells : List Bool)
    (hP : P x c .p3e p (mkWork cells)) :
    P x (run lenOKM (2 * ys.length + 1) c) .rw0 (p + ys.length)
        (mkWork (cells ++ driverCells ys.length))
      ∧ x.drop (p + ys.length) = [] := by
  induction ys generalizing p c cells with
  | nil =>
      have hread : x[p]? = none := by rw [getElem?_eq_head?_drop, hdrop]; rfl
      have h1 : P x (stepCfg lenOKM c) .rw0 p (mkWork cells) := by
        have := P_step_N_N x c .p3e .rw0 p (mkWork cells) false hP (by rw [hread]; rfl)
        rwa [mkWork_N] at this
      refine ⟨?_, ?_⟩
      · simpa [run, Nat.mul_zero, driverCells] using h1
      · simpa [driverCells] using hdrop
  | cons a ys' ih =>
      have hread : x[p]? = some a := by rw [getElem?_eq_head?_drop, hdrop]; rfl
      have h1 : P x (stepCfg lenOKM c) .p3o (p + 1)
          (mkWork (cells ++ [true])) := by
        have := P_step_R_R x c .p3e .p3o p (mkWork cells) true hP (by rw [hread]; rfl)
        rwa [mkWork_R] at this
      have h2 : P x (stepCfg lenOKM (stepCfg lenOKM c)) .p3e (p + 1)
          (mkWork (cells ++ [true, false])) := by
        have := P_step_R_N x (stepCfg lenOKM c) .p3o .p3e (p+1)
          (mkWork (cells ++ [true])) false h1 (by rfl)
        rw [mkWork_R, append_true_false] at this
        exact this
      have hd' : x.drop (p + 1) = ys' := drop_succ_of_cons hdrop
      obtain ⟨hihP, hihD⟩ := ih (p + 1) hd' (run lenOKM 2 c) (cells ++ [true, false]) h2
      refine ⟨?_, ?_⟩
      · have e : 2 * (a :: ys').length + 1 = 2 + (2 * ys'.length + 1) := by
          simp [List.length_cons]; omega
        rw [e, run_add]
        have e2 : (cells ++ [true, false]) ++ driverCells ys'.length
            = cells ++ driverCells (a :: ys').length := by
          rw [show (a :: ys').length = ys'.length + 1 from rfl, driverCells_cons]
          simp [List.append_assoc]
        have e3 : p + (a :: ys').length = (p + 1) + ys'.length := by
          simp [List.length_cons]; omega
        rw [← e2, e3]
        exact hihP
      · rw [show p + (a :: ys').length = (p + 1) + ys'.length from by
              simp [List.length_cons]; omega]
        exact hihD

end PVNP
namespace PVNP

def phaseTotal (x : BinStr) : Nat :=
  2 + (2 * (takeUnary x).1 + 2)
    + ((takeUnary (takeUnary x).2).1 + 1)
    + (2 * ((takeUnary (takeUnary x).2).2).length + 1)

def afterPhaseCells (x : BinStr) : List Bool :=
  sentinelCells ++ driverCells (takeUnary x).1 ++ sepCells
    ++ driverCells (((takeUnary (takeUnary x).2).2).length)

/-- After the three input phases the machine is in `rw0` with the work tape
encoding `n` driver pairs, the separator, and `u` value pairs. -/
theorem phases_run (x w : BinStr) :
    ∃ c : Config 2 lenOKM,
      run lenOKM (phaseTotal x) (startCfg lenOKM (tpair x w)) = c
      ∧ c.state = LenSt.fin .rw0
      ∧ c.work = mkWork (afterPhaseCells x) := by
  have hinit := init_run x w
  obtain ⟨hP1, hD1⟩ := phase1_gen x 0 x rfl
    (run lenOKM 2 (startCfg lenOKM (tpair x w))) hinit
  simp only [Nat.zero_add] at hP1 hD1
  obtain ⟨hP2, hD2⟩ := phase2_gen x (unaryConsumed x) (takeUnary x).2 hD1
    (run lenOKM (2 * (takeUnary x).1 + 2) (run lenOKM 2 (startCfg lenOKM (tpair x w))))
    (mkWork (sentinelCells ++ driverCells (takeUnary x).1 ++ sepCells)) hP1 rfl
  obtain ⟨hP3, hD3⟩ := phase3_gen x (unaryConsumed x + unaryConsumed (takeUnary x).2)
    ((takeUnary (takeUnary x).2).2) hD2
    (run lenOKM ((takeUnary (takeUnary x).2).1 + 1)
      (run lenOKM (2 * (takeUnary x).1 + 2)
        (run lenOKM 2 (startCfg lenOKM (tpair x w)))))
    (sentinelCells ++ driverCells (takeUnary x).1 ++ sepCells) hP2
  refine ⟨run lenOKM (phaseTotal x) (startCfg lenOKM (tpair x w)), rfl, ?_, ?_⟩
  · rw [show phaseTotal x
        = 2 + ((2 * (takeUnary x).1 + 2)
            + (((takeUnary (takeUnary x).2).1 + 1)
              + (2 * ((takeUnary (takeUnary x).2).2).length + 1))) from by
          simp [phaseTotal]; omega,
      run_add, run_add, run_add]
    exact hP3.1
  · rw [show phaseTotal x
        = 2 + ((2 * (takeUnary x).1 + 2)
            + (((takeUnary (takeUnary x).2).1 + 1)
              + (2 * ((takeUnary (takeUnary x).2).2).length + 1))) from by
          simp [phaseTotal]; omega,
      run_add, run_add, run_add]
    exact hP3.2.2

end PVNP
namespace PVNP

/-! ## The precise remaining loop obligation

`phases_run` proves that after the three input phases the machine is in `rw0`
with work tape `mkWork (sentinelCells ++ regionCells n u)`, where
`n = (takeUnary x).1`, `u = ((takeUnary (takeUnary x).2).2).length`,
`regionCells n u = driverCells n ++ sepCells ++ driverCells u`, and
`regionPairs n u = replicate n (true,false) ++ [(false,true)] ++ replicate u (true,false)`.

The halving sweep is fully verified (`sweep_run`).  The *abstract round
arithmetic* is also fully verified, independently of the machine:

* `foldPs_region_active`: if `countTrue ds ≠ 0`, one sweep folds the status
  region to `halveK`/`halveD` (according to the parity of the value count) and
  maps `(ds, vs)` to `(consumeDriver ds, (halveAux true vs).2)`.
* `foldPs_region_empty` / `foldPs_fin0` / `blankSt_finMode` /
  `accept_blankSt_finMode`: with no driver left, the sweep enters the final
  counting mode and accepts exactly when the value count is `1`.
* `halveAux_count_even`: an even value count is halved.
* `halveIter_count`: after `k` sweeps, each finishing in keep mode,
  `countTrue vs = 2 ^ k * countTrue (halveIter k vs)`.

What is *not* yet proved is one machine-level scan and its packaging:

1. **Rewind.**  The intended conclusion is: from `rw0` on
   `mkWork (sentinelCells ++ regionCells n u ++ pad)`, for an all-`false` pad of
   even length `2q`, the machine reaches `seD0S0` in `2 * (n + u + 2 + q) + 3`
   steps with work tape `zipper [true,false] (flatPs (regionPairs n u) ++ pad')`
   for some all-`false` pad'.  Two corrections to the originally sketched
   statement are needed: the step count is `2S + 3`, not `2S + 2`, because the
   extra `rw0` step moves left off the head cell before the first pair is read;
   and the result carries a trailing blank, so the conclusion must be phrased
   with an all-`false` trailing pad (the sweep `sweep_run` already tolerates
   such a pad).  The scan counts the two `(false,true)` cells (the left
   sentinel and the separator).
2. **Round composition.**  Repeating the rewind and the (already proved) sweep
   `n` times; composing `foldPs_region_active` / `halveIter_count` with
   `halveAux_count_even` gives that, when no sweep rejects, the final value
   count is `u / 2 ^ n`, and the final sweep accepts iff it is `1`.
3. **Packaging.**  Accept iff `u = 2 ^ n`, i.e. `lenOK x`; the horizon is
   `phaseTotal x + O((n+u+2)^2) ≤ 100 * (|x| + |w| + 1) ^ 2`, yielding
   `lenOK_polyTime2 : PolyTime2 (fun x _ => lenOK x)` (the exact target is the
   `def LenOKPolyTime2` below).

No `sorry`, `axiom` or `native_decide` is used in the material above.
-/

#print axioms lenOKM_absorbing
#print axioms init_run
#print axioms phase1_gen
#print axioms phase2_gen
#print axioms phase3_gen
#print axioms phases_run
/-- The target theorem, proved once the loop obligation at the end of this file
(the rewind + repeated halving + count argument) is supplied. -/
def LenOKPolyTime2 : Prop := PolyTime2 (fun x _ => lenOK x)

#print axioms sweep_run

end PVNP
namespace PVNP

/-- Status encoding of a counter pair: `true` = active `(true,false)`,
`false` = deleted `(true,true)`. -/
def pairOf (b : Bool) : Bool × Bool := if b then (true, false) else (true, true)

def sepPair : Bool × Bool := (false, true)

def regionCells (n u : Nat) : List Bool :=
  driverCells n ++ sepCells ++ driverCells u

def regionPairs (n u : Nat) : List (Bool × Bool) :=
  List.replicate n (true, false) ++ [sepPair] ++ List.replicate u (true, false)

theorem flatPs_append (a b : List (Bool × Bool)) :
    flatPs (a ++ b) = flatPs a ++ flatPs b := by
  induction a with
  | nil => rfl
  | cons p ps ih => simp [flatPs, ih]

theorem flatPs_replicate_active (n : Nat) :
    flatPs (List.replicate n (true, false)) = driverCells n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ]
      show (true, false).1 :: (true, false).2 :: flatPs (List.replicate k (true, false))
        = driverCells (k + 1)
      rw [ih]
      show [true, false] ++ driverCells k = driverCells (k + 1)
      rw [← driverCells_cons]

theorem flatPs_regionPairs (n u : Nat) :
    flatPs (regionPairs n u) = regionCells n u := by
  simp [regionPairs, regionCells, flatPs_append, flatPs_replicate_active, flatPs_cons,
    sepCells, sepPair, List.append_assoc]

def countTrue : List Bool → Nat
  | [] => 0
  | true :: xs => countTrue xs + 1
  | false :: xs => countTrue xs

/-- One halving sweep on a status list, starting with action `keep` for the next
active pair.  Returns the action for the next sweep and the new statuses. -/
def halveAux : Bool → List Bool → Bool × List Bool
  | keep, [] => (keep, [])
  | keep, b :: bs =>
      if b then
        let r := halveAux (!keep) bs
        (r.1, keep :: r.2)
      else
        let r := halveAux keep bs
        (r.1, false :: r.2)

theorem foldPs_halve_gen (vs : List Bool) :
    ∀ (keep : Bool),
      foldPs (if keep then .halveK else .halveD) (vs.map pairOf) =
        ((if (halveAux keep vs).1 then .halveK else .halveD),
          (halveAux keep vs).2.map pairOf) := by
  induction vs with
  | nil => intro keep; cases keep <;> rfl
  | cons b bs ih =>
      intro keep
      cases b with
      | false =>
          cases keep with
          | false =>
              apply Prod.ext
              · simpa [foldPs, pairTrans, pairOf, halveAux, List.map_cons] using congrArg Prod.fst (ih false)
              · simpa [foldPs, pairTrans, pairOf, halveAux, List.map_cons] using congrArg Prod.snd (ih false)
          | true =>
              apply Prod.ext
              · simpa [foldPs, pairTrans, pairOf, halveAux, List.map_cons] using congrArg Prod.fst (ih true)
              · simpa [foldPs, pairTrans, pairOf, halveAux, List.map_cons] using congrArg Prod.snd (ih true)
      | true =>
          cases keep with
          | false =>
              apply Prod.ext
              · simpa [foldPs, pairTrans, pairOf, halveAux, List.map_cons] using congrArg Prod.fst (ih true)
              · simpa [foldPs, pairTrans, pairOf, halveAux, List.map_cons] using congrArg Prod.snd (ih true)
          | true =>
              apply Prod.ext
              · simpa [foldPs, pairTrans, pairOf, halveAux, List.map_cons] using congrArg Prod.fst (ih false)
              · simpa [foldPs, pairTrans, pairOf, halveAux, List.map_cons] using congrArg Prod.snd (ih false)

/-- Counting lemma for a full halving sweep started in keep mode: the number of
active pairs after the sweep is exactly `countTrue vs / 2` when the count is
even (equivalently, the sweep finishes in keep mode). -/
theorem halveAux_count_gen (vs : List Bool) :
    ∀ (s : Bool),
      countTrue vs + (if s then (if (halveAux s vs).1 then 0 else 1) else 0)
        = 2 * countTrue (halveAux s vs).2
          + (if s then 0 else (if (halveAux s vs).1 then 1 else 0)) := by
  induction vs with
  | nil => intro s; cases s <;> simp [halveAux, countTrue]
  | cons b bs ih =>
      intro s
      cases b with
      | false =>
          cases s with
          | false =>
              cases hr : (halveAux false bs).1 <;>
                simp [halveAux, countTrue, hr] at ih ⊢ <;> omega
          | true =>
              cases hr : (halveAux true bs).1 <;>
                simp [halveAux, countTrue, hr] at ih ⊢ <;> omega
      | true =>
          cases s with
          | false =>
              cases hr : (halveAux true bs).1 <;>
                simp [halveAux, countTrue, hr] at ih ⊢ <;> omega
          | true =>
              cases hr : (halveAux false bs).1 <;>
                simp [halveAux, countTrue, hr] at ih ⊢ <;> omega

end PVNP
namespace PVNP

def consumeDriver : List Bool → List Bool
  | [] => []
  | true :: xs => false :: xs
  | false :: xs => false :: consumeDriver xs

theorem foldPs_d1s0 (ds : List Bool) :
    foldPs .d1s0 (ds.map pairOf) = (.d1s0, ds.map pairOf) := by
  induction ds with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [foldPs, pairTrans, pairOf, ih]

theorem foldPs_d0s0 (ds : List Bool) :
    foldPs .d0s0 (ds.map pairOf) =
      (if countTrue ds = 0 then .d0s0 else .d1s0, (consumeDriver ds).map pairOf) := by
  induction ds with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | true =>
          simp [foldPs, pairTrans, pairOf, consumeDriver, countTrue, foldPs_d1s0]
      | false =>
          by_cases h : countTrue bs = 0 <;>
            simp [foldPs, pairTrans, pairOf, consumeDriver, countTrue, ih, h]

theorem map_pairOf_replicate_true (n : Nat) :
    (List.replicate n true).map pairOf = List.replicate n (true, false) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, pairOf, ih]

theorem countTrue_replicate_true (n : Nat) : countTrue (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, countTrue, ih]

theorem countTrue_consumeDriver (ds : List Bool) :
    countTrue (consumeDriver ds) + (if countTrue ds = 0 then 0 else 1) = countTrue ds := by
  induction ds with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | true =>
          simp only [consumeDriver, countTrue]
          have h1 : countTrue bs + 1 ≠ 0 := by omega
          simp [h1]
      | false =>
          simp only [consumeDriver, countTrue] at ih ⊢
          exact ih

theorem foldPs_d0s0_active (ds : List Bool) (h : countTrue ds ≠ 0) :
    foldPs .d0s0 (ds.map pairOf) = (.d1s0, (consumeDriver ds).map pairOf) := by
  rw [foldPs_d0s0]
  simp [h]

theorem foldPs_d0s0_empty (ds : List Bool) (h : countTrue ds = 0) :
    foldPs .d0s0 (ds.map pairOf) = (.d0s0, ds.map pairOf) := by
  rw [foldPs_d0s0]
  have hcd : consumeDriver ds = ds := by
    induction ds with
    | nil => rfl
    | cons b bs ih =>
        cases b with
        | true => simp [countTrue] at h
        | false =>
            simp only [consumeDriver, countTrue] at h ⊢
            simp [ih h]
  rw [hcd]
  simp [h]

end PVNP
namespace PVNP

theorem foldPs_app (m : Smode) (a b : List (Bool × Bool)) :
    foldPs m (a ++ b) =
      ((foldPs (foldPs m a).1 b).1, (foldPs m a).2 ++ (foldPs (foldPs m a).1 b).2) := by
  induction a generalizing m with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.cons_append, foldPs]
      rw [ih (pairTrans m p).1]

theorem foldPs_d1s0_sep : foldPs .d1s0 [sepPair] = (.halveK, [sepPair]) := by
  simp [foldPs, pairTrans, sepPair]

theorem foldPs_d0s0_sep : foldPs .d0s0 [sepPair] = (.fin0, [sepPair]) := by
  simp [foldPs, pairTrans, sepPair]

theorem foldPs_halve_true (vs : List Bool) :
    foldPs .halveK (vs.map pairOf) =
      ((if (halveAux true vs).1 then .halveK else .halveD),
        (halveAux true vs).2.map pairOf) := by
  simpa using foldPs_halve_gen vs true

/-- One sweep on the status list: when at least one driver is still active, the
sweep consumes the leftmost active driver and halves the value statuses. -/
theorem foldPs_region_active (ds vs : List Bool) (h : countTrue ds ≠ 0) :
    foldPs .d0s0 (ds.map pairOf ++ [sepPair] ++ vs.map pairOf) =
      ((if (halveAux true vs).1 then .halveK else .halveD),
        (consumeDriver ds).map pairOf ++ [sepPair] ++ (halveAux true vs).2.map pairOf) := by
  rw [foldPs_app, foldPs_app, foldPs_d0s0_active ds h, foldPs_d1s0_sep]
  dsimp only
  rw [foldPs_halve_true vs]

/-- If the sweep finishes in `halveK`, the value count was even and halves. -/
theorem halveAux_count_even (vs : List Bool) (h : (halveAux true vs).1 = true) :
    countTrue vs = 2 * countTrue (halveAux true vs).2 := by
  have := halveAux_count_gen vs true
  simpa [h] using this

end PVNP
namespace PVNP

def finMode : Nat → Smode
  | 0 => .fin0
  | 1 => .fin1
  | _ + 2 => .fin2

theorem pairTrans_fin_true_true (n : Nat) :
    pairTrans (finMode n) (true, true) = (finMode n, (true, true)) := by
  cases n with
  | zero => rfl
  | succ k =>
      cases k with
      | zero => rfl
      | succ j => rfl

theorem pairTrans_fin_true_false (n : Nat) :
    pairTrans (finMode n) (true, false) = (finMode (n + 1), (true, false)) := by
  cases n with
  | zero => rfl
  | succ k =>
      cases k with
      | zero => rfl
      | succ j => rfl

theorem foldPs_fin_gen (vs : List Bool) :
    ∀ (n : Nat),
      foldPs (finMode n) (vs.map pairOf) =
        (finMode (n + countTrue vs), vs.map pairOf) := by
  induction vs with
  | nil => intro n; simp [foldPs, countTrue, Nat.add_zero]
  | cons b bs ih =>
      intro n
      cases b with
      | false =>
          rw [List.map_cons, show pairOf false = (true, true) from rfl]
          simp only [foldPs, pairTrans_fin_true_true]
          rw [ih n]
          simp [countTrue, Nat.add_assoc]
      | true =>
          rw [List.map_cons, show pairOf true = (true, false) from rfl]
          simp only [foldPs, pairTrans_fin_true_false]
          rw [ih (n + 1)]
          simp [countTrue]
          congr 1
          omega

theorem foldPs_fin0 (vs : List Bool) :
    foldPs .fin0 (vs.map pairOf) = (finMode (countTrue vs), vs.map pairOf) := by
  have hf := foldPs_fin_gen vs 0
  rwa [show (finMode 0) = (Smode.fin0) from rfl, Nat.zero_add] at hf

/-- One sweep with no active driver enters the final counting mode; the statuses
are unchanged. -/
theorem foldPs_region_empty (ds vs : List Bool) (h : countTrue ds = 0) :
    foldPs .d0s0 (ds.map pairOf ++ [sepPair] ++ vs.map pairOf) =
      (finMode (countTrue vs), ds.map pairOf ++ [sepPair] ++ vs.map pairOf) := by
  rw [foldPs_app, foldPs_app, foldPs_d0s0_empty ds h, foldPs_d0s0_sep]
  dsimp only
  rw [foldPs_fin0 vs]

/-- The halting/terminal state selected by the final counting mode: `acc` exactly
when a single value pair is left. -/
theorem blankSt_finMode (c : Nat) :
    blankSt (finMode c) = if c = 1 then LenSt.acc else LenSt.rej := by
  cases c with
  | zero => rfl
  | succ k =>
      cases k with
      | zero => rfl
      | succ j => rfl

theorem accept_blankSt_finMode (c : Nat) :
    lenOKM.accept (LenSt.fin (blankSt (finMode c))) = decide (c = 1) := by
  rw [blankSt_finMode]
  by_cases h : c = 1
  · simp [h, lenOKM_accept_acc]
  · simp [h, lenOKM_accept_rej]

end PVNP
namespace PVNP

/-- `halveIter k vs` is the value status list after `k` halving sweeps. -/
def halveIter : Nat → List Bool → List Bool
  | 0, vs => vs
  | k + 1, vs => halveIter k (halveAux true vs).2

/-- If every one of the first `k` sweeps finishes in keep mode (so every value
count is even), the count is divided by `2 ^ k`. -/
theorem halveIter_count (k : Nat) (vs : List Bool)
    (h : ∀ i, i < k → (halveAux true (halveIter i vs)).1 = true) :
    countTrue vs = 2 ^ k * countTrue (halveIter k vs) := by
  induction k generalizing vs with
  | zero => simp [halveIter]
  | succ k ih =>
      have h0 : (halveAux true vs).1 = true := h 0 (Nat.succ_pos k)
      have hc : countTrue vs = 2 * countTrue (halveAux true vs).2 :=
        halveAux_count_even vs h0
      have hk : countTrue (halveAux true vs).2 =
          2 ^ k * countTrue (halveIter k (halveAux true vs).2) := by
        apply ih
        intro i hi
        have := h (i + 1) (Nat.succ_lt_succ hi)
        rwa [show halveIter (i + 1) vs = halveIter i (halveAux true vs).2 from rfl] at this
      show countTrue vs = 2 ^ (k + 1) * countTrue (halveIter k (halveAux true vs).2)
      rw [hc, hk, Nat.pow_succ,
        ← Nat.mul_assoc 2 (2 ^ k) (countTrue (halveIter k (halveAux true vs).2)),
        Nat.mul_comm 2 (2 ^ k)]

end PVNP
