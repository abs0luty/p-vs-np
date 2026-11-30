/-
A minimal, honest foundation for complexity classes.

This file supplies the modelling layer that `PVNP/Basic.lean` deliberately
leaves primitive: an explicit deterministic machine model, an explicit step
function, a polynomial-time predicate built on it, and the classes P and NP in
that model.  The main theorem is `P_subset_NP`, which is unconditional here.

Model summary
-------------
A machine (`Machine k`) has a finite state set `Fin Q`, a start state, a
halting predicate, an accepting predicate, and a deterministic transition

  `step : Fin Q → (Fin k → Option Bool) → Bool → (Fin Q × Bool × Dir × (Fin k → Dir))`

reading the `k` input tapes (each `Option Bool`, `none` = past the last cell)
and the work-tape cell, and returning the next state, the work cell to write,
the work-head motion, and one motion per input head.  `Config` packages the
state, the `k` input tapes and the single work tape (`Tape`).  `stepCfg` is one
macro-step on configurations and `run M t c` iterates it `t` times.  `t` is
the step count.

We do not prove here that this model is equivalent to a standard multi-tape
Turing machine; it is a standard one (one work tape, several read-only input
tapes), but the equivalence is left to future work.  Everything below is a
theorem about this explicit transition system.
-/

import PVNP.Basic

namespace PVNP

/-! ### Tapes -/

/-- Head motion. -/
inductive Dir where
  | L
  | R
  | N
  deriving DecidableEq

/-- A read-only input tape: a fixed word plus a head position.  Reading past
the last cell yields `none`. -/
structure InTape where
  data : List Bool
  pos : Nat

namespace InTape

/-- Symbol under the head, `none` past the end. -/
def read (t : InTape) : Option Bool := t.data[t.pos]?

/-- Move right (positions saturate at the end for reads; the index may pass the
end, reading `none` forever). -/
def moveR (t : InTape) : InTape := { t with pos := t.pos + 1 }

/-- Move left, saturating at `0`. -/
def moveL (t : InTape) : InTape := { t with pos := t.pos - 1 }

def move (t : InTape) : Dir → InTape
  | Dir.L => t.moveL
  | Dir.R => t.moveR
  | Dir.N => t

end InTape

/-- A read/write work tape, as a zipper: the cells strictly left of the head
(reversed, head-first), the cell under the head, and the cells to the right.
Blank cell = `false`. -/
structure Tape where
  left  : List Bool
  cell  : Bool
  right : List Bool

namespace Tape

def blank : Tape := { left := [], cell := false, right := [] }

def write (t : Tape) (b : Bool) : Tape := { t with cell := b }

def moveR (t : Tape) : Tape :=
  { left := t.cell :: t.left, cell := t.right.headD false, right := t.right.tail }

def moveL (t : Tape) : Tape :=
  { left := t.left.tail, cell := t.left.headD false, right := t.cell :: t.right }

def move (t : Tape) : Dir → Tape
  | Dir.L => t.moveL
  | Dir.R => t.moveR
  | Dir.N => t

end Tape

/-! ### Machines, configurations, runs -/

/-- A deterministic machine with `k` read-only input tapes, one work tape and
finite control `Fin Q`. -/
structure Machine (k : Nat) where
  Q      : Nat
  start  : Fin Q
  isHalt : Fin Q → Bool
  accept : Fin Q → Bool
  step   : Fin Q → (Fin k → Option Bool) → Bool → (Fin Q × Bool × Dir × (Fin k → Dir))

/-- A full configuration: control state, the input tapes, the work tape. -/
structure Config (k : Nat) (M : Machine k) where
  state  : Fin M.Q
  inputs : Fin k → InTape
  work   : Tape

/-- One deterministic step. -/
def stepCfg {k : Nat} (M : Machine k) (c : Config k M) : Config k M :=
  let s := M.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell
  { state  := s.1
    inputs := fun i => InTape.move (c.inputs i) (s.2.2.2 i)
    work   := Tape.move (Tape.write c.work s.2.1) s.2.2.1 }

/-- `run M t c` is the configuration reached after `t` deterministic steps. -/
def run {k : Nat} (M : Machine k) : Nat → Config k M → Config k M
  | 0,     c => c
  | n + 1, c => stepCfg M (run M n c)

/-- Initial configuration on input tuple `args`. -/
def startCfg {k : Nat} (M : Machine k) (args : Fin k → BinStr) : Config k M :=
  { state := M.start, inputs := fun i => ⟨args i, 0⟩, work := Tape.blank }

/-! ### Polynomial time -/

/-- `PolyTimeK len f`: `f` on `k` inputs is decided by an explicit machine that
halts within `c * (len args + 1) ^ deg` steps on every input tuple, outputting
`f args`. -/
def PolyTimeK {k : Nat} (len : (Fin k → BinStr) → Nat)
    (f : (Fin k → BinStr) → Bool) : Prop :=
  ∃ (M : Machine k) (deg c : Nat),
    ∀ args : Fin k → BinStr,
      ∃ t : Nat,
        t ≤ c * (len args + 1) ^ deg ∧
        M.isHalt (run M t (startCfg M args)).state = true ∧
        M.accept (run M t (startCfg M args)).state = f args

/-- Polynomial-time Boolean decision on one binary string. -/
def PolyTime (f : BinStr → Bool) : Prop :=
  PolyTimeK (fun a : Fin 1 → BinStr => (a 0).length) (fun a => f (a 0))

/-- Polynomial-time Boolean relation on a string and a witness. -/
def PolyTime2 (V : BinStr → BinStr → Bool) : Prop :=
  PolyTimeK (fun a : Fin 2 → BinStr => (a 0).length + (a 1).length)
    (fun a => V (a 0) (a 1))

/-! ### The classes P and NP -/

/-- `L ∈ P`: decided by a polynomial-time machine. -/
def InP (L : Language) : Prop :=
  ∃ f : BinStr → Bool, PolyTime f ∧ ∀ x : BinStr, (L x ↔ f x = true)

/-- `L ∈ NP`: has a polynomial-time verifier with polynomially bounded witnesses. -/
def InNP (L : Language) : Prop :=
  ∃ V : BinStr → BinStr → Bool, PolyTime2 V ∧
    ∃ (deg c : Nat),
      ∀ x : BinStr,
        (L x ↔ ∃ w : BinStr, w.length ≤ c * (x.length + 1) ^ deg ∧ V x w = true)

/-- `Fin 1` has a unique element. -/
theorem fin1_eq (i : Fin 1) : i = 0 := Fin.ext (by omega)

/-! ### Lifting a one-input machine to ignore an extra input tape

`lift12 M` is `M` with a second input tape that is never read and never moved.
This is the simulation used for `P ⊆ NP`. -/

/-- Add an ignored second input tape (index `1`).  Index `0` is the real input. -/
def lift12 (M : Machine 1) : Machine 2 where
  Q      := M.Q
  start  := M.start
  isHalt := M.isHalt
  accept := M.accept
  step q σ w :=
    let s := M.step q (fun _ => σ 0) w
    (s.1, s.2.1, s.2.2.1, fun j => if j = 0 then s.2.2.2 0 else Dir.N)

/-- Agreement of a lifted configuration with the underlying one-input run:
same state, same work tape, same real input tape. -/
def LAgree (M : Machine 1) (c2 : Config 2 (lift12 M)) (c1 : Config 1 M) : Prop :=
  c2.state = c1.state ∧ c2.work = c1.work ∧ c2.inputs 0 = c1.inputs 0

theorem LAgree.start (M : Machine 1) (args : Fin 2 → BinStr) :
    LAgree M (startCfg (lift12 M) args) (startCfg M (fun _ : Fin 1 => args 0)) := by
  unfold LAgree startCfg
  exact ⟨rfl, rfl, rfl⟩

theorem LAgree.step (M : Machine 1) (c2 : Config 2 (lift12 M)) (c1 : Config 1 M)
    (h : LAgree M c2 c1) : LAgree M (stepCfg (lift12 M) c2) (stepCfg M c1) := by
  obtain ⟨hs, hw, hi⟩ := h
  have hfun : (fun _ : Fin 1 => InTape.read (c2.inputs 0))
            = (fun i : Fin 1 => InTape.read (c1.inputs i)) := by
    funext i
    have hi0 : i = 0 := fin1_eq i
    rw [hi0, hi]
  have hcell : c2.work.cell = c1.work.cell := by rw [hw]
  have hs2 : M.step c2.state (fun _ : Fin 1 => InTape.read (c2.inputs 0)) c2.work.cell
           = M.step c1.state (fun i : Fin 1 => InTape.read (c1.inputs i)) c1.work.cell := by
    rw [hs, hfun, hcell]
  unfold LAgree
  simp only [stepCfg, lift12]
  rw [hs2, hw, hi]
  refine ⟨rfl, rfl, ?_⟩
  simp

theorem LAgree.run (M : Machine 1) (args : Fin 2 → BinStr) :
    ∀ t : Nat,
      LAgree M (run (lift12 M) t (startCfg (lift12 M) args))
               (run M t (startCfg M (fun _ : Fin 1 => args 0))) := by
  intro t
  induction t with
  | zero => exact LAgree.start M args
  | succ n ih => exact LAgree.step M _ _ ih

/-- State agreement between a lifted run and the underlying run. -/
theorem lift12_run_state (M : Machine 1) (args : Fin 2 → BinStr) (t : Nat) :
    (run (lift12 M) t (startCfg (lift12 M) args)).state
      = (run M t (startCfg M (fun _ : Fin 1 => args 0))).state :=
  (LAgree.run M args t).1

/-- `P ⊆ NP`. -/
theorem P_subset_NP (L : Language) (h : InP L) : InNP L := by
  obtain ⟨f, hpoly, hdec⟩ := h
  obtain ⟨M, deg, c, hbound⟩ := hpoly
  refine ⟨fun x _ => f x, ?_, 1, 1, ?_⟩
  · -- the verifier `V x w = f x` is realised by the lifted machine
    refine ⟨lift12 M, deg, c, ?_⟩
    intro args
    obtain ⟨t, htle, hhalt, hout⟩ := hbound (fun _ : Fin 1 => args 0)
    refine ⟨t, ?_, ?_, ?_⟩
    · -- bound at larger input length `|x| + |w|`
      have hle : (args 0).length + 1 ≤ (args 0).length + (args 1).length + 1 := by omega
      have hp : ((args 0).length + 1) ^ deg
              ≤ ((args 0).length + (args 1).length + 1) ^ deg := Nat.pow_le_pow_left hle deg
      exact Nat.le_trans htle (Nat.mul_le_mul_left c hp)
    · rw [lift12_run_state]; exact hhalt
    · rw [lift12_run_state]; exact hout
  · -- witness bound: the empty witness, of the polynomial `p(n) = n + 1`
    intro x
    constructor
    · intro hx
      exact ⟨[], by simp, (hdec x).1 hx⟩
    · rintro ⟨w, _hw, hV⟩
      exact (hdec x).2 hV

/-! ### A concrete language in both classes: strings of even length -/

/-- `parityState t` is the scanning state after `t` input symbols: `0` = even
count so far, `1` = odd. -/
def parityState (n : Nat) : Fin 4 := if n % 2 = 0 then (0 : Fin 4) else (1 : Fin 4)

/-- Four states: `0` scanning-even, `1` scanning-odd, `2` halt-accept (even),
`3` halt-reject (odd).  It reads one input symbol per step, moving right, and
halts on `none` (past the last cell).  The work tape is unused. -/
def parityM : Machine 1 where
  Q      := 4
  start  := 0
  isHalt q := decide (q = (2 : Fin 4) ∨ q = (3 : Fin 4))
  accept q := decide (q = (2 : Fin 4))
  step q σ _ :=
    if q = (0 : Fin 4) then
      match σ 0 with
      | some _ => ((1 : Fin 4), false, Dir.N, fun _ => Dir.R)
      | none   => ((2 : Fin 4), false, Dir.N, fun _ => Dir.N)
    else if q = (1 : Fin 4) then
      match σ 0 with
      | some _ => ((0 : Fin 4), false, Dir.N, fun _ => Dir.R)
      | none   => ((3 : Fin 4), false, Dir.N, fun _ => Dir.N)
    else
      (q, false, Dir.N, fun _ => Dir.N)

/-- One scanning step reads a symbol (`some b`), toggles the parity state, writes
nothing, leaves the work head in place and advances the input head. -/
theorem parityM_step_some (t : Nat) (b : Bool) :
    parityM.step (parityState t) (fun _ : Fin 1 => some b) false
      = (parityState (t + 1), false, Dir.N, fun _ : Fin 1 => Dir.R) := by
  unfold parityState parityM
  by_cases h2 : t % 2 = 0
  · have h3 : (t + 1) % 2 ≠ 0 := by omega
    simp [h2, h3]
  · have h2' : t % 2 = 1 := by omega
    have h3 : (t + 1) % 2 = 0 := by omega
    simp [h2', h3]

/-- The halting step reads `none` (past the end) and enters the halt state
recording the parity. -/
theorem parityM_step_none (t : Nat) :
    parityM.step (parityState t) (fun _ : Fin 1 => none) false
      = (if t % 2 = 0 then (2 : Fin 4) else (3 : Fin 4), false, Dir.N,
         fun _ : Fin 1 => Dir.N) := by
  unfold parityState parityM
  by_cases h2 : t % 2 = 0 <;> simp [h2]

/-- The scanning invariant after `t ≤ |x|` steps. -/
def ScanInv (x : BinStr) (t : Nat) (c : Config 1 parityM) : Prop :=
  c.state = parityState t ∧ c.inputs 0 = ⟨x, t⟩ ∧ c.work = Tape.blank

theorem scan_step (x : BinStr) (t : Nat) (c : Config 1 parityM)
    (ht : t < x.length) (h : ScanInv x t c) :
    ScanInv x (t + 1) (stepCfg parityM c) := by
  obtain ⟨hs, hi, hw⟩ := h
  have hread : (c.inputs 0).read = some x[t] := by
    rw [hi]; exact List.getElem?_eq_getElem ht
  have hcell : c.work.cell = false := by rw [hw]; rfl
  have hfun : (fun i : Fin 1 => InTape.read (c.inputs i)) = (fun _ : Fin 1 => some x[t]) := by
    funext i; rw [fin1_eq i, hread]
  unfold ScanInv
  refine ⟨?_, ?_, ?_⟩
  · -- control state advances to the toggled parity
    simp only [stepCfg]
    rw [hs, hfun, hcell, parityM_step_some t (x[t])]
  · -- input head advances by one
    simp only [stepCfg]
    rw [hs, hfun, hcell, parityM_step_some t (x[t])]
    rw [hi]
    simp [InTape.move, InTape.moveR]
  · -- work tape stays blank
    simp only [stepCfg]
    rw [hs, hfun, hcell, parityM_step_some t (x[t])]
    rw [hw]
    simp [Tape.move, Tape.write, Tape.blank]

/-- Scanning never leaves the invariant before the input is exhausted. -/
theorem parityM_scan (x : BinStr) :
    ∀ t : Nat, t ≤ x.length →
      ScanInv x t (run parityM t (startCfg parityM (fun _ : Fin 1 => x))) := by
  intro t
  induction t with
  | zero =>
      intro _
      simp [ScanInv, startCfg, parityM, parityState, run]
  | succ n ih =>
      intro hn
      exact scan_step x n _ (by omega) (ih (by omega))

/-- The halting configuration at step `|x| + 1`. -/
theorem parityM_halt (x : BinStr) :
    (run parityM (x.length + 1) (startCfg parityM (fun _ : Fin 1 => x))).state
      = if x.length % 2 = 0 then (2 : Fin 4) else (3 : Fin 4) := by
  have hscan := parityM_scan x x.length (Nat.le_refl _)
  obtain ⟨hs, hi, hw⟩ := hscan
  -- one more deterministic step, reading `none` past the end
  show (stepCfg parityM (run parityM x.length (startCfg parityM (fun _ : Fin 1 => x)))).state
    = if x.length % 2 = 0 then (2 : Fin 4) else (3 : Fin 4)
  have hnone : InTape.read ((run parityM x.length (startCfg parityM (fun _ : Fin 1 => x))).inputs 0) = none := by
    rw [hi]
    exact List.getElem?_eq_none (l := x) (i := x.length) (Nat.le_refl x.length)
  have hcell : (run parityM x.length (startCfg parityM (fun _ : Fin 1 => x))).work.cell = false := by
    rw [hw]; rfl
  have hfun : (fun i : Fin 1 =>
        InTape.read ((run parityM x.length (startCfg parityM (fun _ : Fin 1 => x))).inputs i))
      = (fun _ : Fin 1 => none) := by
    funext i; rw [fin1_eq i, hnone]
  simp only [stepCfg]
  rw [hs, hfun, hcell, parityM_step_none]

/-- The Boolean "even length" test. -/
def evenLenFn (x : BinStr) : Bool := decide (x.length % 2 = 0)

/-- Even-length binary strings, as a language. -/
def EvenLen (x : BinStr) : Prop := evenLenFn x = true

/-- Even length is in P: the parity machine decides it in `|x| + 1` steps. -/
theorem evenLen_inP : InP EvenLen := by
  refine ⟨evenLenFn, ?_, ?_⟩
  · refine ⟨parityM, 1, 1, ?_⟩
    intro args
    have hargs : args = (fun _ : Fin 1 => args 0) := by funext i; rw [fin1_eq i]
    rw [hargs]
    refine ⟨(args 0).length + 1, ?_, ?_, ?_⟩
    · -- (|x| + 1) ≤ 1 * (|x| + 1) ^ 1
      simp
    · -- halts at that step
      have hst := parityM_halt (args 0)
      rw [hst]
      by_cases h2 : (args 0).length % 2 = 0 <;> simp [parityM, h2]
    · -- accepts exactly when the length is even
      have hst := parityM_halt (args 0)
      rw [hst]
      by_cases h2 : (args 0).length % 2 = 0
      · simp [parityM, evenLenFn, h2]
      · simp [parityM, evenLenFn, h2]
  · intro x
    exact Iff.rfl

/-- Even length is in NP (immediate from `P ⊆ NP`, with a check). -/
theorem evenLen_inNP : InNP EvenLen := P_subset_NP EvenLen evenLen_inP

/-! ### Sanity checks that the concrete machine actually runs -/

example : EvenLen [true, false] := by simp [EvenLen, evenLenFn]
example : ¬ EvenLen [true] := by simp [EvenLen, evenLenFn]
example : (run parityM 3 (startCfg parityM (fun _ : Fin 1 => [true, false]))).state
    = (if 2 % 2 = 0 then (2 : Fin 4) else (3 : Fin 4)) := by
  have h := parityM_halt [true, false]
  simpa using h

/-! ### Consistency: the reported step counts and axiom footprints -/

#print axioms P_subset_NP
#print axioms evenLen_inP
#print axioms evenLen_inNP

end PVNP
