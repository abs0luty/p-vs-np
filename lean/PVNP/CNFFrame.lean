/-
The framed-formula emitter at the machine level: a near-verbatim copy of
`bigClauseM` (`PVNP/CNFBig.lean`) that halts with the *whole* one-clause
formula `encCNF [bigLits B]` on the work tape.

`encCNF [bigLits B] = [true,true] ++ bigOut B ++ [false,false]`, and
`bigOut B = [true,false] ++ blocks ++ [false,false]`.  So the framed output is

    [true,true,true,false] ++ blocks ++ [false,false,false,false],

i.e. the `bigClauseM` output `bigOut B` with the two-bit formula tag `11`
prepended and the two-bit formula terminator `00` appended.

Leading frame.  The three leading `true`s are written in three steps (states
`0,1,2`).  The fourth leading bit is `false` — a blank cell — so it is *not*
written: the sentinel-aware `SEEK` state steps the work head across it on its
first input read (`bigIn B` starts with the unique `false` sentinel, so
`some false` identifies position `0`).  This folds the "cross onto the fourth
cell" move into a step the machine takes anyway, so the leading frame costs
only one more step than `bigClauseM`'s two-step clause tag.

Trailing frame.  `bigClauseM` writes its final `[false,false]` with `END1`
(write + move) and `END2` (write in place); here three consecutive write+move
steps (`END1,END2,END3`) lay down four trailing `false`s.

Net: `3*(B*(B+1)/2) + 19*B + 27` steps, i.e. `bigClauseM`'s count plus two
(one for the extra leading step, one for the extra trailing step).

State count.  The task sketch suggested a `Fin 21` copy; reaching *four*
distinct trailing `false`s in three append steps (the `+27`) while keeping the
block / scan / drag core verbatim costs one more state than that sketch —
`END3` — so the machine here is `Fin 22`.  The counting is: the leading frame
needs three dedicated write states (`0,1,2`) plus the sentinel-crossing `SEEK`
(`3`), one more than `bigClauseM`'s two leading states; and the four trailing
`false`s need three append steps (`END1,END2,END3`) beyond the block-dispatch
step, one more than `bigClauseM`'s two ending states.  Under the verbatim-core restriction, a `Fin 21` machine — one new state in total — cannot
have both, and its best is the `+26` variant that folds the first trailing append into the
block-dispatch step (four `false`s in three steps, no `END3`).  So with the core verbatim,
delivering the stated `+27` fixes the state type at `Fin 22`.  This is a statement about the
verbatim construction, not a lower bound: a from-scratch design could pad or restructure to
reach `+27` with a different state count.  All machine-specific
step/loop lemmas are re-proved here for `Fin 22`; the arithmetic lemmas `S`,
`SS`, `PT`, `S_closed` are reused from `CNFBig`.

No `sorry`, no new `axiom`, no `native_decide`, no `unsafe`, no `partial`.
-/
import PVNP.CNFBig
import PVNP.CNFSel

namespace PVNP

open Tseitin

/-! ## State space -/

/-- `Fin 22` constructor with an explicit bound. -/
def fsSt (n : Nat) (h : n < 22) : Fin 22 := ⟨n, h⟩

@[simp] theorem fsSt_val (n : Nat) (h : n < 22) : (fsSt n h).val = n := rfl

/-! State chart:

```
 0  INIT   write `true`, moveR                                  -> 1
 1  F1     write `true`, moveR                                  -> 2
 2  F2     write `true`, moveR                                  -> 3 (SEEK)
 3  SEEK   input `some false` (pos 0): write w, work R, input R -> 3
           input `some true`:           write w, work N, input R -> 3
           input `none`:                write w, work N, input N -> 4 (BLK)
 4  BLK    input `some false` -> 18 (END1); else -> 5 (WF)
 5  WF     write `false`, moveR                                 -> 6
 6  WT1    write `true`, moveR                                  -> 7
 7  WT2    write `true`, moveR                                  -> 8 (SCAN)
 8  SCAN   input `true` -> write `true`, moveR, input R, loop; else -> 9 (WFT)
 9  WFT    write `false`, moveR                                 -> 10 (PR0)
10  PR0    input R                                              -> 11
11  PR1    input R                                              -> 12
12  PR2    input R                                              -> 13 (DL0)
13  DL0    work L, input L                                      -> 14
14  DL1    work L, input L                                      -> 15 (DL2)
15  DL2    work cell `true` -> work L, input L, loop; `false` -> 16 (DR0)
16  DR0    work R, input N                                      -> 17 (DR1)
17  DR1    work cell `true` -> work R, loop; `false` -> work R -> 4 (BLK)
18  END1   write `false`, moveR                                 -> 19
19  END2   write `false`, moveR                                 -> 20
20  END3   write `false`, moveR                                 -> 21 (HALT)
21  HALT
```
-/
@[reducible] def framedBigM : Machine 1 where
  Q := 22
  start := fsSt 0 (by decide)
  isHalt := fun q => decide (q.val = 21)
  accept := fun _ => true
  step := fun q σ w =>
    match q.val with
    | 0 => (fsSt 1 (by decide), true, Dir.R, fun _ => Dir.N)
    | 1 => (fsSt 2 (by decide), true, Dir.R, fun _ => Dir.N)
    | 2 => (fsSt 3 (by decide), true, Dir.R, fun _ => Dir.N)
    | 3 => match σ 0 with
           | some false => (fsSt 3 (by decide), w, Dir.R, fun _ => Dir.R)
           | some true  => (fsSt 3 (by decide), w, Dir.N, fun _ => Dir.R)
           | none       => (fsSt 4 (by decide), w, Dir.N, fun _ => Dir.N)
    | 4 => match σ 0 with
           | some false => (fsSt 18 (by decide), w, Dir.N, fun _ => Dir.N)
           | _ => (fsSt 5 (by decide), w, Dir.N, fun _ => Dir.N)
    | 5 => (fsSt 6 (by decide), false, Dir.R, fun _ => Dir.N)
    | 6 => (fsSt 7 (by decide), true, Dir.R, fun _ => Dir.N)
    | 7 => (fsSt 8 (by decide), true, Dir.R, fun _ => Dir.N)
    | 8 => match σ 0 with
           | some true => (fsSt 8 (by decide), true, Dir.R, fun _ => Dir.R)
           | _ => (fsSt 9 (by decide), w, Dir.N, fun _ => Dir.N)
    | 9 => (fsSt 10 (by decide), false, Dir.R, fun _ => Dir.N)
    | 10 => (fsSt 11 (by decide), w, Dir.N, fun _ => Dir.R)
    | 11 => (fsSt 12 (by decide), w, Dir.N, fun _ => Dir.R)
    | 12 => (fsSt 13 (by decide), w, Dir.N, fun _ => Dir.R)
    | 13 => (fsSt 14 (by decide), w, Dir.L, fun _ => Dir.L)
    | 14 => (fsSt 15 (by decide), w, Dir.L, fun _ => Dir.L)
    | 15 => if w then (fsSt 15 (by decide), w, Dir.L, fun _ => Dir.L)
            else (fsSt 16 (by decide), w, Dir.N, fun _ => Dir.N)
    | 16 => (fsSt 17 (by decide), w, Dir.R, fun _ => Dir.N)
    | 17 => if w then (fsSt 17 (by decide), w, Dir.R, fun _ => Dir.N)
            else (fsSt 4 (by decide), w, Dir.R, fun _ => Dir.N)
    | 18 => (fsSt 19 (by decide), false, Dir.R, fun _ => Dir.N)
    | 19 => (fsSt 20 (by decide), false, Dir.R, fun _ => Dir.N)
    | 20 => (fsSt 21 (by decide), false, Dir.R, fun _ => Dir.N)
    | _ => (fsSt 21 (by decide), false, Dir.N, fun _ => Dir.N)

/-! ## Configurations and one-step lemmas -/

/-- Uniform configuration: state `st`, input word `x` at position `p`, work tape
`⟨wl, wc, wr⟩`. -/
def fcC (st : Fin 22) (x : BinStr) (p : Nat) (wl : List Bool) (wc : Bool) (wr : List Bool) :
    Config 1 framedBigM :=
  { state := st, inputs := fun _ => (⟨x, p⟩ : InTape), work := ⟨wl, wc, wr⟩ }

theorem framed_run_one (c : Config 1 framedBigM) :
    run framedBigM 1 c = stepCfg framedBigM c := rfl

theorem fstep_INIT (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg framedBigM (fcC (fsSt 0 (by decide)) x p L false [])
      = fcC (fsSt 1 (by decide)) x p (true :: L) false [] := by
  simp only [stepCfg, fcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem fstep_F1 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg framedBigM (fcC (fsSt 1 (by decide)) x p L false [])
      = fcC (fsSt 2 (by decide)) x p (true :: L) false [] := by
  simp only [stepCfg, fcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem fstep_F2 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg framedBigM (fcC (fsSt 2 (by decide)) x p L false [])
      = fcC (fsSt 3 (by decide)) x p (true :: L) false [] := by
  simp only [stepCfg, fcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

/-! ### Input-reading states -/

/-- The sentinel `false` at input position `0`: step the work head right across
the (blank) fourth leading cell, and advance the input. -/
theorem fstep_SEEK_false (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = some false) :
    stepCfg framedBigM (fcC (fsSt 3 (by decide)) x p L c R)
      = fcC (fsSt 3 (by decide)) x (p + 1) (c :: L) (R.headD false) (R.tail) := by
  simp only [stepCfg, fcC, hr, Tape.write, Tape.move, Tape.moveR, InTape.move, InTape.moveR]; rfl

theorem fstep_SEEK_true (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = some true) :
    stepCfg framedBigM (fcC (fsSt 3 (by decide)) x p L c R)
      = fcC (fsSt 3 (by decide)) x (p + 1) L c R := by
  simp only [stepCfg, fcC, hr, Tape.write, Tape.move, InTape.move, InTape.moveR]; rfl

theorem fstep_SEEK_none (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = none) :
    stepCfg framedBigM (fcC (fsSt 3 (by decide)) x p L c R)
      = fcC (fsSt 4 (by decide)) x p L c R := by
  simp only [stepCfg, fcC, hr, Tape.write, Tape.move, InTape.move]; rfl

theorem fstep_BLK_false (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = some false) :
    stepCfg framedBigM (fcC (fsSt 4 (by decide)) x p L c R)
      = fcC (fsSt 18 (by decide)) x p L c R := by
  simp only [stepCfg, fcC, hr, Tape.write, Tape.move, InTape.move]; rfl

theorem fstep_BLK_some (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = some true) :
    stepCfg framedBigM (fcC (fsSt 4 (by decide)) x p L c R)
      = fcC (fsSt 5 (by decide)) x p L c R := by
  simp only [stepCfg, fcC, hr, Tape.write, Tape.move, InTape.move]; rfl

theorem fstep_BLK_none (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = none) :
    stepCfg framedBigM (fcC (fsSt 4 (by decide)) x p L c R)
      = fcC (fsSt 5 (by decide)) x p L c R := by
  simp only [stepCfg, fcC, hr, Tape.write, Tape.move, InTape.move]; rfl

theorem fstep_WF (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg framedBigM (fcC (fsSt 5 (by decide)) x p L false [])
      = fcC (fsSt 6 (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, fcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem fstep_WT1 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg framedBigM (fcC (fsSt 6 (by decide)) x p L false [])
      = fcC (fsSt 7 (by decide)) x p (true :: L) false [] := by
  simp only [stepCfg, fcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem fstep_WT2 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg framedBigM (fcC (fsSt 7 (by decide)) x p L false [])
      = fcC (fsSt 8 (by decide)) x p (true :: L) false [] := by
  simp only [stepCfg, fcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem fstep_SCAN_true (x : BinStr) (p : Nat) (L : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = some true) :
    stepCfg framedBigM (fcC (fsSt 8 (by decide)) x p L false [])
      = fcC (fsSt 8 (by decide)) x (p + 1) (true :: L) false [] := by
  simp only [stepCfg, fcC, hr, Tape.write, Tape.move, Tape.moveR, InTape.move, InTape.moveR,
    List.headD_nil, List.tail_nil]; rfl

theorem fstep_SCAN_none (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = none) :
    stepCfg framedBigM (fcC (fsSt 8 (by decide)) x p L c R)
      = fcC (fsSt 9 (by decide)) x p L c R := by
  simp only [stepCfg, fcC, hr, Tape.write, Tape.move, InTape.move]; rfl

theorem fstep_WFT (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg framedBigM (fcC (fsSt 9 (by decide)) x p L false [])
      = fcC (fsSt 10 (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, fcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem fstep_END1 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg framedBigM (fcC (fsSt 18 (by decide)) x p L false [])
      = fcC (fsSt 19 (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, fcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem fstep_END2 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg framedBigM (fcC (fsSt 19 (by decide)) x p L false [])
      = fcC (fsSt 20 (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, fcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem fstep_END3 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg framedBigM (fcC (fsSt 20 (by decide)) x p L false [])
      = fcC (fsSt 21 (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, fcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

/-! ### Input-advance drag states (`PR`) -/

theorem fstep_PR0 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg framedBigM (fcC (fsSt 10 (by decide)) x p L c R)
      = fcC (fsSt 11 (by decide)) x (p + 1) L c R := by
  simp only [stepCfg, fcC, framedBigM, fsSt, Tape.write, Tape.move, InTape.move, InTape.moveR]

theorem fstep_PR1 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg framedBigM (fcC (fsSt 11 (by decide)) x p L c R)
      = fcC (fsSt 12 (by decide)) x (p + 1) L c R := by
  simp only [stepCfg, fcC, framedBigM, fsSt, Tape.write, Tape.move, InTape.move, InTape.moveR]

theorem fstep_PR2 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg framedBigM (fcC (fsSt 12 (by decide)) x p L c R)
      = fcC (fsSt 13 (by decide)) x (p + 1) L c R := by
  simp only [stepCfg, fcC, framedBigM, fsSt, Tape.write, Tape.move, InTape.move, InTape.moveR]

/-! ### Leftward drag (`DL`) and rightward drag (`DR`) -/

theorem fstep_DL0 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg framedBigM (fcC (fsSt 13 (by decide)) x p L c R)
      = fcC (fsSt 14 (by decide)) x (p - 1) L.tail (L.headD false) (c :: R) := by
  simp only [stepCfg, fcC, framedBigM, fsSt, Tape.write, Tape.move, Tape.moveL, InTape.move,
    InTape.moveL]

theorem fstep_DL1 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg framedBigM (fcC (fsSt 14 (by decide)) x p L c R)
      = fcC (fsSt 15 (by decide)) x (p - 1) L.tail (L.headD false) (c :: R) := by
  simp only [stepCfg, fcC, framedBigM, fsSt, Tape.write, Tape.move, Tape.moveL, InTape.move,
    InTape.moveL]

theorem fstep_DL2_true (x : BinStr) (p : Nat) (L : List Bool) (R : List Bool) :
    stepCfg framedBigM (fcC (fsSt 15 (by decide)) x p L true R)
      = fcC (fsSt 15 (by decide)) x (p - 1) L.tail (L.headD false) (true :: R) := by
  simp only [stepCfg, fcC, framedBigM, fsSt, Tape.write, Tape.move, Tape.moveL, InTape.move,
    InTape.moveL]; rfl

theorem fstep_DL2_false (x : BinStr) (p : Nat) (L : List Bool) (R : List Bool) :
    stepCfg framedBigM (fcC (fsSt 15 (by decide)) x p L false R)
      = fcC (fsSt 16 (by decide)) x p L false R := by
  simp only [stepCfg, fcC, framedBigM, fsSt, Tape.write, Tape.move, InTape.move]; rfl

theorem fstep_DR0 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg framedBigM (fcC (fsSt 16 (by decide)) x p L c R)
      = fcC (fsSt 17 (by decide)) x p (c :: L) (R.headD false) (R.tail) := by
  simp only [stepCfg, fcC, framedBigM, fsSt, Tape.write, Tape.move, Tape.moveR, InTape.move]

theorem fstep_DR1_true (x : BinStr) (p : Nat) (L : List Bool) (R : List Bool) :
    stepCfg framedBigM (fcC (fsSt 17 (by decide)) x p L true R)
      = fcC (fsSt 17 (by decide)) x p (true :: L) (R.headD false) (R.tail) := by
  simp only [stepCfg, fcC, framedBigM, fsSt, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem fstep_DR1_false (x : BinStr) (p : Nat) (L : List Bool) (R : List Bool) :
    stepCfg framedBigM (fcC (fsSt 17 (by decide)) x p L false R)
      = fcC (fsSt 4 (by decide)) x p (false :: L) (R.headD false) (R.tail) := by
  simp only [stepCfg, fcC, framedBigM, fsSt, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl


/-! ### The invariant -/

/-- The invariant: after `k` blocks, at the block-dispatch state, the input head
at `B+1-k` and the work tape holding `[true,true] ++ emitted k` followed by the
blank head cell.  The `[true,true]` is the formula tag already on the tape;
`emitted k = [true,false] ++ blocks` (the clause tag then `k` literal blocks)
is the clause core written by the block phase. -/
def fInv (B k : Nat) : Config 1 framedBigM :=
  fcC (fsSt 4 (by decide)) (bigIn B) (B + 1 - k)
    ((emitted k).reverse ++ [true, true]) false []

/-! ### The SEEK phase (sentinel-aware) -/

/-- From input position `1` onward the input reads `true`; the ordinary
work-stationary seek loop. -/
theorem fseek_aux (B : Nat) :
    ∀ (m p : Nat) (L : List Bool) (c : Bool) (R : List Bool), 1 ≤ p → p + m = B + 1 →
      run framedBigM m (fcC (fsSt 3 (by decide)) (bigIn B) p L c R)
        = fcC (fsSt 3 (by decide)) (bigIn B) (B + 1) L c R := by
  intro m
  induction m with
  | zero =>
      intro p L c R _ hp
      have h : p = B + 1 := by omega
      rw [h]; rfl
  | succ m ih =>
      intro p L c R h1 hp
      have hpB : p ≤ B := by omega
      have hr := read_bigIn_true B p h1 hpB
      rw [show m + 1 = 1 + m from by omega, run_add_steps]
      rw [show run framedBigM 1 (fcC (fsSt 3 (by decide)) (bigIn B) p L c R)
            = fcC (fsSt 3 (by decide)) (bigIn B) (p + 1) L c R from by
          show stepCfg framedBigM _ = _
          exact fstep_SEEK_true _ _ _ _ _ hr]
      exact ih (p + 1) L c R (by omega) (by omega)

/-- The full SEEK phase: one sentinel-crossing step at position `0`, then the
`true`-scan to the end, then the `none` transition into `BLK`. -/
theorem fseek_total (B : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    run framedBigM (B + 2) (fcC (fsSt 3 (by decide)) (bigIn B) 0 L c R)
      = fcC (fsSt 4 (by decide)) (bigIn B) (B + 1) (c :: L) (R.headD false) (R.tail) := by
  rw [show B + 2 = 1 + (B + 1) from by omega, run_add_steps]
  rw [show run framedBigM 1 (fcC (fsSt 3 (by decide)) (bigIn B) 0 L c R)
        = fcC (fsSt 3 (by decide)) (bigIn B) 1 (c :: L) (R.headD false) (R.tail) from by
      show stepCfg framedBigM _ = _
      exact fstep_SEEK_false _ _ _ _ _ (read_bigIn_zero B)]
  rw [show B + 1 = B + 1 from rfl]
  rw [run_add_steps, fseek_aux B B 1 (c :: L) (R.headD false) (R.tail) (by omega) (by omega)]
  rw [framed_run_one]
  show stepCfg framedBigM (fcC (fsSt 3 (by decide)) (bigIn B) (B + 1) (c :: L) (R.headD false) (R.tail))
      = fcC (fsSt 4 (by decide)) (bigIn B) (B + 1) (c :: L) (R.headD false) (R.tail)
  exact fstep_SEEK_none _ _ _ _ _ (read_bigIn_none B)

/-! ### The SCAN phase -/

theorem fscan_aux (B : Nat) :
    ∀ (m p : Nat) (L : List Bool), 1 ≤ p → p + m = B + 1 →
      run framedBigM m (fcC (fsSt 8 (by decide)) (bigIn B) p L false [])
        = fcC (fsSt 8 (by decide)) (bigIn B) (B + 1) (List.replicate m true ++ L) false [] := by
  intro m
  induction m with
  | zero =>
      intro p L _ hp
      have h : p = B + 1 := by omega
      rw [h]; rfl
  | succ m ih =>
      intro p L h1 hp
      have hpB : p ≤ B := by omega
      have hr := read_bigIn_true B p h1 hpB
      rw [show m + 1 = 1 + m from by omega, run_add_steps]
      rw [show run framedBigM 1 (fcC (fsSt 8 (by decide)) (bigIn B) p L false [])
            = fcC (fsSt 8 (by decide)) (bigIn B) (p + 1) (true :: L) false [] from by
          show stepCfg framedBigM _ = _
          exact fstep_SCAN_true _ _ _ hr]
      rw [ih (p + 1) (true :: L) (by omega) (by omega)]
      rw [show List.replicate m true ++ (true :: L) = List.replicate (m + 1) true ++ L from by
            rw [replicate_true_cons, List.replicate_succ, List.cons_append]]
      rw [show m + 1 = 1 + m from by omega]

theorem fscan_total (B p : Nat) (L : List Bool) (h1 : 1 ≤ p) (hp : p ≤ B + 1) :
    run framedBigM ((B + 1 - p) + 1) (fcC (fsSt 8 (by decide)) (bigIn B) p L false [])
      = fcC (fsSt 9 (by decide)) (bigIn B) (B + 1)
          (List.replicate (B + 1 - p) true ++ L) false [] := by
  rw [show (B + 1 - p) + 1 = (B + 1 - p) + 1 from rfl, run_add_steps]
  rw [fscan_aux B (B + 1 - p) p L h1 (by omega)]
  exact fstep_SCAN_none _ _ _ _ _ (read_bigIn_none B)

/-! ### The DL2 (leftward) and DR1 (rightward) drag loops -/

theorem fdl2_run (x : BinStr) :
    ∀ (m p : Nat) (prevRev R : List Bool),
      run framedBigM (m + 2)
        (fcC (fsSt 15 (by decide)) x p (List.replicate m true ++ false :: prevRev) true R)
        = fcC (fsSt 16 (by decide)) x (p - (m + 1)) prevRev false
            (List.replicate (m + 1) true ++ R) := by
  intro m
  induction m with
  | zero =>
      intro p prevRev R
      have hzero : List.replicate 0 true ++ false :: prevRev = false :: prevRev := by simp
      rw [hzero, show 0 + 2 = 1 + 1 from rfl, run_add_steps]
      rw [show run framedBigM 1 (fcC (fsSt 15 (by decide)) x p (false :: prevRev) true R)
            = fcC (fsSt 15 (by decide)) x (p - 1) prevRev false (true :: R) from by
          show stepCfg framedBigM _ = _; exact fstep_DL2_true x p (false :: prevRev) R]
      rw [show run framedBigM 1 (fcC (fsSt 15 (by decide)) x (p - 1) prevRev false (true :: R))
            = fcC (fsSt 16 (by decide)) x (p - 1) prevRev false (true :: R) from by
          show stepCfg framedBigM _ = _; exact fstep_DL2_false x (p - 1) prevRev (true :: R)]
      rfl
  | succ m ih =>
      intro p prevRev R
      have hA : List.replicate (m + 1) true ++ false :: prevRev
          = true :: (List.replicate m true ++ false :: prevRev) := by
        rw [List.replicate_succ, List.cons_append]
      rw [hA, show m + 1 + 2 = 1 + (m + 2) from by omega, run_add_steps]
      rw [show run framedBigM 1 (fcC (fsSt 15 (by decide)) x p
              (true :: (List.replicate m true ++ false :: prevRev)) true R)
            = fcC (fsSt 15 (by decide)) x (p - 1) (List.replicate m true ++ false :: prevRev)
                true (true :: R) from by
          show stepCfg framedBigM _ = _; exact fstep_DL2_true x p (true :: (List.replicate m true ++ false :: prevRev)) R]
      rw [ih (p - 1) prevRev (true :: R)]
      have hpos : p - 1 - (m + 1) = p - (m + 1 + 1) := by omega
      rw [hpos]
      simp [List.replicate_succ, List.cons_append, replicate_true_cons]

theorem fdr1_run (x : BinStr) :
    ∀ (m p : Nat) (Lb : List Bool),
      run framedBigM (m + 2)
        (fcC (fsSt 17 (by decide)) x p Lb true (List.replicate m true ++ [false, false]))
        = fcC (fsSt 4 (by decide)) x p (false :: (List.replicate (m + 1) true ++ Lb)) false [] := by
  intro m
  induction m with
  | zero =>
      intro p Lb
      have hzero : List.replicate 0 true ++ [false, false] = [false, false] := by simp
      rw [hzero, show 0 + 2 = 1 + 1 from rfl, run_add_steps]
      rw [show run framedBigM 1 (fcC (fsSt 17 (by decide)) x p Lb true [false, false])
            = fcC (fsSt 17 (by decide)) x p (true :: Lb) false [false] from by
          show stepCfg framedBigM _ = _; exact fstep_DR1_true x p Lb [false, false]]
      rw [show run framedBigM 1 (fcC (fsSt 17 (by decide)) x p (true :: Lb) false [false])
            = fcC (fsSt 4 (by decide)) x p (false :: true :: Lb) false [] from by
          show stepCfg framedBigM _ = _; exact fstep_DR1_false x p (true :: Lb) [false]]
      simp
  | succ m ih =>
      intro p Lb
      have hR : List.replicate (m + 1) true ++ [false, false]
          = true :: (List.replicate m true ++ [false, false]) := by
        rw [List.replicate_succ, List.cons_append]
      rw [hR, show m + 1 + 2 = 1 + (m + 2) from by omega, run_add_steps]
      rw [show run framedBigM 1 (fcC (fsSt 17 (by decide)) x p Lb true
              (true :: (List.replicate m true ++ [false, false])))
            = fcC (fsSt 17 (by decide)) x p (true :: Lb) true
                (List.replicate m true ++ [false, false]) from by
          show stepCfg framedBigM _ = _; exact fstep_DR1_true x p Lb (true :: (List.replicate m true ++ [false, false]))]
      rw [ih p (true :: Lb)]
      simp [List.replicate_succ, List.cons_append, replicate_true_cons]

/-! ### The drag round trip -/

theorem fdrag_run (B k : Nat) (hk : k ≤ B) :
    run framedBigM (2 * k + 12)
      (fcC (fsSt 10 (by decide)) (bigIn B) (B + 1)
        ((emitted (k + 1)).reverse ++ [true, true]) false [])
      = fcC (fsSt 4 (by decide)) (bigIn B) (B - k)
          ((emitted (k + 1)).reverse ++ [true, true]) false [] := by
  have hLk : (emitted (k + 1)).reverse ++ [true, true]
      = false :: (List.replicate (k + 2) true ++ false :: ((emitted k).reverse ++ [true, true])) := by
    rw [emitted_rev_succ k, List.cons_append]
    congr 1
    rw [List.append_assoc (List.replicate k true ++ [true, true, false]) (emitted k).reverse,
      rev_block k ((emitted k).reverse ++ [true, true])]
  rw [hLk]
  rw [show 2 * k + 12 = 1 + (1 + (1 + (1 + (1 + (((k + 1) + 2) + (1 + ((k + 1) + 2)))))))
        from by omega]
  rw [run_add_steps, framed_run_one, fstep_PR0]
  rw [run_add_steps, framed_run_one, fstep_PR1]
  rw [run_add_steps, framed_run_one, fstep_PR2]
  rw [show B + 1 + 1 + 1 + 1 = B + 4 from by omega]
  rw [run_add_steps, framed_run_one, fstep_DL0]
  simp only [List.tail_cons, List.headD_cons]
  rw [show B + 4 - 1 = B + 3 from by omega]
  rw [run_add_steps, framed_run_one, fstep_DL1]
  rw [show (List.replicate (k + 2) true ++ false :: ((emitted k).reverse ++ [true, true])).tail
        = List.replicate (k + 1) true ++ false :: ((emitted k).reverse ++ [true, true]) from by
      rw [show k + 2 = (k + 1) + 1 from by omega, tail_rep]]
  rw [show (List.replicate (k + 2) true ++ false :: ((emitted k).reverse ++ [true, true])).headD false = true from by
      rw [show k + 2 = (k + 1) + 1 from by omega, List.replicate_succ, List.cons_append]; rfl]
  rw [show B + 3 - 1 = B + 2 from by omega]
  rw [run_add_steps, fdl2_run (bigIn B) (k + 1) (B + 2) ((emitted k).reverse ++ [true, true]) [false, false]]
  rw [show B + 2 - ((k + 1) + 1) = B - k from by omega]
  rw [run_add_steps, framed_run_one, fstep_DR0]
  rw [show (List.replicate (k + 2) true ++ [false, false]).tail
        = List.replicate (k + 1) true ++ [false, false] from by
      rw [show k + 2 = (k + 1) + 1 from by omega, tail_rep]]
  rw [show (List.replicate (k + 2) true ++ [false, false]).headD false = true from by
      rw [show k + 2 = (k + 1) + 1 from by omega, List.replicate_succ, List.cons_append]; rfl]
  rw [fdr1_run (bigIn B) (k + 1) (B - k) (false :: ((emitted k).reverse ++ [true, true]))]

/-! ### One block transition -/

theorem fblock_run (B k : Nat) (hk : k ≤ B) :
    run framedBigM (3 * k + 18) (fInv B k) = fInv B (k + 1) := by
  have hblk : run framedBigM 1 (fInv B k)
      = fcC (fsSt 5 (by decide)) (bigIn B) (B + 1 - k)
          ((emitted k).reverse ++ [true, true]) false [] := by
    rw [framed_run_one]
    by_cases hk0 : k = 0
    · subst hk0
      rw [show B + 1 - 0 = B + 1 from by omega]
      rw [show fInv B 0 = fcC (fsSt 4 (by decide)) (bigIn B) (B + 1)
            ((emitted 0).reverse ++ [true, true]) false [] from by simp [fInv]]
      exact fstep_BLK_none _ _ _ _ _ (read_bigIn_none B)
    · have hk1 : 1 ≤ k := by omega
      have hp1 : 1 ≤ B + 1 - k := by omega
      have hp2 : B + 1 - k ≤ B := by omega
      rw [show fInv B k = fcC (fsSt 4 (by decide)) (bigIn B) (B + 1 - k)
            ((emitted k).reverse ++ [true, true]) false [] from by simp [fInv]]
      exact fstep_BLK_some _ _ _ _ _ (read_bigIn_true B (B + 1 - k) hp1 hp2)
  rw [show 3 * k + 18 = 1 + (1 + (1 + (1 + ((k + 1) + (1 + (2 * k + 12)))))) from by omega]
  rw [run_add_steps, hblk]
  rw [run_add_steps, framed_run_one, fstep_WF]
  rw [run_add_steps, framed_run_one, fstep_WT1]
  rw [run_add_steps, framed_run_one, fstep_WT2]
  rw [show k + 1 = (B + 1 - (B + 1 - k)) + 1 from by omega]
  rw [run_add_steps]
  rw [fscan_total B (B + 1 - k)
      (true :: true :: false :: ((emitted k).reverse ++ [true, true])) (by omega) (by omega)]
  rw [show B + 1 - (B + 1 - k) = k from by omega]
  rw [run_add_steps, framed_run_one, fstep_WFT]
  rw [show false :: (List.replicate k true ++ true :: true :: false :: ((emitted k).reverse ++ [true, true]))
        = (emitted (k + 1)).reverse ++ [true, true] from by
      rw [emitted_rev_succ k]; simp [List.append_assoc]]
  rw [fdrag_run B k hk]
  simp only [fInv]
  rw [show B + 1 - (k + 1) = B - k from by omega]

/-! ### Initialisation -/

theorem fInit_run (B : Nat) :
    run framedBigM (B + 5) (startCfg framedBigM (fun _ : Fin 1 => bigIn B)) = fInv B 0 := by
  have hstart : startCfg framedBigM (fun _ : Fin 1 => bigIn B)
      = fcC (fsSt 0 (by decide)) (bigIn B) 0 [] false [] := by
    simp [startCfg, fcC, Tape.blank]
  have h3 : run framedBigM 3 (startCfg framedBigM (fun _ : Fin 1 => bigIn B))
      = fcC (fsSt 3 (by decide)) (bigIn B) 0 [true, true, true] false [] := by
    show stepCfg framedBigM (stepCfg framedBigM
        (stepCfg framedBigM (startCfg framedBigM (fun _ : Fin 1 => bigIn B))))
      = fcC (fsSt 3 (by decide)) (bigIn B) 0 [true, true, true] false []
    rw [hstart, fstep_INIT, fstep_F1, fstep_F2]
  rw [show B + 5 = 3 + (B + 2) from by omega]
  rw [run_add_steps, h3]
  rw [fseek_total B [true, true, true] false []]
  simp only [fInv]
  rw [show B + 1 - 0 = B + 1 from by omega]
  rw [emitted_zero]
  simp [List.reverse_cons, List.reverse_nil, List.tail_nil]

/-! ### The finish: frame the clause and halt -/

theorem ffinish_run (B : Nat) :
    run framedBigM 4 (fInv B (B + 1))
      = fcC (fsSt 21 (by decide)) (bigIn B) 0
          (false :: false :: false :: ((emitted (B + 1)).reverse ++ [true, true])) false [] := by
  have hInv : fInv B (B + 1)
      = fcC (fsSt 4 (by decide)) (bigIn B) 0
          ((emitted (B + 1)).reverse ++ [true, true]) false [] := by
    simp only [fInv]; rw [show B + 1 - (B + 1) = 0 from by omega]
  rw [hInv]
  show run framedBigM (1 + 3)
        (fcC (fsSt 4 (by decide)) (bigIn B) 0 ((emitted (B + 1)).reverse ++ [true, true]) false [])
      = fcC (fsSt 21 (by decide)) (bigIn B) 0
          (false :: false :: false :: ((emitted (B + 1)).reverse ++ [true, true])) false []
  rw [run_add_steps, framed_run_one]
  rw [show stepCfg framedBigM (fcC (fsSt 4 (by decide)) (bigIn B) 0 ((emitted (B + 1)).reverse ++ [true, true]) false [])
        = fcC (fsSt 18 (by decide)) (bigIn B) 0 ((emitted (B + 1)).reverse ++ [true, true]) false [] from
      fstep_BLK_false _ _ _ _ _ (read_bigIn_zero B)]
  show stepCfg framedBigM (stepCfg framedBigM (stepCfg framedBigM
        (fcC (fsSt 18 (by decide)) (bigIn B) 0 ((emitted (B + 1)).reverse ++ [true, true]) false [])))
      = fcC (fsSt 21 (by decide)) (bigIn B) 0
          (false :: false :: false :: ((emitted (B + 1)).reverse ++ [true, true])) false []
  rw [show stepCfg framedBigM (fcC (fsSt 18 (by decide)) (bigIn B) 0 ((emitted (B + 1)).reverse ++ [true, true]) false [])
        = fcC (fsSt 19 (by decide)) (bigIn B) 0 (false :: ((emitted (B + 1)).reverse ++ [true, true])) false [] from
      fstep_END1 _ _ _]
  rw [show stepCfg framedBigM (fcC (fsSt 19 (by decide)) (bigIn B) 0 (false :: ((emitted (B + 1)).reverse ++ [true, true])) false [])
        = fcC (fsSt 20 (by decide)) (bigIn B) 0 (false :: false :: ((emitted (B + 1)).reverse ++ [true, true])) false [] from
      fstep_END2 _ _ _]
  rw [show stepCfg framedBigM (fcC (fsSt 20 (by decide)) (bigIn B) 0 (false :: false :: ((emitted (B + 1)).reverse ++ [true, true])) false [])
        = fcC (fsSt 21 (by decide)) (bigIn B) 0 (false :: false :: false :: ((emitted (B + 1)).reverse ++ [true, true])) false [] from
      fstep_END3 _ _ _]

theorem ffinish_content (B : Nat) :
    Tape.content (fcC (fsSt 21 (by decide)) (bigIn B) 0
        (false :: false :: false :: ((emitted (B + 1)).reverse ++ [true, true])) false []).work
      = encCNF [bigLits B] := by
  simp only [fcC, Tape.content]
  rw [show (false :: false :: false :: ((emitted (B + 1)).reverse ++ [true, true])).reverse
        = [true, true] ++ emitted (B + 1) ++ [false, false, false] from by
      simp [List.reverse_append, List.append_assoc]]
  rw [encCNF_bigOut B, bigOut_succ B]
  simp [List.append_assoc]

/-! ### The main run -/

/-- Time after `k` blocks (including the framed initialisation). -/
def PTf (B : Nat) : Nat → Nat
  | 0 => B + 5
  | (k + 1) => PTf B k + (3 * k + 18)

theorem PTf_eq (B k : Nat) : PTf B k = B + 5 + SS k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [PTf, ih, SS]; omega

/-- The invariant after `k ≤ B+1` blocks. -/
theorem fmain_run (B : Nat) :
    ∀ k, k ≤ B + 1 →
      run framedBigM (PTf B k) (startCfg framedBigM (fun _ : Fin 1 => bigIn B)) = fInv B k := by
  intro k
  induction k with
  | zero => intro _; exact fInit_run B
  | succ k ih =>
      intro hk
      rw [show PTf B (k + 1) = PTf B k + (3 * k + 18) from rfl]
      rw [run_add_steps, ih (by omega)]
      exact fblock_run B k (by omega)

/-- **The exact run of the framed-formula emitter.**  On input `false :: 1^B`,
`framedBigM` halts in `3*(B*(B+1)/2) + 19*B + 27 = Θ(B²)` steps with
`encCNF [bigLits B]` — the full one-clause framed formula — on the work tape. -/
theorem framedBigM_run (B : Nat) :
    framedBigM.isHalt (run framedBigM (3 * (B * (B + 1) / 2) + 19 * B + 27)
        (startCfg framedBigM (fun _ : Fin 1 => bigIn B))).state = true ∧
    Tape.content (run framedBigM (3 * (B * (B + 1) / 2) + 19 * B + 27)
        (startCfg framedBigM (fun _ : Fin 1 => bigIn B))).work = encCNF [bigLits B] := by
  have hmain := fmain_run B (B + 1) (Nat.le_refl _)
  have hT : 3 * (B * (B + 1) / 2) + 19 * B + 27 = PTf B (B + 1) + 4 := by
    rw [PTf_eq, SS_eq_S, S_closed]; omega
  have hrun : run framedBigM (3 * (B * (B + 1) / 2) + 19 * B + 27)
        (startCfg framedBigM (fun _ : Fin 1 => bigIn B))
      = run framedBigM 4 (fInv B (B + 1)) := by
    rw [hT, run_add_steps, hmain]
  rw [hrun, ffinish_run B]
  exact ⟨rfl, ffinish_content B⟩

/-- **Correspondence.**  `framedBigM` emits exactly `encCNF [bigLits B]` — the
serialisation of the framed one-clause formula `(y_0 ∨ … ∨ y_B)` — in exactly
`3*(B*(B+1)/2) + 19*B + 27 = Θ(B²)` steps. -/
theorem framedBigM_emits_encCNF (B : Nat) :
    framedBigM.isHalt (run framedBigM (3 * (B * (B + 1) / 2) + 19 * B + 27)
        (startCfg framedBigM (fun _ : Fin 1 => bigIn B))).state = true ∧
    Tape.content (run framedBigM (3 * (B * (B + 1) / 2) + 19 * B + 27)
        (startCfg framedBigM (fun _ : Fin 1 => bigIn B))).work = encCNF [bigLits B] :=
  framedBigM_run B

/-- **The machine is absorbing**: its unique halting state `21` is a fixed point
of the transition, as required by `PolyTimeWord`. -/
theorem framedBigM_absorbing : Absorbing framedBigM := by
  intro q σ w h
  have hq : q.val = 21 := of_decide_eq_true h
  have hqfin : q = fsSt 21 (by decide) := Fin.ext (by rw [hq]; rfl)
  subst hqfin
  simp [framedBigM, fsSt]

/-! ## Axiom footprints -/

#print axioms fseek_total
#print axioms fscan_total
#print axioms fdl2_run
#print axioms fdr1_run
#print axioms fdrag_run
#print axioms fblock_run
#print axioms fInit_run
#print axioms ffinish_run
#print axioms fmain_run
#print axioms framedBigM_run
#print axioms framedBigM_emits_encCNF
#print axioms framedBigM_absorbing

end PVNP
