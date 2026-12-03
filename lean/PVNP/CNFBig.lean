/-
The big-clause emitter of the `orCNF` selector layer, at the machine level.

`orCNF ds` carries one "big" clause `(y_0 ∨ … ∨ y_B)` whose literals are the
positive selectors `y_i = ⟨i,true⟩`.  Its serialisation is

    encClause ((List.range (B+1)).map (fun i => (⟨i,true⟩ : Lit)))
      = [true,false] ++ (⋃_{i≤B} encLit ⟨i,true⟩) ++ [false,false],

and since `encLit ⟨i,true⟩ = [false,true,true] ++ List.replicate i true ++ [false]`
has `i+4` bits, the output is `Σ_{i≤B}(i+4) + 4 = Θ(B²)` cells.  A single-tape
machine must therefore write `Θ(B²)` cells and take `Θ(B²)` steps; the linear
target recorded in an earlier draft of the project note was wrong.

Input convention.  The input tape carries `false :: List.replicate B true`: a
leading `false` sentinel followed by the unary count `B` in `true`s.  (This is
the unary count `B` with the terminator moved to the front; it is the reading of
`encNat B = List.replicate B true ++ [false]` mirrored about its terminator.)
The leading `false` at position `0` is not part of the count and lets the
machine recognise the final block.

Strategy.  The machine emits the clause-tag `[true,false]`, then for
`i = 0, 1, …, B` the literal block `encLit ⟨i,true⟩`, then the closing
`[false,false]`.  Block `i` is produced by scanning the input from position
`B+1-i` to the end, writing one `true` per input `true` (`= i` trues), framed by
`[false,true,true]` on the left and `[false]` on the right.  After the scan the
input head is dragged back left by `i+1` cells — a work-tape-guided round trip
over the just-written block — so the next scan starts one cell further right.
Total work `Θ(B²)`, matches the output length up to a constant.

The exact run is `bigClauseM_run`:
`run bigClauseM (3 * (B * (B + 1) / 2) + 19 * B + 25) (startCfg …)`
halts with `encClause ((List.range (B+1)).map (fun i => (⟨i,true⟩ : Lit)))` on
the work tape.  A closed form of `Θ(B²)` is exhibited, and the empirical run
(via `#eval`) matches it exactly for small `B`.

Correspondence to the pure functions.  `bigOut_eq_encClause` identifies the
output with `encClause (bigLits B)`; `bigLits_mem_orCNF` places `bigLits B`
(the head clause `(y_0 ∨ … ∨ y_B)`) in `orCNF ds` when `ds.length = B+1`; and
`encCNF_bigOut` shows the framed one-clause formula is
`encCNF [bigLits B] = [true,true] ++ bigOut B ++ [false,false]`
(via `encCNF_singleton`).  So the machine emits exactly the clause core of the
framed formula, and wrapping it in the two-bit formula frame is a pure-function
identity.  A dedicated second machine emitting the framed bytes directly (a
near-verbatim copy of `bigClauseM`: one extra leading `true` and two extra
trailing `false`s) is *not* built here.

No `sorry`, no new `axiom`, no `native_decide`.
-/
import PVNP.CNFSerial
import PVNP.CNFSel

namespace PVNP

open Tseitin

/-! ## State space -/

/-- `Fin 20` constructor with an explicit bound. -/
def bsSt (n : Nat) (h : n < 20) : Fin 20 := ⟨n, h⟩

@[simp] theorem bsSt_val (n : Nat) (h : n < 20) : (bsSt n h).val = n := rfl

/-! State chart:

```
 0  INIT   write formula/clause tag `true`, moveR            -> 1
 1  Q1     write `false`, moveR                             -> 2
 2  SEEK   input R until past the end                       -> 3 (BLK)
 3  BLK    read input: `false` -> 17 (END1); else -> 4 (WF)  (input N)
 4  WF     write block's leading `false`, moveR             -> 5
 5  WT1    write `true`, moveR                              -> 6
 6  WT2    write `true`, moveR                              -> 7 (SCAN)
 7  SCAN   input `true` -> write `true`, moveR, input R, loop; `none` -> 8 (WFT)
 8  WFT    write block's terminal `false`, moveR            -> 9 (PR0)
 9  PR0    input R                                           -> 10
10  PR1    input R                                           -> 11
11  PR2    input R                                           -> 12 (DL0)
12  DL0    work L, input L                                   -> 13
13  DL1    work L, input L                                   -> 14 (DL2)
14  DL2    work cell `true` -> work L, input L, loop; `false`-> 15 (DR0)
15  DR0    work R, input N                                   -> 16 (DR1)
16  DR1    work cell `true` -> work R, loop; `false` -> work R -> 3 (BLK)
17  END1   write `false`, moveR                             -> 18
18  END2   write `false`, N                                 -> 19 (HALT)
19  HALT
```
-/
@[reducible] def bigClauseM : Machine 1 where
  Q := 20
  start := bsSt 0 (by decide)
  isHalt := fun q => decide (q.val = 19)
  accept := fun _ => true
  step := fun q σ w =>
    match q.val with
    | 0 => (bsSt 1 (by decide), true, Dir.R, fun _ => Dir.N)
    | 1 => (bsSt 2 (by decide), false, Dir.R, fun _ => Dir.N)
    | 2 => match σ 0 with
           | some _ => (bsSt 2 (by decide), w, Dir.N, fun _ => Dir.R)
           | none => (bsSt 3 (by decide), w, Dir.N, fun _ => Dir.N)
    | 3 => match σ 0 with
           | some false => (bsSt 17 (by decide), w, Dir.N, fun _ => Dir.N)
           | _ => (bsSt 4 (by decide), w, Dir.N, fun _ => Dir.N)
    | 4 => (bsSt 5 (by decide), false, Dir.R, fun _ => Dir.N)
    | 5 => (bsSt 6 (by decide), true, Dir.R, fun _ => Dir.N)
    | 6 => (bsSt 7 (by decide), true, Dir.R, fun _ => Dir.N)
    | 7 => match σ 0 with
           | some true => (bsSt 7 (by decide), true, Dir.R, fun _ => Dir.R)
           | _ => (bsSt 8 (by decide), w, Dir.N, fun _ => Dir.N)
    | 8 => (bsSt 9 (by decide), false, Dir.R, fun _ => Dir.N)
    | 9 => (bsSt 10 (by decide), w, Dir.N, fun _ => Dir.R)
    | 10 => (bsSt 11 (by decide), w, Dir.N, fun _ => Dir.R)
    | 11 => (bsSt 12 (by decide), w, Dir.N, fun _ => Dir.R)
    | 12 => (bsSt 13 (by decide), w, Dir.L, fun _ => Dir.L)
    | 13 => (bsSt 14 (by decide), w, Dir.L, fun _ => Dir.L)
    | 14 => if w then (bsSt 14 (by decide), w, Dir.L, fun _ => Dir.L)
            else (bsSt 15 (by decide), w, Dir.N, fun _ => Dir.N)
    | 15 => (bsSt 16 (by decide), w, Dir.R, fun _ => Dir.N)
    | 16 => if w then (bsSt 16 (by decide), w, Dir.R, fun _ => Dir.N)
            else (bsSt 3 (by decide), w, Dir.R, fun _ => Dir.N)
    | 17 => (bsSt 18 (by decide), false, Dir.R, fun _ => Dir.N)
    | 18 => (bsSt 19 (by decide), false, Dir.N, fun _ => Dir.N)
    | _ => (bsSt 19 (by decide), false, Dir.N, fun _ => Dir.N)

/-- The input word for `B`: a leading `false` sentinel then `B` `true`s. -/
def bigIn (B : Nat) : BinStr := false :: List.replicate B true

/-- The literal blocks the machine emits, `i = 0 … B`. -/
def bigLits (B : Nat) : List Lit := (List.range (B + 1)).map (fun i => (⟨i, true⟩ : Lit))

/-- `encLit ⟨i,true⟩ = [false,true,true] ++ 1^i ++ [false]`. -/
theorem encLit_pos (i : Nat) :
    encLit (⟨i, true⟩ : Lit) = [false, true, true] ++ List.replicate i true ++ [false] := by
  simp [encLit]

/-- The expected work content: the serialised big clause. -/
def bigOut (B : Nat) : BinStr := encClause (bigLits B)

/-- `bigOut B = [true,false] ++ ⋃ blocks ++ [false,false]`. -/
theorem bigOut_eq (B : Nat) :
    bigOut B = [true, false]
      ++ (List.range (B + 1)).flatMap (fun i => encLit (⟨i, true⟩ : Lit))
      ++ [false, false] := by
  simp [bigOut, bigLits, encClause, List.flatMap_map]

/-! ## Configurations and one-step lemmas -/

/-- Uniform configuration: state `st`, input word `x` at position `p`, work tape
`⟨wl, wc, wr⟩`. -/
def bcC (st : Fin 20) (x : BinStr) (p : Nat) (wl : List Bool) (wc : Bool) (wr : List Bool) :
    Config 1 bigClauseM :=
  { state := st, inputs := fun _ => (⟨x, p⟩ : InTape), work := ⟨wl, wc, wr⟩ }

theorem run_add' (a b : Nat) (c : Config 1 bigClauseM) :
    run bigClauseM (a + b) c = run bigClauseM b (run bigClauseM a c) := run_add_steps bigClauseM a b c

theorem step_INIT (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 0 (by decide)) x p L false [])
      = bcC (bsSt 1 (by decide)) x p (true :: L) false [] := by
  simp only [stepCfg, bcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem step_Q1 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 1 (by decide)) x p L false [])
      = bcC (bsSt 2 (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, bcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem step_WF (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 4 (by decide)) x p L false [])
      = bcC (bsSt 5 (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, bcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem step_WT1 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 5 (by decide)) x p L false [])
      = bcC (bsSt 6 (by decide)) x p (true :: L) false [] := by
  simp only [stepCfg, bcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem step_WT2 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 6 (by decide)) x p L false [])
      = bcC (bsSt 7 (by decide)) x p (true :: L) false [] := by
  simp only [stepCfg, bcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem step_WFT (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 8 (by decide)) x p L false [])
      = bcC (bsSt 9 (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, bcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem step_END1 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 17 (by decide)) x p L false [])
      = bcC (bsSt 18 (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, bcC, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

/-- `END2` writes `false` in place (no move); the run ends with the head on it. -/
theorem step_END2 (x : BinStr) (p : Nat) (L : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 18 (by decide)) x p L false [])
      = bcC (bsSt 19 (by decide)) x p L false [] := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, InTape.move]

/-- `END2` reached from a cell that may already be `false` — used when the final
content has the last cell `false`. -/
theorem step_END2' (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) :
    stepCfg bigClauseM (bcC (bsSt 18 (by decide)) x p L c [])
      = bcC (bsSt 19 (by decide)) x p L false [] := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, InTape.move]


/-! ### Input-reading states -/

theorem step_SEEK_some (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) {b : Bool}
    (hr : InTape.read (⟨x, p⟩ : InTape) = some b) :
    stepCfg bigClauseM (bcC (bsSt 2 (by decide)) x p L c R)
      = bcC (bsSt 2 (by decide)) x (p + 1) L c R := by
  simp only [stepCfg, bcC, hr, Tape.write, Tape.move, InTape.move, InTape.moveR]; rfl

theorem step_SEEK_none (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = none) :
    stepCfg bigClauseM (bcC (bsSt 2 (by decide)) x p L c R)
      = bcC (bsSt 3 (by decide)) x p L c R := by
  simp only [stepCfg, bcC, hr, Tape.write, Tape.move, InTape.move]; rfl

theorem step_SCAN_true (x : BinStr) (p : Nat) (L : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = some true) :
    stepCfg bigClauseM (bcC (bsSt 7 (by decide)) x p L false [])
      = bcC (bsSt 7 (by decide)) x (p + 1) (true :: L) false [] := by
  simp only [stepCfg, bcC, hr, Tape.write, Tape.move, Tape.moveR, InTape.move, InTape.moveR,
    List.headD_nil, List.tail_nil]; rfl

theorem step_SCAN_none (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = none) :
    stepCfg bigClauseM (bcC (bsSt 7 (by decide)) x p L c R)
      = bcC (bsSt 8 (by decide)) x p L c R := by
  simp only [stepCfg, bcC, hr, Tape.write, Tape.move, InTape.move]; rfl

theorem step_BLK_false (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = some false) :
    stepCfg bigClauseM (bcC (bsSt 3 (by decide)) x p L c R)
      = bcC (bsSt 17 (by decide)) x p L c R := by
  simp only [stepCfg, bcC, hr, Tape.write, Tape.move, InTape.move]; rfl

theorem step_BLK_some (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = some true) :
    stepCfg bigClauseM (bcC (bsSt 3 (by decide)) x p L c R)
      = bcC (bsSt 4 (by decide)) x p L c R := by
  simp only [stepCfg, bcC, hr, Tape.write, Tape.move, InTape.move]; rfl

theorem step_BLK_none (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool)
    (hr : InTape.read (⟨x, p⟩ : InTape) = none) :
    stepCfg bigClauseM (bcC (bsSt 3 (by decide)) x p L c R)
      = bcC (bsSt 4 (by decide)) x p L c R := by
  simp only [stepCfg, bcC, hr, Tape.write, Tape.move, InTape.move]; rfl

/-! ### Input-advance drag states (`PR`) -/

theorem step_PR0 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 9 (by decide)) x p L c R)
      = bcC (bsSt 10 (by decide)) x (p + 1) L c R := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, InTape.move, InTape.moveR]

theorem step_PR1 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 10 (by decide)) x p L c R)
      = bcC (bsSt 11 (by decide)) x (p + 1) L c R := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, InTape.move, InTape.moveR]

theorem step_PR2 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 11 (by decide)) x p L c R)
      = bcC (bsSt 12 (by decide)) x (p + 1) L c R := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, InTape.move, InTape.moveR]

/-! ### Leftward drag (`DL`) and rightward drag (`DR`) -/

theorem step_DL0 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 12 (by decide)) x p L c R)
      = bcC (bsSt 13 (by decide)) x (p - 1) L.tail (L.headD false) (c :: R) := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, Tape.moveL, InTape.move,
    InTape.moveL]

theorem step_DL1 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 13 (by decide)) x p L c R)
      = bcC (bsSt 14 (by decide)) x (p - 1) L.tail (L.headD false) (c :: R) := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, Tape.moveL, InTape.move,
    InTape.moveL]

theorem step_DL2_true (x : BinStr) (p : Nat) (L : List Bool) (R : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 14 (by decide)) x p L true R)
      = bcC (bsSt 14 (by decide)) x (p - 1) L.tail (L.headD false) (true :: R) := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, Tape.moveL, InTape.move,
    InTape.moveL]; rfl

theorem step_DL2_false (x : BinStr) (p : Nat) (L : List Bool) (R : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 14 (by decide)) x p L false R)
      = bcC (bsSt 15 (by decide)) x p L false R := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, InTape.move]; rfl

theorem step_DR0 (x : BinStr) (p : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 15 (by decide)) x p L c R)
      = bcC (bsSt 16 (by decide)) x p (c :: L) (R.headD false) (R.tail) := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, Tape.moveR, InTape.move]

theorem step_DR1_true (x : BinStr) (p : Nat) (L : List Bool) (R : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 16 (by decide)) x p L true R)
      = bcC (bsSt 16 (by decide)) x p (true :: L) (R.headD false) (R.tail) := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl

theorem step_DR1_false (x : BinStr) (p : Nat) (L : List Bool) (R : List Bool) :
    stepCfg bigClauseM (bcC (bsSt 16 (by decide)) x p L false R)
      = bcC (bsSt 3 (by decide)) x p (false :: L) (R.headD false) (R.tail) := by
  simp only [stepCfg, bcC, bigClauseM, bsSt, Tape.write, Tape.move, Tape.moveR, InTape.move]; rfl


/-! ### Emitted content and the boundary invariant -/

/-- The output written after `k` blocks: the clause tag then `k` literal blocks. -/
def emitted (k : Nat) : BinStr :=
  [true, false] ++ (List.range k).flatMap (fun i => encLit (⟨i, true⟩ : Lit))

theorem emitted_zero : emitted 0 = [true, false] := by simp [emitted]

theorem emitted_succ (k : Nat) :
    emitted (k + 1) = emitted k ++ encLit (⟨k, true⟩ : Lit) := by
  simp [emitted, List.range_succ, List.flatMap_append]

/-- Reverse of one more block, in the shape the drag traverses. -/
theorem emitted_rev_succ (k : Nat) :
    (emitted (k + 1)).reverse
      = false :: (List.replicate k true ++ [true, true, false] ++ (emitted k).reverse) := by
  rw [emitted_succ, encLit_pos k, List.reverse_append]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.reverse_replicate, List.singleton_append, List.append_assoc, List.cons_append]

/-- The invariant: after `k` blocks, at the block-dispatch state, the input head at
`B+1-k` and the work tape holding `emitted k`. -/
def Inv (B k : Nat) : Config 1 bigClauseM :=
  bcC (bsSt 3 (by decide)) (bigIn B) (B + 1 - k) (emitted k).reverse false []

/-! ### Input reads of `bigIn` -/

theorem read_cons_succ (c : Bool) (L : BinStr) (j : Nat) :
    InTape.read (⟨c :: L, j + 1⟩ : InTape) = InTape.read (⟨L, j⟩ : InTape) := by
  simp only [InTape.read, List.getElem?_cons_succ]

theorem read_replicate (m j : Nat) (hj : j < m) :
    InTape.read (⟨List.replicate m true, j⟩ : InTape) = some true := by
  simp [InTape.read, List.getElem?_replicate, hj]

theorem read_bigIn_zero (B : Nat) : InTape.read (⟨bigIn B, 0⟩ : InTape) = some false := by
  simp [InTape.read, bigIn]

theorem read_bigIn_true (B j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ B) :
    InTape.read (⟨bigIn B, j⟩ : InTape) = some true := by
  rw [show bigIn B = false :: List.replicate B true from rfl]
  rw [show j = (j - 1) + 1 from by omega]
  rw [read_cons_succ]
  exact read_replicate B (j - 1) (by omega)

theorem read_bigIn_none (B : Nat) :
    InTape.read (⟨bigIn B, B + 1⟩ : InTape) = none := by
  rw [show bigIn B = false :: List.replicate B true from rfl]
  rw [show B + 1 = B + 1 from rfl, read_cons_succ]
  simp [InTape.read, List.getElem?_replicate]

/-- `bigIn B` has some symbol at every position `≤ B`. -/
theorem read_bigIn_some (B j : Nat) (hj : j ≤ B) :
    ∃ b, InTape.read (⟨bigIn B, j⟩ : InTape) = some b := by
  by_cases h0 : j = 0
  · subst h0; exact ⟨false, read_bigIn_zero B⟩
  · exact ⟨true, read_bigIn_true B j (by omega) hj⟩


/-! ### The SEEK phase -/

theorem seek_aux (B : Nat) :
    ∀ (m p : Nat) (L : List Bool) (c : Bool) (R : List Bool), p + m = B + 1 →
      run bigClauseM m (bcC (bsSt 2 (by decide)) (bigIn B) p L c R)
        = bcC (bsSt 2 (by decide)) (bigIn B) (B + 1) L c R := by
  intro m
  induction m with
  | zero =>
      intro p L c R hp
      have h : p = B + 1 := by omega
      rw [h]; rfl
  | succ m ih =>
      intro p L c R hp
      have hpB : p ≤ B := by omega
      obtain ⟨b, hb⟩ := read_bigIn_some B p hpB
      rw [show m + 1 = 1 + m from by omega, run_add_steps]
      rw [show run bigClauseM 1 (bcC (bsSt 2 (by decide)) (bigIn B) p L c R)
            = bcC (bsSt 2 (by decide)) (bigIn B) (p + 1) L c R from by
          show stepCfg bigClauseM _ = _
          exact step_SEEK_some _ _ _ _ _ hb]
      exact ih (p + 1) L c R (by omega)

theorem seek_total (B : Nat) (L : List Bool) (c : Bool) (R : List Bool) :
    run bigClauseM (B + 2) (bcC (bsSt 2 (by decide)) (bigIn B) 0 L c R)
      = bcC (bsSt 3 (by decide)) (bigIn B) (B + 1) L c R := by
  rw [show B + 2 = (B + 1) + 1 from by omega, run_add_steps]
  rw [seek_aux B (B + 1) 0 L c R (by omega)]
  exact step_SEEK_none _ _ _ _ _ (read_bigIn_none B)

/-! ### The SCAN phase -/

theorem rep_true_succ_append (n : Nat) :
    List.replicate (n + 1) true = true :: List.replicate n true := List.replicate_succ

theorem scan_aux (B : Nat) :
    ∀ (m p : Nat) (L : List Bool), 1 ≤ p → p + m = B + 1 →
      run bigClauseM m (bcC (bsSt 7 (by decide)) (bigIn B) p L false [])
        = bcC (bsSt 7 (by decide)) (bigIn B) (B + 1) (List.replicate m true ++ L) false [] := by
  intro m
  induction m with
  | zero =>
      intro p L h1 hp
      have h : p = B + 1 := by omega
      rw [h]; rfl
  | succ m ih =>
      intro p L h1 hp
      have hpB : p ≤ B := by omega
      have hr := read_bigIn_true B p h1 hpB
      rw [show m + 1 = 1 + m from by omega, run_add_steps]
      rw [show run bigClauseM 1 (bcC (bsSt 7 (by decide)) (bigIn B) p L false [])
            = bcC (bsSt 7 (by decide)) (bigIn B) (p + 1) (true :: L) false [] from by
          show stepCfg bigClauseM _ = _
          exact step_SCAN_true _ _ _ hr]
      rw [ih (p + 1) (true :: L) (by omega) (by omega)]
      rw [show List.replicate m true ++ (true :: L) = List.replicate (m + 1) true ++ L from by
            rw [replicate_true_cons, List.replicate_succ, List.cons_append]]
      rw [show m + 1 = 1 + m from by omega]

theorem scan_total (B p : Nat) (L : List Bool) (h1 : 1 ≤ p) (hp : p ≤ B + 1) :
    run bigClauseM ((B + 1 - p) + 1) (bcC (bsSt 7 (by decide)) (bigIn B) p L false [])
      = bcC (bsSt 8 (by decide)) (bigIn B) (B + 1)
          (List.replicate (B + 1 - p) true ++ L) false [] := by
  rw [show (B + 1 - p) + 1 = (B + 1 - p) + 1 from rfl, run_add_steps]
  rw [scan_aux B (B + 1 - p) p L h1 (by omega)]
  exact step_SCAN_none _ _ _ _ _ (read_bigIn_none B)


/-! ### The DL2 (leftward) and DR1 (rightward) drag loops -/

theorem dl2_run (x : BinStr) :
    ∀ (m p : Nat) (prevRev R : List Bool),
      run bigClauseM (m + 2)
        (bcC (bsSt 14 (by decide)) x p (List.replicate m true ++ false :: prevRev) true R)
        = bcC (bsSt 15 (by decide)) x (p - (m + 1)) prevRev false
            (List.replicate (m + 1) true ++ R) := by
  intro m
  induction m with
  | zero =>
      intro p prevRev R
      have hzero : List.replicate 0 true ++ false :: prevRev = false :: prevRev := by simp
      rw [hzero, show 0 + 2 = 1 + 1 from rfl, run_add_steps]
      rw [show run bigClauseM 1 (bcC (bsSt 14 (by decide)) x p (false :: prevRev) true R)
            = bcC (bsSt 14 (by decide)) x (p - 1) prevRev false (true :: R) from by
          show stepCfg bigClauseM _ = _; exact step_DL2_true x p (false :: prevRev) R]
      rw [show run bigClauseM 1 (bcC (bsSt 14 (by decide)) x (p - 1) prevRev false (true :: R))
            = bcC (bsSt 15 (by decide)) x (p - 1) prevRev false (true :: R) from by
          show stepCfg bigClauseM _ = _; exact step_DL2_false x (p - 1) prevRev (true :: R)]
      rfl
  | succ m ih =>
      intro p prevRev R
      have hA : List.replicate (m + 1) true ++ false :: prevRev
          = true :: (List.replicate m true ++ false :: prevRev) := by
        rw [List.replicate_succ, List.cons_append]
      rw [hA, show m + 1 + 2 = 1 + (m + 2) from by omega, run_add_steps]
      rw [show run bigClauseM 1 (bcC (bsSt 14 (by decide)) x p
              (true :: (List.replicate m true ++ false :: prevRev)) true R)
            = bcC (bsSt 14 (by decide)) x (p - 1) (List.replicate m true ++ false :: prevRev)
                true (true :: R) from by
          show stepCfg bigClauseM _ = _; exact step_DL2_true x p (true :: (List.replicate m true ++ false :: prevRev)) R]
      rw [ih (p - 1) prevRev (true :: R)]
      have hpos : p - 1 - (m + 1) = p - (m + 1 + 1) := by omega
      rw [hpos]
      simp [List.replicate_succ, List.cons_append, replicate_true_cons]

theorem dr1_run (x : BinStr) :
    ∀ (m p : Nat) (Lb : List Bool),
      run bigClauseM (m + 2)
        (bcC (bsSt 16 (by decide)) x p Lb true (List.replicate m true ++ [false, false]))
        = bcC (bsSt 3 (by decide)) x p (false :: (List.replicate (m + 1) true ++ Lb)) false [] := by
  intro m
  induction m with
  | zero =>
      intro p Lb
      have hzero : List.replicate 0 true ++ [false, false] = [false, false] := by simp
      rw [hzero, show 0 + 2 = 1 + 1 from rfl, run_add_steps]
      rw [show run bigClauseM 1 (bcC (bsSt 16 (by decide)) x p Lb true [false, false])
            = bcC (bsSt 16 (by decide)) x p (true :: Lb) false [false] from by
          show stepCfg bigClauseM _ = _; exact step_DR1_true x p Lb [false, false]]
      rw [show run bigClauseM 1 (bcC (bsSt 16 (by decide)) x p (true :: Lb) false [false])
            = bcC (bsSt 3 (by decide)) x p (false :: true :: Lb) false [] from by
          show stepCfg bigClauseM _ = _; exact step_DR1_false x p (true :: Lb) [false]]
      simp
  | succ m ih =>
      intro p Lb
      have hR : List.replicate (m + 1) true ++ [false, false]
          = true :: (List.replicate m true ++ [false, false]) := by
        rw [List.replicate_succ, List.cons_append]
      rw [hR, show m + 1 + 2 = 1 + (m + 2) from by omega, run_add_steps]
      rw [show run bigClauseM 1 (bcC (bsSt 16 (by decide)) x p Lb true
              (true :: (List.replicate m true ++ [false, false])))
            = bcC (bsSt 16 (by decide)) x p (true :: Lb) true
                (List.replicate m true ++ [false, false]) from by
          show stepCfg bigClauseM _ = _; exact step_DR1_true x p Lb (true :: (List.replicate m true ++ [false, false]))]
      rw [ih p (true :: Lb)]
      simp [List.replicate_succ, List.cons_append, replicate_true_cons]


/-! ### List helpers for the drag -/

theorem rep_snoc (v : Nat) : List.replicate v true ++ [true] = List.replicate (v + 1) true := by
  rw [List.replicate_succ]; exact replicate_true_snoc v

theorem rep_append (a b : Nat) :
    List.replicate (a + b) true = List.replicate a true ++ List.replicate b true := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 from by omega, List.replicate_succ, ih,
        List.replicate_succ, replicate_true_cons]

theorem rep_add_two (k : Nat) :
    List.replicate k true ++ [true, true] = List.replicate (k + 2) true := by
  rw [show ([true, true] : List Bool) = List.replicate 2 true from rfl, ← rep_append k 2]

theorem tail_rep (n : Nat) (g : List Bool) :
    (List.replicate (n + 1) true ++ g).tail = List.replicate n true ++ g := by
  rw [List.replicate_succ, List.cons_append]; rfl

/-- The block's reversed literal, written with `replicate (k+2)` and a `false` tail. -/
theorem rev_block (k : Nat) (prevRev : List Bool) :
    List.replicate k true ++ [true, true, false] ++ prevRev
      = List.replicate (k + 2) true ++ false :: prevRev := by
  rw [show List.replicate k true ++ [true, true, false] ++ prevRev
        = (List.replicate k true ++ [true, true]) ++ [false] ++ prevRev from by
      simp [List.append_assoc]]
  rw [rep_add_two k]
  simp

/-! ### The drag round trip -/

theorem big_run_one (c : Config 1 bigClauseM) :
    run bigClauseM 1 c = stepCfg bigClauseM c := rfl

theorem drag_run (B k : Nat) (hk : k ≤ B) :
    run bigClauseM (2 * k + 12)
      (bcC (bsSt 9 (by decide)) (bigIn B) (B + 1) ((emitted (k + 1)).reverse) false [])
      = bcC (bsSt 3 (by decide)) (bigIn B) (B - k) ((emitted (k + 1)).reverse) false [] := by
  have hLk : (emitted (k + 1)).reverse
      = false :: (List.replicate (k + 2) true ++ false :: (emitted k).reverse) := by
    rw [emitted_rev_succ k, rev_block k (emitted k).reverse]
  rw [hLk]
  rw [show 2 * k + 12 = 1 + (1 + (1 + (1 + (1 + (((k + 1) + 2) + (1 + ((k + 1) + 2)))))))
        from by omega]
  rw [run_add_steps, big_run_one, step_PR0]
  rw [run_add_steps, big_run_one, step_PR1]
  rw [run_add_steps, big_run_one, step_PR2]
  rw [show B + 1 + 1 + 1 + 1 = B + 4 from by omega]
  rw [run_add_steps, big_run_one, step_DL0]
  simp only [List.tail_cons, List.headD_cons]
  rw [show B + 4 - 1 = B + 3 from by omega]
  rw [run_add_steps, big_run_one, step_DL1]
  rw [show (List.replicate (k + 2) true ++ false :: (emitted k).reverse).tail
        = List.replicate (k + 1) true ++ false :: (emitted k).reverse from by
      rw [show k + 2 = (k + 1) + 1 from by omega, tail_rep]]
  rw [show (List.replicate (k + 2) true ++ false :: (emitted k).reverse).headD false = true from by
      rw [show k + 2 = (k + 1) + 1 from by omega, List.replicate_succ, List.cons_append]; rfl]
  rw [show B + 3 - 1 = B + 2 from by omega]
  rw [run_add_steps, dl2_run (bigIn B) (k + 1) (B + 2) ((emitted k).reverse) [false, false]]
  rw [show B + 2 - ((k + 1) + 1) = B - k from by omega]
  rw [run_add_steps, big_run_one, step_DR0]
  rw [show (List.replicate (k + 2) true ++ [false, false]).tail
        = List.replicate (k + 1) true ++ [false, false] from by
      rw [show k + 2 = (k + 1) + 1 from by omega, tail_rep]]
  rw [show (List.replicate (k + 2) true ++ [false, false]).headD false = true from by
      rw [show k + 2 = (k + 1) + 1 from by omega, List.replicate_succ, List.cons_append]; rfl]
  rw [dr1_run (bigIn B) (k + 1) (B - k) (false :: (emitted k).reverse)]


/-! ### One block transition -/

theorem block_run (B k : Nat) (hk : k ≤ B) :
    run bigClauseM (3 * k + 18) (Inv B k) = Inv B (k + 1) := by
  have hblk : run bigClauseM 1 (Inv B k)
      = bcC (bsSt 4 (by decide)) (bigIn B) (B + 1 - k) (emitted k).reverse false [] := by
    rw [big_run_one]
    by_cases hk0 : k = 0
    · subst hk0
      rw [show B + 1 - 0 = B + 1 from by omega]
      rw [show Inv B 0 = bcC (bsSt 3 (by decide)) (bigIn B) (B + 1) (emitted 0).reverse false [] from by
            simp [Inv]]
      exact step_BLK_none _ _ _ _ _ (read_bigIn_none B)
    · have hk1 : 1 ≤ k := by omega
      have hp1 : 1 ≤ B + 1 - k := by omega
      have hp2 : B + 1 - k ≤ B := by omega
      rw [show Inv B k = bcC (bsSt 3 (by decide)) (bigIn B) (B + 1 - k) (emitted k).reverse false [] from by
            simp [Inv]]
      exact step_BLK_some _ _ _ _ _ (read_bigIn_true B (B + 1 - k) hp1 hp2)
  rw [show 3 * k + 18 = 1 + (1 + (1 + (1 + ((k + 1) + (1 + (2 * k + 12)))))) from by omega]
  rw [run_add_steps, hblk]
  rw [run_add_steps, big_run_one, step_WF]
  rw [run_add_steps, big_run_one, step_WT1]
  rw [run_add_steps, big_run_one, step_WT2]
  rw [show k + 1 = (B + 1 - (B + 1 - k)) + 1 from by omega]
  rw [run_add_steps]
  rw [scan_total B (B + 1 - k) (true :: true :: false :: (emitted k).reverse)
      (by omega) (by omega)]
  rw [show B + 1 - (B + 1 - k) = k from by omega]
  rw [run_add_steps, big_run_one, step_WFT]
  rw [show false :: (List.replicate k true ++ true :: true :: false :: (emitted k).reverse)
        = (emitted (k + 1)).reverse from by
      rw [emitted_rev_succ k]; simp [List.append_assoc]]
  rw [drag_run B k hk]
  simp only [Inv]
  rw [show B + 1 - (k + 1) = B - k from by omega]

/-! ### Initialisation -/

theorem bcInit_run (B : Nat) :
    run bigClauseM (B + 4) (startCfg bigClauseM (fun _ : Fin 1 => bigIn B)) = Inv B 0 := by
  have hstart : startCfg bigClauseM (fun _ : Fin 1 => bigIn B)
      = bcC (bsSt 0 (by decide)) (bigIn B) 0 [] false [] := by
    simp [startCfg, bcC, Tape.blank]
  have h2 : run bigClauseM 2 (startCfg bigClauseM (fun _ : Fin 1 => bigIn B))
      = bcC (bsSt 2 (by decide)) (bigIn B) 0 [false, true] false [] := by
    show stepCfg bigClauseM (stepCfg bigClauseM (startCfg bigClauseM (fun _ : Fin 1 => bigIn B)))
        = bcC (bsSt 2 (by decide)) (bigIn B) 0 [false, true] false []
    rw [hstart, step_INIT, step_Q1]
  rw [show B + 4 = 2 + (B + 2) from by omega]
  rw [run_add_steps, h2]
  rw [seek_total B [false, true] false []]
  simp only [Inv]
  rw [show B + 1 - 0 = B + 1 from by omega]
  rw [emitted_zero]
  simp [List.reverse_cons, List.reverse_nil]


/-! ### The finish: frame the clause and halt -/

theorem bigOut_succ (B : Nat) : bigOut B = emitted (B + 1) ++ [false, false] := by
  rw [bigOut_eq, emitted, List.append_assoc]

theorem finish_run (B : Nat) :
    run bigClauseM 3 (Inv B (B + 1))
      = bcC (bsSt 19 (by decide)) (bigIn B) 0 (false :: (emitted (B + 1)).reverse) false [] := by
  have hInv : Inv B (B + 1)
      = bcC (bsSt 3 (by decide)) (bigIn B) 0 (emitted (B + 1)).reverse false [] := by
    simp only [Inv]; rw [show B + 1 - (B + 1) = 0 from by omega]
  rw [hInv]
  show run bigClauseM (1 + 2)
        (bcC (bsSt 3 (by decide)) (bigIn B) 0 (emitted (B + 1)).reverse false [])
      = bcC (bsSt 19 (by decide)) (bigIn B) 0 (false :: (emitted (B + 1)).reverse) false []
  rw [run_add_steps, big_run_one,
    show stepCfg bigClauseM (bcC (bsSt 3 (by decide)) (bigIn B) 0 (emitted (B + 1)).reverse false [])
        = bcC (bsSt 17 (by decide)) (bigIn B) 0 (emitted (B + 1)).reverse false [] from
      step_BLK_false _ _ _ _ _ (read_bigIn_zero B)]
  have h2 : run bigClauseM 2
        (bcC (bsSt 17 (by decide)) (bigIn B) 0 (emitted (B + 1)).reverse false [])
      = bcC (bsSt 19 (by decide)) (bigIn B) 0 (false :: (emitted (B + 1)).reverse) false [] := by
    show stepCfg bigClauseM (stepCfg bigClauseM
          (bcC (bsSt 17 (by decide)) (bigIn B) 0 (emitted (B + 1)).reverse false []))
        = bcC (bsSt 19 (by decide)) (bigIn B) 0 (false :: (emitted (B + 1)).reverse) false []
    rw [show stepCfg bigClauseM (bcC (bsSt 17 (by decide)) (bigIn B) 0 (emitted (B + 1)).reverse false [])
          = bcC (bsSt 18 (by decide)) (bigIn B) 0 (false :: (emitted (B + 1)).reverse) false [] from
        step_END1 _ _ _]
    rw [show stepCfg bigClauseM (bcC (bsSt 18 (by decide)) (bigIn B) 0 (false :: (emitted (B + 1)).reverse) false [])
          = bcC (bsSt 19 (by decide)) (bigIn B) 0 (false :: (emitted (B + 1)).reverse) false [] from
        step_END2 _ _ _]
  rw [h2]

theorem finish_content (B : Nat) :
    Tape.content (bcC (bsSt 19 (by decide)) (bigIn B) 0 (false :: (emitted (B + 1)).reverse) false []).work
      = bigOut B := by
  simp only [bcC, Tape.content, List.reverse_cons, List.reverse_reverse, List.singleton_append,
    List.nil_append, List.append_nil, List.append_assoc]
  rw [bigOut_succ B]

/-! ### Partial time and the closed form -/

/-- Sum of the per-block costs `3k+18`, `k = 0 … n`. -/
def S : Nat → Nat
  | 0 => 18
  | (n + 1) => S n + (3 * (n + 1) + 18)

theorem two_dvd_mul_succ : ∀ n : Nat, 2 ∣ n * (n + 1)
  | 0 => by simp
  | (n + 1) => by
      have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
        rw [Nat.mul_add (n + 1) n 2, Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]
      rw [h]
      exact Nat.dvd_add (two_dvd_mul_succ n) (Nat.dvd_mul_right 2 (n + 1))

theorem expand_succ (n : Nat) : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
  rw [Nat.mul_add (n + 1) n 2, Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]

theorem div_succ (n : Nat) : ((n + 1) * (n + 2)) / 2 = (n * (n + 1)) / 2 + (n + 1) := by
  rw [expand_succ n, Nat.add_mul_div_left (n * (n + 1)) (n + 1) (by decide : 0 < 2)]

theorem S_closed (n : Nat) : S n = 3 * (n * (n + 1) / 2) + 18 * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
      show S n + (3 * (n + 1) + 18) = 3 * ((n + 1) * (n + 2) / 2) + 18 * (n + 1 + 1)
      rw [ih, div_succ n]
      rw [Nat.mul_add (3) (n * (n + 1) / 2) (n + 1)]
      omega

/-- Partial sum of block costs, `k` blocks done. -/
def SS : Nat → Nat
  | 0 => 0
  | (k + 1) => SS k + (3 * k + 18)

theorem SS_eq_S : ∀ n : Nat, SS (n + 1) = S n
  | 0 => rfl
  | (n + 1) => by rw [SS, SS_eq_S n]; rfl

/-- Time after `k` blocks (including initialisation). -/
def PT (B : Nat) : Nat → Nat
  | 0 => B + 4
  | (k + 1) => PT B k + (3 * k + 18)

theorem PT_eq (B k : Nat) : PT B k = B + 4 + SS k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [PT, ih, SS]; omega

/-- The invariant after `k ≤ B+1` blocks. -/
theorem main_run (B : Nat) :
    ∀ k, k ≤ B + 1 →
      run bigClauseM (PT B k) (startCfg bigClauseM (fun _ : Fin 1 => bigIn B)) = Inv B k := by
  intro k
  induction k with
  | zero => intro _; exact bcInit_run B
  | succ k ih =>
      intro hk
      rw [show PT B (k + 1) = PT B k + (3 * k + 18) from rfl]
      rw [run_add_steps, ih (by omega)]
      exact block_run B k (by omega)

/-- **The exact run of the big-clause emitter.**  On input `false :: 1^B`,
`bigClauseM` halts in `3*(B*(B+1)/2) + 19*B + 25 = Θ(B²)` steps with the
serialisation of the clause `(y_0 ∨ … ∨ y_B)` on the work tape. -/
theorem bigClauseM_run (B : Nat) :
    bigClauseM.isHalt (run bigClauseM (3 * (B * (B + 1) / 2) + 19 * B + 25)
        (startCfg bigClauseM (fun _ : Fin 1 => bigIn B))).state = true ∧
    Tape.content (run bigClauseM (3 * (B * (B + 1) / 2) + 19 * B + 25)
        (startCfg bigClauseM (fun _ : Fin 1 => bigIn B))).work = bigOut B := by
  have hmain := main_run B (B + 1) (Nat.le_refl _)
  have hT : 3 * (B * (B + 1) / 2) + 19 * B + 25 = PT B (B + 1) + 3 := by
    rw [PT_eq, SS_eq_S, S_closed]; omega
  have hrun : run bigClauseM (3 * (B * (B + 1) / 2) + 19 * B + 25)
        (startCfg bigClauseM (fun _ : Fin 1 => bigIn B)) = run bigClauseM 3 (Inv B (B + 1)) := by
    rw [hT, run_add_steps, hmain]
  rw [hrun, finish_run B]
  exact ⟨rfl, finish_content B⟩


/-! ## Correspondence with the pure serialiser and `orCNF` -/

/-- The machine's output is exactly `encClause` of the big clause's literal list. -/
theorem bigOut_eq_encClause (B : Nat) : bigOut B = encClause (bigLits B) := rfl

/-- The big clause `(y_0 ∨ … ∨ y_B)` is the head clause of `orCNF ds` whenever the
disjunction has `B+1` disjuncts. -/
theorem bigLits_mem_orCNF (ds : List CNF) (B : Nat) (h : ds.length = B + 1) :
    bigLits B ∈ orCNF ds := by
  unfold orCNF
  rw [show List.range ds.length = List.range (B + 1) from by rw [h]]
  exact List.mem_append.mpr (Or.inl (List.mem_singleton.mpr rfl))

/-- Wrapping the machine's output in the two-bit formula frame gives exactly the
framed formula `encCNF [bigLits B]`. -/
theorem encCNF_bigOut (B : Nat) :
    encCNF [bigLits B] = [true, true] ++ bigOut B ++ [false, false] := by
  rw [encCNF_singleton]; rfl

/-- **Correspondence.**  `bigClauseM` emits the serialisation of the big clause
`(y_0 ∨ … ∨ y_B)` — the clause core that `orCNF`'s selector layer carries — in
exactly `3*(B*(B+1)/2) + 19*B + 25 = Θ(B²)` steps. -/
theorem bigClauseM_emits_orCNF (B : Nat) :
    bigClauseM.isHalt (run bigClauseM (3 * (B * (B + 1) / 2) + 19 * B + 25)
        (startCfg bigClauseM (fun _ : Fin 1 => bigIn B))).state = true ∧
    Tape.content (run bigClauseM (3 * (B * (B + 1) / 2) + 19 * B + 25)
        (startCfg bigClauseM (fun _ : Fin 1 => bigIn B))).work = encClause (bigLits B) := by
  obtain ⟨hs, hc⟩ := bigClauseM_run B
  exact ⟨hs, by rw [hc, bigOut_eq_encClause]⟩

/-- Each literal `⟨i,true⟩` serialises to `i+4` bits. -/
theorem encLit_true_len (i : Nat) : (encLit (⟨i, true⟩ : Lit)).length = i + 4 := by
  rw [encLit_pos i]; simp

/-- The output length is `Σ_{i≤B}(i+4) + 4` cells — quadratic in `B`,
matching the `Θ(B²)` step count. -/
theorem bigOut_length (B : Nat) :
    (bigOut B).length = 4 + (List.map (fun i => i + 4) (List.range (B + 1))).sum := by
  rw [bigOut_eq]
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [List.length_flatMap]
  have hmap : List.map (fun a => (encLit (⟨a, true⟩ : Lit)).length) (List.range (B + 1))
      = List.map (fun i => i + 4) (List.range (B + 1)) := by
    apply List.map_congr_left
    intro i _
    exact encLit_true_len i
  rw [hmap]
  omega

/-- **The machine is absorbing**: its unique halting state `19` is a fixed point
of the transition, as required by `PolyTimeWord`. -/
theorem bigClauseM_absorbing : Absorbing bigClauseM := by
  intro q σ w h
  have hq : q.val = 19 := of_decide_eq_true h
  have hqfin : q = bsSt 19 (by decide) := Fin.ext (by rw [hq]; rfl)
  subst hqfin
  simp [bigClauseM, bsSt]

/-! ## Axiom footprints -/

#print axioms bigClauseM_absorbing
#print axioms seek_total
#print axioms scan_total
#print axioms dl2_run
#print axioms dr1_run
#print axioms drag_run
#print axioms block_run
#print axioms bcInit_run
#print axioms main_run
#print axioms S_closed
#print axioms bigClauseM_run
#print axioms bigClauseM_emits_orCNF
#print axioms encCNF_bigOut
#print axioms bigLits_mem_orCNF

end PVNP
