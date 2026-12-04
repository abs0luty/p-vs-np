/-
Realising the frames/depth algorithm `St`/`step` on the work tape.

`PVNP/GateG1Machine.lean` proves that the pure algorithm `step` (the arity-frame
plus depth-budget algorithm) decides `G1`, and `g1HdrM` consumes the unary
header.  This file supplies the second phase: a `Machine 2`, `g1ParseM`, whose
work tape carries the arity stack and the depth budget, together with the exact
step-level simulation of `step`.

Tape encoding
-------------
The work tape is a zipper.  We keep it in a *canonical rest shape*

    work = { left := framesFlat frames
             cell := (budget (2 * (L - frames.length))).headD false
             right := (budget (2 * (L - frames.length))).tail }

where

* `framesFlat frames` is the arity stack, head-adjacent cell first: one
  two-cell frame `f :: true` per open gate (`f` is the frame's `needSecond`
  bit, `true` is the frame marker), top frame first.  An empty stack has
  `framesFlat [] = []`, so the stack is empty exactly when `work.left = []`
  and a *peek* of the stack reads `false` (the blank past the end);
* `budget n = List.replicate n true ++ [false]` is the depth budget, a unary run
  of `true` cells followed by a single `false` sentinel.  The cell/right pair
  `budget n` is counted as `n = 2 * (L - depth)` cells of budget.

Macros
------
Every transition of `step` is realised by a fixed number of `stepCfg`s:

* reading a leaf (`false`): one step to the leaf scanner, then scanning the
  permissive unary index to its end (`(takeUnary r).1 + 1` steps), ending in the
  `compl` phase;
* entering a gate: the two reads plus two `moveR`s that consume two budget
  cells and push the frame; the second budget cell reading `false` is a reject;
* the `compl` phase: two `moveL`s peek the top frame (second cell is the frame
  marker, which separates "stack empty" from "top frame `false`"), two `moveR`s
  restore the rest shape, and then either flip the top bit (two steps) or pop
  the frame (two steps, rewriting the two cells `true` so no junk enters the
  budget run).

The macro statements are exact configuration-to-configuration equalities with
explicit step counts (`g1Leaf_run`, `g1Parse_true_false`, ...), and the
simulation theorem `g1ParseM_simulates` follows by strong recursion on the
explicit fuel

    fuel (.parse bs frames) = bs.length * (L + 2) + frames.length
    fuel (.compl frames rr) = rr.length * (L + 2) + frames.length + 1,

which strictly decreases along every transition of `step`.

No `sorry`, no `axiom`, no `native_decide`.
-/
import PVNP.GateG1Machine
import PVNP.GateRewind
import PVNP.CleanRun

namespace PVNP

open Tseitin

/-- Extensionality for configurations (the `structure` command does not register
one in this toolchain). -/
@[ext] theorem Config.ext {k : Nat} {M : Machine k} {a b : Config k M}
    (h1 : a.state = b.state) (h2 : a.inputs = b.inputs) (h3 : a.work = b.work) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

/-! ## Control states -/

abbrev sP0    : Fin 20 := 0   -- parse: read next token bit
abbrev sP2    : Fin 20 := 1   -- parse: read the second bit
abbrev sP3    : Fin 20 := 2   -- parse: read the third bit
abbrev sLeaf  : Fin 20 := 3   -- scan the unary index of a leaf
abbrev sChkF  : Fin 20 := 4   -- check the budget before pushing `false`
abbrev sPushF : Fin 20 := 5   -- second push cell of the `false` frame
abbrev sChkT  : Fin 20 := 6   -- check the budget before pushing `true`
abbrev sPushT : Fin 20 := 7   -- second push cell of the `true` frame
abbrev sC0    : Fin 20 := 8   -- compl: inspect the top frame
abbrev sC1    : Fin 20 := 9   -- compl: top frame bit read
abbrev sC2t   : Fin 20 := 10  -- compl: marker read (top bit `true`)
abbrev sC2f   : Fin 20 := 11  -- compl: marker read (top bit `false`)
abbrev sResT  : Fin 20 := 12  -- restore the head (top bit `true`)
abbrev sResF  : Fin 20 := 13  -- restore the head (top bit `false`)
abbrev sAcc   : Fin 20 := 14  -- halt, accept
abbrev sRej   : Fin 20 := 15  -- halt, reject
abbrev sFlipA : Fin 20 := 16  -- flip the top frame bit (move left)
abbrev sFlipB : Fin 20 := 17  -- flip the top frame bit (write and restore)
abbrev sPopA  : Fin 20 := 18  -- pop the frame (move left)
abbrev sPopB  : Fin 20 := 19  -- pop the frame (write and restore)

/-! ## The machine -/

/-- Transition of `g1ParseM`.  Every write echoes the current work cell except at
the pushing / flipping / popping micro-states, where it is specified. -/
def g1ParseStep (q : Fin 20) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 20 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 =>
      match σ 1 with
      | none       => (sRej, w, Dir.N, fun _ => Dir.N)
      | some false => (sLeaf, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N)
      | some true  => (sP2, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N)
  | 1 =>
      match σ 1 with
      | none       => (sRej, w, Dir.N, fun _ => Dir.N)
      | some false => (sChkF, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N)
      | some true  => (sP3, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N)
  | 2 =>
      match σ 1 with
      | none   => (sRej, w, Dir.N, fun _ => Dir.N)
      | some _ => (sChkT, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N)
  | 3 =>
      match σ 1 with
      | some true  => (sLeaf, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N)
      | some false => (sC0, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N)
      | none       => (sC0, w, Dir.N, fun _ => Dir.N)
  | 4 => if w then (sPushF, true, Dir.R, fun _ => Dir.N) else (sRej, w, Dir.N, fun _ => Dir.N)
  | 5 => (sP0, false, Dir.R, fun _ => Dir.N)
  | 6 => if w then (sPushT, true, Dir.R, fun _ => Dir.N) else (sRej, w, Dir.N, fun _ => Dir.N)
  | 7 => (sP0, true, Dir.R, fun _ => Dir.N)
  | 8 => (sC1, w, Dir.L, fun _ => Dir.N)
  | 9 => (if w then sC2t else sC2f, w, Dir.L, fun _ => Dir.N)
  | 10 => if w then (sResT, w, Dir.R, fun _ => Dir.N) else (sAcc, w, Dir.N, fun _ => Dir.N)
  | 11 => if w then (sResF, w, Dir.R, fun _ => Dir.N) else (sAcc, w, Dir.N, fun _ => Dir.N)
  | 12 => (sFlipA, w, Dir.R, fun _ => Dir.N)
  | 13 => (sPopA, w, Dir.R, fun _ => Dir.N)
  | 14 => (sAcc, w, Dir.N, fun _ => Dir.N)
  | 15 => (sRej, w, Dir.N, fun _ => Dir.N)
  | 16 => (sFlipB, w, Dir.L, fun _ => Dir.N)
  | 17 => (sP0, false, Dir.R, fun _ => Dir.N)
  | 18 => (sPopB, w, Dir.L, fun _ => Dir.N)
  | 19 => (sC0, true, Dir.L, fun _ => Dir.N)
  | _  => (sRej, w, Dir.N, fun _ => Dir.N)

/-- The parse-phase machine.  Tape `0` is never read or moved. -/
abbrev g1ParseM : Machine 2 where
  Q      := 20
  start  := sP0
  isHalt q := decide (q.val = 14 ∨ q.val = 15)
  accept q := decide (q.val = 14)
  step q σ w := g1ParseStep q σ w

theorem g1ParseM_isHalt_acc : g1ParseM.isHalt sAcc = true := rfl
theorem g1ParseM_isHalt_rej : g1ParseM.isHalt sRej = true := rfl
theorem g1ParseM_accept_acc : g1ParseM.accept sAcc = true := rfl
theorem g1ParseM_accept_rej : g1ParseM.accept sRej = false := rfl

theorem g1ParseM_dir0 (q : Fin 20) (σ : Fin 2 → Option Bool) (w : Bool) :
    (g1ParseM.step q σ w).2.2.2 0 = Dir.N := by
  show (g1ParseStep q σ w).2.2.2 0 = Dir.N
  unfold g1ParseStep
  split <;> (try split) <;> (try split) <;> try rfl <;>
    simp only [if_neg (by decide : ¬ ((0 : Fin 2) = 1))] <;> rfl

theorem g1ParseM_absorbing : Absorbing g1ParseM := by
  intro q σ w hq
  have hq' : q.val = 14 ∨ q.val = 15 := by
    have := hq; simp only [g1ParseM, decide_eq_true_eq] at this; exact this
  show (g1ParseStep q σ w).1 = q
  rcases hq' with h | h
  · have hq14 : q = sAcc := Fin.ext (by rw [h]; rfl)
    rw [hq14]; rfl
  · have hq15 : q = sRej := Fin.ext (by rw [h]; rfl)
    rw [hq15]; rfl

/-! ## Work-tape encoding -/

/-- Flattening of the frame stack, head-adjacent cell first: one two-cell frame
`f :: true` per open gate, top frame first. -/
def framesFlat : List Bool → List Bool
  | []      => []
  | f :: fs => f :: true :: framesFlat fs

/-- The budget block: `n` `true`s and a single `false` sentinel. -/
def budget (n : Nat) : List Bool := List.replicate n true ++ [false]

/-- A work tape with the given cells strictly left of the head and the given
budget block starting at the head. -/
def g1mkWork (S B : List Bool) : Tape := { left := S, cell := B.headD false, right := B.tail }

/-- The canonical work tape with `frames` open gates and depth budget `L`. -/
def restWork (L : Nat) (frames : List Bool) : Tape :=
  g1mkWork (framesFlat frames) (budget (2 * (L - frames.length)))

theorem framesFlat_cons (f : Bool) (fs : List Bool) :
    framesFlat (f :: fs) = f :: true :: framesFlat fs := rfl

theorem budget_headD (n : Nat) : (budget n).headD false = decide (0 < n) := by
  cases n <;> rfl

theorem budget_tail_succ (n : Nat) : (budget (n + 1)).tail = budget n := by
  cases n <;> rfl

theorem budget_length (n : Nat) : (budget n).length = n + 1 := by
  unfold budget
  simp

/-- `budget n` is nonempty (it always ends in the sentinel). -/
theorem budget_ne_nil (n : Nat) : budget n ≠ [] := by
  unfold budget; simp

theorem budget_headD_cons (n : Nat) :
    (budget n).headD false :: (budget n).tail = budget n := by
  cases n <;> rfl

theorem budget_two (n : Nat) : budget (n + 2) = true :: true :: budget n := by
  unfold budget
  rw [show n + 2 = (n + 1) + 1 from rfl, List.replicate_succ, List.replicate_succ]
  rfl

/-- Budget of `n - 2` is the tail-tail of the budget of `n` (for `n ≥ 2`). -/
theorem budget_drop_two (n : Nat) (h : 2 ≤ n) : (budget n).tail.tail = budget (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [budget_two k]
  rfl

/-- Head/tail decomposition of a nonempty list. -/
theorem headD_cons_tail {l : List Bool} (h : l ≠ []) : l.head?.getD false :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as => rfl

theorem Tape.move_N (t : Tape) : Tape.move t Dir.N = t := rfl
theorem Tape.write_cell (t : Tape) : Tape.write t t.cell = t := by cases t; rfl

theorem Tape.move_write_R (t : Tape) (b : Bool) :
    Tape.move (Tape.write t b) Dir.R
      = { left := b :: t.left, cell := t.right.headD false, right := t.right.tail } := rfl

theorem Tape.move_write_L (t : Tape) (b : Bool) :
    Tape.move (Tape.write t b) Dir.L
      = { left := t.left.tail, cell := t.left.headD false, right := b :: t.right } := rfl

theorem Tape.move_write_N (t : Tape) (b : Bool) :
    Tape.move (Tape.write t b) Dir.N = { t with cell := b } := rfl

theorem InTape.move_R (t : InTape) : t.move Dir.R = ⟨t.data, t.pos + 1⟩ := by cases t; rfl
theorem InTape.move_L (t : InTape) : t.move Dir.L = ⟨t.data, t.pos - 1⟩ := by cases t; rfl
theorem InTape.move_Nt (t : InTape) : t.move Dir.N = t := by cases t; rfl

/-- Depth budget in terms of `frames.length`. -/
theorem restWork_cons (L : Nat) (f : Bool) (fs : List Bool) (h : fs.length < L) :
    restWork L (f :: fs)
      = g1mkWork (f :: true :: framesFlat fs) (budget (2 * (L - fs.length) - 2)) := by
  unfold restWork g1mkWork
  have hlen : (f :: fs).length = fs.length + 1 := rfl
  rw [hlen]
  rw [show 2 * (L - (fs.length + 1)) = 2 * (L - fs.length) - 2 from by omega]
  rfl

/-- Restoring a popped frame: the budget grows by two. -/
theorem restWork_pop (L : Nat) (fs : List Bool) (n : Nat)
    (hn : 2 * (L - fs.length) = n + 2) :
    restWork L fs = g1mkWork (framesFlat fs) (true :: true :: budget n) := by
  unfold restWork
  rw [hn, budget_two]

/-- One push: consume two budget cells, prepend the frame `f :: true`. -/
theorem push_work (L : Nat) (f : Bool) (fs : List Bool) (h : fs.length < L) :
    Tape.move (Tape.write (Tape.move (Tape.write (restWork L fs) true) Dir.R) f) Dir.R
      = restWork L (f :: fs) := by
  rw [restWork_cons L f fs h]
  change Tape.move (Tape.write (Tape.move
      (Tape.write (g1mkWork (framesFlat fs) (budget (2 * (L - fs.length)))) true) Dir.R) f) Dir.R
    = g1mkWork (f :: true :: framesFlat fs) (budget (2 * (L - fs.length) - 2))
  have hN : 2 ≤ 2 * (L - fs.length) := by omega
  have hgen : ∀ (S B : List Bool) (f : Bool),
      Tape.move (Tape.write (Tape.move (Tape.write (g1mkWork S B) true) Dir.R) f) Dir.R
        = g1mkWork (f :: true :: S) B.tail.tail := by
    intro S B f
    simp [g1mkWork, Tape.move_write_R]
  rw [hgen, budget_drop_two _ hN]

/-- One pop: rewrite the two popped frame cells to `true`, restoring the budget. -/
theorem pop_work (L : Nat) (fs : List Bool) (h : fs.length < L) :
    Tape.move (Tape.write (Tape.move (Tape.write (restWork L (false :: fs))
        (restWork L (false :: fs)).cell) Dir.L) true) Dir.L
      = restWork L fs := by
  rw [restWork_cons L false fs h]
  change Tape.move (Tape.write (Tape.move
      (Tape.write (g1mkWork (false :: true :: framesFlat fs) (budget (2 * (L - fs.length) - 2)))
        (g1mkWork (false :: true :: framesFlat fs) (budget (2 * (L - fs.length) - 2))).cell) Dir.L) true) Dir.L
    = restWork L fs
  have hgen : ∀ (S' B : List Bool), B ≠ [] →
      Tape.move (Tape.write (Tape.move (Tape.write (g1mkWork (false :: true :: S') B)
        (g1mkWork (false :: true :: S') B).cell) Dir.L) true) Dir.L
        = g1mkWork S' (true :: true :: B) := by
    intro S' B hB
    simp [g1mkWork, Tape.move_write_L, headD_cons_tail hB]
  rw [hgen _ _ (budget_ne_nil _)]
  rw [restWork_pop L fs (2 * (L - fs.length) - 2) (by omega)]

/-- One flip of the top frame bit `true → false`, the budget untouched. -/
theorem flip_work (L : Nat) (fs : List Bool) (h : fs.length < L) :
    Tape.move (Tape.write (Tape.move (Tape.write (restWork L (true :: fs))
        (restWork L (true :: fs)).cell) Dir.L) false) Dir.R
      = restWork L (false :: fs) := by
  rw [restWork_cons L true fs h]
  change Tape.move (Tape.write (Tape.move
      (Tape.write (g1mkWork (true :: true :: framesFlat fs) (budget (2 * (L - fs.length) - 2)))
        (g1mkWork (true :: true :: framesFlat fs) (budget (2 * (L - fs.length) - 2))).cell) Dir.L) false) Dir.R
    = restWork L (false :: fs)
  have hgen : ∀ (S' B : List Bool), B ≠ [] →
      Tape.move (Tape.write (Tape.move (Tape.write (g1mkWork (true :: true :: S') B)
        (g1mkWork (true :: true :: S') B).cell) Dir.L) false) Dir.R
        = g1mkWork (false :: true :: S') B := by
    intro S' B hB
    simp [g1mkWork, Tape.move_write_L, Tape.move_write_R, headD_cons_tail hB]
  rw [hgen _ _ (budget_ne_nil _)]
  rw [restWork_cons L false fs h]

/-- The budget head is `true` exactly when the depth is still below `L`. -/
theorem budget_headD_L (L : Nat) (h : Nat) :
    (budget (2 * (L - h))).headD false = decide (h < L) := by
  rw [budget_headD]
  by_cases hL : h < L
  · have : 0 < 2 * (L - h) := by omega
    simp [hL, this]
  · have : 2 * (L - h) = 0 := by omega
    simp [hL, this]

/-! ## Generic step helpers -/

theorem stepCfg_of (c : Config 2 g1ParseM) (q' : Fin 20) (b' : Bool) (d : Dir)
    (dirs : Fin 2 → Dir)
    (h : g1ParseM.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell
          = (q', b', d, dirs)) :
    stepCfg g1ParseM c
      = { state := q', inputs := fun i => InTape.move (c.inputs i) (dirs i),
          work := Tape.move (Tape.write c.work b') d } := by
  unfold stepCfg
  rw [h]

/-! ## Input remainder (`drop`) helpers -/

theorem drop_succ_of {w : BinStr} {p : Nat} {b : Bool} {r : BinStr}
    (h : w.drop p = b :: r) : w.drop (p + 1) = r := by
  have hd : List.drop 1 (w.drop p) = w.drop (p + 1) := List.drop_drop (i := 1) (j := p) (l := w)
  rw [← hd, h]
  rfl

theorem drop_head_of {w : BinStr} {p : Nat} {b : Bool} {r : BinStr}
    (h : w.drop p = b :: r) : w[p]? = some b := by
  have hh := List.getElem?_drop (xs := w) (i := p) (j := 0)
  simp only [Nat.add_zero] at hh
  rw [← hh, h]
  rfl

theorem read_of_drop (c : Config 2 g1ParseM) (w : BinStr) (p : Nat)
    (hin : c.inputs 1 = ⟨w, p⟩) {b : Bool} {r : BinStr} (h : w.drop p = b :: r) :
    InTape.read (c.inputs 1) = some b := by
  rw [hin]
  exact drop_head_of h

theorem read_none_of_drop (c : Config 2 g1ParseM) (w : BinStr) (p : Nat)
    (hin : c.inputs 1 = ⟨w, p⟩) (h : w.drop p = []) :
    InTape.read (c.inputs 1) = none := by
  rw [hin]
  show w[p]? = none
  rw [List.getElem?_eq_none_iff]
  exact List.drop_eq_nil_iff.mp h

/-! ## Encodings of the pure state -/

/-- `PInv` encodes the pure state `.parse bs frames` at an input position `p`. -/
structure PInv (L : Nat) (w : BinStr) (p : Nat) (bs : BinStr) (frames : List Bool)
    (c : Config 2 g1ParseM) : Prop where
  hstate : c.state = sP0
  hin1   : c.inputs 1 = ⟨w, p⟩
  hdrop  : w.drop p = bs
  hwork  : c.work = restWork L frames
  hbound : frames.length ≤ L

/-- `CInv` encodes the pure state `.compl frames rr` at an input position `p`. -/
structure CInv (L : Nat) (w : BinStr) (p : Nat) (rr : BinStr) (frames : List Bool)
    (c : Config 2 g1ParseM) : Prop where
  hstate : c.state = sC0
  hin1   : c.inputs 1 = ⟨w, p⟩
  hdrop  : w.drop p = rr
  hwork  : c.work = restWork L frames
  hbound : frames.length ≤ L

/-- The simulation invariant, by pure state. -/
def G1Enc (L : Nat) (w : BinStr) (p : Nat) (s : St) (c : Config 2 g1ParseM) : Prop :=
  match s with
  | .parse bs frames => PInv L w p bs frames c
  | .compl frames rr => CInv L w p rr frames c

/-- Overwrite input tape `1` of an input vector. -/
def upd1 {α : Type} (f : Fin 2 → α) (v : α) : Fin 2 → α := fun i => if i = 1 then v else f i

theorem upd1_1 {α : Type} (f : Fin 2 → α) (v : α) : upd1 f v 1 = v := by
  show (if (1 : Fin 2) = 1 then v else f 1) = v
  rw [if_pos rfl]

theorem upd1_0 {α : Type} (f : Fin 2 → α) (v : α) : upd1 f v 0 = f 0 := by
  show (if (0 : Fin 2) = 1 then v else f 0) = f 0
  rw [if_neg fin2_zero_ne_one]

/-! ## Transition value lemmas -/

theorem g1ParseStep_P0_none (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = none) :
    g1ParseStep sP0 σ w = (sRej, w, Dir.N, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (0 : Fin 20).val = 0 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_P0_false (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = some false) :
    g1ParseStep sP0 σ w = (sLeaf, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N) := by
  unfold g1ParseStep
  rw [show (0 : Fin 20).val = 0 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_P0_true (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = some true) :
    g1ParseStep sP0 σ w = (sP2, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N) := by
  unfold g1ParseStep
  rw [show (0 : Fin 20).val = 0 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_P2_none (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = none) :
    g1ParseStep sP2 σ w = (sRej, w, Dir.N, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (1 : Fin 20).val = 1 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_P2_false (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = some false) :
    g1ParseStep sP2 σ w = (sChkF, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N) := by
  unfold g1ParseStep
  rw [show (1 : Fin 20).val = 1 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_P2_true (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = some true) :
    g1ParseStep sP2 σ w = (sP3, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N) := by
  unfold g1ParseStep
  rw [show (1 : Fin 20).val = 1 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_P3_none (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = none) :
    g1ParseStep sP3 σ w = (sRej, w, Dir.N, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (2 : Fin 20).val = 2 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_P3_some (σ : Fin 2 → Option Bool) (w : Bool) (b : Bool) (h : σ 1 = some b) :
    g1ParseStep sP3 σ w = (sChkT, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N) := by
  unfold g1ParseStep
  rw [show (2 : Fin 20).val = 2 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_Leaf_true (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = some true) :
    g1ParseStep sLeaf σ w = (sLeaf, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N) := by
  unfold g1ParseStep
  rw [show (3 : Fin 20).val = 3 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_Leaf_false (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = some false) :
    g1ParseStep sLeaf σ w = (sC0, w, Dir.N, fun i => if i = 1 then Dir.R else Dir.N) := by
  unfold g1ParseStep
  rw [show (3 : Fin 20).val = 3 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_Leaf_none (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = none) :
    g1ParseStep sLeaf σ w = (sC0, w, Dir.N, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (3 : Fin 20).val = 3 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_ChkF_true (σ : Fin 2 → Option Bool) (w : Bool) (h : w = true) :
    g1ParseStep sChkF σ w = (sPushF, true, Dir.R, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (4 : Fin 20).val = 4 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_ChkF_false (σ : Fin 2 → Option Bool) (w : Bool) (h : w = false) :
    g1ParseStep sChkF σ w = (sRej, w, Dir.N, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (4 : Fin 20).val = 4 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_PushF (σ : Fin 2 → Option Bool) (w : Bool) :
    g1ParseStep sPushF σ w = (sP0, false, Dir.R, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (5 : Fin 20).val = 5 from rfl]
  rfl

theorem g1ParseStep_ChkT_true (σ : Fin 2 → Option Bool) (w : Bool) (h : w = true) :
    g1ParseStep sChkT σ w = (sPushT, true, Dir.R, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (6 : Fin 20).val = 6 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_ChkT_false (σ : Fin 2 → Option Bool) (w : Bool) (h : w = false) :
    g1ParseStep sChkT σ w = (sRej, w, Dir.N, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (6 : Fin 20).val = 6 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_PushT (σ : Fin 2 → Option Bool) (w : Bool) :
    g1ParseStep sPushT σ w = (sP0, true, Dir.R, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (7 : Fin 20).val = 7 from rfl]
  rfl

theorem g1ParseStep_C0 (σ : Fin 2 → Option Bool) (w : Bool) :
    g1ParseStep sC0 σ w = (sC1, w, Dir.L, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (8 : Fin 20).val = 8 from rfl]
  rfl

theorem g1ParseStep_C1_true (σ : Fin 2 → Option Bool) (w : Bool) (h : w = true) :
    g1ParseStep sC1 σ w = (sC2t, w, Dir.L, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (9 : Fin 20).val = 9 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_C1_false (σ : Fin 2 → Option Bool) (w : Bool) (h : w = false) :
    g1ParseStep sC1 σ w = (sC2f, w, Dir.L, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (9 : Fin 20).val = 9 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_C2t_true (σ : Fin 2 → Option Bool) (w : Bool) (h : w = true) :
    g1ParseStep sC2t σ w = (sResT, w, Dir.R, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (10 : Fin 20).val = 10 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_C2t_false (σ : Fin 2 → Option Bool) (w : Bool) (h : w = false) :
    g1ParseStep sC2t σ w = (sAcc, w, Dir.N, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (10 : Fin 20).val = 10 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_C2f_true (σ : Fin 2 → Option Bool) (w : Bool) (h : w = true) :
    g1ParseStep sC2f σ w = (sResF, w, Dir.R, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (11 : Fin 20).val = 11 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_C2f_false (σ : Fin 2 → Option Bool) (w : Bool) (h : w = false) :
    g1ParseStep sC2f σ w = (sAcc, w, Dir.N, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (11 : Fin 20).val = 11 from rfl]
  rw [h]
  rfl

theorem g1ParseStep_ResT (σ : Fin 2 → Option Bool) (w : Bool) :
    g1ParseStep sResT σ w = (sFlipA, w, Dir.R, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (12 : Fin 20).val = 12 from rfl]
  rfl

theorem g1ParseStep_ResF (σ : Fin 2 → Option Bool) (w : Bool) :
    g1ParseStep sResF σ w = (sPopA, w, Dir.R, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (13 : Fin 20).val = 13 from rfl]
  rfl

theorem g1ParseStep_FlipA (σ : Fin 2 → Option Bool) (w : Bool) :
    g1ParseStep sFlipA σ w = (sFlipB, w, Dir.L, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (16 : Fin 20).val = 16 from rfl]
  rfl

theorem g1ParseStep_FlipB (σ : Fin 2 → Option Bool) (w : Bool) :
    g1ParseStep sFlipB σ w = (sP0, false, Dir.R, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (17 : Fin 20).val = 17 from rfl]
  rfl

theorem g1ParseStep_PopA (σ : Fin 2 → Option Bool) (w : Bool) :
    g1ParseStep sPopA σ w = (sPopB, w, Dir.L, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (18 : Fin 20).val = 18 from rfl]
  rfl

theorem g1ParseStep_PopB (σ : Fin 2 → Option Bool) (w : Bool) :
    g1ParseStep sPopB σ w = (sC0, true, Dir.L, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (19 : Fin 20).val = 19 from rfl]
  rfl

theorem g1ParseStep_Acc (σ : Fin 2 → Option Bool) (w : Bool) :
    g1ParseStep sAcc σ w = (sAcc, w, Dir.N, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (14 : Fin 20).val = 14 from rfl]
  rfl

theorem g1ParseStep_Rej (σ : Fin 2 → Option Bool) (w : Bool) :
    g1ParseStep sRej σ w = (sRej, w, Dir.N, fun _ => Dir.N) := by
  unfold g1ParseStep
  rw [show (15 : Fin 20).val = 15 from rfl]
  rfl

/-! ## One-step configuration lemmas -/

theorem stepCfg_echoN (c : Config 2 g1ParseM) (q' : Fin 20)
    (h : g1ParseM.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell
          = (q', c.work.cell, Dir.N, fun _ => Dir.N)) :
    stepCfg g1ParseM c = { state := q', inputs := c.inputs, work := c.work } := by
  rw [stepCfg_of c q' c.work.cell Dir.N (fun _ => Dir.N) h]
  ext <;> simp [Tape.write_cell, Tape.move_N, InTape.move_Nt]

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h | h
  · left; exact Fin.ext h
  · right; exact Fin.ext (by omega)

theorem update_R (c : Config 2 g1ParseM) (w : BinStr) (q : Nat)
    (hin : c.inputs 1 = ⟨w, q⟩) (i : Fin 2) :
    (c.inputs i).move (if i = 1 then Dir.R else Dir.N) = upd1 c.inputs ⟨w, q + 1⟩ i := by
  rcases fin2_cases i with rfl | rfl <;> simp [upd1, fin2_zero_ne_one, hin, InTape.move_R, InTape.move_Nt]

theorem stepCfg_echoR (c : Config 2 g1ParseM) (q' : Fin 20) (w : BinStr) (q : Nat)
    (hin : c.inputs 1 = ⟨w, q⟩)
    (h : g1ParseM.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell
          = (q', c.work.cell, Dir.N, fun i => if i = 1 then Dir.R else Dir.N)) :
    stepCfg g1ParseM c = { state := q', inputs := upd1 c.inputs ⟨w, q + 1⟩, work := c.work } := by
  rw [stepCfg_of c q' c.work.cell Dir.N (fun i => if i = 1 then Dir.R else Dir.N) h]
  ext
  · rfl
  · exact update_R c w q hin _
  · simp [Tape.write_cell, Tape.move_N]

theorem stepCfg_echoL (c : Config 2 g1ParseM) (q' : Fin 20)
    (h : g1ParseM.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell
          = (q', c.work.cell, Dir.L, fun _ => Dir.N)) :
    stepCfg g1ParseM c = { state := q', inputs := c.inputs, work := Tape.move c.work Dir.L } := by
  rw [stepCfg_of c q' c.work.cell Dir.L (fun _ => Dir.N) h]
  ext <;> simp [Tape.write_cell, Tape.move_N, InTape.move_Nt]

theorem stepCfg_echoRw (c : Config 2 g1ParseM) (q' : Fin 20)
    (h : g1ParseM.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell
          = (q', c.work.cell, Dir.R, fun _ => Dir.N)) :
    stepCfg g1ParseM c = { state := q', inputs := c.inputs, work := Tape.move c.work Dir.R } := by
  rw [stepCfg_of c q' c.work.cell Dir.R (fun _ => Dir.N) h]
  ext <;> simp [Tape.write_cell, Tape.move_N, InTape.move_Nt]

theorem stepCfg_writeR (c : Config 2 g1ParseM) (q' : Fin 20) (b : Bool)
    (h : g1ParseM.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell
          = (q', b, Dir.R, fun _ => Dir.N)) :
    stepCfg g1ParseM c = { state := q', inputs := c.inputs, work := Tape.move (Tape.write c.work b) Dir.R } := by
  rw [stepCfg_of c q' b Dir.R (fun _ => Dir.N) h]
  ext <;> simp [Tape.write_cell, Tape.move_N, InTape.move_Nt]

theorem stepCfg_writeL (c : Config 2 g1ParseM) (q' : Fin 20) (b : Bool)
    (h : g1ParseM.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell
          = (q', b, Dir.L, fun _ => Dir.N)) :
    stepCfg g1ParseM c = { state := q', inputs := c.inputs, work := Tape.move (Tape.write c.work b) Dir.L } := by
  rw [stepCfg_of c q' b Dir.L (fun _ => Dir.N) h]
  ext <;> simp [Tape.write_cell, Tape.move_N, InTape.move_Nt]

/-! #### P-phase one-step lemmas -/

theorem stepCfg_P0_none (c : Config 2 g1ParseM) (hs : c.state = sP0)
    (hr : InTape.read (c.inputs 1) = none) :
    stepCfg g1ParseM c = { state := sRej, inputs := c.inputs, work := c.work } := by
  apply stepCfg_echoN
  rw [hs]; exact g1ParseStep_P0_none (fun i => InTape.read (c.inputs i)) c.work.cell hr

theorem stepCfg_P0_false (c : Config 2 g1ParseM) (hs : c.state = sP0) (w : BinStr) (q : Nat)
    (hin : c.inputs 1 = ⟨w, q⟩) (hr : InTape.read (c.inputs 1) = some false) :
    stepCfg g1ParseM c = { state := sLeaf, inputs := upd1 c.inputs ⟨w, q + 1⟩, work := c.work } := by
  apply stepCfg_echoR c sLeaf w q hin
  rw [hs]; exact g1ParseStep_P0_false (fun i => InTape.read (c.inputs i)) c.work.cell hr

theorem stepCfg_P0_true (c : Config 2 g1ParseM) (hs : c.state = sP0) (w : BinStr) (q : Nat)
    (hin : c.inputs 1 = ⟨w, q⟩) (hr : InTape.read (c.inputs 1) = some true) :
    stepCfg g1ParseM c = { state := sP2, inputs := upd1 c.inputs ⟨w, q + 1⟩, work := c.work } := by
  apply stepCfg_echoR c sP2 w q hin
  rw [hs]; exact g1ParseStep_P0_true (fun i => InTape.read (c.inputs i)) c.work.cell hr

theorem stepCfg_P2_none (c : Config 2 g1ParseM) (hs : c.state = sP2)
    (hr : InTape.read (c.inputs 1) = none) :
    stepCfg g1ParseM c = { state := sRej, inputs := c.inputs, work := c.work } := by
  apply stepCfg_echoN
  rw [hs]; exact g1ParseStep_P2_none (fun i => InTape.read (c.inputs i)) c.work.cell hr

theorem stepCfg_P2_false (c : Config 2 g1ParseM) (hs : c.state = sP2) (w : BinStr) (q : Nat)
    (hin : c.inputs 1 = ⟨w, q⟩) (hr : InTape.read (c.inputs 1) = some false) :
    stepCfg g1ParseM c = { state := sChkF, inputs := upd1 c.inputs ⟨w, q + 1⟩, work := c.work } := by
  apply stepCfg_echoR c sChkF w q hin
  rw [hs]; exact g1ParseStep_P2_false (fun i => InTape.read (c.inputs i)) c.work.cell hr

theorem stepCfg_P2_true (c : Config 2 g1ParseM) (hs : c.state = sP2) (w : BinStr) (q : Nat)
    (hin : c.inputs 1 = ⟨w, q⟩) (hr : InTape.read (c.inputs 1) = some true) :
    stepCfg g1ParseM c = { state := sP3, inputs := upd1 c.inputs ⟨w, q + 1⟩, work := c.work } := by
  apply stepCfg_echoR c sP3 w q hin
  rw [hs]; exact g1ParseStep_P2_true (fun i => InTape.read (c.inputs i)) c.work.cell hr

theorem stepCfg_P3_none (c : Config 2 g1ParseM) (hs : c.state = sP3)
    (hr : InTape.read (c.inputs 1) = none) :
    stepCfg g1ParseM c = { state := sRej, inputs := c.inputs, work := c.work } := by
  apply stepCfg_echoN
  rw [hs]; exact g1ParseStep_P3_none (fun i => InTape.read (c.inputs i)) c.work.cell hr

theorem stepCfg_P3_some (c : Config 2 g1ParseM) (hs : c.state = sP3) (w : BinStr) (q : Nat)
    (hin : c.inputs 1 = ⟨w, q⟩) (b : Bool) (hr : InTape.read (c.inputs 1) = some b) :
    stepCfg g1ParseM c = { state := sChkT, inputs := upd1 c.inputs ⟨w, q + 1⟩, work := c.work } := by
  apply stepCfg_echoR c sChkT w q hin
  rw [hs]; exact g1ParseStep_P3_some (fun i => InTape.read (c.inputs i)) c.work.cell b hr

/-! #### Leaf one-step lemmas -/

theorem stepCfg_Leaf_true (c : Config 2 g1ParseM) (hs : c.state = sLeaf) (w : BinStr) (q : Nat)
    (hin : c.inputs 1 = ⟨w, q⟩) (hr : InTape.read (c.inputs 1) = some true) :
    stepCfg g1ParseM c = { state := sLeaf, inputs := upd1 c.inputs ⟨w, q + 1⟩, work := c.work } := by
  apply stepCfg_echoR c sLeaf w q hin
  rw [hs]; exact g1ParseStep_Leaf_true (fun i => InTape.read (c.inputs i)) c.work.cell hr

theorem stepCfg_Leaf_false (c : Config 2 g1ParseM) (hs : c.state = sLeaf) (w : BinStr) (q : Nat)
    (hin : c.inputs 1 = ⟨w, q⟩) (hr : InTape.read (c.inputs 1) = some false) :
    stepCfg g1ParseM c = { state := sC0, inputs := upd1 c.inputs ⟨w, q + 1⟩, work := c.work } := by
  apply stepCfg_echoR c sC0 w q hin
  rw [hs]; exact g1ParseStep_Leaf_false (fun i => InTape.read (c.inputs i)) c.work.cell hr

theorem stepCfg_Leaf_none (c : Config 2 g1ParseM) (hs : c.state = sLeaf)
    (hr : InTape.read (c.inputs 1) = none) :
    stepCfg g1ParseM c = { state := sC0, inputs := c.inputs, work := c.work } := by
  apply stepCfg_echoN
  rw [hs]; exact g1ParseStep_Leaf_none (fun i => InTape.read (c.inputs i)) c.work.cell hr

/-! #### Push one-step lemmas -/

theorem stepCfg_ChkF_true (c : Config 2 g1ParseM) (hs : c.state = sChkF) (hw : c.work.cell = true) :
    stepCfg g1ParseM c = { state := sPushF, inputs := c.inputs, work := Tape.move (Tape.write c.work true) Dir.R } := by
  apply stepCfg_writeR c sPushF true
  rw [hs]; exact g1ParseStep_ChkF_true (fun i => InTape.read (c.inputs i)) c.work.cell hw

theorem stepCfg_ChkF_false (c : Config 2 g1ParseM) (hs : c.state = sChkF) (hw : c.work.cell = false) :
    stepCfg g1ParseM c = { state := sRej, inputs := c.inputs, work := c.work } := by
  apply stepCfg_echoN
  rw [hs]; exact g1ParseStep_ChkF_false (fun i => InTape.read (c.inputs i)) c.work.cell hw

theorem stepCfg_PushF (c : Config 2 g1ParseM) (hs : c.state = sPushF) :
    stepCfg g1ParseM c = { state := sP0, inputs := c.inputs, work := Tape.move (Tape.write c.work false) Dir.R } := by
  apply stepCfg_writeR c sP0 false
  rw [hs]; exact g1ParseStep_PushF (fun i => InTape.read (c.inputs i)) c.work.cell

theorem stepCfg_ChkT_true (c : Config 2 g1ParseM) (hs : c.state = sChkT) (hw : c.work.cell = true) :
    stepCfg g1ParseM c = { state := sPushT, inputs := c.inputs, work := Tape.move (Tape.write c.work true) Dir.R } := by
  apply stepCfg_writeR c sPushT true
  rw [hs]; exact g1ParseStep_ChkT_true (fun i => InTape.read (c.inputs i)) c.work.cell hw

theorem stepCfg_ChkT_false (c : Config 2 g1ParseM) (hs : c.state = sChkT) (hw : c.work.cell = false) :
    stepCfg g1ParseM c = { state := sRej, inputs := c.inputs, work := c.work } := by
  apply stepCfg_echoN
  rw [hs]; exact g1ParseStep_ChkT_false (fun i => InTape.read (c.inputs i)) c.work.cell hw

theorem stepCfg_PushT (c : Config 2 g1ParseM) (hs : c.state = sPushT) :
    stepCfg g1ParseM c = { state := sP0, inputs := c.inputs, work := Tape.move (Tape.write c.work true) Dir.R } := by
  apply stepCfg_writeR c sP0 true
  rw [hs]; exact g1ParseStep_PushT (fun i => InTape.read (c.inputs i)) c.work.cell

/-! #### C-phase one-step lemmas -/

theorem stepCfg_C0 (c : Config 2 g1ParseM) (hs : c.state = sC0) :
    stepCfg g1ParseM c = { state := sC1, inputs := c.inputs, work := Tape.move c.work Dir.L } := by
  apply stepCfg_echoL
  rw [hs]; exact g1ParseStep_C0 (fun i => InTape.read (c.inputs i)) c.work.cell

theorem stepCfg_C1_true (c : Config 2 g1ParseM) (hs : c.state = sC1) (hw : c.work.cell = true) :
    stepCfg g1ParseM c = { state := sC2t, inputs := c.inputs, work := Tape.move c.work Dir.L } := by
  apply stepCfg_echoL
  rw [hs]; exact g1ParseStep_C1_true (fun i => InTape.read (c.inputs i)) c.work.cell hw

theorem stepCfg_C1_false (c : Config 2 g1ParseM) (hs : c.state = sC1) (hw : c.work.cell = false) :
    stepCfg g1ParseM c = { state := sC2f, inputs := c.inputs, work := Tape.move c.work Dir.L } := by
  apply stepCfg_echoL
  rw [hs]; exact g1ParseStep_C1_false (fun i => InTape.read (c.inputs i)) c.work.cell hw

theorem stepCfg_C2t_true (c : Config 2 g1ParseM) (hs : c.state = sC2t) (hw : c.work.cell = true) :
    stepCfg g1ParseM c = { state := sResT, inputs := c.inputs, work := Tape.move c.work Dir.R } := by
  apply stepCfg_echoRw
  rw [hs]; exact g1ParseStep_C2t_true (fun i => InTape.read (c.inputs i)) c.work.cell hw

theorem stepCfg_C2t_false (c : Config 2 g1ParseM) (hs : c.state = sC2t) (hw : c.work.cell = false) :
    stepCfg g1ParseM c = { state := sAcc, inputs := c.inputs, work := c.work } := by
  apply stepCfg_echoN
  rw [hs]; exact g1ParseStep_C2t_false (fun i => InTape.read (c.inputs i)) c.work.cell hw

theorem stepCfg_C2f_true (c : Config 2 g1ParseM) (hs : c.state = sC2f) (hw : c.work.cell = true) :
    stepCfg g1ParseM c = { state := sResF, inputs := c.inputs, work := Tape.move c.work Dir.R } := by
  apply stepCfg_echoRw
  rw [hs]; exact g1ParseStep_C2f_true (fun i => InTape.read (c.inputs i)) c.work.cell hw

theorem stepCfg_C2f_false (c : Config 2 g1ParseM) (hs : c.state = sC2f) (hw : c.work.cell = false) :
    stepCfg g1ParseM c = { state := sAcc, inputs := c.inputs, work := c.work } := by
  apply stepCfg_echoN
  rw [hs]; exact g1ParseStep_C2f_false (fun i => InTape.read (c.inputs i)) c.work.cell hw

theorem stepCfg_ResT (c : Config 2 g1ParseM) (hs : c.state = sResT) :
    stepCfg g1ParseM c = { state := sFlipA, inputs := c.inputs, work := Tape.move c.work Dir.R } := by
  apply stepCfg_echoRw
  rw [hs]; exact g1ParseStep_ResT (fun i => InTape.read (c.inputs i)) c.work.cell

theorem stepCfg_ResF (c : Config 2 g1ParseM) (hs : c.state = sResF) :
    stepCfg g1ParseM c = { state := sPopA, inputs := c.inputs, work := Tape.move c.work Dir.R } := by
  apply stepCfg_echoRw
  rw [hs]; exact g1ParseStep_ResF (fun i => InTape.read (c.inputs i)) c.work.cell

theorem stepCfg_FlipA (c : Config 2 g1ParseM) (hs : c.state = sFlipA) :
    stepCfg g1ParseM c = { state := sFlipB, inputs := c.inputs, work := Tape.move c.work Dir.L } := by
  apply stepCfg_echoL
  rw [hs]; exact g1ParseStep_FlipA (fun i => InTape.read (c.inputs i)) c.work.cell

theorem stepCfg_FlipB (c : Config 2 g1ParseM) (hs : c.state = sFlipB) :
    stepCfg g1ParseM c = { state := sP0, inputs := c.inputs, work := Tape.move (Tape.write c.work false) Dir.R } := by
  apply stepCfg_writeR c sP0 false
  rw [hs]; exact g1ParseStep_FlipB (fun i => InTape.read (c.inputs i)) c.work.cell

theorem stepCfg_PopA (c : Config 2 g1ParseM) (hs : c.state = sPopA) :
    stepCfg g1ParseM c = { state := sPopB, inputs := c.inputs, work := Tape.move c.work Dir.L } := by
  apply stepCfg_echoL
  rw [hs]; exact g1ParseStep_PopA (fun i => InTape.read (c.inputs i)) c.work.cell

theorem stepCfg_PopB (c : Config 2 g1ParseM) (hs : c.state = sPopB) :
    stepCfg g1ParseM c = { state := sC0, inputs := c.inputs, work := Tape.move (Tape.write c.work true) Dir.L } := by
  apply stepCfg_writeL c sC0 true
  rw [hs]; exact g1ParseStep_PopB (fun i => InTape.read (c.inputs i)) c.work.cell

/-! ## Rest-shape cell facts, peek and restore -/

theorem restWork_cell (L : Nat) (frames : List Bool) :
    (restWork L frames).cell = decide (frames.length < L) := by
  unfold restWork g1mkWork
  exact budget_headD_L L frames.length

theorem moveL_mkWork (S B : List Bool) :
    Tape.move (g1mkWork S B) Dir.L
      = { left := S.tail, cell := S.headD false, right := B.headD false :: B.tail } := rfl

theorem moveR_mkWork (S B : List Bool) :
    Tape.move (g1mkWork S B) Dir.R
      = { left := B.headD false :: S, cell := B.tail.headD false, right := B.tail.tail } := rfl

theorem cell_moveL_restWork (L : Nat) (f : Bool) (fs : List Bool) (h : fs.length < L) :
    (Tape.move (restWork L (f :: fs)) Dir.L).cell = f := by
  rw [restWork_cons L f fs h]
  unfold g1mkWork Tape.move Tape.moveL
  rfl

theorem cell_moveL2_restWork (L : Nat) (f : Bool) (fs : List Bool) (h : fs.length < L) :
    (Tape.move (Tape.move (restWork L (f :: fs)) Dir.L) Dir.L).cell = true := by
  rw [restWork_cons L f fs h]
  unfold g1mkWork Tape.move Tape.moveL
  rfl

theorem cell_moveL_nil (L : Nat) :
    (Tape.move (restWork L []) Dir.L).cell = false := by
  unfold restWork g1mkWork Tape.move Tape.moveL
  rfl

theorem cell_moveL2_nil (L : Nat) :
    (Tape.move (Tape.move (restWork L []) Dir.L) Dir.L).cell = false := by
  unfold restWork g1mkWork Tape.move Tape.moveL
  rfl

/-- Peeking two cells and returning restores the rest shape exactly. -/
theorem peek_restore (S B : List Bool) (f : Bool) (hB : B ≠ []) :
    Tape.move (Tape.move (Tape.move (Tape.move (g1mkWork (f :: true :: S) B) Dir.L) Dir.L) Dir.R) Dir.R
      = g1mkWork (f :: true :: S) B := by
  simp [g1mkWork, Tape.move, Tape.moveL, Tape.moveR, headD_cons_tail hB]

theorem flip_work' (L : Nat) (fs : List Bool) (h : fs.length < L) :
    Tape.move (Tape.write (Tape.move (restWork L (true :: fs)) Dir.L) false) Dir.R
      = restWork L (false :: fs) := by
  rw [← Tape.write_cell (restWork L (true :: fs))]
  exact flip_work L fs h

theorem pop_work' (L : Nat) (fs : List Bool) (h : fs.length < L) :
    Tape.move (Tape.write (Tape.move (restWork L (false :: fs)) Dir.L) true) Dir.L
      = restWork L fs := by
  rw [← Tape.write_cell (restWork L (false :: fs))]
  exact pop_work L fs h

/-! ## The leaf index scan -/

/-- Number of input cells consumed by `takeUnary`. -/
def leafConsumed (r : BinStr) : Nat := r.length - (takeUnary r).2.length

theorem leafConsumed_nil : leafConsumed [] = 0 := rfl

theorem leafConsumed_true (r : BinStr) : leafConsumed (true :: r) = leafConsumed r + 1 := by
  unfold leafConsumed
  have h : takeUnary (true :: r) = ((takeUnary r).1 + 1, (takeUnary r).2) := rfl
  rw [h]
  show (r.length + 1) - (takeUnary r).2.length = (r.length - (takeUnary r).2.length) + 1
  have hk := takeUnary_len_le r
  omega

theorem leafConsumed_false (r : BinStr) : leafConsumed (false :: r) = 1 := by
  unfold leafConsumed
  have h : takeUnary (false :: r) = (0, r) := rfl
  rw [h]
  simp

theorem takeUnary_drop_consumed (r : BinStr) : r.drop (leafConsumed r) = (takeUnary r).2 := by
  induction r with
  | nil => rfl
  | cons b r ih =>
      cases b with
      | true =>
          rw [leafConsumed_true]
          have hd : (true :: r).drop (leafConsumed r + 1) = r.drop (leafConsumed r) := rfl
          rw [hd, ih]
          rfl
      | false =>
          rw [leafConsumed_false]
          rfl

/-- The leaf scanner consumes the permissive unary index in exactly
`(takeUnary r).1 + 1` steps, ending in the `compl` phase at the remainder. -/
theorem leaf_run (w : BinStr) (q : Nat) (r : BinStr) (c : Config 2 g1ParseM)
    (hs : c.state = sLeaf) (hin : c.inputs 1 = ⟨w, q⟩) (hdrop : w.drop q = r) :
    (run g1ParseM ((takeUnary r).1 + 1) c).state = sC0 ∧
    (run g1ParseM ((takeUnary r).1 + 1) c).inputs 1 = ⟨w, q + leafConsumed r⟩ ∧
    (run g1ParseM ((takeUnary r).1 + 1) c).work = c.work := by
  induction r generalizing q c with
  | nil =>
      have hr : InTape.read (c.inputs 1) = none := read_none_of_drop c w q hin hdrop
      have h1 := stepCfg_Leaf_none c hs hr
      rw [show (takeUnary ([] : BinStr)).1 + 1 = 1 from rfl,
          show run g1ParseM 1 c = stepCfg g1ParseM c from rfl, h1]
      exact ⟨rfl, by simp [leafConsumed, hin], rfl⟩
  | cons b r ih =>
      cases b with
      | true =>
          have hr : InTape.read (c.inputs 1) = some true := read_of_drop c w q hin hdrop
          have h1 := stepCfg_Leaf_true c hs w q hin hr
          have hin1 : (stepCfg g1ParseM c).inputs 1 = ⟨w, q + 1⟩ := by
            rw [h1]; show upd1 c.inputs ⟨w, q + 1⟩ 1 = _; exact upd1_1 _ _
          have hdrop1 : w.drop (q + 1) = r := drop_succ_of hdrop
          have hstate1 : (stepCfg g1ParseM c).state = sLeaf := by rw [h1]
          have hrec := ih (q + 1) (stepCfg g1ParseM c) hstate1 hin1 hdrop1
          have har : (takeUnary (true :: r)).1 + 1 = 1 + ((takeUnary r).1 + 1) := by
            have h : (takeUnary (true :: r)).1 = (takeUnary r).1 + 1 := rfl
            rw [h]; omega
          rw [har, run_add, show run g1ParseM 1 c = stepCfg g1ParseM c from rfl]
          refine ⟨hrec.1, ?_, ?_⟩
          · rw [hrec.2.1, leafConsumed_true,
                show q + (leafConsumed r + 1) = q + 1 + leafConsumed r from by omega]
          · rw [hrec.2.2, h1]
      | false =>
          have hr : InTape.read (c.inputs 1) = some false := read_of_drop c w q hin hdrop
          have h1 := stepCfg_Leaf_false c hs w q hin hr
          rw [show (takeUnary (false :: r)).1 + 1 = 1 from rfl,
              show run g1ParseM 1 c = stepCfg g1ParseM c from rfl, h1]
          exact ⟨rfl, by simp [leafConsumed_false, upd1_1], rfl⟩

/-! ## Macro lemmas: one `step` transition per bounded run -/

theorem run_parse_nil (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool) (c : Config 2 g1ParseM)
    (hP : PInv L w p [] frames c) : (run g1ParseM 1 c).state = sRej := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr : InTape.read (c.inputs 1) = none := read_none_of_drop c w p hin hdrop
  have h1 := stepCfg_P0_none c hs hr
  show (run g1ParseM 1 c).state = sRej
  rw [show run g1ParseM 1 c = stepCfg g1ParseM c from rfl, h1]

theorem run_leaf (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool) (c : Config 2 g1ParseM)
    (rest : BinStr) (hP : PInv L w p (false :: rest) frames c) :
    CInv L w (p + 1 + leafConsumed rest) ((takeUnary rest).2) frames
      (run g1ParseM ((takeUnary rest).1 + 2) c) := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr : InTape.read (c.inputs 1) = some false := read_of_drop c w p hin hdrop
  have h1 := stepCfg_P0_false c hs w p hin hr
  have hin1 : (stepCfg g1ParseM c).inputs 1 = ⟨w, p + 1⟩ := by
    rw [h1]; show upd1 c.inputs ⟨w, p + 1⟩ 1 = _; exact upd1_1 _ _
  have hdrop1 : w.drop (p + 1) = rest := drop_succ_of hdrop
  have hrec := leaf_run w (p + 1) rest (stepCfg g1ParseM c) (by rw [h1]) hin1 hdrop1
  have hK : (takeUnary rest).1 + 2 = 1 + ((takeUnary rest).1 + 1) := by omega
  have hrun : run g1ParseM ((takeUnary rest).1 + 2) c
      = run g1ParseM ((takeUnary rest).1 + 1) (stepCfg g1ParseM c) := by
    rw [hK, run_add, show run g1ParseM 1 c = stepCfg g1ParseM c from rfl]
  have hwork' : (run g1ParseM ((takeUnary rest).1 + 1) (stepCfg g1ParseM c)).work
      = restWork L frames := by
    rw [hrec.2.2, h1]; exact hwork
  have hdrop' : w.drop (p + 1 + leafConsumed rest) = (takeUnary rest).2 := by
    rw [← List.drop_drop (i := leafConsumed rest) (j := p + 1) (l := w), hdrop1,
      takeUnary_drop_consumed]
  rw [hrun]
  exact ⟨hrec.1, hrec.2.1, hdrop', hwork', hbound⟩

theorem run_parse_true_nil (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool)
    (c : Config 2 g1ParseM) (hP : PInv L w p [true] frames c) :
    (run g1ParseM 2 c).state = sRej := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr : InTape.read (c.inputs 1) = some true := read_of_drop c w p hin hdrop
  let c1 : Config 2 g1ParseM := { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := c.work }
  have e1 : stepCfg g1ParseM c = c1 := stepCfg_P0_true c hs w p hin hr
  have hin1 : c1.inputs 1 = ⟨w, p + 1⟩ := by show upd1 c.inputs ⟨w, p + 1⟩ 1 = _; exact upd1_1 _ _
  have hdrop1 : w.drop (p + 1) = [] := drop_succ_of hdrop
  have hr2 : InTape.read (c1.inputs 1) = none := read_none_of_drop c1 w (p + 1) hin1 hdrop1
  let c2 : Config 2 g1ParseM := { state := sRej, inputs := c1.inputs, work := c1.work }
  have e2 : stepCfg g1ParseM c1 = c2 := stepCfg_P2_none c1 rfl hr2
  show (run g1ParseM 2 c).state = sRej
  rw [show run g1ParseM 2 c = stepCfg g1ParseM (stepCfg g1ParseM c) from rfl, e1, e2]

theorem run_parse_true_true_nil (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool)
    (c : Config 2 g1ParseM) (hP : PInv L w p [true, true] frames c) :
    (run g1ParseM 3 c).state = sRej := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr : InTape.read (c.inputs 1) = some true := read_of_drop c w p hin hdrop
  let c1 : Config 2 g1ParseM := { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := c.work }
  have e1 : stepCfg g1ParseM c = c1 := stepCfg_P0_true c hs w p hin hr
  have hin1 : c1.inputs 1 = ⟨w, p + 1⟩ := by show upd1 c.inputs ⟨w, p + 1⟩ 1 = _; exact upd1_1 _ _
  have hdrop1 : w.drop (p + 1) = [true] := drop_succ_of hdrop
  have hr2 : InTape.read (c1.inputs 1) = some true := by rw [hin1]; exact drop_head_of hdrop1
  let c2 : Config 2 g1ParseM := { state := sP3, inputs := upd1 c1.inputs ⟨w, p + 2⟩, work := c1.work }
  have e2 : stepCfg g1ParseM c1 = c2 := stepCfg_P2_true c1 rfl w (p + 1) hin1 hr2
  have hin2 : c2.inputs 1 = ⟨w, p + 2⟩ := by show upd1 c1.inputs ⟨w, p + 2⟩ 1 = _; exact upd1_1 _ _
  have hdrop2 : w.drop (p + 2) = [] := drop_succ_of hdrop1
  have hr3 : InTape.read (c2.inputs 1) = none := read_none_of_drop c2 w (p + 2) hin2 hdrop2
  let c3 : Config 2 g1ParseM := { state := sRej, inputs := c2.inputs, work := c2.work }
  have e3 : stepCfg g1ParseM c2 = c3 := stepCfg_P3_none c2 rfl hr3
  show (run g1ParseM 3 c).state = sRej
  rw [show run g1ParseM 3 c = stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c)) from rfl,
    e1, e2, e3]

theorem run_parse_not_ok (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool)
    (c : Config 2 g1ParseM) (rest : BinStr)
    (hP : PInv L w p (true :: false :: rest) frames c) (hlt : frames.length < L) :
    PInv L w (p + 2) rest (false :: frames) (run g1ParseM 4 c) := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr1 : InTape.read (c.inputs 1) = some true := read_of_drop c w p hin hdrop
  let c1 : Config 2 g1ParseM := { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := c.work }
  have e1 : stepCfg g1ParseM c = c1 := stepCfg_P0_true c hs w p hin hr1
  have hin1 : c1.inputs 1 = ⟨w, p + 1⟩ := by show upd1 c.inputs ⟨w, p + 1⟩ 1 = _; exact upd1_1 _ _
  have hdrop1 : w.drop (p + 1) = false :: rest := drop_succ_of hdrop
  have hr2 : InTape.read (c1.inputs 1) = some false := by rw [hin1]; exact drop_head_of hdrop1
  let c2 : Config 2 g1ParseM := { state := sChkF, inputs := upd1 c1.inputs ⟨w, p + 2⟩, work := c1.work }
  have e2 : stepCfg g1ParseM c1 = c2 := stepCfg_P2_false c1 rfl w (p + 1) hin1 hr2
  have hc2w : c2.work = restWork L frames := hwork
  have hcell : c2.work.cell = true := by
    rw [hc2w, restWork_cell]; exact decide_eq_true_iff.mpr hlt
  let c3 : Config 2 g1ParseM :=
    { state := sPushF, inputs := c2.inputs, work := Tape.move (Tape.write (restWork L frames) true) Dir.R }
  have e3 : stepCfg g1ParseM c2 = c3 := by
    rw [stepCfg_ChkF_true c2 rfl hcell, hc2w]
  let c4 : Config 2 g1ParseM :=
    { state := sP0, inputs := c3.inputs, work := restWork L (false :: frames) }
  have e4 : stepCfg g1ParseM c3 = c4 := by
    rw [stepCfg_PushF c3 rfl]
    show ({ state := sP0, inputs := c3.inputs,
            work := Tape.move (Tape.write (Tape.move (Tape.write (restWork L frames) true) Dir.R) false) Dir.R }
          : Config 2 g1ParseM) = c4
    rw [push_work L false frames hlt]
  have hrun : run g1ParseM 4 c = c4 := by
    rw [show run g1ParseM 4 c =
        stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c))) from rfl,
      e1, e2, e3, e4]
  have hdrop2 : w.drop (p + 2) = rest := drop_succ_of hdrop1
  refine ⟨?_, ?_, hdrop2, ?_, ?_⟩
  · rw [hrun]
  · rw [hrun]
    show upd1 c1.inputs ⟨w, p + 2⟩ 1 = _
    exact upd1_1 _ _
  · rw [hrun]
  · simp only [List.length_cons]; omega

theorem run_parse_not_rej (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool)
    (c : Config 2 g1ParseM) (rest : BinStr)
    (hP : PInv L w p (true :: false :: rest) frames c) (hge : L ≤ frames.length) :
    (run g1ParseM 3 c).state = sRej := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr1 : InTape.read (c.inputs 1) = some true := read_of_drop c w p hin hdrop
  let c1 : Config 2 g1ParseM := { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := c.work }
  have e1 : stepCfg g1ParseM c = c1 := stepCfg_P0_true c hs w p hin hr1
  have hin1 : c1.inputs 1 = ⟨w, p + 1⟩ := by show upd1 c.inputs ⟨w, p + 1⟩ 1 = _; exact upd1_1 _ _
  have hdrop1 : w.drop (p + 1) = false :: rest := drop_succ_of hdrop
  have hr2 : InTape.read (c1.inputs 1) = some false := by rw [hin1]; exact drop_head_of hdrop1
  let c2 : Config 2 g1ParseM := { state := sChkF, inputs := upd1 c1.inputs ⟨w, p + 2⟩, work := c1.work }
  have e2 : stepCfg g1ParseM c1 = c2 := stepCfg_P2_false c1 rfl w (p + 1) hin1 hr2
  have hc2w : c2.work = restWork L frames := hwork
  have hcell : c2.work.cell = false := by
    rw [hc2w, restWork_cell]; exact decide_eq_false_iff_not.mpr (by omega)
  let c3 : Config 2 g1ParseM := { state := sRej, inputs := c2.inputs, work := c2.work }
  have e3 : stepCfg g1ParseM c2 = c3 := stepCfg_ChkF_false c2 rfl hcell
  show (run g1ParseM 3 c).state = sRej
  rw [show run g1ParseM 3 c = stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c)) from rfl,
    e1, e2, e3]

theorem run_parse_gate_ok (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool)
    (c : Config 2 g1ParseM) (b3 : Bool) (rest : BinStr)
    (hP : PInv L w p (true :: true :: b3 :: rest) frames c) (hlt : frames.length < L) :
    PInv L w (p + 3) rest (true :: frames) (run g1ParseM 5 c) := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr1 : InTape.read (c.inputs 1) = some true := read_of_drop c w p hin hdrop
  let c1 : Config 2 g1ParseM := { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := c.work }
  have e1 : stepCfg g1ParseM c = c1 := stepCfg_P0_true c hs w p hin hr1
  have hin1 : c1.inputs 1 = ⟨w, p + 1⟩ := by show upd1 c.inputs ⟨w, p + 1⟩ 1 = _; exact upd1_1 _ _
  have hdrop1 : w.drop (p + 1) = true :: b3 :: rest := drop_succ_of hdrop
  have hr2 : InTape.read (c1.inputs 1) = some true := by rw [hin1]; exact drop_head_of hdrop1
  let c2 : Config 2 g1ParseM := { state := sP3, inputs := upd1 c1.inputs ⟨w, p + 2⟩, work := c1.work }
  have e2 : stepCfg g1ParseM c1 = c2 := stepCfg_P2_true c1 rfl w (p + 1) hin1 hr2
  have hin2 : c2.inputs 1 = ⟨w, p + 2⟩ := by show upd1 c1.inputs ⟨w, p + 2⟩ 1 = _; exact upd1_1 _ _
  have hdrop2 : w.drop (p + 2) = b3 :: rest := drop_succ_of hdrop1
  have hr3 : InTape.read (c2.inputs 1) = some b3 := by rw [hin2]; exact drop_head_of hdrop2
  let c3 : Config 2 g1ParseM := { state := sChkT, inputs := upd1 c2.inputs ⟨w, p + 3⟩, work := c2.work }
  have e3 : stepCfg g1ParseM c2 = c3 := stepCfg_P3_some c2 rfl w (p + 2) hin2 b3 hr3
  have hin3 : c3.inputs 1 = ⟨w, p + 3⟩ := by show upd1 c2.inputs ⟨w, p + 3⟩ 1 = _; exact upd1_1 _ _
  have hc3w : c3.work = restWork L frames := hwork
  have hcell : c3.work.cell = true := by
    rw [hc3w, restWork_cell]; exact decide_eq_true_iff.mpr hlt
  let c4 : Config 2 g1ParseM :=
    { state := sPushT, inputs := c3.inputs, work := Tape.move (Tape.write (restWork L frames) true) Dir.R }
  have e4 : stepCfg g1ParseM c3 = c4 := by
    rw [stepCfg_ChkT_true c3 rfl hcell, hc3w]
  let c5 : Config 2 g1ParseM :=
    { state := sP0, inputs := c4.inputs, work := restWork L (true :: frames) }
  have e5 : stepCfg g1ParseM c4 = c5 := by
    rw [stepCfg_PushT c4 rfl]
    show ({ state := sP0, inputs := c4.inputs,
            work := Tape.move (Tape.write (Tape.move (Tape.write (restWork L frames) true) Dir.R) true) Dir.R }
          : Config 2 g1ParseM) = c5
    rw [push_work L true frames hlt]
  have hrun : run g1ParseM 5 c = c5 := by
    rw [show run g1ParseM 5 c =
        stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c)))) from rfl,
      e1, e2, e3, e4, e5]
  have hdrop3 : w.drop (p + 3) = rest := drop_succ_of hdrop2
  refine ⟨?_, ?_, hdrop3, ?_, ?_⟩
  · rw [hrun]
  · rw [hrun]
    show upd1 c2.inputs ⟨w, p + 3⟩ 1 = _
    exact upd1_1 _ _
  · rw [hrun]
  · simp only [List.length_cons]; omega

theorem run_parse_gate_rej (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool)
    (c : Config 2 g1ParseM) (b3 : Bool) (rest : BinStr)
    (hP : PInv L w p (true :: true :: b3 :: rest) frames c) (hge : L ≤ frames.length) :
    (run g1ParseM 4 c).state = sRej := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr1 : InTape.read (c.inputs 1) = some true := read_of_drop c w p hin hdrop
  let c1 : Config 2 g1ParseM := { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := c.work }
  have e1 : stepCfg g1ParseM c = c1 := stepCfg_P0_true c hs w p hin hr1
  have hin1 : c1.inputs 1 = ⟨w, p + 1⟩ := by show upd1 c.inputs ⟨w, p + 1⟩ 1 = _; exact upd1_1 _ _
  have hdrop1 : w.drop (p + 1) = true :: b3 :: rest := drop_succ_of hdrop
  have hr2 : InTape.read (c1.inputs 1) = some true := by rw [hin1]; exact drop_head_of hdrop1
  let c2 : Config 2 g1ParseM := { state := sP3, inputs := upd1 c1.inputs ⟨w, p + 2⟩, work := c1.work }
  have e2 : stepCfg g1ParseM c1 = c2 := stepCfg_P2_true c1 rfl w (p + 1) hin1 hr2
  have hin2 : c2.inputs 1 = ⟨w, p + 2⟩ := by show upd1 c1.inputs ⟨w, p + 2⟩ 1 = _; exact upd1_1 _ _
  have hdrop2 : w.drop (p + 2) = b3 :: rest := drop_succ_of hdrop1
  have hr3 : InTape.read (c2.inputs 1) = some b3 := by rw [hin2]; exact drop_head_of hdrop2
  let c3 : Config 2 g1ParseM := { state := sChkT, inputs := upd1 c2.inputs ⟨w, p + 3⟩, work := c2.work }
  have e3 : stepCfg g1ParseM c2 = c3 := stepCfg_P3_some c2 rfl w (p + 2) hin2 b3 hr3
  have hc3w : c3.work = restWork L frames := hwork
  have hcell : c3.work.cell = false := by
    rw [hc3w, restWork_cell]; exact decide_eq_false_iff_not.mpr (by omega)
  let c4 : Config 2 g1ParseM := { state := sRej, inputs := c3.inputs, work := c3.work }
  have e4 : stepCfg g1ParseM c3 = c4 := stepCfg_ChkT_false c3 rfl hcell
  show (run g1ParseM 4 c).state = sRej
  rw [show run g1ParseM 4 c =
      stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c))) from rfl,
    e1, e2, e3, e4]

theorem run_compl_nil (L : Nat) (w : BinStr) (p : Nat) (rr : BinStr)
    (c : Config 2 g1ParseM) (hC : CInv L w p rr [] c) :
    (run g1ParseM 3 c).state = sAcc := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hC
  let c1 : Config 2 g1ParseM := { state := sC1, inputs := c.inputs, work := Tape.move c.work Dir.L }
  have e1 : stepCfg g1ParseM c = c1 := stepCfg_C0 c hs
  have hcell1 : c1.work.cell = false := by
    show (Tape.move c.work Dir.L).cell = false
    rw [hwork]; exact cell_moveL_nil L
  let c2 : Config 2 g1ParseM := { state := sC2f, inputs := c.inputs, work := Tape.move c1.work Dir.L }
  have e2 : stepCfg g1ParseM c1 = c2 := stepCfg_C1_false c1 rfl hcell1
  have hcell2 : c2.work.cell = false := by
    show (Tape.move (Tape.move c.work Dir.L) Dir.L).cell = false
    rw [hwork]; exact cell_moveL2_nil L
  have e3 : stepCfg g1ParseM c2 = { state := sAcc, inputs := c2.inputs, work := c2.work } :=
    stepCfg_C2f_false c2 rfl hcell2
  show (run g1ParseM 3 c).state = sAcc
  rw [show run g1ParseM 3 c = stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c)) from rfl,
    e1, e2, e3]

theorem run_compl_true (L : Nat) (w : BinStr) (p : Nat) (rr : BinStr) (rest : List Bool)
    (c : Config 2 g1ParseM) (hC : CInv L w p rr (true :: rest) c) :
    PInv L w p rr (false :: rest) (run g1ParseM 6 c) := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hC
  have hlt : rest.length < L := by simp only [List.length_cons] at hbound; omega
  let c1 : Config 2 g1ParseM := { state := sC1, inputs := c.inputs, work := Tape.move c.work Dir.L }
  have e1 : stepCfg g1ParseM c = c1 := stepCfg_C0 c hs
  have hcell1 : c1.work.cell = true := by
    show (Tape.move c.work Dir.L).cell = true
    rw [hwork]; exact cell_moveL_restWork L true rest hlt
  let c2 : Config 2 g1ParseM := { state := sC2t, inputs := c.inputs, work := Tape.move c1.work Dir.L }
  have e2 : stepCfg g1ParseM c1 = c2 := stepCfg_C1_true c1 rfl hcell1
  have hcell2 : c2.work.cell = true := by
    show (Tape.move (Tape.move c.work Dir.L) Dir.L).cell = true
    rw [hwork]; exact cell_moveL2_restWork L true rest hlt
  let c3 : Config 2 g1ParseM := { state := sResT, inputs := c.inputs, work := Tape.move c2.work Dir.R }
  have e3 : stepCfg g1ParseM c2 = c3 := stepCfg_C2t_true c2 rfl hcell2
  let c4 : Config 2 g1ParseM := { state := sFlipA, inputs := c.inputs, work := restWork L (true :: rest) }
  have e4 : stepCfg g1ParseM c3 = c4 := by
    rw [stepCfg_ResT c3 rfl]
    show ({ state := sFlipA, inputs := c.inputs,
            work := Tape.move (Tape.move (Tape.move (Tape.move c.work Dir.L) Dir.L) Dir.R) Dir.R }
          : Config 2 g1ParseM) = c4
    rw [hwork]
    show ({ state := sFlipA, inputs := c.inputs,
            work := Tape.move (Tape.move (Tape.move (Tape.move (restWork L (true :: rest)) Dir.L) Dir.L) Dir.R) Dir.R }
          : Config 2 g1ParseM) = c4
    rw [restWork_cons L true rest hlt,
        peek_restore (framesFlat rest) (budget (2 * (L - rest.length) - 2)) true (budget_ne_nil _),
        ← restWork_cons L true rest hlt]
  let c5 : Config 2 g1ParseM := { state := sFlipB, inputs := c.inputs, work := Tape.move c4.work Dir.L }
  have e5 : stepCfg g1ParseM c4 = c5 := stepCfg_FlipA c4 rfl
  let c6 : Config 2 g1ParseM := { state := sP0, inputs := c.inputs, work := restWork L (false :: rest) }
  have e6 : stepCfg g1ParseM c5 = c6 := by
    rw [stepCfg_FlipB c5 rfl]
    show ({ state := sP0, inputs := c.inputs,
            work := Tape.move (Tape.write (Tape.move (restWork L (true :: rest)) Dir.L) false) Dir.R }
          : Config 2 g1ParseM) = c6
    rw [flip_work' L rest hlt]
  have hrun : run g1ParseM 6 c = c6 := by
    rw [show run g1ParseM 6 c =
        stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c))))) from rfl,
      e1, e2, e3, e4, e5, e6]
  refine ⟨?_, ?_, hdrop, ?_, hbound⟩
  · rw [hrun]
  · rw [hrun]; exact hin
  · rw [hrun]

theorem run_compl_false (L : Nat) (w : BinStr) (p : Nat) (rr : BinStr) (rest : List Bool)
    (c : Config 2 g1ParseM) (hC : CInv L w p rr (false :: rest) c) :
    CInv L w p rr rest (run g1ParseM 6 c) := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hC
  have hlt : rest.length < L := by simp only [List.length_cons] at hbound; omega
  let c1 : Config 2 g1ParseM := { state := sC1, inputs := c.inputs, work := Tape.move c.work Dir.L }
  have e1 : stepCfg g1ParseM c = c1 := stepCfg_C0 c hs
  have hcell1 : c1.work.cell = false := by
    show (Tape.move c.work Dir.L).cell = false
    rw [hwork]; exact cell_moveL_restWork L false rest hlt
  let c2 : Config 2 g1ParseM := { state := sC2f, inputs := c.inputs, work := Tape.move c1.work Dir.L }
  have e2 : stepCfg g1ParseM c1 = c2 := stepCfg_C1_false c1 rfl hcell1
  have hcell2 : c2.work.cell = true := by
    show (Tape.move (Tape.move c.work Dir.L) Dir.L).cell = true
    rw [hwork]; exact cell_moveL2_restWork L false rest hlt
  let c3 : Config 2 g1ParseM := { state := sResF, inputs := c.inputs, work := Tape.move c2.work Dir.R }
  have e3 : stepCfg g1ParseM c2 = c3 := stepCfg_C2f_true c2 rfl hcell2
  let c4 : Config 2 g1ParseM := { state := sPopA, inputs := c.inputs, work := restWork L (false :: rest) }
  have e4 : stepCfg g1ParseM c3 = c4 := by
    rw [stepCfg_ResF c3 rfl]
    show ({ state := sPopA, inputs := c.inputs,
            work := Tape.move (Tape.move (Tape.move (Tape.move c.work Dir.L) Dir.L) Dir.R) Dir.R }
          : Config 2 g1ParseM) = c4
    rw [hwork]
    show ({ state := sPopA, inputs := c.inputs,
            work := Tape.move (Tape.move (Tape.move (Tape.move (restWork L (false :: rest)) Dir.L) Dir.L) Dir.R) Dir.R }
          : Config 2 g1ParseM) = c4
    rw [restWork_cons L false rest hlt,
        peek_restore (framesFlat rest) (budget (2 * (L - rest.length) - 2)) false (budget_ne_nil _),
        ← restWork_cons L false rest hlt]
  let c5 : Config 2 g1ParseM := { state := sPopB, inputs := c.inputs, work := Tape.move c4.work Dir.L }
  have e5 : stepCfg g1ParseM c4 = c5 := stepCfg_PopA c4 rfl
  let c6 : Config 2 g1ParseM := { state := sC0, inputs := c.inputs, work := restWork L rest }
  have e6 : stepCfg g1ParseM c5 = c6 := by
    rw [stepCfg_PopB c5 rfl]
    show ({ state := sC0, inputs := c.inputs,
            work := Tape.move (Tape.write (Tape.move (restWork L (false :: rest)) Dir.L) true) Dir.L }
          : Config 2 g1ParseM) = c6
    rw [pop_work' L rest hlt]
  have hrun : run g1ParseM 6 c = c6 := by
    rw [show run g1ParseM 6 c =
        stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c))))) from rfl,
      e1, e2, e3, e4, e5, e6]
  refine ⟨?_, ?_, hdrop, ?_, ?_⟩
  · rw [hrun]
  · rw [hrun]; exact hin
  · rw [hrun]
  · simp only [List.length_cons] at hbound ⊢; omega

/-! ## The simulation theorem -/

/-- Explicit recursion fuel, strictly decreasing along every transition of `step`. -/
def fuel (L : Nat) : St → Nat
  | .parse bs frames => bs.length * (L + 2) + frames.length
  | .compl frames rr => rr.length * (L + 2) + frames.length + 1

theorem fuel_leaf_lt (L : Nat) (rest : BinStr) (rr : BinStr) (frames : List Bool)
    (h : rr.length ≤ rest.length) :
    rr.length * (L + 2) + frames.length + 1 < (rest.length + 1) * (L + 2) + frames.length := by
  have hmul : rr.length * (L + 2) ≤ rest.length * (L + 2) := Nat.mul_le_mul_right _ h
  have hsucc : (rest.length + 1) * (L + 2) = rest.length * (L + 2) + (L + 2) := Nat.succ_mul _ _
  rw [hsucc]
  omega

theorem fuel_gate_lt (L : Nat) (rest : BinStr) (frames : List Bool) (n : Nat) (hn : 2 ≤ n) :
    rest.length * (L + 2) + (frames.length + 1) < (rest.length + n) * (L + 2) + frames.length := by
  have h : (rest.length + n) * (L + 2) = rest.length * (L + 2) + n * (L + 2) := Nat.add_mul _ _ _
  rw [h]
  have h2 : 2 * (L + 2) ≤ n * (L + 2) := Nat.mul_le_mul_right _ hn
  have h3 : 2 ≤ 2 * (L + 2) := by omega
  omega

theorem fuel_compl_true_lt (L : Nat) (rest : List Bool) (rr : BinStr) :
    rr.length * (L + 2) + (rest.length + 1)
      < rr.length * (L + 2) + (rest.length + 1) + 1 := by omega

theorem fuel_compl_false_lt (L : Nat) (rest : List Bool) (rr : BinStr) :
    rr.length * (L + 2) + rest.length + 1
      < rr.length * (L + 2) + (rest.length + 1) + 1 := by omega

/-- Gate-case unfolding of `step` for the two-bit gate prefix. -/
theorem step_parse_not (L : Nat) (rest : BinStr) (frames : List Bool) :
    step L (.parse (true :: false :: rest) frames)
      = (if frames.length < L then step L (.parse rest (false :: frames)) else false) := by
  simp only [step]

/-- Gate-case unfolding of `step` for the three-bit gate prefixes. -/
theorem step_parse_ttb (L : Nat) (b3 : Bool) (rest : BinStr) (frames : List Bool) :
    step L (.parse (true :: true :: b3 :: rest) frames)
      = (if frames.length < L then step L (.parse rest (true :: frames)) else false) := by
  cases b3 <;> simp only [step]

/-- **The parse machine simulates `step`.**  From any configuration encoding the
pure state `s`, the machine reaches a halting configuration whose accept bit is
`step L s`. -/
theorem g1ParseM_simulates : ∀ (n : Nat) (L : Nat) (w : BinStr) (p : Nat) (s : St)
    (c : Config 2 g1ParseM), fuel L s ≤ n → G1Enc L w p s c →
    ∃ t : Nat, g1ParseM.isHalt (run g1ParseM t c).state = true ∧
               g1ParseM.accept (run g1ParseM t c).state = step L s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L w p s c hle hc
    cases s with
    | parse bs frames =>
      obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hc
      cases bs with
      | nil =>
          have hst := run_parse_nil L w p frames c ⟨hs, hin, hdrop, hwork, hbound⟩
          refine ⟨1, ?_, ?_⟩
          · rw [hst]; exact g1ParseM_isHalt_rej
          · rw [hst, g1ParseM_accept_rej]
            rw [show step L (.parse [] frames) = false from by simp only [step]]
      | cons b rest =>
        cases b with
        | false =>
            have hC := run_leaf L w p frames c rest ⟨hs, hin, hdrop, hwork, hbound⟩
            have hfuel : fuel L (.compl frames (takeUnary rest).2) < n := by
              have h0 : fuel L (.compl frames (takeUnary rest).2)
                  < fuel L (.parse (false :: rest) frames) := by
                simp only [fuel, List.length_cons]
                exact fuel_leaf_lt L rest (takeUnary rest).2 frames (takeUnary_len_le rest)
              omega
            obtain ⟨t, hh, ha⟩ := ih (fuel L (.compl frames (takeUnary rest).2)) hfuel L w
              (p + 1 + leafConsumed rest) (.compl frames (takeUnary rest).2)
              (run g1ParseM ((takeUnary rest).1 + 2) c) (Nat.le_refl _) hC
            refine ⟨((takeUnary rest).1 + 2) + t, ?_, ?_⟩
            · rw [run_add]; exact hh
            · rw [run_add, ha]
              rw [show step L (.parse (false :: rest) frames)
                    = step L (.compl frames (takeUnary rest).2) from by simp only [step]]
        | true =>
          cases rest with
          | nil =>
              have hst := run_parse_true_nil L w p frames c ⟨hs, hin, hdrop, hwork, hbound⟩
              refine ⟨2, ?_, ?_⟩
              · rw [hst]; exact g1ParseM_isHalt_rej
              · rw [hst, g1ParseM_accept_rej]
                rw [show step L (.parse [true] frames) = false from by simp only [step]]
          | cons b2 rest2 =>
            cases b2 with
            | false =>
                by_cases hlt : frames.length < L
                · have hP' := run_parse_not_ok L w p frames c rest2 ⟨hs, hin, hdrop, hwork, hbound⟩ hlt
                  have hfuel : fuel L (.parse rest2 (false :: frames)) < n := by
                    have h0 : fuel L (.parse rest2 (false :: frames))
                        < fuel L (.parse (true :: false :: rest2) frames) := by
                      show rest2.length * (L + 2) + (frames.length + 1)
                        < (true :: false :: rest2).length * (L + 2) + frames.length
                      exact fuel_gate_lt L rest2 frames 2 (by omega)
                    omega
                  obtain ⟨t, hh, ha⟩ := ih (fuel L (.parse rest2 (false :: frames))) hfuel L w (p + 2)
                    (.parse rest2 (false :: frames)) (run g1ParseM 4 c) (Nat.le_refl _) hP'
                  refine ⟨4 + t, ?_, ?_⟩
                  · rw [run_add]; exact hh
                  · rw [run_add, ha]
                    rw [step_parse_not L rest2 frames, if_pos hlt]
                · have hge : L ≤ frames.length := by omega
                  have hst := run_parse_not_rej L w p frames c rest2
                    ⟨hs, hin, hdrop, hwork, hbound⟩ hge
                  refine ⟨3, ?_, ?_⟩
                  · rw [hst]; exact g1ParseM_isHalt_rej
                  · rw [hst, g1ParseM_accept_rej]
                    rw [step_parse_not L rest2 frames, if_neg hlt]
            | true =>
              cases rest2 with
              | nil =>
                  have hst := run_parse_true_true_nil L w p frames c
                    ⟨hs, hin, hdrop, hwork, hbound⟩
                  refine ⟨3, ?_, ?_⟩
                  · rw [hst]; exact g1ParseM_isHalt_rej
                  · rw [hst, g1ParseM_accept_rej]
                    rw [show step L (.parse [true, true] frames) = false from by simp only [step]]
              | cons b3 rest3 =>
                  by_cases hlt : frames.length < L
                  · have hP' := run_parse_gate_ok L w p frames c b3 rest3
                      ⟨hs, hin, hdrop, hwork, hbound⟩ hlt
                    have hfuel : fuel L (.parse rest3 (true :: frames)) < n := by
                      have h0 : fuel L (.parse rest3 (true :: frames))
                          < fuel L (.parse (true :: true :: b3 :: rest3) frames) := by
                        show rest3.length * (L + 2) + (frames.length + 1)
                          < (true :: true :: b3 :: rest3).length * (L + 2) + frames.length
                        exact fuel_gate_lt L rest3 frames 3 (by omega)
                      omega
                    obtain ⟨t, hh, ha⟩ := ih (fuel L (.parse rest3 (true :: frames))) hfuel L w (p + 3)
                      (.parse rest3 (true :: frames)) (run g1ParseM 5 c) (Nat.le_refl _) hP'
                    refine ⟨5 + t, ?_, ?_⟩
                    · rw [run_add]; exact hh
                    · rw [run_add, ha]
                      rw [step_parse_ttb L b3 rest3 frames, if_pos hlt]
                  · have hge : L ≤ frames.length := by omega
                    have hst := run_parse_gate_rej L w p frames c b3 rest3
                      ⟨hs, hin, hdrop, hwork, hbound⟩ hge
                    refine ⟨4, ?_, ?_⟩
                    · rw [hst]; exact g1ParseM_isHalt_rej
                    · rw [hst, g1ParseM_accept_rej]
                      rw [step_parse_ttb L b3 rest3 frames, if_neg hlt]
    | compl frames rr =>
      obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hc
      cases frames with
      | nil =>
          have hst := run_compl_nil L w p rr c ⟨hs, hin, hdrop, hwork, hbound⟩
          refine ⟨3, ?_, ?_⟩
          · rw [hst]; exact g1ParseM_isHalt_acc
          · rw [hst, g1ParseM_accept_acc, step_compl_nil]
      | cons f rest =>
        cases f with
        | true =>
            have hP' := run_compl_true L w p rr rest c ⟨hs, hin, hdrop, hwork, hbound⟩
            have hfuel : fuel L (.parse rr (false :: rest)) < n := by
              have h0 : fuel L (.parse rr (false :: rest)) < fuel L (.compl (true :: rest) rr) := by
                simp only [fuel, List.length_cons]
                exact fuel_compl_true_lt L rest rr
              omega
            obtain ⟨t, hh, ha⟩ := ih (fuel L (.parse rr (false :: rest))) hfuel L w p
              (.parse rr (false :: rest)) (run g1ParseM 6 c) (Nat.le_refl _) hP'
            refine ⟨6 + t, ?_, ?_⟩
            · rw [run_add]; exact hh
            · rw [run_add, ha, step_compl_true]
        | false =>
            have hC' := run_compl_false L w p rr rest c ⟨hs, hin, hdrop, hwork, hbound⟩
            have hfuel : fuel L (.compl rest rr) < n := by
              have h0 : fuel L (.compl rest rr) < fuel L (.compl (false :: rest) rr) := by
                simp only [fuel, List.length_cons]
                exact fuel_compl_false_lt L rest rr
              omega
            obtain ⟨t, hh, ha⟩ := ih (fuel L (.compl rest rr)) hfuel L w p
              (.compl rest rr) (run g1ParseM 6 c) (Nat.le_refl _) hC'
            refine ⟨6 + t, ?_, ?_⟩
            · rw [run_add]; exact hh
            · rw [run_add, ha, step_compl_false]

/-- The parse phase's own start configuration: tape `1` at position `p`, empty frame
stack, full depth budget.  This is NOT the header machine's output tape — `g1HdrM_run` leaves
`⟨replicate L true, false, []⟩`, and the handoff from that to `restWork L []` is a separate
(unbuilt) phase; see the closing section. -/
def parseStart (x w : BinStr) (L p : Nat) : Config 2 g1ParseM :=
  { state := sP0, inputs := fun i => if i = 0 then ⟨x, 0⟩ else ⟨w, p⟩, work := restWork L [] }

/-- **The parse phase's exact run from `parseStart`.**  The machine halts with accept bit
`step L (.parse (w.drop p) [])`.  The name says "from header" in the sense of "from the parse
position `p`"; the configuration itself is hand-built (see the `parseStart` docstring). -/
theorem g1ParseM_run_from_header (x w : BinStr) (L p : Nat) :
    ∃ t : Nat, g1ParseM.isHalt (run g1ParseM t (parseStart x w L p)).state = true ∧
      g1ParseM.accept (run g1ParseM t (parseStart x w L p)).state
        = step L (.parse (w.drop p) []) := by
  have hin : (parseStart x w L p).inputs 1 = ⟨w, p⟩ := by
    show (if (1 : Fin 2) = 0 then (⟨x, 0⟩ : InTape) else ⟨w, p⟩) = ⟨w, p⟩
    rw [if_neg (by decide : ¬ ((1 : Fin 2) = 0))]
  have hc : G1Enc L w p (.parse (w.drop p) []) (parseStart x w L p) :=
    ⟨rfl, hin, rfl, rfl, by simp⟩
  exact g1ParseM_simulates (fuel L (.parse (w.drop p) [])) L w p _ _ (Nat.le_refl _) hc

/-- `takeUnary` consumes `(takeUnary w).1 + 1` cells (the run plus, when present,
its terminating `false`); dropping that prefix leaves exactly the remainder. -/
theorem drop_takeUnary_succ (w : BinStr) :
    w.drop ((takeUnary w).1 + 1) = (takeUnary w).2 := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
      cases b with
      | false => rfl
      | true =>
          have h : (takeUnary (true :: rest)).1 = (takeUnary rest).1 + 1 := rfl
          rw [h]
          show rest.drop ((takeUnary rest).1 + 1) = (takeUnary rest).2
          exact ih

/-- **The parse phase from the header's output position.**  Started at position
`L + 1` (`L = (takeUnary w).1`, i.e. just past the header's terminating `false`),
the machine's accept bit is `step L (.parse (takeUnary w).2 [])`. -/
theorem g1ParseM_run_after_header (x w : BinStr) :
    ∃ t : Nat,
      g1ParseM.isHalt
        (run g1ParseM t (parseStart x w (takeUnary w).1 ((takeUnary w).1 + 1))).state = true ∧
      g1ParseM.accept
        (run g1ParseM t (parseStart x w (takeUnary w).1 ((takeUnary w).1 + 1))).state
        = step (takeUnary w).1 (.parse (takeUnary w).2 []) := by
  obtain ⟨t, hh, ha⟩ := g1ParseM_run_from_header x w (takeUnary w).1 ((takeUnary w).1 + 1)
  exact ⟨t, hh, by rw [ha, drop_takeUnary_succ]⟩

/-- **The parse phase computes `G1`.**  Its accept bit from the after-header
state is exactly `G1 x w` (`G1_eq_step`). -/
theorem g1ParseM_run_after_header_G1 (x w : BinStr) :
    ∃ t : Nat,
      g1ParseM.isHalt
        (run g1ParseM t (parseStart x w (takeUnary w).1 ((takeUnary w).1 + 1))).state = true ∧
      g1ParseM.accept
        (run g1ParseM t (parseStart x w (takeUnary w).1 ((takeUnary w).1 + 1))).state
        = G1 x w := by
  obtain ⟨t, hh, ha⟩ := g1ParseM_run_after_header x w
  exact ⟨t, hh, by rw [ha, G1_eq_step]⟩

/-! ## The exact remaining gap toward `G1CleanTarget`

The parse phase is proved (`g1ParseM_simulates`, `g1ParseM_run_after_header_G1`):
from `parseStart x w L (L+1)` — control `sP0`, tape `1` at position `L+1`, work
tape `restWork L []` (empty frame stack, a full budget of `2*(L-0)` cells) — the
machine halts with accept bit `G1 x w`.

What is *not* proved is the tape handoff from `g1HdrM` to `g1ParseM`.  The header
machine ends (`g1HdrM_run`) at

    work = ⟨replicate L true, false, []⟩,   inputs 1 = ⟨w, L+1⟩,

whereas the parse phase's rest shape is

    work = g1mkWork [] (budget (2*L)) = ⟨[], decide (0 < 2*L), replicate (2*L-1) true ++ [false]⟩.

These differ in two ways: the header's `L` `true`s sit in `work.left` (the parse
phase wants the cells in `work.cell`/`work.right`, in the *budget* block), and the
budget needs `2*L` cells, not `L` — the header emits one `true` per header symbol
while a two-cell frame consumes two budget cells per gate.  A one-tape machine
cannot detect the left end of `work.left`, so a handoff phase must (i) walk back
across the `L` emitted `true`s and (ii) *double* the unary count into the budget
block, all within the linear excursion budget.  `rewindEraseM_cleanCfg` and
`counterMachine_first` (`PVNP/GateMachine.lean`) provide the rewind, first-halt
and erase machinery once such a handoff exists, and `seqM`/`CleanRun.comp`
(`PVNP/CleanRun.lean`) chain the phases; but no such handoff machine is built
here, so `G1CleanTarget` is not claimed.  The mismatch is recorded rather than
faked.
-/

/-- Tape `0` is never moved by the parse machine. -/
theorem g1ParseM_inputs0 (t : Nat) (c : Config 2 g1ParseM) :
    (run g1ParseM t c).inputs 0 = c.inputs 0 := by
  induction t with
  | zero => rfl
  | succ n ih =>
      show (stepCfg g1ParseM (run g1ParseM n c)).inputs 0 = c.inputs 0
      simp only [stepCfg]
      rw [g1ParseM_dir0]
      show InTape.move ((run g1ParseM n c).inputs 0) Dir.N = c.inputs 0
      rw [InTape.move_Nt]
      exact ih

/-! ### Axiom footprints -/

#print axioms g1ParseM_absorbing
#print axioms g1ParseM_inputs0
#print axioms g1ParseM_simulates
#print axioms g1ParseM_run_from_header
#print axioms g1ParseM_run_after_header
#print axioms g1ParseM_run_after_header_G1
#print axioms run_leaf
#print axioms run_parse_not_ok
#print axioms run_parse_gate_ok
#print axioms run_compl_true
#print axioms run_compl_false
#print axioms leaf_run
#print axioms push_work
#print axioms pop_work
#print axioms peek_restore

end PVNP
