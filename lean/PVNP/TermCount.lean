/-
A term-delimited gate counter: `termCountM`.

`countGateM` (`PVNP/GateCount.lean`) emits one `true` per gate token, but it
folds greedily over the whole tape: it does not know where the first circuit
term ends, so it would also count the trailing `table`.  This file builds the
missing delimiter.

The machine reads the tags of `encC` from tape `1` and keeps **two** unary
counters on the single work tape, laid out head-first as

  `left = replicate p true ++ [false] ++ replicate g true`

where `p` is the number of *pending slots* (the sum of the arity stack) and `g`
is the number of gate tokens seen so far, behind a `false` marker.  Slot ops
happen at the head (`p ± 1`); a gate token additionally drives a content-guided
round trip across the marker to increment `g` (the two-region layout of
`PVNP/GateBudgetMarked.lean`, traversed with the write-back discipline of
`stackM_peek_run`).

Per token the machine

1. reads the token tag (`inp i` / `not` / `and` / `or`) from tape 1, advancing
   the head exactly `|tokBits t|` cells;
2. pops one slot (`p ↦ p-1`) and pushes `tokArity t` slots (`p ↦ p+arity`);
3. on a gate token, increments `g` by the marker round trip;
4. probes `p`: if `p = 0` the first complete term is over and the machine halts
   (accepting) with `left = replicate g true`; otherwise it restores the layout
   and loops.

Starting at `p = 1`, the pending count reaches zero exactly at the end of the
first complete term (the usual "proper prefixes of a tree prefix-code have a
pending slot" fact), so the machine stops right after `encC C` and leaves the
trailing bits unconsumed.  The final unary run has length
`countGate (encTokList C) = C.numGates`.

This file proves the whole one-token kernel exactly: `read_inp`/`read_not`/
`read_and`/`read_or` consume a token's bits, `pop_*`/`push*`/`check_*` are the
slot ops, `gateInc` is the marker round trip in `2·p + 2·g + 5` steps, and
`token_inp_cont`/`token_inp_halt`/`token_not`/`token_and`/`token_or` compose
them into exact one-token cycles (see the `token_*` lemmas for the exact step
counts).  The structural assembly over the token tree (`C`-induction) is proved: `fuelC` is the
opaque step count, `fuelC_cont` composes one term's continuation from any slot count `p ≥ 2`,
`fuelC_halt` handles the final term at `p = 1`, and `termCountM_encC` / `termCountM_encC_countGate`
give the list-level theorem — from `encC C ++ rest` at position 0 with `SW 1 0 r c`, the machine
halts accepting at state 23 with tape 1 after `encC C` and `work.left = replicate C.numGates true`.
The continuation carries the scratch index existentially (`∃ r', SW (p-1) (g + numGates) r' …`)
because `moveR` off an empty right region floors at zero; the final theorem depends only on
`work.left`, so this is harmless.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateCount`
(bringing the token layer, `encC_eq_encToks`, `numGates_eq_countGate`, and the
tape-stack lemmas from `PVNP/GateParse.lean`).
-/
import PVNP.GateCount

namespace PVNP

open Tseitin

set_option maxHeartbeats 4000000

/-! ## The transition

States:
* `0` read first tag bit; `1` input-index loop; `2` second bit; `3` third bit;
* `4,5` pop (input); `6,7` pop (not); `8,9` pop (and); `10,11` pop (or);
* `12` push one slot; `13,14` push two slots;
* `15..19` the gate-increment round trip;
* `20,21` the post-token probe;
* `23` halt-accept; `24` halt-reject;
* `25,26` initialisation.
-/

/-- Transition of the term counter.  Exactly one step writes the work cell and
moves the work head, and (in the reading states) moves tape `1` right. -/
def tcStep (q : Fin 27) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 27 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 =>
      match σ 1 with
      | none       => ((24 : Fin 27), false, Dir.N, fun _ => Dir.N)
      | some false => ((1 : Fin 27), false, Dir.N, dir1R)
      | some true  => ((2 : Fin 27), false, Dir.N, dir1R)
  | 1 =>
      match σ 1 with
      | none       => ((4 : Fin 27), false, Dir.N, fun _ => Dir.N)
      | some false => ((4 : Fin 27), false, Dir.N, dir1R)
      | some true  => ((1 : Fin 27), false, Dir.N, dir1R)
  | 2 =>
      match σ 1 with
      | none       => ((24 : Fin 27), false, Dir.N, fun _ => Dir.N)
      | some false => ((6 : Fin 27), false, Dir.N, dir1R)
      | some true  => ((3 : Fin 27), false, Dir.N, dir1R)
  | 3 =>
      match σ 1 with
      | none       => ((24 : Fin 27), false, Dir.N, fun _ => Dir.N)
      | some false => ((8 : Fin 27), false, Dir.N, dir1R)
      | some true  => ((10 : Fin 27), false, Dir.N, dir1R)
  | 4  => ((5 : Fin 27), false, Dir.L, fun _ => Dir.N)
  | 5  => (if w then (20 : Fin 27) else (24 : Fin 27), false, Dir.N, fun _ => Dir.N)
  | 6  => ((7 : Fin 27), false, Dir.L, fun _ => Dir.N)
  | 7  => (if w then (12 : Fin 27) else (24 : Fin 27), false, Dir.N, fun _ => Dir.N)
  | 8  => ((9 : Fin 27), false, Dir.L, fun _ => Dir.N)
  | 9  => (if w then (13 : Fin 27) else (24 : Fin 27), false, Dir.N, fun _ => Dir.N)
  | 10 => ((11 : Fin 27), false, Dir.L, fun _ => Dir.N)
  | 11 => (if w then (13 : Fin 27) else (24 : Fin 27), false, Dir.N, fun _ => Dir.N)
  | 12 => ((15 : Fin 27), true, Dir.R, fun _ => Dir.N)
  | 13 => ((14 : Fin 27), true, Dir.R, fun _ => Dir.N)
  | 14 => ((15 : Fin 27), true, Dir.R, fun _ => Dir.N)
  | 15 => ((16 : Fin 27), false, Dir.L, fun _ => Dir.N)
  | 16 => (if w then (16 : Fin 27) else (17 : Fin 27), w, Dir.L, fun _ => Dir.N)
  | 17 => (if w then (17 : Fin 27) else (18 : Fin 27), true,
            (if w then Dir.L else Dir.R), fun _ => Dir.N)
  | 18 => (if w then (18 : Fin 27) else (19 : Fin 27), w, Dir.R, fun _ => Dir.N)
  | 19 => (if w then (19 : Fin 27) else (20 : Fin 27), w,
            (if w then Dir.R else Dir.N), fun _ => Dir.N)
  | 20 => ((21 : Fin 27), false, Dir.L, fun _ => Dir.N)
  | 21 => (if w then (0 : Fin 27) else (23 : Fin 27), if w then true else false,
            (if w then Dir.R else Dir.N), fun _ => Dir.N)
  | 23 => ((23 : Fin 27), false, Dir.N, fun _ => Dir.N)
  | 24 => ((24 : Fin 27), false, Dir.N, fun _ => Dir.N)
  | 25 => ((26 : Fin 27), false, Dir.R, fun _ => Dir.N)
  | 26 => ((0 : Fin 27), true, Dir.R, fun _ => Dir.N)
  | _  => ((24 : Fin 27), false, Dir.N, fun _ => Dir.N)

/-- The term-delimited gate counter. -/
abbrev termCountM : Machine 2 where
  Q      := 27
  start  := (25 : Fin 27)
  isHalt q := decide (q.val = 23 ∨ q.val = 24)
  accept q := decide (q.val = 23)
  step q σ w := tcStep q σ w

/-! ## The work-tape invariant

`SW p g r` is the two-region layout: `p` slot trues at the head, a `false`
marker, `g` gate trues, and `r` blank scratch cells to the right. -/
def SW (p g r : Nat) (c : Config 2 termCountM) : Prop :=
  c.work.left = List.replicate p true ++ [false] ++ List.replicate g true ∧
    c.work.cell = false ∧
    c.work.right = List.replicate r false

/-! ## Basic tape and arithmetic lemmas -/

@[simp] theorem Tape.write_false_false (l : List Bool) (r : List Bool) :
    Tape.write { left := l, cell := false, right := r } false
      = { left := l, cell := false, right := r } := rfl

@[simp] theorem Tape.write_true_true (l : List Bool) (r : List Bool) :
    Tape.write { left := l, cell := true, right := r } true
      = { left := l, cell := true, right := r } := rfl

theorem Tape.write_eq_self (t : Tape) : Tape.write t t.cell = t := by
  cases t with
  | mk l c r => cases c <;> rfl

@[simp] theorem InTape.move_N (t : InTape) : t.move Dir.N = t := rfl

@[simp] theorem fun_move_N (f : Fin 2 → InTape) :
    (fun i => (f i).move Dir.N) = f := by funext i; rfl

theorem sw_left {p g r : Nat} {c : Config 2 termCountM} (h : SW p g r c) :
    c.work.left = List.replicate p true ++ [false] ++ List.replicate g true := h.1

theorem sw_cell {p g r : Nat} {c : Config 2 termCountM} (h : SW p g r c) :
    c.work.cell = false := h.2.1

theorem sw_right {p g r : Nat} {c : Config 2 termCountM} (h : SW p g r c) :
    c.work.right = List.replicate r false := h.2.2

/-- Reading the cell one left of the head. -/
theorem left_head_true {p g : Nat} (hp : 0 < p) :
    (List.replicate p true ++ [false] ++ List.replicate g true).headD false = true := by
  rw [show p = (p - 1) + 1 by omega, List.replicate_succ]
  rfl

theorem left_head_false_zero (g : Nat) :
    (List.replicate 0 true ++ [false] ++ List.replicate g true).headD false = false := by
  simp

theorem tail_succ_run {p g : Nat} :
    (List.replicate (p + 1) true ++ [false] ++ List.replicate g true).tail
      = List.replicate p true ++ [false] ++ List.replicate g true := by
  rw [List.replicate_succ]; rfl

theorem tail_zero_run (g : Nat) :
    (List.replicate 0 true ++ [false] ++ List.replicate g true).tail
      = List.replicate g true := by
  simp

theorem right_tail_pad (r : Nat) :
    (List.replicate r false).tail = List.replicate (r - 1) false := by
  cases r with
  | zero => rfl
  | succ r => rw [List.replicate_succ]; simp

/-- Prepend a slot true at the head. -/
theorem replicate_cons_true (p g : Nat) :
    true :: (List.replicate p true ++ [false] ++ List.replicate g true)
      = List.replicate (p + 1) true ++ [false] ++ List.replicate g true := by
  rw [List.replicate_succ, List.cons_append, List.cons_append]

/-! ## Absorption -/

theorem termCountM_absorbing : Absorbing termCountM := by
  intro q σ w hq
  have hq' : q.val = 23 ∨ q.val = 24 := by
    have := hq; simp only [termCountM, decide_eq_true_eq] at this; exact this
  rcases hq' with h | h
  · have hq23 : q = (23 : Fin 27) := Fin.ext h
    subst hq23
    show (tcStep (23 : Fin 27) σ w).1 = (23 : Fin 27)
    rfl
  · have hq24 : q = (24 : Fin 27) := Fin.ext h
    subst hq24
    show (tcStep (24 : Fin 27) σ w).1 = (24 : Fin 27)
    rfl

/-! ## One-step unfolding -/

theorem stepCfg_state (c : Config 2 termCountM) :
    stepCfg termCountM c =
      let s := tcStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      { state := s.1
        inputs := fun i => InTape.move (c.inputs i) (s.2.2.2 i)
        work := Tape.move (Tape.write c.work s.2.1) s.2.2.1 } := by
  unfold stepCfg
  rfl


/-- Literal-state value lemmas for the reading states (the branch inspects the
tape-1 symbol). -/
theorem tcStep_0 (σ : Fin 2 → Option Bool) (w : Bool) :
    tcStep (0 : Fin 27) σ w =
      (match σ 1 with
       | none => ((24 : Fin 27), false, Dir.N, fun _ => Dir.N)
       | some false => ((1 : Fin 27), false, Dir.N, dir1R)
       | some true => ((2 : Fin 27), false, Dir.N, dir1R)) := rfl

theorem tcStep_1 (σ : Fin 2 → Option Bool) (w : Bool) :
    tcStep (1 : Fin 27) σ w =
      (match σ 1 with
       | none => ((4 : Fin 27), false, Dir.N, fun _ => Dir.N)
       | some false => ((4 : Fin 27), false, Dir.N, dir1R)
       | some true => ((1 : Fin 27), false, Dir.N, dir1R)) := rfl

theorem tcStep_2 (σ : Fin 2 → Option Bool) (w : Bool) :
    tcStep (2 : Fin 27) σ w =
      (match σ 1 with
       | none => ((24 : Fin 27), false, Dir.N, fun _ => Dir.N)
       | some false => ((6 : Fin 27), false, Dir.N, dir1R)
       | some true => ((3 : Fin 27), false, Dir.N, dir1R)) := rfl

theorem tcStep_3 (σ : Fin 2 → Option Bool) (w : Bool) :
    tcStep (3 : Fin 27) σ w =
      (match σ 1 with
       | none => ((24 : Fin 27), false, Dir.N, fun _ => Dir.N)
       | some false => ((8 : Fin 27), false, Dir.N, dir1R)
       | some true => ((10 : Fin 27), false, Dir.N, dir1R)) := rfl

/-! ## One-step descriptions by state -/

theorem stepCfg_0_false (c : Config 2 termCountM) (hc : c.state = (0 : Fin 27))
    (h : InTape.read (c.inputs 1) = some false) :
    stepCfg termCountM c =
      { state := (1 : Fin 27), inputs := fun i => InTape.move (c.inputs i) (dir1R i),
        work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc, tcStep_0]; simp [h]

theorem stepCfg_0_true (c : Config 2 termCountM) (hc : c.state = (0 : Fin 27))
    (h : InTape.read (c.inputs 1) = some true) :
    stepCfg termCountM c =
      { state := (2 : Fin 27), inputs := fun i => InTape.move (c.inputs i) (dir1R i),
        work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc, tcStep_0]; simp [h]

theorem stepCfg_1_true (c : Config 2 termCountM) (hc : c.state = (1 : Fin 27))
    (h : InTape.read (c.inputs 1) = some true) :
    stepCfg termCountM c =
      { state := (1 : Fin 27), inputs := fun i => InTape.move (c.inputs i) (dir1R i),
        work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc, tcStep_1]; simp [h]

theorem stepCfg_1_false (c : Config 2 termCountM) (hc : c.state = (1 : Fin 27))
    (h : InTape.read (c.inputs 1) = some false) :
    stepCfg termCountM c =
      { state := (4 : Fin 27), inputs := fun i => InTape.move (c.inputs i) (dir1R i),
        work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc, tcStep_1]; simp [h]

theorem stepCfg_2_false (c : Config 2 termCountM) (hc : c.state = (2 : Fin 27))
    (h : InTape.read (c.inputs 1) = some false) :
    stepCfg termCountM c =
      { state := (6 : Fin 27), inputs := fun i => InTape.move (c.inputs i) (dir1R i),
        work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc, tcStep_2]; simp [h]

theorem stepCfg_2_true (c : Config 2 termCountM) (hc : c.state = (2 : Fin 27))
    (h : InTape.read (c.inputs 1) = some true) :
    stepCfg termCountM c =
      { state := (3 : Fin 27), inputs := fun i => InTape.move (c.inputs i) (dir1R i),
        work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc, tcStep_2]; simp [h]

theorem stepCfg_3_false (c : Config 2 termCountM) (hc : c.state = (3 : Fin 27))
    (h : InTape.read (c.inputs 1) = some false) :
    stepCfg termCountM c =
      { state := (8 : Fin 27), inputs := fun i => InTape.move (c.inputs i) (dir1R i),
        work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc, tcStep_3]; simp [h]

theorem stepCfg_3_true (c : Config 2 termCountM) (hc : c.state = (3 : Fin 27))
    (h : InTape.read (c.inputs 1) = some true) :
    stepCfg termCountM c =
      { state := (10 : Fin 27), inputs := fun i => InTape.move (c.inputs i) (dir1R i),
        work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc, tcStep_3]; simp [h]

theorem stepCfg_4 (c : Config 2 termCountM) (hc : c.state = (4 : Fin 27)) :
    stepCfg termCountM c =
      { state := (5 : Fin 27), inputs := c.inputs,
        work := Tape.move (Tape.write c.work false) Dir.L } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_5 (c : Config 2 termCountM) (hc : c.state = (5 : Fin 27)) :
    stepCfg termCountM c =
      { state := (if c.work.cell then (20 : Fin 27) else (24 : Fin 27)),
        inputs := c.inputs, work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_6 (c : Config 2 termCountM) (hc : c.state = (6 : Fin 27)) :
    stepCfg termCountM c =
      { state := (7 : Fin 27), inputs := c.inputs,
        work := Tape.move (Tape.write c.work false) Dir.L } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_7 (c : Config 2 termCountM) (hc : c.state = (7 : Fin 27)) :
    stepCfg termCountM c =
      { state := (if c.work.cell then (12 : Fin 27) else (24 : Fin 27)),
        inputs := c.inputs, work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_8 (c : Config 2 termCountM) (hc : c.state = (8 : Fin 27)) :
    stepCfg termCountM c =
      { state := (9 : Fin 27), inputs := c.inputs,
        work := Tape.move (Tape.write c.work false) Dir.L } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_9 (c : Config 2 termCountM) (hc : c.state = (9 : Fin 27)) :
    stepCfg termCountM c =
      { state := (if c.work.cell then (13 : Fin 27) else (24 : Fin 27)),
        inputs := c.inputs, work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_10 (c : Config 2 termCountM) (hc : c.state = (10 : Fin 27)) :
    stepCfg termCountM c =
      { state := (11 : Fin 27), inputs := c.inputs,
        work := Tape.move (Tape.write c.work false) Dir.L } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_11 (c : Config 2 termCountM) (hc : c.state = (11 : Fin 27)) :
    stepCfg termCountM c =
      { state := (if c.work.cell then (13 : Fin 27) else (24 : Fin 27)),
        inputs := c.inputs, work := Tape.move (Tape.write c.work false) Dir.N } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_12 (c : Config 2 termCountM) (hc : c.state = (12 : Fin 27)) :
    stepCfg termCountM c =
      { state := (15 : Fin 27), inputs := c.inputs,
        work := Tape.move (Tape.write c.work true) Dir.R } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_13 (c : Config 2 termCountM) (hc : c.state = (13 : Fin 27)) :
    stepCfg termCountM c =
      { state := (14 : Fin 27), inputs := c.inputs,
        work := Tape.move (Tape.write c.work true) Dir.R } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_14 (c : Config 2 termCountM) (hc : c.state = (14 : Fin 27)) :
    stepCfg termCountM c =
      { state := (15 : Fin 27), inputs := c.inputs,
        work := Tape.move (Tape.write c.work true) Dir.R } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_15 (c : Config 2 termCountM) (hc : c.state = (15 : Fin 27)) :
    stepCfg termCountM c =
      { state := (16 : Fin 27), inputs := c.inputs,
        work := Tape.move (Tape.write c.work false) Dir.L } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_16 (c : Config 2 termCountM) (hc : c.state = (16 : Fin 27)) :
    stepCfg termCountM c =
      { state := (if c.work.cell then (16 : Fin 27) else (17 : Fin 27)),
        inputs := c.inputs,
        work := Tape.move (Tape.write c.work c.work.cell) Dir.L } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_17 (c : Config 2 termCountM) (hc : c.state = (17 : Fin 27)) :
    stepCfg termCountM c =
      { state := (if c.work.cell then (17 : Fin 27) else (18 : Fin 27)),
        inputs := c.inputs,
        work := Tape.move (Tape.write c.work true) (if c.work.cell then Dir.L else Dir.R) } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_18 (c : Config 2 termCountM) (hc : c.state = (18 : Fin 27)) :
    stepCfg termCountM c =
      { state := (if c.work.cell then (18 : Fin 27) else (19 : Fin 27)),
        inputs := c.inputs,
        work := Tape.move (Tape.write c.work c.work.cell) Dir.R } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_19 (c : Config 2 termCountM) (hc : c.state = (19 : Fin 27)) :
    stepCfg termCountM c =
      { state := (if c.work.cell then (19 : Fin 27) else (20 : Fin 27)),
        inputs := c.inputs,
        work := Tape.move (Tape.write c.work c.work.cell)
          (if c.work.cell then Dir.R else Dir.N) } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_20 (c : Config 2 termCountM) (hc : c.state = (20 : Fin 27)) :
    stepCfg termCountM c =
      { state := (21 : Fin 27), inputs := c.inputs,
        work := Tape.move (Tape.write c.work false) Dir.L } := by
  rw [stepCfg_state, hc]; rfl

theorem stepCfg_21 (c : Config 2 termCountM) (hc : c.state = (21 : Fin 27)) :
    stepCfg termCountM c =
      { state := (if c.work.cell then (0 : Fin 27) else (23 : Fin 27)),
        inputs := c.inputs,
        work := Tape.move (Tape.write c.work (if c.work.cell then true else false))
          (if c.work.cell then Dir.R else Dir.N) } := by
  rw [stepCfg_state, hc]; rfl

theorem tail_run_pos {p g : Nat} (hp : 0 < p) :
    (List.replicate p true ++ [false] ++ List.replicate g true).tail
      = List.replicate (p - 1) true ++ [false] ++ List.replicate g true := by
  rw [show p = (p - 1) + 1 by omega, List.replicate_succ]; rfl

theorem replicate_false_cons (r : Nat) :
    false :: List.replicate r false = List.replicate (r + 1) false := by
  rw [List.replicate_succ]

/-! ## Pop: one slot consumed

A pop is two steps at the head: `(false, L)` removes the innermost slot true and
parks it as the cell, then `(false, N)` clears the cell.  The pending count
drops by one and one scratch blank is added to the right.  Each token type has
its own entry/middle state pair; the effect is identical. -/

theorem pop_inp (c : Config 2 termCountM) (hc : c.state = (4 : Fin 27))
    {p g r : Nat} (h : SW p g r c) (hp : 1 ≤ p) :
    (run termCountM 2 c).state = (20 : Fin 27) ∧
    SW (p - 1) g (r + 1) (run termCountM 2 c) ∧
    (run termCountM 2 c).inputs = c.inputs := by
  obtain ⟨hwl, hwc, hwr⟩ := h
  have hp0 : 0 < p := by omega
  -- step 1 to state 5
  have hw1 : (run termCountM 1 c).work
      = { left := List.replicate (p - 1) true ++ [false] ++ List.replicate g true
          cell := true, right := List.replicate (r + 1) false } := by
    show (stepCfg termCountM c).work = _; rw [stepCfg_4 c hc]
    simp only [Tape.move, Tape.moveL, Tape.write, hwl, hwc, hwr]
    rw [tail_run_pos hp0, replicate_false_cons, left_head_true hp0]
  have hst1 : (run termCountM 1 c).state = (5 : Fin 27) := by
    show (stepCfg termCountM c).state = _; rw [stepCfg_4 c hc]
  have hin1 : (run termCountM 1 c).inputs = c.inputs := by
    show (stepCfg termCountM c).inputs = _; rw [stepCfg_4 c hc]
  -- step 2 to state 20
  have hrun : run termCountM 2 c = stepCfg termCountM (run termCountM 1 c) := rfl
  have hs2 := stepCfg_5 (run termCountM 1 c) hst1
  have hcell1 : (run termCountM 1 c).work.cell = true := by rw [hw1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun, hs2, hcell1]; simp
  · rw [hrun, hs2, hcell1]
    refine ⟨?_, ?_, ?_⟩
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).left
          = List.replicate (p - 1) true ++ [false] ++ List.replicate g true
      rw [hw1]; simp [Tape.move, Tape.write]
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).cell = false
      rw [hw1]; simp [Tape.move, Tape.write]
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).right
          = List.replicate (r + 1) false
      rw [hw1]; simp [Tape.move, Tape.write]
  · rw [hrun, hs2, hcell1]
    simp only [Tape.move, Tape.write]
    -- inputs are unchanged in step 2
    show (run termCountM 1 c).inputs = c.inputs
    exact hin1

theorem pop_not (c : Config 2 termCountM) (hc : c.state = (6 : Fin 27))
    {p g r : Nat} (h : SW p g r c) (hp : 1 ≤ p) :
    (run termCountM 2 c).state = (12 : Fin 27) ∧
    SW (p - 1) g (r + 1) (run termCountM 2 c) ∧
    (run termCountM 2 c).inputs = c.inputs := by
  obtain ⟨hwl, hwc, hwr⟩ := h
  have hp0 : 0 < p := by omega
  -- step 1 to state 5
  have hw1 : (run termCountM 1 c).work
      = { left := List.replicate (p - 1) true ++ [false] ++ List.replicate g true
          cell := true, right := List.replicate (r + 1) false } := by
    show (stepCfg termCountM c).work = _; rw [stepCfg_6 c hc]
    simp only [Tape.move, Tape.moveL, Tape.write, hwl, hwc, hwr]
    rw [tail_run_pos hp0, replicate_false_cons, left_head_true hp0]
  have hst1 : (run termCountM 1 c).state = (7 : Fin 27) := by
    show (stepCfg termCountM c).state = _; rw [stepCfg_6 c hc]
  have hin1 : (run termCountM 1 c).inputs = c.inputs := by
    show (stepCfg termCountM c).inputs = _; rw [stepCfg_6 c hc]
  -- step 2 to state 20
  have hrun : run termCountM 2 c = stepCfg termCountM (run termCountM 1 c) := rfl
  have hs2 := stepCfg_7 (run termCountM 1 c) hst1
  have hcell1 : (run termCountM 1 c).work.cell = true := by rw [hw1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun, hs2, hcell1]; simp
  · rw [hrun, hs2, hcell1]
    refine ⟨?_, ?_, ?_⟩
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).left
          = List.replicate (p - 1) true ++ [false] ++ List.replicate g true
      rw [hw1]; simp [Tape.move, Tape.write]
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).cell = false
      rw [hw1]; simp [Tape.move, Tape.write]
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).right
          = List.replicate (r + 1) false
      rw [hw1]; simp [Tape.move, Tape.write]
  · rw [hrun, hs2, hcell1]
    simp only [Tape.move, Tape.write]
    -- inputs are unchanged in step 2
    show (run termCountM 1 c).inputs = c.inputs
    exact hin1

theorem pop_and (c : Config 2 termCountM) (hc : c.state = (8 : Fin 27))
    {p g r : Nat} (h : SW p g r c) (hp : 1 ≤ p) :
    (run termCountM 2 c).state = (13 : Fin 27) ∧
    SW (p - 1) g (r + 1) (run termCountM 2 c) ∧
    (run termCountM 2 c).inputs = c.inputs := by
  obtain ⟨hwl, hwc, hwr⟩ := h
  have hp0 : 0 < p := by omega
  -- step 1 to state 5
  have hw1 : (run termCountM 1 c).work
      = { left := List.replicate (p - 1) true ++ [false] ++ List.replicate g true
          cell := true, right := List.replicate (r + 1) false } := by
    show (stepCfg termCountM c).work = _; rw [stepCfg_8 c hc]
    simp only [Tape.move, Tape.moveL, Tape.write, hwl, hwc, hwr]
    rw [tail_run_pos hp0, replicate_false_cons, left_head_true hp0]
  have hst1 : (run termCountM 1 c).state = (9 : Fin 27) := by
    show (stepCfg termCountM c).state = _; rw [stepCfg_8 c hc]
  have hin1 : (run termCountM 1 c).inputs = c.inputs := by
    show (stepCfg termCountM c).inputs = _; rw [stepCfg_8 c hc]
  -- step 2 to state 20
  have hrun : run termCountM 2 c = stepCfg termCountM (run termCountM 1 c) := rfl
  have hs2 := stepCfg_9 (run termCountM 1 c) hst1
  have hcell1 : (run termCountM 1 c).work.cell = true := by rw [hw1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun, hs2, hcell1]; simp
  · rw [hrun, hs2, hcell1]
    refine ⟨?_, ?_, ?_⟩
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).left
          = List.replicate (p - 1) true ++ [false] ++ List.replicate g true
      rw [hw1]; simp [Tape.move, Tape.write]
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).cell = false
      rw [hw1]; simp [Tape.move, Tape.write]
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).right
          = List.replicate (r + 1) false
      rw [hw1]; simp [Tape.move, Tape.write]
  · rw [hrun, hs2, hcell1]
    simp only [Tape.move, Tape.write]
    -- inputs are unchanged in step 2
    show (run termCountM 1 c).inputs = c.inputs
    exact hin1

theorem pop_or (c : Config 2 termCountM) (hc : c.state = (10 : Fin 27))
    {p g r : Nat} (h : SW p g r c) (hp : 1 ≤ p) :
    (run termCountM 2 c).state = (13 : Fin 27) ∧
    SW (p - 1) g (r + 1) (run termCountM 2 c) ∧
    (run termCountM 2 c).inputs = c.inputs := by
  obtain ⟨hwl, hwc, hwr⟩ := h
  have hp0 : 0 < p := by omega
  -- step 1 to state 5
  have hw1 : (run termCountM 1 c).work
      = { left := List.replicate (p - 1) true ++ [false] ++ List.replicate g true
          cell := true, right := List.replicate (r + 1) false } := by
    show (stepCfg termCountM c).work = _; rw [stepCfg_10 c hc]
    simp only [Tape.move, Tape.moveL, Tape.write, hwl, hwc, hwr]
    rw [tail_run_pos hp0, replicate_false_cons, left_head_true hp0]
  have hst1 : (run termCountM 1 c).state = (11 : Fin 27) := by
    show (stepCfg termCountM c).state = _; rw [stepCfg_10 c hc]
  have hin1 : (run termCountM 1 c).inputs = c.inputs := by
    show (stepCfg termCountM c).inputs = _; rw [stepCfg_10 c hc]
  -- step 2 to state 20
  have hrun : run termCountM 2 c = stepCfg termCountM (run termCountM 1 c) := rfl
  have hs2 := stepCfg_11 (run termCountM 1 c) hst1
  have hcell1 : (run termCountM 1 c).work.cell = true := by rw [hw1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun, hs2, hcell1]; simp
  · rw [hrun, hs2, hcell1]
    refine ⟨?_, ?_, ?_⟩
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).left
          = List.replicate (p - 1) true ++ [false] ++ List.replicate g true
      rw [hw1]; simp [Tape.move, Tape.write]
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).cell = false
      rw [hw1]; simp [Tape.move, Tape.write]
    · show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).right
          = List.replicate (r + 1) false
      rw [hw1]; simp [Tape.move, Tape.write]
  · rw [hrun, hs2, hcell1]
    simp only [Tape.move, Tape.write]
    -- inputs are unchanged in step 2
    show (run termCountM 1 c).inputs = c.inputs
    exact hin1

/-! ## Push: one slot added at the head

A push is one step `(true, R)`: a slot true is prepended and the head steps
right, consuming one scratch blank. -/

/-! ## Push lemmas for the concrete push states -/

theorem push1 (c : Config 2 termCountM) (hc : c.state = (12 : Fin 27))
    {p g r : Nat} (h : SW p g r c) :
    (run termCountM 1 c).state = (15 : Fin 27) ∧
    SW (p + 1) g (r - 1) (run termCountM 1 c) ∧
    (run termCountM 1 c).inputs = c.inputs := by
  obtain ⟨hwl, hwc, hwr⟩ := h
  have hs := stepCfg_12 c hc
  refine ⟨?_, ?_, ?_⟩
  · show (stepCfg termCountM c).state = _; rw [hs]
  · rw [show run termCountM 1 c = stepCfg termCountM c from rfl, hs]
    refine ⟨?_, ?_, ?_⟩
    · show (Tape.move (Tape.write c.work true) Dir.R).left
          = List.replicate (p + 1) true ++ [false] ++ List.replicate g true
      simp only [Tape.move, Tape.moveR, Tape.write, hwl]
      rw [replicate_cons_true]
    · show (Tape.move (Tape.write c.work true) Dir.R).cell = false
      simp only [Tape.move, Tape.moveR, Tape.write, hwr]
      -- headD false of replicate (r) false
      cases r with
      | zero => rfl
      | succ r => rw [List.replicate_succ]; rfl
    · show (Tape.move (Tape.write c.work true) Dir.R).right = List.replicate (r - 1) false
      simp only [Tape.move, Tape.moveR, Tape.write, hwr, right_tail_pad]
  · show (stepCfg termCountM c).inputs = _; rw [hs]

theorem push2a (c : Config 2 termCountM) (hc : c.state = (13 : Fin 27))
    {p g r : Nat} (h : SW p g r c) :
    (run termCountM 1 c).state = (14 : Fin 27) ∧
    SW (p + 1) g (r - 1) (run termCountM 1 c) ∧
    (run termCountM 1 c).inputs = c.inputs := by
  obtain ⟨hwl, hwc, hwr⟩ := h
  have hs := stepCfg_13 c hc
  refine ⟨?_, ?_, ?_⟩
  · show (stepCfg termCountM c).state = _; rw [hs]
  · rw [show run termCountM 1 c = stepCfg termCountM c from rfl, hs]
    refine ⟨?_, ?_, ?_⟩
    · show (Tape.move (Tape.write c.work true) Dir.R).left
          = List.replicate (p + 1) true ++ [false] ++ List.replicate g true
      simp only [Tape.move, Tape.moveR, Tape.write, hwl]
      rw [replicate_cons_true]
    · show (Tape.move (Tape.write c.work true) Dir.R).cell = false
      simp only [Tape.move, Tape.moveR, Tape.write, hwr]
      cases r with
      | zero => rfl
      | succ r => rw [List.replicate_succ]; rfl
    · show (Tape.move (Tape.write c.work true) Dir.R).right = List.replicate (r - 1) false
      simp only [Tape.move, Tape.moveR, Tape.write, hwr, right_tail_pad]
  · show (stepCfg termCountM c).inputs = _; rw [hs]

theorem push2b (c : Config 2 termCountM) (hc : c.state = (14 : Fin 27))
    {p g r : Nat} (h : SW p g r c) :
    (run termCountM 1 c).state = (15 : Fin 27) ∧
    SW (p + 1) g (r - 1) (run termCountM 1 c) ∧
    (run termCountM 1 c).inputs = c.inputs := by
  obtain ⟨hwl, hwc, hwr⟩ := h
  have hs := stepCfg_14 c hc
  refine ⟨?_, ?_, ?_⟩
  · show (stepCfg termCountM c).state = _; rw [hs]
  · rw [show run termCountM 1 c = stepCfg termCountM c from rfl, hs]
    refine ⟨?_, ?_, ?_⟩
    · show (Tape.move (Tape.write c.work true) Dir.R).left
          = List.replicate (p + 1) true ++ [false] ++ List.replicate g true
      simp only [Tape.move, Tape.moveR, Tape.write, hwl]
      rw [replicate_cons_true]
    · show (Tape.move (Tape.write c.work true) Dir.R).cell = false
      simp only [Tape.move, Tape.moveR, Tape.write, hwr]
      cases r with
      | zero => rfl
      | succ r => rw [List.replicate_succ]; rfl
    · show (Tape.move (Tape.write c.work true) Dir.R).right = List.replicate (r - 1) false
      simp only [Tape.move, Tape.moveR, Tape.write, hwr, right_tail_pad]
  · show (stepCfg termCountM c).inputs = _; rw [hs]

/-! ## The post-token probe

State `20` probes the pending count by stepping onto `left[0]`: a slot true
(`p > 0`) is restored and the machine loops to state `0`; the marker (`p = 0`)
leaves `left = replicate g true` behind and halts accepting. -/

theorem check_pos (c : Config 2 termCountM) (hc : c.state = (20 : Fin 27))
    {p g r : Nat} (h : SW p g r c) (hp : 1 ≤ p) :
    (run termCountM 2 c).state = (0 : Fin 27) ∧
    SW p g r (run termCountM 2 c) ∧
    (run termCountM 2 c).inputs = c.inputs := by
  obtain ⟨hwl, hwc, hwr⟩ := h
  have hp0 : 0 < p := by omega
  have hw1 : (run termCountM 1 c).work
      = { left := List.replicate (p - 1) true ++ [false] ++ List.replicate g true
          cell := true, right := List.replicate (r + 1) false } := by
    show (stepCfg termCountM c).work = _; rw [stepCfg_20 c hc]
    simp only [Tape.move, Tape.moveL, Tape.write, hwl, hwr]
    rw [tail_run_pos hp0, replicate_false_cons, left_head_true hp0]
  have hst1 : (run termCountM 1 c).state = (21 : Fin 27) := by
    show (stepCfg termCountM c).state = _; rw [stepCfg_20 c hc]
  have hin1 : (run termCountM 1 c).inputs = c.inputs := by
    show (stepCfg termCountM c).inputs = _; rw [stepCfg_20 c hc]
  have hrun : run termCountM 2 c = stepCfg termCountM (run termCountM 1 c) := rfl
  have hcell1 : (run termCountM 1 c).work.cell = true := by rw [hw1]
  have hs2 := stepCfg_21 (run termCountM 1 c) hst1
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun, hs2, hcell1]; simp
  · rw [hrun, hs2, hcell1]
    refine ⟨?_, ?_, ?_⟩
    · show (Tape.move (Tape.write (run termCountM 1 c).work true) Dir.R).left
          = List.replicate p true ++ [false] ++ List.replicate g true
      rw [hw1]; simp only [Tape.move, Tape.moveR, Tape.write]
      rw [replicate_cons_true, show p - 1 + 1 = p by omega]
    · show (Tape.move (Tape.write (run termCountM 1 c).work true) Dir.R).cell = false
      rw [hw1]; simp only [Tape.move, Tape.moveR, Tape.write]
      cases r with
      | zero => rfl
      | succ r => rw [List.replicate_succ]; rfl
    · show (Tape.move (Tape.write (run termCountM 1 c).work true) Dir.R).right
          = List.replicate r false
      rw [hw1]; simp only [Tape.move, Tape.moveR, Tape.write]
      cases r with
      | zero => rfl
      | succ r => rw [List.replicate_succ]; rfl
  · rw [hrun, hs2, hcell1]
    simp only [Tape.move, Tape.write]
    show (run termCountM 1 c).inputs = c.inputs
    exact hin1

theorem check_zero (c : Config 2 termCountM) (hc : c.state = (20 : Fin 27))
    {g r : Nat} (h : SW 0 g r c) :
    (run termCountM 2 c).state = (23 : Fin 27) ∧
    (run termCountM 2 c).work.left = List.replicate g true ∧
    termCountM.isHalt (run termCountM 2 c).state = true ∧
    termCountM.accept (run termCountM 2 c).state = true ∧
    (run termCountM 2 c).inputs = c.inputs := by
  obtain ⟨hwl, hwc, hwr⟩ := h
  have hwl' : c.work.left = false :: List.replicate g true := by rw [hwl]; simp
  have hw1 : (run termCountM 1 c).work
      = { left := List.replicate g true
          cell := false, right := List.replicate (r + 1) false } := by
    show (stepCfg termCountM c).work = _; rw [stepCfg_20 c hc]
    simp only [Tape.move, Tape.moveL, Tape.write, hwl', hwr]
    rw [replicate_false_cons]
    rfl
  have hst1 : (run termCountM 1 c).state = (21 : Fin 27) := by
    show (stepCfg termCountM c).state = _; rw [stepCfg_20 c hc]
  have hin1 : (run termCountM 1 c).inputs = c.inputs := by
    show (stepCfg termCountM c).inputs = _; rw [stepCfg_20 c hc]
  have hrun : run termCountM 2 c = stepCfg termCountM (run termCountM 1 c) := rfl
  have hcell1 : (run termCountM 1 c).work.cell = false := by rw [hw1]
  have hs2 := stepCfg_21 (run termCountM 1 c) hst1
  have hw2 : (run termCountM 2 c).work.left = List.replicate g true := by
    rw [hrun, hs2, hcell1]
    show (Tape.move (Tape.write (run termCountM 1 c).work false) Dir.N).left = _
    rw [hw1]; simp [Tape.move, Tape.write]
  refine ⟨?_, hw2, ?_, ?_, ?_⟩
  · rw [hrun, hs2, hcell1]; simp
  · rw [hrun, hs2, hcell1]; simp [termCountM]; decide
  · rw [hrun, hs2, hcell1]; simp [termCountM]; decide
  · rw [hrun, hs2, hcell1]
    simp only [Tape.move, Tape.write]
    show (run termCountM 1 c).inputs = c.inputs
    exact hin1

/-! ## Initialisation

From the blank work tape the two initialisation steps lay down `p = 1` with no
gates: `left = [true, false]`. -/

theorem tc_init_run (c : Config 2 termCountM) (hc : c.state = (25 : Fin 27))
    (hwl : c.work.left = []) (hwc : c.work.cell = false) (hwr : c.work.right = []) :
    (run termCountM 2 c).state = (0 : Fin 27) ∧
    (run termCountM 2 c).inputs = c.inputs ∧
    SW 1 0 0 (run termCountM 2 c) := by
  have hs1 : tcStep (25 : Fin 27) (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((26 : Fin 27), false, Dir.R, fun _ => Dir.N) := rfl
  have h1 : stepCfg termCountM c
      = { state := (26 : Fin 27), inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.R } := by
    rw [stepCfg_state, hc, hs1]
    simp
  have hst1 : (run termCountM 1 c).state = (26 : Fin 27) := by
    show (stepCfg termCountM c).state = _; rw [h1]
  have hin1 : (run termCountM 1 c).inputs = c.inputs := by
    show (stepCfg termCountM c).inputs = _; rw [h1]
  have hw1 : (run termCountM 1 c).work
      = { left := [false], cell := false, right := [] } := by
    show (stepCfg termCountM c).work = _; rw [h1]
    simp [Tape.move, Tape.moveR, Tape.write, hwl, hwr]
  have hs2 : tcStep (26 : Fin 27) (fun i => InTape.read ((run termCountM 1 c).inputs i))
        (run termCountM 1 c).work.cell
      = ((0 : Fin 27), true, Dir.R, fun _ => Dir.N) := rfl
  have h2 : stepCfg termCountM (run termCountM 1 c)
      = { state := (0 : Fin 27), inputs := c.inputs,
          work := Tape.move (Tape.write (run termCountM 1 c).work true) Dir.R } := by
    rw [stepCfg_state, hst1, hs2, hin1]
    simp
  have hrun : run termCountM 2 c = stepCfg termCountM (run termCountM 1 c) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun, h2]
  · rw [hrun, h2]
  · rw [hrun, h2]
    refine ⟨?_, ?_, ?_⟩
    · show (Tape.move (Tape.write (run termCountM 1 c).work true) Dir.R).left
          = List.replicate 1 true ++ [false] ++ List.replicate 0 true
      rw [hw1]; simp [Tape.move, Tape.moveR, Tape.write]
    · show (Tape.move (Tape.write (run termCountM 1 c).work true) Dir.R).cell = false
      rw [hw1]; simp [Tape.move, Tape.moveR, Tape.write]
    · show (Tape.move (Tape.write (run termCountM 1 c).work true) Dir.R).right = List.replicate 0 false
      rw [hw1]; simp [Tape.move, Tape.moveR, Tape.write]

/-! ### Gate-count increment: the marker round trip

On a gate token the machine increments the gate run by traversing the marker.
The traversal is content-guided: it walks left over the slot run, passes the
marker, walks to the end of the gate run, writes one new gate true, and walks
back.  We package it as five phases (`gateA0`, `gateA1`, `scan17`, `scan18`,
`scan19`), each a short loop whose invariant is stated with an explicit
accumulator list. -/

/-! #### List helpers -/

theorem rep_cons_R (m : Nat) (R : BinStr) :
    List.replicate m true ++ true :: R = List.replicate (m + 1) true ++ R := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ, List.cons_append, ih]
      rw [show List.replicate (m + 1 + 1) true ++ R
            = true :: (List.replicate (m + 1) true ++ R) from by
            rw [List.replicate_succ, List.cons_append]]

theorem rep_head_succ (m : Nat) (R : BinStr) :
    (List.replicate (m + 1) true ++ R).headD false = true := by
  rw [List.replicate_succ, List.cons_append]; rfl

theorem rep_tail_succ (m : Nat) (R : BinStr) :
    (List.replicate (m + 1) true ++ R).tail = List.replicate m true ++ R := by
  rw [List.replicate_succ, List.cons_append]; rfl

/-! #### Step helpers at the four scan states -/

theorem step16_t (c : Config 2 termCountM) (hc : c.state = (16 : Fin 27))
    (h : c.work.cell = true) :
    stepCfg termCountM c = ⟨(16 : Fin 27), c.inputs,
      Tape.move (Tape.write c.work true) Dir.L⟩ := by
  rw [stepCfg_16 c hc]; simp [h]

theorem step16_f (c : Config 2 termCountM) (hc : c.state = (16 : Fin 27))
    (h : c.work.cell = false) :
    stepCfg termCountM c = ⟨(17 : Fin 27), c.inputs,
      Tape.move (Tape.write c.work false) Dir.L⟩ := by
  rw [stepCfg_16 c hc]; simp [h]

theorem step17_t (c : Config 2 termCountM) (hc : c.state = (17 : Fin 27))
    (h : c.work.cell = true) :
    stepCfg termCountM c = ⟨(17 : Fin 27), c.inputs,
      Tape.move (Tape.write c.work true) Dir.L⟩ := by
  rw [stepCfg_17 c hc]; simp [h]

theorem step17_f (c : Config 2 termCountM) (hc : c.state = (17 : Fin 27))
    (h : c.work.cell = false) :
    stepCfg termCountM c = ⟨(18 : Fin 27), c.inputs,
      Tape.move (Tape.write c.work true) Dir.R⟩ := by
  rw [stepCfg_17 c hc]; simp [h]

theorem step18_t (c : Config 2 termCountM) (hc : c.state = (18 : Fin 27))
    (h : c.work.cell = true) :
    stepCfg termCountM c = ⟨(18 : Fin 27), c.inputs,
      Tape.move (Tape.write c.work true) Dir.R⟩ := by
  rw [stepCfg_18 c hc]; simp [h]

theorem step18_f (c : Config 2 termCountM) (hc : c.state = (18 : Fin 27))
    (h : c.work.cell = false) :
    stepCfg termCountM c = ⟨(19 : Fin 27), c.inputs,
      Tape.move (Tape.write c.work false) Dir.R⟩ := by
  rw [stepCfg_18 c hc]; simp [h]

theorem step19_t (c : Config 2 termCountM) (hc : c.state = (19 : Fin 27))
    (h : c.work.cell = true) :
    stepCfg termCountM c = ⟨(19 : Fin 27), c.inputs,
      Tape.move (Tape.write c.work true) Dir.R⟩ := by
  rw [stepCfg_19 c hc]; simp [h]

theorem step19_f (c : Config 2 termCountM) (hc : c.state = (19 : Fin 27))
    (h : c.work.cell = false) :
    stepCfg termCountM c = ⟨(20 : Fin 27), c.inputs,
      Tape.move (Tape.write c.work false) Dir.N⟩ := by
  rw [stepCfg_19 c hc]; simp [h]

/-! #### Packaged one-step effects -/

theorem s16t (c : Config 2 termCountM) (hst : c.state = (16 : Fin 27))
    (h : c.work.cell = true) :
    (stepCfg termCountM c).state = (16 : Fin 27) ∧
    (stepCfg termCountM c).work.left = c.work.left.tail ∧
    (stepCfg termCountM c).work.cell = c.work.left.headD false ∧
    (stepCfg termCountM c).work.right = true :: c.work.right ∧
    (stepCfg termCountM c).inputs = c.inputs := by
  rw [step16_t c hst h]; simp [Tape.move, Tape.moveL, Tape.write]

theorem s16f (c : Config 2 termCountM) (hst : c.state = (16 : Fin 27))
    (h : c.work.cell = false) :
    (stepCfg termCountM c).state = (17 : Fin 27) ∧
    (stepCfg termCountM c).work.left = c.work.left.tail ∧
    (stepCfg termCountM c).work.cell = c.work.left.headD false ∧
    (stepCfg termCountM c).work.right = false :: c.work.right ∧
    (stepCfg termCountM c).inputs = c.inputs := by
  rw [step16_f c hst h]; simp [Tape.move, Tape.moveL, Tape.write]

theorem s17t (c : Config 2 termCountM) (hst : c.state = (17 : Fin 27))
    (h : c.work.cell = true) :
    (stepCfg termCountM c).state = (17 : Fin 27) ∧
    (stepCfg termCountM c).work.left = c.work.left.tail ∧
    (stepCfg termCountM c).work.cell = c.work.left.headD false ∧
    (stepCfg termCountM c).work.right = true :: c.work.right ∧
    (stepCfg termCountM c).inputs = c.inputs := by
  rw [step17_t c hst h]; simp [Tape.move, Tape.moveL, Tape.write]

theorem s17f (c : Config 2 termCountM) (hst : c.state = (17 : Fin 27))
    (h : c.work.cell = false) :
    (stepCfg termCountM c).state = (18 : Fin 27) ∧
    (stepCfg termCountM c).work.left = true :: c.work.left ∧
    (stepCfg termCountM c).work.cell = c.work.right.headD false ∧
    (stepCfg termCountM c).work.right = c.work.right.tail ∧
    (stepCfg termCountM c).inputs = c.inputs := by
  rw [step17_f c hst h]; simp [Tape.move, Tape.moveR, Tape.write]

theorem s18t (c : Config 2 termCountM) (hst : c.state = (18 : Fin 27))
    (h : c.work.cell = true) :
    (stepCfg termCountM c).state = (18 : Fin 27) ∧
    (stepCfg termCountM c).work.left = true :: c.work.left ∧
    (stepCfg termCountM c).work.cell = c.work.right.headD false ∧
    (stepCfg termCountM c).work.right = c.work.right.tail ∧
    (stepCfg termCountM c).inputs = c.inputs := by
  rw [step18_t c hst h]; simp [Tape.move, Tape.moveR, Tape.write]

theorem s18f (c : Config 2 termCountM) (hst : c.state = (18 : Fin 27))
    (h : c.work.cell = false) :
    (stepCfg termCountM c).state = (19 : Fin 27) ∧
    (stepCfg termCountM c).work.left = false :: c.work.left ∧
    (stepCfg termCountM c).work.cell = c.work.right.headD false ∧
    (stepCfg termCountM c).work.right = c.work.right.tail ∧
    (stepCfg termCountM c).inputs = c.inputs := by
  rw [step18_f c hst h]; simp [Tape.move, Tape.moveR, Tape.write]

theorem s19t (c : Config 2 termCountM) (hst : c.state = (19 : Fin 27))
    (h : c.work.cell = true) :
    (stepCfg termCountM c).state = (19 : Fin 27) ∧
    (stepCfg termCountM c).work.left = true :: c.work.left ∧
    (stepCfg termCountM c).work.cell = c.work.right.headD false ∧
    (stepCfg termCountM c).work.right = c.work.right.tail ∧
    (stepCfg termCountM c).inputs = c.inputs := by
  rw [step19_t c hst h]; simp [Tape.move, Tape.moveR, Tape.write]

theorem s19f (c : Config 2 termCountM) (hst : c.state = (19 : Fin 27))
    (h : c.work.cell = false) :
    (stepCfg termCountM c).state = (20 : Fin 27) ∧
    (stepCfg termCountM c).work.left = c.work.left ∧
    (stepCfg termCountM c).work.cell = false ∧
    (stepCfg termCountM c).work.right = c.work.right ∧
    (stepCfg termCountM c).inputs = c.inputs := by
  rw [step19_f c hst h]; simp [Tape.move, Tape.write]

/-! #### Phase 1: cross the slot run and pass the marker (state 16) -/

theorem scan16 (q : Nat) (X Racc : BinStr) (c : Config 2 termCountM) (hq : 1 ≤ q)
    (hst : c.state = (16 : Fin 27))
    (hcell : c.work.cell = true)
    (hl : c.work.left = List.replicate (q - 1) true ++ false :: X)
    (hr : c.work.right = Racc) :
    (run termCountM (q + 1) c).state = (17 : Fin 27) ∧
    (run termCountM (q + 1) c).work.left = X.tail ∧
    (run termCountM (q + 1) c).work.cell = X.headD false ∧
    (run termCountM (q + 1) c).work.right = false :: (List.replicate q true ++ Racc) ∧
    (run termCountM (q + 1) c).inputs = c.inputs := by
  induction q generalizing X Racc c with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero =>
          have hl1 : c.work.left = false :: X := by rw [hl]; simp
          obtain ⟨d1st, d1l, d1c, d1r, d1i⟩ := s16t c hst hcell
          have d1l' : (stepCfg termCountM c).work.left = X := by simp [d1l, hl1]
          have d1c' : (stepCfg termCountM c).work.cell = false := by simp [d1c, hl1]
          have d1r' : (stepCfg termCountM c).work.right = true :: Racc := by simp [d1r, hr]
          obtain ⟨d2st, d2l, d2c, d2r, d2i⟩ := s16f (stepCfg termCountM c) d1st d1c'
          have hrun : run termCountM ((Nat.succ 0) + 1) c
              = stepCfg termCountM (stepCfg termCountM c) := rfl
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hrun]; exact d2st
          · rw [hrun, d2l, d1l']
          · rw [hrun, d2c, d1l']
          · rw [hrun, d2r, d1r']; rfl
          · rw [hrun, d2i, d1i]
      | succ m =>
          -- q = (m+1)+1
          have hsub : ((m + 1) + 1) - 1 = m + 1 := by omega
          have hl' : c.work.left = List.replicate (m + 1) true ++ false :: X := by
            rw [hl, hsub]
          obtain ⟨d1st, d1l, d1c, d1r, d1i⟩ := s16t c hst hcell
          have d1l' : (stepCfg termCountM c).work.left
              = List.replicate m true ++ false :: X := by
            rw [d1l, hl', rep_tail_succ]
          have d1c' : (stepCfg termCountM c).work.cell = true := by
            rw [d1c, hl', rep_head_succ]
          have d1r' : (stepCfg termCountM c).work.right = true :: Racc := by rw [d1r, hr]
          have hpre : (stepCfg termCountM c).work.left
              = List.replicate ((m + 1) - 1) true ++ false :: X := by
            simpa using d1l'
          obtain ⟨hst2, hl2, hc2, hr2, hin2⟩ :=
            ih X (true :: Racc) (stepCfg termCountM c) (by omega) d1st d1c' hpre d1r'
          have hrun : run termCountM (((m + 1) + 1) + 1) c
              = run termCountM ((m + 1) + 1) (stepCfg termCountM c) := by
            rw [show ((m + 1) + 1) + 1 = 1 + ((m + 1) + 1) by omega, run_add]; rfl
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hrun]; exact hst2
          · rw [hrun]; exact hl2
          · rw [hrun]; exact hc2
          · rw [hrun, hr2]; rw [rep_cons_R]
          · rw [hrun, hin2, d1i]

theorem rep_tail_only (m : Nat) :
    (List.replicate (m + 1) true).tail = List.replicate m true := by
  rw [List.replicate_succ]; rfl

theorem rep_head_only (m : Nat) :
    (List.replicate (m + 1) true).headD false = true := by
  rw [List.replicate_succ]; rfl

theorem tail_run_pos2 {a : Nat} (X : BinStr) (ha : 0 < a) :
    (List.replicate a true ++ false :: X).tail
      = List.replicate (a - 1) true ++ false :: X := by
  rw [show a = (a - 1) + 1 by omega, List.replicate_succ]; rfl

theorem head_run2 {a : Nat} (X : BinStr) (ha : 0 < a) :
    (List.replicate a true ++ false :: X).headD false = true := by
  rw [show a = (a - 1) + 1 by omega, List.replicate_succ]; rfl

theorem rep_true_cons (k : Nat) (X : BinStr) :
    true :: (List.replicate k true ++ X) = List.replicate (k + 1) true ++ X := by
  rw [List.replicate_succ, List.cons_append]

/-! #### Phase 2: cross the gate run and insert a gate true (state 17) -/

theorem scan17 (g : Nat) (Racc : BinStr) (c : Config 2 termCountM)
    (hst : c.state = (17 : Fin 27))
    (hl : c.work.left = (List.replicate g true).tail)
    (hcell : c.work.cell = (List.replicate g true).headD false)
    (hr : c.work.right = Racc) :
    (run termCountM (g + 1) c).state = (18 : Fin 27) ∧
    (run termCountM (g + 1) c).work.left = [true] ∧
    (run termCountM (g + 1) c).work.cell = (List.replicate g true ++ Racc).headD false ∧
    (run termCountM (g + 1) c).work.right = (List.replicate g true ++ Racc).tail ∧
    (run termCountM (g + 1) c).inputs = c.inputs := by
  induction g generalizing Racc c with
  | zero =>
      have hl0 : c.work.left = [] := by rw [hl]; rfl
      have hc0 : c.work.cell = false := by rw [hcell]; rfl
      obtain ⟨d1st, d1l, d1c, d1r, d1i⟩ := s17f c hst hc0
      have hrun : run termCountM (0 + 1) c = stepCfg termCountM c := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact d1st
      · rw [hrun, d1l, hl0]
      · rw [hrun, d1c, hr]; rfl
      · rw [hrun, d1r, hr]; rfl
      · rw [hrun]; exact d1i
  | succ m ih =>
      have hl' : c.work.left = List.replicate m true := by
        rw [hl, rep_tail_only]
      have hc' : c.work.cell = true := by rw [hcell, rep_head_only]
      obtain ⟨d1st, d1l, d1c, d1r, d1i⟩ := s17t c hst hc'
      have d1l' : (stepCfg termCountM c).work.left = (List.replicate m true).tail := by
        rw [d1l, hl']
      have d1c' : (stepCfg termCountM c).work.cell = (List.replicate m true).headD false := by
        rw [d1c, hl']
      have d1r' : (stepCfg termCountM c).work.right = true :: Racc := by rw [d1r, hr]
      obtain ⟨hst2, hl2, hc2, hr2, hin2⟩ :=
        ih (true :: Racc) (stepCfg termCountM c) d1st d1l' d1c' d1r'
      have hrun : run termCountM ((m + 1) + 1) c
          = run termCountM (m + 1) (stepCfg termCountM c) := by
        rw [show (m + 1) + 1 = 1 + (m + 1) by omega, run_add]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact hst2
      · rw [hrun]; exact hl2
      · rw [hrun, hc2, rep_cons_R]
      · rw [hrun, hr2, rep_cons_R]
      · rw [hrun, hin2, d1i]

/-! #### Phase 3: cross the gate run back and pass the marker (state 18) -/

theorem scan18 (a : Nat) (L0 Z : BinStr) (c : Config 2 termCountM)
    (hst : c.state = (18 : Fin 27))
    (hl : c.work.left = L0)
    (hcell : c.work.cell = (List.replicate a true ++ false :: Z).headD false)
    (hr : c.work.right = (List.replicate a true ++ false :: Z).tail) :
    (run termCountM (a + 1) c).state = (19 : Fin 27) ∧
    (run termCountM (a + 1) c).work.left = false :: (List.replicate a true ++ L0) ∧
    (run termCountM (a + 1) c).work.cell = Z.headD false ∧
    (run termCountM (a + 1) c).work.right = Z.tail ∧
    (run termCountM (a + 1) c).inputs = c.inputs := by
  induction a generalizing L0 c with
  | zero =>
      have hc0 : c.work.cell = false := by rw [hcell]; rfl
      have hr0 : c.work.right = Z := by rw [hr]; rfl
      obtain ⟨d1st, d1l, d1c, d1r, d1i⟩ := s18f c hst hc0
      have hrun : run termCountM (0 + 1) c = stepCfg termCountM c := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact d1st
      · rw [hrun, d1l, hl]; rfl
      · rw [hrun, d1c, hr0]
      · rw [hrun, d1r, hr0]
      · rw [hrun]; exact d1i
  | succ m ih =>
      have hc' : c.work.cell = true := by rw [hcell, rep_head_succ]
      have hr' : c.work.right = List.replicate m true ++ false :: Z := by
        rw [hr, rep_tail_succ]
      obtain ⟨d1st, d1l, d1c, d1r, d1i⟩ := s18t c hst hc'
      have d1l' : (stepCfg termCountM c).work.left = true :: L0 := by rw [d1l, hl]
      have d1c' : (stepCfg termCountM c).work.cell
          = (List.replicate m true ++ false :: Z).headD false := by rw [d1c, hr']
      have d1r' : (stepCfg termCountM c).work.right
          = (List.replicate m true ++ false :: Z).tail := by rw [d1r, hr']
      obtain ⟨hst2, hl2, hc2, hr2, hin2⟩ :=
        ih (true :: L0) (stepCfg termCountM c) d1st d1l' d1c' d1r'
      have hrun : run termCountM ((m + 1) + 1) c
          = run termCountM (m + 1) (stepCfg termCountM c) := by
        rw [show (m + 1) + 1 = 1 + (m + 1) by omega, run_add]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact hst2
      · rw [hrun, hl2, rep_cons_R]
      · rw [hrun]; exact hc2
      · rw [hrun]; exact hr2
      · rw [hrun, hin2, d1i]

/-! #### Phase 4: cross the slot run back to the home cell (state 19) -/

theorem scan19 (a k r : Nat) (S : BinStr) (c : Config 2 termCountM)
    (hst : c.state = (19 : Fin 27))
    (hl : c.work.left = List.replicate k true ++ S)
    (hcell : c.work.cell
      = (List.replicate a true ++ false :: List.replicate r false).headD false)
    (hr : c.work.right = (List.replicate a true ++ false :: List.replicate r false).tail) :
    (run termCountM (a + 1) c).state = (20 : Fin 27) ∧
    (run termCountM (a + 1) c).work.left = List.replicate (k + a) true ++ S ∧
    (run termCountM (a + 1) c).work.cell = false ∧
    (run termCountM (a + 1) c).work.right = List.replicate r false ∧
    (run termCountM (a + 1) c).inputs = c.inputs := by
  induction a generalizing k c with
  | zero =>
      have hc0 : c.work.cell = false := by rw [hcell]; rfl
      have hr0 : c.work.right = List.replicate r false := by rw [hr]; rfl
      obtain ⟨d1st, d1l, d1c, d1r, d1i⟩ := s19f c hst hc0
      have hrun : run termCountM (0 + 1) c = stepCfg termCountM c := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact d1st
      · rw [hrun, d1l, hl]; rw [show k + 0 = k by omega]
      · rw [hrun]; exact d1c
      · rw [hrun, d1r, hr0]
      · rw [hrun]; exact d1i
  | succ m ih =>
      have hc' : c.work.cell = true := by rw [hcell, rep_head_succ]
      have hr' : c.work.right = List.replicate m true ++ false :: List.replicate r false := by
        rw [hr, rep_tail_succ]
      obtain ⟨d1st, d1l, d1c, d1r, d1i⟩ := s19t c hst hc'
      have d1l' : (stepCfg termCountM c).work.left = List.replicate (k + 1) true ++ S := by
        rw [d1l, hl, rep_true_cons]
      have d1c' : (stepCfg termCountM c).work.cell
          = (List.replicate m true ++ false :: List.replicate r false).headD false := by
        rw [d1c, hr']
      have d1r' : (stepCfg termCountM c).work.right
          = (List.replicate m true ++ false :: List.replicate r false).tail := by
        rw [d1r, hr']
      obtain ⟨hst2, hl2, hc2, hr2, hin2⟩ :=
        ih (k + 1) (stepCfg termCountM c) d1st d1l' d1c' d1r'
      have hrun : run termCountM ((m + 1) + 1) c
          = run termCountM (m + 1) (stepCfg termCountM c) := by
        rw [show (m + 1) + 1 = 1 + (m + 1) by omega, run_add]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact hst2
      · rw [hrun, hl2]; rw [show k + (m + 1) = (k + 1) + m by omega]
      · rw [hrun]; exact hc2
      · rw [hrun]; exact hr2
      · rw [hrun, hin2, d1i]

/-! #### Entry and the first leftward scan (states 15 then 16) -/

theorem gateA0 (c : Config 2 termCountM) (hc : c.state = (15 : Fin 27))
    {p g r : Nat} (h : SW p g r c) :
    (run termCountM 1 c).state = (16 : Fin 27) ∧
    (run termCountM 1 c).work.left
      = (List.replicate p true ++ false :: List.replicate g true).tail ∧
    (run termCountM 1 c).work.cell
      = (List.replicate p true ++ false :: List.replicate g true).headD false ∧
    (run termCountM 1 c).work.right = false :: List.replicate r false ∧
    (run termCountM 1 c).inputs = c.inputs := by
  obtain ⟨hwl, hwc, hwr⟩ := h
  have hsl : c.work.left = List.replicate p true ++ false :: List.replicate g true := by
    rw [hwl]; simp
  have hs := stepCfg_15 c hc
  have hrw : run termCountM 1 c = stepCfg termCountM c := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrw, hs]
  · rw [hrw, hs]; simp only [Tape.move, Tape.moveL, Tape.write, hsl]
  · rw [hrw, hs]; simp only [Tape.move, Tape.moveL, Tape.write, hsl]
  · rw [hrw, hs]; simp only [Tape.move, Tape.moveL, Tape.write, hwc, hwr]
  · rw [hrw, hs]

theorem gateA1 (c : Config 2 termCountM) (hc : c.state = (16 : Fin 27))
    {p g r : Nat}
    (hl : c.work.left = (List.replicate p true ++ false :: List.replicate g true).tail)
    (hcell : c.work.cell = (List.replicate p true ++ false :: List.replicate g true).headD false)
    (hr : c.work.right = false :: List.replicate r false) :
    (run termCountM (p + 1) c).state = (17 : Fin 27) ∧
    (run termCountM (p + 1) c).work.left = (List.replicate g true).tail ∧
    (run termCountM (p + 1) c).work.cell = (List.replicate g true).headD false ∧
    (run termCountM (p + 1) c).work.right
      = false :: (List.replicate p true ++ false :: List.replicate r false) ∧
    (run termCountM (p + 1) c).inputs = c.inputs := by
  cases p with
  | zero =>
      have hl0 : c.work.left = List.replicate g true := by rw [hl]; rfl
      have hc0 : c.work.cell = false := by rw [hcell]; rfl
      obtain ⟨d1st, d1l, d1c, d1r, d1i⟩ := s16f c hc hc0
      have hrw : run termCountM (0 + 1) c = stepCfg termCountM c := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hrw]; exact d1st
      · rw [hrw, d1l, hl0]
      · rw [hrw, d1c, hl0]
      · rw [hrw, d1r, hr]; rfl
      · rw [hrw]; exact d1i
  | succ m =>
      have hp : 0 < m + 1 := by omega
      have hl' : c.work.left
          = List.replicate ((m + 1) - 1) true ++ false :: List.replicate g true := by
        rw [hl, tail_run_pos2 (List.replicate g true) hp]
      have hc' : c.work.cell = true := by rw [hcell, head_run2 (List.replicate g true) hp]
      obtain ⟨hst2, hl2, hc2, hr2, hin2⟩ :=
        scan16 (m + 1) (List.replicate g true) (false :: List.replicate r false) c
          (by omega) hc hc' hl' hr
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [show m + 1 + 1 = (m + 1) + 1 by omega]; exact hst2
      · exact hl2
      · exact hc2
      · exact hr2
      · exact hin2

/-! #### The whole gate increment -/

theorem gateInc (c : Config 2 termCountM) (hc : c.state = (15 : Fin 27))
    {p g r : Nat} (h : SW p g r c) :
    (run termCountM (2 * p + 2 * g + 5) c).state = (20 : Fin 27) ∧
    SW p (g + 1) r (run termCountM (2 * p + 2 * g + 5) c) ∧
    (run termCountM (2 * p + 2 * g + 5) c).inputs = c.inputs := by
  obtain ⟨a0st, a0l, a0c, a0r, a0i⟩ := gateA0 c hc h
  have d1in : (stepCfg termCountM c).inputs = c.inputs := a0i
  -- d1 := stepCfg c (state 16 invariant)
  have a1 := gateA1 (stepCfg termCountM c) a0st a0l a0c a0r
  -- d2 := run (p+1) d1 (state 17 invariant), then scan17 with accumulator
  have s17 := scan17 g (false :: (List.replicate p true ++ false :: List.replicate r false))
    (run termCountM (p + 1) (stepCfg termCountM c))
    a1.1 a1.2.1 a1.2.2.1 a1.2.2.2.1
  -- d3 := run (g+1) d2 (state 18 invariant), then scan18
  have s18 := scan18 g [true] (List.replicate p true ++ false :: List.replicate r false)
    (run termCountM (g + 1) (run termCountM (p + 1) (stepCfg termCountM c)))
    s17.1 s17.2.1 s17.2.2.1 s17.2.2.2.1
  have hS : false :: (List.replicate g true ++ [true])
      = false :: List.replicate (g + 1) true := by rw [rep_cons_R, List.append_nil]
  -- d4 := run (g+1) d3 (state 19 invariant), then scan19
  have s19 := scan19 p 0 r (false :: List.replicate (g + 1) true)
    (run termCountM (g + 1) (run termCountM (g + 1)
      (run termCountM (p + 1) (stepCfg termCountM c))))
    s18.1 (by rw [s18.2.1, hS]; simp) s18.2.2.1 s18.2.2.2.1
  have hT : 2 * p + 2 * g + 5 = 1 + ((p + 1) + ((g + 1) + ((g + 1) + (p + 1)))) := by
    omega
  have hchain : run termCountM (2 * p + 2 * g + 5) c
      = run termCountM (p + 1) (run termCountM (g + 1) (run termCountM (g + 1)
          (run termCountM (p + 1) (stepCfg termCountM c)))) := by
    rw [hT, run_add, run_add, run_add, run_add]
    rw [show run termCountM 1 c = stepCfg termCountM c from rfl]
  refine ⟨?_, ?_, ?_⟩
  · rw [hchain]; exact s19.1
  · rw [hchain]
    refine ⟨?_, ?_, ?_⟩
    · rw [s19.2.1]; rw [show 0 + p = p by omega]; simp
    · exact s19.2.2.1
    · exact s19.2.2.2.1
  · rw [hchain, s19.2.2.2.2, s18.2.2.2.2, s17.2.2.2.2, a1.2.2.2.2, d1in]

/-! ## Reading a token's bits (states 0--3)

The reading phase only moves tape `1` right (one cell per bit) and writes
`false` into the already-blank work cell, so it preserves the work layout and
advances the tape-`1` position without changing its data.  We track the data
and position of tape `1` separately. -/

/-- One reading step: tape `1` advances one cell, tape `0` is fixed, the work
layout is untouched. -/
theorem read_one (c : Config 2 termCountM) (k' : Fin 27)
    (hstep : stepCfg termCountM c
      = ⟨k', (fun i => InTape.move (c.inputs i) (dir1R i)),
          Tape.move (Tape.write c.work false) Dir.N⟩)
    {p g r : Nat} (hsw : SW p g r c) :
    (stepCfg termCountM c).state = k' ∧
    (stepCfg termCountM c).inputs 0 = c.inputs 0 ∧
    ((stepCfg termCountM c).inputs 1).data = (c.inputs 1).data ∧
    ((stepCfg termCountM c).inputs 1).pos = (c.inputs 1).pos + 1 ∧
    SW p g r (stepCfg termCountM c) := by
  rw [hstep]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [dir1R_zero]
  · show (((c.inputs 1).move (dir1R 1)).data) = (c.inputs 1).data
    simp [dir1R_one, InTape.move, InTape.moveR]
  · show (((c.inputs 1).move (dir1R 1)).pos) = (c.inputs 1).pos + 1
    simp [dir1R_one, InTape.move, InTape.moveR]
  · obtain ⟨hwl, hwc, hwr⟩ := hsw
    refine ⟨?_, ?_, ?_⟩ <;> simp [Tape.move, Tape.write, hwl, hwc, hwr]

/-- The bit of tape `1` at offset `pos + k`, given the data prefix form. -/
theorem bit_at {c : Config 2 termCountM} {pre suf X : BinStr} (j : Nat)
    (hd : (c.inputs 1).data = pre ++ X ++ suf) (hp : (c.inputs 1).pos = pre.length + j)
    (k : Nat) (hk : j + k < X.length) :
    (c.inputs 1).data[(c.inputs 1).pos + k]? = X[j + k]? := by
  rw [hd, hp]
  rw [show pre.length + j + k = pre.length + (j + k) by omega]
  exact read_mid pre X suf (j + k) hk

theorem read_not (pre suf : BinStr) (p g r : Nat) (c : Config 2 termCountM)
    (hst : c.state = (0 : Fin 27))
    (hd : (c.inputs 1).data = pre ++ tokBits UCTok.not ++ suf)
    (hp : (c.inputs 1).pos = pre.length)
    (hsw : SW p g r c) :
    (run termCountM 2 c).state = (6 : Fin 27) ∧
    ((run termCountM 2 c).inputs 1).data = (c.inputs 1).data ∧
    ((run termCountM 2 c).inputs 1).pos = (c.inputs 1).pos + 2 ∧
    SW p g r (run termCountM 2 c) ∧
    (run termCountM 2 c).inputs 0 = c.inputs 0 := by
  have hr0 : InTape.read (c.inputs 1) = some true := by
    have hb := bit_at 0 hd hp 0 (by simp [tokBits]); simpa [InTape.read, tokBits] using hb
  obtain ⟨d1st, d1in0, d1da, d1po, d1sw⟩ := read_one c (2 : Fin 27) (stepCfg_0_true c hst hr0) hsw
  have d1hd : ((stepCfg termCountM c).inputs 1).data = pre ++ tokBits UCTok.not ++ suf := by
    rw [d1da]; exact hd
  have d1hp : ((stepCfg termCountM c).inputs 1).pos = pre.length + 1 := by rw [d1po, hp]
  have hr1 : InTape.read ((stepCfg termCountM c).inputs 1) = some false := by
    have hb := bit_at 1 d1hd d1hp 0 (by simp [tokBits])
    simpa [InTape.read, tokBits] using hb
  obtain ⟨d2st, d2in0, d2da, d2po, d2sw⟩ :=
    read_one (stepCfg termCountM c) (6 : Fin 27) (stepCfg_2_false (stepCfg termCountM c) d1st hr1) d1sw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (run termCountM 2 c).state = 6
    rw [show run termCountM 2 c = stepCfg termCountM (stepCfg termCountM c) from rfl]; exact d2st
  · rw [show run termCountM 2 c = stepCfg termCountM (stepCfg termCountM c) from rfl, d2da, d1da]
  · rw [show run termCountM 2 c = stepCfg termCountM (stepCfg termCountM c) from rfl, d2po, d1po]
  · show SW p g r (run termCountM 2 c)
    rw [show run termCountM 2 c = stepCfg termCountM (stepCfg termCountM c) from rfl]; exact d2sw
  · rw [show run termCountM 2 c = stepCfg termCountM (stepCfg termCountM c) from rfl, d2in0, d1in0]

theorem read_and (pre suf : BinStr) (p g r : Nat) (c : Config 2 termCountM)
    (hst : c.state = (0 : Fin 27))
    (hd : (c.inputs 1).data = pre ++ tokBits UCTok.and ++ suf)
    (hp : (c.inputs 1).pos = pre.length)
    (hsw : SW p g r c) :
    (run termCountM 3 c).state = (8 : Fin 27) ∧
    ((run termCountM 3 c).inputs 1).data = (c.inputs 1).data ∧
    ((run termCountM 3 c).inputs 1).pos = (c.inputs 1).pos + 3 ∧
    SW p g r (run termCountM 3 c) ∧
    (run termCountM 3 c).inputs 0 = c.inputs 0 := by
  have hr0 : InTape.read (c.inputs 1) = some true := by
    have hb := bit_at 0 hd hp 0 (by simp [tokBits]); simpa [InTape.read, tokBits] using hb
  obtain ⟨d1st, d1in0, d1da, d1po, d1sw⟩ := read_one c (2 : Fin 27) (stepCfg_0_true c hst hr0) hsw
  have d1hd : ((stepCfg termCountM c).inputs 1).data = pre ++ tokBits UCTok.and ++ suf := by rw [d1da]; exact hd
  have d1hp : ((stepCfg termCountM c).inputs 1).pos = pre.length + 1 := by rw [d1po, hp]
  have hr1 : InTape.read ((stepCfg termCountM c).inputs 1) = some true := by
    have hb := bit_at 1 d1hd d1hp 0 (by simp [tokBits])
    simpa [InTape.read, tokBits] using hb
  obtain ⟨d2st, d2in0, d2da, d2po, d2sw⟩ :=
    read_one (stepCfg termCountM c) (3 : Fin 27) (stepCfg_2_true (stepCfg termCountM c) d1st hr1) d1sw
  have d2hd : ((stepCfg termCountM (stepCfg termCountM c)).inputs 1).data = pre ++ tokBits UCTok.and ++ suf := by rw [d2da]; exact d1hd
  have d2hp : ((stepCfg termCountM (stepCfg termCountM c)).inputs 1).pos = pre.length + 2 := by rw [d2po, d1hp]
  have hr2 : InTape.read ((stepCfg termCountM (stepCfg termCountM c)).inputs 1) = some false := by
    have hb := bit_at 2 d2hd d2hp 0 (by simp [tokBits])
    simpa [InTape.read, tokBits] using hb
  obtain ⟨d3st, d3in0, d3da, d3po, d3sw⟩ :=
    read_one (stepCfg termCountM (stepCfg termCountM c)) (8 : Fin 27)
      (stepCfg_3_false (stepCfg termCountM (stepCfg termCountM c)) d2st hr2) d2sw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (run termCountM 3 c).state = 8
    rw [show run termCountM 3 c = stepCfg termCountM (stepCfg termCountM (stepCfg termCountM c)) from rfl]; exact d3st
  · rw [show run termCountM 3 c = stepCfg termCountM (stepCfg termCountM (stepCfg termCountM c)) from rfl, d3da, d2da, d1da]
  · rw [show run termCountM 3 c = stepCfg termCountM (stepCfg termCountM (stepCfg termCountM c)) from rfl, d3po, d2po, d1po]
  · show SW p g r (run termCountM 3 c)
    rw [show run termCountM 3 c = stepCfg termCountM (stepCfg termCountM (stepCfg termCountM c)) from rfl]; exact d3sw
  · rw [show run termCountM 3 c = stepCfg termCountM (stepCfg termCountM (stepCfg termCountM c)) from rfl, d3in0, d2in0, d1in0]

theorem read_or (pre suf : BinStr) (p g r : Nat) (c : Config 2 termCountM)
    (hst : c.state = (0 : Fin 27))
    (hd : (c.inputs 1).data = pre ++ tokBits UCTok.or ++ suf)
    (hp : (c.inputs 1).pos = pre.length)
    (hsw : SW p g r c) :
    (run termCountM 3 c).state = (10 : Fin 27) ∧
    ((run termCountM 3 c).inputs 1).data = (c.inputs 1).data ∧
    ((run termCountM 3 c).inputs 1).pos = (c.inputs 1).pos + 3 ∧
    SW p g r (run termCountM 3 c) ∧
    (run termCountM 3 c).inputs 0 = c.inputs 0 := by
  have hr0 : InTape.read (c.inputs 1) = some true := by
    have hb := bit_at 0 hd hp 0 (by simp [tokBits]); simpa [InTape.read, tokBits] using hb
  obtain ⟨d1st, d1in0, d1da, d1po, d1sw⟩ := read_one c (2 : Fin 27) (stepCfg_0_true c hst hr0) hsw
  have d1hd : ((stepCfg termCountM c).inputs 1).data = pre ++ tokBits UCTok.or ++ suf := by rw [d1da]; exact hd
  have d1hp : ((stepCfg termCountM c).inputs 1).pos = pre.length + 1 := by rw [d1po, hp]
  have hr1 : InTape.read ((stepCfg termCountM c).inputs 1) = some true := by
    have hb := bit_at 1 d1hd d1hp 0 (by simp [tokBits])
    simpa [InTape.read, tokBits] using hb
  obtain ⟨d2st, d2in0, d2da, d2po, d2sw⟩ :=
    read_one (stepCfg termCountM c) (3 : Fin 27) (stepCfg_2_true (stepCfg termCountM c) d1st hr1) d1sw
  have d2hd : ((stepCfg termCountM (stepCfg termCountM c)).inputs 1).data = pre ++ tokBits UCTok.or ++ suf := by rw [d2da]; exact d1hd
  have d2hp : ((stepCfg termCountM (stepCfg termCountM c)).inputs 1).pos = pre.length + 2 := by rw [d2po, d1hp]
  have hr2 : InTape.read ((stepCfg termCountM (stepCfg termCountM c)).inputs 1) = some true := by
    have hb := bit_at 2 d2hd d2hp 0 (by simp [tokBits])
    simpa [InTape.read, tokBits] using hb
  obtain ⟨d3st, d3in0, d3da, d3po, d3sw⟩ :=
    read_one (stepCfg termCountM (stepCfg termCountM c)) (10 : Fin 27)
      (stepCfg_3_true (stepCfg termCountM (stepCfg termCountM c)) d2st hr2) d2sw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (run termCountM 3 c).state = 10
    rw [show run termCountM 3 c = stepCfg termCountM (stepCfg termCountM (stepCfg termCountM c)) from rfl]; exact d3st
  · rw [show run termCountM 3 c = stepCfg termCountM (stepCfg termCountM (stepCfg termCountM c)) from rfl, d3da, d2da, d1da]
  · rw [show run termCountM 3 c = stepCfg termCountM (stepCfg termCountM (stepCfg termCountM c)) from rfl, d3po, d2po, d1po]
  · show SW p g r (run termCountM 3 c)
    rw [show run termCountM 3 c = stepCfg termCountM (stepCfg termCountM (stepCfg termCountM c)) from rfl]; exact d3sw
  · rw [show run termCountM 3 c = stepCfg termCountM (stepCfg termCountM (stepCfg termCountM c)) from rfl, d3in0, d2in0, d1in0]

/-- The unary input-index loop. -/
theorem read_idx (i : Nat) (pre suf : BinStr) (p g r : Nat) (c : Config 2 termCountM)
    (hst : c.state = (1 : Fin 27))
    (hd : (c.inputs 1).data = pre ++ List.replicate i true ++ false :: suf)
    (hp : (c.inputs 1).pos = pre.length)
    (hsw : SW p g r c) :
    (run termCountM (i + 1) c).state = (4 : Fin 27) ∧
    ((run termCountM (i + 1) c).inputs 1).data = (c.inputs 1).data ∧
    ((run termCountM (i + 1) c).inputs 1).pos = (c.inputs 1).pos + (i + 1) ∧
    SW p g r (run termCountM (i + 1) c) ∧
    (run termCountM (i + 1) c).inputs 0 = c.inputs 0 := by
  induction i generalizing pre c with
  | zero =>
      have hr0 : InTape.read (c.inputs 1) = some false := by
        rw [InTape.read, hd, hp]; simp
      obtain ⟨d1st, d1in0, d1da, d1po, d1sw⟩ := read_one c (4 : Fin 27) (stepCfg_1_false c hst hr0) hsw
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show (run termCountM (0 + 1) c).state = 4
        rw [show run termCountM (0 + 1) c = stepCfg termCountM c from rfl]; exact d1st
      · rw [show run termCountM (0 + 1) c = stepCfg termCountM c from rfl, d1da]
      · rw [show run termCountM (0 + 1) c = stepCfg termCountM c from rfl, d1po]
      · show SW p g r (run termCountM (0 + 1) c)
        rw [show run termCountM (0 + 1) c = stepCfg termCountM c from rfl]; exact d1sw
      · rw [show run termCountM (0 + 1) c = stepCfg termCountM c from rfl, d1in0]
  | succ m ih =>
      have hr0 : InTape.read (c.inputs 1) = some true := by
        rw [InTape.read, hd, hp]; simp [List.replicate_succ]
      obtain ⟨d1st, d1in0, d1da, d1po, d1sw⟩ := read_one c (1 : Fin 27) (stepCfg_1_true c hst hr0) hsw
      have d1hd : ((stepCfg termCountM c).inputs 1).data
          = (pre ++ [true]) ++ List.replicate m true ++ false :: suf := by
        rw [d1da, hd, List.replicate_succ]; simp
      have d1hp : ((stepCfg termCountM c).inputs 1).pos = (pre ++ [true]).length := by
        rw [d1po, hp]; simp
      obtain ⟨hst2, hd2, hp2, hsw2, hin0⟩ := ih (pre ++ [true]) (stepCfg termCountM c) d1st d1hd d1hp d1sw
      have hrun : run termCountM ((m + 1) + 1) c
          = run termCountM (m + 1) (stepCfg termCountM c) := by
        rw [show (m + 1) + 1 = 1 + (m + 1) by omega, run_add]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact hst2
      · rw [hrun, hd2, d1da]
      · rw [hrun, hp2, d1po]
        rw [show (((c.inputs 1).pos + 1) + (m + 1)) = (c.inputs 1).pos + (m + 1 + 1) by omega]
      · rw [hrun]; exact hsw2
      · rw [hrun, hin0, d1in0]

/-- Reading an `inp` token. -/
theorem read_inp (i : Nat) (pre suf : BinStr) (p g r : Nat) (c : Config 2 termCountM)
    (hst : c.state = (0 : Fin 27))
    (hd : (c.inputs 1).data = pre ++ tokBits (UCTok.inp i) ++ suf)
    (hp : (c.inputs 1).pos = pre.length)
    (hsw : SW p g r c) :
    (run termCountM (i + 2) c).state = (4 : Fin 27) ∧
    ((run termCountM (i + 2) c).inputs 1).data = (c.inputs 1).data ∧
    ((run termCountM (i + 2) c).inputs 1).pos = (c.inputs 1).pos + (i + 2) ∧
    SW p g r (run termCountM (i + 2) c) ∧
    (run termCountM (i + 2) c).inputs 0 = c.inputs 0 := by
  have hr0 : InTape.read (c.inputs 1) = some false := by
    rw [InTape.read, hd, hp]
    simpa [tokBits] using read_mid pre (tokBits (UCTok.inp i)) suf 0 (by rw [tokBits_inp_len]; omega)
  obtain ⟨d1st, d1in0, d1da, d1po, d1sw⟩ := read_one c (1 : Fin 27) (stepCfg_0_false c hst hr0) hsw
  have d1hd : ((stepCfg termCountM c).inputs 1).data
      = (pre ++ [false]) ++ List.replicate i true ++ false :: suf := by
    rw [d1da, hd]
    rw [show tokBits (UCTok.inp i) = false :: List.replicate i true ++ [false] from rfl]
    simp
  have d1hp : ((stepCfg termCountM c).inputs 1).pos = (pre ++ [false]).length := by
    rw [d1po, hp]; simp
  obtain ⟨hst2, hd2, hp2, hsw2, hin0⟩ :=
    read_idx i (pre ++ [false]) suf p g r (stepCfg termCountM c) d1st d1hd d1hp d1sw
  have hrun : run termCountM (i + 2) c = run termCountM (i + 1) (stepCfg termCountM c) := by
    rw [show i + 2 = 1 + (i + 1) by omega, run_add]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun]; exact hst2
  · rw [hrun, hd2, d1da]
  · rw [hrun, hp2, d1po]
    rw [show (((c.inputs 1).pos + 1) + (i + 1)) = (c.inputs 1).pos + (i + 2) by omega]
  · rw [hrun]; exact hsw2
  · rw [hrun, hin0, d1in0]

/-! ## One-token cycles

Each token reads its tag bits, pops one slot, pushes its arity, (for a gate)
increments the gate counter, then probes the pending count.  `inp` tokens are
the only ones whose pending count can reach zero (arity `0`), so only they
halt the machine. -/

theorem token_inp_cont (i : Nat) (pre suf : BinStr) (p g r : Nat) (c : Config 2 termCountM)
    (hst : c.state = (0 : Fin 27))
    (hd : (c.inputs 1).data = pre ++ tokBits (UCTok.inp i) ++ suf)
    (hp : (c.inputs 1).pos = pre.length)
    (hsw : SW p g r c) (hp2 : 2 ≤ p) :
    (run termCountM (i + 6) c).state = (0 : Fin 27) ∧
    ((run termCountM (i + 6) c).inputs 1).data = (c.inputs 1).data ∧
    ((run termCountM (i + 6) c).inputs 1).pos = (c.inputs 1).pos + (i + 2) ∧
    SW (p - 1) g (r + 1) (run termCountM (i + 6) c) := by
  obtain ⟨r1st, r1da, r1po, r1sw, r1i0⟩ := read_inp i pre suf p g r c hst hd hp hsw
  have hp1 : 1 ≤ p := by omega
  obtain ⟨p1st, p1sw, p1inp⟩ := pop_inp (run termCountM (i + 2) c) r1st r1sw hp1
  have hp' : 1 ≤ p - 1 := by omega
  obtain ⟨k1st, k1sw, k1inp⟩ :=
    check_pos (run termCountM 2 (run termCountM (i + 2) c)) p1st p1sw hp'
  have hrun : run termCountM (i + 6) c
      = run termCountM 2 (run termCountM 2 (run termCountM (i + 2) c)) := by
    rw [show i + 6 = ((i + 2) + 2) + 2 by omega, run_add, run_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrun]; exact k1st
  · rw [hrun, k1inp, p1inp]; exact r1da
  · rw [hrun, k1inp, p1inp]; exact r1po
  · rw [hrun]; exact k1sw

theorem token_inp_halt (i : Nat) (pre suf : BinStr) (g r : Nat) (c : Config 2 termCountM)
    (hst : c.state = (0 : Fin 27))
    (hd : (c.inputs 1).data = pre ++ tokBits (UCTok.inp i) ++ suf)
    (hp : (c.inputs 1).pos = pre.length)
    (hsw : SW 1 g r c) :
    (run termCountM (i + 6) c).state = (23 : Fin 27) ∧
    (run termCountM (i + 6) c).work.left = List.replicate g true ∧
    termCountM.isHalt (run termCountM (i + 6) c).state = true ∧
    termCountM.accept (run termCountM (i + 6) c).state = true ∧
    ((run termCountM (i + 6) c).inputs 1).data = (c.inputs 1).data ∧
    ((run termCountM (i + 6) c).inputs 1).pos = (c.inputs 1).pos + (i + 2) := by
  obtain ⟨r1st, r1da, r1po, r1sw, r1i0⟩ := read_inp i pre suf 1 g r c hst hd hp hsw
  obtain ⟨p1st, p1sw, p1inp⟩ := pop_inp (run termCountM (i + 2) c) r1st r1sw (by omega)
  obtain ⟨k1st, k1wl, k1halt, k1acc, k1inp⟩ :=
    check_zero (run termCountM 2 (run termCountM (i + 2) c)) p1st p1sw
  have hrun : run termCountM (i + 6) c
      = run termCountM 2 (run termCountM 2 (run termCountM (i + 2) c)) := by
    rw [show i + 6 = ((i + 2) + 2) + 2 by omega, run_add, run_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun]; exact k1st
  · rw [hrun]; exact k1wl
  · rw [hrun]; exact k1halt
  · rw [hrun]; exact k1acc
  · rw [hrun, k1inp, p1inp]; exact r1da
  · rw [hrun, k1inp, p1inp]; exact r1po

theorem token_not (pre suf : BinStr) (p g r : Nat) (c : Config 2 termCountM)
    (hst : c.state = (0 : Fin 27))
    (hd : (c.inputs 1).data = pre ++ tokBits UCTok.not ++ suf)
    (hp : (c.inputs 1).pos = pre.length)
    (hsw : SW p g r c) (hp1 : 1 ≤ p) :
    (run termCountM (2 * p + 2 * g + 12) c).state = (0 : Fin 27) ∧
    ((run termCountM (2 * p + 2 * g + 12) c).inputs 1).data = (c.inputs 1).data ∧
    ((run termCountM (2 * p + 2 * g + 12) c).inputs 1).pos = (c.inputs 1).pos + 2 ∧
    SW p (g + 1) r (run termCountM (2 * p + 2 * g + 12) c) := by
  obtain ⟨r1st, r1da, r1po, r1sw, r1i0⟩ := read_not pre suf p g r c hst hd hp hsw
  obtain ⟨p1st, p1sw, p1inp⟩ := pop_not (run termCountM 2 c) r1st r1sw hp1
  obtain ⟨u1st, u1sw, u1inp⟩ := push1 (run termCountM 2 (run termCountM 2 c)) p1st p1sw
  have u1sw' : SW p g r (run termCountM 1 (run termCountM 2 (run termCountM 2 c))) := by
    rw [show r + 1 - 1 = r by omega] at u1sw
    rw [show p - 1 + 1 = p by omega] at u1sw
    exact u1sw
  obtain ⟨g1st, g1sw, g1inp⟩ :=
    gateInc (run termCountM 1 (run termCountM 2 (run termCountM 2 c))) u1st u1sw'
  obtain ⟨c1st, c1sw, c1inp⟩ :=
    check_pos (run termCountM (2 * p + 2 * g + 5)
      (run termCountM 1 (run termCountM 2 (run termCountM 2 c)))) g1st g1sw hp1
  have hrun : run termCountM (2 * p + 2 * g + 12) c
      = run termCountM 2 (run termCountM (2 * p + 2 * g + 5)
          (run termCountM 1 (run termCountM 2 (run termCountM 2 c)))) := by
    rw [show 2 * p + 2 * g + 12 = 2 + (2 + (1 + ((2 * p + 2 * g + 5) + 2))) by omega,
      run_add, run_add, run_add, run_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrun]; exact c1st
  · rw [hrun, c1inp, g1inp, u1inp, p1inp]; exact r1da
  · rw [hrun, c1inp, g1inp, u1inp, p1inp]; exact r1po
  · rw [hrun]; exact c1sw

theorem token_and (pre suf : BinStr) (p g r : Nat) (c : Config 2 termCountM)
    (hst : c.state = (0 : Fin 27))
    (hd : (c.inputs 1).data = pre ++ tokBits UCTok.and ++ suf)
    (hp : (c.inputs 1).pos = pre.length)
    (hsw : SW p g r c) (hp1 : 1 ≤ p) :
    (run termCountM (2 * p + 2 * g + 16) c).state = (0 : Fin 27) ∧
    ((run termCountM (2 * p + 2 * g + 16) c).inputs 1).data = (c.inputs 1).data ∧
    ((run termCountM (2 * p + 2 * g + 16) c).inputs 1).pos = (c.inputs 1).pos + 3 ∧
    SW (p + 1) (g + 1) (r - 1) (run termCountM (2 * p + 2 * g + 16) c) := by
  obtain ⟨r1st, r1da, r1po, r1sw, r1i0⟩ := read_and pre suf p g r c hst hd hp hsw
  obtain ⟨p1st, p1sw, p1inp⟩ := pop_and (run termCountM 3 c) r1st r1sw hp1
  obtain ⟨u1st, u1sw, u1inp⟩ := push2a (run termCountM 2 (run termCountM 3 c)) p1st p1sw
  obtain ⟨u2st, u2sw, u2inp⟩ := push2b (run termCountM 1 (run termCountM 2 (run termCountM 3 c))) u1st u1sw
  have u2sw' : SW (p + 1) g (r - 1) (run termCountM 1 (run termCountM 1 (run termCountM 2 (run termCountM 3 c)))) := by
    rw [show p - 1 + 1 + 1 = p + 1 by omega] at u2sw
    rw [show r + 1 - 1 - 1 = r - 1 by omega] at u2sw
    exact u2sw
  obtain ⟨g1st, g1sw, g1inp⟩ :=
    gateInc (run termCountM 1 (run termCountM 1 (run termCountM 2 (run termCountM 3 c)))) u2st u2sw'
  obtain ⟨c1st, c1sw, c1inp⟩ :=
    check_pos (run termCountM (2 * (p + 1) + 2 * g + 5)
      (run termCountM 1 (run termCountM 1 (run termCountM 2 (run termCountM 3 c))))) g1st g1sw (by omega)
  have hrun : run termCountM (2 * p + 2 * g + 16) c
      = run termCountM 2 (run termCountM (2 * (p + 1) + 2 * g + 5)
          (run termCountM 1 (run termCountM 1 (run termCountM 2 (run termCountM 3 c))))) := by
    rw [show 2 * p + 2 * g + 16 = 3 + (2 + (1 + (1 + ((2 * (p + 1) + 2 * g + 5) + 2)))) by omega,
      run_add, run_add, run_add, run_add, run_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrun]; exact c1st
  · rw [hrun, c1inp, g1inp, u2inp, u1inp, p1inp]; exact r1da
  · rw [hrun, c1inp, g1inp, u2inp, u1inp, p1inp]; exact r1po
  · rw [hrun]; exact c1sw

theorem token_or (pre suf : BinStr) (p g r : Nat) (c : Config 2 termCountM)
    (hst : c.state = (0 : Fin 27))
    (hd : (c.inputs 1).data = pre ++ tokBits UCTok.or ++ suf)
    (hp : (c.inputs 1).pos = pre.length)
    (hsw : SW p g r c) (hp1 : 1 ≤ p) :
    (run termCountM (2 * p + 2 * g + 16) c).state = (0 : Fin 27) ∧
    ((run termCountM (2 * p + 2 * g + 16) c).inputs 1).data = (c.inputs 1).data ∧
    ((run termCountM (2 * p + 2 * g + 16) c).inputs 1).pos = (c.inputs 1).pos + 3 ∧
    SW (p + 1) (g + 1) (r - 1) (run termCountM (2 * p + 2 * g + 16) c) := by
  obtain ⟨r1st, r1da, r1po, r1sw, r1i0⟩ := read_or pre suf p g r c hst hd hp hsw
  obtain ⟨p1st, p1sw, p1inp⟩ := pop_or (run termCountM 3 c) r1st r1sw hp1
  obtain ⟨u1st, u1sw, u1inp⟩ := push2a (run termCountM 2 (run termCountM 3 c)) p1st p1sw
  obtain ⟨u2st, u2sw, u2inp⟩ := push2b (run termCountM 1 (run termCountM 2 (run termCountM 3 c))) u1st u1sw
  have u2sw' : SW (p + 1) g (r - 1) (run termCountM 1 (run termCountM 1 (run termCountM 2 (run termCountM 3 c)))) := by
    rw [show p - 1 + 1 + 1 = p + 1 by omega] at u2sw
    rw [show r + 1 - 1 - 1 = r - 1 by omega] at u2sw
    exact u2sw
  obtain ⟨g1st, g1sw, g1inp⟩ :=
    gateInc (run termCountM 1 (run termCountM 1 (run termCountM 2 (run termCountM 3 c)))) u2st u2sw'
  obtain ⟨c1st, c1sw, c1inp⟩ :=
    check_pos (run termCountM (2 * (p + 1) + 2 * g + 5)
      (run termCountM 1 (run termCountM 1 (run termCountM 2 (run termCountM 3 c))))) g1st g1sw (by omega)
  have hrun : run termCountM (2 * p + 2 * g + 16) c
      = run termCountM 2 (run termCountM (2 * (p + 1) + 2 * g + 5)
          (run termCountM 1 (run termCountM 1 (run termCountM 2 (run termCountM 3 c))))) := by
    rw [show 2 * p + 2 * g + 16 = 3 + (2 + (1 + (1 + ((2 * (p + 1) + 2 * g + 5) + 2)))) by omega,
      run_add, run_add, run_add, run_add, run_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrun]; exact c1st
  · rw [hrun, c1inp, g1inp, u2inp, u1inp, p1inp]; exact r1da
  · rw [hrun, c1inp, g1inp, u2inp, u1inp, p1inp]; exact r1po
  · rw [hrun]; exact c1sw

/-! ## Rejection on an empty slot stack (beyond the fuel/depth)

The pop state `4` probes `left[0]`: with a slot available it is `true`; when the
pending count is already `0` it is the `false` marker, and the machine takes the
halt-reject branch `24`.  This is the machine analogue of `parseC` returning
`none` when a gate is entered past the fuel. -/

theorem pop_inp_underflow (c : Config 2 termCountM) (hc : c.state = (4 : Fin 27))
    {g r : Nat} (h : SW 0 g r c) :
    (run termCountM 2 c).state = (24 : Fin 27) ∧
    termCountM.isHalt (run termCountM 2 c).state = true ∧
    termCountM.accept (run termCountM 2 c).state = false := by
  obtain ⟨hwl, hwc, hwr⟩ := h
  have hwl' : c.work.left = [false] ++ List.replicate g true := by rw [hwl]; simp
  have h1 := stepCfg_4 c hc
  have d1st : (run termCountM 1 c).state = (5 : Fin 27) := by
    show (stepCfg termCountM c).state = _; rw [h1]
  have d1cell : (run termCountM 1 c).work.cell = false := by
    show (stepCfg termCountM c).work.cell = _
    rw [h1]; simp [Tape.move, Tape.moveL, Tape.write, hwl']
  have hrun : run termCountM 2 c = stepCfg termCountM (run termCountM 1 c) := rfl
  have h2 := stepCfg_5 (run termCountM 1 c) d1st
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun, h2, d1cell]; simp
  · rw [hrun, h2, d1cell]; simp [termCountM]; decide
  · rw [hrun, h2, d1cell]; simp [termCountM]; decide

/-! ## The structural `C`-induction

The per-token cycles are composed over the token tree by induction on `C`.  Two
things keep the elaboration cheap.  First, the run length is a named opaque
`fuelC C p g` rather than an inlined recursive sum, so `omega`/`rw` only ever see
linear atoms (`fuelC a ..`, `a.numGates`) and never unfold the recursion.  Second,
the per-token step counts depend only on the pending count `p` and the gate count
`g` (never on the scratch `r`), which is why `fuelC` needs no `r` argument.

The two induction statements are the two behaviours of a complete tree:

* `fuelC_cont` — from a pending count `p ≥ 2` a whole term is consumed, the
  machine returns to state `0` with `SW (p-1) (g + C.numGates) (r+1)`, and tape
  `1` advanced by `(encC C).length`;
* `fuelC_halt` — from the root slot `p = 1` a whole term is consumed and the
  machine halts accepting (state `23`) with `left = replicate (g + C.numGates) true`.

`fuelC_cont` is used only inside `fuelC_halt`'s left child (at `p = 2`), so the
two are proved in sequence (`cont` first, using itself). -/

/-- Exact step count of one `C`-traversal.  `p` is the pending count and `g` the
gate count at the start; the scratch `r` never enters a per-token budget. -/
def fuelC : Circuit → Nat → Nat → Nat
  | .inp i,   _, _ => i + 6
  | .not a,   p, g => (2 * p + 2 * g + 12) + fuelC a p (g + 1)
  | .and a b, p, g => (2 * p + 2 * g + 16) + fuelC a (p + 1) (g + 1)
                        + fuelC b p (g + 1 + a.numGates)
  | .or a b,  p, g => (2 * p + 2 * g + 16) + fuelC a (p + 1) (g + 1)
                        + fuelC b p (g + 1 + a.numGates)

@[simp] theorem fuelC_inp (i p g : Nat) : fuelC (.inp i) p g = i + 6 := rfl

theorem fuelC_not (a : Circuit) (p g : Nat) :
    fuelC (.not a) p g = (2 * p + 2 * g + 12) + fuelC a p (g + 1) := rfl

theorem fuelC_and (a b : Circuit) (p g : Nat) :
    fuelC (.and a b) p g = (2 * p + 2 * g + 16) + fuelC a (p + 1) (g + 1)
      + fuelC b p (g + 1 + a.numGates) := rfl

theorem fuelC_or (a b : Circuit) (p g : Nat) :
    fuelC (.or a b) p g = (2 * p + 2 * g + 16) + fuelC a (p + 1) (g + 1)
      + fuelC b p (g + 1 + a.numGates) := rfl

/-- `encC` and `tokBits` agree on an input token. -/
theorem encC_inp_eq_tokBits (i : Nat) : encC (Circuit.inp i) = tokBits (UCTok.inp i) := rfl

/-- `|encC (not a)| = |encC a| + 2`. -/
theorem encC_not_len (a : Circuit) : (encC (Circuit.not a)).length = (encC a).length + 2 := by
  rw [show encC (Circuit.not a) = true :: false :: encC a from rfl]
  simp

/-- `|encC (and a b)| = |encC a| + |encC b| + 3`. -/
theorem encC_and_len (a b : Circuit) :
    (encC (Circuit.and a b)).length = (encC a).length + (encC b).length + 3 := by
  rw [show encC (Circuit.and a b) = true :: true :: false :: (encC a ++ encC b) from rfl]
  simp

/-- `|encC (or a b)| = |encC a| + |encC b| + 3`. -/
theorem encC_or_len (a b : Circuit) :
    (encC (Circuit.or a b)).length = (encC a).length + (encC b).length + 3 := by
  rw [show encC (Circuit.or a b) = true :: true :: true :: (encC a ++ encC b) from rfl]
  simp

@[simp] theorem numGates_inp (i : Nat) : (Circuit.inp i).numGates = 0 := rfl

theorem numGates_not (a : Circuit) : (Circuit.not a).numGates = a.numGates + 1 := rfl

theorem numGates_and (a b : Circuit) :
    (Circuit.and a b).numGates = a.numGates + b.numGates + 1 := rfl

theorem numGates_or (a b : Circuit) :
    (Circuit.or a b).numGates = a.numGates + b.numGates + 1 := rfl

/-- **Continuation form.**  From pending `p ≥ 2` the tokens of `C` are consumed,
the machine returns to the read state `0`, tape `1` advances by `(encC C).length`,
and the work tape is left holding `p-1` slots and `g + C.numGates` gates behind
the marker.  The exact number of scratch cells to the right is existentially
quantified: it never affects the data, and the machine's `moveR` off an empty
right region floors at zero, so pinning it to `r+1` would be false at `r = 0`. -/
theorem fuelC_cont (C : Circuit) :
    ∀ (p g r : Nat) (pre suf : BinStr) (c : Config 2 termCountM),
      2 ≤ p →
      c.state = (0 : Fin 27) →
      (c.inputs 1).data = pre ++ encToks (encTokList C) ++ suf →
      (c.inputs 1).pos = pre.length →
      SW p g r c →
      (run termCountM (fuelC C p g) c).state = (0 : Fin 27) ∧
      ((run termCountM (fuelC C p g) c).inputs 1).data = (c.inputs 1).data ∧
      ((run termCountM (fuelC C p g) c).inputs 1).pos =
        (c.inputs 1).pos + (encC C).length ∧
      ∃ r', SW (p - 1) (g + C.numGates) r' (run termCountM (fuelC C p g) c) := by
  induction C with
  | inp i =>
      intro p g r pre suf c hp2 hst hd hpos hsw
      have hd' : (c.inputs 1).data = pre ++ tokBits (UCTok.inp i) ++ suf := by
        rw [hd]; simp only [encTokList, encToks, List.append_nil]
      have hlen : (encC (Circuit.inp i)).length = i + 2 := by
        rw [encC_inp_eq_tokBits, tokBits_inp_len]
      obtain ⟨st, da, po, sw⟩ := token_inp_cont i pre suf p g r c hst hd' hpos hsw hp2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [fuelC_inp]; exact st
      · rw [fuelC_inp]; exact da
      · rw [fuelC_inp, po, hlen]
      · refine ⟨r + 1, ?_⟩
        rw [fuelC_inp, numGates_inp, Nat.add_zero]; exact sw
  | not a ih =>
      intro p g r pre suf c hp2 hst hd hpos hsw
      have hd' : (c.inputs 1).data =
          pre ++ tokBits UCTok.not ++ (encToks (encTokList a) ++ suf) := by
        rw [hd, show encToks (encTokList (Circuit.not a)) =
          tokBits UCTok.not ++ encToks (encTokList a) from rfl]
        simp only [List.append_assoc]
      obtain ⟨tst, tda, tpo, tsw⟩ :=
        token_not pre (encToks (encTokList a) ++ suf) p g r c hst hd' hpos hsw (by omega)
      have a_hd : ((run termCountM (2 * p + 2 * g + 12) c).inputs 1).data =
          (pre ++ tokBits UCTok.not) ++ encToks (encTokList a) ++ suf := by
        rw [tda, hd, show encToks (encTokList (Circuit.not a)) =
          tokBits UCTok.not ++ encToks (encTokList a) from rfl]
        simp only [List.append_assoc]
      have a_hp : ((run termCountM (2 * p + 2 * g + 12) c).inputs 1).pos =
          (pre ++ tokBits UCTok.not).length := by
        rw [tpo, hpos]
        simp [tokBits]
      obtain ⟨ast, ada, apo, ⟨ra, hra⟩⟩ :=
        ih p (g + 1) r (pre ++ tokBits UCTok.not) suf
          (run termCountM (2 * p + 2 * g + 12) c) hp2 tst a_hd a_hp tsw
      have hrun : run termCountM (fuelC (.not a) p g) c =
          run termCountM (fuelC a p (g + 1))
            (run termCountM (2 * p + 2 * g + 12) c) := by
        rw [fuelC_not, run_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact ast
      · rw [hrun, ada, tda]
      · rw [hrun, apo, tpo, encC_not_len a]; omega
      · refine ⟨ra, ?_⟩
        rw [hrun, numGates_not]
        rw [show g + (a.numGates + 1) = (g + 1) + a.numGates by omega]
        exact hra
  | and a b iha ihb =>
      intro p g r pre suf c hp2 hst hd hpos hsw
      have hd' : (c.inputs 1).data = pre ++ tokBits UCTok.and ++
          (encToks (encTokList a) ++ encToks (encTokList b) ++ suf) := by
        rw [hd, show encToks (encTokList (Circuit.and a b)) =
          tokBits UCTok.and ++ (encToks (encTokList a) ++ encToks (encTokList b)) by
            rw [show encTokList (Circuit.and a b) =
                UCTok.and :: (encTokList a ++ encTokList b) from rfl]
            rw [show encToks (UCTok.and :: (encTokList a ++ encTokList b)) =
                tokBits UCTok.and ++ encToks (encTokList a ++ encTokList b) from rfl,
              encToks_append]]
        simp only [List.append_assoc]
      obtain ⟨tst, tda, tpo, tsw⟩ :=
        token_and pre (encToks (encTokList a) ++ encToks (encTokList b) ++ suf)
          p g r c hst hd' hpos hsw (by omega)
      have a_hd : ((run termCountM (2 * p + 2 * g + 16) c).inputs 1).data =
          (pre ++ tokBits UCTok.and) ++ encToks (encTokList a) ++
            (encToks (encTokList b) ++ suf) := by
        rw [tda, hd, show encToks (encTokList (Circuit.and a b)) =
          tokBits UCTok.and ++ (encToks (encTokList a) ++ encToks (encTokList b)) by
            rw [show encTokList (Circuit.and a b) =
                UCTok.and :: (encTokList a ++ encTokList b) from rfl]
            rw [show encToks (UCTok.and :: (encTokList a ++ encTokList b)) =
                tokBits UCTok.and ++ encToks (encTokList a ++ encTokList b) from rfl,
              encToks_append]]
        simp only [List.append_assoc]
      have a_hp : ((run termCountM (2 * p + 2 * g + 16) c).inputs 1).pos =
          (pre ++ tokBits UCTok.and).length := by
        rw [tpo, hpos]
        simp [tokBits]
      obtain ⟨ast, ada, apo, ⟨ra, hra⟩⟩ :=
        iha (p + 1) (g + 1) (r - 1) (pre ++ tokBits UCTok.and)
          (encToks (encTokList b) ++ suf)
          (run termCountM (2 * p + 2 * g + 16) c) (by omega) tst a_hd a_hp tsw
      have b_hd : ((run termCountM (fuelC a (p + 1) (g + 1))
          (run termCountM (2 * p + 2 * g + 16) c)).inputs 1).data =
          (pre ++ tokBits UCTok.and ++ encToks (encTokList a)) ++ encToks (encTokList b) ++ suf := by
        rw [ada, a_hd]
        simp only [List.append_assoc]
      have b_hp : ((run termCountM (fuelC a (p + 1) (g + 1))
          (run termCountM (2 * p + 2 * g + 16) c)).inputs 1).pos =
          (pre ++ tokBits UCTok.and ++ encToks (encTokList a)).length := by
        rw [apo, a_hp, show (encC a).length = (encToks (encTokList a)).length from by
          rw [encC_eq_encToks a]]
        simp only [List.length_append]
      have hra' : SW p (g + 1 + a.numGates) ra
          (run termCountM (fuelC a (p + 1) (g + 1))
            (run termCountM (2 * p + 2 * g + 16) c)) := by
        rw [show (p + 1) - 1 = p by omega] at hra
        exact hra
      obtain ⟨bst, bda, bpo, ⟨rb, hrb⟩⟩ :=
        ihb p (g + 1 + a.numGates) ra
          (pre ++ tokBits UCTok.and ++ encToks (encTokList a)) suf
          (run termCountM (fuelC a (p + 1) (g + 1))
            (run termCountM (2 * p + 2 * g + 16) c)) hp2 ast b_hd b_hp hra'
      have hrun : run termCountM (fuelC (.and a b) p g) c =
          run termCountM (fuelC b p (g + 1 + a.numGates))
            (run termCountM (fuelC a (p + 1) (g + 1))
              (run termCountM (2 * p + 2 * g + 16) c)) := by
        rw [fuelC_and, run_add, run_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact bst
      · rw [hrun, bda, ada, tda]
      · rw [hrun, bpo, apo, tpo, encC_and_len a b]; omega
      · refine ⟨rb, ?_⟩
        rw [hrun, numGates_and]
        rw [show g + (a.numGates + b.numGates + 1)
              = ((g + 1) + a.numGates) + b.numGates by omega]
        exact hrb
  | or a b iha ihb =>
      intro p g r pre suf c hp2 hst hd hpos hsw
      have hd' : (c.inputs 1).data = pre ++ tokBits UCTok.or ++
          (encToks (encTokList a) ++ encToks (encTokList b) ++ suf) := by
        rw [hd, show encToks (encTokList (Circuit.or a b)) =
          tokBits UCTok.or ++ (encToks (encTokList a) ++ encToks (encTokList b)) by
            rw [show encTokList (Circuit.or a b) =
                UCTok.or :: (encTokList a ++ encTokList b) from rfl]
            rw [show encToks (UCTok.or :: (encTokList a ++ encTokList b)) =
                tokBits UCTok.or ++ encToks (encTokList a ++ encTokList b) from rfl,
              encToks_append]]
        simp only [List.append_assoc]
      obtain ⟨tst, tda, tpo, tsw⟩ :=
        token_or pre (encToks (encTokList a) ++ encToks (encTokList b) ++ suf)
          p g r c hst hd' hpos hsw (by omega)
      have a_hd : ((run termCountM (2 * p + 2 * g + 16) c).inputs 1).data =
          (pre ++ tokBits UCTok.or) ++ encToks (encTokList a) ++
            (encToks (encTokList b) ++ suf) := by
        rw [tda, hd, show encToks (encTokList (Circuit.or a b)) =
          tokBits UCTok.or ++ (encToks (encTokList a) ++ encToks (encTokList b)) by
            rw [show encTokList (Circuit.or a b) =
                UCTok.or :: (encTokList a ++ encTokList b) from rfl]
            rw [show encToks (UCTok.or :: (encTokList a ++ encTokList b)) =
                tokBits UCTok.or ++ encToks (encTokList a ++ encTokList b) from rfl,
              encToks_append]]
        simp only [List.append_assoc]
      have a_hp : ((run termCountM (2 * p + 2 * g + 16) c).inputs 1).pos =
          (pre ++ tokBits UCTok.or).length := by
        rw [tpo, hpos]
        simp [tokBits]
      obtain ⟨ast, ada, apo, ⟨ra, hra⟩⟩ :=
        iha (p + 1) (g + 1) (r - 1) (pre ++ tokBits UCTok.or)
          (encToks (encTokList b) ++ suf)
          (run termCountM (2 * p + 2 * g + 16) c) (by omega) tst a_hd a_hp tsw
      have b_hd : ((run termCountM (fuelC a (p + 1) (g + 1))
          (run termCountM (2 * p + 2 * g + 16) c)).inputs 1).data =
          (pre ++ tokBits UCTok.or ++ encToks (encTokList a)) ++ encToks (encTokList b) ++ suf := by
        rw [ada, a_hd]
        simp only [List.append_assoc]
      have b_hp : ((run termCountM (fuelC a (p + 1) (g + 1))
          (run termCountM (2 * p + 2 * g + 16) c)).inputs 1).pos =
          (pre ++ tokBits UCTok.or ++ encToks (encTokList a)).length := by
        rw [apo, a_hp, show (encC a).length = (encToks (encTokList a)).length from by
          rw [encC_eq_encToks a]]
        simp only [List.length_append]
      have hra' : SW p (g + 1 + a.numGates) ra
          (run termCountM (fuelC a (p + 1) (g + 1))
            (run termCountM (2 * p + 2 * g + 16) c)) := by
        rw [show (p + 1) - 1 = p by omega] at hra
        exact hra
      obtain ⟨bst, bda, bpo, ⟨rb, hrb⟩⟩ :=
        ihb p (g + 1 + a.numGates) ra
          (pre ++ tokBits UCTok.or ++ encToks (encTokList a)) suf
          (run termCountM (fuelC a (p + 1) (g + 1))
            (run termCountM (2 * p + 2 * g + 16) c)) hp2 ast b_hd b_hp hra'
      have hrun : run termCountM (fuelC (.or a b) p g) c =
          run termCountM (fuelC b p (g + 1 + a.numGates))
            (run termCountM (fuelC a (p + 1) (g + 1))
              (run termCountM (2 * p + 2 * g + 16) c)) := by
        rw [fuelC_or, run_add, run_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact bst
      · rw [hrun, bda, ada, tda]
      · rw [hrun, bpo, apo, tpo, encC_or_len a b]; omega
      · refine ⟨rb, ?_⟩
        rw [hrun, numGates_or]
        rw [show g + (a.numGates + b.numGates + 1)
              = ((g + 1) + a.numGates) + b.numGates by omega]
        exact hrb

/-- **Halt form.**  From the root slot `p = 1` the tokens of `C` are consumed,
the machine halts accepting (state `23`), tape `1` advances by `(encC C).length`,
and the work tape is the unary gate run `replicate (g + C.numGates) true`. -/
theorem fuelC_halt (C : Circuit) :
    ∀ (g r : Nat) (pre suf : BinStr) (c : Config 2 termCountM),
      c.state = (0 : Fin 27) →
      (c.inputs 1).data = pre ++ encToks (encTokList C) ++ suf →
      (c.inputs 1).pos = pre.length →
      SW 1 g r c →
      (run termCountM (fuelC C 1 g) c).state = (23 : Fin 27) ∧
      termCountM.isHalt ((run termCountM (fuelC C 1 g) c).state) = true ∧
      termCountM.accept ((run termCountM (fuelC C 1 g) c).state) = true ∧
      ((run termCountM (fuelC C 1 g) c).inputs 1).data = (c.inputs 1).data ∧
      ((run termCountM (fuelC C 1 g) c).inputs 1).pos =
        (c.inputs 1).pos + (encC C).length ∧
      (run termCountM (fuelC C 1 g) c).work.left =
        List.replicate (g + C.numGates) true := by
  induction C with
  | inp i =>
      intro g r pre suf c hst hd hpos hsw
      have hd' : (c.inputs 1).data = pre ++ tokBits (UCTok.inp i) ++ suf := by
        rw [hd]; simp only [encTokList, encToks, List.append_nil]
      have hlen : (encC (Circuit.inp i)).length = i + 2 := by
        rw [encC_inp_eq_tokBits, tokBits_inp_len]
      obtain ⟨st, wl, hh, ac, da, po⟩ := token_inp_halt i pre suf g r c hst hd' hpos hsw
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [fuelC_inp]; exact st
      · rw [fuelC_inp]; exact hh
      · rw [fuelC_inp]; exact ac
      · rw [fuelC_inp]; exact da
      · rw [fuelC_inp, po, hlen]
      · rw [fuelC_inp, numGates_inp, Nat.add_zero]; exact wl
  | not a ih =>
      intro g r pre suf c hst hd hpos hsw
      have hd' : (c.inputs 1).data =
          pre ++ tokBits UCTok.not ++ (encToks (encTokList a) ++ suf) := by
        rw [hd, show encToks (encTokList (Circuit.not a)) =
          tokBits UCTok.not ++ encToks (encTokList a) from rfl]
        simp only [List.append_assoc]
      obtain ⟨tst, tda, tpo, tsw⟩ :=
        token_not pre (encToks (encTokList a) ++ suf) 1 g r c hst hd' hpos hsw (by omega)
      have a_hd : ((run termCountM (2 * 1 + 2 * g + 12) c).inputs 1).data =
          (pre ++ tokBits UCTok.not) ++ encToks (encTokList a) ++ suf := by
        rw [tda, hd, show encToks (encTokList (Circuit.not a)) =
          tokBits UCTok.not ++ encToks (encTokList a) from rfl]
        simp only [List.append_assoc]
      have a_hp : ((run termCountM (2 * 1 + 2 * g + 12) c).inputs 1).pos =
          (pre ++ tokBits UCTok.not).length := by
        rw [tpo, hpos]
        simp [tokBits]
      obtain ⟨ast, ahh, aac, ada, apo, awl⟩ :=
        ih (g + 1) r (pre ++ tokBits UCTok.not) suf
          (run termCountM (2 * 1 + 2 * g + 12) c) tst a_hd a_hp tsw
      have hrun : run termCountM (fuelC (.not a) 1 g) c =
          run termCountM (fuelC a 1 (g + 1))
            (run termCountM (2 * 1 + 2 * g + 12) c) := by
        rw [fuelC_not, run_add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact ast
      · rw [hrun]; exact ahh
      · rw [hrun]; exact aac
      · rw [hrun, ada, tda]
      · rw [hrun, apo, tpo, encC_not_len a]; omega
      · rw [hrun, numGates_not]
        rw [show g + (a.numGates + 1) = (g + 1) + a.numGates by omega]
        exact awl
  | and a b iha ihb =>
      intro g r pre suf c hst hd hpos hsw
      have hd' : (c.inputs 1).data = pre ++ tokBits UCTok.and ++
          (encToks (encTokList a) ++ encToks (encTokList b) ++ suf) := by
        rw [hd, show encToks (encTokList (Circuit.and a b)) =
          tokBits UCTok.and ++ (encToks (encTokList a) ++ encToks (encTokList b)) by
            rw [show encTokList (Circuit.and a b) =
                UCTok.and :: (encTokList a ++ encTokList b) from rfl]
            rw [show encToks (UCTok.and :: (encTokList a ++ encTokList b)) =
                tokBits UCTok.and ++ encToks (encTokList a ++ encTokList b) from rfl,
              encToks_append]]
        simp only [List.append_assoc]
      obtain ⟨tst, tda, tpo, tsw⟩ :=
        token_and pre (encToks (encTokList a) ++ encToks (encTokList b) ++ suf)
          1 g r c hst hd' hpos hsw (by omega)
      have a_hd : ((run termCountM (2 * 1 + 2 * g + 16) c).inputs 1).data =
          (pre ++ tokBits UCTok.and) ++ encToks (encTokList a) ++
            (encToks (encTokList b) ++ suf) := by
        rw [tda, hd, show encToks (encTokList (Circuit.and a b)) =
          tokBits UCTok.and ++ (encToks (encTokList a) ++ encToks (encTokList b)) by
            rw [show encTokList (Circuit.and a b) =
                UCTok.and :: (encTokList a ++ encTokList b) from rfl]
            rw [show encToks (UCTok.and :: (encTokList a ++ encTokList b)) =
                tokBits UCTok.and ++ encToks (encTokList a ++ encTokList b) from rfl,
              encToks_append]]
        simp only [List.append_assoc]
      have a_hp : ((run termCountM (2 * 1 + 2 * g + 16) c).inputs 1).pos =
          (pre ++ tokBits UCTok.and).length := by
        rw [tpo, hpos]
        simp [tokBits]
      obtain ⟨ast, ada, apo, ⟨ra, hra⟩⟩ :=
        fuelC_cont a 2 (g + 1) (r - 1) (pre ++ tokBits UCTok.and)
          (encToks (encTokList b) ++ suf)
          (run termCountM (2 * 1 + 2 * g + 16) c) (by omega) tst a_hd a_hp tsw
      have b_hd : ((run termCountM (fuelC a 2 (g + 1))
          (run termCountM (2 * 1 + 2 * g + 16) c)).inputs 1).data =
          (pre ++ tokBits UCTok.and ++ encToks (encTokList a)) ++ encToks (encTokList b) ++ suf := by
        rw [ada, a_hd]
        simp only [List.append_assoc]
      have b_hp : ((run termCountM (fuelC a 2 (g + 1))
          (run termCountM (2 * 1 + 2 * g + 16) c)).inputs 1).pos =
          (pre ++ tokBits UCTok.and ++ encToks (encTokList a)).length := by
        rw [apo, a_hp, show (encC a).length = (encToks (encTokList a)).length from by
          rw [encC_eq_encToks a]]
        simp only [List.length_append]
      have b_sw : SW 1 (g + 1 + a.numGates) ra
          (run termCountM (fuelC a 2 (g + 1))
            (run termCountM (2 * 1 + 2 * g + 16) c)) := by
        rw [show 2 - 1 = 1 by omega] at hra
        exact hra
      obtain ⟨bst, bhh, bac, bda, bpo, bwl⟩ :=
        ihb (g + 1 + a.numGates) ra
          (pre ++ tokBits UCTok.and ++ encToks (encTokList a)) suf
          (run termCountM (fuelC a 2 (g + 1))
            (run termCountM (2 * 1 + 2 * g + 16) c)) ast b_hd b_hp b_sw
      have hrun : run termCountM (fuelC (.and a b) 1 g) c =
          run termCountM (fuelC b 1 (g + 1 + a.numGates))
            (run termCountM (fuelC a 2 (g + 1))
              (run termCountM (2 * 1 + 2 * g + 16) c)) := by
        rw [fuelC_and, run_add, run_add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact bst
      · rw [hrun]; exact bhh
      · rw [hrun]; exact bac
      · rw [hrun, bda, ada, tda]
      · rw [hrun, bpo, apo, tpo, encC_and_len a b]; omega
      · rw [hrun, numGates_and]
        rw [show g + (a.numGates + b.numGates + 1)
            = ((g + 1) + a.numGates) + b.numGates by omega]
        exact bwl
  | or a b iha ihb =>
      intro g r pre suf c hst hd hpos hsw
      have hd' : (c.inputs 1).data = pre ++ tokBits UCTok.or ++
          (encToks (encTokList a) ++ encToks (encTokList b) ++ suf) := by
        rw [hd, show encToks (encTokList (Circuit.or a b)) =
          tokBits UCTok.or ++ (encToks (encTokList a) ++ encToks (encTokList b)) by
            rw [show encTokList (Circuit.or a b) =
                UCTok.or :: (encTokList a ++ encTokList b) from rfl]
            rw [show encToks (UCTok.or :: (encTokList a ++ encTokList b)) =
                tokBits UCTok.or ++ encToks (encTokList a ++ encTokList b) from rfl,
              encToks_append]]
        simp only [List.append_assoc]
      obtain ⟨tst, tda, tpo, tsw⟩ :=
        token_or pre (encToks (encTokList a) ++ encToks (encTokList b) ++ suf)
          1 g r c hst hd' hpos hsw (by omega)
      have a_hd : ((run termCountM (2 * 1 + 2 * g + 16) c).inputs 1).data =
          (pre ++ tokBits UCTok.or) ++ encToks (encTokList a) ++
            (encToks (encTokList b) ++ suf) := by
        rw [tda, hd, show encToks (encTokList (Circuit.or a b)) =
          tokBits UCTok.or ++ (encToks (encTokList a) ++ encToks (encTokList b)) by
            rw [show encTokList (Circuit.or a b) =
                UCTok.or :: (encTokList a ++ encTokList b) from rfl]
            rw [show encToks (UCTok.or :: (encTokList a ++ encTokList b)) =
                tokBits UCTok.or ++ encToks (encTokList a ++ encTokList b) from rfl,
              encToks_append]]
        simp only [List.append_assoc]
      have a_hp : ((run termCountM (2 * 1 + 2 * g + 16) c).inputs 1).pos =
          (pre ++ tokBits UCTok.or).length := by
        rw [tpo, hpos]
        simp [tokBits]
      obtain ⟨ast, ada, apo, ⟨ra, hra⟩⟩ :=
        fuelC_cont a 2 (g + 1) (r - 1) (pre ++ tokBits UCTok.or)
          (encToks (encTokList b) ++ suf)
          (run termCountM (2 * 1 + 2 * g + 16) c) (by omega) tst a_hd a_hp tsw
      have b_hd : ((run termCountM (fuelC a 2 (g + 1))
          (run termCountM (2 * 1 + 2 * g + 16) c)).inputs 1).data =
          (pre ++ tokBits UCTok.or ++ encToks (encTokList a)) ++ encToks (encTokList b) ++ suf := by
        rw [ada, a_hd]
        simp only [List.append_assoc]
      have b_hp : ((run termCountM (fuelC a 2 (g + 1))
          (run termCountM (2 * 1 + 2 * g + 16) c)).inputs 1).pos =
          (pre ++ tokBits UCTok.or ++ encToks (encTokList a)).length := by
        rw [apo, a_hp, show (encC a).length = (encToks (encTokList a)).length from by
          rw [encC_eq_encToks a]]
        simp only [List.length_append]
      have b_sw : SW 1 (g + 1 + a.numGates) ra
          (run termCountM (fuelC a 2 (g + 1))
            (run termCountM (2 * 1 + 2 * g + 16) c)) := by
        rw [show 2 - 1 = 1 by omega] at hra
        exact hra
      obtain ⟨bst, bhh, bac, bda, bpo, bwl⟩ :=
        ihb (g + 1 + a.numGates) ra
          (pre ++ tokBits UCTok.or ++ encToks (encTokList a)) suf
          (run termCountM (fuelC a 2 (g + 1))
            (run termCountM (2 * 1 + 2 * g + 16) c)) ast b_hd b_hp b_sw
      have hrun : run termCountM (fuelC (.or a b) 1 g) c =
          run termCountM (fuelC b 1 (g + 1 + a.numGates))
            (run termCountM (fuelC a 2 (g + 1))
              (run termCountM (2 * 1 + 2 * g + 16) c)) := by
        rw [fuelC_or, run_add, run_add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact bst
      · rw [hrun]; exact bhh
      · rw [hrun]; exact bac
      · rw [hrun, bda, ada, tda]
      · rw [hrun, bpo, apo, tpo, encC_or_len a b]; omega
      · rw [hrun, numGates_or]
        rw [show g + (a.numGates + b.numGates + 1)
            = ((g + 1) + a.numGates) + b.numGates by omega]
        exact bwl

/-- **The top-level term counter.**  Started in the read state `0` on tape `1`
holding `encC C ++ rest` at position `0`, with the root slot pending
(`SW 1 0 r`), `termCountM` halts accepting after `fuelC C 1 0` steps: tape `1`
advances exactly over `encC C`, its data is unchanged, and the work tape holds
the unary run `replicate C.numGates true`. -/
theorem termCountM_encC (C : Circuit) (rest : BinStr) (r : Nat) (c : Config 2 termCountM)
    (hst : c.state = (0 : Fin 27))
    (hd : (c.inputs 1).data = encC C ++ rest)
    (hpos : (c.inputs 1).pos = 0)
    (hsw : SW 1 0 r c) :
    (run termCountM (fuelC C 1 0) c).state = (23 : Fin 27) ∧
    termCountM.isHalt ((run termCountM (fuelC C 1 0) c).state) = true ∧
    termCountM.accept ((run termCountM (fuelC C 1 0) c).state) = true ∧
    ((run termCountM (fuelC C 1 0) c).inputs 1).data = (c.inputs 1).data ∧
    ((run termCountM (fuelC C 1 0) c).inputs 1).pos = (encC C).length ∧
    (run termCountM (fuelC C 1 0) c).work.left = List.replicate C.numGates true := by
  have hd' : (c.inputs 1).data = ([] : BinStr) ++ encToks (encTokList C) ++ rest := by
    rw [hd, encC_eq_encToks]; simp
  have hp' : (c.inputs 1).pos = ([] : BinStr).length := by rw [hpos]; rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fuelC_halt C 0 r [] rest c hst hd' hp' hsw
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · rw [h5, hpos, Nat.zero_add]
  · rw [h6, Nat.zero_add]

/-- **The gate count is the token fold.**  The final unary run length is
`countGate (encTokList C) = C.numGates` (`numGates_eq_countGate`). -/
theorem termCountM_encC_countGate (C : Circuit) (rest : BinStr) (r : Nat)
    (c : Config 2 termCountM)
    (hst : c.state = (0 : Fin 27))
    (hd : (c.inputs 1).data = encC C ++ rest)
    (hpos : (c.inputs 1).pos = 0)
    (hsw : SW 1 0 r c) :
    (run termCountM (fuelC C 1 0) c).work.left =
      List.replicate (countGate (encTokList C)) true := by
  rw [show (run termCountM (fuelC C 1 0) c).work.left =
      List.replicate C.numGates true from (termCountM_encC C rest r c hst hd hpos hsw).2.2.2.2.2,
    numGates_eq_countGate]

/-! ## The instance and how it feeds a G2 phase

The top-level theorem still to be assembled runs over the token list
`encTokList C`: by the one-token cycles (`token_*`) the machine consumes exactly
`encC C`, leaves the trailing bits, and ends with `left = replicate g true` where
`g = countGate (encTokList C) = C.numGates` (`numGates_eq_countGate`).  That work
run is precisely the precondition of the budget comparator
`cmpBudgetM_verdict_countGate` (`PVNP/GateBudget.lean`): a unary run
`replicate (countGate ts) true` with blank head cell.  A G2 phase that stages
`encNat n`, `encNat s`, `tt` on tape `0` and then runs `cmpBudgetM` accepts iff
`countGate (encTokList C) ≤ s`, i.e. `numGates C ≤ s` — exactly the `G2`
computand of `budgetPhase_computand` (`PVNP/GateBudgetPhase.lean`).  What is
unconditional here is the term delimitation (pending reaches zero precisely at
the end of the first term); the remaining glue is only the step budget of the
composition, and this file already gives exact per-token step counts for it. -/

/-! ### Axiom footprints -/

#print axioms termCountM_absorbing
#print axioms tc_init_run
#print axioms pop_inp
#print axioms pop_not
#print axioms pop_and
#print axioms pop_or
#print axioms push1
#print axioms push2a
#print axioms push2b
#print axioms check_pos
#print axioms check_zero
#print axioms scan16
#print axioms scan17
#print axioms scan18
#print axioms scan19
#print axioms gateA0
#print axioms gateA1
#print axioms gateInc
#print axioms read_one
#print axioms read_not
#print axioms read_and
#print axioms read_or
#print axioms read_idx
#print axioms read_inp
#print axioms token_inp_cont
#print axioms token_inp_halt
#print axioms token_not
#print axioms token_and
#print axioms token_or
#print axioms pop_inp_underflow
#print axioms fuelC_cont
#print axioms fuelC_halt
#print axioms termCountM_encC
#print axioms termCountM_encC_countGate

end PVNP
