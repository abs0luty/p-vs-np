/-
The delimiter-bounded big-clause prefix emitter.

`PVNP.CNFOr.EmitsBigPrefix B rest` asks for a `Machine 1` that, on the input
`bigIn B ++ rest` (the unary count `B` behind its front sentinel, followed by
arbitrary `rest`), halts with the input head at the start of `rest`
(position `|bigIn B| = B+1`) and the emitted clause `encClause (bigLits B)` on
the work tape (on the left stack, with a blank cell).  The hard part is that
`rest` is arbitrary — in particular it may begin with `true`, so a scan that
stops at the first non-`true` input cell would run into `rest`.

The machine below therefore counts its input consumption in the *control*: the
state records the absolute input-head position `p` (together with a phase), so
the scan for block `j` starts at `p = B+1-j` and stops at `p = B+1` regardless
of what `rest` holds.  `rest` is never read (only the head is advanced, then
rewound at the end).  Consequently the constructor `bigPrefixM B` depends on
`B`, which is allowed: `EmitsBigPrefix B rest` existentially quantifies the
machine inside, so the witness may depend on `B` (indeed it must — the string
`bigIn B ++ rest` cannot be told apart from `bigIn B' ++ rest'` when `rest`
starts with `true`, so no fixed machine can work for all `B`).

State encoding.  `Q = (B+6) * 21`, and the state value is `p*21 + ph` with
`ph ∈ [0,21)`.  `ph` is the phase, `p = val/21` the input position.  The
`B+6` ceiling on `p` covers the transient right-overshoot of the drag, which
reaches `B+4`.

Phases (0 … 20):

```
 0 INIT   write `true`, moveR                                 ->  1
 1 Q1     write `false`, moveR (clause tag `[true,false]`)    ->  2
 2 SEEK   while p < B+1: input R, p+1                          ->  2 ; p = B+1 -> 3
 3 BLK    p = 0 -> 17 (RW) ; else -> 4 (WF)
 4 WF     write `false`, moveR                                ->  5
 5 WT1    write `true`, moveR                                 ->  6
 6 WT2    write `true`, moveR                                 ->  7 (SCAN)
 7 SCAN   while p < B+1: write `true`, work R, input R, p+1   ->  7 ; p = B+1 -> 8 (WFT)
 8 WFT    write `false`, moveR                                ->  9 (PR0)
 9 PR0    work N, input R                                     -> 10
10 PR1    work N, input R                                     -> 11
11 PR2    work N, input R                                     -> 12 (DL0)
12 DL0    work L, input L                                     -> 13
13 DL1    work L, input L                                     -> 14 (DL2)
14 DL2    work cell `true` -> work L, input L, loop ; `false` -> 15 (DR0)
15 DR0    work R, input N                                     -> 16 (DR1)
16 DR1    work cell `true` -> work R, loop ; `false` -> work R -> 3 (BLK)
17 RW     while p < B+1: input R, p+1                          -> 17 ; p = B+1 -> 18 (END1)
18 END1   write `false`, moveR                                -> 19
19 END2   write `false`, moveR                                -> 20 (HALT)
20 HALT
```

The tag `[true,false]`, then block `j = 0 … B` (`false,true,true` ++ `1^j` ++
`false`), then the clause terminator `[false,false]`.  The block loop is the
`bigClauseM`/`framedBigM` design (scan, drag back by the just-written block),
but the scan stops at the known position `B+1`; after the final block the drag
falls out at `p = 0`, `BLK` sends the machine to `RW`, which walks the head back
to `B+1`, and the two `END` bits close the clause.

No `sorry`, no new `axiom`, no `native_decide`, no `unsafe`, no `partial`.
-/
import PVNP.CNFOr


namespace PVNP

open Tseitin

/-! ## State space and encoding -/

/-- Number of phase lanes. -/
def bpPH : Nat := 21

/-- State-space size: `(B+6) * 21`.  The `B+6` leaves room for the drag's
transient input over-run to `p = B+4`. -/
def bpQ (B : Nat) : Nat := (B + 6) * 21

/-- Packed state `(p, ph)` at value `p*21 + ph`. -/
def bpSt (B p ph : Nat) (hp : p < B + 6) (hph : ph < 21) : Fin (bpQ B) :=
  ⟨p * 21 + ph, by unfold bpQ; omega⟩

@[simp] theorem bpSt_val (B p ph hp hph) : (bpSt B p ph hp hph).val = p * 21 + ph := rfl

theorem bpSt_div (B p ph hp hph) : (bpSt B p ph hp hph).val / 21 = p := by
  rw [bpSt_val, Nat.mul_comm p 21, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hph,
    Nat.add_zero]

theorem bpSt_mod (B p ph hp hph) : (bpSt B p ph hp hph).val % 21 = ph := by
  rw [bpSt_val, Nat.mul_comm p 21, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hph]

/-- The position component of any state is below `B+6`. -/
theorem bp_p_lt (B : Nat) (q : Fin (bpQ B)) : q.val / 21 < B + 6 := by
  apply Nat.div_lt_of_lt_mul
  show q.val < 21 * (B + 6)
  rw [Nat.mul_comm 21 (B + 6)]
  exact q.isLt

/-- The phase component of any state is below `21`. -/
theorem bp_ph_lt (B : Nat) (q : Fin (bpQ B)) : q.val % 21 < 21 :=
  Nat.mod_lt _ (by decide)

/-- The prefix emitter for count `B`. -/
@[reducible] def bigPrefixM (B : Nat) : Machine 1 where
  Q := bpQ B
  start := bpSt B 0 0 (by omega) (by decide)
  isHalt := fun q => decide (q.val % 21 = 20)
  accept := fun _ => true
  step := fun q σ w =>
    let p := q.val / 21
    let ph := q.val % 21
    match ph with
    | 0 => (bpSt B p 1 (by have := bp_p_lt B q; omega) (by decide), true, Dir.R, fun _ => Dir.N)
    | 1 => (bpSt B p 2 (by have := bp_p_lt B q; omega) (by decide), false, Dir.R, fun _ => Dir.N)
    | 2 => if h : p < B + 1 then
             (bpSt B (p+1) 2 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.R)
           else (bpSt B p 3 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.N)
    | 3 => if p = 0 then
             (bpSt B p 17 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.N)
           else (bpSt B p 4 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.N)
    | 4 => (bpSt B p 5 (by have := bp_p_lt B q; omega) (by decide), false, Dir.R, fun _ => Dir.N)
    | 5 => (bpSt B p 6 (by have := bp_p_lt B q; omega) (by decide), true, Dir.R, fun _ => Dir.N)
    | 6 => (bpSt B p 7 (by have := bp_p_lt B q; omega) (by decide), true, Dir.R, fun _ => Dir.N)
    | 7 => if h : p < B + 1 then
             (bpSt B (p+1) 7 (by have := bp_p_lt B q; omega) (by decide), true, Dir.R, fun _ => Dir.R)
           else (bpSt B p 8 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.N)
    | 8 => (bpSt B p 9 (by have := bp_p_lt B q; omega) (by decide), false, Dir.R, fun _ => Dir.N)
    | 9 => if h : p < B + 5 then
             (bpSt B (p+1) 10 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.R)
           else (bpSt B p 10 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.N)
    | 10 => if h : p < B + 5 then
             (bpSt B (p+1) 11 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.R)
           else (bpSt B p 11 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.N)
    | 11 => if h : p < B + 5 then
             (bpSt B (p+1) 12 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.R)
           else (bpSt B p 12 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.N)
    | 12 => (bpSt B (p-1) 13 (by have := bp_p_lt B q; omega) (by decide), w, Dir.L, fun _ => Dir.L)
    | 13 => (bpSt B (p-1) 14 (by have := bp_p_lt B q; omega) (by decide), w, Dir.L, fun _ => Dir.L)
    | 14 => if w then
             (bpSt B (p-1) 14 (by have := bp_p_lt B q; omega) (by decide), w, Dir.L, fun _ => Dir.L)
           else (bpSt B p 15 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.N)
    | 15 => (bpSt B p 16 (by have := bp_p_lt B q; omega) (by decide), w, Dir.R, fun _ => Dir.N)
    | 16 => if w then
             (bpSt B p 16 (by have := bp_p_lt B q; omega) (by decide), w, Dir.R, fun _ => Dir.N)
           else (bpSt B p 3 (by have := bp_p_lt B q; omega) (by decide), w, Dir.R, fun _ => Dir.N)
    | 17 => if h : p < B + 1 then
             (bpSt B (p+1) 17 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.R)
           else (bpSt B p 18 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.N)
    | 18 => (bpSt B p 19 (by have := bp_p_lt B q; omega) (by decide), false, Dir.R, fun _ => Dir.N)
    | 19 => (bpSt B p 20 (by have := bp_p_lt B q; omega) (by decide), false, Dir.R, fun _ => Dir.N)
    | _ => (bpSt B p 20 (by have := bp_p_lt B q; omega) (by decide), w, Dir.N, fun _ => Dir.N)

/-! ## Configurations -/

/-- Uniform configuration: state `st`, input word `x` at position `pos`, work
tape `⟨L, c, R⟩`. -/
def bpc (B : Nat) (st : Fin (bpQ B)) (x : BinStr) (pos : Nat)
    (L : List Bool) (c : Bool) (R : List Bool) : Config 1 (bigPrefixM B) :=
  { state := st, inputs := fun _ => (⟨x, pos⟩ : InTape), work := ⟨L, c, R⟩ }

theorem bp_run_one (B : Nat) (c : Config 1 (bigPrefixM B)) :
    run (bigPrefixM B) 1 c = stepCfg (bigPrefixM B) c := rfl

/-- Peeling the first step: `run (m+1) c = run m (stepCfg c)`. -/
theorem bp_run_succ_first (B : Nat) (m : Nat) (c : Config 1 (bigPrefixM B)) :
    run (bigPrefixM B) (m + 1) c = run (bigPrefixM B) m (stepCfg (bigPrefixM B) c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show stepCfg (bigPrefixM B) (run (bigPrefixM B) (m + 1) c)
          = stepCfg (bigPrefixM B) (run (bigPrefixM B) m (stepCfg (bigPrefixM B) c))
      rw [ih]

/-! ## One-step lemmas (writers) -/

theorem bp_step_INIT (B p : Nat) (hp : p < B + 6) (x : BinStr) (L : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 0 hp (by decide)) x p L false [])
      = bpc B (bpSt B p 1 hp (by decide)) x p (true :: L) false [] := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveR, InTape.move]
  rfl

theorem bp_step_Q1 (B p : Nat) (hp : p < B + 6) (x : BinStr) (L : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 1 hp (by decide)) x p L false [])
      = bpc B (bpSt B p 2 hp (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveR, InTape.move]
  rfl

theorem bp_step_WF (B p : Nat) (hp : p < B + 6) (x : BinStr) (L : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 4 hp (by decide)) x p L false [])
      = bpc B (bpSt B p 5 hp (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveR, InTape.move]
  rfl

theorem bp_step_WT1 (B p : Nat) (hp : p < B + 6) (x : BinStr) (L : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 5 hp (by decide)) x p L false [])
      = bpc B (bpSt B p 6 hp (by decide)) x p (true :: L) false [] := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveR, InTape.move]
  rfl

theorem bp_step_WT2 (B p : Nat) (hp : p < B + 6) (x : BinStr) (L : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 6 hp (by decide)) x p L false [])
      = bpc B (bpSt B p 7 hp (by decide)) x p (true :: L) false [] := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveR, InTape.move]
  rfl

theorem bp_step_WFT (B p : Nat) (hp : p < B + 6) (x : BinStr) (L : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 8 hp (by decide)) x p L false [])
      = bpc B (bpSt B p 9 hp (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveR, InTape.move]
  rfl

theorem bp_step_END1 (B p : Nat) (hp : p < B + 6) (x : BinStr) (L : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 18 hp (by decide)) x p L false [])
      = bpc B (bpSt B p 19 hp (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveR, InTape.move]
  rfl

theorem bp_step_END2 (B p : Nat) (hp : p < B + 6) (x : BinStr) (L : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 19 hp (by decide)) x p L false [])
      = bpc B (bpSt B p 20 hp (by decide)) x p (false :: L) false [] := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveR, InTape.move]
  rfl

/-! ## One-step lemmas (input movers / dispatchers) -/

theorem bp_step_SEEK_some (B p : Nat) (hp : p < B + 1) (x : BinStr) (L : List Bool)
    (c : Bool) (R : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 2 (by omega) (by decide)) x p L c R)
      = bpc B (bpSt B (p+1) 2 (by omega) (by decide)) x (p+1) L c R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, hp, Tape.write, Tape.move,
    Tape.moveR, InTape.move, InTape.moveR]
  rfl

theorem bp_step_SEEK_none (B p : Nat) (hp : ¬ p < B + 1) (hp6 : p < B + 6) (x : BinStr)
    (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 2 hp6 (by decide)) x p L c R)
      = bpc B (bpSt B p 3 hp6 (by decide)) x p L c R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, dite_eq_right hp, Tape.write,
    Tape.move, InTape.move]

theorem bp_step_BLK_zero (B : Nat) (p : Nat) (hp0 : p = 0) (hp6 : p < B + 6) (x : BinStr)
    (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 3 hp6 (by decide)) x p L c R)
      = bpc B (bpSt B p 17 hp6 (by decide)) x p L c R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, hp0, Tape.write, Tape.move,
    InTape.move]
  rfl

theorem bp_step_BLK_some (B p : Nat) (hp : p ≠ 0) (hp6 : p < B + 6) (x : BinStr)
    (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 3 hp6 (by decide)) x p L c R)
      = bpc B (bpSt B p 4 hp6 (by decide)) x p L c R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, hp, Tape.write, Tape.move,
    InTape.move]
  rfl

theorem bp_step_SCAN_true (B p : Nat) (hp : p < B + 1) (x : BinStr) (L : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 7 (by omega) (by decide)) x p L false [])
      = bpc B (bpSt B (p+1) 7 (by omega) (by decide)) x (p+1) (true :: L) false [] := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, hp, Tape.write, Tape.move,
    Tape.moveR, InTape.move, InTape.moveR, List.headD_nil, List.tail_nil]
  rfl

theorem bp_step_SCAN_none (B p : Nat) (hp : ¬ p < B + 1) (hp6 : p < B + 6) (x : BinStr)
    (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 7 hp6 (by decide)) x p L c R)
      = bpc B (bpSt B p 8 hp6 (by decide)) x p L c R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, dite_eq_right hp, Tape.write,
    Tape.move, InTape.move]

theorem bp_step_RW_some (B p : Nat) (hp : p < B + 1) (x : BinStr) (L : List Bool)
    (c : Bool) (R : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 17 (by omega) (by decide)) x p L c R)
      = bpc B (bpSt B (p+1) 17 (by omega) (by decide)) x (p+1) L c R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, hp, Tape.write, Tape.move,
    Tape.moveR, InTape.move, InTape.moveR]
  rfl

theorem bp_step_RW_none (B p : Nat) (hp : ¬ p < B + 1) (hp6 : p < B + 6) (x : BinStr)
    (L : List Bool) (c : Bool) (R : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 17 hp6 (by decide)) x p L c R)
      = bpc B (bpSt B p 18 hp6 (by decide)) x p L c R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, dite_eq_right hp, Tape.write,
    Tape.move, InTape.move]

theorem bp_step_HALT (B p : Nat) (hp6 : p < B + 6) (x : BinStr) (L : List Bool)
    (c : Bool) (R : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 20 hp6 (by decide)) x p L c R)
      = bpc B (bpSt B p 20 hp6 (by decide)) x p L c R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    InTape.move]

/-! ## One-step lemmas (drag) -/

theorem bp_step_PR0 (B p : Nat) (hp : p < B + 5) (x : BinStr) (L : List Bool)
    (c : Bool) (R : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 9 (by omega) (by decide)) x p L c R)
      = bpc B (bpSt B (p+1) 10 (by omega) (by decide)) x (p+1) L c R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, hp, Tape.write, Tape.move,
    Tape.moveR, InTape.move, InTape.moveR]
  rfl

theorem bp_step_PR1 (B p : Nat) (hp : p < B + 5) (x : BinStr) (L : List Bool)
    (c : Bool) (R : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 10 (by omega) (by decide)) x p L c R)
      = bpc B (bpSt B (p+1) 11 (by omega) (by decide)) x (p+1) L c R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, hp, Tape.write, Tape.move,
    Tape.moveR, InTape.move, InTape.moveR]
  rfl

theorem bp_step_PR2 (B p : Nat) (hp : p < B + 5) (x : BinStr) (L : List Bool)
    (c : Bool) (R : List Bool) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 11 (by omega) (by decide)) x p L c R)
      = bpc B (bpSt B (p+1) 12 (by omega) (by decide)) x (p+1) L c R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, hp, Tape.write, Tape.move,
    Tape.moveR, InTape.move, InTape.moveR]
  rfl

theorem bp_step_DL0 (B p : Nat) (x : BinStr) (L : List Bool) (c : Bool) (R : List Bool)
    (hp6 : p < B + 6) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 12 hp6 (by decide)) x p L c R)
      = bpc B (bpSt B (p-1) 13 (by omega) (by decide)) x (p-1) L.tail (L.headD false) (c :: R) := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveL, InTape.move, InTape.moveL]

theorem bp_step_DL1 (B p : Nat) (x : BinStr) (L : List Bool) (c : Bool) (R : List Bool)
    (hp6 : p < B + 6) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 13 hp6 (by decide)) x p L c R)
      = bpc B (bpSt B (p-1) 14 (by omega) (by decide)) x (p-1) L.tail (L.headD false) (c :: R) := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveL, InTape.move, InTape.moveL]

theorem bp_step_DL2_true (B p : Nat) (x : BinStr) (L : List Bool) (R : List Bool)
    (hp6 : p < B + 6) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 14 hp6 (by decide)) x p L true R)
      = bpc B (bpSt B (p-1) 14 (by omega) (by decide)) x (p-1) L.tail (L.headD false) (true :: R) := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveL, InTape.move, InTape.moveL]
  rfl

theorem bp_step_DL2_false (B p : Nat) (x : BinStr) (L : List Bool) (R : List Bool)
    (hp6 : p < B + 6) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 14 hp6 (by decide)) x p L false R)
      = bpc B (bpSt B p 15 hp6 (by decide)) x p L false R := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    InTape.move]
  rfl

theorem bp_step_DR0 (B p : Nat) (x : BinStr) (L : List Bool) (c : Bool) (R : List Bool)
    (hp6 : p < B + 6) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 15 hp6 (by decide)) x p L c R)
      = bpc B (bpSt B p 16 hp6 (by decide)) x p (c :: L) (R.headD false) (R.tail) := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveR, InTape.move]

theorem bp_step_DR1_true (B p : Nat) (x : BinStr) (L : List Bool) (R : List Bool)
    (hp6 : p < B + 6) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 16 hp6 (by decide)) x p L true R)
      = bpc B (bpSt B p 16 hp6 (by decide)) x p (true :: L) (R.headD false) (R.tail) := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveR, InTape.move]
  rfl

theorem bp_step_DR1_false (B p : Nat) (x : BinStr) (L : List Bool) (R : List Bool)
    (hp6 : p < B + 6) :
    stepCfg (bigPrefixM B) (bpc B (bpSt B p 16 hp6 (by decide)) x p L false R)
      = bpc B (bpSt B p 3 hp6 (by decide)) x p (false :: L) (R.headD false) (R.tail) := by
  simp only [stepCfg, bpc, bigPrefixM, bpSt_div, bpSt_mod, Tape.write, Tape.move,
    Tape.moveR, InTape.move]
  rfl

/-! ## The SEEK phase -/

theorem bp_seek_aux (B : Nat) (x : BinStr) :
    ∀ (m p : Nat) (hpB : p < B + 6) (L : List Bool) (c : Bool) (R : List Bool)
      (hp : p + m = B + 1),
      run (bigPrefixM B) m (bpc B (bpSt B p 2 hpB (by decide)) x p L c R)
        = bpc B (bpSt B (B + 1) 2 (by omega) (by decide)) x (B + 1) L c R := by
  intro m
  induction m with
  | zero =>
      intro p hpB L c R hp
      have h : p = B + 1 := by omega
      subst h; rfl
  | succ m ih =>
      intro p hpB L c R hp
      have hp1 : p < B + 1 := by omega
      rw [bp_run_succ_first, bp_step_SEEK_some B p hp1 x L c R]
      exact ih (p + 1) (by omega) L c R (by omega)

theorem bp_seek_run (B : Nat) (x : BinStr) (L : List Bool) (c : Bool) (R : List Bool) :
    run (bigPrefixM B) (B + 2) (bpc B (bpSt B 0 2 (by omega) (by decide)) x 0 L c R)
      = bpc B (bpSt B (B + 1) 3 (by omega) (by decide)) x (B + 1) L c R := by
  rw [show B + 2 = (B + 1) + 1 from by omega, run_add_steps]
  rw [bp_seek_aux B x (B + 1) 0 (by omega) L c R (by omega)]
  rw [bp_run_one, bp_step_SEEK_none B (B + 1) (by omega) (by omega) x L c R]

/-! ## The SCAN phase -/

theorem bp_scan_aux (B : Nat) (x : BinStr) :
    ∀ (m p : Nat) (hpB : p < B + 6) (L : List Bool) (h1 : 1 ≤ p) (hp : p + m = B + 1),
      run (bigPrefixM B) m (bpc B (bpSt B p 7 hpB (by decide)) x p L false [])
        = bpc B (bpSt B (B + 1) 7 (by omega) (by decide)) x (B + 1)
            (List.replicate m true ++ L) false [] := by
  intro m
  induction m with
  | zero =>
      intro p hpB L _ hp
      have h : p = B + 1 := by omega
      subst h; rfl
  | succ m ih =>
      intro p hpB L h1 hp
      have hp1 : p < B + 1 := by omega
      rw [bp_run_succ_first, bp_step_SCAN_true B p hp1 x L]
      rw [ih (p + 1) (by omega) (true :: L) (by omega) (by omega)]
      rw [show List.replicate m true ++ (true :: L) = List.replicate (m + 1) true ++ L from by
            rw [replicate_true_cons, List.replicate_succ, List.cons_append]]

theorem bp_scan_run (B : Nat) (x : BinStr) (p : Nat) (L : List Bool)
    (h1 : 1 ≤ p) (hp : p ≤ B + 1) :
    run (bigPrefixM B) ((B + 1 - p) + 1)
        (bpc B (bpSt B p 7 (by omega) (by decide)) x p L false [])
      = bpc B (bpSt B (B + 1) 8 (by omega) (by decide)) x (B + 1)
          (List.replicate (B + 1 - p) true ++ L) false [] := by
  rw [show (B + 1 - p) + 1 = (B + 1 - p) + 1 from rfl, run_add_steps]
  rw [bp_scan_aux B x (B + 1 - p) p (by omega) L h1 (by omega)]
  rw [bp_run_one, bp_step_SCAN_none B (B + 1) (by omega) (by omega) x _ false []]

/-! ## The drag: DL2 and DR1 loops, then the round trip -/

theorem bp_dl2_run (B : Nat) (x : BinStr) :
    ∀ (m p : Nat) (hpB : p < B + 6) (prevRev R : List Bool),
      run (bigPrefixM B) (m + 2)
        (bpc B (bpSt B p 14 (by omega) (by decide)) x p
          (List.replicate m true ++ false :: prevRev) true R)
        = bpc B (bpSt B (p - (m + 1)) 15 (by omega) (by decide)) x (p - (m + 1))
            prevRev false (List.replicate (m + 1) true ++ R) := by
  intro m
  induction m with
  | zero =>
      intro p hpB prevRev R
      have hzero : List.replicate 0 true ++ false :: prevRev = false :: prevRev := by simp
      rw [hzero, show 0 + 2 = 1 + 1 from rfl, run_add_steps]
      rw [show run (bigPrefixM B) 1
            (bpc B (bpSt B p 14 (by omega) (by decide)) x p (false :: prevRev) true R)
            = bpc B (bpSt B (p - 1) 14 (by omega) (by decide)) x (p - 1)
                prevRev false (true :: R) from by
          show stepCfg (bigPrefixM B) _ = _
          exact bp_step_DL2_true B p x (false :: prevRev) R hpB]
      rw [show run (bigPrefixM B) 1
            (bpc B (bpSt B (p - 1) 14 (by omega) (by decide)) x (p - 1)
                prevRev false (true :: R))
            = bpc B (bpSt B ((p - 1) - 0) 15 (by omega) (by decide)) x ((p - 1) - 0)
                prevRev false (List.replicate (0 + 1) true ++ R) from by
          show stepCfg (bigPrefixM B) _ = _
          exact bp_step_DL2_false B (p - 1) x prevRev (true :: R) (by omega)]
      simp
  | succ m ih =>
      intro p hpB prevRev R
      have hA : List.replicate (m + 1) true ++ false :: prevRev
          = true :: (List.replicate m true ++ false :: prevRev) := by
        rw [List.replicate_succ, List.cons_append]
      rw [hA, show m + 1 + 2 = 1 + (m + 2) from by omega, run_add_steps]
      rw [show run (bigPrefixM B) 1
            (bpc B (bpSt B p 14 (by omega) (by decide)) x p
              (true :: (List.replicate m true ++ false :: prevRev)) true R)
            = bpc B (bpSt B (p - 1) 14 (by omega) (by decide)) x (p - 1)
                (List.replicate m true ++ false :: prevRev) true (true :: R) from by
          show stepCfg (bigPrefixM B) _ = _
          exact bp_step_DL2_true B p x (true :: (List.replicate m true ++ false :: prevRev)) R hpB]
      rw [ih (p - 1) (by omega) prevRev (true :: R)]
      have hpos : p - 1 - (m + 1) = p - (m + 1 + 1) := by omega
      simp only [hpos]
      simp [List.replicate_succ, List.cons_append, replicate_true_cons]

theorem bp_dr1_run (B : Nat) (x : BinStr) :
    ∀ (m p : Nat) (hpB : p < B + 6) (Lb : List Bool),
      run (bigPrefixM B) (m + 2)
        (bpc B (bpSt B p 16 (by omega) (by decide)) x p Lb true
          (List.replicate m true ++ [false, false]))
        = bpc B (bpSt B p 3 (by omega) (by decide)) x p
            (false :: (List.replicate (m + 1) true ++ Lb)) false [] := by
  intro m
  induction m with
  | zero =>
      intro p hpB Lb
      have hzero : List.replicate 0 true ++ [false, false] = [false, false] := by simp
      rw [hzero, show 0 + 2 = 1 + 1 from rfl, run_add_steps]
      rw [show run (bigPrefixM B) 1
            (bpc B (bpSt B p 16 (by omega) (by decide)) x p Lb true [false, false])
            = bpc B (bpSt B p 16 (by omega) (by decide)) x p
                (true :: Lb) false [false] from by
          show stepCfg (bigPrefixM B) _ = _
          exact bp_step_DR1_true B p x Lb [false, false] hpB]
      rw [show run (bigPrefixM B) 1
            (bpc B (bpSt B p 16 (by omega) (by decide)) x p (true :: Lb) false [false])
            = bpc B (bpSt B p 3 (by omega) (by decide)) x p
                (false :: (List.replicate (0 + 1) true ++ Lb)) false [] from by
          show stepCfg (bigPrefixM B) _ = _
          exact bp_step_DR1_false B p x (true :: Lb) [false] hpB]
  | succ m ih =>
      intro p hpB Lb
      have hR : List.replicate (m + 1) true ++ [false, false]
          = true :: (List.replicate m true ++ [false, false]) := by
        rw [List.replicate_succ, List.cons_append]
      rw [hR, show m + 1 + 2 = 1 + (m + 2) from by omega, run_add_steps]
      rw [show run (bigPrefixM B) 1
            (bpc B (bpSt B p 16 (by omega) (by decide)) x p Lb true
              (true :: (List.replicate m true ++ [false, false])))
            = bpc B (bpSt B p 16 (by omega) (by decide)) x p (true :: Lb) true
                (List.replicate m true ++ [false, false]) from by
          show stepCfg (bigPrefixM B) _ = _
          exact bp_step_DR1_true B p x Lb (true :: (List.replicate m true ++ [false, false])) hpB]
      rw [ih p hpB (true :: Lb)]
      simp [List.replicate_succ, List.cons_append, replicate_true_cons]

theorem bp_drag_run (B : Nat) (x : BinStr) (k : Nat) (hk : k ≤ B) :
    run (bigPrefixM B) (2 * k + 12)
      (bpc B (bpSt B (B + 1) 9 (by omega) (by decide)) x (B + 1)
        ((emitted (k + 1)).reverse) false [])
      = bpc B (bpSt B (B - k) 3 (by omega) (by decide)) x (B - k)
          ((emitted (k + 1)).reverse) false [] := by
  have hLk : (emitted (k + 1)).reverse
      = false :: (List.replicate (k + 2) true ++ false :: (emitted k).reverse) := by
    rw [emitted_rev_succ k, rev_block k (emitted k).reverse]
  rw [hLk]
  rw [show 2 * k + 12 = 1 + (1 + (1 + (1 + (1 + (((k + 1) + 2) + (1 + ((k + 1) + 2)))))))
        from by omega]
  rw [run_add_steps, bp_run_one, bp_step_PR0 B (B + 1) (by omega)]
  rw [run_add_steps, bp_run_one, bp_step_PR1 B (B + 1 + 1) (by omega)]
  rw [run_add_steps, bp_run_one, bp_step_PR2 B (B + 1 + 1 + 1) (by omega)]
  simp only [show B + 1 + 1 + 1 + 1 = B + 4 from by omega]
  rw [run_add_steps, bp_run_one, bp_step_DL0]
  simp only [List.tail_cons, List.headD_cons]
  simp only [show B + 4 - 1 = B + 3 from by omega]
  rw [run_add_steps, bp_run_one, bp_step_DL1]
  rw [show (List.replicate (k + 2) true ++ false :: (emitted k).reverse).tail
        = List.replicate (k + 1) true ++ false :: (emitted k).reverse from by
      rw [show k + 2 = (k + 1) + 1 from by omega, tail_rep]]
  rw [show (List.replicate (k + 2) true ++ false :: (emitted k).reverse).headD false = true from by
      rw [show k + 2 = (k + 1) + 1 from by omega, List.replicate_succ, List.cons_append]; rfl]
  simp only [show B + 3 - 1 = B + 2 from by omega]
  rw [run_add_steps, bp_dl2_run B x (k + 1) (B + 2) (by omega) ((emitted k).reverse) [false, false]]
  simp only [show B + 2 - ((k + 1) + 1) = B - k from by omega]
  rw [run_add_steps, bp_run_one, bp_step_DR0]
  rw [show (List.replicate (k + 2) true ++ [false, false]).tail
        = List.replicate (k + 1) true ++ [false, false] from by
      rw [show k + 2 = (k + 1) + 1 from by omega, tail_rep]]
  rw [show (List.replicate (k + 2) true ++ [false, false]).headD false = true from by
      rw [show k + 2 = (k + 1) + 1 from by omega, List.replicate_succ, List.cons_append]; rfl]
  rw [bp_dr1_run B x (k + 1) (B - k) (by omega) (false :: (emitted k).reverse)]

/-! ## The block invariant and one block transition -/

/-- Invariant at the block dispatch: after `k` blocks the input head is at
`B+1-k` and the work tape holds `emitted k` (reversed) with a blank head cell. -/
def bpInv (B : Nat) (x : BinStr) (k : Nat) : Config 1 (bigPrefixM B) :=
  bpc B (bpSt B (B + 1 - k) 3 (by omega) (by decide)) x (B + 1 - k)
    (emitted k).reverse false []

theorem bp_block_run (B : Nat) (x : BinStr) (k : Nat) (hk : k ≤ B) :
    run (bigPrefixM B) (3 * k + 18) (bpInv B x k) = bpInv B x (k + 1) := by
  have hblk : run (bigPrefixM B) 1 (bpInv B x k)
      = bpc B (bpSt B (B + 1 - k) 4 (by omega) (by decide)) x (B + 1 - k)
          (emitted k).reverse false [] := by
    rw [bp_run_one]
    simp only [bpInv]
    exact bp_step_BLK_some B (B + 1 - k) (by omega) (by omega) x (emitted k).reverse false []
  rw [show 3 * k + 18 = 1 + (1 + (1 + (1 + ((k + 1) + (1 + (2 * k + 12)))))) from by omega]
  rw [run_add_steps, hblk]
  rw [run_add_steps, bp_run_one, bp_step_WF]
  rw [run_add_steps, bp_run_one, bp_step_WT1]
  rw [run_add_steps, bp_run_one, bp_step_WT2]
  rw [show k + 1 = (B + 1 - (B + 1 - k)) + 1 from by omega]
  rw [run_add_steps]
  rw [bp_scan_run B x (B + 1 - k) (true :: true :: false :: (emitted k).reverse)
      (by omega) (by omega)]
  rw [show B + 1 - (B + 1 - k) = k from by omega]
  rw [run_add_steps, bp_run_one, bp_step_WFT]
  rw [show false :: (List.replicate k true ++ true :: true :: false :: (emitted k).reverse)
        = (emitted (k + 1)).reverse from by
      rw [emitted_rev_succ k]; simp [List.append_assoc]]
  rw [bp_drag_run B x k hk]
  simp only [bpInv]
  simp only [show B + 1 - (k + 1) = B - k from by omega]

/-! ## Initialisation and the main block loop -/

theorem bp_init_run (B : Nat) (x : BinStr) :
    run (bigPrefixM B) 2 (startCfg (bigPrefixM B) (fun _ => x))
      = bpc B (bpSt B 0 2 (by omega) (by decide)) x 0 [false, true] false [] := by
  have hs : startCfg (bigPrefixM B) (fun _ => x)
      = bpc B (bpSt B 0 0 (by omega) (by decide)) x 0 [] false [] := by
    simp [startCfg, bpc, Tape.blank]
  rw [hs]
  show stepCfg (bigPrefixM B)
        (stepCfg (bigPrefixM B) (bpc B (bpSt B 0 0 (by omega) (by decide)) x 0 [] false []))
      = bpc B (bpSt B 0 2 (by omega) (by decide)) x 0 [false, true] false []
  rw [bp_step_INIT B 0 (by omega) x []]
  rw [bp_step_Q1 B 0 (by omega) x [true]]

/-- Time to reach `bpInv B x k`. -/
def bpT (B : Nat) : Nat → Nat
  | 0 => B + 4
  | (k + 1) => bpT B k + (3 * k + 18)

theorem bpT_eq (B k : Nat) : bpT B k = B + 4 + SS k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bpT, ih, SS]; omega

theorem bp_main_run (B : Nat) (x : BinStr) :
    ∀ k, k ≤ B + 1 → run (bigPrefixM B) (bpT B k) (startCfg (bigPrefixM B) (fun _ => x))
      = bpInv B x k := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [show bpT B 0 = 2 + (B + 2) from by rw [bpT]; omega, run_add_steps]
      rw [bp_init_run B x, bp_seek_run B x [false, true] false []]
      simp only [bpInv, emitted_zero, show B + 1 - 0 = B + 1 from by omega]
      rfl
  | succ k ih =>
      intro hk
      rw [show bpT B (k + 1) = bpT B k + (3 * k + 18) from rfl]
      rw [run_add_steps, ih (by omega)]
      exact bp_block_run B x k (by omega)

/-! ## The finish: rewind and the clause terminator -/

theorem bp_rw_aux (B : Nat) (x : BinStr) :
    ∀ (m p : Nat) (hpB : p < B + 6) (L : List Bool) (c : Bool) (R : List Bool)
      (hp : p + m = B + 1),
      run (bigPrefixM B) m (bpc B (bpSt B p 17 hpB (by decide)) x p L c R)
        = bpc B (bpSt B (B + 1) 17 (by omega) (by decide)) x (B + 1) L c R := by
  intro m
  induction m with
  | zero =>
      intro p hpB L c R hp
      have h : p = B + 1 := by omega
      subst h; rfl
  | succ m ih =>
      intro p hpB L c R hp
      have hp1 : p < B + 1 := by omega
      rw [bp_run_succ_first, bp_step_RW_some B p hp1 x L c R]
      exact ih (p + 1) (by omega) L c R (by omega)

theorem bp_rw_run (B : Nat) (x : BinStr) (L : List Bool) (c : Bool) (R : List Bool) :
    run (bigPrefixM B) (B + 2) (bpc B (bpSt B 0 17 (by omega) (by decide)) x 0 L c R)
      = bpc B (bpSt B (B + 1) 18 (by omega) (by decide)) x (B + 1) L c R := by
  rw [show B + 2 = (B + 1) + 1 from by omega, run_add_steps]
  rw [bp_rw_aux B x (B + 1) 0 (by omega) L c R (by omega)]
  rw [bp_run_one, bp_step_RW_none B (B + 1) (by omega) (by omega) x L c R]

/-- `END1, END2` from phase 18, two steps. -/
theorem bp_end_run (B : Nat) (x : BinStr) (L : List Bool) :
    run (bigPrefixM B) 2
        (bpc B (bpSt B (B + 1) 18 (by omega) (by decide)) x (B + 1) L false [])
      = bpc B (bpSt B (B + 1) 20 (by omega) (by decide)) x (B + 1)
          (false :: false :: L) false [] := by
  rw [show (2 : Nat) = (1 : Nat) + 1 from rfl, bp_run_succ_first]
  rw [bp_step_END1 B (B + 1) (by omega) x L]
  rw [bp_run_one, bp_step_END2 B (B + 1) (by omega) x (false :: L)]

theorem bp_finish_run (B : Nat) (x : BinStr) :
    run (bigPrefixM B) (B + 5) (bpInv B x (B + 1))
      = bpc B (bpSt B (B + 1) 20 (by omega) (by decide)) x (B + 1)
          (false :: false :: (emitted (B + 1)).reverse) false [] := by
  have hInv : bpInv B x (B + 1)
      = bpc B (bpSt B 0 3 (by omega) (by decide)) x 0 (emitted (B + 1)).reverse false [] := by
    simp only [bpInv, show B + 1 - (B + 1) = 0 from by omega]
  rw [hInv, show B + 5 = 1 + ((B + 2) + 2) from by omega]
  rw [run_add_steps, bp_run_one,
    bp_step_BLK_zero B 0 rfl (by omega) x (emitted (B + 1)).reverse false []]
  rw [run_add_steps, bp_rw_run B x (emitted (B + 1)).reverse false []]
  rw [bp_end_run B x (emitted (B + 1)).reverse]

theorem bp_finish_content (B : Nat) (x : BinStr) :
    (bpc B (bpSt B (B + 1) 20 (by omega) (by decide)) x (B + 1)
        (false :: false :: (emitted (B + 1)).reverse) false []).work
      = (⟨(encClause (bigLits B)).reverse, false, []⟩ : Tape) := by
  show (⟨false :: false :: (emitted (B + 1)).reverse, false, []⟩ : Tape)
      = (⟨(encClause (bigLits B)).reverse, false, []⟩ : Tape)
  rw [show false :: false :: (emitted (B + 1)).reverse
        = (encClause (bigLits B)).reverse from by
      rw [← bigOut_eq_encClause, bigOut_succ, List.reverse_append]; simp]

/-! ## The exact run -/

/-- **Exact run of the prefix emitter.**  On `x = bigIn B ++ rest`, `bigPrefixM B`
halts in `3*(B*(B+1)/2) + 20*B + 27` steps with the input head at `B+1` and the
big clause on the work tape. -/
theorem bigPrefixM_run (B : Nat) (rest : BinStr) :
    (run (bigPrefixM B) (3 * (B * (B + 1) / 2) + 20 * B + 27)
        (startCfg (bigPrefixM B) (fun _ : Fin 1 => bigIn B ++ rest))).state
      = bpSt B (B + 1) 20 (by omega) (by decide) ∧
    (run (bigPrefixM B) (3 * (B * (B + 1) / 2) + 20 * B + 27)
        (startCfg (bigPrefixM B) (fun _ : Fin 1 => bigIn B ++ rest))).inputs 0
      = (⟨bigIn B ++ rest, (bigIn B).length⟩ : InTape) ∧
    (run (bigPrefixM B) (3 * (B * (B + 1) / 2) + 20 * B + 27)
        (startCfg (bigPrefixM B) (fun _ : Fin 1 => bigIn B ++ rest))).work
      = (⟨(encClause (bigLits B)).reverse, false, []⟩ : Tape) := by
  have hmain := bp_main_run B (bigIn B ++ rest) (B + 1) (Nat.le_refl _)
  have hT : 3 * (B * (B + 1) / 2) + 20 * B + 27 = bpT B (B + 1) + (B + 5) := by
    rw [bpT_eq, SS_eq_S, S_closed]; omega
  have hrun : run (bigPrefixM B) (3 * (B * (B + 1) / 2) + 20 * B + 27)
        (startCfg (bigPrefixM B) (fun _ : Fin 1 => bigIn B ++ rest))
      = run (bigPrefixM B) (B + 5) (bpInv B (bigIn B ++ rest) (B + 1)) := by
    rw [hT, run_add_steps, hmain]
  rw [hrun, bp_finish_run B (bigIn B ++ rest)]
  refine ⟨rfl, ?_, ?_⟩
  · simp [bpc, bigIn]
  · exact bp_finish_content B (bigIn B ++ rest)

/-- The prefix emitter is absorbing. -/
theorem bigPrefixM_absorbing (B : Nat) : Absorbing (bigPrefixM B) := by
  intro q σ w hq
  have hph : q.val % 21 = 20 := of_decide_eq_true hq
  have hqeq : q = bpSt B (q.val / 21) 20 (bp_p_lt B q) (by decide : 20 < 21) := by
    apply Fin.ext
    rw [bpSt_val]
    have hdm := Nat.div_add_mod q.val 21
    omega
  rw [hqeq]
  show ((bigPrefixM B).step (bpSt B (q.val / 21) 20 (bp_p_lt B q) (by decide : 20 < 21)) σ w).1
      = bpSt B (q.val / 21) 20 (bp_p_lt B q) (by decide : 20 < 21)
  simp only [bigPrefixM, bpSt_div, bpSt_mod]


end PVNP

namespace PVNP

/-! ### Axiom footprints -/

#print axioms bp_main_run
#print axioms bp_finish_run
#print axioms bigPrefixM_run
#print axioms bigPrefixM_absorbing

end PVNP
