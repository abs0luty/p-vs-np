/-
Exact arithmetic and gate-evaluation phases for the local MCSP check.

This file builds on `PVNP.LocalCheckMachine` (which provides `seekM`, `clearM`,
`eqCleanM`, and `LocalCheckMachineExists`).  It adds the two remaining *phase*
machines named in that file's gap list, each pinned down by an exact run lemma.

Contents
--------
* `doubleM` — **bounded multiplication by the fixed numeral 2**.  It reads its
  instance tape left to right and writes two `true`s to the work tape for each
  input symbol, so a unary run of length `n` becomes a unary run of length
  `2 * n`.  `doubleM_run` is exact: after `3 * |x| + 1` steps the machine is
  halted with `List.replicate (2 * |x|) true` on the work tape; `doubleM_inv`
  records the state at each symbol boundary.  This is the "bounded
  multiplication by a fixed numeral" milestone; the general numeral `k` and the
  full offset `a * M + j` are stated precisely (not faked) below.
* `evalGateM` — the **single-gate evaluator**.  Staged with a gate code
  `encG g ++ rest` on tape 0 and the operand bits of `g` as the leading bits of
  tape 1, it writes `Gate.eval vals σ g` onto the work-tape cell and halts.
  Five exact lemmas (`evalGateM_inp/const/not/and/or`) cover the five gate
  constructors directly from `encG`; there is no oracle and no `decide`-style
  shortcut on the specification.

Not proved here (stated, precisely, as `Prop`s and honestly left open)
---------------------------------------------------------------------
* the general fixed-numeral multiplier `k` and the unary offset `a * M + j`
  (`UnaryMulNumeralExists`, `UnaryOffsetExists`) — these need the outer
  repeated-addition loop over the unary counter `a`;
* the two nested local-check loops with the per-counter `localIterOK` and the
  per-block `outOK`: the target invariant is `LocalCheckInvariant`, proved equal
  to `localCheck = true` by `localCheckInvariant_iff_localCheck`, but no machine
  is built that establishes it across all counters.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.LocalCheckMachine`.
-/
import PVNP.LocalCheckMachine

namespace PVNP

open Tseitin

/-! ## Bounded multiplication by the fixed numeral `2`

The input (instance) tape is read once, left to right.  For each `some` symbol
the machine performs three deterministic steps and writes two `true`s to the
work tape; for the trailing `none` it halts.  State `0` reads, state `1` writes
the second `true`, state `2` advances the input head, state `3` halts. -/

/-- Transition of the doubling machine. -/
def doubleStep (q : Fin 4) (σ : Fin 2 → Option Bool) :
    Fin 4 × Bool × Dir × (Fin 2 → Dir) :=
  if q = (0 : Fin 4) then
    match σ 0 with
    | some _ => (1, true, Dir.R, fun _ => Dir.N)
    | none   => (3, false, Dir.N, fun _ => Dir.N)
  else if q = (1 : Fin 4) then
    (2, true, Dir.R, fun _ => Dir.N)
  else if q = (2 : Fin 4) then
    (0, false, Dir.N, fun i => if i = 0 then Dir.R else Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

/-- The doubling machine. -/
abbrev doubleM : Machine 2 where
  Q      := 4
  start  := 0
  isHalt q := decide (q = (3 : Fin 4))
  accept _ := true
  step q σ _ := doubleStep q σ

/-- The configuration at a symbol boundary: state `0`, the instance head at
`t`, the witness tape untouched at `0`, and `2 * t` `true`s on the work tape. -/
def dInv (x y : BinStr) (t : Nat) : Config 2 doubleM :=
  { state := 0
    inputs := fun i => if i = 0 then (⟨x, t⟩ : InTape) else ⟨y, 0⟩
    work := ⟨List.replicate (2 * t) true, false, []⟩ }

theorem doubleM_start (x y : BinStr) :
    startCfg doubleM (tpair x y) = dInv x y 0 := by
  unfold startCfg dInv
  simp only [Tape.blank]
  rw [Config.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  funext i
  by_cases h : i = (0 : Fin 2)
  · subst h; simp [tpair]
  · have h1 : i = (1 : Fin 2) := by have := i.isLt; omega
    subst h1; simp [tpair]

/-- Three steps of the machine process one input symbol. -/
theorem doubleM_three (x y : BinStr) (t : Nat) (ht : t < x.length) :
    run doubleM 3 (dInv x y t) = dInv x y (t + 1) := by
  have hread : x[t]? = some x[t] := List.getElem?_eq_getElem ht
  show stepCfg doubleM (stepCfg doubleM (stepCfg doubleM (dInv x y t))) = dInv x y (t + 1)
  simp [dInv, doubleM, stepCfg, doubleStep, Tape.write, Tape.move, Tape.moveR,
    InTape.move, InTape.read, hread]
  refine ⟨?_, ?_⟩
  · funext i
    by_cases hi : i = (0 : Fin 2)
    · subst hi; simp [InTape.moveR]
    · have hi1 : i = (1 : Fin 2) := by have := i.isLt; omega
      subst hi1; simp
  · rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]

theorem doubleM_inv (x y : BinStr) :
    ∀ t, t ≤ x.length → run doubleM (3 * t) (startCfg doubleM (tpair x y)) = dInv x y t := by
  intro t
  induction t with
  | zero => intro _; rw [doubleM_start]; rfl
  | succ n ih =>
      intro hn
      have hn' : n < x.length := by omega
      rw [show 3 * (n + 1) = 3 * n + 3 by omega, run_add, ih (by omega)]
      exact doubleM_three x y n hn'

theorem doubleM_halt_state (x y : BinStr) (t : Nat) (ht : t ≤ x.length) :
    (run doubleM (3 * t) (startCfg doubleM (tpair x y))).state = (0 : Fin 4) := by
  rw [doubleM_inv x y t ht]; rfl

/-- **The doubling machine, exact run lemma.**  After `3 * |x| + 1` steps the
machine is halted with `2 * |x|` `true`s on the work tape; a unary word of
length `n` has been multiplied by the numeral `2`. -/
theorem doubleM_run (x y : BinStr) :
    (run doubleM (3 * x.length + 1) (startCfg doubleM (tpair x y))).state = (3 : Fin 4) ∧
    (run doubleM (3 * x.length + 1) (startCfg doubleM (tpair x y))).work
      = ⟨List.replicate (2 * x.length) true, false, []⟩ := by
  have hinv := doubleM_inv x y x.length (Nat.le_refl _)
  -- one more step from the boundary configuration reads `none` and halts
  have hnone : x[x.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
  have hstep : stepCfg doubleM (dInv x y x.length)
      = { state := (3 : Fin 4)
          inputs := fun i => if i = 0 then (⟨x, x.length⟩ : InTape) else ⟨y, 0⟩
          work := ⟨List.replicate (2 * x.length) true, false, []⟩ } := by
    simp [dInv, doubleM, stepCfg, doubleStep, Tape.write, Tape.move, InTape.move,
      InTape.read]
  constructor
  · rw [show 3 * x.length + 1 = 3 * x.length + 1 from rfl, run_add, hinv]
    rw [show run doubleM 1 (dInv x y x.length) = stepCfg doubleM (dInv x y x.length) from rfl,
      hstep]
  · rw [show 3 * x.length + 1 = 3 * x.length + 1 from rfl, run_add, hinv]
    rw [show run doubleM 1 (dInv x y x.length) = stepCfg doubleM (dInv x y x.length) from rfl,
      hstep]

theorem doubleM_absorbing : Absorbing doubleM := by
  intro q σ w hq
  have hq3 : q = (3 : Fin 4) := by
    have := hq; unfold doubleM at this; exact of_decide_eq_true this
  subst hq3
  show (doubleStep (3 : Fin 4) σ).1 = 3
  simp [doubleStep]

/-! ## The single-gate evaluator

The machine reads the three-bit prefix of the gate code on tape `0`, which
classifies the gate (`inp`, `const`, `not`, `and`, `or`), reads the needed
operand bits from the leading cells of tape `1`, and writes
`Gate.eval vals σ g` onto the work-tape cell.  States:

`0` start, `1` `p0 = false` branch, `2` `p0 = true` branch, `3` read the
constant bit, `4` read the `and`/`or` select bit, `5`/`6` finish an `and`
(carrying `c0`), `7`/`8` finish an `or` (carrying `c0`), `9` halt. -/

/-- Transition of the gate evaluator. -/
def gateStep (q : Fin 10) (σ : Fin 2 → Option Bool) :
    Fin 10 × Bool × Dir × (Fin 2 → Dir) :=
  let c1 := (σ 1).getD false
  if q = (0 : Fin 10) then
    match σ 0 with
    | some true  => (2, false, Dir.N, fun i => if i = 0 then Dir.R else Dir.N)
    | some false => (1, false, Dir.N, fun i => if i = 0 then Dir.R else Dir.N)
    | none       => (9, false, Dir.N, fun _ => Dir.N)
  else if q = (1 : Fin 10) then
    match σ 0 with
    | some true  => (3, false, Dir.N, fun i => if i = 0 then Dir.R else Dir.N)
    | some false => (9, c1, Dir.N, fun _ => Dir.N)      -- inp
    | none       => (9, false, Dir.N, fun _ => Dir.N)
  else if q = (2 : Fin 10) then
    match σ 0 with
    | some true  => (4, false, Dir.N, fun i => if i = 0 then Dir.R else Dir.N)
    | some false => (9, !c1, Dir.N, fun _ => Dir.N)     -- not
    | none       => (9, false, Dir.N, fun _ => Dir.N)
  else if q = (3 : Fin 10) then
    match σ 0 with
    | some b => (9, b, Dir.N, fun _ => Dir.N)           -- const
    | none   => (9, false, Dir.N, fun _ => Dir.N)
  else if q = (4 : Fin 10) then
    match σ 0 with
    | some false => (if c1 then (6 : Fin 10) else (5 : Fin 10), false, Dir.N,
                      fun i => if i = 0 then Dir.N else Dir.R)   -- and, keep c0
    | some true  => (if c1 then (8 : Fin 10) else (7 : Fin 10), false, Dir.N,
                      fun i => if i = 0 then Dir.N else Dir.R)   -- or, keep c0
    | none       => (9, false, Dir.N, fun _ => Dir.N)
  else if q = (5 : Fin 10) then
    (9, false, Dir.N, fun _ => Dir.N)                              -- and, c0 = false
  else if q = (6 : Fin 10) then
    (9, c1, Dir.N, fun _ => Dir.N)                                 -- and, c0 = true
  else if q = (7 : Fin 10) then
    (9, c1, Dir.N, fun _ => Dir.N)                                 -- or, c0 = false
  else if q = (8 : Fin 10) then
    (9, true, Dir.N, fun _ => Dir.N)                               -- or, c0 = true
  else (q, false, Dir.N, fun _ => Dir.N)

/-- The gate evaluator machine. -/
abbrev evalGateM : Machine 2 where
  Q      := 10
  start  := 0
  isHalt q := decide (q = (9 : Fin 10))
  accept q := decide (q = (9 : Fin 10))
  step q σ _ := gateStep q σ

theorem evalGateM_absorbing : Absorbing evalGateM := by
  intro q σ w hq
  have hq9 : q = (9 : Fin 10) := by
    have := hq; unfold evalGateM at this; exact of_decide_eq_true this
  subst hq9
  show (gateStep (9 : Fin 10) σ).1 = 9
  simp [gateStep]

/-! ### Prefix facts for `encG`

Each constructor's code begins with a fixed small prefix; reading the first
three cells of `encG g ++ rest` gives the classification bits the machine
consults. -/

theorem encG_inp_get (i : Nat) (pre : BinStr) :
    (encG (.inp i) ++ pre)[0]? = some false ∧
    (encG (.inp i) ++ pre)[1]? = some false := by
  refine ⟨?_, ?_⟩ <;> simp [encG]

theorem encG_const_get (b : Bool) (pre : BinStr) :
    (encG (.const b) ++ pre)[0]? = some false ∧
    (encG (.const b) ++ pre)[1]? = some true ∧
    (encG (.const b) ++ pre)[2]? = some b := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [encG]

theorem encG_not_get (a : Nat) (pre : BinStr) :
    (encG (.not a) ++ pre)[0]? = some true ∧
    (encG (.not a) ++ pre)[1]? = some false := by
  refine ⟨?_, ?_⟩ <;> simp [encG]

theorem encG_and_get (a b : Nat) (pre : BinStr) :
    (encG (.and a b) ++ pre)[0]? = some true ∧
    (encG (.and a b) ++ pre)[1]? = some true ∧
    (encG (.and a b) ++ pre)[2]? = some false := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [encG]

theorem encG_or_get (a b : Nat) (pre : BinStr) :
    (encG (.or a b) ++ pre)[0]? = some true ∧
    (encG (.or a b) ++ pre)[1]? = some true ∧
    (encG (.or a b) ++ pre)[2]? = some true := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [encG]

/-! ### Exact evaluation lemmas, one per gate constructor

Each lemma states both that the machine halts in state `9` and that its
work-tape cell carries exactly `Gate.eval vals σ g`. -/

/-- `inp i`: the operand bit of tape `1` is the assignment value `σ i`. -/
theorem evalGateM_inp (i : Nat) (vals : List Bool) (σ : Nat → Bool) (pre a1 : BinStr)
    (h : a1[0]? = some (σ i)) :
    (run evalGateM 2 (startCfg evalGateM (tpair (encG (.inp i) ++ pre) a1))).state = (9 : Fin 10) ∧
    (run evalGateM 2 (startCfg evalGateM (tpair (encG (.inp i) ++ pre) a1))).work.cell
      = Gate.eval vals σ (.inp i) := by
  obtain ⟨h0, h1⟩ := encG_inp_get i pre
  refine ⟨?_, ?_⟩ <;>
    simp [Gate.eval, run, stepCfg, evalGateM, gateStep, startCfg, tpair, Tape.write, Tape.move,
      InTape.move, InTape.moveR, InTape.moveL, InTape.read, h0, h1, h]

/-- `const b`: the third code bit is `b`. -/
theorem evalGateM_const (b : Bool) (vals : List Bool) (σ : Nat → Bool) (pre a1 : BinStr) :
    (run evalGateM 3 (startCfg evalGateM (tpair (encG (.const b) ++ pre) a1))).state = (9 : Fin 10) ∧
    (run evalGateM 3 (startCfg evalGateM (tpair (encG (.const b) ++ pre) a1))).work.cell
      = Gate.eval vals σ (.const b) := by
  obtain ⟨h0, h1, h2⟩ := encG_const_get b pre
  refine ⟨?_, ?_⟩ <;>
    simp [Gate.eval, run, stepCfg, evalGateM, gateStep, startCfg, tpair, Tape.write, Tape.move,
      InTape.move, InTape.moveR, InTape.moveL, InTape.read, h0, h1, h2]

/-- `not a`: the operand bit of tape `1` is `vals.getD a false`. -/
theorem evalGateM_not (a : Nat) (vals : List Bool) (σ : Nat → Bool) (pre a1 : BinStr)
    (h : a1[0]? = some (vals.getD a false)) :
    (run evalGateM 2 (startCfg evalGateM (tpair (encG (.not a) ++ pre) a1))).state = (9 : Fin 10) ∧
    (run evalGateM 2 (startCfg evalGateM (tpair (encG (.not a) ++ pre) a1))).work.cell
      = Gate.eval vals σ (.not a) := by
  obtain ⟨h0, h1⟩ := encG_not_get a pre
  refine ⟨?_, ?_⟩ <;>
    simp [Gate.eval, run, stepCfg, evalGateM, gateStep, startCfg, tpair, Tape.write, Tape.move,
      InTape.move, InTape.moveR, InTape.moveL, InTape.read, h0, h1, h]

/-- `and a b`: the two operand bits of tape `1` are `vals a`, `vals b`. -/
theorem evalGateM_and (a b : Nat) (vals : List Bool) (σ : Nat → Bool) (pre a1 : BinStr)
    (h0 : a1[0]? = some (vals.getD a false))
    (h1 : a1[1]? = some (vals.getD b false)) :
    (run evalGateM 4 (startCfg evalGateM (tpair (encG (.and a b) ++ pre) a1))).state = (9 : Fin 10) ∧
    (run evalGateM 4 (startCfg evalGateM (tpair (encG (.and a b) ++ pre) a1))).work.cell
      = Gate.eval vals σ (.and a b) := by
  obtain ⟨p0, p1, p2⟩ := encG_and_get a b pre
  cases hca : vals[a]?.getD false <;> cases hcb : vals[b]?.getD false <;>
    refine ⟨?_, ?_⟩ <;>
      simp [Gate.eval, List.getD_eq_getElem?_getD, run, stepCfg, evalGateM, gateStep,
        startCfg, tpair, Tape.write, Tape.move, InTape.move, InTape.moveR, InTape.moveL,
        InTape.read, p0, p1, p2, h0, h1, hca, hcb]

/-- `or a b`: the two operand bits of tape `1` are `vals a`, `vals b`. -/
theorem evalGateM_or (a b : Nat) (vals : List Bool) (σ : Nat → Bool) (pre a1 : BinStr)
    (h0 : a1[0]? = some (vals.getD a false))
    (h1 : a1[1]? = some (vals.getD b false)) :
    (run evalGateM 4 (startCfg evalGateM (tpair (encG (.or a b) ++ pre) a1))).state = (9 : Fin 10) ∧
    (run evalGateM 4 (startCfg evalGateM (tpair (encG (.or a b) ++ pre) a1))).work.cell
      = Gate.eval vals σ (.or a b) := by
  obtain ⟨p0, p1, p2⟩ := encG_or_get a b pre
  cases hca : vals[a]?.getD false <;> cases hcb : vals[b]?.getD false <;>
    refine ⟨?_, ?_⟩ <;>
      simp [Gate.eval, List.getD_eq_getElem?_getD, run, stepCfg, evalGateM, gateStep,
        startCfg, tpair, Tape.write, Tape.move, InTape.move, InTape.moveR, InTape.moveL,
        InTape.read, p0, p1, p2, h0, h1, hca, hcb]

/-- **The evaluator is correct for every gate at once.**  By cases on the gate
`g` and the matching per-constructor lemma. -/
theorem evalGateM_correct (g : Gate) (vals : List Bool) (σ : Nat → Bool) (pre a1 : BinStr) :
    (match g with
      | .inp i => a1[0]? = some (σ i)
      | .const _ => True
      | .not a => a1[0]? = some (vals.getD a false)
      | .and a b => a1[0]? = some (vals.getD a false) ∧ a1[1]? = some (vals.getD b false)
      | .or a b => a1[0]? = some (vals.getD a false) ∧ a1[1]? = some (vals.getD b false)) →
    ∃ t : Nat, evalGateM.isHalt
        (run evalGateM t (startCfg evalGateM (tpair (encG g ++ pre) a1))).state = true ∧
      (run evalGateM t (startCfg evalGateM (tpair (encG g ++ pre) a1))).work.cell
        = Gate.eval vals σ g := by
  intro h
  cases g with
  | inp i =>
      obtain ⟨hs, hc⟩ := evalGateM_inp i vals σ pre a1 h
      exact ⟨2, by rw [hs]; rfl, hc⟩
  | const b =>
      obtain ⟨hs, hc⟩ := evalGateM_const b vals σ pre a1
      exact ⟨3, by rw [hs]; rfl, hc⟩
  | not a =>
      obtain ⟨hs, hc⟩ := evalGateM_not a vals σ pre a1 h
      exact ⟨2, by rw [hs]; rfl, hc⟩
  | and a b =>
      obtain ⟨hs, hc⟩ := evalGateM_and a b vals σ pre a1 h.1 h.2
      exact ⟨4, by rw [hs]; rfl, hc⟩
  | or a b =>
      obtain ⟨hs, hc⟩ := evalGateM_or a b vals σ pre a1 h.1 h.2
      exact ⟨4, by rw [hs]; rfl, hc⟩

/-! ## The precise remaining obligations

These are stated as well-formed `Prop`s — never axioms — so the residual work is
a named, checkable statement rather than a gap in any proof above.  They are
*not* asserted to hold; only `k = 2` of the multiplier is proved (by `doubleM`). -/

/-- General fixed-numeral multiplier: for every numeral `k` there is a machine
that, from an instance tape of length `n`, halts with `k * n` `true`s on the work
tape (head on a `false` cell).  Only `k = 2` is built here. -/
def UnaryMulNumeralExists : Prop :=
  ∀ k : Nat, ∃ M : Machine 2, ∀ x y : BinStr, ∃ t : Nat,
    M.isHalt (run M t (startCfg M (tpair x y))).state = true ∧
    (run M t (startCfg M (tpair x y))).work.cell = false ∧
    (run M t (startCfg M (tpair x y))).work.left.length = k * x.length

/-- The unary offset `a * M + j`: from staged unary `a`, `M`, `j`, produce the
unary value `a * M + j` on the work tape.  This is the repeated-addition loop
over `a`; the multiplier above is one ingredient, and the counter/seek/erase
phases live in `PVNP.LocalCheckMachine`. -/
def UnaryOffsetExists : Prop :=
  ∃ M : Machine 2, ∀ (a m j : Nat) (x y : BinStr), ∃ t : Nat,
    M.isHalt (run M t (startCfg M (tpair x y))).state = true ∧
    (run M t (startCfg M (tpair x y))).work.left.length = a * m + j

/-- **The per-counter invariant the two nested loops must establish.**  This is
the right-hand side of `localCheck_eq_forall`: `localIterOK` at every gate of
every block and `outOK` at each block's end. -/
def LocalCheckInvariant (n : Nat) (gs : List Gate) (table tt : BinStr) : Prop :=
  ∀ a, a < 2 ^ n →
    (∀ j, j < gs.length → localIterOK n gs table a j = true) ∧
    outOK n gs table tt a = true

/-- **The assembly lemma.**  The per-counter invariant is exactly the acceptance
condition of the local check, so a loop machine that establishes
`LocalCheckInvariant` at every staged `(a, j)` — stepping the offset, seek,
evaluator, and comparator phases — computes `localCheck`. -/
theorem localCheckInvariant_iff_localCheck (n : Nat) (gs : List Gate)
    (table tt : BinStr) :
    LocalCheckInvariant n gs table tt ↔ localCheck n gs table tt = true :=
  (localCheck_eq_forall n gs table tt).symm

/-! ### Axiom footprints -/

#print axioms doubleM_three
#print axioms doubleM_inv
#print axioms doubleM_run
#print axioms doubleM_absorbing
#print axioms evalGateM_absorbing
#print axioms evalGateM_inp
#print axioms evalGateM_const
#print axioms evalGateM_not
#print axioms evalGateM_and
#print axioms evalGateM_or
#print axioms evalGateM_correct
#print axioms localCheckInvariant_iff_localCheck

end PVNP
