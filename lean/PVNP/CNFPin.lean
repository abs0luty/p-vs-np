/-
The machine-level `pinInputs` step of the general CNF emitter.

`pinInputs` (PVNP/CookLevinNet) is the input-pinning block of the Cook–Levin
encoding `pinnedCNF`:

    pinInputs N b σ = (List.range b).map (fun i => [⟨N.gates.length + i, σ i⟩])

i.e. `b` unit clauses, the `i`-th forcing external input `i` of the netlist `N`
(CNF variable `N.gates.length + i`) to the value `σ i`.  In `padCNF` one takes
`b = x.length` and `σ = bitOf x`, so the block pins the instance bits of `x`
into the formula:

    pinnedCNF N x.length (bitOf x) = tseitinNet N ++ pinInputs N x.length (bitOf x).

This file builds the single-tape `Machine 1` that *emits* the serialised pin
block, proves its exact run, and proves that its output is the clause-by-clause
serialisation of that very `pinInputs` block (so it splices onto the preceding
`tseitinNet` clauses and frames into `encCNF`).

Input layout
------------
The instance `x`, together with its variable codes, is presented to the
machine as the **pre-serialised pin literals**

    pinIn lits            = lits.flatMap encLit
    pinLitsOf g x         = (List.range x.length).map (fun i => ⟨g + i, bitOf x i⟩)

for `g = N.gates.length`.  Each input token is one complete `encLit` of a pin
literal; `pinIn (pinLitsOf g x)` is the serialisation of `x` *together with the
unary variable indices* `g + i`.  This is the same convention as the
`disjunctM` driver of `PVNP.CNFDisjunct` (selector code repeated per clause):
the pass is linear in its input, because every literal is self-delimiting
(`encLit` is a prefix code and ends with its unary terminator).

Trade-off.  The variable index `g + i` is *not* recomputed from `x`: fixing the
base `g` and emitting `g + i` unary `true`s for the `i`-th clause is inherently
quadratic in `|x|` (the output itself is `Θ(|x|·(g+|x|))` bits), and a work-tape
counter that re-copies the base every clause would likewise cost a factor of
`g`.  Supplying the already-unary literal codes is thus what keeps the pass
linear; it is exactly what the upstream netlist/gate-count stage produces.

The machine
-----------
`pinM` reads `pinIn lits` and writes, for each input literal `l`, the eight
extra bits around it that turn `encLit l` into `encClause [l]`:

    encClause [l] = [true, false] ++ encLit l ++ [false, false].

Its output (the work-tape content with the resting blank cell dropped) is

    pinOut lits = lits.flatMap (fun l => encClause [l]),

and `encCNF (lits.map (fun l => [l])) = [true,true] ++ pinOut lits ++ [false,false]`.

Main results
------------
* `pinInputs_eq_pinLitsOf`   — the pure target: `pinInputs N x.length (bitOf x)`
  is the unit-clause CNF over `pinLitsOf N.gates.length x`.
* `pinM_run` / `pinM_emitted` — exact run and emitted word.
* `pinM_emits_pinInputs`     — the emitted word is exactly
  `(pinInputs N x.length (bitOf x)).flatMap encClause`.
* `pinM_encCNF` / `encCNF_append_pinInputs` — the emitted word frames into /
  splices onto `encCNF`, giving the whole serialised pinned formula.
* `pinSteps_le`              — the pass is linear in its input.

No `sorry`, no new `axiom`, no `native_decide`, no `unsafe`, no `partial`.
-/
import PVNP.CNFDisjunct
import PVNP.CookLevinNet

namespace PVNP

open Tseitin

/-! ## The pure target: what `pinInputs` does -/

/-- The pin literals of an instance: for a gate-count offset `g`, the `i`-th
external input of the netlist is pinned to `⟨g + i, bitOf x i⟩`. -/
def pinLitsOf (g : Nat) (x : BinStr) : List Lit :=
  (List.range x.length).map (fun i => Lit.mk (g + i) (bitOf x i))

/-- **The pure target.**  `pinInputs` at `b = x.length`, `σ = bitOf x` is
exactly the unit-clause CNF over `pinLitsOf`: one singleton clause per instance
bit, on the variable `N.gates.length + i`, carrying the bit `bitOf x i`. -/
theorem pinInputs_eq_pinLitsOf (N : Netlist) (x : BinStr) :
    pinInputs N x.length (bitOf x) = (pinLitsOf N.gates.length x).map (fun l => [l]) := by
  unfold pinInputs pinLitsOf
  rw [List.map_map]
  rfl

/-! ## The input and output words -/

/-- The machine input: each pin literal, serialised by `encLit`. -/
def pinIn (lits : List Lit) : BinStr := lits.flatMap encLit

/-- The machine output: each pin literal wrapped as the unit clause `[l]`. -/
def pinOut (lits : List Lit) : BinStr := lits.flatMap (fun l => encClause [l])

/-- `pinIn` of the pin literals of `x` is the instance bits spliced with their
unary variable codes (the documented input layout). -/
theorem pinIn_pinLitsOf (g : Nat) (x : BinStr) :
    pinIn (pinLitsOf g x) =
      (List.range x.length).flatMap (fun i => encLit (Lit.mk (g + i) (bitOf x i))) := by
  unfold pinIn pinLitsOf
  rw [List.flatMap_map]

/-! ## The machine -/

/-- `Fin 12` constructor with an explicit bound (style of `CNFDisjunct.dSt`). -/
def pinSt (n : Nat) (h : n < 12) : Fin 12 := ⟨n, h⟩

@[simp] theorem pinSt_val (n : Nat) (h : n < 12) : (pinSt n h).val = n := rfl

/-! State chart of `pinM`.

```
  0  check/begin: read input
       `none`  -> 11 (halt)
       `some`  -> 1, write clause tag bit0 `true`
  1  write clause tag bit1 `false`                     -> 2
  2  copy `encLit` bit 0 (the leading `false`)         -> 3  (input R, work R)
  3  copy `encLit` bit 1 (the leading `true`)          -> 4  (input R, work R)
  4  copy the polarity `p`                              -> 5  (input R, work R)
  5  copy the unary run `1^v`, terminator `false` goes -> 6  (input R, work R)
  6  write clause terminator bit0 `false`              -> 7
  7  write clause terminator bit1 `false`              -> 0
 11  halt
```
-/
@[reducible] def pinM : Machine 1 where
  Q := 12
  start := pinSt 0 (by decide)
  isHalt := fun q => decide (q.val = 11)
  accept := fun _ => true
  step := fun q σ _ =>
    match q.val with
    | 0 => match σ 0 with
           | some _ => (pinSt 1 (by decide), true, Dir.R, fun _ => Dir.N)
           | none   => (pinSt 11 (by decide), false, Dir.N, fun _ => Dir.N)
    | 1 => (pinSt 2 (by decide), false, Dir.R, fun _ => Dir.N)
    | 2 => match σ 0 with
           | some b => (pinSt 3 (by decide), b, Dir.R, fun _ => Dir.R)
           | none   => (pinSt 11 (by decide), false, Dir.N, fun _ => Dir.N)
    | 3 => match σ 0 with
           | some b => (pinSt 4 (by decide), b, Dir.R, fun _ => Dir.R)
           | none   => (pinSt 11 (by decide), false, Dir.N, fun _ => Dir.N)
    | 4 => match σ 0 with
           | some b => (pinSt 5 (by decide), b, Dir.R, fun _ => Dir.R)
           | none   => (pinSt 11 (by decide), false, Dir.N, fun _ => Dir.N)
    | 5 => match σ 0 with
           | some b =>
               ((if b then pinSt 5 (by decide) else pinSt 6 (by decide)),
                b, Dir.R, fun _ => Dir.R)
           | none => (pinSt 11 (by decide), false, Dir.N, fun _ => Dir.N)
    | 6 => (pinSt 7 (by decide), false, Dir.R, fun _ => Dir.N)
    | 7 => (pinSt 0 (by decide), false, Dir.R, fun _ => Dir.N)
    | _ => (pinSt 11 (by decide), false, Dir.N, fun _ => Dir.N)

/-! ## Absorption -/

theorem pinM_absorbing : Absorbing pinM := by
  intro q σ w h
  have hq : q.val = 11 := of_decide_eq_true h
  have hqfin : q = pinSt 11 (by decide) := Fin.ext (by rw [hq]; rfl)
  subst hqfin
  simp [pinM, pinSt]

/-! ## Run primitives -/

theorem p_run_zero (c : Config 1 pinM) : run pinM 0 c = c := rfl

theorem p_run_one (c : Config 1 pinM) : run pinM 1 c = stepCfg pinM c := rfl

/-! ## Step lemmas -/

theorem p_step0_none (pre : BinStr) (L : List Bool) :
    stepCfg pinM
      { state := pinSt 0 (by decide), inputs := fun _ : Fin 1 => (⟨pre, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := pinSt 11 (by decide), inputs := fun _ : Fin 1 => (⟨pre, pre.length⟩ : InTape),
          work := ⟨L, false, []⟩ } := by
  have hr : InTape.read (⟨pre, pre.length⟩ : InTape) = none := intape_read_length pre
  simp only [stepCfg, pinM, pinSt, hr, InTape.move, Tape.move, Tape.write]

theorem p_step0_some (pre rest : BinStr) (b : Bool) (L : List Bool) :
    stepCfg pinM
      { state := pinSt 0 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := pinSt 1 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length⟩ : InTape),
          work := ⟨true :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ b :: rest, pre.length⟩ : InTape) = some b :=
    intape_read_append_cons pre rest b
  simp only [stepCfg, pinM, pinSt, hr, InTape.move, Tape.move, Tape.write, Tape.moveR]
  rfl

theorem p_step1 (it : InTape) (L : List Bool) :
    stepCfg pinM
      { state := pinSt 1 (by decide), inputs := fun _ : Fin 1 => it,
        work := ⟨L, false, []⟩ }
      = { state := pinSt 2 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨false :: L, false, []⟩ } := rfl

theorem p_step2 (pre rest : BinStr) (b : Bool) (L : List Bool) :
    stepCfg pinM
      { state := pinSt 2 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := pinSt 3 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length + 1⟩ : InTape),
          work := ⟨b :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ b :: rest, pre.length⟩ : InTape) = some b :=
    intape_read_append_cons pre rest b
  simp only [stepCfg, pinM, pinSt, hr, InTape.move, InTape.moveR, Tape.move,
    Tape.write, Tape.moveR]
  rfl

theorem p_step3 (pre rest : BinStr) (b : Bool) (L : List Bool) :
    stepCfg pinM
      { state := pinSt 3 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := pinSt 4 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length + 1⟩ : InTape),
          work := ⟨b :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ b :: rest, pre.length⟩ : InTape) = some b :=
    intape_read_append_cons pre rest b
  simp only [stepCfg, pinM, pinSt, hr, InTape.move, InTape.moveR, Tape.move,
    Tape.write, Tape.moveR]
  rfl

theorem p_step4 (pre rest : BinStr) (b : Bool) (L : List Bool) :
    stepCfg pinM
      { state := pinSt 4 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := pinSt 5 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length + 1⟩ : InTape),
          work := ⟨b :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ b :: rest, pre.length⟩ : InTape) = some b :=
    intape_read_append_cons pre rest b
  simp only [stepCfg, pinM, pinSt, hr, InTape.move, InTape.moveR, Tape.move,
    Tape.write, Tape.moveR]
  rfl

theorem p_step5_true (pre rest : BinStr) (L : List Bool) :
    stepCfg pinM
      { state := pinSt 5 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ true :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := pinSt 5 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ true :: rest, pre.length + 1⟩ : InTape),
          work := ⟨true :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ true :: rest, pre.length⟩ : InTape) = some true :=
    intape_read_append_cons pre rest true
  simp only [stepCfg, pinM, pinSt, hr, InTape.move, InTape.moveR, Tape.move,
    Tape.write, Tape.moveR]
  rfl

theorem p_step5_false (pre rest : BinStr) (L : List Bool) :
    stepCfg pinM
      { state := pinSt 5 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := pinSt 6 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ false :: rest, pre.length + 1⟩ : InTape),
          work := ⟨false :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ false :: rest, pre.length⟩ : InTape) = some false :=
    intape_read_append_cons pre rest false
  simp only [stepCfg, pinM, pinSt, hr, InTape.move, InTape.moveR, Tape.move,
    Tape.write, Tape.moveR]
  rfl

theorem p_step6 (it : InTape) (L : List Bool) :
    stepCfg pinM
      { state := pinSt 6 (by decide), inputs := fun _ : Fin 1 => it,
        work := ⟨L, false, []⟩ }
      = { state := pinSt 7 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨false :: L, false, []⟩ } := rfl

theorem p_step7 (it : InTape) (L : List Bool) :
    stepCfg pinM
      { state := pinSt 7 (by decide), inputs := fun _ : Fin 1 => it,
        work := ⟨L, false, []⟩ }
      = { state := pinSt 0 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨false :: L, false, []⟩ } := rfl

/-! ## Copying the unary run `1^v 0` -/

theorem p_step5_into (pre rest : BinStr) (L : List Bool) (v : Nat) :
    stepCfg pinM
      { state := pinSt 5 (by decide),
        inputs := fun _ : Fin 1 =>
          (⟨pre ++ List.replicate (v + 1) true ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := pinSt 5 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨(pre ++ [true]) ++ List.replicate v true ++ false :: rest,
              (pre ++ [true]).length⟩ : InTape),
          work := ⟨true :: L, false, []⟩ } := by
  have hd : pre ++ List.replicate (v + 1) true ++ false :: rest
      = pre ++ true :: (List.replicate v true ++ false :: rest) := by
    rw [List.replicate_succ]; simp [List.cons_append]
  simp only [hd]
  rw [p_step5_true]
  simp [List.append_assoc]

theorem pin_unary5 (L : List Bool) (pre rest : BinStr) (v : Nat) :
    run pinM (v + 1)
      { state := pinSt 5 (by decide),
        inputs := fun _ : Fin 1 =>
          (⟨pre ++ List.replicate v true ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := pinSt 6 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ List.replicate v true ++ false :: rest, pre.length + (v + 1)⟩ : InTape),
          work := ⟨(false :: List.replicate v true) ++ L, false, []⟩ } := by
  induction v generalizing pre L with
  | zero =>
      simp only [List.replicate_zero, List.append_nil, run]
      rw [p_step5_false]
      simp
  | succ v ih =>
      rw [show (v + 1 + 1 : Nat) = 1 + (v + 1) from by omega, run_add_steps]
      simp only [p_run_one]
      rw [p_step5_into, ih]
      simp [List.replicate_succ, List.cons_append, List.append_assoc,
        List.nil_append, List.length_append, List.length_cons, List.length_nil,
        Nat.add_assoc, replicate_true_cons]

/-! ## Copying one literal's block `encClause [l]` -/

/-- Steps to emit `encClause [l]` from `encLit l`: `v + 8` = `|encClause [l]|`. -/
def pinLitSteps (l : Lit) : Nat := l.var + 8

/-- Final work-stack identity: after copying `encLit l` between the clause tag
`[true,false]` and the terminator `[false,false]`, the stack, read right-to-left,
is the reverse of `encClause [l]`. -/
theorem pin_work_final (v : Nat) (p : Bool) (L : List Bool) :
    false :: false :: ((false :: List.replicate v true) ++
        (p :: true :: false :: false :: true :: L))
      = (encClause [Lit.mk v p]).reverse ++ L := by
  simp [encClause, encLit, List.reverse_append, List.reverse_replicate, List.append_assoc]

/-- Starting at state `0`, emit `encClause [l]` from the input literal
`encLit l`, returning to state `0` at the next literal. -/
theorem pin_lit_run (l : Lit) (pre rest : BinStr) (L : List Bool) :
    run pinM (pinLitSteps l)
      { state := pinSt 0 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ encLit l ++ rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := pinSt 0 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ encLit l ++ rest, pre.length + (encLit l).length⟩ : InTape),
          work := ⟨(encClause [l]).reverse ++ L, false, []⟩ } := by
  obtain ⟨v, p⟩ := l
  have hD : pre ++ encLit (⟨v, p⟩ : Lit) ++ rest
      = pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest) := by
    simp [encLit, List.append_assoc]
  rw [show pinLitSteps (⟨v, p⟩ : Lit)
        = 1 + (1 + (1 + (1 + (1 + ((v + 1) + (1 + 1))))) ) by
    simp only [pinLitSteps]; omega]
  rw [hD, run_add_steps]
  simp only [p_run_one]
  rw [p_step0_some pre (true :: p :: (List.replicate v true ++ false :: rest)) false L]
  rw [run_add_steps, p_run_one]
  rw [p_step1]
  rw [run_add_steps, p_run_one]
  rw [p_step2 pre (true :: p :: (List.replicate v true ++ false :: rest)) false
    (false :: true :: L)]
  rw [show pre.length + 1 = (pre ++ [false]).length by simp]
  rw [show pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest)
        = (pre ++ [false]) ++ true :: p :: (List.replicate v true ++ false :: rest) by
    simp [List.append_assoc]]
  rw [run_add_steps, p_run_one]
  rw [p_step3 (pre ++ [false]) (p :: (List.replicate v true ++ false :: rest)) true
    (false :: false :: true :: L)]
  rw [show (pre ++ [false]).length + 1 = (pre ++ [false, true]).length by simp]
  rw [show (pre ++ [false]) ++ true :: p :: (List.replicate v true ++ false :: rest)
        = (pre ++ [false, true]) ++ p :: (List.replicate v true ++ false :: rest) by
    simp [List.append_assoc]]
  rw [run_add_steps, p_run_one]
  rw [p_step4 (pre ++ [false, true]) (List.replicate v true ++ false :: rest) p
    (true :: false :: false :: true :: L)]
  rw [show (pre ++ [false, true]).length + 1 = (pre ++ [false, true, p]).length by simp]
  rw [show (pre ++ [false, true]) ++ p :: (List.replicate v true ++ false :: rest)
        = (pre ++ [false, true, p]) ++ List.replicate v true ++ false :: rest by
    simp [List.append_assoc]]
  rw [run_add_steps]
  rw [pin_unary5 (p :: true :: false :: false :: true :: L) (pre ++ [false, true, p]) rest v]
  rw [run_add_steps, p_run_one]
  rw [p_run_one]
  rw [p_step6, p_step7]
  rw [pin_work_final v p L]
  rw [show (pre ++ [false, true, p]) ++ List.replicate v true ++ false :: rest
        = pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest) by
    simp [List.append_assoc]]
  have hp3 : (pre ++ [false, true, p]).length = pre.length + 3 := by
    simp [List.length_append]
  have he4 : (encLit (⟨v, p⟩ : Lit)).length = v + 4 := by simp [encLit]
  rw [show (pre ++ [false, true, p]).length + (v + 1)
        = pre.length + (encLit (⟨v, p⟩ : Lit)).length by omega]

/-! ## The driver over a literal list -/

/-- Total steps to emit the whole pin block and halt. -/
def pinSteps (lits : List Lit) : Nat := (lits.map pinLitSteps).sum + 1

theorem pinSteps_nil : pinSteps [] = 1 := by simp [pinSteps]

theorem pinSteps_cons (l : Lit) (ls : List Lit) :
    pinSteps (l :: ls) = pinLitSteps l + pinSteps ls := by
  simp only [pinSteps, List.map_cons, List.sum_cons]
  omega

theorem pin_list_run (lits : List Lit) (pre : BinStr) (L : List Bool) :
    run pinM (pinSteps lits)
      { state := pinSt 0 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ pinIn lits, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := pinSt 11 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ pinIn lits, (pre ++ pinIn lits).length⟩ : InTape),
          work := ⟨(pinOut lits).reverse ++ L, false, []⟩ } := by
  induction lits generalizing pre L with
  | nil =>
      rw [pinSteps_nil]
      simp only [pinIn, List.flatMap_nil, List.append_nil, pinOut, List.reverse_nil,
        List.nil_append]
      simp only [run]
      rw [p_step0_none]
  | cons l ls ih =>
      rw [pinSteps_cons, run_add_steps]
      rw [show pinIn (l :: ls) = encLit l ++ pinIn ls by simp [pinIn]]
      rw [show pre ++ (encLit l ++ pinIn ls) = pre ++ encLit l ++ pinIn ls by
        simp [List.append_assoc]]
      rw [pin_lit_run l pre (pinIn ls) L]
      rw [show pre.length + (encLit l).length = (pre ++ encLit l).length by
        simp [List.length_append]]
      rw [show pre ++ encLit l ++ pinIn ls = (pre ++ encLit l) ++ pinIn ls by
        simp [List.append_assoc]]
      rw [ih (pre ++ encLit l) ((encClause [l]).reverse ++ L)]
      simp [pinOut, pinIn, List.flatMap_cons, List.reverse_append, List.append_assoc]

/-- **Exact run of the pin-block emitter.**  On `pinIn lits` the machine halts
after exactly `pinSteps lits` steps, and the work-tape content is `pinOut lits`
followed by the single blank cell the head rests on. -/
theorem pinM_run (lits : List Lit) :
    (run pinM (pinSteps lits) (startCfg pinM (fun _ : Fin 1 => pinIn lits))).state
        = pinSt 11 (by decide) ∧
    Tape.content (run pinM (pinSteps lits) (startCfg pinM (fun _ : Fin 1 => pinIn lits))).work
        = pinOut lits ++ [false] := by
  have h := pin_list_run lits [] []
  simp only [List.nil_append] at h
  rw [show startCfg pinM (fun _ : Fin 1 => pinIn lits)
        = { state := pinSt 0 (by decide),
            inputs := fun _ : Fin 1 => (⟨pinIn lits, ([] : BinStr).length⟩ : InTape),
            work := (⟨[], false, []⟩ : Tape) } from rfl]
  rw [h]
  refine ⟨rfl, ?_⟩
  simp [Tape.content, List.reverse_reverse]

/-- Dropping the resting blank cell leaves exactly `pinOut lits`. -/
theorem pinM_emitted (lits : List Lit) :
    (Tape.content
      (run pinM (pinSteps lits) (startCfg pinM (fun _ : Fin 1 => pinIn lits))).work).dropLast
        = pinOut lits := by
  rw [(pinM_run lits).2, List.dropLast_concat]

/-! ## Correspondence to `pinInputs` -/

/-- Feeding the pin literals of `x` (with offset `N.gates.length`), the emitted
word is exactly the clause-by-clause serialisation of `pinInputs N x.length
(bitOf x)`. -/
theorem pinM_emits_pinInputs (N : Netlist) (x : BinStr) :
    (Tape.content
      (run pinM (pinSteps (pinLitsOf N.gates.length x))
        (startCfg pinM (fun _ : Fin 1 => pinIn (pinLitsOf N.gates.length x)))).work).dropLast
        = (pinInputs N x.length (bitOf x)).flatMap encClause := by
  rw [pinM_emitted, pinOut, pinInputs_eq_pinLitsOf, List.flatMap_map]

/-- `encCNF` as the framed clause serialisation. -/
theorem encCNF_eq_frame (C : CNF) :
    encCNF C = [true, true] ++ C.flatMap encClause ++ [false, false] := rfl

/-- **Framed output.**  The whole serialisation `encCNF (pinInputs …)` is the
two-bit frame around the machine's emitted word. -/
theorem pinM_encCNF (N : Netlist) (x : BinStr) :
    encCNF (pinInputs N x.length (bitOf x))
      = [true, true] ++
        (Tape.content
          (run pinM (pinSteps (pinLitsOf N.gates.length x))
            (startCfg pinM (fun _ : Fin 1 => pinIn (pinLitsOf N.gates.length x)))).work).dropLast
        ++ [false, false] := by
  rw [encCNF_eq_frame, pinM_emits_pinInputs]

/-! ## Splicing onto a preceding serialised clause block -/

/-- The pin block splices onto any preceding clause block `A`: the serialisation
of `A ++ pins` is `A`'s body followed by the machine's emitted pin block. -/
theorem encCNF_append_pinBlock (A : CNF) (lits : List Lit) :
    encCNF (A ++ lits.map (fun l => [l]))
      = [true, true] ++ A.flatMap encClause ++ pinOut lits ++ [false, false] := by
  rw [encCNF_eq_frame]
  simp [List.flatMap_append, pinOut, List.flatMap_map, List.append_assoc]

/-- The same splice with the pin block given by `pinInputs`: on the serialised
`tseitinNet`/preceding clauses, the machine's emitted word completes
`encCNF (A ++ pinInputs …)`.  This is precisely how `pinnedCNF = tseitinNet N ++
pinInputs N x.length (bitOf x)` is serialised. -/
theorem encCNF_append_pinInputs (A : CNF) (N : Netlist) (x : BinStr) :
    encCNF (A ++ pinInputs N x.length (bitOf x))
      = [true, true] ++ A.flatMap encClause ++
        (Tape.content
          (run pinM (pinSteps (pinLitsOf N.gates.length x))
            (startCfg pinM (fun _ : Fin 1 => pinIn (pinLitsOf N.gates.length x)))).work).dropLast
        ++ [false, false] := by
  rw [pinInputs_eq_pinLitsOf, encCNF_append_pinBlock,
    ← pinM_emitted (pinLitsOf N.gates.length x)]

/-! ## The pass is linear in its input -/

theorem pinLitSteps_eq (l : Lit) : pinLitSteps l = (encLit l).length + 4 := by
  obtain ⟨v, p⟩ := l
  simp [pinLitSteps, encLit]

/-- Summing the serialised literal lengths recovers the input length. -/
theorem sum_map_encLit_length (lits : List Lit) :
    (lits.map (fun l => (encLit l).length)).sum = (pinIn lits).length := by
  unfold pinIn
  induction lits with
  | nil => simp
  | cons l ls ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]

/-- Adding the constant `4` to every entry adds `4·(length)`. -/
theorem sum_map_add_four (f : Lit → Nat) (lits : List Lit) :
    (lits.map (fun l => f l + 4)).sum = (lits.map f).sum + 4 * lits.length := by
  induction lits with
  | nil => simp
  | cons l ls ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Exact step count: each literal's block is `4` bits longer than its input
token, plus the final halt read. -/
theorem pinSteps_eq (lits : List Lit) :
    pinSteps lits = (pinIn lits).length + 4 * lits.length + 1 := by
  unfold pinSteps
  have hmap : lits.map pinLitSteps = lits.map (fun l => (encLit l).length + 4) := by
    apply List.map_congr_left
    intro l _
    exact pinLitSteps_eq l
  rw [hmap, sum_map_add_four, sum_map_encLit_length]

/-- Each `encLit` token has length at least four, so `4·length ≤ |pinIn|`. -/
theorem four_mul_length_le (lits : List Lit) :
    4 * lits.length ≤ (pinIn lits).length := by
  unfold pinIn
  induction lits with
  | nil => simp
  | cons l ls ih =>
      obtain ⟨v, p⟩ := l
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have hlen : (encLit (⟨v, p⟩ : Lit)).length = v + 4 := by simp [encLit]
      omega

/-- The exact step count is at most twice the input length (plus one): the pass
is linear in the serialised pin literals. -/
theorem pinSteps_le (lits : List Lit) :
    pinSteps lits ≤ 2 * (pinIn lits).length + 1 := by
  rw [pinSteps_eq]
  have h := four_mul_length_le lits
  omega

/-! ## Axiom footprints -/

#print axioms pinInputs_eq_pinLitsOf
#print axioms pinIn_pinLitsOf
#print axioms pinM_absorbing
#print axioms pin_unary5
#print axioms pin_lit_run
#print axioms pin_list_run
#print axioms pinM_run
#print axioms pinM_emitted
#print axioms pinM_emits_pinInputs
#print axioms pinM_encCNF
#print axioms encCNF_append_pinBlock
#print axioms encCNF_append_pinInputs
#print axioms pinSteps_le

end PVNP
