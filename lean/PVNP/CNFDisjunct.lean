/-
The disjunct driver of the Cook–Levin `orCNF` construction.

`orCNF ds` (see `PVNP.CookLevinLang`) is
```
[(y_0 ∨ … ∨ y_{m-1})]  ++  ⋃_i guardedClauses i m (ds[i])
guardedClauses i m C = (shiftCNF m C).map (fun cl => ⟨i,false⟩ :: cl)
```
The guard block of the `i`-th disjunct is the list of clauses
`(¬y_i ∨ cl)` for `cl ∈ shiftCNF m (ds[i])`, where `y_i = ⟨i,true⟩`.
`PVNP.CNFSel` builds the one-clause workhorse `selClauseM`, which emits
`encClause (¬y ∨ c)` from `encLit y ++ encClause c`.

This file builds the whole guard block: a single-tape machine `disjunctM`
that, on a clause list `C` with every clause tagged by the selector code,
emits the concatenation of the serialisations `encClause (¬y ∨ c)`.

Input convention (chosen layout; explicit delimitation)
-------------------------------------------------------
The input is the selector-spliced clause list

    block y c        := encLit y ++ encClause c
    disjunctIn y C   := C.flatMap (block y)

i.e. `encLit y` immediately precedes every clause's serialisation.  The
selector code is *repeated per clause*: this is the layout that makes the
driver linear.  Each block is self-delimiting (`encLit` and `encClause` are
prefix codes, and the clause body ends with its `[false,false]` terminator),
so the machine can parse clause boundaries without lookahead counters.  The
end of the input — detected by reading `none` — delimits the clause list.
(The unprefixed layout `encLit y ++ encCNF C`, with the selector code read
once, cannot be processed in linear time with one read-only input tape and one
work tape: every clause would have to re-read the code, and the input head
distance to it grows with the clause index, giving a quadratic scan.  See the
report.)

What is proved
--------------
* `disjunctM_run`: on `disjunctIn y C` the machine halts after exactly
  `|disjunctIn y C| + 3·|C| + 1` steps with
  `disjunctOut y C = C.flatMap (fun c => encClause (¬y ∨ c))` on the work tape.
  Since each block has length `≥ 4`, this is `Θ(input size)`.
* `disjunctM_emits_guard`: for `C = ds[i]`, `y = y_i`, the emitted word is the
  concatenation of the serialisations of the guard clauses
  `guardedClauses i ds.length ds[i]`, and every one of those clauses lies in
  `orCNF ds`.

No `sorry`, no new `axiom`, no `native_decide`.
-/
import PVNP.CNFSel

namespace PVNP

open Tseitin

/-! ## The machine -/

/-- `Fin 14` constructor with an explicit bound, mirroring `CNFSel.selSt`. -/
def dSt (n : Nat) (h : n < 14) : Fin 14 := ⟨n, h⟩

@[simp] theorem dSt_val (n : Nat) (h : n < 14) : (dSt n h).val = n := rfl

/-! State chart of `disjunctM`.

```
 12  start / end-of-block check: read input;
       `none`  -> 13 (halt)
       `some`  -> 0 (begin a block, input head not moved)
  0  write clause tag bit0 `true`                         -> 1   (work R)
  1  write clause tag bit1 `false`                        -> 2   (work R)
  2  consume selector tag bit0; write `false`             -> 3   (work R, input R)
  3  consume selector tag bit1; write `true`              -> 4   (work R, input R)
  4  read polarity p; write `!p`                          -> 5   (work R, input R)
  5  copy unary run `1^v`, terminator `false` goes        -> 6   (work R, input R)
  6  skip clause tag bit0                                 -> 7   (input R)
  7  skip clause tag bit1                                 -> 8   (input R)
  8  two-bit read A: write it                             -> 9   (work R, input R)
  9  two-bit read B: write it; `true` -> literal, `false` -> clause end
         `true`                                           -> 10
         `false`                                          -> 12
 10  read literal polarity, write it                      -> 11  (work R, input R)
 11  copy literal unary run `1^v`, terminator `false`     -> 8   (work R, input R)
 13  halt
```
-/
@[reducible] def disjunctM : Machine 1 where
  Q := 14
  start := dSt 12 (by decide)
  isHalt := fun q => decide (q.val = 13)
  accept := fun _ => true
  step := fun q σ _ =>
    match q.val with
    | 0 => (dSt 1 (by decide), true, Dir.R, fun _ => Dir.N)
    | 1 => (dSt 2 (by decide), false, Dir.R, fun _ => Dir.N)
    | 2 => (dSt 3 (by decide), false, Dir.R, fun _ => Dir.R)
    | 3 => (dSt 4 (by decide), true, Dir.R, fun _ => Dir.R)
    | 4 => match σ 0 with
           | some p => (dSt 5 (by decide), !p, Dir.R, fun _ => Dir.R)
           | none => (dSt 13 (by decide), false, Dir.N, fun _ => Dir.N)
    | 5 => match σ 0 with
           | some b =>
               ((if b then dSt 5 (by decide) else dSt 6 (by decide)),
                b, Dir.R, fun _ => Dir.R)
           | none => (dSt 13 (by decide), false, Dir.N, fun _ => Dir.N)
    | 6 => (dSt 7 (by decide), false, Dir.N, fun _ => Dir.R)
    | 7 => (dSt 8 (by decide), false, Dir.N, fun _ => Dir.R)
    | 8 => match σ 0 with
           | some a => (dSt 9 (by decide), a, Dir.R, fun _ => Dir.R)
           | none => (dSt 13 (by decide), false, Dir.N, fun _ => Dir.N)
    | 9 => match σ 0 with
           | some b =>
               ((if b then dSt 10 (by decide) else dSt 12 (by decide)),
                b, Dir.R, fun _ => Dir.R)
           | none => (dSt 13 (by decide), false, Dir.N, fun _ => Dir.N)
    | 10 => match σ 0 with
            | some p => (dSt 11 (by decide), p, Dir.R, fun _ => Dir.R)
            | none => (dSt 13 (by decide), false, Dir.N, fun _ => Dir.N)
    | 11 => match σ 0 with
            | some b =>
                ((if b then dSt 11 (by decide) else dSt 8 (by decide)),
                 b, Dir.R, fun _ => Dir.R)
            | none => (dSt 13 (by decide), false, Dir.N, fun _ => Dir.N)
    | 12 => match σ 0 with
            | some _ => (dSt 0 (by decide), false, Dir.N, fun _ => Dir.N)
            | none => (dSt 13 (by decide), false, Dir.N, fun _ => Dir.N)
    | _ => (dSt 13 (by decide), false, Dir.N, fun _ => Dir.N)

/-! ## Absorption -/

theorem disjunctM_absorbing : Absorbing disjunctM := by
  intro q σ w h
  have hq : q.val = 13 := of_decide_eq_true h
  have hqfin : q = dSt 13 (by decide) := Fin.ext (by rw [hq]; rfl)
  subst hqfin
  simp [disjunctM, dSt]

/-! ## Run primitives -/

theorem d_run_zero (c : Config 1 disjunctM) : run disjunctM 0 c = c := rfl

theorem d_run_one (c : Config 1 disjunctM) : run disjunctM 1 c = stepCfg disjunctM c := rfl

/-! ## Step lemmas -/

theorem d_step0 (it : InTape) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 0 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := dSt 1 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨true :: L, false, []⟩ } := rfl

theorem d_step1 (it : InTape) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 1 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := dSt 2 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨false :: L, false, []⟩ } := rfl

theorem d_step2 (it : InTape) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 2 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := dSt 3 (by decide), inputs := fun _ : Fin 1 => it.move Dir.R,
          work := ⟨false :: L, false, []⟩ } := rfl

theorem d_step3 (it : InTape) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 3 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := dSt 4 (by decide), inputs := fun _ : Fin 1 => it.move Dir.R,
          work := ⟨true :: L, false, []⟩ } := rfl

theorem d_step4 (pre rest : BinStr) (p : Bool) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 4 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ p :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 5 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ p :: rest, pre.length + 1⟩ : InTape),
          work := ⟨(!p) :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ p :: rest, pre.length⟩ : InTape) = some p :=
    intape_read_append_cons pre rest p
  simp only [stepCfg, disjunctM, dSt, hr, InTape.move, InTape.moveR,
    Tape.move, Tape.write, Tape.moveR]
  rfl

theorem d_step5_true (pre rest : BinStr) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 5 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ true :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 5 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ true :: rest, pre.length + 1⟩ : InTape),
          work := ⟨true :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ true :: rest, pre.length⟩ : InTape) = some true :=
    intape_read_append_cons pre rest true
  simp only [stepCfg, disjunctM, dSt, hr, InTape.move, InTape.moveR,
    Tape.move, Tape.write, Tape.moveR]
  rfl

theorem d_step5_false (pre rest : BinStr) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 5 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 6 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ false :: rest, pre.length + 1⟩ : InTape),
          work := ⟨false :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ false :: rest, pre.length⟩ : InTape) = some false :=
    intape_read_append_cons pre rest false
  simp only [stepCfg, disjunctM, dSt, hr, InTape.move, InTape.moveR,
    Tape.move, Tape.write, Tape.moveR]
  rfl

theorem d_step6 (it : InTape) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 6 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := dSt 7 (by decide), inputs := fun _ : Fin 1 => it.move Dir.R,
          work := ⟨L, false, []⟩ } := rfl

theorem d_step7 (it : InTape) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 7 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := dSt 8 (by decide), inputs := fun _ : Fin 1 => it.move Dir.R,
          work := ⟨L, false, []⟩ } := rfl

theorem d_step8 (pre rest : BinStr) (a : Bool) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 8 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ a :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 9 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ a :: rest, pre.length + 1⟩ : InTape),
          work := ⟨a :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ a :: rest, pre.length⟩ : InTape) = some a :=
    intape_read_append_cons pre rest a
  simp only [stepCfg, disjunctM, dSt, hr, InTape.move, InTape.moveR,
    Tape.move, Tape.write, Tape.moveR]
  rfl

theorem d_step9_true (pre rest : BinStr) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 9 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ true :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 10 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ true :: rest, pre.length + 1⟩ : InTape),
          work := ⟨true :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ true :: rest, pre.length⟩ : InTape) = some true :=
    intape_read_append_cons pre rest true
  simp only [stepCfg, disjunctM, dSt, hr, InTape.move, InTape.moveR,
    Tape.move, Tape.write, Tape.moveR]
  rfl

theorem d_step9_false (pre rest : BinStr) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 9 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 12 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ false :: rest, pre.length + 1⟩ : InTape),
          work := ⟨false :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ false :: rest, pre.length⟩ : InTape) = some false :=
    intape_read_append_cons pre rest false
  simp only [stepCfg, disjunctM, dSt, hr, InTape.move, InTape.moveR,
    Tape.move, Tape.write, Tape.moveR]
  rfl

theorem d_step10 (pre rest : BinStr) (p : Bool) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 10 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ p :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 11 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ p :: rest, pre.length + 1⟩ : InTape),
          work := ⟨p :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ p :: rest, pre.length⟩ : InTape) = some p :=
    intape_read_append_cons pre rest p
  simp only [stepCfg, disjunctM, dSt, hr, InTape.move, InTape.moveR,
    Tape.move, Tape.write, Tape.moveR]
  rfl

theorem d_step11_true (pre rest : BinStr) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 11 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ true :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 11 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ true :: rest, pre.length + 1⟩ : InTape),
          work := ⟨true :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ true :: rest, pre.length⟩ : InTape) = some true :=
    intape_read_append_cons pre rest true
  simp only [stepCfg, disjunctM, dSt, hr, InTape.move, InTape.moveR,
    Tape.move, Tape.write, Tape.moveR]
  rfl

theorem d_step11_false (pre rest : BinStr) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 11 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 8 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ false :: rest, pre.length + 1⟩ : InTape),
          work := ⟨false :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ false :: rest, pre.length⟩ : InTape) = some false :=
    intape_read_append_cons pre rest false
  simp only [stepCfg, disjunctM, dSt, hr, InTape.move, InTape.moveR,
    Tape.move, Tape.write, Tape.moveR]
  rfl

theorem d_step12_none (pre : BinStr) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 12 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 13 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre, pre.length⟩ : InTape),
          work := ⟨L, false, []⟩ } := by
  have hr : InTape.read (⟨pre, pre.length⟩ : InTape) = none := intape_read_length pre
  simp only [stepCfg, disjunctM, dSt, hr, InTape.move, Tape.move, Tape.write]

theorem d_step12_some (pre rest : BinStr) (b : Bool) (L : List Bool) :
    stepCfg disjunctM
      { state := dSt 12 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 0 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length⟩ : InTape),
          work := ⟨L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ b :: rest, pre.length⟩ : InTape) = some b :=
    intape_read_append_cons pre rest b
  simp only [stepCfg, disjunctM, dSt, hr, InTape.move, Tape.move, Tape.write]

/-! ## Copying a unary run `1^v 0` -/

theorem step_from5_into (pre rest : BinStr) (L : List Bool) (v : Nat) :
    stepCfg disjunctM
      { state := dSt 5 (by decide),
        inputs := fun _ : Fin 1 =>
          (⟨pre ++ List.replicate (v + 1) true ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 5 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨(pre ++ [true]) ++ List.replicate v true ++ false :: rest,
              (pre ++ [true]).length⟩ : InTape),
          work := ⟨true :: L, false, []⟩ } := by
  have hd : pre ++ List.replicate (v + 1) true ++ false :: rest
      = pre ++ true :: (List.replicate v true ++ false :: rest) := by
    rw [List.replicate_succ]; simp [List.cons_append]
  simp only [hd]
  rw [d_step5_true]
  simp [List.append_assoc]

theorem unary5 (L : List Bool) (pre rest : BinStr) (v : Nat) :
    run disjunctM (v + 1)
      { state := dSt 5 (by decide),
        inputs := fun _ : Fin 1 =>
          (⟨pre ++ List.replicate v true ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 6 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ List.replicate v true ++ false :: rest, pre.length + (v + 1)⟩ : InTape),
          work := ⟨(false :: List.replicate v true) ++ L, false, []⟩ } := by
  induction v generalizing pre L with
  | zero =>
      simp only [List.replicate_zero, List.append_nil, List.nil_append, run]
      rw [d_step5_false]
      simp
  | succ v ih =>
      rw [show (v + 1 + 1 : Nat) = 1 + (v + 1) from by omega, run_add_steps]
      simp only [d_run_one, d_run_zero]
      rw [step_from5_into, ih]
      simp [List.replicate_succ, List.cons_append, List.append_assoc,
        List.nil_append, List.length_append, List.length_cons, List.length_nil,
        Nat.add_assoc, replicate_true_cons]

theorem step_from11_into (pre rest : BinStr) (L : List Bool) (v : Nat) :
    stepCfg disjunctM
      { state := dSt 11 (by decide),
        inputs := fun _ : Fin 1 =>
          (⟨pre ++ List.replicate (v + 1) true ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 11 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨(pre ++ [true]) ++ List.replicate v true ++ false :: rest,
              (pre ++ [true]).length⟩ : InTape),
          work := ⟨true :: L, false, []⟩ } := by
  have hd : pre ++ List.replicate (v + 1) true ++ false :: rest
      = pre ++ true :: (List.replicate v true ++ false :: rest) := by
    rw [List.replicate_succ]; simp [List.cons_append]
  simp only [hd]
  rw [d_step11_true]
  simp [List.append_assoc]

theorem unary11 (L : List Bool) (pre rest : BinStr) (v : Nat) :
    run disjunctM (v + 1)
      { state := dSt 11 (by decide),
        inputs := fun _ : Fin 1 =>
          (⟨pre ++ List.replicate v true ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 8 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ List.replicate v true ++ false :: rest, pre.length + (v + 1)⟩ : InTape),
          work := ⟨(false :: List.replicate v true) ++ L, false, []⟩ } := by
  induction v generalizing pre L with
  | zero =>
      simp only [List.replicate_zero, List.append_nil, List.nil_append, run]
      rw [d_step11_false]
      simp
  | succ v ih =>
      rw [show (v + 1 + 1 : Nat) = 1 + (v + 1) from by omega, run_add_steps]
      simp only [d_run_one, d_run_zero]
      rw [step_from11_into, ih]
      simp [List.replicate_succ, List.cons_append, List.append_assoc,
        List.nil_append, List.length_append, List.length_cons, List.length_nil,
        Nat.add_assoc, replicate_true_cons]

/-- Two one-input tape families with the same data and equal head positions are
equal; this discharges the position arithmetic in the run lemmas. -/
theorem ipos_congr (a : BinStr) (m n : Nat) (h : m = n) :
    (fun _ : Fin 1 => (⟨a, m⟩ : InTape)) = (fun _ : Fin 1 => (⟨a, n⟩ : InTape)) := by
  funext i; rw [h]

/-! ## Copying one literal `encLit l` -/

/-- Number of steps to copy one literal and return to the two-bit reader `8`. -/
def litSteps (l : Lit) : Nat := l.var + 4

theorem encLit_reverse (l : Lit) :
    (encLit l).reverse = false :: (List.replicate l.var true ++ [l.pos, true, false]) := by
  obtain ⟨v, p⟩ := l
  simp [encLit, List.reverse_append, List.reverse_replicate, List.append_assoc]

/-- Starting at state `8`, copy one literal's serialisation `encLit l`, return
to state `8`, advancing the input by `|encLit l|` and appending its reverse to
the work-left stack. -/
theorem lit_run (l : Lit) (pre rest : BinStr) (L : List Bool) :
    run disjunctM (litSteps l)
      { state := dSt 8 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ encLit l ++ rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 8 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ encLit l ++ rest, pre.length + (encLit l).length⟩ : InTape),
          work := ⟨(encLit l).reverse ++ L, false, []⟩ } := by
  obtain ⟨v, p⟩ := l
  have hD : pre ++ encLit (⟨v, p⟩ : Lit) ++ rest
      = pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest) := by
    simp [encLit, List.append_assoc]
  have hlen : (encLit (⟨v, p⟩ : Lit)).length = v + 4 := by simp [encLit]
  have hrev := encLit_reverse (⟨v, p⟩ : Lit)
  rw [show litSteps (⟨v, p⟩ : Lit) = 1 + (1 + (1 + (v + 1))) by
    simp only [litSteps]; omega]
  rw [hD, run_add_steps]
  simp only [d_run_one]
  rw [d_step8 pre (true :: p :: (List.replicate v true ++ false :: rest)) false L]
  rw [run_add_steps]
  simp only [d_run_one]
  rw [show pre.length + 1 = (pre ++ [false]).length by simp]
  rw [show pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest)
        = (pre ++ [false]) ++ true :: (p :: (List.replicate v true ++ false :: rest))
      by simp [List.append_assoc]]
  rw [d_step9_true (pre ++ [false]) (p :: (List.replicate v true ++ false :: rest))
    (false :: L)]
  rw [run_add_steps]
  simp only [d_run_one]
  rw [show (pre ++ [false]).length + 1 = (pre ++ [false, true]).length by simp]
  rw [show (pre ++ [false]) ++ true :: (p :: (List.replicate v true ++ false :: rest))
        = (pre ++ [false, true]) ++ p :: (List.replicate v true ++ false :: rest)
      by simp [List.append_assoc]]
  rw [d_step10 (pre ++ [false, true]) (List.replicate v true ++ false :: rest) p
    (true :: false :: L)]
  rw [show (pre ++ [false, true]).length + 1 = (pre ++ [false, true, p]).length by simp]
  rw [show (pre ++ [false, true]) ++ p :: (List.replicate v true ++ false :: rest)
        = (pre ++ [false, true, p]) ++ List.replicate v true ++ false :: rest
      by simp [List.append_assoc]]
  rw [unary11 (p :: true :: false :: L) (pre ++ [false, true, p]) rest v]
  simp [hlen, hrev, List.append_assoc, List.reverse_append, List.reverse_replicate]
  exact ipos_congr _ _ _ (by omega)

/-! ## Copying a clause body `c.flatMap encLit ++ [false,false]` -/

/-- Steps to copy a clause body, from the two-bit reader `8` to the check
state `12`: one `v+4` per literal, plus `2` for the `[false,false]` terminator. -/
def bodySteps (c : Clause) : Nat := (c.map litSteps).sum + 2

theorem bodySteps_cons (l : Lit) (ls : Clause) :
    bodySteps (l :: ls) = litSteps l + bodySteps ls := by
  simp only [bodySteps, List.map_cons, List.sum_cons]
  omega

theorem body_run (c : Clause) (rest pre : BinStr) (L : List Bool) :
    run disjunctM (bodySteps c)
      { state := dSt 8 (by decide),
        inputs := fun _ : Fin 1 =>
          (⟨pre ++ (c.flatMap encLit ++ [false, false]) ++ rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 12 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ (c.flatMap encLit ++ [false, false]) ++ rest,
              pre.length + (c.flatMap encLit ++ [false, false]).length⟩ : InTape),
          work := ⟨(c.flatMap encLit ++ [false, false]).reverse ++ L, false, []⟩ } := by
  induction c generalizing pre L with
  | nil =>
      simp only [List.flatMap_nil, List.nil_append]
      rw [show (pre ++ [false, false]) ++ rest = pre ++ false :: false :: rest by
        simp [List.append_assoc]]
      rw [show bodySteps [] = 2 by simp [bodySteps]]
      rw [show (2 : Nat) = 1 + 1 from rfl, run_add_steps, d_run_one, d_run_one]
      rw [d_step8 pre (false :: rest) false L]
      rw [show pre.length + 1 = (pre ++ [false]).length by simp]
      rw [show pre ++ false :: false :: rest = (pre ++ [false]) ++ false :: rest by
        simp [List.append_assoc]]
      rw [d_step9_false (pre ++ [false]) rest (false :: L)]
      simp [List.append_assoc]
  | cons l ls ih =>
      rw [bodySteps_cons]
      rw [show (l :: ls).flatMap encLit ++ [false, false]
            = encLit l ++ (ls.flatMap encLit ++ [false, false]) by
        rw [List.flatMap_cons]; simp [List.append_assoc]]
      rw [show pre ++ (encLit l ++ (ls.flatMap encLit ++ [false, false])) ++ rest
            = pre ++ encLit l ++ ((ls.flatMap encLit ++ [false, false]) ++ rest) by
        simp [List.append_assoc]]
      rw [run_add_steps]
      rw [lit_run l pre ((ls.flatMap encLit ++ [false, false]) ++ rest) L]
      rw [show pre.length + (encLit l).length = (pre ++ encLit l).length by simp]
      rw [show pre ++ encLit l ++ ((ls.flatMap encLit ++ [false, false]) ++ rest)
            = (pre ++ encLit l) ++ (ls.flatMap encLit ++ [false, false]) ++ rest by
        simp [List.append_assoc]]
      rw [ih (pre ++ encLit l) ((encLit l).reverse ++ L)]
      simp [List.reverse_append, List.append_assoc]
      exact ipos_congr _ _ _ (by omega)

/-! ## One block `encLit y ++ encClause c` -/

/-- The serialisation of one block. -/
def blockIn (y : Lit) (c : Clause) : BinStr := encLit y ++ encClause c

/-- The same block, with the tag/literal structure expanded (a syntactic normal
form used by the run proof). -/
def blockBits (y : Lit) (c : Clause) : BinStr :=
  [false, true, y.pos] ++ List.replicate y.var true ++ [false] ++ [true, false]
    ++ (c.flatMap encLit ++ [false, false])

theorem blockBits_eq (y : Lit) (c : Clause) : blockIn y c = blockBits y c := by
  obtain ⟨v, p⟩ := y
  simp [blockIn, blockBits, encLit, encClause, List.append_assoc]

/-- Steps to traverse the header of a block: the clause tag `10`, the selector
tag, the polarity and its unary index, and the clause tag `10` of `encClause c`. -/
def coreSteps (y : Lit) (c : Clause) : Nat := (y.var + 8) + bodySteps c

/-- Steps for a whole block, including the end-of-block input check at state `12`. -/
def blockSteps (y : Lit) (c : Clause) : Nat := coreSteps y c + 1

/-- Two steps emitting the clause tag `true,false`. -/
theorem d_header (it : InTape) (L : List Bool) :
    run disjunctM 2
      { state := dSt 0 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := dSt 2 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨false :: true :: L, false, []⟩ } := by
  simp only [run]
  rw [d_step0, d_step1]

/-- Two steps consuming the selector tag bits `false,true`. -/
theorem d_tag (it : InTape) (L : List Bool) :
    run disjunctM 2
      { state := dSt 2 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := dSt 4 (by decide), inputs := fun _ : Fin 1 => (it.move Dir.R).move Dir.R,
          work := ⟨true :: false :: L, false, []⟩ } := by
  simp only [run]
  rw [d_step2, d_step3]

/-- Two steps skipping the clause tag `true,false` of `encClause c`. -/
theorem d_skip (it : InTape) (L : List Bool) :
    run disjunctM 2
      { state := dSt 6 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := dSt 8 (by decide), inputs := fun _ : Fin 1 => (it.move Dir.R).move Dir.R,
          work := ⟨L, false, []⟩ } := by
  simp only [run]
  rw [d_step6, d_step7]

/-- Final work stack identity: the emitted bits, read right-to-left, are the
reverse of the serialised guard clause. -/
theorem work_final (y : Lit) (c : Clause) (L : List Bool) :
    (c.flatMap encLit ++ [false, false]).reverse ++
      ((false :: List.replicate y.var true) ++
        ((!y.pos) :: true :: false :: false :: true :: L))
      = (encClause (Lit.neg y :: c)).reverse ++ L := by
  obtain ⟨v, p⟩ := y
  simp [encClause, encLit, Lit.neg, List.reverse_append, List.reverse_replicate,
    List.append_assoc]

theorem block_core (y : Lit) (c : Clause) (rest pre : BinStr) (L : List Bool) :
    run disjunctM (coreSteps y c)
      { state := dSt 0 (by decide),
        inputs := fun _ : Fin 1 =>
          (⟨pre ++ blockBits y c ++ rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 12 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ blockBits y c ++ rest, pre.length + (blockBits y c).length⟩ : InTape),
          work := ⟨(encClause (Lit.neg y :: c)).reverse ++ L, false, []⟩ } := by
  obtain ⟨v, p⟩ := y
  rw [show coreSteps (⟨v, p⟩ : Lit) c
        = 2 + (2 + (1 + ((v + 1) + (2 + bodySteps c)))) by
    simp [coreSteps]; omega]
  let U : BinStr := List.replicate v true
  let bodyEx : BinStr := c.flatMap encLit ++ [false, false]
  let rest4 : BinStr :=
    U ++ (false :: (true :: false :: (c.flatMap encLit ++ (false :: false :: rest))))
  let rest5 : BinStr := true :: false :: (c.flatMap encLit ++ (false :: false :: rest))
  let pre6 : BinStr := pre ++ ([false, true, p] ++ U ++ [false] ++ [true, false])
  let D : BinStr := pre ++ ([false, true, p] ++ U ++ [false] ++ [true, false] ++ bodyEx) ++ rest
  let M1 : List Bool := false :: true :: L
  let M2 : List Bool := true :: false :: false :: true :: L
  let M3 : List Bool := (!p) :: M2
  let M4 : List Bool := (false :: U) ++ M3
  have hDin : pre ++ blockBits (⟨v, p⟩ : Lit) c ++ rest = D := by
    simp [D, U, bodyEx, blockBits, List.append_assoc]
  have E1 : run disjunctM 2
      { state := dSt 0 (by decide), inputs := fun _ : Fin 1 => (⟨D, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 2 (by decide), inputs := fun _ : Fin 1 => (⟨D, pre.length⟩ : InTape),
          work := ⟨M1, false, []⟩ } := by
    rw [d_header]
  have E2 : run disjunctM 2
      { state := dSt 2 (by decide), inputs := fun _ : Fin 1 => (⟨D, pre.length⟩ : InTape),
        work := ⟨M1, false, []⟩ }
      = { state := dSt 4 (by decide), inputs := fun _ : Fin 1 => (⟨D, pre.length + 2⟩ : InTape),
          work := ⟨M2, false, []⟩ } := by
    rw [d_tag]
    rfl
  have E3 : run disjunctM 1
      { state := dSt 4 (by decide), inputs := fun _ : Fin 1 => (⟨D, pre.length + 2⟩ : InTape),
        work := ⟨M2, false, []⟩ }
      = { state := dSt 5 (by decide), inputs := fun _ : Fin 1 => (⟨D, pre.length + 3⟩ : InTape),
          work := ⟨M3, false, []⟩ } := by
    rw [d_run_one]
    rw [show pre.length + 2 = (pre ++ [false, true]).length by simp [List.length_append]]
    rw [show D = (pre ++ [false, true]) ++ p :: rest4 by
      simp [D, rest4, U, bodyEx, List.append_assoc]]
    rw [d_step4 (pre ++ [false, true]) rest4 p M2]
    rw [show (pre ++ [false, true]).length + 1 = pre.length + 3 by simp [List.length_append]]
  have E4 : run disjunctM (v + 1)
      { state := dSt 5 (by decide), inputs := fun _ : Fin 1 => (⟨D, pre.length + 3⟩ : InTape),
        work := ⟨M3, false, []⟩ }
      = { state := dSt 6 (by decide),
          inputs := fun _ : Fin 1 => (⟨D, pre.length + 3 + (v + 1)⟩ : InTape),
          work := ⟨M4, false, []⟩ } := by
    rw [show pre.length + 3 = (pre ++ [false, true, p]).length by simp [List.length_append]]
    rw [show D = (pre ++ [false, true, p]) ++ U ++ false :: rest5 by
      simp [D, rest5, U, bodyEx, List.append_assoc]]
    rw [unary5 M3 (pre ++ [false, true, p]) rest5 v]
  have E5 : run disjunctM 2
      { state := dSt 6 (by decide),
        inputs := fun _ : Fin 1 => (⟨D, pre.length + 3 + (v + 1)⟩ : InTape),
        work := ⟨M4, false, []⟩ }
      = { state := dSt 8 (by decide),
          inputs := fun _ : Fin 1 => (⟨D, pre.length + v + 6⟩ : InTape),
          work := ⟨M4, false, []⟩ } := by
    rw [d_skip]
    simp only [InTape.move, InTape.moveR]
    rw [show ((pre.length + 3 + (v + 1)) + 1) + 1 = pre.length + v + 6 by omega]
  have E6 : run disjunctM (bodySteps c)
      { state := dSt 8 (by decide),
        inputs := fun _ : Fin 1 => (⟨D, pre.length + v + 6⟩ : InTape),
        work := ⟨M4, false, []⟩ }
      = { state := dSt 12 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨D, pre.length + ([false, true, p] ++ U ++ [false] ++ [true, false] ++ bodyEx).length⟩
              : InTape),
          work := ⟨(encClause (Lit.neg (⟨v, p⟩ : Lit) :: c)).reverse ++ L, false, []⟩ } := by
    rw [show pre.length + v + 6 = pre6.length by simp [pre6, U, List.length_append]; omega]
    rw [show D = pre6 ++ bodyEx ++ rest by simp [D, pre6, U, bodyEx, List.append_assoc]]
    rw [body_run c rest pre6 M4]
    rw [show pre6.length + bodyEx.length
          = pre.length + ([false, true, p] ++ U ++ [false] ++ [true, false] ++ bodyEx).length by
      simp [pre6, U, List.length_append]; omega]
    rw [show bodyEx.reverse ++ M4
          = (c.flatMap encLit ++ [false, false]).reverse ++
            ((false :: List.replicate v true) ++
              ((!p) :: true :: false :: false :: true :: L)) by
      simp [bodyEx, M4, M3, M2, U, List.append_assoc]]
    rw [work_final (⟨v, p⟩ : Lit) c L]
  have hcore : run disjunctM (2 + (2 + (1 + ((v + 1) + (2 + bodySteps c)))))
      { state := dSt 0 (by decide), inputs := fun _ : Fin 1 => (⟨D, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 12 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨D, pre.length + ([false, true, p] ++ U ++ [false] ++ [true, false] ++ bodyEx).length⟩
              : InTape),
          work := ⟨(encClause (Lit.neg (⟨v, p⟩ : Lit) :: c)).reverse ++ L, false, []⟩ } := by
    rw [run_add_steps, E1, run_add_steps, E2, run_add_steps, E3,
        run_add_steps, E4, run_add_steps, E5, E6]
  rw [hDin]
  exact hcore

/-! ## The end-of-block check -/

theorem block_run_done (y : Lit) (c : Clause) (pre : BinStr) (L : List Bool) :
    run disjunctM (blockSteps y c)
      { state := dSt 0 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ blockIn y c, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 13 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ blockIn y c, pre.length + (blockIn y c).length⟩ : InTape),
          work := ⟨(encClause (Lit.neg y :: c)).reverse ++ L, false, []⟩ } := by
  rw [blockBits_eq]
  rw [show blockSteps y c = coreSteps y c + 1 from rfl, run_add_steps]
  have hc := block_core y c [] pre L
  simp only [List.append_nil] at hc
  rw [hc]
  rw [d_run_one]
  rw [show pre.length + (blockBits y c).length = (pre ++ blockBits y c).length by
    simp [List.length_append]]
  rw [d_step12_none]

theorem block_run_more (y : Lit) (c : Clause) (b : Bool) (rest' : BinStr)
    (pre : BinStr) (L : List Bool) :
    run disjunctM (blockSteps y c)
      { state := dSt 0 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ blockIn y c ++ (b :: rest'), pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 0 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ blockIn y c ++ (b :: rest'), pre.length + (blockIn y c).length⟩ : InTape),
          work := ⟨(encClause (Lit.neg y :: c)).reverse ++ L, false, []⟩ } := by
  rw [blockBits_eq]
  rw [show blockSteps y c = coreSteps y c + 1 from rfl, run_add_steps]
  rw [block_core]
  rw [d_run_one]
  rw [show pre.length + (blockBits y c).length = (pre ++ blockBits y c).length by
    simp [List.length_append]]
  rw [show pre ++ blockBits y c ++ (b :: rest')
        = (pre ++ blockBits y c) ++ b :: rest' by simp [List.append_assoc]]
  rw [d_step12_some]

/-! ## Length arithmetic -/

theorem flatMap_encLit_length (c : Clause) :
    (c.flatMap encLit).length = (c.map litSteps).sum := by
  induction c with
  | nil => simp
  | cons l ls ih =>
      rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
      congr 1
      obtain ⟨v, p⟩ := l
      simp only [encLit, litSteps, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]
      omega

theorem blockSteps_eq (y : Lit) (c : Clause) :
    blockSteps y c = (blockIn y c).length + 3 := by
  obtain ⟨v, p⟩ := y
  simp only [blockSteps, coreSteps, bodySteps, blockIn, encLit, encClause,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  rw [flatMap_encLit_length c]
  omega

theorem blockIn_ne_nil (y : Lit) (c : Clause) : blockIn y c ≠ [] := by
  obtain ⟨v, p⟩ := y
  simp [blockIn, encLit]

theorem flatMap_block_ne_nil (y : Lit) :
    ∀ (C : CNF), C ≠ [] → C.flatMap (blockIn y) ≠ [] := by
  intro C hC
  cases C with
  | nil => exact absurd rfl hC
  | cons c Cs =>
      rw [List.flatMap_cons]
      intro h
      exact blockIn_ne_nil y c (List.append_eq_nil_iff.mp h).1

/-! ## The driver over a clause list -/

theorem sum_blockSteps (y : Lit) (C : CNF) :
    (C.map (blockSteps y)).sum = (C.flatMap (blockIn y)).length + 3 * C.length := by
  induction C with
  | nil => simp
  | cons c Cs ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih,
        blockSteps_eq]
      simp only [List.length_cons]
      omega

/-- Running the driver over a nonempty clause list, starting at state `0` with
the blocks still to process after the prefix `pre`. -/
theorem run_s0 (y : Lit) (C : CNF) (pre : BinStr) (L : List Bool) (hne : C ≠ []) :
    run disjunctM ((C.map (blockSteps y)).sum)
      { state := dSt 0 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ C.flatMap (blockIn y), pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := dSt 13 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ C.flatMap (blockIn y), (pre ++ C.flatMap (blockIn y)).length⟩ : InTape),
          work := ⟨(C.flatMap (fun c => encClause (Lit.neg y :: c))).reverse ++ L, false, []⟩ } := by
  induction C generalizing pre L with
  | nil => exact absurd rfl hne
  | cons c Cs ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons]
      by_cases hCs : Cs = []
      · subst hCs
        simp only [List.flatMap_nil, List.append_nil, List.map_nil, List.sum_nil,
          Nat.add_zero]
        rw [block_run_done]
        rw [show pre.length + (blockIn y c).length = (pre ++ blockIn y c).length by
          simp [List.length_append]]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      · have hne_rest : Cs.flatMap (blockIn y) ≠ [] := flatMap_block_ne_nil y Cs hCs
        obtain ⟨b, rest', hbr⟩ := List.exists_cons_of_ne_nil hne_rest
        rw [hbr]
        rw [run_add_steps]
        rw [show pre ++ (blockIn y c ++ (b :: rest'))
              = pre ++ blockIn y c ++ (b :: rest') by simp [List.append_assoc]]
        rw [block_run_more y c b rest' pre L]
        rw [← hbr]
        rw [show pre.length + (blockIn y c).length = (pre ++ blockIn y c).length by
          simp [List.length_append]]
        rw [ih (pre ++ blockIn y c) ((encClause (Lit.neg y :: c)).reverse ++ L) hCs]
        simp only [List.flatMap_cons, List.reverse_append, List.append_assoc]

/-- The driver input: the selector code precedes every clause. -/
def disjunctIn (y : Lit) (C : CNF) : BinStr := C.flatMap (blockIn y)

/-- The driver output: the serialisation of every guard clause `(¬y ∨ c)`. -/
def disjunctOut (y : Lit) (C : CNF) : BinStr :=
  C.flatMap (fun c => encClause (Lit.neg y :: c))

/-- **The disjunct driver.**  Starting on `disjunctIn y C`, `disjunctM` halts
after exactly `|disjunctIn y C| + 3·|C| + 1` steps, and its work tape holds the
concatenation of the serialisations of the guard clauses `(¬y ∨ c)`, followed by
the single blank cell the head comes to rest on.  (The emitted words are the
content with that final cell removed; each clause is copied exactly once, so the
time is `Θ(input size)`.) -/
theorem disjunctM_run (y : Lit) (C : CNF) :
    (run disjunctM ((disjunctIn y C).length + 3 * C.length + 1)
       (startCfg disjunctM (fun _ : Fin 1 => disjunctIn y C))).state
        = dSt 13 (by decide) ∧
    Tape.content (run disjunctM ((disjunctIn y C).length + 3 * C.length + 1)
       (startCfg disjunctM (fun _ : Fin 1 => disjunctIn y C))).work
        = disjunctOut y C ++ [false] := by
  by_cases hC : C = []
  · subst hC
    simp only [disjunctIn, disjunctOut, List.flatMap_nil, List.length_nil, Nat.mul_zero,
      Nat.add_zero]
    rw [d_run_one]
    rw [show startCfg disjunctM (fun _ : Fin 1 => ([] : BinStr))
          = { state := dSt 12 (by decide),
              inputs := fun _ : Fin 1 => (⟨[], ([] : BinStr).length⟩ : InTape),
              work := (⟨[], false, []⟩ : Tape) } from rfl]
    rw [d_step12_none [] []]
    simp [Tape.content]
  · have hne : disjunctIn y C ≠ [] := by
      simpa [disjunctIn] using flatMap_block_ne_nil y C hC
    obtain ⟨b, rest, hbr⟩ := List.exists_cons_of_ne_nil hne
    have hbr' : C.flatMap (blockIn y) = b :: rest := by simpa [disjunctIn] using hbr
    rw [show (disjunctIn y C).length + 3 * C.length + 1
          = 1 + (C.map (blockSteps y)).sum by
      simp only [disjunctIn]
      rw [sum_blockSteps]
      omega]
    rw [run_add_steps]
    rw [show startCfg disjunctM (fun _ : Fin 1 => disjunctIn y C)
          = { state := dSt 12 (by decide),
              inputs := fun _ : Fin 1 =>
                (⟨([] : BinStr) ++ b :: rest, ([] : BinStr).length⟩ : InTape),
              work := (⟨[], false, []⟩ : Tape) } by
      simp [startCfg, hbr, Tape.blank]]
    rw [d_run_one, d_step12_some [] rest b []]
    rw [← hbr']
    rw [run_s0 y C [] [] hC]
    refine ⟨rfl, ?_⟩
    simp [Tape.content, disjunctOut, List.reverse_reverse, List.append_assoc]

/-- **The emitted word is exactly the concatenation of the guard clauses.**  The
single trailing cell in `disjunctM_run` is the blank work cell the head rests on;
dropping it leaves precisely `disjunctOut y C`. -/
theorem disjunctM_emitted (y : Lit) (C : CNF) :
    (Tape.content (run disjunctM ((disjunctIn y C).length + 3 * C.length + 1)
       (startCfg disjunctM (fun _ : Fin 1 => disjunctIn y C))).work).dropLast
        = disjunctOut y C := by
  rw [(disjunctM_run y C).2, List.dropLast_concat]

/-! ## Correspondence with `orCNF` -/

/-- The emitted word is the concatenation of the serialisations of the guard
clauses of the `i`-th disjunct. -/
theorem disjunctOut_eq_guarded (ds : List CNF) (i : Nat) (C : CNF) :
    disjunctOut (⟨i, true⟩ : Lit) (shiftCNF ds.length C)
      = (guardedClauses i ds.length C).flatMap encClause := by
  unfold disjunctOut guardedClauses
  rw [List.flatMap_map]
  simp only [selClause_enc_neg]

/-- **Guard block of one disjunct of `orCNF`.**  Feeding the driver the
selector-spliced clause list of the `i`-th disjunct (`ds[i] = C`, shifted past
the selector block) it emits the serialisations of the guard clauses
`guardedClauses i ds.length C`, and every one of those clauses is a member of
`orCNF ds`. -/
theorem disjunctM_emits_guard (ds : List CNF) (i : Nat) (C : CNF)
    (h : ds[i]? = some C) :
    (run disjunctM
       ((disjunctIn (⟨i, true⟩ : Lit) (shiftCNF ds.length C)).length
          + 3 * (shiftCNF ds.length C).length + 1)
       (startCfg disjunctM
         (fun _ : Fin 1 => disjunctIn (⟨i, true⟩ : Lit) (shiftCNF ds.length C)))).state
        = dSt 13 (by decide) ∧
    Tape.content (run disjunctM
       ((disjunctIn (⟨i, true⟩ : Lit) (shiftCNF ds.length C)).length
          + 3 * (shiftCNF ds.length C).length + 1)
       (startCfg disjunctM
         (fun _ : Fin 1 => disjunctIn (⟨i, true⟩ : Lit) (shiftCNF ds.length C)))).work
        = (guardedClauses i ds.length C).flatMap encClause ++ [false] ∧
    (∀ cl ∈ guardedClauses i ds.length C, cl ∈ orCNF ds) := by
  obtain ⟨hs, hc⟩ := disjunctM_run (⟨i, true⟩ : Lit) (shiftCNF ds.length C)
  refine ⟨hs, ?_, ?_⟩
  · rw [hc, disjunctOut_eq_guarded ds i C]
  · intro cl hcl
    unfold guardedClauses at hcl
    rw [List.mem_map] at hcl
    obtain ⟨cl0, hcl0, rfl⟩ := hcl
    exact mem_orCNF_of_mem ds i C h cl0 hcl0

/-! ## Axiom footprints -/

#print axioms disjunctM_absorbing
#print axioms unary5
#print axioms unary11
#print axioms lit_run
#print axioms body_run
#print axioms block_core
#print axioms block_run_done
#print axioms block_run_more
#print axioms sum_blockSteps
#print axioms run_s0
#print axioms disjunctM_run
#print axioms disjunctM_emitted
#print axioms disjunctOut_eq_guarded
#print axioms disjunctM_emits_guard

end PVNP
