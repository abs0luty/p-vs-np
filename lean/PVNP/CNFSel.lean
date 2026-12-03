/-
Selector layer of the Cook–Levin `orCNF` construction, at the machine level.

`orCNF ds` (in `PVNP.CookLevinLang`) is
```
[(y_0 ∨ … ∨ y_{m-1})]  ++  ⋃_i guardedClauses i m (ds[i])
guardedClauses i m C = (shiftCNF m C).map (fun cl => ⟨i,false⟩ :: cl)
```
i.e. one fresh positive selector `y_i = ⟨i,true⟩` per disjunct, one guard
clause `(¬y_i ∨ cl)` for every clause `cl` of the `i`-th disjunct, and one
"big" clause `(y_0 ∨ … ∨ y_{m-1})`.

This file builds the single-clause workhorse of the guard layer:

  `selClauseM`  : on input `encLit y ++ encClause c` (the serialised selector
                  literal `y` followed by the serialised clause `c`) it writes
                  `encClause ((¬y) ∨ c)` on its work tape, in exactly
                  `|input| + 5` steps.

Taking `y = ⟨i,true⟩ = y_i` this is precisely the clause `(¬y_i ∨ cl)`, and
`encClause (Lit.neg y :: c) = encClause (⟨i,false⟩ :: c)` is the serialisation
of the corresponding member of `orCNF ds`.  The machine is absorbing and runs
in time linear in the input length.

No `sorry`, no new `axiom`, no `native_decide`.
-/
import PVNP.CNFSerial
import PVNP.CookLevinLang

namespace PVNP

open Tseitin

/-! ## State space -/

/-- `Fin 18` constructor with an explicit bound, mirroring `CNFSerial.st`. -/
def selSt (n : Nat) (h : n < 18) : Fin 18 := ⟨n, h⟩

@[simp] theorem selSt_val (n : Nat) (h : n < 18) : (selSt n h).val = n := rfl

/-! State chart of `selClauseM`.

```
 0  read literal tag bit0 (`false`)                      -> 1   (input R)
 1  read literal tag bit1 (`true`)                       -> 2   (input R)
 2  read polarity p; write out bit0=`true`; branch        -> 3 / 7  (work R, input R)
 3  write out bit1=`false`                               -> 4   (work R)
 4  write out bit2=`false`                               -> 5
 5  write out bit3=`true`                                -> 6
 6  write out bit4=`!p` (p=true case)                    -> 11
 7  write out bit1=`false`                               -> 8
 8  write out bit2=`false`                               -> 9
 9  write out bit3=`true`                                -> 10
10  write out bit4=`!p` (p=false case)                   -> 11
11  copy the unary run `1^v` and its terminating `0`     -> 11 (on `true`), 12 (on `false`)  (work R, input R)
12  skip clause-tag bit0                                 -> 13  (input R)
13  skip clause-tag bit1                                 -> 14  (input R)
14  pending-copy start: read first tail bit               -> 15/16 (pending it)
15  pending-copy, pending=`true`:  write it; read next    -> 15/16, or 17 on `none`
16  pending-copy, pending=`false`: write it; read next    -> 15/16, or 17 on `none`
17  halt
```

The `none` arms at states 2, 11, and 14 also lead to 17 (halt). They are unreachable on the
canonical inputs `selIn p v cl` and `encLit y ++ encClause c`, and no step lemmas are proved for
them; the chart lists only the reachable canonical transitions.
-/
@[reducible] def selClauseM : Machine 1 where
  Q := 18
  start := selSt 0 (by decide)
  isHalt := fun q => decide (q.val = 17)
  accept := fun _ => true
  step := fun q σ _ =>
    match q.val with
    | 0 => (selSt 1 (by decide), false, Dir.N, fun _ => Dir.R)
    | 1 => (selSt 2 (by decide), false, Dir.N, fun _ => Dir.R)
    | 2 => match σ 0 with
           | some b =>
               ((if b then selSt 3 (by decide) else selSt 7 (by decide)),
                true, Dir.R, fun _ => Dir.R)
           | none => (selSt 17 (by decide), false, Dir.N, fun _ => Dir.N)
    | 3 => (selSt 4 (by decide), false, Dir.R, fun _ => Dir.N)
    | 4 => (selSt 5 (by decide), false, Dir.R, fun _ => Dir.N)
    | 5 => (selSt 6 (by decide), true, Dir.R, fun _ => Dir.N)
    | 6 => (selSt 11 (by decide), false, Dir.R, fun _ => Dir.N)
    | 7 => (selSt 8 (by decide), false, Dir.R, fun _ => Dir.N)
    | 8 => (selSt 9 (by decide), false, Dir.R, fun _ => Dir.N)
    | 9 => (selSt 10 (by decide), true, Dir.R, fun _ => Dir.N)
    | 10 => (selSt 11 (by decide), true, Dir.R, fun _ => Dir.N)
    | 11 => match σ 0 with
            | some true => (selSt 11 (by decide), true, Dir.R, fun _ => Dir.R)
            | some false => (selSt 12 (by decide), false, Dir.R, fun _ => Dir.R)
            | none => (selSt 12 (by decide), false, Dir.N, fun _ => Dir.N)
    | 12 => (selSt 13 (by decide), false, Dir.N, fun _ => Dir.R)
    | 13 => (selSt 14 (by decide), false, Dir.N, fun _ => Dir.R)
    | 14 => match σ 0 with
            | some b =>
                ((if b then selSt 15 (by decide) else selSt 16 (by decide)),
                 false, Dir.N, fun _ => Dir.R)
            | none => (selSt 17 (by decide), false, Dir.N, fun _ => Dir.N)
    | 15 => match σ 0 with
            | some b =>
                ((if b then selSt 15 (by decide) else selSt 16 (by decide)),
                 true, Dir.R, fun _ => Dir.R)
            | none => (selSt 17 (by decide), true, Dir.N, fun _ => Dir.N)
    | 16 => match σ 0 with
            | some b =>
                ((if b then selSt 15 (by decide) else selSt 16 (by decide)),
                 false, Dir.R, fun _ => Dir.R)
            | none => (selSt 17 (by decide), false, Dir.N, fun _ => Dir.N)
    | _ => (selSt 17 (by decide), false, Dir.N, fun _ => Dir.N)

/-- The pending-copier control state for pending bit `b` (`15` on `true`,
`16` on `false`), typed at `Fin selClauseM.Q` so that it composes with `Config`. -/
def selState : Bool → Fin selClauseM.Q
  | true => selSt 15 (by decide)
  | false => selSt 16 (by decide)

/-! ## The machine is absorbing -/

theorem selClauseM_absorbing : Absorbing selClauseM := by
  intro q σ w h
  have hq : q.val = 17 := of_decide_eq_true h
  have hqfin : q = selSt 17 (by decide) := Fin.ext (by rw [hq]; rfl)
  subst hqfin
  simp [selClauseM, selSt]

/-! ## Step lemmas -/

theorem sel_run_zero (c : Config 1 selClauseM) : run selClauseM 0 c = c := rfl

theorem sel_run_one (c : Config 1 selClauseM) : run selClauseM 1 c = stepCfg selClauseM c := rfl

theorem stepCfg_run_zero (c : Config 1 selClauseM) :
    stepCfg selClauseM (run selClauseM 0 c) = stepCfg selClauseM c := rfl

/-- Step `0`: consume the first literal-tag bit, work tape untouched. -/
theorem sel_step0 (x : BinStr) :
    stepCfg selClauseM (startCfg selClauseM (fun _ : Fin 1 => x))
      = { state := selSt 1 (by decide), inputs := fun _ : Fin 1 => (⟨x, 1⟩ : InTape),
          work := ⟨[], false, []⟩ } := by
  simp [stepCfg, startCfg, selClauseM, selSt, Tape.blank, Tape.move, Tape.write,
    InTape.move, InTape.moveR]

/-- Step `1`: consume the second literal-tag bit. -/
theorem sel_step1 (x : BinStr) :
    stepCfg selClauseM
      { state := selSt 1 (by decide), inputs := fun _ : Fin 1 => (⟨x, 1⟩ : InTape),
        work := ⟨[], false, []⟩ }
      = { state := selSt 2 (by decide), inputs := fun _ : Fin 1 => (⟨x, 2⟩ : InTape),
          work := ⟨[], false, []⟩ } := by
  rfl

/-- Step `2`: read the polarity, write the first output bit and branch. -/
theorem sel_step2 (p : Bool) (rest : BinStr) :
    stepCfg selClauseM
      { state := selSt 2 (by decide),
        inputs := fun _ : Fin 1 => (⟨[false, true] ++ p :: rest, 2⟩ : InTape),
        work := ⟨[], false, []⟩ }
      = { state := (if p then selSt 3 (by decide) else selSt 7 (by decide)),
          inputs := fun _ : Fin 1 => (⟨[false, true] ++ p :: rest, 3⟩ : InTape),
          work := ⟨[true], false, []⟩ } := by
  have hr : InTape.read (⟨[false, true] ++ p :: rest, 2⟩ : InTape) = some p :=
    intape_read_append_cons [false, true] rest p
  simp only [stepCfg, selClauseM, selSt, hr, InTape.move, InTape.moveR, Tape.move,
    Tape.write, Tape.moveR]
  rfl

/-! ### The constant prefix `true, false, false, true` and the polarity bit -/

theorem sel_step3 (it : InTape) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 3 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := selSt 4 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨false :: L, false, []⟩ } := by
  rfl

theorem sel_step4 (it : InTape) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 4 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := selSt 5 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨false :: L, false, []⟩ } := by
  rfl

theorem sel_step5 (it : InTape) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 5 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := selSt 6 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨true :: L, false, []⟩ } := by
  rfl

theorem sel_step6 (it : InTape) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 6 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := selSt 11 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨false :: L, false, []⟩ } := by
  rfl

theorem sel_step7 (it : InTape) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 7 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := selSt 8 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨false :: L, false, []⟩ } := by
  rfl

theorem sel_step8 (it : InTape) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 8 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := selSt 9 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨false :: L, false, []⟩ } := by
  rfl

theorem sel_step9 (it : InTape) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 9 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := selSt 10 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨true :: L, false, []⟩ } := by
  rfl

theorem sel_step10 (it : InTape) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 10 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := selSt 11 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨true :: L, false, []⟩ } := by
  rfl

/-- The 4-step prefix chain for the `p = true` branch. -/
theorem run_chain_true (it : InTape) (L : List Bool) :
    run selClauseM 4
      { state := selSt 3 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := selSt 11 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨false :: true :: false :: false :: L, false, []⟩ } := by
  simp only [run]
  rw [sel_step3, sel_step4, sel_step5, sel_step6]

/-- The 4-step prefix chain for the `p = false` branch. -/
theorem run_chain_false (it : InTape) (L : List Bool) :
    run selClauseM 4
      { state := selSt 7 (by decide), inputs := fun _ : Fin 1 => it, work := ⟨L, false, []⟩ }
      = { state := selSt 11 (by decide), inputs := fun _ : Fin 1 => it,
          work := ⟨true :: true :: false :: false :: L, false, []⟩ } := by
  simp only [run]
  rw [sel_step7, sel_step8, sel_step9, sel_step10]

/-! ### Copying the literal's unary variable index `1^v` and its terminating `0` -/

theorem sel_step11_true (pre rest : BinStr) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 11 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ true :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := selSt 11 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ true :: rest, pre.length + 1⟩ : InTape),
          work := ⟨true :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ true :: rest, pre.length⟩ : InTape) = some true :=
    intape_read_append_cons pre rest true
  simp only [stepCfg, selClauseM, selSt, hr, InTape.move, InTape.moveR, Tape.move,
    Tape.write, Tape.moveR]
  rfl

theorem sel_step11_false (pre rest : BinStr) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 11 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := selSt 12 (by decide),
          inputs := fun _ : Fin 1 => (⟨pre ++ false :: rest, pre.length + 1⟩ : InTape),
          work := ⟨false :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ false :: rest, pre.length⟩ : InTape) = some false :=
    intape_read_append_cons pre rest false
  simp only [stepCfg, selClauseM, selSt, hr, InTape.move, InTape.moveR, Tape.move,
    Tape.write, Tape.moveR]
  rfl

theorem replicate_true_snoc (v : Nat) :
    List.replicate v true ++ [true] = true :: List.replicate v true := by
  induction v with
  | zero => rfl
  | succ v ih =>
      rw [List.replicate_succ, List.cons_append, ih]

theorem replicate_true_cons (v : Nat) (L : List Bool) :
    List.replicate v true ++ true :: L = true :: (List.replicate v true ++ L) := by
  induction v with
  | zero => rfl
  | succ v ih => simp [List.replicate_succ, ih]

/-- One copy step of the unary run, landing in the form used by the induction
hypothesis. -/
theorem sel_step11_into (pre rest : BinStr) (L : List Bool) (v : Nat) :
    stepCfg selClauseM
      { state := selSt 11 (by decide),
        inputs := fun _ : Fin 1 =>
          (⟨pre ++ List.replicate (v + 1) true ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := selSt 11 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨(pre ++ [true]) ++ List.replicate v true ++ false :: rest,
              (pre ++ [true]).length⟩ : InTape),
          work := ⟨true :: L, false, []⟩ } := by
  have hd : pre ++ List.replicate (v + 1) true ++ false :: rest
      = pre ++ true :: (List.replicate v true ++ false :: rest) := by
    rw [List.replicate_succ]; simp [List.cons_append]
  simp only [hd]
  rw [sel_step11_true]
  simp [List.append_assoc]

/-- The unary-run copier: `v + 1` steps copy `1^v 0` after the prefix `pre`. -/
theorem unary_run (L : List Bool) (pre rest : BinStr) (v : Nat) :
    run selClauseM (v + 1)
      { state := selSt 11 (by decide),
        inputs := fun _ : Fin 1 =>
          (⟨pre ++ List.replicate v true ++ false :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := selSt 12 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨pre ++ List.replicate v true ++ false :: rest, pre.length + (v + 1)⟩ : InTape),
          work := ⟨(false :: List.replicate v true) ++ L, false, []⟩ } := by
  induction v generalizing pre L with
  | zero =>
      simp only [List.replicate_zero, List.append_nil, List.nil_append, run]
      rw [sel_step11_false]
      simp
  | succ v ih =>
      rw [show (v + 1 + 1 : Nat) = 1 + (v + 1) from by omega, run_add_steps]
      simp only [sel_run_one, sel_run_zero]
      rw [sel_step11_into, ih]
      simp [List.replicate_succ, List.cons_append, List.append_assoc,
        List.nil_append, List.length_append, List.length_cons, List.length_nil,
        Nat.add_assoc, replicate_true_cons]

/-! ### Skipping the two-bit clause tag `10` -/

theorem sel_step12 (x : BinStr) (n : Nat) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 12 (by decide), inputs := fun _ : Fin 1 => (⟨x, n⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := selSt 13 (by decide), inputs := fun _ : Fin 1 => (⟨x, n + 1⟩ : InTape),
          work := ⟨L, false, []⟩ } := rfl

theorem sel_step13 (x : BinStr) (n : Nat) (L : List Bool) :
    stepCfg selClauseM
      { state := selSt 13 (by decide), inputs := fun _ : Fin 1 => (⟨x, n⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := selSt 14 (by decide), inputs := fun _ : Fin 1 => (⟨x, n + 1⟩ : InTape),
          work := ⟨L, false, []⟩ } := rfl

/-! ### The pending-bit copier (exact content) -/

theorem sel_pending_step (L : List Bool) (pre : BinStr) (b c : Bool) (rest : BinStr) :
    stepCfg selClauseM
      { state := (selState b),
        inputs := fun _ : Fin 1 => (⟨pre ++ c :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := (selState c),
          inputs := fun _ : Fin 1 => (⟨pre ++ c :: rest, pre.length + 1⟩ : InTape),
          work := ⟨b :: L, false, []⟩ } := by
  cases b <;> cases c <;>
    (simp only [stepCfg, selClauseM, selSt, selState, intape_read_append_cons, InTape.move,
       InTape.moveR, Tape.move, Tape.write, Tape.moveR]
     rfl)

theorem sel_step15_none (L : List Bool) (pre : BinStr) :
    stepCfg selClauseM
      { state := selState true, inputs := fun _ : Fin 1 => (⟨pre, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := selSt 17 (by decide), inputs := fun _ : Fin 1 => (⟨pre, pre.length⟩ : InTape),
          work := ⟨L, true, []⟩ } := by
  have hr : InTape.read (⟨pre, pre.length⟩ : InTape) = none := intape_read_length pre
  simp only [stepCfg, selClauseM, selSt, selState, hr, Tape.move, Tape.write, InTape.move]

theorem sel_step16_none (L : List Bool) (pre : BinStr) :
    stepCfg selClauseM
      { state := selState false, inputs := fun _ : Fin 1 => (⟨pre, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := selSt 17 (by decide), inputs := fun _ : Fin 1 => (⟨pre, pre.length⟩ : InTape),
          work := ⟨L, false, []⟩ } := by
  have hr : InTape.read (⟨pre, pre.length⟩ : InTape) = none := intape_read_length pre
  simp only [stepCfg, selClauseM, selSt, selState, hr, Tape.move, Tape.write, InTape.move]

theorem sel_step14 (L : List Bool) (pre : BinStr) (b : Bool) (rest : BinStr) :
    stepCfg selClauseM
      { state := selSt 14 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := (selState b),
          inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length + 1⟩ : InTape),
          work := ⟨L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ b :: rest, pre.length⟩ : InTape) = some b :=
    intape_read_append_cons pre rest b
  simp only [stepCfg, selClauseM, selSt, hr, InTape.move, InTape.moveR, Tape.move, Tape.write]
  cases b <;> rfl

/-- Appending the pending bit `b` and then the list `t` to a work-left stack `L`,
ending exactly (the final bit is written without advancing the head). -/
theorem pending_aux (t : BinStr) :
    ∀ (L : List Bool) (pre : BinStr) (b : Bool),
      (run selClauseM (t.length + 1)
        { state := (selState b),
          inputs := fun _ : Fin 1 => (⟨pre ++ t, pre.length⟩ : InTape),
          work := ⟨L, false, []⟩ }).state = selSt 17 (by decide) ∧
      Tape.content (run selClauseM (t.length + 1)
        { state := (selState b),
          inputs := fun _ : Fin 1 => (⟨pre ++ t, pre.length⟩ : InTape),
          work := ⟨L, false, []⟩ }).work = L.reverse ++ (b :: t) := by
  induction t with
  | nil =>
      intro L pre b
      simp only [List.append_nil]
      cases b
      · rw [show ([].length + 1 : Nat) = 1 from rfl, sel_run_one, sel_step16_none]
        exact ⟨rfl, by simp [Tape.content]⟩
      · rw [show ([].length + 1 : Nat) = 1 from rfl, sel_run_one, sel_step15_none]
        exact ⟨rfl, by simp [Tape.content]⟩
  | cons c rest ih =>
      intro L pre b
      have hstep : stepCfg selClauseM
          { state := (selState b),
            inputs := fun _ : Fin 1 => (⟨pre ++ c :: rest, pre.length⟩ : InTape),
            work := ⟨L, false, []⟩ }
          = { state := (selState c),
              inputs := fun _ : Fin 1 =>
                (⟨(pre ++ [c]) ++ rest, (pre ++ [c]).length⟩ : InTape),
              work := ⟨b :: L, false, []⟩ } := by
        rw [sel_pending_step L pre b c rest]
        simp [List.append_assoc]
      have hlen : (c :: rest).length + 1 = 1 + (rest.length + 1) := by
        simp only [List.length_cons]; omega
      rw [hlen, run_add_steps]
      simp only [sel_run_one, sel_run_zero]
      rw [hstep]
      have hih := ih (b :: L) (pre ++ [c]) c
      rw [hih.1]
      refine ⟨rfl, ?_⟩
      rw [hih.2]
      simp [List.reverse_cons, List.append_assoc]

/-! ### The tail after the clause tag -/

/-- Starting at state 14, the pending copier writes the nonempty tail `b :: rest`
with the pending bit initialised to `b`. -/
theorem tail_emit (L : List Bool) (pre : BinStr) (b : Bool) (rest : BinStr) :
    (run selClauseM ((b :: rest).length + 1)
      { state := selSt 14 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }).state = selSt 17 (by decide) ∧
    Tape.content (run selClauseM ((b :: rest).length + 1)
      { state := selSt 14 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }).work = L.reverse ++ (b :: rest) := by
  have hstep : stepCfg selClauseM
      { state := selSt 14 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ b :: rest, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
      = { state := (selState b),
          inputs := fun _ : Fin 1 =>
            (⟨(pre ++ [b]) ++ rest, (pre ++ [b]).length⟩ : InTape),
          work := ⟨L, false, []⟩ } := by
    rw [sel_step14 L pre b rest]
    simp [List.append_assoc]
  have hlen : (b :: rest).length + 1 = 1 + (rest.length + 1) := by
    simp only [List.length_cons]; omega
  rw [hlen, run_add_steps]
  simp only [sel_run_one, sel_run_zero]
  rw [hstep]
  have hih := pending_aux rest L (pre ++ [b]) b
  rw [hih.1]
  refine ⟨rfl, ?_⟩
  rw [hih.2]

/-! ### Canonical input / output shapes -/

/-- The canonical input of the selector-clause machine, for polarity `p`,
variable index `v` (unary) and the tail `cl` (`= c.flatMap encLit`). -/
def selIn (p : Bool) (v : Nat) (cl : BinStr) : BinStr :=
  [false, true, p] ++ List.replicate v true ++ [false] ++ [true, false] ++ cl ++ [false, false]

/-- The canonical output: the encoding of `(¬y ∨ c)`. -/
def selOut (p : Bool) (v : Nat) (cl : BinStr) : BinStr :=
  [true, false, false, true, !p] ++ List.replicate v true ++ [false] ++ cl ++ [false, false]

/-- The full run of `selClauseM` on the canonical input. -/
theorem selClauseM_run_canon (p : Bool) (v : Nat) (cl : BinStr) :
    (run selClauseM ((selIn p v cl).length + 5)
       (startCfg selClauseM (fun _ : Fin 1 => selIn p v cl))).state = selSt 17 (by decide) ∧
    Tape.content (run selClauseM ((selIn p v cl).length + 5)
       (startCfg selClauseM (fun _ : Fin 1 => selIn p v cl))).work = selOut p v cl := by
  -- phase configurations
  let cfg0 : Config 1 selClauseM := startCfg selClauseM (fun _ : Fin 1 => selIn p v cl)
  let cfg1 : Config 1 selClauseM :=
    { state := selSt 1 (by decide), inputs := fun _ : Fin 1 => (⟨selIn p v cl, 1⟩ : InTape),
      work := ⟨[], false, []⟩ }
  let cfg2 : Config 1 selClauseM :=
    { state := selSt 2 (by decide), inputs := fun _ : Fin 1 => (⟨selIn p v cl, 2⟩ : InTape),
      work := ⟨[], false, []⟩ }
  let restU : BinStr := List.replicate v true ++ [false] ++ [true, false] ++ cl ++ [false, false]
  let cfg3 : Config 1 selClauseM :=
    { state := (if p then selSt 3 (by decide) else selSt 7 (by decide)),
      inputs := fun _ : Fin 1 => (⟨selIn p v cl, 3⟩ : InTape), work := ⟨[true], false, []⟩ }
  let L4 : List Bool := (!p) :: true :: false :: false :: true :: []
  let cfg4 : Config 1 selClauseM :=
    { state := selSt 11 (by decide), inputs := fun _ : Fin 1 => (⟨selIn p v cl, 3⟩ : InTape),
      work := ⟨L4, false, []⟩ }
  let L5 : List Bool := (false :: List.replicate v true) ++ L4
  let unaryIn : BinStr :=
    [false, true, p] ++ List.replicate v true ++ false :: ([true, false] ++ cl ++ [false, false])
  let cfg5 : Config 1 selClauseM :=
    { state := selSt 12 (by decide),
      inputs := fun _ : Fin 1 => (⟨unaryIn, 3 + (v + 1)⟩ : InTape),
      work := ⟨L5, false, []⟩ }
  let cfg6 : Config 1 selClauseM :=
    { state := selSt 14 (by decide),
      inputs := fun _ : Fin 1 => (⟨unaryIn, 3 + (v + 1) + 1 + 1⟩ : InTape),
      work := ⟨L5, false, []⟩ }
  -- per-phase run lemmas
  have hx2 : selIn p v cl = [false, true] ++ p :: restU := by
    simp [selIn, restU, List.append_assoc]
  have E1 : run selClauseM 1 cfg0 = cfg1 := by
    show stepCfg selClauseM cfg0 = cfg1
    exact sel_step0 _
  have E2 : run selClauseM 1 cfg1 = cfg2 := by
    show stepCfg selClauseM cfg1 = cfg2
    exact sel_step1 _
  let cfg2s : Config 1 selClauseM :=
    { state := selSt 2 (by decide),
      inputs := fun _ : Fin 1 => (⟨[false, true] ++ p :: restU, 2⟩ : InTape),
      work := ⟨[], false, []⟩ }
  have E3 : run selClauseM 1 cfg2 = cfg3 := by
    show stepCfg selClauseM cfg2 = cfg3
    have hcfg2 : cfg2 = cfg2s := by simp [cfg2, cfg2s, hx2]
    rw [hcfg2, sel_step2]
    simp [cfg3, hx2]
  have E4 : run selClauseM 4 cfg3 = cfg4 := by
    simp only [cfg3]
    by_cases hp : p = true
    · rw [if_pos hp, run_chain_true]; simp [cfg4, L4, hp]
    · have hp' : p = false := by cases p <;> simp_all
      rw [if_neg hp, run_chain_false]; simp [cfg4, L4, hp']
  have E5 : run selClauseM (v + 1) cfg4 = cfg5 := by
    have hd : selIn p v cl = unaryIn := by
      simp [unaryIn, selIn, List.append_assoc]
    simp only [cfg4, hd, unaryIn]
    rw [show (3 : Nat) = ([false, true, p]).length from rfl, unary_run]
    rfl
  have E6 : run selClauseM 2 cfg5 = cfg6 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, run_add_steps]
    simp only [sel_run_one]
    simp only [cfg5, unaryIn]
    rw [sel_step12, sel_step13]
  -- compose the phases
  have hrun : run selClauseM ((selIn p v cl).length + 5) cfg0 = run selClauseM (cl.length + 3) cfg6 := by
    have hxl : (selIn p v cl).length + 5
        = 1 + (1 + (1 + (4 + ((v + 1) + (2 + (cl.length + 3)))))) := by
      simp only [selIn, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]
      omega
    rw [hxl]
    rw [run_add_steps, E1]
    rw [run_add_steps, E2]
    rw [run_add_steps, E3]
    rw [run_add_steps, E4]
    rw [run_add_steps, E5]
    rw [run_add_steps, E6]
  -- the tail
  let pre : BinStr := [false, true, p] ++ List.replicate v true ++ [false] ++ [true, false]
  obtain ⟨hb, hrest, htel⟩ : ∃ (a : Bool) (l : BinStr), cl ++ [false, false] = a :: l := by
    obtain ⟨a, l, h⟩ := List.exists_cons_of_ne_nil (l := cl ++ [false, false]) (by simp)
    exact ⟨a, l, h⟩
  let cfg6t : Config 1 selClauseM :=
    { state := selSt 14 (by decide),
      inputs := fun _ : Fin 1 => (⟨pre ++ hb :: hrest, pre.length⟩ : InTape),
      work := ⟨L5, false, []⟩ }
  have hdata6 : unaryIn = pre ++ hb :: hrest := by
    simp [unaryIn, pre, htel, List.append_assoc]
  have hpos6 : 3 + (v + 1) + 1 + 1 = pre.length := by
    simp only [pre, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    omega
  have hcfg6 : cfg6 = cfg6t := by simp [cfg6, cfg6t, hdata6, hpos6]
  have hcnt : cl.length + 3 = (hb :: hrest).length + 1 := by
    rw [← htel]; simp
  rw [hrun, hcfg6, hcnt]
  simp only [cfg6t]
  obtain ⟨hs, hc⟩ := tail_emit L5 pre hb hrest
  refine ⟨hs, ?_⟩
  rw [hc, ← htel]
  simp [selOut, L5, L4, List.append_assoc, List.reverse_append, List.reverse_replicate]

/-! ## The literal/clause-level statement -/

/-- **The selector-clause machine.**  On the serialisation of a literal `y`
followed by the serialisation of a clause `c`, `selClauseM` halts in state `17`
and its work tape holds the serialisation of the clause `(¬y ∨ c)`, in exactly
`|input| + 5` steps. -/
theorem selClauseM_run (y : Lit) (c : Clause) :
    (run selClauseM ((encLit y ++ encClause c).length + 5)
       (startCfg selClauseM (fun _ : Fin 1 => encLit y ++ encClause c))).state
        = selSt 17 (by decide) ∧
    Tape.content (run selClauseM ((encLit y ++ encClause c).length + 5)
       (startCfg selClauseM (fun _ : Fin 1 => encLit y ++ encClause c))).work
        = encClause (Lit.neg y :: c) := by
  obtain ⟨v, p⟩ := y
  have hx : encLit ⟨v, p⟩ ++ encClause c = selIn p v (c.flatMap encLit) := by
    simp [encLit, encClause, selIn, List.append_assoc]
  have hout : encClause (Lit.neg ⟨v, p⟩ :: c) = selOut p v (c.flatMap encLit) := by
    simp [encLit, encClause, selOut, Lit.neg, List.append_assoc]
  rw [hx, hout]
  exact selClauseM_run_canon p v (c.flatMap encLit)

/-! ## Correspondence with the `orCNF` selector layer and `encCNF` -/

/-- The formula encoding of a single clause is its clause encoding, wrapped in
the formula tags.  Hence the clause core that `selClauseM` writes is exactly the
body of the one-clause formula `encCNF [clause]`. -/
theorem encCNF_singleton (c : Clause) :
    encCNF [c] = [true, true] ++ encClause c ++ [false, false] := by
  simp [encCNF]

/-- Formula encoding of a clause list, exposing each clause core. -/
theorem encCNF_cons (c : Clause) (Cs : CNF) :
    encCNF (c :: Cs) =
      [true, true] ++ encClause c ++ (Cs.flatMap encClause ++ [false, false]) := by
  simp [encCNF, List.append_assoc]

/-- For the selector `y_i = ⟨i,true⟩`, the clause the machine writes is exactly
the guard clause `(¬y_i ∨ cl)` whose serialisation `orCNF` carries. -/
theorem selClause_enc_neg (i : Nat) (cl : Clause) :
    encClause (Lit.neg (⟨i, true⟩ : Lit) :: cl) = encClause (⟨i, false⟩ :: cl) := by
  simp [Lit.neg]

/-- **Selector guard, machine level.**  Feeding the machine the serialised
selector `y_i = ⟨i,true⟩` and a clause `cl` of the `i`-th disjunct `ds[i]`, it
writes the serialisation of `(¬y_i ∨ cl)` — the guard clause emitted by
`orCNF` — and that clause is a member of `orCNF ds`. -/
theorem selClauseM_emits_guard (ds : List CNF) (i : Nat) (C : CNF)
    (h : ds[i]? = some C) (cl : Clause) (hcl : cl ∈ shiftCNF ds.length C) :
    (run selClauseM
       ((encLit (⟨i, true⟩ : Lit) ++ encClause cl).length + 5)
       (startCfg selClauseM
         (fun _ : Fin 1 => encLit (⟨i, true⟩ : Lit) ++ encClause cl))).state
        = selSt 17 (by decide) ∧
    Tape.content (run selClauseM
       ((encLit (⟨i, true⟩ : Lit) ++ encClause cl).length + 5)
       (startCfg selClauseM
         (fun _ : Fin 1 => encLit (⟨i, true⟩ : Lit) ++ encClause cl))).work
        = encClause (⟨i, false⟩ :: cl) ∧
    (⟨i, false⟩ :: cl) ∈ orCNF ds := by
  have hh := selClauseM_run (⟨i, true⟩ : Lit) cl
  rw [selClause_enc_neg i cl] at hh
  exact ⟨hh.1, hh.2, mem_orCNF_of_mem ds i C h cl hcl⟩

/-- The clause whose serialisation the machine writes is a member of `orCNF`. -/
theorem selClause_guard_mem (ds : List CNF) (i : Nat) (C : CNF)
    (h : ds[i]? = some C) (cl : Clause) (hcl : cl ∈ shiftCNF ds.length C) :
    (⟨i, false⟩ :: cl) ∈ orCNF ds :=
  mem_orCNF_of_mem ds i C h cl hcl

/-! ## Axiom footprints -/

#print axioms selClauseM_absorbing
#print axioms unary_run
#print axioms pending_aux
#print axioms tail_emit
#print axioms selClauseM_run_canon
#print axioms selClauseM_run
#print axioms encCNF_singleton
#print axioms selClauseM_emits_guard

end PVNP
