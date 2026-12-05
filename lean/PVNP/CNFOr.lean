/-
The outer selector-skeleton emitter of the `orCNF` construction.

`orCNF ds` (see `PVNP.CookLevinLang`) is
```
[(y_0 ∨ … ∨ y_{m-1})]  ++  ⋃_{i<m} guardedClauses i m (ds[i])
y_i = ⟨i,true⟩,   guardedClauses i m C = (shiftCNF m C).map (fun cl => ⟨i,false⟩ :: cl)
```
so its clause list is the big clause `(y_0 ∨ … ∨ y_m)` followed, for each disjunct
`i`, by the guard clauses `(¬y_i ∨ c)` for every clause `c` of the shifted
disjunct `shiftCNF m (ds[i])`.  `PVNP.CNFGuard` proves the pure algebra of this
shape (`orCNF_eq_shape`, `mem_orCNF_iff`); `PVNP.CNFBig` emits the big clause;
`PVNP.CNFDisjunct` emits one guard block.  This file is the *outer* skeleton:

* a precise input layout and target output for the whole `orCNF` clause core;
* a fully verified guard driver over **all** disjuncts at once (one run of
  `disjunctM` over the concatenation of the per-disjunct blocks, with a
  different selector per block) — `disjunctM_run_blocks` and
  `disjunctM_emits_guardPart`;
* a purpose-built, **tape-preserving** sequencer `catM A B` (unlike
  `PVNP.CleanRun.seqM`, which overwrites the hand-off cell with `false`) with an
  exact concatenation lemma `catM_run`, so that the outputs of two emitting
  machines concatenate on the single work tape;
* the pure correspondence `encCNF (orCNF ds) = [true,true] ++ orOut ds ++ [false,false]`
  and the split/concatenation `orOut ds = encClause (bigClause ds) ++ blocksOut (orBlocks ds)`;
* the single residual obligation `EmitsBigPrefix`, and the main theorem
  `orCNF_core_emitted` that a driver assembled from it by `catM` emits exactly
  `orOut ds` (hence `encCNF (orCNF ds)`), in an exact number of steps.

Input layout (stated explicitly)
--------------------------------
For a disjunct list `ds` of length `m = B+1`, the skeleton input is

    orIn ds B  =  bigIn B  ++  blocksIn (orBlocks ds)

where

* `bigIn B = false :: 1^B` is the unary count `B` for the big clause
  `encClause (bigLits B)` (the `CNFBig` convention), and
* `orBlocks ds` is the heterogeneous block list of `(selector, clause)` pairs
  `(⟨i,true⟩, c)` with `i < m` and `c ∈ shiftCNF m (ds[i])`; the block for one
  pair is `blockIn y c = encLit y ++ encClause c` (the `disjunctIn` convention,
  selector repeated per clause), and `blocksIn` is the concatenation of those
  blocks.

The target clause core is

    orOut ds = encClause (bigClause ds) ++ blocksOut (orBlocks ds),

with `blocksOut` the concatenation of `encClause (¬y ∨ c)` over the pairs; by
`orBlocks_out` this is exactly `encClause (bigClause ds) ++ (guardPart ds).flatMap encClause`,
i.e. the clause core of `orCNF ds`.

No `sorry`, no new `axiom`, no `native_decide`, no `unsafe`, no `partial`.
-/
import PVNP.CNFGuard
import PVNP.CNFDisjunct
import PVNP.CNFPin
import PVNP.CleanRun

namespace PVNP

open Tseitin

/-! ## Heterogeneous block lists (selector, clause) -/

/-- The serialised input of one block: selector code then clause (the
`disjunctIn`/`blockIn` convention). -/
def blocksIn (bs : List (Lit × Clause)) : BinStr :=
  bs.flatMap (fun p => blockIn p.1 p.2)

/-- The serialised output of the guard clauses of the blocks:
`encClause (¬y ∨ c)` for each pair `(y,c)`. -/
def blocksOut (bs : List (Lit × Clause)) : BinStr :=
  bs.flatMap (fun p => encClause (Lit.neg p.1 :: p.2))

/-- Total steps for the guard driver over `bs`: the per-block `blockSteps`. -/
def blocksSteps (bs : List (Lit × Clause)) : Nat :=
  (bs.map (fun p => blockSteps p.1 p.2)).sum

theorem blocksIn_ne_nil (bs : List (Lit × Clause)) (h : bs ≠ []) :
    blocksIn bs ≠ [] := by
  induction bs with
  | nil => exact absurd rfl h
  | cons p ps ih =>
      rw [blocksIn, List.flatMap_cons]
      intro hnil
      exact absurd (List.append_eq_nil_iff.mp hnil).1 (blockIn_ne_nil p.1 p.2)

/-- Sum of the per-block step counts is the input length plus `3` per block. -/
theorem sum_blocksSteps (bs : List (Lit × Clause)) :
    blocksSteps bs = (blocksIn bs).length + 3 * bs.length := by
  induction bs with
  | nil => simp [blocksSteps, blocksIn]
  | cons p ps ih =>
      obtain ⟨y, c⟩ := p
      have hstep : blocksSteps ((y, c) :: ps) = blockSteps y c + blocksSteps ps := by
        simp [blocksSteps]
      have hin : blocksIn ((y, c) :: ps) = blockIn y c ++ blocksIn ps := by
        simp [blocksIn]
      rw [hstep, hin, ih, blockSteps_eq, List.length_append, List.length_cons]
      omega

/-- Each block has at least four bits. -/
theorem four_le_blockIn (y : Lit) (c : Clause) : 4 ≤ (blockIn y c).length := by
  obtain ⟨v, p⟩ := y
  simp only [blockIn, encLit, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

theorem four_mul_length_le_blocks (bs : List (Lit × Clause)) :
    4 * bs.length ≤ (blocksIn bs).length := by
  induction bs with
  | nil => simp [blocksIn]
  | cons p ps ih =>
      have hin : blocksIn (p :: ps) = blockIn p.1 p.2 ++ blocksIn ps := by
        simp [blocksIn]
      rw [hin, List.length_append, List.length_cons]
      have h := four_le_blockIn p.1 p.2
      omega

/-- **The guard driver is linear in its input.** -/
theorem blocksSteps_le (bs : List (Lit × Clause)) :
    1 + blocksSteps bs ≤ 2 * (blocksIn bs).length + 1 := by
  rw [sum_blocksSteps]
  have := four_mul_length_le_blocks bs
  omega

/-! ## The guard driver over all blocks -/

/-- Running the driver over a nonempty block list from state `0`, with `pre`
already consumed and the work-left stack `L`: it halts at `13` with the guard
outputs pushed onto `L`. -/
theorem run_blocks_pre (bs : List (Lit × Clause)) (pre : BinStr) (L : List Bool)
    (hne : bs ≠ []) :
    run disjunctM (blocksSteps bs)
      { state := dSt 0 (by decide), inputs := fun _ : Fin 1 =>
          (⟨pre ++ blocksIn bs, pre.length⟩ : InTape), work := ⟨L, false, []⟩ }
      = { state := dSt 13 (by decide), inputs := fun _ : Fin 1 =>
            (⟨pre ++ blocksIn bs, (pre ++ blocksIn bs).length⟩ : InTape),
          work := ⟨(blocksOut bs).reverse ++ L, false, []⟩ } := by
  induction bs generalizing pre L with
  | nil => exact absurd rfl hne
  | cons p ps ih =>
      obtain ⟨y, c⟩ := p
      have hstep : blocksSteps ((y, c) :: ps) = blockSteps y c + blocksSteps ps := by
        simp [blocksSteps]
      have hin : blocksIn ((y, c) :: ps) = blockIn y c ++ blocksIn ps := by
        simp [blocksIn]
      have hout : blocksOut ((y, c) :: ps) = encClause (Lit.neg y :: c) ++ blocksOut ps := by
        simp [blocksOut]
      rw [hstep, hin, hout]
      by_cases hps : ps = []
      · subst hps
        simp only [blocksSteps, blocksIn, blocksOut, List.flatMap_nil, List.append_nil,
          List.map_nil, List.sum_nil, Nat.add_zero]
        rw [block_run_done y c pre L]
        rw [show pre.length + (blockIn y c).length = (pre ++ blockIn y c).length by
          simp [List.length_append]]
      · have hne_rest : blocksIn ps ≠ [] := blocksIn_ne_nil ps hps
        obtain ⟨b, rest', hbr⟩ := List.exists_cons_of_ne_nil hne_rest
        rw [show blockIn y c ++ blocksIn ps = blockIn y c ++ (b :: rest') by rw [hbr]]
        rw [run_add_steps]
        rw [show pre ++ (blockIn y c ++ (b :: rest'))
              = pre ++ blockIn y c ++ (b :: rest') by simp [List.append_assoc]]
        rw [block_run_more y c b rest' pre L]
        rw [← hbr]
        rw [show pre.length + (blockIn y c).length = (pre ++ blockIn y c).length by
          simp [List.length_append]]
        rw [ih (pre ++ blockIn y c) ((encClause (Lit.neg y :: c)).reverse ++ L) hps]
        rw [List.reverse_append]
        simp only [List.append_assoc]

/-- **Exact run of the guard driver over all blocks.**  From the block-list
input, the driver halts after `1 + blocksSteps bs` steps with `blocksOut bs`
followed by the resting blank cell on the work tape. -/
theorem disjunctM_run_blocks (bs : List (Lit × Clause)) :
    (run disjunctM (1 + blocksSteps bs)
       (startCfg disjunctM (fun _ : Fin 1 => blocksIn bs))).state
        = dSt 13 (by decide) ∧
    Tape.content (run disjunctM (1 + blocksSteps bs)
       (startCfg disjunctM (fun _ : Fin 1 => blocksIn bs))).work
        = blocksOut bs ++ [false] := by
  by_cases hbs : bs = []
  · subst hbs
    simp only [blocksIn, blocksOut, List.flatMap_nil, blocksSteps, List.map_nil,
      List.sum_nil, Nat.add_zero]
    rw [d_run_one]
    rw [show startCfg disjunctM (fun _ : Fin 1 => ([] : BinStr))
          = { state := dSt 12 (by decide),
              inputs := fun _ : Fin 1 => (⟨[], ([] : BinStr).length⟩ : InTape),
              work := (⟨[], false, []⟩ : Tape) } from rfl]
    rw [d_step12_none [] []]
    refine ⟨rfl, ?_⟩
    simp [Tape.content]
  · have hne : blocksIn bs ≠ [] := blocksIn_ne_nil bs hbs
    obtain ⟨b, rest, hbr⟩ := List.exists_cons_of_ne_nil hne
    rw [show startCfg disjunctM (fun _ : Fin 1 => blocksIn bs)
          = { state := dSt 12 (by decide),
              inputs := fun _ : Fin 1 =>
                (⟨([] : BinStr) ++ b :: rest, ([] : BinStr).length⟩ : InTape),
              work := (⟨[], false, []⟩ : Tape) } by
      simp [startCfg, hbr, Tape.blank]]
    rw [show (1 + blocksSteps bs) = 1 + blocksSteps bs from rfl, run_add_steps]
    rw [d_run_one, d_step12_some [] rest b []]
    rw [← hbr]
    rw [run_blocks_pre bs [] [] hbs]
    refine ⟨rfl, ?_⟩
    simp [Tape.content, List.reverse_reverse, List.append_assoc]

/-! ## The block list of `orCNF ds` -/

/-- For a disjunct list `ds` of length `m`, the `(selector, clause)` pairs whose
guards make up `orCNF ds`: `(⟨i,true⟩, c)` for `i < m` and each clause `c` of
the shifted disjunct `shiftCNF m (ds[i])`. -/
def orBlocks (ds : List CNF) : List (Lit × Clause) :=
  (List.range ds.length).flatMap (fun i =>
    (shiftCNF ds.length (ds.getD i [])).map (fun c => ((⟨i, true⟩ : Lit), c)))

/-- Pointwise congruence for `flatMap` over a `range`, for a general element type
(the block lists are `List (Lit × Clause)`, not `CNF`). -/
theorem flatMap_range_congr_g {α : Type} {n : Nat} {f g : Nat → List α}
    (h : ∀ i, i < n → f i = g i) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  simp only [List.flatMap_def]
  congr 1
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

/-- The clause serialisation of `orBlocks ds` is exactly the guard block of
`orCNF ds`. -/
theorem orBlocks_out (ds : List CNF) :
    blocksOut (orBlocks ds) = (guardPart ds).flatMap encClause := by
  unfold orBlocks blocksOut guardPart guardedClauses
  simp only [List.flatMap_assoc]
  apply flatMap_range_congr_g
  intro i _
  rw [List.flatMap_map, List.flatMap_map]
  rfl

/-- The serialised block input of `orBlocks ds`. -/
theorem orBlocks_in (ds : List CNF) :
    blocksIn (orBlocks ds)
      = (List.range ds.length).flatMap
          (fun i => disjunctIn (⟨i, true⟩ : Lit) (shiftCNF ds.length (ds.getD i []))) := by
  unfold orBlocks blocksIn disjunctIn
  simp only [List.flatMap_assoc]
  apply flatMap_range_congr_g
  intro i _
  rw [List.flatMap_map]

/-! ## The target clause core `orOut` -/

/-- The clause core of `orCNF ds`: the big clause followed by the guards. -/
def orOut (ds : List CNF) : BinStr :=
  encClause (bigClause ds) ++ (guardPart ds).flatMap encClause

/-- The core splits into the big clause and the guard blocks of `orBlocks`. -/
theorem orOut_eq_big_append (ds : List CNF) :
    orOut ds = encClause (bigClause ds) ++ blocksOut (orBlocks ds) := by
  unfold orOut
  rw [orBlocks_out]

/-- **The clause core of `orCNF`.**  Serialising `orCNF ds` clause by clause is
exactly `orOut ds`. -/
theorem orCNF_flatMap_encClause (ds : List CNF) :
    (orCNF ds).flatMap encClause = orOut ds := by
  rw [orCNF_eq_shape]
  unfold orCNFShape orOut
  simp only [List.flatMap_cons, List.nil_append]

/-- **The framed formula.**  `encCNF` of `orCNF ds` is the two-bit formula frame
around the clause core. -/
theorem encCNF_orCNF (ds : List CNF) :
    encCNF (orCNF ds) = [true, true] ++ orOut ds ++ [false, false] := by
  unfold encCNF
  rw [orCNF_flatMap_encClause]
  simp [List.append_assoc]

/-- **Membership correspondence.**  Every clause of the emitted list
`orClauses ds = bigClause ds :: guardPart ds` is a clause of `orCNF ds` (the
`mem_orCNF_iff` direction used by the driver). -/
theorem orCNFShape_mem_orCNF (ds : List CNF) {cl : Clause}
    (h : cl ∈ orCNFShape ds) : cl ∈ orCNF ds := by
  rw [orCNF_eq_shape]
  exact h

/-- The big clause is emitted and is a clause of `orCNF ds`. -/
theorem bigClause_mem_shape (ds : List CNF) : bigClause ds ∈ orCNFShape ds :=
  List.mem_cons_self

/-- Every guard clause is emitted and is a clause of `orCNF ds`. -/
theorem guardPart_mem_shape (ds : List CNF) {cl : Clause}
    (h : cl ∈ guardPart ds) : cl ∈ orCNFShape ds :=
  List.mem_cons_of_mem _ h

/-! ## The count prefix and the skeleton input -/

/-- `bigLits B` is `bigClause ds` when `ds` has `B+1` disjuncts (the `CNFBig`
big-clause convention). -/
theorem bigLits_eq_bigClause' (ds : List CNF) (B : Nat) (h : ds.length = B + 1) :
    bigLits B = bigClause ds := bigLits_eq_bigClause ds B h

/-- The full skeleton input: the big-clause count prefix then the guard blocks. -/
def orIn (ds : List CNF) (B : Nat) : BinStr :=
  bigIn B ++ blocksIn (orBlocks ds)

/-! ## The guard entry from a continuation configuration -/

/-- **The guard driver from an arbitrary continuation.**  Starting at state `12`
with `pre` already consumed, the work-left stack `L`, and the block list ahead,
the driver halts with the guard outputs pushed onto `L`. -/
theorem disjunctM_run_blocks_gen (bs : List (Lit × Clause)) (pre : BinStr) (L : List Bool) :
    (run disjunctM (1 + blocksSteps bs)
       { state := dSt 12 (by decide),
         inputs := fun _ : Fin 1 => (⟨pre ++ blocksIn bs, pre.length⟩ : InTape),
         work := ⟨L, false, []⟩ }).state = dSt 13 (by decide) ∧
    Tape.content (run disjunctM (1 + blocksSteps bs)
       { state := dSt 12 (by decide),
         inputs := fun _ : Fin 1 => (⟨pre ++ blocksIn bs, pre.length⟩ : InTape),
         work := ⟨L, false, []⟩ }).work = L.reverse ++ blocksOut bs ++ [false] := by
  by_cases hbs : bs = []
  · subst hbs
    simp only [blocksIn, blocksOut, List.flatMap_nil, blocksSteps, List.map_nil,
      List.sum_nil, Nat.add_zero, List.append_nil]
    rw [d_run_one]
    rw [d_step12_none pre L]
    refine ⟨rfl, ?_⟩
    simp [Tape.content]
  · have hne : blocksIn bs ≠ [] := blocksIn_ne_nil bs hbs
    obtain ⟨b, rest, hbr⟩ := List.exists_cons_of_ne_nil hne
    rw [show pre ++ blocksIn bs = pre ++ b :: rest by rw [hbr]]
    rw [show (1 + blocksSteps bs) = 1 + blocksSteps bs from rfl, run_add_steps]
    rw [d_run_one, d_step12_some pre rest b L]
    rw [← hbr]
    rw [run_blocks_pre bs pre L hbs]
    refine ⟨rfl, ?_⟩
    simp [Tape.content, List.reverse_append, List.reverse_reverse, List.append_assoc]

/-- The same run, stated as an exact configuration equality (needed to splice the
guard phase onto a continuation tape). -/
theorem disjunctM_run_blocks_gen_cfg (bs : List (Lit × Clause)) (pre : BinStr) (L : List Bool) :
    run disjunctM (1 + blocksSteps bs)
      { state := dSt 12 (by decide),
        inputs := fun _ : Fin 1 => (⟨pre ++ blocksIn bs, pre.length⟩ : InTape),
        work := ⟨L, false, []⟩ }
    = { state := dSt 13 (by decide),
        inputs := fun _ : Fin 1 =>
          (⟨pre ++ blocksIn bs, (pre ++ blocksIn bs).length⟩ : InTape),
        work := ⟨(blocksOut bs).reverse ++ L, false, []⟩ } := by
  by_cases hbs : bs = []
  · subst hbs
    simp only [blocksIn, blocksOut, List.flatMap_nil, blocksSteps, List.map_nil,
      List.sum_nil, Nat.add_zero, List.append_nil]
    rw [d_run_one, d_step12_none pre L]
    rfl
  · have hne : blocksIn bs ≠ [] := blocksIn_ne_nil bs hbs
    obtain ⟨b, rest, hbr⟩ := List.exists_cons_of_ne_nil hne
    rw [show pre ++ blocksIn bs = pre ++ b :: rest by rw [hbr]]
    rw [show (1 + blocksSteps bs) = 1 + blocksSteps bs from rfl, run_add_steps]
    rw [d_run_one, d_step12_some pre rest b L]
    rw [← hbr]
    rw [run_blocks_pre bs pre L hbs]

/-! ## The machine-verified halves -/

/-- **The big-clause half.**  `bigClauseM` emits `encClause (bigLits B)`, the
first part of `orOut`, in exactly `3*(B*(B+1)/2) + 19*B + 25` steps. -/
theorem bigHalf_run (B : Nat) :
    bigClauseM.isHalt (run bigClauseM (3 * (B * (B + 1) / 2) + 19 * B + 25)
        (startCfg bigClauseM (fun _ : Fin 1 => bigIn B))).state = true ∧
    Tape.content (run bigClauseM (3 * (B * (B + 1) / 2) + 19 * B + 25)
        (startCfg bigClauseM (fun _ : Fin 1 => bigIn B))).work = encClause (bigLits B) :=
  bigClauseM_run B

/-- **The guard half, machine level.**  On the block-list input `blocksIn
(orBlocks ds)`, one run of `disjunctM` emits the *whole* guard block of
`orCNF ds` (every disjunct, with its own selector), and every clause of the
emitted list — the big clause and the guards — is a clause of `orCNF ds`. -/
theorem disjunctM_emits_guardPart (ds : List CNF) :
    (run disjunctM (1 + blocksSteps (orBlocks ds))
       (startCfg disjunctM (fun _ : Fin 1 => blocksIn (orBlocks ds)))).state
        = dSt 13 (by decide) ∧
    Tape.content (run disjunctM (1 + blocksSteps (orBlocks ds))
       (startCfg disjunctM (fun _ : Fin 1 => blocksIn (orBlocks ds)))).work
        = (guardPart ds).flatMap encClause ++ [false] ∧
    (∀ cl ∈ orCNFShape ds, cl ∈ orCNF ds) := by
  obtain ⟨hs, hc⟩ := disjunctM_run_blocks (orBlocks ds)
  refine ⟨hs, ?_, ?_⟩
  · rw [hc, orBlocks_out]
  · intro cl h
    exact orCNFShape_mem_orCNF ds h

/-- **The guard pass is linear in its input.** -/
theorem disjunctM_guard_time_le (ds : List CNF) :
    1 + blocksSteps (orBlocks ds) ≤ 2 * (blocksIn (orBlocks ds)).length + 1 :=
  blocksSteps_le (orBlocks ds)

/-- The guard half runs on exactly the block list of the skeleton input. -/
theorem orIn_eq (ds : List CNF) (B : Nat) :
    orIn ds B = bigIn B ++ blocksIn (orBlocks ds) := rfl

/-! ## A tape-preserving sequencer

`catM A B` runs `A` to its first halting state, then continues in `B` from the
same control-free tape and input head.  Unlike `PVNP.CleanRun.seqM`, whose
hand-off overwrites the current work cell with `false` (it sequences *deciders*
that must start from a blank tape), the hand-off here writes the *current* cell
back and does not move: the tape is preserved exactly, so the outputs of two
emitters concatenate on the single work tape. -/

variable {k : Nat}

/-- Left injection of an `A` state into the composed control. -/
abbrev catInl (A B : Machine k) (q : Fin A.Q) : Fin (A.Q + B.Q) :=
  ⟨q.val, by have := q.isLt; omega⟩

/-- Right injection of a `B` state into the composed control. -/
abbrev catInr (A B : Machine k) (q : Fin B.Q) : Fin (A.Q + B.Q) :=
  ⟨A.Q + q.val, by have := q.isLt; omega⟩

@[simp] theorem catInl_val (A B : Machine k) (q : Fin A.Q) : (catInl A B q).val = q.val := rfl

@[simp] theorem catInr_val (A B : Machine k) (q : Fin B.Q) :
    (catInr A B q).val = A.Q + q.val := rfl

theorem catInr_not_lt (A B : Machine k) (q : Fin B.Q) : ¬ ((catInr A B q).val < A.Q) := by
  rw [catInr_val]; omega

theorem catInr_sub (A B : Machine k) (q : Fin B.Q) :
    (⟨(catInr A B q).val - A.Q, by have := q.isLt; rw [catInr_val]; omega⟩ : Fin B.Q) = q := by
  apply Fin.ext
  show (catInr A B q).val - A.Q = q.val
  rw [catInr_val]
  omega

/-- Splitting one step off a run, stated so that it rewrites regardless of the
syntactic shape of `n + 1`. -/
theorem run_add_one {k : Nat} (M : Machine k) (n : Nat) (c : Config k M) :
    run M (n + 1) c = stepCfg M (run M n c) := rfl

/-- Halting: never in the `A` block; `B`'s own halting predicate in the `B` block. -/
def catIsHalt (A B : Machine k) (q : Fin (A.Q + B.Q)) : Bool :=
  if _h : q.val < A.Q then false
  else B.isHalt ⟨q.val - A.Q, by omega⟩

/-- Acceptance: `A`'s block is accepting (it is not a decision point), the `B`
block uses `B`'s acceptance. -/
def catAccept (A B : Machine k) (q : Fin (A.Q + B.Q)) : Bool :=
  if _h : q.val < A.Q then true
  else B.accept ⟨q.val - A.Q, by omega⟩

/-- The transition: follow `A` in the `A` block; at an `A` halting state hand off
to `B`'s start writing the current cell back and not moving; follow `B` in the
`B` block. -/
def catStep (A B : Machine k) (q : Fin (A.Q + B.Q))
    (σ : Fin k → Option Bool) (w : Bool) : Fin (A.Q + B.Q) × Bool × Dir × (Fin k → Dir) :=
  if h : q.val < A.Q then
    let q1 : Fin A.Q := ⟨q.val, h⟩
    if A.isHalt q1 then
      (catInr A B B.start, w, Dir.N, fun _ => Dir.N)
    else
      let s := A.step q1 σ w
      (catInl A B s.1, s.2.1, s.2.2.1, s.2.2.2)
  else
    let q2 : Fin B.Q := ⟨q.val - A.Q, by omega⟩
    let s := B.step q2 σ w
    (catInr A B s.1, s.2.1, s.2.2.1, s.2.2.2)

/-- **The tape-preserving sequencer.** -/
def catM (A B : Machine k) : Machine k where
  Q      := A.Q + B.Q
  start  := catInl A B A.start
  isHalt := catIsHalt A B
  accept := catAccept A B
  step   := catStep A B

@[simp] theorem catM_step_apply (A B : Machine k) (q : Fin (catM A B).Q)
    (σ : Fin k → Option Bool) (w : Bool) :
    (catM A B).step q σ w = catStep A B q σ w := rfl

@[simp] theorem catM_isHalt_apply (A B : Machine k) (q : Fin (catM A B).Q) :
    (catM A B).isHalt q = catIsHalt A B q := rfl

theorem catIsHalt_inl (A B : Machine k) (q : Fin A.Q) :
    catIsHalt A B (catInl A B q) = false := by
  unfold catIsHalt
  rw [dite_eq_left q.isLt]

theorem catIsHalt_inr (A B : Machine k) (q : Fin B.Q) :
    catIsHalt A B (catInr A B q) = B.isHalt q := by
  unfold catIsHalt
  rw [dite_eq_right (catInr_not_lt A B q)]
  rw [catInr_sub]

theorem catStep_inl_of_notHalt (A B : Machine k) (q : Fin A.Q)
    (σ : Fin k → Option Bool) (w : Bool) (hq : A.isHalt q = false) :
    catStep A B (catInl A B q) σ w =
      (let s := A.step q σ w
       (catInl A B s.1, s.2.1, s.2.2.1, s.2.2.2)) := by
  unfold catStep
  rw [dite_eq_left q.isLt]
  dsimp only
  rw [show A.isHalt (⟨q.val, q.isLt⟩ : Fin A.Q) = false from hq]
  rfl

theorem catStep_inl_of_halt (A B : Machine k) (q : Fin A.Q)
    (σ : Fin k → Option Bool) (w : Bool) (hq : A.isHalt q = true) :
    catStep A B (catInl A B q) σ w = (catInr A B B.start, w, Dir.N, fun _ => Dir.N) := by
  unfold catStep
  rw [dite_eq_left q.isLt]
  dsimp only
  rw [show A.isHalt (⟨q.val, q.isLt⟩ : Fin A.Q) = true from hq]
  rfl

theorem catStep_inr (A B : Machine k) (q : Fin B.Q)
    (σ : Fin k → Option Bool) (w : Bool) :
    catStep A B (catInr A B q) σ w =
      (let s := B.step q σ w
       (catInr A B s.1, s.2.1, s.2.2.1, s.2.2.2)) := by
  unfold catStep
  rw [dite_eq_right (catInr_not_lt A B q)]
  dsimp only
  rw [catInr_sub]

/-! ## Simulation of the two blocks -/

/-- The composed configuration agrees exactly with the underlying `A` configuration. -/
def SimA (A B : Machine k) (cA : Config k A) (c : Config k (catM A B)) : Prop :=
  c.state = catInl A B cA.state ∧ c.work = cA.work ∧ c.inputs = cA.inputs

/-- The composed configuration agrees exactly with the underlying `B` configuration. -/
def SimB (A B : Machine k) (cB : Config k B) (c : Config k (catM A B)) : Prop :=
  c.state = catInr A B cB.state ∧ c.work = cB.work ∧ c.inputs = cB.inputs

theorem simA_start (A B : Machine k) (args : Fin k → BinStr) :
    SimA A B (startCfg A args) (startCfg (catM A B) args) :=
  ⟨rfl, rfl, rfl⟩

theorem simA_step (A B : Machine k) (cA : Config k A) (c : Config k (catM A B))
    (h : SimA A B cA c) (hnh : A.isHalt cA.state = false) :
    SimA A B (stepCfg A cA) (stepCfg (catM A B) c) := by
  obtain ⟨hs, hw, hi⟩ := h
  have hσ : (fun i : Fin k => InTape.read (c.inputs i))
      = (fun i : Fin k => InTape.read (cA.inputs i)) := by rw [hi]
  have hcell : c.work.cell = cA.work.cell := by rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepCfg]
    rw [catM_step_apply, hs, hσ,
      catStep_inl_of_notHalt A B cA.state (fun i => InTape.read (cA.inputs i)) c.work.cell hnh, hw]
  · simp only [stepCfg]
    rw [catM_step_apply, hs, hσ,
      catStep_inl_of_notHalt A B cA.state (fun i => InTape.read (cA.inputs i)) c.work.cell hnh, hw]
  · simp only [stepCfg]
    rw [catM_step_apply, hs, hσ,
      catStep_inl_of_notHalt A B cA.state (fun i => InTape.read (cA.inputs i)) c.work.cell hnh,
      hi, hw]

/-- At an `A` halting state the sequencer hands off to `B`'s start, leaving the
work tape and input tapes exactly as they were. -/
theorem simA_handoff (A B : Machine k) (cA : Config k A) (c : Config k (catM A B))
    (h : SimA A B cA c) (hh : A.isHalt cA.state = true) :
    (stepCfg (catM A B) c).state = catInr A B B.start ∧
    (stepCfg (catM A B) c).work = cA.work ∧
    (stepCfg (catM A B) c).inputs = cA.inputs := by
  obtain ⟨hs, hw, hi⟩ := h
  have hσ : (fun i : Fin k => InTape.read (c.inputs i))
      = (fun i : Fin k => InTape.read (cA.inputs i)) := by rw [hi]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepCfg]
    rw [catM_step_apply, hs, hσ,
      catStep_inl_of_halt A B cA.state (fun i => InTape.read (cA.inputs i)) c.work.cell hh]
  · simp only [stepCfg]
    rw [catM_step_apply, hs, hσ,
      catStep_inl_of_halt A B cA.state (fun i => InTape.read (cA.inputs i)) c.work.cell hh]
    simp [Tape.write, Tape.move, hw]
  · simp only [stepCfg]
    rw [catM_step_apply, hs, hσ,
      catStep_inl_of_halt A B cA.state (fun i => InTape.read (cA.inputs i)) c.work.cell hh, hi]
    funext i
    rfl

/-- The `A` block is simulated exactly up to the first halting time. -/
theorem simA_run (A B : Machine k) (args : Fin k → BinStr) (tA : Nat)
    (hfirst : ∀ s : Nat, s < tA → A.isHalt (run A s (startCfg A args)).state = false) :
    ∀ s : Nat, s ≤ tA →
      SimA A B (run A s (startCfg A args))
        (run (catM A B) s (startCfg (catM A B) args)) := by
  intro s
  induction s with
  | zero => intro _; exact simA_start A B args
  | succ n ih =>
      intro hs
      exact simA_step A B _ _ (ih (by omega)) (hfirst n (by omega))

theorem simB_step (A B : Machine k) (cB : Config k B) (c : Config k (catM A B))
    (h : SimB A B cB c) :
    SimB A B (stepCfg B cB) (stepCfg (catM A B) c) := by
  obtain ⟨hs, hw, hi⟩ := h
  have hσ : (fun i : Fin k => InTape.read (c.inputs i))
      = (fun i : Fin k => InTape.read (cB.inputs i)) := by rw [hi]
  have hcell : c.work.cell = cB.work.cell := by rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepCfg]
    rw [catM_step_apply, hs, hσ,
      catStep_inr A B cB.state (fun i => InTape.read (cB.inputs i)) c.work.cell, hcell]
  · simp only [stepCfg]
    rw [catM_step_apply, hs, hσ,
      catStep_inr A B cB.state (fun i => InTape.read (cB.inputs i)) c.work.cell, hcell, hw]
  · simp only [stepCfg]
    rw [catM_step_apply, hs, hσ,
      catStep_inr A B cB.state (fun i => InTape.read (cB.inputs i)) c.work.cell, hcell, hi]

/-- The `B` block is simulated exactly from any starting continuation. -/
theorem simB_run (A B : Machine k) (tB : Nat) (cB : Config k B) (c0 : Config k (catM A B))
    (h : SimB A B cB c0) :
    SimB A B (run B tB cB) (run (catM A B) tB c0) := by
  induction tB generalizing cB c0 with
  | zero => exact h
  | succ n ih =>
      rw [run_add_one, run_add_one]
      exact simB_step A B _ _ (ih cB c0 h)

/-- **The exact concatenation lemma.**  If `A` first halts at time `tA` and `B`
runs `tB` steps from the resulting tape and input head (with state `B.start`),
then the sequencer runs `tA + 1 + tB` steps and its circuit agrees exactly with
the `B` run.  Because the hand-off preserves the tape, `B`'s output is appended
after `A`'s on the single work tape. -/
theorem catM_run (A B : Machine k) (args : Fin k → BinStr) (tA tB : Nat)
    (hfirst : ∀ s : Nat, s < tA → A.isHalt (run A s (startCfg A args)).state = false)
    (hhalt : A.isHalt (run A tA (startCfg A args)).state = true)
    (cB : Config k B)
    (hstate : cB.state = B.start)
    (hinputs : cB.inputs = (run A tA (startCfg A args)).inputs)
    (hwork : cB.work = (run A tA (startCfg A args)).work) :
    SimB A B (run B tB cB) (run (catM A B) (tA + 1 + tB) (startCfg (catM A B) args)) := by
  have hsim := simA_run A B args tA hfirst tA (Nat.le_refl tA)
  have hhand := simA_handoff A B _ _ hsim hhalt
  have hbase : SimB A B cB (run (catM A B) (tA + 1) (startCfg (catM A B) args)) := by
    rw [run_add_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [hhand.1, hstate]
    · rw [hhand.2.1, hwork]
    · rw [hhand.2.2, hinputs]
  rw [show tA + 1 + tB = (tA + 1) + tB from rfl, run_add]
  exact simB_run A B tB cB
    (run (catM A B) (tA + 1) (startCfg (catM A B) args)) hbase

/-- **The sequencer is absorbing** whenever its second part is. -/
theorem catM_absorbing (A B : Machine k) (hB : Absorbing B) : Absorbing (catM A B) := by
  intro q σ w hq
  by_cases hlt : q.val < A.Q
  · exfalso
    have hf : (catM A B).isHalt q = false := by
      rw [catM_isHalt_apply]
      unfold catIsHalt
      rw [dite_eq_left hlt]
    rw [hf] at hq
    exact Bool.false_ne_true hq
  · let q2 : Fin B.Q := ⟨q.val - A.Q, by
      have hq' : q.val < A.Q + B.Q := by
        simpa only [show (catM A B).Q = A.Q + B.Q from rfl] using q.isLt
      omega⟩
    have hqeq : q = catInr A B q2 := by
      apply Fin.ext
      rw [catInr_val]
      dsimp only [q2]
      omega
    have hq2 : B.isHalt q2 = true := by
      have hq' := hq
      rw [catM_isHalt_apply] at hq'
      rw [hqeq] at hq'
      rwa [catIsHalt_inr] at hq'
    rw [catM_step_apply, hqeq, catStep_inr]
    dsimp only
    rw [hB q2 σ w hq2]

/-! ## The residual big-clause prefix emitter -/

/-- **Residual obligation.**  A `Machine 1` that, on `bigIn B ++ rest`, halts after
`tA` steps having emitted exactly the big clause `encClause (bigLits B)` and
*stopped*: the input head sits at the start of `rest` (position `|bigIn B|`) and
the work tape is `⟨(encClause (bigLits B)).reverse, false, []⟩`, the exact
continuation state from which the guard driver's `pre`/`L` generalisation
applies.

`PVNP.CNFBig.bigClauseM` supplies every part of this except the fence and the
final head move: it scans to the *end* of its input (so it would consume `rest`),
it returns its input head to position `0` (the drag-based block loop), and it
leaves the last output bit in the work cell rather than on the left stack.  A
`framedBigM`-style sibling with a sentinel-bounded scan and one extra right move
satisfies this obligation; that sibling is not built here. -/
def EmitsBigPrefix (B : Nat) (rest : BinStr) : Prop :=
  ∃ (M : Machine 1) (tA : Nat), Absorbing M ∧
    (∀ s : Nat, s < tA →
      M.isHalt (run M s (startCfg M (fun _ : Fin 1 => bigIn B ++ rest))).state = false) ∧
    M.isHalt (run M tA (startCfg M (fun _ : Fin 1 => bigIn B ++ rest))).state = true ∧
    (run M tA (startCfg M (fun _ : Fin 1 => bigIn B ++ rest))).inputs 0
        = (⟨bigIn B ++ rest, (bigIn B).length⟩ : InTape) ∧
    (run M tA (startCfg M (fun _ : Fin 1 => bigIn B ++ rest))).work
        = (⟨(encClause (bigLits B)).reverse, false, []⟩ : Tape)

/-- The skeleton emitter's obligation: some machine emits `orOut ds` (followed by
the resting blank cell) from the skeleton input `orIn ds B`. -/
def EmitsOrCNFCore (ds : List CNF) (B : Nat) : Prop :=
  ∃ (M : Machine 1) (t : Nat), Absorbing M ∧
    M.isHalt (run M t (startCfg M (fun _ : Fin 1 => orIn ds B))).state = true ∧
    Tape.content (run M t (startCfg M (fun _ : Fin 1 => orIn ds B))).work
      = orOut ds ++ [false]

/-- **Main theorem: the two phases concatenate.**  Given the residual big-clause
prefix emitter, the tape-preserving sequencer `catM` with the guard driver
`disjunctM` emits the whole `orCNF ds` clause core `orOut ds` from the skeleton
input, in exactly `tA + 1 + (1 + blocksSteps (orBlocks ds))` steps. -/
theorem orCNF_core_emitted (B : Nat) (ds : List CNF) (hB : ds.length = B + 1)
    (hBP : EmitsBigPrefix B (blocksIn (orBlocks ds))) :
    EmitsOrCNFCore ds B := by
  obtain ⟨Mbig, tA, hAbs, hfirst, hhalt, hinp, hwork⟩ := hBP
  let cB : Config 1 disjunctM :=
    { state := dSt 12 (by decide),
      inputs := fun _ : Fin 1 =>
        (⟨bigIn B ++ blocksIn (orBlocks ds), (bigIn B).length⟩ : InTape),
      work := (⟨(encClause (bigLits B)).reverse, false, []⟩ : Tape) }
  have hstate : cB.state = disjunctM.start := rfl
  have hcinp : cB.inputs
      = (run Mbig tA (startCfg Mbig
          (fun _ : Fin 1 => bigIn B ++ blocksIn (orBlocks ds)))).inputs := by
    funext i
    have hi : i = 0 := fin1_eq i
    rw [hi]
    show (⟨bigIn B ++ blocksIn (orBlocks ds), (bigIn B).length⟩ : InTape)
      = (run Mbig tA (startCfg Mbig
          (fun _ : Fin 1 => bigIn B ++ blocksIn (orBlocks ds)))).inputs 0
    exact hinp.symm
  have hcwork : cB.work
      = (run Mbig tA (startCfg Mbig
          (fun _ : Fin 1 => bigIn B ++ blocksIn (orBlocks ds)))).work := by
    show (⟨(encClause (bigLits B)).reverse, false, []⟩ : Tape) = _
    exact hwork.symm
  have hs := catM_run Mbig disjunctM
    (fun _ : Fin 1 => bigIn B ++ blocksIn (orBlocks ds))
    tA (1 + blocksSteps (orBlocks ds)) hfirst hhalt cB hstate hcinp hcwork
  have hgen := disjunctM_run_blocks_gen_cfg (orBlocks ds) (bigIn B)
    ((encClause (bigLits B)).reverse)
  have hcBeq : cB
      = { state := dSt 12 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨bigIn B ++ blocksIn (orBlocks ds), (bigIn B).length⟩ : InTape),
          work := (⟨(encClause (bigLits B)).reverse, false, []⟩ : Tape) } := rfl
  have hcrun : run disjunctM (1 + blocksSteps (orBlocks ds)) cB
      = { state := dSt 13 (by decide),
          inputs := fun _ : Fin 1 =>
            (⟨bigIn B ++ blocksIn (orBlocks ds),
              (bigIn B ++ blocksIn (orBlocks ds)).length⟩ : InTape),
          work := ⟨(blocksOut (orBlocks ds)).reverse
            ++ (encClause (bigLits B)).reverse, false, []⟩ } := by
    rw [hcBeq]
    exact hgen
  refine ⟨catM Mbig disjunctM,
    tA + 1 + (1 + blocksSteps (orBlocks ds)),
    catM_absorbing Mbig disjunctM disjunctM_absorbing, ?_, ?_⟩
  · rw [orIn_eq ds B, hs.1, hcrun]
    show catIsHalt Mbig disjunctM
      (catInr Mbig disjunctM (dSt 13 (by decide))) = true
    rw [catIsHalt_inr]
    rfl
  · rw [orIn_eq ds B, hs.2.1, hcrun]
    simp only [Tape.content, List.nil_append, List.append_nil, List.singleton_append]
    rw [show ((blocksOut (orBlocks ds)).reverse ++ (encClause (bigLits B)).reverse).reverse
          = encClause (bigLits B) ++ blocksOut (orBlocks ds) by
        rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse]]
    rw [bigLits_eq_bigClause ds B hB, ← orOut_eq_big_append ds]

/-- The emitted clause core frames into the serialised formula `encCNF (orCNF ds)`. -/
theorem orCNF_formula_emitted (B : Nat) (ds : List CNF) (h : EmitsOrCNFCore ds B) :
    ∃ (M : Machine 1) (t : Nat), Absorbing M ∧
      M.isHalt (run M t (startCfg M (fun _ : Fin 1 => orIn ds B))).state = true ∧
      encCNF (orCNF ds) = [true, true] ++
        (Tape.content (run M t (startCfg M (fun _ : Fin 1 => orIn ds B))).work).dropLast
        ++ [false, false] := by
  obtain ⟨M, t, hAbs, hHalt, hCont⟩ := h
  refine ⟨M, t, hAbs, hHalt, ?_⟩
  rw [hCont, encCNF_orCNF, List.dropLast_concat, List.append_assoc]

/-- **The framed formula, modulo the residual.**  Given the big-clause prefix
emitter, some single-tape machine emits the serialisation `encCNF (orCNF ds)` of
the whole selector-guarded disjunction from the skeleton input `orIn ds B`. -/
theorem orCNF_formula_of_bigPrefix (B : Nat) (ds : List CNF) (hB : ds.length = B + 1)
    (hBP : EmitsBigPrefix B (blocksIn (orBlocks ds))) :
    ∃ (M : Machine 1) (t : Nat), Absorbing M ∧
      M.isHalt (run M t (startCfg M (fun _ : Fin 1 => orIn ds B))).state = true ∧
      encCNF (orCNF ds) = [true, true] ++
        (Tape.content (run M t (startCfg M (fun _ : Fin 1 => orIn ds B))).work).dropLast
        ++ [false, false] :=
  orCNF_formula_emitted B ds (orCNF_core_emitted B ds hB hBP)

/-! ## Axiom footprints -/

#print axioms blocksIn_ne_nil
#print axioms sum_blocksSteps
#print axioms blocksSteps_le
#print axioms run_blocks_pre
#print axioms disjunctM_run_blocks
#print axioms disjunctM_run_blocks_gen
#print axioms disjunctM_run_blocks_gen_cfg
#print axioms orBlocks_out
#print axioms orBlocks_in
#print axioms orCNF_flatMap_encClause
#print axioms encCNF_orCNF
#print axioms orOut_eq_big_append
#print axioms orCNFShape_mem_orCNF
#print axioms bigHalf_run
#print axioms disjunctM_emits_guardPart
#print axioms disjunctM_guard_time_le
#print axioms catM_run
#print axioms catM_absorbing
#print axioms orCNF_core_emitted
#print axioms orCNF_formula_emitted
#print axioms orCNF_formula_of_bigPrefix

end PVNP
