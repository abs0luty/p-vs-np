/-
A list indexer for the Cook–Levin `orCNF` construction, at the machine level.

The outer `orCNF` emitter needs, for a fixed index `i`, the serialisation
`encCNF (ds[i])` of the `i`-th member of a list `ds : List CNF`.  This file
builds that selector as a single-tape `Machine 1`.

Input layout (chosen; stated explicitly)
----------------------------------------
The input is

    encNat i  ++  encList ds

with

    encNat n   :=  1^n 0                      (unary, `0`-terminated)
    encList ds :=  encNat ds.length ++ ds.flatMap encCNF

The index `i` is placed *first*, not last.  On a machine with one read-only
input tape and one work tape, an index at the end would force the machine to
scan to the end, store the index, and rewind: possible, but it makes the exact
run proof far heavier.  With the index in front the machine reads `i`
immediately, `encNat i` using the work tape as a unary down-counter, then skips
the `i` leading blocks and copies the `i`-th one — one forward pass, no
rewind.  The count prefix `encNat ds.length` in `encList` makes the list
self-delimiting (`decList` below recovers `ds` from `encList ds` alone).

What is proved
--------------
* `decList_encList : decList (encList ds) = some ds`.
* `indexM_run`: on `encNat i ++ encList ds`, with `ds[i]? = some C`, the
  machine halts in exactly `idxSteps (ds.take i) C` steps, and its work tape
  reads, blank cells included,
  `List.replicate (i+1) false ++ encCNF C ++ [false]`
  (leading blank cells are the spent unary counter, the final `false` is the
  blank cell under the head).
* `indexM_emitted`: stripping those blanks leaves exactly `encCNF C`.

No `sorry`, no new `axiom`, no `native_decide`.
-/
import PVNP.CNFDisjunct

namespace PVNP

open Tseitin

/-! ## The list serialisation -/

/-- The list serialisation: the length in unary, then the `encCNF` of each
member.  Self-delimiting: the count fixes how many blocks follow.  (Unary
`encNat n = 1^n 0` is `PVNP.encNat` from `MCSP`, reused here.) -/
def encList (ds : List CNF) : BinStr := encNat ds.length ++ ds.flatMap encCNF

/-- Parse one `encCNF` block off the front of a string. -/
def parseCNFBlock : BinStr → Option (CNF × BinStr)
  | true :: true :: r =>
      match parseClauses r with
      | some (Cs, r') => some (Cs, r')
      | none => none
  | _ => none

/-- Parse exactly `n` `encCNF` blocks. -/
def parseBlocks : Nat → BinStr → Option (List CNF × BinStr)
  | 0, r => some ([], r)
  | n + 1, r =>
      match parseCNFBlock r with
      | some (C, r') =>
          match parseBlocks n r' with
          | some (Cs, r'') => some (C :: Cs, r'')
          | none => none
      | none => none

/-- Decode an `encList`: read the unary count, then that many blocks. -/
def decList (bs : BinStr) : Option (List CNF) :=
  (parseBlocks (parseUnary bs).1 (parseUnary bs).2).map (fun p => p.1)

theorem encNat_cons (n : Nat) (rest : BinStr) :
    encNat n ++ rest = List.replicate n true ++ false :: rest := by
  simp [encNat, List.append_assoc]

theorem parseCNFBlock_encCNF (C : CNF) (rest : BinStr) :
    parseCNFBlock (encCNF C ++ rest) = some (C, rest) := by
  have h : encCNF C ++ rest
      = true :: true :: (C.flatMap encClause ++ ([false, false] ++ rest)) := by
    unfold encCNF
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [h]
  show (match parseClauses (C.flatMap encClause ++ ([false, false] ++ rest)) with
        | some (Cs, r') => some (Cs, r')
        | none => none) = some (C, rest)
  rw [parseClauses_encClauses]

/-- `parseBlocks` recovers a list from the concatenation of its blocks. -/
theorem parseBlocks_flatMap (ds : List CNF) (rest : BinStr) :
    parseBlocks ds.length (ds.flatMap encCNF ++ rest) = some (ds, rest) := by
  induction ds with
  | nil => simp [parseBlocks]
  | cons D ds ih =>
      rw [List.length_cons, List.flatMap_cons, List.append_assoc]
      simp only [parseBlocks, parseCNFBlock_encCNF, ih]

/-- **The list roundtrip.**  `decList` recovers `ds` from `encList ds`. -/
theorem decList_encList (ds : List CNF) : decList (encList ds) = some ds := by
  unfold decList encList
  have h : parseUnary (encNat ds.length ++ ds.flatMap encCNF)
      = (ds.length, ds.flatMap encCNF) := by
    rw [encNat_cons, parseUnary_replicate]
  rw [h]
  show Option.map (fun p => p.1) (parseBlocks ds.length (ds.flatMap encCNF)) = some ds
  have hb := parseBlocks_flatMap ds []
  simp only [List.append_nil] at hb
  rw [hb]
  rfl

/-! ## The machine

State chart of `indexM`.

```
  0  index reader: read `1` -> write a counter cell (work L), stay 0
                    read `0` -> go to 1 (list-count skipper)
  1  list-count skipper: read `1` -> stay 1;  read `0` -> go to 2
  2  boundary B: pop the counter (work R); go to 3
  3  dispatch: counter cell `true`  -> erase, skip a block (state 5)
              counter cell `false` -> copy the target block (state 14)
  4  halt
```

Skip one `encCNF` block (reads every bit once, work untouched):

```
  5  SK0  formula tag bit0 `1`     -> 6
  6  SK1  formula tag bit1 `1`     -> 7
  7  SKCL clause-list: read bit a  -> 8 (a=true) / 9 (a=false)
  8  SKCLT read bit b -> 10      (clause `10`)
  9  SKCLF read bit b -> 2       (formula end `00`)
 10  SKLL  literal-list: read bit a -> 11
 11  SKLLF read bit b -> 12 (b=true, literal) / 7 (b=false, clause end)
 12  SKLITPOS read polarity -> 13
 13  SKLITUN skip `1^v 0` -> 13 (true) / 10 (false)
```

Copy one `encCNF` block (writes every bit, work R):

```
 14  CP0  formula tag bit0 `1`  write -> 15
 15  CP1  formula tag bit1 `1`  write -> 16
 16  CPCL clause-list: read+write a -> 17 (a=true) / 18 (a=false)
 17  CPCLT read+write b -> 19    (clause `10`)
 18  CPCLF read+write b -> 4     (formula end `00`, halt)
 19  CPLL  literal-list: read+write a -> 20
 20  CPLLF read+write b -> 21 (true, literal) / 16 (false, clause end)
 21  CPLITPOS read+write polarity -> 22
 22  CPLITUN copy `1^v 0` -> 22 (true) / 19 (false)
```
-/

/-- `Fin 23` constructor with an explicit bound. -/
def ixSt (n : Nat) (h : n < 23) : Fin 23 := ⟨n, h⟩

@[simp] theorem ixSt_val (n : Nat) (h : n < 23) : (ixSt n h).val = n := rfl

/-- The list indexer. -/
@[reducible] def indexM : Machine 1 where
  Q := 23
  start := ixSt 0 (by decide)
  isHalt := fun q => decide (q.val = 4)
  accept := fun _ => true
  step := fun q σ w =>
    match q.val with
    | 0 => match σ 0 with
           | some true  => (ixSt 0 (by decide), true, Dir.L, fun _ => Dir.R)
           | some false => (ixSt 1 (by decide), false, Dir.N, fun _ => Dir.R)
           | none       => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 1 => match σ 0 with
           | some true  => (ixSt 1 (by decide), false, Dir.N, fun _ => Dir.R)
           | some false => (ixSt 2 (by decide), false, Dir.N, fun _ => Dir.R)
           | none       => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 2 => (ixSt 3 (by decide), false, Dir.R, fun _ => Dir.N)
    | 3 => match w with
           | true  => (ixSt 5 (by decide), false, Dir.N, fun _ => Dir.N)
           | false => (ixSt 14 (by decide), false, Dir.N, fun _ => Dir.N)
    | 4 => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 5 => match σ 0 with
           | some true  => (ixSt 6 (by decide), false, Dir.N, fun _ => Dir.R)
           | some false => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
           | none       => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 6 => match σ 0 with
           | some true  => (ixSt 7 (by decide), false, Dir.N, fun _ => Dir.R)
           | some false => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
           | none       => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 7 => match σ 0 with
           | some true  => (ixSt 8 (by decide), false, Dir.N, fun _ => Dir.R)
           | some false => (ixSt 9 (by decide), false, Dir.N, fun _ => Dir.R)
           | none       => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 8 => match σ 0 with
           | some true  => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
           | some false => (ixSt 10 (by decide), false, Dir.N, fun _ => Dir.R)
           | none       => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 9 => match σ 0 with
           | some true  => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
           | some false => (ixSt 2 (by decide), false, Dir.N, fun _ => Dir.R)
           | none       => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 10 => match σ 0 with
            | some true  => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
            | some false => (ixSt 11 (by decide), false, Dir.N, fun _ => Dir.R)
            | none       => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 11 => match σ 0 with
            | some true  => (ixSt 12 (by decide), false, Dir.N, fun _ => Dir.R)
            | some false => (ixSt 7 (by decide), false, Dir.N, fun _ => Dir.R)
            | none       => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 12 => match σ 0 with
            | some _ => (ixSt 13 (by decide), false, Dir.N, fun _ => Dir.R)
            | none   => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 13 => match σ 0 with
            | some true  => (ixSt 13 (by decide), false, Dir.N, fun _ => Dir.R)
            | some false => (ixSt 10 (by decide), false, Dir.N, fun _ => Dir.R)
            | none       => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 14 => match σ 0 with
            | some b => (ixSt 15 (by decide), b, Dir.R, fun _ => Dir.R)
            | none   => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 15 => match σ 0 with
            | some b => (ixSt 16 (by decide), b, Dir.R, fun _ => Dir.R)
            | none   => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 16 => match σ 0 with
            | some b => (match b with
                         | true  => (ixSt 17 (by decide), b, Dir.R, fun _ => Dir.R)
                         | false => (ixSt 18 (by decide), b, Dir.R, fun _ => Dir.R))
            | none   => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 17 => match σ 0 with
            | some b => (match b with
                         | true  => (ixSt 4 (by decide), b, Dir.R, fun _ => Dir.R)
                         | false => (ixSt 19 (by decide), b, Dir.R, fun _ => Dir.R))
            | none   => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 18 => match σ 0 with
            | some b => (ixSt 4 (by decide), b, Dir.R, fun _ => Dir.R)
            | none   => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 19 => match σ 0 with
            | some b => (ixSt 20 (by decide), b, Dir.R, fun _ => Dir.R)
            | none   => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 20 => match σ 0 with
            | some b => (match b with
                         | true  => (ixSt 21 (by decide), b, Dir.R, fun _ => Dir.R)
                         | false => (ixSt 16 (by decide), b, Dir.R, fun _ => Dir.R))
            | none   => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 21 => match σ 0 with
            | some b => (ixSt 22 (by decide), b, Dir.R, fun _ => Dir.R)
            | none   => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | 22 => match σ 0 with
            | some b => (match b with
                         | true  => (ixSt 22 (by decide), b, Dir.R, fun _ => Dir.R)
                         | false => (ixSt 19 (by decide), b, Dir.R, fun _ => Dir.R))
            | none   => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)
    | _ => (ixSt 4 (by decide), false, Dir.N, fun _ => Dir.N)

theorem indexM_absorbing : Absorbing indexM := by
  intro q σ w h
  have hq : q.val = 4 := of_decide_eq_true h
  have hqfin : q = ixSt 4 (by decide) := Fin.ext (by rw [hq]; rfl)
  subst hqfin
  show (indexM.step (ixSt 4 (by decide)) σ w).1 = ixSt 4 (by decide)
  rfl

/-! ## A compact configuration -/

/-- A configuration of `indexM` on one input tape, with a fixed input string,
head position, and a fully specified work tape. -/
def ixC (st : Fin indexM.Q) (x : BinStr) (p : Nat)
    (wl : List Bool) (wc : Bool) (wr : List Bool) : Config 1 indexM :=
  { state := st, inputs := fun _ => ⟨x, p⟩, work := ⟨wl, wc, wr⟩ }

theorem ix_run_zero (c : Config 1 indexM) : run indexM 0 c = c := rfl
theorem ix_run_one (c : Config 1 indexM) : run indexM 1 c = stepCfg indexM c := rfl

/-- Configurations differing only in the input-head position. -/
theorem ixC_pos_eq (st : Fin indexM.Q) (x : BinStr) (p p' : Nat)
    (wl : List Bool) (wc : Bool) (wr : List Bool) (h : p = p') :
    ixC st x p wl wc wr = ixC st x p' wl wc wr := by rw [h]

/-! ## Step lemmas for the index / count phases -/

/-- State 0 on `1`: write a counter cell into the right stack, advance input. -/
theorem step0_one (pre rest : BinStr) (wr : List Bool) :
    stepCfg indexM (ixC (ixSt 0 (by decide)) (pre ++ true :: rest) pre.length [] false wr)
      = ixC (ixSt 0 (by decide)) (pre ++ true :: rest) (pre.length + 1) [] false (true :: wr) := by
  have hr : InTape.read (⟨pre ++ true :: rest, pre.length⟩ : InTape) = some true :=
    intape_read_append_cons pre rest true
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveL,
    List.headD, List.tail_nil]

/-- State 0 on `0`: the index is finished, enter the count skipper. -/
theorem step0_zero (pre rest : BinStr) (wr : List Bool) :
    stepCfg indexM (ixC (ixSt 0 (by decide)) (pre ++ false :: rest) pre.length [] false wr)
      = ixC (ixSt 1 (by decide)) (pre ++ false :: rest) (pre.length + 1) [] false wr := by
  have hr : InTape.read (⟨pre ++ false :: rest, pre.length⟩ : InTape) = some false :=
    intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

/-- State 1 on `1`: keep skipping the unary list count. -/
theorem step1_one (pre rest : BinStr) (wl : List Bool) (wr : List Bool) :
    stepCfg indexM (ixC (ixSt 1 (by decide)) (pre ++ true :: rest) pre.length wl false wr)
      = ixC (ixSt 1 (by decide)) (pre ++ true :: rest) (pre.length + 1) wl false wr := by
  have hr : InTape.read (⟨pre ++ true :: rest, pre.length⟩ : InTape) = some true :=
    intape_read_append_cons pre rest true
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

/-- State 1 on `0`: the list count is finished, enter the boundary state. -/
theorem step1_zero (pre rest : BinStr) (wl : List Bool) (wr : List Bool) :
    stepCfg indexM (ixC (ixSt 1 (by decide)) (pre ++ false :: rest) pre.length wl false wr)
      = ixC (ixSt 2 (by decide)) (pre ++ false :: rest) (pre.length + 1) wl false wr := by
  have hr : InTape.read (⟨pre ++ false :: rest, pre.length⟩ : InTape) = some false :=
    intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

/-- Phase 0: read the unary index `1^i 0`, accumulating it (reversed) into the
right stack. -/
theorem phase0_aux (i : Nat) (pre rest : BinStr) (accR : List Bool) :
    run indexM (i + 1)
      (ixC (ixSt 0 (by decide)) (pre ++ encNat i ++ rest) pre.length [] false accR)
      = ixC (ixSt 1 (by decide)) (pre ++ encNat i ++ rest) (pre.length + (i + 1))
          [] false (List.replicate i true ++ accR) := by
  induction i generalizing pre accR with
  | zero =>
      rw [show (0 + 1 : Nat) = 1 from rfl, ix_run_one]
      rw [show pre ++ encNat 0 ++ rest = pre ++ false :: rest by
        simp [encNat, List.append_assoc]]
      rw [step0_zero]
      simp
  | succ i ih =>
      rw [show (i + 1 + 1 : Nat) = 1 + (i + 1) from by omega, run_add_steps]
      rw [show encNat (i + 1) = true :: encNat i by
        simp [encNat, List.replicate_succ, List.cons_append]]
      rw [show pre ++ (true :: encNat i) ++ rest
            = pre ++ true :: (encNat i ++ rest) by simp [List.append_assoc]]
      rw [ix_run_one, step0_one]
      rw [show pre.length + 1 = (pre ++ [true]).length by simp [List.length_append]]
      rw [show pre ++ true :: (encNat i ++ rest)
            = (pre ++ [true]) ++ encNat i ++ rest by simp [List.append_assoc]]
      rw [ih (pre ++ [true]) (true :: accR)]
      rw [show List.replicate i true ++ true :: accR
            = List.replicate (i + 1) true ++ accR by
        simp [replicate_true_cons, List.replicate_succ, List.append_assoc]]
      exact ixC_pos_eq _ _ _ _ _ _ _ (by simp [List.length_append] <;> omega)

/-- Count-skip phase: skip the unary list count `1^n 0`. -/
theorem cnt_aux (n : Nat) (pre rest : BinStr) (wl : List Bool) (wr : List Bool) :
    run indexM (n + 1)
      (ixC (ixSt 1 (by decide)) (pre ++ encNat n ++ rest) pre.length wl false wr)
      = ixC (ixSt 2 (by decide)) (pre ++ encNat n ++ rest) (pre.length + (n + 1))
          wl false wr := by
  induction n generalizing pre with
  | zero =>
      rw [show (0 + 1 : Nat) = 1 from rfl, ix_run_one]
      rw [show pre ++ encNat 0 ++ rest = pre ++ false :: rest by
        simp [encNat, List.append_assoc]]
      rw [step1_zero]
  | succ n ih =>
      rw [show (n + 1 + 1 : Nat) = 1 + (n + 1) from by omega, run_add_steps]
      rw [show encNat (n + 1) = true :: encNat n by
        simp [encNat, List.replicate_succ, List.cons_append]]
      rw [show pre ++ (true :: encNat n) ++ rest
            = pre ++ true :: (encNat n ++ rest) by simp [List.append_assoc]]
      rw [ix_run_one, step1_one]
      rw [show pre.length + 1 = (pre ++ [true]).length by simp [List.length_append]]
      rw [show pre ++ true :: (encNat n ++ rest)
            = (pre ++ [true]) ++ encNat n ++ rest by simp [List.append_assoc]]
      rw [ih (pre ++ [true])]
      exact ixC_pos_eq _ _ _ _ _ _ _ (by simp [List.length_append] <;> omega)

/-! ## Boundary / dispatch steps -/

/-- State 2: pop one unit of the unary down-counter (work head moves right,
pushing a blank into the left stack), revealing the next counter cell. -/
theorem step2 (x : BinStr) (p : Nat) (wl : List Bool) (wr : List Bool) :
    stepCfg indexM (ixC (ixSt 2 (by decide)) x p wl false wr)
      = ixC (ixSt 3 (by decide)) x p (false :: wl) (wr.headD false) (wr.tail) := by
  unfold ixC stepCfg indexM ixSt
  simp only [InTape.move, Tape.write, Tape.move, Tape.moveR, List.headD]

/-- State 3 with counter still positive: erase and begin skipping a block. -/
theorem step3_skip (x : BinStr) (p : Nat) (wl : List Bool) (wr : List Bool) :
    stepCfg indexM (ixC (ixSt 3 (by decide)) x p wl true wr)
      = ixC (ixSt 5 (by decide)) x p wl false wr := by
  unfold ixC stepCfg indexM ixSt
  simp only [InTape.move, Tape.write, Tape.move]

/-- State 3 with counter exhausted: the target block begins; copy it. -/
theorem step3_copy (x : BinStr) (p : Nat) (wl : List Bool) (wr : List Bool) :
    stepCfg indexM (ixC (ixSt 3 (by decide)) x p wl false wr)
      = ixC (ixSt 14 (by decide)) x p wl false wr := by
  unfold ixC stepCfg indexM ixSt
  simp only [InTape.move, Tape.write, Tape.move]

/-! ## Skip steps (read one bit, advance input, work untouched) -/

theorem sk5 (pre rest : BinStr) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 5 (by decide)) (pre ++ true :: rest) pre.length wl false wr)
      = ixC (ixSt 6 (by decide)) (pre ++ true :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest true
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

theorem sk6 (pre rest : BinStr) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 6 (by decide)) (pre ++ true :: rest) pre.length wl false wr)
      = ixC (ixSt 7 (by decide)) (pre ++ true :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest true
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

theorem sk7_true (pre rest : BinStr) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 7 (by decide)) (pre ++ true :: rest) pre.length wl false wr)
      = ixC (ixSt 8 (by decide)) (pre ++ true :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest true
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

theorem sk7_false (pre rest : BinStr) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 7 (by decide)) (pre ++ false :: rest) pre.length wl false wr)
      = ixC (ixSt 9 (by decide)) (pre ++ false :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

theorem sk8_false (pre rest : BinStr) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 8 (by decide)) (pre ++ false :: rest) pre.length wl false wr)
      = ixC (ixSt 10 (by decide)) (pre ++ false :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

theorem sk9_false (pre rest : BinStr) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 9 (by decide)) (pre ++ false :: rest) pre.length wl false wr)
      = ixC (ixSt 2 (by decide)) (pre ++ false :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

theorem sk10_false (pre rest : BinStr) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 10 (by decide)) (pre ++ false :: rest) pre.length wl false wr)
      = ixC (ixSt 11 (by decide)) (pre ++ false :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

theorem sk11_true (pre rest : BinStr) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 11 (by decide)) (pre ++ true :: rest) pre.length wl false wr)
      = ixC (ixSt 12 (by decide)) (pre ++ true :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest true
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

theorem sk11_false (pre rest : BinStr) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 11 (by decide)) (pre ++ false :: rest) pre.length wl false wr)
      = ixC (ixSt 7 (by decide)) (pre ++ false :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

theorem sk12 (pre rest : BinStr) (b : Bool) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 12 (by decide)) (pre ++ b :: rest) pre.length wl false wr)
      = ixC (ixSt 13 (by decide)) (pre ++ b :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest b
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

theorem sk13_true (pre rest : BinStr) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 13 (by decide)) (pre ++ true :: rest) pre.length wl false wr)
      = ixC (ixSt 13 (by decide)) (pre ++ true :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest true
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

theorem sk13_false (pre rest : BinStr) (wl wr : List Bool) :
    stepCfg indexM (ixC (ixSt 13 (by decide)) (pre ++ false :: rest) pre.length wl false wr)
      = ixC (ixSt 10 (by decide)) (pre ++ false :: rest) (pre.length + 1) wl false wr := by
  have hr := intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move]

/-! ## The skip subroutines -/

/-- Skip a unary run `1^v 0` from state 13, returning to state 10. -/
theorem unary13 (wl : List Bool) (pre rest : BinStr) (wr : List Bool) (v : Nat) :
    run indexM (v + 1)
      (ixC (ixSt 13 (by decide)) (pre ++ List.replicate v true ++ false :: rest) pre.length wl false wr)
      = ixC (ixSt 10 (by decide)) (pre ++ List.replicate v true ++ false :: rest)
          (pre.length + (v + 1)) wl false wr := by
  induction v generalizing pre with
  | zero =>
      simp only [List.replicate_zero, List.append_nil, List.nil_append]
      rw [show (0 + 1 : Nat) = 1 from rfl, ix_run_one, sk13_false]
  | succ v ih =>
      rw [show (v + 1 + 1 : Nat) = 1 + (v + 1) from by omega, run_add_steps]
      rw [show pre ++ List.replicate (v + 1) true ++ false :: rest
            = pre ++ true :: (List.replicate v true ++ false :: rest) by
        rw [List.replicate_succ]; simp [List.cons_append]]
      rw [ix_run_one, sk13_true]
      rw [show pre.length + 1 = (pre ++ [true]).length by simp [List.length_append]]
      rw [show pre ++ true :: (List.replicate v true ++ false :: rest)
            = (pre ++ [true]) ++ List.replicate v true ++ false :: rest by
        simp [List.append_assoc]]
      rw [ih (pre ++ [true])]
      exact ixC_pos_eq _ _ _ _ _ _ _ (by simp [List.length_append] <;> omega)

/-- Skip one literal `encLit l` from state 10. -/
theorem skipLit (l : Lit) (pre rest : BinStr) (wl wr : List Bool) :
    run indexM (litSteps l)
      (ixC (ixSt 10 (by decide)) (pre ++ encLit l ++ rest) pre.length wl false wr)
      = ixC (ixSt 10 (by decide)) (pre ++ encLit l ++ rest)
          (pre.length + (encLit l).length) wl false wr := by
  obtain ⟨v, p⟩ := l
  have hD : pre ++ encLit (⟨v, p⟩ : Lit) ++ rest
      = pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest) := by
    simp [encLit, List.append_assoc]
  have hsteps : litSteps (⟨v, p⟩ : Lit) = 3 + (v + 1) := by
    simp [litSteps]; omega
  rw [hD, hsteps, run_add_steps]
  have h3 : run indexM 3
      (ixC (ixSt 10 (by decide))
        (pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest)) pre.length wl false wr)
      = ixC (ixSt 13 (by decide))
          (pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest))
          (pre.length + 3) wl false wr := by
    rw [show (3 : Nat) = 1 + (1 + 1) from rfl, run_add_steps, run_add_steps]
    simp only [ix_run_one]
    rw [sk10_false pre (true :: p :: (List.replicate v true ++ false :: rest)) wl wr]
    rw [show pre.length + 1 = (pre ++ [false]).length by simp [List.length_append]]
    rw [show pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest)
          = (pre ++ [false]) ++ true :: (p :: (List.replicate v true ++ false :: rest)) by
      simp [List.append_assoc]]
    rw [sk11_true (pre ++ [false]) (p :: (List.replicate v true ++ false :: rest)) wl wr]
    rw [show (pre ++ [false]).length + 1 = (pre ++ [false, true]).length by
      simp [List.length_append]]
    rw [show (pre ++ [false]) ++ true :: (p :: (List.replicate v true ++ false :: rest))
          = (pre ++ [false, true]) ++ p :: (List.replicate v true ++ false :: rest) by
      simp [List.append_assoc]]
    rw [sk12 (pre ++ [false, true]) (List.replicate v true ++ false :: rest) p wl wr]
    rw [show (pre ++ [false, true]) ++ p :: (List.replicate v true ++ false :: rest)
          = pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest) by
      simp [List.append_assoc]]
    rw [show (pre ++ [false, true]).length + 1 = pre.length + 3 by
      simp [List.length_append] <;> omega]
  rw [h3]
  rw [show pre.length + 3 = (pre ++ [false, true, p]).length by
    simp [List.length_append] <;> omega]
  rw [show pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest)
        = (pre ++ [false, true, p]) ++ List.replicate v true ++ false :: rest by
    simp [List.append_assoc]]
  rw [unary13 wl (pre ++ [false, true, p]) rest wr v]
  rw [show (pre ++ [false, true, p]) ++ List.replicate v true ++ false :: rest
        = pre ++ encLit (⟨v, p⟩ : Lit) ++ rest by
    simp [encLit, List.append_assoc]]
  rw [show (pre ++ [false, true, p]).length + (v + 1) = pre.length + (encLit (⟨v, p⟩ : Lit)).length by
    simp [encLit, List.length_append]; omega]

/-- Skip a clause body `c.flatMap encLit ++ 00` from state 10, returning to
state 7 (clause-list level). -/
theorem skipLits (c : Clause) (rest pre : BinStr) (wl wr : List Bool) :
    run indexM (bodySteps c)
      (ixC (ixSt 10 (by decide))
        (pre ++ (c.flatMap encLit ++ [false, false]) ++ rest) pre.length wl false wr)
      = ixC (ixSt 7 (by decide))
          (pre ++ (c.flatMap encLit ++ [false, false]) ++ rest)
          (pre.length + (c.flatMap encLit ++ [false, false]).length) wl false wr := by
  induction c generalizing pre with
  | nil =>
      simp only [List.flatMap_nil, List.nil_append]
      rw [show bodySteps [] = 2 by simp [bodySteps]]
      rw [show (2 : Nat) = 1 + 1 from rfl, run_add_steps]
      simp only [ix_run_one]
      rw [show pre ++ [false, false] ++ rest = pre ++ false :: false :: rest by
        simp [List.append_assoc]]
      rw [sk10_false pre (false :: rest) wl wr]
      rw [show pre.length + 1 = (pre ++ [false]).length by simp [List.length_append]]
      rw [show pre ++ false :: false :: rest = (pre ++ [false]) ++ false :: rest by
        simp [List.append_assoc]]
      rw [sk11_false (pre ++ [false]) rest wl wr]
      rw [show (pre ++ [false]) ++ false :: rest = pre ++ [false, false] ++ rest by
        simp [List.append_assoc]]
      rw [show (pre ++ [false]).length + 1 = pre.length + [false, false].length by
        simp [List.length_append] <;> omega]
  | cons l ls ih =>
      rw [show bodySteps (l :: ls) = litSteps l + bodySteps ls from bodySteps_cons l ls]
      rw [show (l :: ls).flatMap encLit ++ [false, false]
            = encLit l ++ (ls.flatMap encLit ++ [false, false]) by
        rw [List.flatMap_cons]; simp [List.append_assoc]]
      rw [show pre ++ (encLit l ++ (ls.flatMap encLit ++ [false, false])) ++ rest
            = pre ++ encLit l ++ ((ls.flatMap encLit ++ [false, false]) ++ rest) by
        simp [List.append_assoc]]
      rw [run_add_steps]
      rw [skipLit l pre ((ls.flatMap encLit ++ [false, false]) ++ rest) wl wr]
      rw [show pre.length + (encLit l).length = (pre ++ encLit l).length by simp [List.length_append]]
      rw [show pre ++ encLit l ++ ((ls.flatMap encLit ++ [false, false]) ++ rest)
            = (pre ++ encLit l) ++ (ls.flatMap encLit ++ [false, false]) ++ rest by
        simp [List.append_assoc]]
      rw [ih (pre ++ encLit l)]
      exact ixC_pos_eq _ _ _ _ _ _ _ (by simp [List.length_append] <;> omega)

-- length bookkeeping
theorem encLit_length (l : Lit) : (encLit l).length = litSteps l := by
  obtain ⟨v, p⟩ := l; simp [encLit, litSteps]

theorem flatMap_encLit_len (c : Clause) :
    (c.flatMap encLit).length = (c.map litSteps).sum := by
  have h : (fun a => (encLit a).length) = litSteps := funext encLit_length
  rw [← h]
  induction c with
  | nil => simp
  | cons l ls ih =>
      rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

theorem flatMap_encClause_len (C : CNF) :
    (C.flatMap encClause).length = (C.map (fun c => 2 + bodySteps c)).sum := by
  induction C with
  | nil => simp
  | cons c Cs ih =>
      rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
      rw [show (encClause c).length = 2 + bodySteps c by
        simp only [encClause, bodySteps, List.length_append, List.length_cons,
          List.length_nil, flatMap_encLit_len] <;> omega]

theorem encCNF_length (C : CNF) :
    (encCNF C).length = (C.map (fun c => 2 + bodySteps c)).sum + 4 := by
  rw [encCNF, List.length_append]
  rw [show ([true, true] : BinStr).length = 2 by simp]
  rw [show (C.flatMap encClause ++ [false, false]).length
        = (C.flatMap encClause).length + 2 by simp]
  rw [flatMap_encClause_len]
  omega

/-- Skip one clause `encClause c` from state 7. -/
theorem skipClause (c : Clause) (rest pre : BinStr) (wl wr : List Bool) :
    run indexM (2 + bodySteps c)
      (ixC (ixSt 7 (by decide)) (pre ++ encClause c ++ rest) pre.length wl false wr)
      = ixC (ixSt 7 (by decide)) (pre ++ encClause c ++ rest)
          (pre.length + (encClause c).length) wl false wr := by
  have hE : encClause c = true :: false :: (c.flatMap encLit ++ [false, false]) := by
    simp [encClause, List.cons_append, List.append_assoc]
  have hlen : (encClause c).length = 2 + bodySteps c := by
    rw [hE, List.length_cons, List.length_cons]
    rw [show (c.flatMap encLit ++ [false, false]).length = bodySteps c by
      simp only [bodySteps, List.length_append, List.length_cons, List.length_nil,
        flatMap_encLit_len] <;> omega]
    omega
  rw [hE]
  rw [show (2 + bodySteps c) = 1 + (1 + bodySteps c) from by omega]
  rw [run_add_steps]
  simp only [ix_run_one]
  rw [show pre ++ true :: false :: (c.flatMap encLit ++ [false, false]) ++ rest
        = pre ++ true :: (false :: ((c.flatMap encLit ++ [false, false]) ++ rest)) by
    simp [List.append_assoc]]
  rw [sk7_true pre (false :: ((c.flatMap encLit ++ [false, false]) ++ rest)) wl wr]
  rw [run_add_steps]
  simp only [ix_run_one]
  rw [show pre.length + 1 = (pre ++ [true]).length by simp [List.length_append]]
  rw [show pre ++ true :: (false :: ((c.flatMap encLit ++ [false, false]) ++ rest))
        = (pre ++ [true]) ++ false :: ((c.flatMap encLit ++ [false, false]) ++ rest) by
    simp [List.append_assoc]]
  rw [sk8_false (pre ++ [true]) ((c.flatMap encLit ++ [false, false]) ++ rest) wl wr]
  rw [show (pre ++ [true]).length + 1 = (pre ++ [true, false]).length by simp [List.length_append]]
  rw [show (pre ++ [true]) ++ false :: ((c.flatMap encLit ++ [false, false]) ++ rest)
        = (pre ++ [true, false]) ++ (c.flatMap encLit ++ [false, false]) ++ rest by
    simp [List.append_assoc]]
  rw [skipLits c rest (pre ++ [true, false]) wl wr]
  rw [show (pre ++ [true, false]) ++ (c.flatMap encLit ++ [false, false]) ++ rest
        = pre ++ encClause c ++ rest by simp [encClause, List.append_assoc]]
  rw [show (pre ++ [true, false]).length + (c.flatMap encLit ++ [false, false]).length
        = pre.length + (encClause c).length by
    simp [encClause, List.length_append] <;> omega]
  rfl

/-- Skip an entire clause list from state 7, returning to the boundary state 2
after consuming the formula terminator `00`. -/
theorem skipClauses (C : CNF) (rest pre : BinStr) (wl wr : List Bool) :
    run indexM ((C.map (fun c => 2 + bodySteps c)).sum + 2)
      (ixC (ixSt 7 (by decide))
        (pre ++ (C.flatMap encClause ++ [false, false]) ++ rest) pre.length wl false wr)
      = ixC (ixSt 2 (by decide))
          (pre ++ (C.flatMap encClause ++ [false, false]) ++ rest)
          (pre.length + (C.flatMap encClause ++ [false, false]).length) wl false wr := by
  induction C generalizing pre with
  | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.map_nil, List.sum_nil]
      rw [show (0 + 2 : Nat) = 1 + 1 from rfl, run_add_steps]
      simp only [ix_run_one]
      rw [show pre ++ [false, false] ++ rest = pre ++ false :: false :: rest by
        simp [List.append_assoc]]
      rw [sk7_false pre (false :: rest) wl wr]
      rw [show pre.length + 1 = (pre ++ [false]).length by simp [List.length_append]]
      rw [show pre ++ false :: false :: rest = (pre ++ [false]) ++ false :: rest by
        simp [List.append_assoc]]
      rw [sk9_false (pre ++ [false]) rest wl wr]
      rw [show (pre ++ [false]) ++ false :: rest = pre ++ [false, false] ++ rest by
        simp [List.append_assoc]]
      rw [show (pre ++ [false]).length + 1 = pre.length + [false, false].length by
        simp [List.length_append] <;> omega]
  | cons c Cs ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons]
      rw [show ((2 + bodySteps c) + (Cs.map (fun c => 2 + bodySteps c)).sum + 2)
            = (2 + bodySteps c) + ((Cs.map (fun c => 2 + bodySteps c)).sum + 2) from by omega]
      rw [show pre ++ ((encClause c ++ Cs.flatMap encClause) ++ [false, false]) ++ rest
            = pre ++ encClause c ++ ((Cs.flatMap encClause ++ [false, false]) ++ rest) by
        simp [List.append_assoc]]
      rw [run_add_steps]
      rw [skipClause c ((Cs.flatMap encClause ++ [false, false]) ++ rest) pre wl wr]
      rw [show pre.length + (encClause c).length = (pre ++ encClause c).length by
        simp [List.length_append]]
      rw [show pre ++ encClause c ++ ((Cs.flatMap encClause ++ [false, false]) ++ rest)
            = (pre ++ encClause c) ++ (Cs.flatMap encClause ++ [false, false]) ++ rest by
        simp [List.append_assoc]]
      rw [ih (pre ++ encClause c)]
      exact ixC_pos_eq _ _ _ _ _ _ _ (by simp [List.length_append] <;> omega)

/-- Skip one whole `encCNF C` block from state 5, consuming exactly its bits. -/
theorem skipBlock (C : CNF) (rest pre : BinStr) (wl wr : List Bool) :
    run indexM (encCNF C).length
      (ixC (ixSt 5 (by decide)) (pre ++ encCNF C ++ rest) pre.length wl false wr)
      = ixC (ixSt 2 (by decide)) (pre ++ encCNF C ++ rest)
          (pre.length + (encCNF C).length) wl false wr := by
  have hE : encCNF C = true :: true :: (C.flatMap encClause ++ [false, false]) := by
    simp [encCNF, List.cons_append, List.append_assoc]
  rw [show (encCNF C).length = 1 + (1 + ((C.map (fun c => 2 + bodySteps c)).sum + 2)) by
    rw [encCNF_length]; omega]
  rw [hE]
  rw [show pre ++ true :: true :: (C.flatMap encClause ++ [false, false]) ++ rest
        = pre ++ true :: (true :: ((C.flatMap encClause ++ [false, false]) ++ rest)) by
    simp [List.append_assoc]]
  rw [run_add_steps]
  simp only [ix_run_one]
  rw [sk5 pre (true :: ((C.flatMap encClause ++ [false, false]) ++ rest)) wl wr]
  rw [run_add_steps]
  simp only [ix_run_one]
  rw [show pre.length + 1 = (pre ++ [true]).length by simp [List.length_append]]
  rw [show pre ++ true :: (true :: ((C.flatMap encClause ++ [false, false]) ++ rest))
        = (pre ++ [true]) ++ true :: ((C.flatMap encClause ++ [false, false]) ++ rest) by
    simp [List.append_assoc]]
  rw [sk6 (pre ++ [true]) ((C.flatMap encClause ++ [false, false]) ++ rest) wl wr]
  rw [show (pre ++ [true]).length + 1 = (pre ++ [true, true]).length by simp [List.length_append]]
  rw [show (pre ++ [true]) ++ true :: ((C.flatMap encClause ++ [false, false]) ++ rest)
        = (pre ++ [true, true]) ++ (C.flatMap encClause ++ [false, false]) ++ rest by
    simp [List.append_assoc]]
  rw [skipClauses C rest (pre ++ [true, true]) wl wr]
  rw [show (1 + (1 + ((C.map (fun c => 2 + bodySteps c)).sum + 2)))
        = (encCNF C).length by
    rw [encCNF_length]; omega]
  rw [show (pre ++ [true, true]) ++ (C.flatMap encClause ++ [false, false]) ++ rest
        = pre ++ encCNF C ++ rest by simp [encCNF, List.append_assoc]]
  rw [show (pre ++ [true, true]).length + (C.flatMap encClause ++ [false, false]).length
        = pre.length + (encCNF C).length by
    simp [encCNF, List.length_append] <;> omega]


/-! ## Copy steps (read the bit, write it, advance input and work) -/

theorem cp14 (pre rest : BinStr) (b : Bool) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 14 (by decide)) (pre ++ b :: rest) pre.length wl false [])
      = ixC (ixSt 15 (by decide)) (pre ++ b :: rest) (pre.length + 1) (b :: wl) false [] := by
  have hr := intape_read_append_cons pre rest b
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

theorem cp15 (pre rest : BinStr) (b : Bool) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 15 (by decide)) (pre ++ b :: rest) pre.length wl false [])
      = ixC (ixSt 16 (by decide)) (pre ++ b :: rest) (pre.length + 1) (b :: wl) false [] := by
  have hr := intape_read_append_cons pre rest b
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

theorem cp16_true (pre rest : BinStr) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 16 (by decide)) (pre ++ true :: rest) pre.length wl false [])
      = ixC (ixSt 17 (by decide)) (pre ++ true :: rest) (pre.length + 1) (true :: wl) false [] := by
  have hr := intape_read_append_cons pre rest true
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

theorem cp16_false (pre rest : BinStr) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 16 (by decide)) (pre ++ false :: rest) pre.length wl false [])
      = ixC (ixSt 18 (by decide)) (pre ++ false :: rest) (pre.length + 1) (false :: wl) false [] := by
  have hr := intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

theorem cp17_false (pre rest : BinStr) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 17 (by decide)) (pre ++ false :: rest) pre.length wl false [])
      = ixC (ixSt 19 (by decide)) (pre ++ false :: rest) (pre.length + 1) (false :: wl) false [] := by
  have hr := intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

theorem cp18 (pre rest : BinStr) (b : Bool) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 18 (by decide)) (pre ++ b :: rest) pre.length wl false [])
      = ixC (ixSt 4 (by decide)) (pre ++ b :: rest) (pre.length + 1) (b :: wl) false [] := by
  have hr := intape_read_append_cons pre rest b
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

theorem cp19 (pre rest : BinStr) (b : Bool) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 19 (by decide)) (pre ++ b :: rest) pre.length wl false [])
      = ixC (ixSt 20 (by decide)) (pre ++ b :: rest) (pre.length + 1) (b :: wl) false [] := by
  have hr := intape_read_append_cons pre rest b
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

theorem cp20_true (pre rest : BinStr) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 20 (by decide)) (pre ++ true :: rest) pre.length wl false [])
      = ixC (ixSt 21 (by decide)) (pre ++ true :: rest) (pre.length + 1) (true :: wl) false [] := by
  have hr := intape_read_append_cons pre rest true
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

theorem cp20_false (pre rest : BinStr) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 20 (by decide)) (pre ++ false :: rest) pre.length wl false [])
      = ixC (ixSt 16 (by decide)) (pre ++ false :: rest) (pre.length + 1) (false :: wl) false [] := by
  have hr := intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

theorem cp21 (pre rest : BinStr) (b : Bool) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 21 (by decide)) (pre ++ b :: rest) pre.length wl false [])
      = ixC (ixSt 22 (by decide)) (pre ++ b :: rest) (pre.length + 1) (b :: wl) false [] := by
  have hr := intape_read_append_cons pre rest b
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

theorem cp22_true (pre rest : BinStr) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 22 (by decide)) (pre ++ true :: rest) pre.length wl false [])
      = ixC (ixSt 22 (by decide)) (pre ++ true :: rest) (pre.length + 1) (true :: wl) false [] := by
  have hr := intape_read_append_cons pre rest true
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

theorem cp22_false (pre rest : BinStr) (wl : List Bool) :
    stepCfg indexM (ixC (ixSt 22 (by decide)) (pre ++ false :: rest) pre.length wl false [])
      = ixC (ixSt 19 (by decide)) (pre ++ false :: rest) (pre.length + 1) (false :: wl) false [] := by
  have hr := intape_read_append_cons pre rest false
  unfold ixC stepCfg indexM ixSt
  simp only [hr, InTape.move, InTape.moveR, Tape.write, Tape.move, Tape.moveR,
    List.headD, List.tail_nil]

/-! ## The copy subroutines -/

theorem rev_unary (v : Nat) :
    (List.replicate v true ++ [false]).reverse = false :: List.replicate v true := by
  rw [List.reverse_append]; simp

/-- Copy a unary run `1^v 0` from state 22, returning to state 19. -/
theorem unary22 (wl : List Bool) (pre rest : BinStr) (v : Nat) :
    run indexM (v + 1)
      (ixC (ixSt 22 (by decide)) (pre ++ List.replicate v true ++ false :: rest) pre.length wl false [])
      = ixC (ixSt 19 (by decide)) (pre ++ List.replicate v true ++ false :: rest)
          (pre.length + (v + 1)) ((List.replicate v true ++ [false]).reverse ++ wl) false [] := by
  induction v generalizing pre wl with
  | zero =>
      simp only [List.replicate_zero, List.append_nil, List.nil_append]
      rw [show (0 + 1 : Nat) = 1 from rfl, ix_run_one, cp22_false]
      simp
  | succ v ih =>
      rw [show (v + 1 + 1 : Nat) = 1 + (v + 1) from by omega, run_add_steps]
      rw [show pre ++ List.replicate (v + 1) true ++ false :: rest
            = pre ++ true :: (List.replicate v true ++ false :: rest) by
        rw [List.replicate_succ]; simp [List.cons_append]]
      rw [ix_run_one, cp22_true]
      rw [show pre.length + 1 = (pre ++ [true]).length by simp [List.length_append]]
      rw [show pre ++ true :: (List.replicate v true ++ false :: rest)
            = (pre ++ [true]) ++ List.replicate v true ++ false :: rest by
        simp [List.append_assoc]]
      rw [ih (true :: wl) (pre ++ [true])]
      rw [show (List.replicate v true ++ [false]).reverse ++ (true :: wl)
            = (List.replicate (v + 1) true ++ [false]).reverse ++ wl by
        rw [rev_unary, rev_unary, List.replicate_succ]
        simp [List.append_assoc, replicate_true_cons, List.cons_append]]
      exact ixC_pos_eq _ _ _ _ _ _ _ (by simp [List.length_append] <;> omega)

/-- Copy one literal `encLit l` from state 19. -/
theorem copyLit (l : Lit) (pre rest : BinStr) (wl : List Bool) :
    run indexM (litSteps l)
      (ixC (ixSt 19 (by decide)) (pre ++ encLit l ++ rest) pre.length wl false [])
      = ixC (ixSt 19 (by decide)) (pre ++ encLit l ++ rest)
          (pre.length + (encLit l).length) ((encLit l).reverse ++ wl) false [] := by
  obtain ⟨v, p⟩ := l
  have hD : pre ++ encLit (⟨v, p⟩ : Lit) ++ rest
      = pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest) := by
    simp [encLit, List.append_assoc]
  have hsteps : litSteps (⟨v, p⟩ : Lit) = 3 + (v + 1) := by
    simp [litSteps]; omega
  rw [hD, hsteps, run_add_steps]
  have h3 : run indexM 3
      (ixC (ixSt 19 (by decide))
        (pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest)) pre.length wl false [])
      = ixC (ixSt 22 (by decide))
          (pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest))
          (pre.length + 3) (p :: true :: false :: wl) false [] := by
    rw [show (3 : Nat) = 1 + (1 + 1) from rfl, run_add_steps, run_add_steps]
    simp only [ix_run_one]
    rw [cp19 pre (true :: p :: (List.replicate v true ++ false :: rest)) false wl]
    rw [show pre.length + 1 = (pre ++ [false]).length by simp [List.length_append]]
    rw [show pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest)
          = (pre ++ [false]) ++ true :: (p :: (List.replicate v true ++ false :: rest)) by
      simp [List.append_assoc]]
    rw [cp20_true (pre ++ [false]) (p :: (List.replicate v true ++ false :: rest))
      (false :: wl)]
    rw [show (pre ++ [false]).length + 1 = (pre ++ [false, true]).length by
      simp [List.length_append]]
    rw [show (pre ++ [false]) ++ true :: (p :: (List.replicate v true ++ false :: rest))
          = (pre ++ [false, true]) ++ p :: (List.replicate v true ++ false :: rest) by
      simp [List.append_assoc]]
    rw [cp21 (pre ++ [false, true]) (List.replicate v true ++ false :: rest) p
      (true :: false :: wl)]
    rw [show (pre ++ [false, true]) ++ p :: (List.replicate v true ++ false :: rest)
          = pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest) by
      simp [List.append_assoc]]
    rw [show (pre ++ [false, true]).length + 1 = pre.length + 3 by
      simp [List.length_append] <;> omega]
  rw [h3]
  rw [show pre.length + 3 = (pre ++ [false, true, p]).length by
    simp [List.length_append] <;> omega]
  rw [show pre ++ false :: true :: p :: (List.replicate v true ++ false :: rest)
        = (pre ++ [false, true, p]) ++ List.replicate v true ++ false :: rest by
    simp [List.append_assoc]]
  rw [unary22 (p :: true :: false :: wl) (pre ++ [false, true, p]) rest v]
  rw [show (pre ++ [false, true, p]) ++ List.replicate v true ++ false :: rest
        = pre ++ encLit (⟨v, p⟩ : Lit) ++ rest by
    simp [encLit, List.append_assoc]]
  rw [show (List.replicate v true ++ [false]).reverse ++ (p :: true :: false :: wl)
        = (encLit (⟨v, p⟩ : Lit)).reverse ++ wl by
    rw [rev_unary, encLit_reverse]; simp [List.append_assoc]]
  rw [show (pre ++ [false, true, p]).length + (v + 1) = pre.length + (encLit (⟨v, p⟩ : Lit)).length by
    simp [encLit, List.length_append] <;> omega]

/-- Copy a clause body from state 19, returning to state 16. -/
theorem copyLits (c : Clause) (rest pre : BinStr) (wl : List Bool) :
    run indexM (bodySteps c)
      (ixC (ixSt 19 (by decide))
        (pre ++ (c.flatMap encLit ++ [false, false]) ++ rest) pre.length wl false [])
      = ixC (ixSt 16 (by decide))
          (pre ++ (c.flatMap encLit ++ [false, false]) ++ rest)
          (pre.length + (c.flatMap encLit ++ [false, false]).length)
          ((c.flatMap encLit ++ [false, false]).reverse ++ wl) false [] := by
  induction c generalizing pre wl with
  | nil =>
      simp only [List.flatMap_nil, List.nil_append]
      rw [show bodySteps [] = 2 by simp [bodySteps]]
      rw [show (2 : Nat) = 1 + 1 from rfl, run_add_steps]
      simp only [ix_run_one]
      rw [show pre ++ [false, false] ++ rest = pre ++ false :: false :: rest by
        simp [List.append_assoc]]
      rw [cp19 pre (false :: rest) false wl]
      rw [show pre.length + 1 = (pre ++ [false]).length by simp [List.length_append]]
      rw [show pre ++ false :: false :: rest = (pre ++ [false]) ++ false :: rest by
        simp [List.append_assoc]]
      rw [cp20_false (pre ++ [false]) rest (false :: wl)]
      rw [show (pre ++ [false]) ++ false :: rest = pre ++ [false, false] ++ rest by
        simp [List.append_assoc]]
      rw [show ([false, false] : BinStr).reverse = [false, false] by simp]
      rw [show (pre ++ [false]).length + 1 = pre.length + [false, false].length by
        simp [List.length_append] <;> omega]
      rfl
  | cons l ls ih =>
      rw [show bodySteps (l :: ls) = litSteps l + bodySteps ls from bodySteps_cons l ls]
      rw [show (l :: ls).flatMap encLit ++ [false, false]
            = encLit l ++ (ls.flatMap encLit ++ [false, false]) by
        rw [List.flatMap_cons]; simp [List.append_assoc]]
      rw [show pre ++ (encLit l ++ (ls.flatMap encLit ++ [false, false])) ++ rest
            = pre ++ encLit l ++ ((ls.flatMap encLit ++ [false, false]) ++ rest) by
        simp [List.append_assoc]]
      rw [run_add_steps]
      rw [copyLit l pre ((ls.flatMap encLit ++ [false, false]) ++ rest) wl]
      rw [show pre.length + (encLit l).length = (pre ++ encLit l).length by simp [List.length_append]]
      rw [show pre ++ encLit l ++ ((ls.flatMap encLit ++ [false, false]) ++ rest)
            = (pre ++ encLit l) ++ (ls.flatMap encLit ++ [false, false]) ++ rest by
        simp [List.append_assoc]]
      rw [ih (pre ++ encLit l) ((encLit l).reverse ++ wl)]
      rw [show (ls.flatMap encLit ++ [false, false]).reverse ++ ((encLit l).reverse ++ wl)
            = (encLit l ++ (ls.flatMap encLit ++ [false, false])).reverse ++ wl by
        rw [List.reverse_append]; simp [List.append_assoc]]
      rw [show (pre ++ encLit l).length + (ls.flatMap encLit ++ [false, false]).length
            = pre.length + (encLit l ++ (ls.flatMap encLit ++ [false, false])).length by
        simp [List.length_append] <;> omega]

/-- Copy one clause `encClause c` from state 16. -/
theorem copyClause (c : Clause) (rest pre : BinStr) (wl : List Bool) :
    run indexM (2 + bodySteps c)
      (ixC (ixSt 16 (by decide)) (pre ++ encClause c ++ rest) pre.length wl false [])
      = ixC (ixSt 16 (by decide)) (pre ++ encClause c ++ rest)
          (pre.length + (encClause c).length) ((encClause c).reverse ++ wl) false [] := by
  have hE : encClause c = true :: false :: (c.flatMap encLit ++ [false, false]) := by
    simp [encClause, List.cons_append, List.append_assoc]
  rw [hE]
  rw [show (2 + bodySteps c) = 1 + (1 + bodySteps c) from by omega]
  rw [run_add_steps]
  simp only [ix_run_one]
  rw [show pre ++ true :: false :: (c.flatMap encLit ++ [false, false]) ++ rest
        = pre ++ true :: (false :: ((c.flatMap encLit ++ [false, false]) ++ rest)) by
    simp [List.append_assoc]]
  rw [cp16_true pre (false :: ((c.flatMap encLit ++ [false, false]) ++ rest)) wl]
  rw [run_add_steps]
  simp only [ix_run_one]
  rw [show pre.length + 1 = (pre ++ [true]).length by simp [List.length_append]]
  rw [show pre ++ true :: (false :: ((c.flatMap encLit ++ [false, false]) ++ rest))
        = (pre ++ [true]) ++ false :: ((c.flatMap encLit ++ [false, false]) ++ rest) by
    simp [List.append_assoc]]
  rw [cp17_false (pre ++ [true]) ((c.flatMap encLit ++ [false, false]) ++ rest) (true :: wl)]
  rw [show (pre ++ [true]).length + 1 = (pre ++ [true, false]).length by simp [List.length_append]]
  rw [show (pre ++ [true]) ++ false :: ((c.flatMap encLit ++ [false, false]) ++ rest)
        = (pre ++ [true, false]) ++ (c.flatMap encLit ++ [false, false]) ++ rest by
    simp [List.append_assoc]]
  rw [copyLits c rest (pre ++ [true, false]) (false :: true :: wl)]
  rw [show (pre ++ [true, false]) ++ (c.flatMap encLit ++ [false, false]) ++ rest
        = pre ++ encClause c ++ rest by simp [encClause, List.append_assoc]]
  rw [show (c.flatMap encLit ++ [false, false]).reverse ++ (false :: true :: wl)
        = (encClause c).reverse ++ wl by
    rw [hE]; simp [List.reverse_cons, List.reverse_append, List.append_assoc]]
  rw [show (pre ++ [true, false]).length + (c.flatMap encLit ++ [false, false]).length
        = pre.length + (encClause c).length by
    simp [encClause, List.length_append] <;> omega]
  rw [← hE]

/-- Copy an entire clause list from state 16, halting after the formula
terminator `00`. -/
theorem copyClauses (C : CNF) (rest pre : BinStr) (wl : List Bool) :
    run indexM ((C.map (fun c => 2 + bodySteps c)).sum + 2)
      (ixC (ixSt 16 (by decide))
        (pre ++ (C.flatMap encClause ++ [false, false]) ++ rest) pre.length wl false [])
      = ixC (ixSt 4 (by decide))
          (pre ++ (C.flatMap encClause ++ [false, false]) ++ rest)
          (pre.length + (C.flatMap encClause ++ [false, false]).length)
          ((C.flatMap encClause ++ [false, false]).reverse ++ wl) false [] := by
  induction C generalizing pre wl with
  | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.map_nil, List.sum_nil]
      rw [show (0 + 2 : Nat) = 1 + 1 from rfl, run_add_steps]
      simp only [ix_run_one]
      rw [show pre ++ [false, false] ++ rest = pre ++ false :: false :: rest by
        simp [List.append_assoc]]
      rw [cp16_false pre (false :: rest) wl]
      rw [show pre.length + 1 = (pre ++ [false]).length by simp [List.length_append]]
      rw [show pre ++ false :: false :: rest = (pre ++ [false]) ++ false :: rest by
        simp [List.append_assoc]]
      rw [cp18 (pre ++ [false]) rest false (false :: wl)]
      rw [show (pre ++ [false]) ++ false :: rest = pre ++ [false, false] ++ rest by
        simp [List.append_assoc]]
      rw [show ([false, false] : BinStr).reverse = [false, false] by simp]
      rw [show (pre ++ [false]).length + 1 = pre.length + [false, false].length by
        simp [List.length_append] <;> omega]
      rfl
  | cons c Cs ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons]
      rw [show ((2 + bodySteps c) + (Cs.map (fun c => 2 + bodySteps c)).sum + 2)
            = (2 + bodySteps c) + ((Cs.map (fun c => 2 + bodySteps c)).sum + 2) from by omega]
      rw [show pre ++ ((encClause c ++ Cs.flatMap encClause) ++ [false, false]) ++ rest
            = pre ++ encClause c ++ ((Cs.flatMap encClause ++ [false, false]) ++ rest) by
        simp [List.append_assoc]]
      rw [run_add_steps]
      rw [copyClause c ((Cs.flatMap encClause ++ [false, false]) ++ rest) pre wl]
      rw [show pre.length + (encClause c).length = (pre ++ encClause c).length by
        simp [List.length_append]]
      rw [show pre ++ encClause c ++ ((Cs.flatMap encClause ++ [false, false]) ++ rest)
            = (pre ++ encClause c) ++ (Cs.flatMap encClause ++ [false, false]) ++ rest by
        simp [List.append_assoc]]
      rw [ih (pre ++ encClause c) ((encClause c).reverse ++ wl)]
      rw [show (Cs.flatMap encClause ++ [false, false]).reverse ++ ((encClause c).reverse ++ wl)
            = (encClause c ++ (Cs.flatMap encClause ++ [false, false])).reverse ++ wl by
        rw [List.reverse_append]; simp [List.append_assoc]]
      rw [show (pre ++ encClause c).length + (Cs.flatMap encClause ++ [false, false]).length
            = pre.length + (encClause c ++ (Cs.flatMap encClause ++ [false, false])).length by
        simp [List.length_append] <;> omega]
      simp only [List.append_assoc]

/-- Copy one whole `encCNF C` block from state 14, halting. -/
theorem copyBlock (C : CNF) (rest pre : BinStr) (wl : List Bool) :
    run indexM (encCNF C).length
      (ixC (ixSt 14 (by decide)) (pre ++ encCNF C ++ rest) pre.length wl false [])
      = ixC (ixSt 4 (by decide)) (pre ++ encCNF C ++ rest)
          (pre.length + (encCNF C).length) ((encCNF C).reverse ++ wl) false [] := by
  have hE : encCNF C = true :: true :: (C.flatMap encClause ++ [false, false]) := by
    simp [encCNF, List.cons_append, List.append_assoc]
  rw [show (encCNF C).length = 1 + (1 + ((C.map (fun c => 2 + bodySteps c)).sum + 2)) by
    rw [encCNF_length]; omega]
  rw [hE]
  rw [show pre ++ true :: true :: (C.flatMap encClause ++ [false, false]) ++ rest
        = pre ++ true :: (true :: ((C.flatMap encClause ++ [false, false]) ++ rest)) by
    simp [List.append_assoc]]
  rw [run_add_steps]
  simp only [ix_run_one]
  rw [cp14 pre (true :: ((C.flatMap encClause ++ [false, false]) ++ rest)) true wl]
  rw [run_add_steps]
  simp only [ix_run_one]
  rw [show pre.length + 1 = (pre ++ [true]).length by simp [List.length_append]]
  rw [show pre ++ true :: (true :: ((C.flatMap encClause ++ [false, false]) ++ rest))
        = (pre ++ [true]) ++ true :: ((C.flatMap encClause ++ [false, false]) ++ rest) by
    simp [List.append_assoc]]
  rw [cp15 (pre ++ [true]) ((C.flatMap encClause ++ [false, false]) ++ rest) true (true :: wl)]
  rw [show (pre ++ [true]).length + 1 = (pre ++ [true, true]).length by simp [List.length_append]]
  rw [show (pre ++ [true]) ++ true :: ((C.flatMap encClause ++ [false, false]) ++ rest)
        = (pre ++ [true, true]) ++ (C.flatMap encClause ++ [false, false]) ++ rest by
    simp [List.append_assoc]]
  rw [copyClauses C rest (pre ++ [true, true]) (true :: true :: wl)]
  rw [show (1 + (1 + ((C.map (fun c => 2 + bodySteps c)).sum + 2)))
        = (encCNF C).length by
    rw [encCNF_length]; omega]
  rw [show (pre ++ [true, true]) ++ (C.flatMap encClause ++ [false, false]) ++ rest
        = pre ++ encCNF C ++ rest by simp [encCNF, List.append_assoc]]
  rw [show (C.flatMap encClause ++ [false, false]).reverse ++ (true :: true :: wl)
        = (encCNF C).reverse ++ wl by
    rw [hE]; simp [List.reverse_cons, List.reverse_append, List.append_assoc]]
  rw [show (pre ++ [true, true]).length + (C.flatMap encClause ++ [false, false]).length
        = pre.length + (encCNF C).length by
    simp [encCNF, List.length_append] <;> omega]
  rw [← hE]


/-! ## The skip loop and the main run -/

/-- Cost of skipping a list of blocks (two boundary/dispatch steps plus the
block itself). -/
def skipCost (bl : List CNF) : Nat := (bl.map (fun D => (encCNF D).length + 2)).sum

theorem skipCost_cons (D : CNF) (bl : List CNF) :
    skipCost (D :: bl) = (encCNF D).length + 2 + skipCost bl := by
  simp only [skipCost, List.map_cons, List.sum_cons] <;> omega

/-- Appending a `false` before the tail, in unary-run form. -/
theorem rep_false_cons (k : Nat) (wl : List Bool) :
    List.replicate k false ++ (false :: wl) = List.replicate (k + 1) false ++ wl := by
  induction k generalizing wl with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ]
      simp only [List.cons_append]
      rw [ih]
      simp [List.replicate_succ, List.cons_append]

/-- The boundary loop: at state 2 with `bl.length` counter cells left, skip the
`bl` blocks and copy `C`, prepending the result to the work-left stack `wl`. -/
theorem indexM_loop (bl : List CNF) (C : CNF) (rest pre : BinStr) (wl : List Bool) :
    run indexM (skipCost bl + 2 + (encCNF C).length)
      (ixC (ixSt 2 (by decide)) (pre ++ bl.flatMap encCNF ++ encCNF C ++ rest) pre.length
        wl false (List.replicate bl.length true))
      = ixC (ixSt 4 (by decide)) (pre ++ bl.flatMap encCNF ++ encCNF C ++ rest)
          ((pre ++ bl.flatMap encCNF).length + (encCNF C).length)
          ((encCNF C).reverse ++ List.replicate (bl.length + 1) false ++ wl) false [] := by
  induction bl generalizing pre wl with
  | nil =>
      simp only [List.flatMap_nil, List.nil_append, skipCost, List.map_nil, List.sum_nil,
        List.length_nil, List.replicate_zero, Nat.zero_add]
      rw [show (0 + 2 + (encCNF C).length) = 1 + (1 + (encCNF C).length) from by omega]
      rw [run_add_steps]
      simp only [ix_run_one]
      rw [step2]
      rw [show ([] : BinStr).headD false = false from rfl, show ([] : BinStr).tail = [] from rfl]
      rw [run_add_steps]
      simp only [ix_run_one]
      rw [step3_copy]
      rw [show pre ++ [] ++ encCNF C ++ rest = pre ++ encCNF C ++ rest by simp]
      rw [copyBlock C rest pre (false :: wl)]
      rw [show (encCNF C).reverse ++ (false :: wl)
            = ((encCNF C).reverse ++ List.replicate 1 false) ++ wl by
        simp [List.append_assoc]]
      rw [show pre.length + (encCNF C).length = (pre ++ []).length + (encCNF C).length by simp]
  | cons D bl ih =>
      rw [skipCost_cons]
      rw [show (encCNF D).length + 2 + skipCost bl + 2 + (encCNF C).length
            = 1 + (1 + ((encCNF D).length + (skipCost bl + 2 + (encCNF C).length))) from by omega]
      rw [List.flatMap_cons, List.length_cons]
      rw [show List.replicate (bl.length + 1) true
            = true :: List.replicate bl.length true by rw [List.replicate_succ]]
      rw [run_add_steps]
      simp only [ix_run_one]
      rw [step2]
      rw [show (true :: List.replicate bl.length true).headD false = true from rfl,
          show (true :: List.replicate bl.length true).tail = List.replicate bl.length true from rfl]
      rw [run_add_steps]
      simp only [ix_run_one]
      rw [step3_skip]
      rw [show pre ++ (encCNF D ++ bl.flatMap encCNF) ++ encCNF C ++ rest
            = pre ++ encCNF D ++ (bl.flatMap encCNF ++ encCNF C ++ rest) by
        simp [List.append_assoc]]
      rw [run_add_steps]
      rw [skipBlock D (bl.flatMap encCNF ++ encCNF C ++ rest) pre
        (false :: wl) (List.replicate bl.length true)]
      rw [show pre.length + (encCNF D).length = (pre ++ encCNF D).length by simp [List.length_append]]
      rw [show pre ++ encCNF D ++ (bl.flatMap encCNF ++ encCNF C ++ rest)
            = (pre ++ encCNF D) ++ bl.flatMap encCNF ++ encCNF C ++ rest by
        simp [List.append_assoc]]
      rw [ih (pre ++ encCNF D) (false :: wl)]
      rw [show ((encCNF C).reverse ++ List.replicate (bl.length + 1) false) ++ (false :: wl)
            = ((encCNF C).reverse ++ List.replicate (bl.length + 1 + 1) false) ++ wl by
        rw [List.append_assoc, rep_false_cons (bl.length + 1) wl, ← List.append_assoc]]
      exact ixC_pos_eq _ _ _ _ _ _ _ (by simp [List.length_append, List.append_assoc] <;> omega)


/-- Total step count of the indexer on the list `bl ++ C :: rest`. -/
def idxSteps (bl : List CNF) (C : CNF) (rest : List CNF) : Nat :=
  (bl.length + 1) + ((bl ++ C :: rest).length + 1) + skipCost bl + 2 + (encCNF C).length

theorem flatMap_encCNF_append (l₁ l₂ : List CNF) :
    (l₁ ++ l₂).flatMap encCNF = l₁.flatMap encCNF ++ l₂.flatMap encCNF := by
  induction l₁ with
  | nil => simp
  | cons D l ih => simp [List.flatMap_cons, ih, List.append_assoc]

/-- **The exact run of the indexer.**  On input `encNat |bl| ++ encList (bl ++ C :: rest)`
the machine halts in exactly `idxSteps bl C rest` steps, leaving
`false^{|bl|+1} ++ encCNF C ++ [false]` on the work tape (the leading blank cells
are the spent unary index, the final `false` is the cell under the head). -/
theorem indexM_run (bl : List CNF) (C : CNF) (rest : List CNF) :
    (run indexM (idxSteps bl C rest)
       (startCfg indexM (fun _ : Fin 1 => encNat bl.length ++ encList (bl ++ C :: rest)))).state
        = ixSt 4 (by decide) ∧
    Tape.content (run indexM (idxSteps bl C rest)
       (startCfg indexM (fun _ : Fin 1 => encNat bl.length ++ encList (bl ++ C :: rest)))).work
        = List.replicate (bl.length + 1) false ++ encCNF C ++ [false] := by
  have hstart : startCfg indexM (fun _ : Fin 1 => encNat bl.length ++ encList (bl ++ C :: rest))
      = ixC (ixSt 0 (by decide)) ([] ++ encNat bl.length ++ encList (bl ++ C :: rest))
          ([] : BinStr).length [] false [] := by
    simp [startCfg, ixC, Tape.blank]
  have hflat : (bl ++ C :: rest).flatMap encCNF
      = bl.flatMap encCNF ++ encCNF C ++ rest.flatMap encCNF := by
    rw [show bl ++ C :: rest = bl ++ [C] ++ rest by simp]
    rw [flatMap_encCNF_append, flatMap_encCNF_append]
    simp [List.flatMap_cons, List.append_assoc]
  have htotal : idxSteps bl C rest
      = (bl.length + 1)
        + (((bl ++ C :: rest).length + 1) + (skipCost bl + 2 + (encCNF C).length)) := by
    simp only [idxSteps]; omega
  rw [hstart, htotal, run_add_steps]
  -- phase 0 on the unary index
  rw [phase0_aux bl.length [] (encList (bl ++ C :: rest)) []]
  rw [show List.replicate bl.length true ++ ([] : List Bool) = List.replicate bl.length true by simp]
  -- split off the count phase
  rw [run_add_steps]
  rw [show ([] ++ encNat bl.length) ++ encList (bl ++ C :: rest)
        = (encNat bl.length ++ encNat ((bl ++ C :: rest).length))
            ++ (bl ++ C :: rest).flatMap encCNF by
    simp [encList, List.append_assoc]]
  rw [show ([] : BinStr).length + (bl.length + 1) = (encNat bl.length).length by
    simp [encNat, List.length_append]]
  rw [cnt_aux ((bl ++ C :: rest).length) (encNat bl.length) ((bl ++ C :: rest).flatMap encCNF)
    [] (List.replicate bl.length true)]
  -- split off the loop
  rw [show encNat bl.length ++ encNat ((bl ++ C :: rest).length)
          ++ (bl ++ C :: rest).flatMap encCNF
        = (encNat bl.length ++ encNat ((bl ++ C :: rest).length))
            ++ (bl ++ C :: rest).flatMap encCNF by simp [List.append_assoc]]
  rw [hflat]
  rw [show (encNat bl.length ++ encNat ((bl ++ C :: rest).length))
          ++ (bl.flatMap encCNF ++ encCNF C ++ rest.flatMap encCNF)
        = (encNat bl.length ++ encNat ((bl ++ C :: rest).length))
            ++ bl.flatMap encCNF ++ encCNF C ++ rest.flatMap encCNF by
    simp [List.append_assoc]]
  rw [show (encNat bl.length).length + ((bl ++ C :: rest).length + 1)
        = (encNat bl.length ++ encNat ((bl ++ C :: rest).length)).length by
    simp [encNat, List.length_append] <;> omega]
  rw [indexM_loop bl C (rest.flatMap encCNF) (encNat bl.length ++ encNat ((bl ++ C :: rest).length)) []]
  refine ⟨rfl, ?_⟩
  simp only [Tape.content, ixC, List.reverse_append, List.reverse_reverse, List.reverse_nil,
    List.append_nil, List.nil_append, List.singleton_append]
  rw [show (List.replicate (bl.length + 1) false).reverse
        = List.replicate (bl.length + 1) false by simp]




/-! ## Correspondence with `ds[i]?` -/

/-- Splitting a list at the index named by a successful lookup. -/
theorem drop_eq_cons_of_getElem? (ds : List CNF) (i : Nat) (C : CNF)
    (h : ds[i]? = some C) : ds = ds.take i ++ C :: ds.drop (i + 1) := by
  induction i generalizing ds with
  | zero =>
      cases ds with
      | nil => simp at h
      | cons a t =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          simp
  | succ i ih =>
      cases ds with
      | nil => simp at h
      | cons a t =>
          simp only [List.getElem?_cons_succ] at h
          rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append, ← ih t h]

/-- The prefix length is the index. -/
theorem length_take_of_getElem? (ds : List CNF) (i : Nat) (C : CNF)
    (h : ds[i]? = some C) : (ds.take i).length = i := by
  have hi : i < ds.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]

/-- Dropping exactly a unary run of blanks. -/
theorem drop_replicate_false (i : Nat) (X : BinStr) :
    (List.replicate i false ++ X).drop i = X := by
  induction i generalizing X with
  | zero => simp
  | succ i ih =>
      rw [List.replicate_succ, List.cons_append, List.drop_succ_cons]
      exact ih X

/-- The word the indexer extracts: the work-tape content with the `i+1` spent
counter cells and the head cell removed. -/
def extracted (T : Tape) (i : Nat) : BinStr := ((Tape.content T).drop (i + 1)).dropLast

/-- **The exact run on `encNat i ++ encList ds`.**  With `ds[i]? = some C`, the
indexer halts in `idxSteps (ds.take i) C (ds.drop (i+1))` steps, and the work
tape reads `false^{i+1} ++ encCNF C ++ [false]`. -/
theorem indexM_run_index (ds : List CNF) (i : Nat) (C : CNF) (h : ds[i]? = some C) :
    (run indexM (idxSteps (ds.take i) C (ds.drop (i + 1)))
       (startCfg indexM (fun _ : Fin 1 => encNat i ++ encList ds))).state
        = ixSt 4 (by decide) ∧
    Tape.content (run indexM (idxSteps (ds.take i) C (ds.drop (i + 1)))
       (startCfg indexM (fun _ : Fin 1 => encNat i ++ encList ds))).work
        = List.replicate (i + 1) false ++ encCNF C ++ [false] := by
  have hsplit := drop_eq_cons_of_getElem? ds i C h
  have hlen := length_take_of_getElem? ds i C h
  have hinput : encNat i ++ encList ds
      = encNat (ds.take i).length ++ encList (ds.take i ++ C :: ds.drop (i + 1)) := by
    rw [show encNat i = encNat (ds.take i).length by rw [hlen]]
    exact congrArg (fun z => encNat (ds.take i).length ++ encList z) hsplit
  rw [hinput]
  have hrun := indexM_run (ds.take i) C (ds.drop (i + 1))
  rw [hlen] at hrun
  rw [hlen]
  exact hrun

/-- **The extractor.**  With `ds[i]? = some C`, the word on the work tape, with
the `i+1` leading blank cells and the trailing head cell removed, is exactly
`encCNF C`. -/
theorem indexM_extracts (ds : List CNF) (i : Nat) (C : CNF) (h : ds[i]? = some C) :
    extracted (run indexM (idxSteps (ds.take i) C (ds.drop (i + 1)))
       (startCfg indexM (fun _ : Fin 1 => encNat i ++ encList ds))).work i
        = encCNF C := by
  unfold extracted
  rw [(indexM_run_index ds i C h).2]
  rw [show List.replicate (i + 1) false ++ encCNF C ++ [false]
        = List.replicate (i + 1) false ++ (encCNF C ++ [false]) by
    simp [List.append_assoc]]
  rw [drop_replicate_false]
  rw [List.dropLast_concat]

/-- The extracted word, stated without `extracted`, from the raw work tape. -/
theorem indexM_emitted (ds : List CNF) (i : Nat) (C : CNF) (h : ds[i]? = some C) :
    ((Tape.content (run indexM (idxSteps (ds.take i) C (ds.drop (i + 1)))
       (startCfg indexM (fun _ : Fin 1 => encNat i ++ encList ds))).work).drop (i + 1)).dropLast
        = encCNF C :=
  indexM_extracts ds i C h


/-! ## Axiom footprints -/

#print axioms decList_encList
#print axioms indexM_absorbing
#print axioms unary13
#print axioms skipLit
#print axioms skipLits
#print axioms skipClause
#print axioms skipClauses
#print axioms skipBlock
#print axioms unary22
#print axioms copyLit
#print axioms copyLits
#print axioms copyClause
#print axioms copyClauses
#print axioms copyBlock
#print axioms indexM_loop
#print axioms indexM_run
#print axioms indexM_run_index
#print axioms indexM_extracts


end PVNP
