/-
The pure decomposition of the witness-length CNF family.

`PVNP.CookLevinLang` defines

    exactWitnessCNF M cT degT x ℓ = padCNF M cT degT (fun _ => ℓ) x
    witnessLenCNF M cT degT B x  = orCNF ((range (B x + 1)).map (fun ℓ => exactWitnessCNF M cT degT x ℓ))

so the witness-length family is, *by definition*, the selector-guarded disjunction
of the exact-`ℓ` encodings.  This file records that decomposition as a named
list, extracts the exact clause set and the clause count through
`PVNP.CNFGuard`, and ties the result to the machine-side serialisation
conventions `orIn`/`orOut` of `PVNP.CNFOr`.  No machine is run or constructed.

What is proved
--------------
* `witnessLenCNF_eq_orCNF` — the family is `orCNF` of the named list
  `witnessLenDisjuncts` (an exact, definitional equality, not just a `Perm`;
  the selector/length bookkeeping does not alter the list, because `orCNF`
  itself takes the disjunct list and only reads `ds.length`).
* `witnessLenDisjuncts_length`, `witnessLenDisjuncts_getElem?`,
  `witnessLenDisjuncts_getD`, `witnessLenDisjuncts_mem` — the list has
  `B x + 1` entries and its `ℓ`-th entry is `exactWitnessCNF … x ℓ`.
* `witnessLenCNF_eq_shape` — exact list shape: the big clause followed, for
  each `ℓ ≤ B x`, by the guard block `guardedClauses ℓ (B x + 1)`
  `(exactWitnessCNF … x ℓ)`; `witnessLenCNF_eq_shape_bigLits` rewrites the big
  clause to `bigLits (B x)`, the `CNFBig` convention.
* `mem_witnessLenCNF_iff`, `mem_witnessLenCNF_iff_bigLits` — the exact clause
  set: the big clause, or `(¬y_ℓ ∨ c)` for some `ℓ ≤ B x` and some clause `c`
  of `shiftCNF (B x + 1) (exactWitnessCNF … x ℓ)`.
* `witnessLenCNF_length` — one big clause plus the sum of the disjunct lengths.
* `orBlocks_witnessLenDisjuncts`, `blocksIn_witnessLenDisjuncts`,
  `blocksOut_witnessLenDisjuncts` — the `(selector, clause)` block list that
  `orIn`/`orOut` serialise for this disjunct list.
* `orIn_witnessLenDisjuncts` / `orIn_witnessLenDisjuncts_eq` — `orIn`'s input
  list is exactly `witnessLenDisjuncts`, with the `B x`-unary big-clause count
  and the guard blocks of the same shifted witness CNFs.
* `orOut_witnessLenDisjuncts` — `orOut` is exactly the clause-by-clause
  serialisation of `witnessLenCNF`, i.e. its clause list is item 1's list.
* `encCNF_witnessLenCNF` — the framed serialisation `[true,true] ++ orOut ++
  [false,false]` of the family.

No `sorry`, no new `axiom`, no `native_decide`.
-/

import PVNP.CookLevinLang
import PVNP.CNFOr

namespace PVNP

open Tseitin

/-! ## The disjunct list -/

/-- The disjunct list of the witness-length family: one exact-length encoding
`exactWitnessCNF M cT degT x ℓ` for each `ℓ = 0, …, B x`. -/
def witnessLenDisjuncts (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) : List CNF :=
  (List.range (B x + 1)).map (fun ℓ => exactWitnessCNF M cT degT x ℓ)

/-! ## Item 1: the family is `orCNF` of the disjunct list -/

/-- **Item 1.**  `witnessLenCNF` is *exactly* `orCNF` applied to the list of
per-length encodings.  This is a definitional equality: the selector and length
bookkeeping lives inside `orCNF`, which only consumes `ds` and `ds.length`; it
does not reindex or reorder the disjuncts. -/
theorem witnessLenCNF_eq_orCNF (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) :
    witnessLenCNF M cT degT B x = orCNF (witnessLenDisjuncts M cT degT B x) :=
  rfl

/-- The disjunct list has `B x + 1` entries. -/
theorem witnessLenDisjuncts_length (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) :
    (witnessLenDisjuncts M cT degT B x).length = B x + 1 := by
  simp [witnessLenDisjuncts]

/-- The `ℓ`-th lookup of the disjunct list, with the out-of-range case explicit. -/
theorem witnessLenDisjuncts_getElem? (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) (ℓ : Nat) :
    (witnessLenDisjuncts M cT degT B x)[ℓ]? =
      if ℓ < B x + 1 then some (exactWitnessCNF M cT degT x ℓ) else none := by
  unfold witnessLenDisjuncts
  rw [List.getElem?_map]
  by_cases h : ℓ < B x + 1
  · rw [ite_eq_left h, List.getElem?_range h]
    rfl
  · rw [ite_eq_right h, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]
    rfl

/-- On the in-range indices, the defaulted lookup is the actual disjunct (the
form `orCNF`'s `guardPart` uses). -/
theorem witnessLenDisjuncts_getD (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) {ℓ : Nat} (hℓ : ℓ < B x + 1) :
    (witnessLenDisjuncts M cT degT B x).getD ℓ [] = exactWitnessCNF M cT degT x ℓ := by
  rw [List.getD_eq_getElem?_getD, witnessLenDisjuncts_getElem?, ite_eq_left hℓ]
  rfl

/-- Every `exactWitnessCNF … x ℓ` with `ℓ ≤ B x` is a disjunct. -/
theorem witnessLenDisjuncts_mem (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) {ℓ : Nat} (hℓ : ℓ < B x + 1) :
    exactWitnessCNF M cT degT x ℓ ∈ witnessLenDisjuncts M cT degT B x := by
  unfold witnessLenDisjuncts
  rw [List.mem_map]
  exact ⟨ℓ, List.mem_range.mpr hℓ, rfl⟩

/-- Membership in the disjunct list is membership of one exact-length encoding. -/
theorem mem_witnessLenDisjuncts_iff (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) (C : CNF) :
    C ∈ witnessLenDisjuncts M cT degT B x ↔
      ∃ ℓ : Nat, ℓ < B x + 1 ∧ exactWitnessCNF M cT degT x ℓ = C := by
  unfold witnessLenDisjuncts
  rw [List.mem_map]
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    exact ⟨ℓ, List.mem_range.mp hℓ, rfl⟩
  · rintro ⟨ℓ, hℓ, rfl⟩
    exact ⟨ℓ, List.mem_range.mpr hℓ, rfl⟩

/-! ## Item 2: the exact list shape -/

/-- **Item 2 (list shape).**  The family is the big clause followed, for each
`ℓ ≤ B x`, by the guard block of the `ℓ`-th exact witness encoding, with its
variables shifted past the `B x + 1` selectors. -/
theorem witnessLenCNF_eq_shape (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) :
    witnessLenCNF M cT degT B x =
      bigClause (witnessLenDisjuncts M cT degT B x) ::
        (List.range (B x + 1)).flatMap
          (fun ℓ => guardedClauses ℓ (B x + 1) (exactWitnessCNF M cT degT x ℓ)) := by
  rw [witnessLenCNF_eq_orCNF, orCNF_eq_shape]
  unfold orCNFShape guardPart
  rw [witnessLenDisjuncts_length]
  congr 1
  apply flatMap_range_congr
  intro ℓ hℓ
  rw [witnessLenDisjuncts_getD M cT degT B x hℓ]

/-- The big clause of the family is `bigLits (B x)`, the `CNFBig` convention. -/
theorem bigClause_witnessLenDisjuncts (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) :
    bigClause (witnessLenDisjuncts M cT degT B x) = bigLits (B x) :=
  (bigLits_eq_bigClause (witnessLenDisjuncts M cT degT B x) (B x)
    (witnessLenDisjuncts_length M cT degT B x)).symm

/-- **Item 2 (list shape, `bigLits` form).**  The head clause is
`(y_0 ∨ … ∨ y_{B x})`. -/
theorem witnessLenCNF_eq_shape_bigLits (M : Machine 2) (cT degT : Nat)
    (B : BinStr → Nat) (x : BinStr) :
    witnessLenCNF M cT degT B x =
      bigLits (B x) ::
        (List.range (B x + 1)).flatMap
          (fun ℓ => guardedClauses ℓ (B x + 1) (exactWitnessCNF M cT degT x ℓ)) := by
  rw [witnessLenCNF_eq_shape, bigClause_witnessLenDisjuncts]

/-- **Item 2 (clause set).**  A clause of the family is the big clause, or a
guard clause `(¬y_ℓ ∨ c)` for some `ℓ ≤ B x` and some clause `c` of
`shiftCNF (B x + 1) (exactWitnessCNF … x ℓ)`. -/
theorem mem_witnessLenCNF_iff (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) (cl : Clause) :
    cl ∈ witnessLenCNF M cT degT B x ↔
      cl = bigClause (witnessLenDisjuncts M cT degT B x) ∨
        ∃ (ℓ : Nat) (c : Clause), ℓ < B x + 1 ∧
          c ∈ shiftCNF (B x + 1) (exactWitnessCNF M cT degT x ℓ) ∧
          cl = (⟨ℓ, false⟩ : Lit) :: c := by
  rw [witnessLenCNF_eq_orCNF, mem_orCNF_iff]
  constructor
  · rintro (h | ⟨i, C, hget, c, hc, rfl⟩)
    · exact Or.inl h
    · rw [witnessLenDisjuncts_getElem?] at hget
      by_cases hi : i < B x + 1
      · rw [ite_eq_left hi, Option.some.injEq] at hget
        subst hget
        rw [witnessLenDisjuncts_length] at hc
        exact Or.inr ⟨i, c, hi, hc, rfl⟩
      · rw [ite_eq_right hi] at hget
        simp at hget
  · rintro (h | ⟨ℓ, c, hℓ, hc, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨ℓ, exactWitnessCNF M cT degT x ℓ, ?_, c, ?_, rfl⟩
      · rw [witnessLenDisjuncts_getElem?, ite_eq_left hℓ]
      · rwa [witnessLenDisjuncts_length]

/-- **Item 2 (clause set, `bigLits` form).** -/
theorem mem_witnessLenCNF_iff_bigLits (M : Machine 2) (cT degT : Nat)
    (B : BinStr → Nat) (x : BinStr) (cl : Clause) :
    cl ∈ witnessLenCNF M cT degT B x ↔
      cl = bigLits (B x) ∨
        ∃ (ℓ : Nat) (c : Clause), ℓ < B x + 1 ∧
          c ∈ shiftCNF (B x + 1) (exactWitnessCNF M cT degT x ℓ) ∧
          cl = (⟨ℓ, false⟩ : Lit) :: c := by
  rw [mem_witnessLenCNF_iff, bigClause_witnessLenDisjuncts]

/-- The big clause belongs to the family. -/
theorem bigClause_mem_witnessLenCNF (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) :
    bigClause (witnessLenDisjuncts M cT degT B x) ∈ witnessLenCNF M cT degT B x := by
  rw [witnessLenCNF_eq_orCNF]
  exact bigClause_mem_orCNF _

/-- Each guard clause of each exact witness encoding belongs to the family. -/
theorem guard_mem_witnessLenCNF (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) (ℓ : Nat) (hℓ : ℓ < B x + 1) {c : Clause}
    (hc : c ∈ shiftCNF (B x + 1) (exactWitnessCNF M cT degT x ℓ)) :
    ((⟨ℓ, false⟩ : Lit) :: c) ∈ witnessLenCNF M cT degT B x := by
  rw [mem_witnessLenCNF_iff]
  exact Or.inr ⟨ℓ, c, hℓ, hc, rfl⟩

/-! ## Item 3: the clause count -/

/-- **Item 3.**  One big clause, plus one guard clause per clause of each
exact-length encoding: `1 + Σ_{ℓ≤B x} |exactWitnessCNF … x ℓ|`. -/
theorem witnessLenCNF_length (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) :
    (witnessLenCNF M cT degT B x).length =
      1 + ((List.range (B x + 1)).map
        (fun ℓ => (exactWitnessCNF M cT degT x ℓ).length)).sum := by
  simp only [witnessLenCNF_eq_orCNF, witnessLenDisjuncts, orCNF_length_range]

/-- The per-disjunct length list of `witnessLenDisjuncts`. -/
theorem witnessLenDisjuncts_lengths (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) :
    (witnessLenDisjuncts M cT degT B x).map List.length =
      (List.range (B x + 1)).map
        (fun ℓ => (exactWitnessCNF M cT degT x ℓ).length) := by
  simp [witnessLenDisjuncts, List.map_map]

/-- **Item 3 (disjunct-list form).**  The same count written as the sum over the
named disjunct list. -/
theorem witnessLenCNF_length_eq_sum_disjuncts (M : Machine 2) (cT degT : Nat)
    (B : BinStr → Nat) (x : BinStr) :
    (witnessLenCNF M cT degT B x).length =
      1 + ((witnessLenDisjuncts M cT degT B x).map List.length).sum := by
  rw [witnessLenCNF_length, ← witnessLenDisjuncts_lengths]

/-! ## Item 4: the machine-side serialisation conventions -/

/-- The `(selector, clause)` block list of `orBlocks` for the family's disjunct
list: `(⟨ℓ,true⟩, c)` for `ℓ ≤ B x` and each clause `c` of the shifted `ℓ`-th
exact witness encoding. -/
theorem orBlocks_witnessLenDisjuncts (M : Machine 2) (cT degT : Nat)
    (B : BinStr → Nat) (x : BinStr) :
    orBlocks (witnessLenDisjuncts M cT degT B x) =
      (List.range (B x + 1)).flatMap (fun ℓ =>
        (shiftCNF (B x + 1) (exactWitnessCNF M cT degT x ℓ)).map
          (fun c => ((⟨ℓ, true⟩ : Lit), c))) := by
  unfold orBlocks
  rw [witnessLenDisjuncts_length]
  apply flatMap_range_congr_g
  intro ℓ hℓ
  rw [witnessLenDisjuncts_getD M cT degT B x hℓ]

/-- The serialised block input of the family's disjunct list: the
`disjunctIn`-convention concatenation over `ℓ ≤ B x`. -/
theorem blocksIn_witnessLenDisjuncts (M : Machine 2) (cT degT : Nat)
    (B : BinStr → Nat) (x : BinStr) :
    blocksIn (orBlocks (witnessLenDisjuncts M cT degT B x)) =
      (List.range (B x + 1)).flatMap (fun ℓ =>
        disjunctIn ((⟨ℓ, true⟩ : Lit))
          (shiftCNF (B x + 1) (exactWitnessCNF M cT degT x ℓ))) := by
  rw [orBlocks_in, witnessLenDisjuncts_length]
  apply flatMap_range_congr_g
  intro ℓ hℓ
  rw [witnessLenDisjuncts_getD M cT degT B x hℓ]

/-- The serialised guard output of the family's disjunct list: the guard clauses
`(¬y_ℓ ∨ c)` of every shifted exact witness encoding, clause-serialised. -/
theorem blocksOut_witnessLenDisjuncts (M : Machine 2) (cT degT : Nat)
    (B : BinStr → Nat) (x : BinStr) :
    blocksOut (orBlocks (witnessLenDisjuncts M cT degT B x)) =
      ((List.range (B x + 1)).flatMap
        (fun ℓ => guardedClauses ℓ (B x + 1)
          (exactWitnessCNF M cT degT x ℓ))).flatMap encClause := by
  rw [orBlocks_out]
  unfold guardPart
  rw [witnessLenDisjuncts_length]
  congr 1
  apply flatMap_range_congr
  intro ℓ hℓ
  rw [witnessLenDisjuncts_getD M cT degT B x hℓ]

/-- **Item 4 (input).**  `orIn` at the family's own disjunct list and bound is
the skeleton input: the `B x`-unary big-clause count followed by the guard
blocks of the same shifted witness CNFs.  This is `orIn`'s defining layout, with
the disjunct list named. -/
theorem orIn_witnessLenDisjuncts (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) :
    orIn (witnessLenDisjuncts M cT degT B x) (B x) =
      bigIn (B x) ++ blocksIn (orBlocks (witnessLenDisjuncts M cT degT B x)) :=
  orIn_eq _ _

/-- **Item 4 (input, expanded).**  The same skeleton input with the block list
resolved to the per-`ℓ` `disjunctIn` concatenation. -/
theorem orIn_witnessLenDisjuncts_eq (M : Machine 2) (cT degT : Nat)
    (B : BinStr → Nat) (x : BinStr) :
    orIn (witnessLenDisjuncts M cT degT B x) (B x) =
      bigIn (B x) ++
        (List.range (B x + 1)).flatMap (fun ℓ =>
          disjunctIn ((⟨ℓ, true⟩ : Lit))
            (shiftCNF (B x + 1) (exactWitnessCNF M cT degT x ℓ))) := by
  rw [orIn_witnessLenDisjuncts, blocksIn_witnessLenDisjuncts]

/-- **Item 4 (output).**  `orOut` on the family's disjunct list is exactly the
clause-by-clause serialisation of `witnessLenCNF`: the big clause followed by
the guard blocks of item 2.  Hence the emitted clause list is item 1's clause
list. -/
theorem orOut_witnessLenDisjuncts (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) :
    orOut (witnessLenDisjuncts M cT degT B x) =
      (witnessLenCNF M cT degT B x).flatMap encClause := by
  rw [← orCNF_flatMap_encClause, witnessLenCNF_eq_orCNF]

/-- **Item 4 (output, expanded).**  `orOut` is the serialised big clause
followed by the serialised guard clauses of item 2, one guard clause per clause
of each shifted exact witness encoding. -/
theorem orOut_witnessLenDisjuncts_shape (M : Machine 2) (cT degT : Nat)
    (B : BinStr → Nat) (x : BinStr) :
    orOut (witnessLenDisjuncts M cT degT B x) =
      encClause (bigClause (witnessLenDisjuncts M cT degT B x)) ++
        ((List.range (B x + 1)).flatMap
          (fun ℓ => guardedClauses ℓ (B x + 1)
            (exactWitnessCNF M cT degT x ℓ))).flatMap encClause := by
  rw [orOut_eq_big_append, blocksOut_witnessLenDisjuncts]

/-- **Item 4 (framing).**  The serialised formula of the family is the two-bit
frame around `orOut` of its disjunct list. -/
theorem encCNF_witnessLenCNF (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (x : BinStr) :
    encCNF (witnessLenCNF M cT degT B x) =
      [true, true] ++ orOut (witnessLenDisjuncts M cT degT B x) ++ [false, false] := by
  rw [witnessLenCNF_eq_orCNF, encCNF_orCNF]

/-! ## Axiom footprints -/

#print axioms witnessLenCNF_eq_orCNF
#print axioms witnessLenDisjuncts_getElem?
#print axioms witnessLenDisjuncts_getD
#print axioms mem_witnessLenDisjuncts_iff
#print axioms witnessLenCNF_eq_shape
#print axioms bigClause_witnessLenDisjuncts
#print axioms witnessLenCNF_eq_shape_bigLits
#print axioms mem_witnessLenCNF_iff
#print axioms mem_witnessLenCNF_iff_bigLits
#print axioms bigClause_mem_witnessLenCNF
#print axioms guard_mem_witnessLenCNF
#print axioms witnessLenCNF_length
#print axioms witnessLenCNF_length_eq_sum_disjuncts
#print axioms orBlocks_witnessLenDisjuncts
#print axioms blocksIn_witnessLenDisjuncts
#print axioms blocksOut_witnessLenDisjuncts
#print axioms orIn_witnessLenDisjuncts
#print axioms orIn_witnessLenDisjuncts_eq
#print axioms orOut_witnessLenDisjuncts
#print axioms orOut_witnessLenDisjuncts_shape
#print axioms encCNF_witnessLenCNF

end PVNP
