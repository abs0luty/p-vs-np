/-
The pure clause-set algebra of the selector-guarded disjunction `orCNF`.

`PVNP.CookLevinLang` defines

    shiftCNF k C          = C.map (fun cl => cl.map (fun l => ⟨l.var + k, l.pos⟩))
    guardedClauses i m C  = (shiftCNF m C).map (fun cl => ⟨i, false⟩ :: cl)
    orCNF ds              = [big] ++ (range ds.length).flatMap
                              (fun i => match ds[i]? with
                                        | some C => guardedClauses i ds.length C
                                        | none => [])
    big                   = (range ds.length).map (fun i => ⟨i, true⟩)

This file proves, with no reference to any machine:

* `mem_orCNF_iff` — the exact clause set of `orCNF ds`: the big clause
  `y_0 ∨ … ∨ y_{m-1}`, or a guard clause `(¬y_i ∨ c)` for some disjunct index
  `i < m` and some clause `c` of `shiftCNF m (ds[i])`.
* `orCNF_eq_shape` — the same characterisation as an exact list identity:
  `orCNF ds = bigClause ds :: guardPart ds`, where `guardPart` is the guard block
  with the `Option` lookup resolved.
* `perm_orCNF_shape` / `perm_orCNF_guard_append_big` — `List.Perm` forms.
* `orCNF_eq_cons` — the per-disjunct block decomposition.
* `guard_mem_orCNF`, `disjunct_driver_clauses_subset` — every guard clause the
  disjunct driver emits is a clause of `orCNF ds` (machine-free counterpart of
  `PVNP.CNFDisjunct.disjunctM_emits_guard`).
* `orCNF_length` — `(orCNF ds).length = 1 + (ds.map List.length).sum`.
* `bigLits_mem_orCNF` — the big clause `(y_0 ∨ … ∨ y_B)` lies in `orCNF ds`
  whenever `ds.length = B + 1`.
* `selector_var_ne_shifted`, `guard_clause_vars` — the selector variables
  `0 … m-1` are disjoint from the shifted input variables `≥ m`, and every guard
  clause consists of one negated selector plus shifted input literals.

No `sorry`, no new `axiom`, no `native_decide`.
-/

import PVNP.CNFBig

namespace PVNP

open Tseitin

/-! ## The big clause and the guard block -/

/-- The big clause of `orCNF ds`: `(y_0 ∨ … ∨ y_{m-1})`, one positive selector per
disjunct.  This is the head clause of `orCNF ds`. -/
def bigClause (ds : List CNF) : Clause :=
  (List.range ds.length).map (fun i => (⟨i, true⟩ : Lit))

/-- The guard block of `orCNF ds`: for each disjunct index `i` and each clause `c`
of `ds[i]`, the guard clause `(¬y_i ∨ c)` with the disjunct's variables shifted
past the selector block.  This is `orCNF`'s `Option` match with the lookup
resolved by `getD`; on the `range` the two agree (`orCNF_eq_shape`). -/
def guardPart (ds : List CNF) : CNF :=
  (List.range ds.length).flatMap
    (fun i => guardedClauses i ds.length (ds.getD i []))

/-- The expected shape of `orCNF ds`: the big clause followed by the guard block. -/
def orCNFShape (ds : List CNF) : CNF := bigClause ds :: guardPart ds

/-! ## Lengths -/

theorem guard_shiftCNF_length (k : Nat) (C : CNF) : (shiftCNF k C).length = C.length := by
  simp [shiftCNF]

theorem guard_guardedClauses_length (i m : Nat) (C : CNF) :
    (guardedClauses i m C).length = C.length := by
  simp [guardedClauses, shiftCNF]

theorem bigClause_length (ds : List CNF) : (bigClause ds).length = ds.length := by
  simp [bigClause]

/-! ## Membership in the pieces -/

/-- Membership in `shiftCNF k C`, with the shifted clause made explicit. -/
theorem mem_shiftCNF_iff {k : Nat} {C : CNF} {cl : Clause} :
    cl ∈ shiftCNF k C ↔ ∃ c ∈ C, cl = c.map (fun l => (⟨l.var + k, l.pos⟩ : Lit)) := by
  simp only [shiftCNF, List.mem_map]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩

/-- Membership in a guard block. -/
theorem guardedClauses_mem_iff {i m : Nat} {C : CNF} {cl : Clause} :
    cl ∈ guardedClauses i m C ↔ ∃ c ∈ shiftCNF m C, cl = (⟨i, false⟩ : Lit) :: c := by
  simp only [guardedClauses, List.mem_map]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩

theorem bigClause_mem_orCNF (ds : List CNF) : bigClause ds ∈ orCNF ds := by
  unfold orCNF bigClause
  rw [List.mem_append]
  exact Or.inl (List.mem_singleton.mpr rfl)

/-- Every literal of the big clause is a positive selector `y_i` with `i < m`. -/
theorem mem_bigClause {ds : List CNF} {l : Lit} (h : l ∈ bigClause ds) :
    l.pos = true ∧ l.var < ds.length := by
  rw [bigClause, List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨rfl, List.mem_range.mp hi⟩

/-! ## The exact list shape -/

/-- Pointwise congruence for `flatMap` over a `range`. -/
theorem flatMap_range_congr {n : Nat} {f g : Nat → CNF}
    (h : ∀ i, i < n → f i = g i) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  simp only [List.flatMap_def]
  congr 1
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

/-- **The exact shape of `orCNF`.**  The `Option` lookup `ds[i]?` on `i ∈ range m`
always succeeds, and `ds.getD i []` is its value, so `orCNF ds` literally is the
big clause followed by one guard block per disjunct. -/
theorem orCNF_eq_shape (ds : List CNF) : orCNF ds = orCNFShape ds := by
  unfold orCNF orCNFShape guardPart bigClause
  rw [List.singleton_append]
  congr 1
  refine flatMap_range_congr (n := ds.length)
    (f := fun i => match ds[i]? with
      | some C => guardedClauses i ds.length C
      | none => [])
    (g := fun i => guardedClauses i ds.length (ds.getD i [])) ?_
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  show guardedClauses i ds.length ds[i] = guardedClauses i ds.length (ds.getD i [])
  have hg : ds.getD i [] = ds[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  rw [hg]

/-- `orCNF ds` as a permutation of its constructed shape. -/
theorem perm_orCNF_shape (ds : List CNF) :
    List.Perm (orCNF ds) (orCNFShape ds) :=
  orCNF_eq_shape ds ▸ List.Perm.refl _

/-- **The clause split.**  A clause of `orCNF ds` is the big clause or a clause of
the guard block; membership is a direct dichotomy. -/
theorem mem_orCNF_shape_iff (ds : List CNF) (cl : Clause) :
    cl ∈ orCNF ds ↔ cl = bigClause ds ∨ cl ∈ guardPart ds := by
  rw [orCNF_eq_shape, orCNFShape, List.mem_cons]

/-- **The clause list, reordered.**  The big clause can be moved to the end. -/
theorem perm_orCNF_guard_append_big (ds : List CNF) :
    List.Perm (orCNF ds) (guardPart ds ++ [bigClause ds]) := by
  rw [orCNF_eq_shape, orCNFShape]
  have h : bigClause ds :: guardPart ds = [bigClause ds] ++ guardPart ds := rfl
  rw [h]
  exact List.perm_append_comm

/-- **Per-disjunct block decomposition.**  The guard block splits into the first
disjunct's guards and the guards of the tail disjuncts (shifted by the enlarged
selector block). -/
theorem orCNF_eq_cons (C : CNF) (ds : List CNF) :
    orCNF (C :: ds) = bigClause (C :: ds) ::
      (guardedClauses 0 (ds.length + 1) C ++
        (List.range ds.length).flatMap
          (fun i => guardedClauses (i + 1) (ds.length + 1) (ds.getD i []))) := by
  rw [orCNF_eq_shape]
  show bigClause (C :: ds) :: (List.range (C :: ds).length).flatMap
      (fun i => guardedClauses i (C :: ds).length ((C :: ds).getD i [])) = _
  simp only [List.length_cons]
  congr 1
  rw [List.range_succ_eq_map, List.flatMap_cons]
  congr 1
  rw [List.flatMap_map (f := Nat.succ)
      (g := fun i => guardedClauses i (ds.length + 1) ((C :: ds).getD i []))
      (l := List.range ds.length)]
  refine flatMap_range_congr (n := ds.length)
    (f := fun a => guardedClauses (Nat.succ a) (ds.length + 1) ((C :: ds).getD (Nat.succ a) []))
    (g := fun i => guardedClauses (i + 1) (ds.length + 1) (ds.getD i [])) ?_
  intro i _
  show guardedClauses (Nat.succ i) (ds.length + 1) ((C :: ds).getD (i + 1) [])
    = guardedClauses (i + 1) (ds.length + 1) (ds.getD i [])
  rw [List.getD_cons_succ]

/-! ## The exact clause set, both directions -/

/-- **Clause set of `orCNF`, in terms of the lookups.**  A clause of `orCNF ds` is
the big clause, or a guard clause `(¬y_i ∨ c)` for a disjunct `ds[i] = some C` and
a clause `c ∈ shiftCNF ds.length C`. -/
theorem mem_orCNF_iff (ds : List CNF) (cl : Clause) :
    cl ∈ orCNF ds ↔
      cl = bigClause ds ∨
        ∃ (i : Nat) (C : CNF), ds[i]? = some C ∧
          ∃ c ∈ shiftCNF ds.length C, cl = (⟨i, false⟩ : Lit) :: c := by
  rw [orCNF_eq_shape, orCNFShape, List.mem_cons]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ?_
      unfold guardPart at h
      rw [List.mem_flatMap] at h
      obtain ⟨i, hi, hcli⟩ := h
      have hi' : i < ds.length := List.mem_range.mp hi
      rw [guardedClauses_mem_iff] at hcli
      obtain ⟨c, hc, rfl⟩ := hcli
      refine ⟨i, ds.getD i [], ?_, c, hc, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      rfl
  · rintro (h | ⟨i, C, hget, c, hc, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ?_
      unfold guardPart
      rw [List.mem_flatMap]
      obtain ⟨hi, hCi⟩ := List.getElem?_eq_some_iff.mp hget
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      have hCD : ds.getD i [] = C := by
        rw [List.getD_eq_getElem?_getD, hget]
        rfl
      rw [hCD, guardedClauses_mem_iff]
      exact ⟨c, hc, rfl⟩

/-- **Clause set of `orCNF`, in the form used downstream.**  A clause of `orCNF ds`
is the big clause, or `(¬y_i ∨ c)` for some `i < ds.length` and some clause `c` of
the `i`-th disjunct shifted past the selector block. -/
theorem mem_orCNF_iff_getElem (ds : List CNF) (cl : Clause) :
    cl ∈ orCNF ds ↔
      cl = bigClause ds ∨
        ∃ (i : Nat) (hi : i < ds.length) (c : Clause),
          c ∈ shiftCNF ds.length (ds[i]'hi) ∧ cl = (⟨i, false⟩ : Lit) :: c := by
  rw [mem_orCNF_iff]
  constructor
  · intro h
    rcases h with h | ⟨i, C, hget, c, hc, hcl⟩
    · exact Or.inl h
    · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact Or.inr ⟨i, hi, c, hc, hcl⟩
  · intro h
    rcases h with h | ⟨i, hi, c, hc, hcl⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, ds[i], List.getElem?_eq_getElem hi, c, hc, hcl⟩

/-! ## Machine-free form of the driver's guard emission -/

/-- Every clause of the `i`-th disjunct's guard block is a clause of `orCNF ds`.
This is the machine-free counterpart of the second conjunct of
`PVNP.CNFDisjunct.disjunctM_emits_guard`. -/
theorem guard_mem_orCNF (ds : List CNF) (i : Nat) (C : CNF) (h : ds[i]? = some C)
    {cl : Clause} (hcl : cl ∈ guardedClauses i ds.length C) : cl ∈ orCNF ds := by
  rw [guardedClauses_mem_iff] at hcl
  obtain ⟨c, hc, rfl⟩ := hcl
  exact mem_orCNF_of_mem ds i C h c hc

/-- The guard block of `orCNF ds` consists of clauses of `orCNF ds`. -/
theorem guardPart_mem_orCNF (ds : List CNF) {cl : Clause} (h : cl ∈ guardPart ds) :
    cl ∈ orCNF ds := by
  rw [orCNF_eq_shape, orCNFShape]
  exact List.mem_cons_of_mem _ h

/-- **The disjunct driver emits only clauses of `orCNF`.**  For `ds[i] = some C`,
every clause of `guardedClauses i ds.length C` — the clause list whose
serialisations `disjunctOut ⟨i,true⟩ (shiftCNF ds.length C)` writes — lies in
`orCNF ds`. -/
theorem disjunct_driver_clauses_subset (ds : List CNF) (i : Nat) (C : CNF)
    (h : ds[i]? = some C) :
    ∀ cl ∈ guardedClauses i ds.length C, cl ∈ orCNF ds :=
  fun _ hcl => guard_mem_orCNF ds i C h hcl

/-! ## Clause count -/

/-- On a `range`, `getD` returns the actual entry, so the lengths line up with the
disjuncts' lengths. -/
theorem map_getD_range_length (ds : List CNF) :
    (List.range ds.length).map (fun i => (ds.getD i []).length) = ds.map List.length := by
  induction ds with
  | nil => rfl
  | cons C ds ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      rw [show ((C :: ds).getD 0 []).length = List.length C from rfl]
      rw [show List.map ((fun i => ((C :: ds).getD i []).length) ∘ Nat.succ)
              (List.range ds.length)
            = List.map (fun i => (ds.getD i []).length) (List.range ds.length) from by
        apply List.map_congr_left
        intro i _
        show ((C :: ds).getD (i + 1) []).length = (ds.getD i []).length
        rw [List.getD_cons_succ]]
      rw [ih]
      rfl

/-- **Clause count of the disjunction.**  One big clause, plus one guard clause per
clause of each disjunct. -/
theorem orCNF_length (ds : List CNF) :
    (orCNF ds).length = 1 + (ds.map List.length).sum := by
  rw [orCNF_eq_shape, orCNFShape, guardPart, bigClause, List.length_cons,
    List.length_flatMap]
  have h : (List.range ds.length).map
      (fun i => (guardedClauses i ds.length (ds.getD i [])).length)
      = ds.map List.length := by
    rw [show (fun i => (guardedClauses i ds.length (ds.getD i [])).length)
          = (fun i => (ds.getD i []).length) from
        funext (fun i => guard_guardedClauses_length i ds.length (ds.getD i []))]
    exact map_getD_range_length ds
  rw [h]
  exact Nat.add_comm _ _

/-- Clause count when the disjuncts are the image of a `range`. -/
theorem orCNF_length_range (n : Nat) (f : Nat → CNF) :
    (orCNF ((List.range n).map f)).length
      = 1 + ((List.range n).map (fun i => (f i).length)).sum := by
  rw [orCNF_length, List.map_map]
  congr 1

/-! ## The big clause of `CNFBig` -/

/-- `bigLits B` is the big clause of any disjunction with `B + 1` disjuncts. -/
theorem bigLits_eq_bigClause (ds : List CNF) (B : Nat) (h : ds.length = B + 1) :
    bigLits B = bigClause ds := by
  unfold bigLits bigClause
  rw [h]

/-- The big clause `(y_0 ∨ … ∨ y_B)` is a clause of `orCNF ds` whenever `ds` has
`B + 1` disjuncts.  Pure re-derivation of `PVNP.CNFBig.bigLits_mem_orCNF`. -/
theorem bigLits_mem_orCNF_of_length (ds : List CNF) (B : Nat) (h : ds.length = B + 1) :
    bigLits B ∈ orCNF ds := by
  rw [bigLits_eq_bigClause ds B h]
  exact bigClause_mem_orCNF ds

/-! ## Fresh selector variables -/

/-- The literals of a shifted clause have variables at least the shift. -/
theorem shiftCNF_var_ge {k : Nat} {C : CNF} {cl : Clause} {l : Lit}
    (hcl : cl ∈ shiftCNF k C) (hl : l ∈ cl) : k ≤ l.var := by
  rw [mem_shiftCNF_iff] at hcl
  obtain ⟨c, _, rfl⟩ := hcl
  rw [List.mem_map] at hl
  obtain ⟨l0, _, rfl⟩ := hl
  exact Nat.le_add_left k l0.var

/-- Every literal of a guard clause is the negated selector `¬y_i`, or a shifted
input literal (variable at least the selector block size `m`). -/
theorem guardedClauses_lit_cases {i m : Nat} {C : CNF} {cl : Clause} {l : Lit}
    (hcl : cl ∈ guardedClauses i m C) (hl : l ∈ cl) :
    l = (⟨i, false⟩ : Lit) ∨ m ≤ l.var := by
  rw [guardedClauses_mem_iff] at hcl
  obtain ⟨c, hc, rfl⟩ := hcl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact Or.inl rfl
  · exact Or.inr (shiftCNF_var_ge hc hl)

/-- **Freshness of the selectors.**  A selector variable `i < m` is never the
variable of a literal of a shifted input clause: shifted variables are `≥ m`. -/
theorem selector_var_ne_shifted {m : Nat} {C : CNF} {cl : Clause} {l : Lit}
    (hcl : cl ∈ shiftCNF m C) (hl : l ∈ cl) {i : Nat} (hi : i < m) : l.var ≠ i :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (shiftCNF_var_ge hcl hl))

/-- **Every guard clause of `orCNF ds`** consists of one negated selector
`¬y_i` (`i < ds.length`) together with shifted input literals (`var ≥ ds.length`). -/
theorem guard_clause_vars {ds : List CNF} {cl : Clause} (hcl : cl ∈ guardPart ds) :
    ∃ i, i < ds.length ∧ (⟨i, false⟩ : Lit) ∈ cl ∧
      ∀ l ∈ cl, l = (⟨i, false⟩ : Lit) ∨ ds.length ≤ l.var := by
  unfold guardPart at hcl
  rw [List.mem_flatMap] at hcl
  obtain ⟨i, hi, hcli⟩ := hcl
  have hi' : i < ds.length := List.mem_range.mp hi
  rw [guardedClauses_mem_iff] at hcli
  obtain ⟨c, hc, rfl⟩ := hcli
  refine ⟨i, hi', List.mem_cons_self .., fun l hl => ?_⟩
  rcases List.mem_cons.mp hl with rfl | hl
  · exact Or.inl rfl
  · exact Or.inr (shiftCNF_var_ge (k := ds.length) (C := ds.getD i []) hc hl)

/-- The big clause uses only positive selectors, so no guard clause equals it. -/
theorem guard_clause_ne_bigClause {ds : List CNF} {cl : Clause}
    (hcl : cl ∈ guardPart ds) : cl ≠ bigClause ds := by
  intro heq
  obtain ⟨i, _, hhead, _⟩ := guard_clause_vars hcl
  rw [heq] at hhead
  have hp : (⟨i, false⟩ : Lit).pos = true := (mem_bigClause hhead).1
  exact Bool.false_ne_true hp

/-! ## Axiom footprints -/

#print axioms orCNF_eq_shape
#print axioms mem_orCNF_shape_iff
#print axioms perm_orCNF_shape
#print axioms perm_orCNF_guard_append_big
#print axioms orCNF_eq_cons
#print axioms mem_orCNF_iff
#print axioms mem_orCNF_iff_getElem
#print axioms guard_mem_orCNF
#print axioms disjunct_driver_clauses_subset
#print axioms orCNF_length
#print axioms bigLits_eq_bigClause
#print axioms bigLits_mem_orCNF_of_length
#print axioms selector_var_ne_shifted
#print axioms guard_clause_vars

end PVNP
