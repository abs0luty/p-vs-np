/-
Cook–Levin at the language level, over netlists.

What this file proves
---------------------
`cookLevin_net`:

    InNP L → ∃ cnf : BinStr → CNF, ∀ x, L x ↔ SAT (cnf x)

for *every* language `L`, with **no** extra hypothesis — no `MachineToCircuit`
(as in `PVNP.CookLevin`), and no padding-invariance hypothesis on the verifier
(as in `PVNP.CookLevinNet.exists_padded_sat_iff`).

How the two documented obstructions are removed
-----------------------------------------------
`PVNP.CookLevinNet` encodes a verifier run on a *pair* `(x, w)` as
`padCNF M c deg B x`, whose satisfiability is

    ∃ w, w.length = B x ∧ V x w = true        (`padCNF_sat_iff`),

i.e. witnesses of length **exactly** `B x`, with the input `x` pinned by unit
clauses.  Two things stand between that and `InNP`:

* **The existential witness bound is `≤`, not `=`.**  `InNP` supplies
  `∃ w, |w| ≤ c * (|x| + 1) ^ deg`, and `V` need not be invariant under
  appending padding, so a *single* exact-length `padCNF` cannot be used.
  We take a selector-guarded **disjunction** (`orCNF`) of the exact-length
  encodings for `ℓ = 0, 1, …, c * (|x| + 1) ^ deg`.  A disjunction of CNFs is
  itself a CNF: one fresh selector per disjunct, `(¬yᵢ ∨ c)` for each clause `c`
  of the `i`-th formula, and one clause `(y₀ ∨ … ∨ y_{m-1})`
  (`orCNF_sat_iff`).  This is size-polynomial (one factor of the witness bound)
  and needs no padding hypothesis.

* **The input bits must be pinned.**  Each disjunct is a `padCNF`, which pins
  the `x`-block with unit clauses; the witness block stays free.  So the pinned
  input is the same `x` in every disjunct, and the witnesses range over all
  lengths `≤ B x`.

The equivalence is then a two-line rewrite (`witness_iff_SAT_witnessLenCNF`)
followed by the `InNP` hypothesis (`cookLevin_net`).

What is *not* proved: the named obligation
-----------------------------------------
`cookLevin_net_karp_conditional` produces the family explicitly and proves the
equivalence unconditionally, and shows that the family is a Karp reduction as
soon as the named obligation `CookLevinObligation` holds:

* `CNFPolySize` — polynomially many clauses.  `exactWitnessCNF_length_le` gives
  the unconditional per-disjunct bound `≤ 3 * (#gates) + 1 + |x|`, and
  `tseitinNet_length_le` the underlying `≤ 3 * #gates + 1`.  What is missing is
  a polynomial bound on the *total* gate-list length: `tapeNetlist2_numGates_poly`
  bounds `numGates` (non-input gates), while `tseitinNet` emits a clause block
  per gate *including* the `Gate.inp` leaves, and the library has no bound on
  the number of input leaves.  Then one factor of `B x + 1` from the disjunction
  remains to be absorbed.
* `CNFMapPolyTime` — a `Machine 1` that emits the serialised CNF.  The
  constructive `tapeNetlist2` is available, but no machine is built for it here.

Comparison with the formula-based route
---------------------------------------
`PVNP.CookLevin.MachineToCircuit` asks for a fanout-free `Circuit` family and is
still open; `formulaRoute_conditional` shows it would also give the same
language-level conclusion.  The netlist construction avoids it because a
`Netlist` is a DAG and the tableau needs shared subcircuits; `CookLevinNet`
already proves the netlist analogue `MachineToCircuitNet` unconditionally.

No `sorry`, no new `axiom`, no `native_decide`.
-/

import PVNP.CookLevinNet

namespace PVNP

open Tseitin
open TseitinNet

/-! ## Shifting CNF variables -/

/-- Shift every variable index of a CNF up by `k`. -/
def shiftCNF (k : Nat) (C : CNF) : CNF :=
  C.map (fun cl => cl.map (fun l => ⟨l.var + k, l.pos⟩))

theorem Clause.sat_shift_down (k : Nat) (s s' : Nat → Bool) (c : Clause)
    (h : ∀ v, s' v = s (v + k))
    (hc : Clause.sat s (c.map (fun l => ⟨l.var + k, l.pos⟩))) :
    Clause.sat s' c := by
  obtain ⟨l', hl', he⟩ := hc
  rw [List.mem_map] at hl'
  obtain ⟨l, hl, rfl⟩ := hl'
  refine ⟨l, hl, ?_⟩
  have hh := h l.var
  cases l with
  | mk v p =>
      cases p <;> simp only [Lit.eval] at he ⊢ <;> (rw [hh]; exact he)

theorem CNF.sat_shift_down (k : Nat) (C : CNF) (s s' : Nat → Bool)
    (h : ∀ v, s' v = s (v + k)) (hs : CNF.sat s (shiftCNF k C)) :
    CNF.sat s' C := by
  intro c hc
  exact Clause.sat_shift_down k s s' c h
    (hs _ (List.mem_map.mpr ⟨c, hc, rfl⟩))

theorem CNF.sat_shift_up (k : Nat) (C : CNF) (s s' : Nat → Bool)
    (h : ∀ v, s' (v + k) = s v) (hs : CNF.sat s C) :
    CNF.sat s' (shiftCNF k C) := by
  intro c' hc'
  rw [shiftCNF, List.mem_map] at hc'
  obtain ⟨c, hc, rfl⟩ := hc'
  obtain ⟨l, hl, he⟩ := hs c hc
  refine ⟨⟨l.var + k, l.pos⟩, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
  have hh := h l.var
  cases l with
  | mk v p =>
      cases p <;> simp only [Lit.eval] at he ⊢ <;> (rw [hh]; exact he)

/-- Shifting all variables preserves satisfiability. -/
theorem sat_shiftCNF (k : Nat) (C : CNF) : SAT (shiftCNF k C) ↔ SAT C := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨fun v => s (v + k),
      CNF.sat_shift_down k C s (fun v => s (v + k)) (fun v => rfl) hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨fun v => if k ≤ v then s (v - k) else false, ?_⟩
    refine CNF.sat_shift_up k C s _ (fun v => ?_) hs
    rw [ite_eq_left (Nat.le_add_left k v), Nat.add_sub_cancel]

/-! ## Disjunction of CNFs -/

/-- Clause `i` guarded by the negated selector variable `i`, with the formula's
variables shifted past the selector block. -/
def guardedClauses (i m : Nat) (C : CNF) : CNF :=
  (shiftCNF m C).map (fun cl => ⟨i, false⟩ :: cl)

/-- Selector-guarded disjunction: satisfiable iff some disjunct is. -/
def orCNF (ds : List CNF) : CNF :=
  [(List.range ds.length).map (fun i => ⟨i, true⟩)] ++
    (List.range ds.length).flatMap (fun i =>
      match ds[i]? with
      | some C => guardedClauses i ds.length C
      | none => [])

theorem mem_orCNF_of_mem (ds : List CNF) (i : Nat) (C : CNF) (h : ds[i]? = some C)
    (cl : Clause) (hcl : cl ∈ shiftCNF ds.length C) :
    (⟨i, false⟩ :: cl) ∈ orCNF ds := by
  have hi : i ∈ List.range ds.length := by
    rw [List.mem_range]; exact (List.getElem?_eq_some_iff.mp h).1
  unfold orCNF
  rw [List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨i, hi, ?_⟩
  rw [h]
  exact List.mem_map.mpr ⟨cl, hcl, rfl⟩

/-- **The disjunction lemma.**  A selector-guarded disjunction of CNFs is
satisfiable exactly when one of the disjuncts is. -/
theorem orCNF_sat_iff (ds : List CNF) :
    SAT (orCNF ds) ↔ ∃ C ∈ ds, SAT C := by
  constructor
  · rintro ⟨s, hs⟩
    have hbig : Clause.sat s ((List.range ds.length).map (fun i => ⟨i, true⟩)) :=
      hs _ (by unfold orCNF; rw [List.mem_append]; left; simp)
    obtain ⟨l, hl, he⟩ := hbig
    rw [List.mem_map] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    rw [List.mem_range] at hi
    have hget : ds[i]? = some ds[i] := List.getElem?_eq_getElem hi
    have hsi : s i = true := by simpa [Lit.eval] using he
    refine ⟨ds[i], List.mem_iff_getElem?.mpr ⟨i, hget⟩, ?_⟩
    have hshift : CNF.sat s (shiftCNF ds.length ds[i]) := by
      intro cl hcl
      have hg : (⟨i, false⟩ :: cl) ∈ orCNF ds := mem_orCNF_of_mem ds i ds[i] hget cl hcl
      obtain ⟨l, hl, hev⟩ := hs _ hg
      rw [List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp [Lit.eval, hsi] at hev
      · exact ⟨l, hl, hev⟩
    exact (sat_shiftCNF ds.length ds[i]).mp ⟨s, hshift⟩
  · rintro ⟨C, hCmem, ⟨s, hs⟩⟩
    obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hCmem
    have hi : i < ds.length := (List.getElem?_eq_some_iff.mp hget).1
    let s' : Nat → Bool := fun v => if ds.length ≤ v then s (v - ds.length)
      else if v = i then true else false
    have hshift : CNF.sat s' (shiftCNF ds.length C) := by
      refine CNF.sat_shift_up ds.length C s s' (fun v => ?_) hs
      show (if ds.length ≤ v + ds.length then s (v + ds.length - ds.length)
        else if v + ds.length = i then true else false) = s v
      rw [ite_eq_left (by omega), Nat.add_sub_cancel]
    refine ⟨s', ?_⟩
    intro cl hcl
    unfold orCNF at hcl
    rw [List.mem_append] at hcl
    rcases hcl with hcl | hcl
    · rw [List.mem_singleton] at hcl
      subst hcl
      refine ⟨⟨i, true⟩, ?_, ?_⟩
      · rw [List.mem_map]
        exact ⟨i, by rw [List.mem_range]; exact hi, rfl⟩
      · simp only [Lit.eval]
        show (if ds.length ≤ i then s (i - ds.length) else if i = i then true else false) = true
        rw [ite_eq_right (by omega), ite_eq_left rfl]
    · rw [List.mem_flatMap] at hcl
      obtain ⟨j, hj, hclj⟩ := hcl
      rw [List.mem_range] at hj
      have hgj : ds[j]? = some ds[j] := List.getElem?_eq_getElem hj
      rw [hgj] at hclj
      unfold guardedClauses at hclj
      rw [List.mem_map] at hclj
      obtain ⟨cl0, hcl0, rfl⟩ := hclj
      by_cases hji : j = i
      · subst hji
        have hCj : ds[j] = C := Option.some.inj (hgj.symm.trans hget)
        rw [← hCj] at hshift
        obtain ⟨l, hl, hev⟩ := hshift cl0 hcl0
        exact ⟨l, by rw [List.mem_cons]; exact Or.inr hl, hev⟩
      · refine ⟨⟨j, false⟩, ?_, ?_⟩
        · rw [List.mem_cons]; exact Or.inl rfl
        · simp only [Lit.eval]
          have : s' j = false := by
            show (if ds.length ≤ j then s (j - ds.length)
              else if j = i then true else false) = false
            rw [ite_eq_right (by omega), ite_eq_right hji]
          simp [this]

/-! ## The CNF family for a poly-time verifier -/

/-- The witness-length polynomial supplied by `InNP`. -/
def witnessBound (cW degW : Nat) (x : BinStr) : Nat := cW * (x.length + 1) ^ degW

/-- The padded encoding with exactly `ℓ` free witness cells. -/
def exactWitnessCNF (M : Machine 2) (cT degT : Nat) (x : BinStr) (ℓ : Nat) : CNF :=
  padCNF M cT degT (fun _ => ℓ) x

/-- The CNF family: the selector-guarded disjunction of the exact-length
encodings, over all `ℓ ≤ B x`. -/
def witnessLenCNF (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat) (x : BinStr) : CNF :=
  orCNF ((List.range (B x + 1)).map (fun ℓ => exactWitnessCNF M cT degT x ℓ))

/-- `tseitinNet` emits at most three clauses per gate. -/
theorem gateClauses_length_le (n j : Nat) (g : Gate) : (gateClauses n j g).length ≤ 3 := by
  cases g <;> simp [gateClauses]

theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (K : Nat)
    (hf : ∀ a ∈ l, (f a).length ≤ K) : (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := hf a (by simp)
      have h2 : (l.flatMap f).length ≤ l.length * K :=
        ih (fun b hb => hf b (by simp [hb]))
      omega

/-- `tseitinNet` emits at most `3 * #gates + 1` clauses. -/
theorem tseitinNet_length_le (N : Netlist) :
    (tseitinNet N).length ≤ 3 * N.gates.length + 1 := by
  unfold tseitinNet
  rw [List.length_append]
  have hflat :
      ((List.range N.gates.length).flatMap (fun j =>
        match N.gates[j]? with
        | some g => gateClauses N.gates.length j g
        | none => [])).length ≤ 3 * N.gates.length := by
    have h := flatMap_length_le (List.range N.gates.length)
      (fun j => match N.gates[j]? with
        | some g => gateClauses N.gates.length j g
        | none => []) 3 (by
          intro j hj
          rw [List.mem_range] at hj
          cases hh : N.gates[j]? with
          | none => simp
          | some g => simpa using gateClauses_length_le N.gates.length j g)
    rw [List.length_range, Nat.mul_comm] at h
    exact h
  have hone : ([[⟨N.gates.length - 1, true⟩]] : CNF).length = 1 := rfl
  rw [hone]
  exact Nat.add_le_add_right hflat 1

/-- Unconditional clause bound of one exact-length encoding (pinning clauses
included). -/
theorem exactWitnessCNF_length_le (M : Machine 2) (cT degT : Nat) (x : BinStr) (ℓ : Nat) :
    (exactWitnessCNF M cT degT x ℓ).length
      ≤ 3 * (padNet M cT degT (fun _ => ℓ) x).gates.length + 1 + x.length := by
  unfold exactWitnessCNF padCNF pinnedCNF pinInputs
  rw [List.length_append]
  have h1 := tseitinNet_length_le (padNet M cT degT (fun _ => ℓ) x)
  have h2 :
      ((List.range x.length).map (fun i =>
        [Lit.mk ((padNet M cT degT (fun _ => ℓ) x).gates.length + i) (bitOf x i)])).length
        = x.length := by simp
  omega

/-- The exact-length encoding is satisfiable exactly on the length-`ℓ`
witnesses accepted by `V`. -/
theorem exactWitnessCNF_sat_iff {M : Machine 2} {cT degT : Nat}
    {V : BinStr → BinStr → Bool} (habs : Absorbing M)
    (hbound : ∀ args : Fin 2 → BinStr, ∃ t : Nat,
      t ≤ cT * (((args 0).length + (args 1).length) + 1) ^ degT ∧
      M.isHalt (run M t (startCfg M args)).state = true ∧
      M.accept (run M t (startCfg M args)).state = V (args 0) (args 1))
    (x : BinStr) (ℓ : Nat) :
    SAT (exactWitnessCNF M cT degT x ℓ) ↔
      ∃ w : BinStr, w.length = ℓ ∧ V x w = true := by
  unfold exactWitnessCNF
  constructor
  · intro h
    obtain ⟨w, hw, hacc⟩ := (padCNF_sat_iff M cT degT (fun _ => ℓ) x).mp h
    exact ⟨w, hw, by rw [← acceptFn_eq M V cT degT habs hbound x w]; exact hacc⟩
  · rintro ⟨w, hw, hv⟩
    exact (padCNF_sat_iff M cT degT (fun _ => ℓ) x).mpr
      ⟨w, hw, by rw [acceptFn_eq M V cT degT habs hbound x w]; exact hv⟩

/-- **Witness length ↦ disjunction.**  The existential witness condition of
`InNP` is equivalent to satisfiability of the family.  The length is chosen by
the disjunction, so no padding-invariance of `V` is used; each disjunct pins the
`x`-block, so the input is fixed. -/
theorem witness_iff_SAT_witnessLenCNF {M : Machine 2} {cT degT : Nat}
    {V : BinStr → BinStr → Bool} (habs : Absorbing M)
    (hbound : ∀ args : Fin 2 → BinStr, ∃ t : Nat,
      t ≤ cT * (((args 0).length + (args 1).length) + 1) ^ degT ∧
      M.isHalt (run M t (startCfg M args)).state = true ∧
      M.accept (run M t (startCfg M args)).state = V (args 0) (args 1))
    (B : BinStr → Nat) (x : BinStr) :
    (∃ w : BinStr, w.length ≤ B x ∧ V x w = true) ↔
      SAT (witnessLenCNF M cT degT B x) := by
  unfold witnessLenCNF
  rw [orCNF_sat_iff]
  constructor
  · rintro ⟨w, hw, hv⟩
    refine ⟨exactWitnessCNF M cT degT x w.length, ?_, ?_⟩
    · rw [List.mem_map]
      exact ⟨w.length, by rw [List.mem_range]; omega, rfl⟩
    · exact (exactWitnessCNF_sat_iff habs hbound x w.length).mpr ⟨w, rfl, hv⟩
  · rintro ⟨C, hCmem, hCsat⟩
    rw [List.mem_map] at hCmem
    obtain ⟨ℓ, hℓ, rfl⟩ := hCmem
    rw [List.mem_range] at hℓ
    obtain ⟨w, hw, hv⟩ := (exactWitnessCNF_sat_iff habs hbound x ℓ).mp hCsat
    exact ⟨w, by omega, hv⟩

/-- **Cook–Levin over netlists, language level.**  Every language in `NP` has a
netlist-CNF family satisfiable exactly on its members.  No `MachineToCircuit`
and no padding hypothesis. -/
theorem cookLevin_net (L : Language) (h : InNP L) :
    ∃ cnf : BinStr → CNF, ∀ x : BinStr, L x ↔ SAT (cnf x) := by
  obtain ⟨V, hV, degW, cW, hmem⟩ := h
  obtain ⟨M, degT, cT, habs, hbound⟩ := hV
  refine ⟨fun x => witnessLenCNF M cT degT (witnessBound cW degW) x, fun x => ?_⟩
  rw [← witness_iff_SAT_witnessLenCNF habs hbound (witnessBound cW degW) x]
  exact hmem x

/-! ## The transducers: polynomial time over words -/

namespace Tape

/-- The work tape as a binary word: the cells left of the head (leftmost first),
the head cell, then the cells to the right. -/
def content (t : Tape) : BinStr := t.left.reverse ++ [t.cell] ++ t.right

end Tape

/-- A `Machine 1` computes the word function `f` in polynomial time: on input
`x` it halts within `c * (|x| + 1) ^ deg` steps with `f x` on its work tape. -/
def PolyTimeWord (f : BinStr → BinStr) : Prop :=
  ∃ (M : Machine 1) (deg c : Nat), Absorbing M ∧
    ∀ x : BinStr, ∃ t : Nat,
      t ≤ c * (x.length + 1) ^ deg ∧
      M.isHalt (run M t (startCfg M (fun _ : Fin 1 => x))).state = true ∧
      Tape.content (run M t (startCfg M (fun _ : Fin 1 => x))).work = f x

/-- The family `cnf` is computable in polynomial time under some serialisation
`CNF → BinStr`. -/
def CNFMapPolyTime (cnf : BinStr → CNF) : Prop :=
  ∃ ser : CNF → BinStr, PolyTimeWord (fun x => ser (cnf x))

/-- The family has polynomially many clauses. -/
def CNFPolySize (cnf : BinStr → CNF) : Prop :=
  ∃ a d : Nat, ∀ x : BinStr, (cnf x).length ≤ a * (x.length + 1) ^ d

/-- A Karp reduction from `L` to netlist SAT: a polynomial-time computable,
polynomial-size CNF family satisfying membership iff satisfiability. -/
def KarpReductionCNF (L : Language) : Prop :=
  ∃ cnf : BinStr → CNF,
    (∀ x : BinStr, L x ↔ SAT (cnf x)) ∧ CNFMapPolyTime cnf ∧ CNFPolySize cnf

/-- **Item 2, assembly.**  Any family with the equivalence and the two
computational facts is a Karp reduction. -/
theorem karpReductionCNF_of (L : Language) (cnf : BinStr → CNF)
    (heq : ∀ x, L x ↔ SAT (cnf x))
    (hcomp : CNFMapPolyTime cnf) (hpoly : CNFPolySize cnf) :
    KarpReductionCNF L :=
  ⟨cnf, heq, hcomp, hpoly⟩

/-- The explicit family constructed by `cookLevin_net`. -/
def verifierCNF (M : Machine 2) (cT degT cW degW : Nat) (x : BinStr) : CNF :=
  witnessLenCNF M cT degT (witnessBound cW degW) x

/-- **The residual obligation (item 2).**  This is exactly the machine-side half
of Cook–Levin: the explicit family is polynomial-time computable under a
serialisation and has polynomial size.  It is *not* proven here.  The
unconditional bounds above (`tseitinNet_length_le`, `exactWitnessCNF_length_le`)
reduce it to a polynomial bound on the *total* gate-list length of
`tapeNetlist2` (including `Gate.inp` leaves, which `tapeNetlist2_numGates_poly`
does not count) and to building the emitting `Machine 1`. -/
def CookLevinObligation (cnf : BinStr → CNF) : Prop :=
  CNFPolySize cnf ∧ CNFMapPolyTime cnf

theorem verifierCNF_sat_iff {M : Machine 2} {V : BinStr → BinStr → Bool}
    {cT degT cW degW : Nat} (habs : Absorbing M)
    (hbound : ∀ args : Fin 2 → BinStr, ∃ t : Nat,
      t ≤ cT * (((args 0).length + (args 1).length) + 1) ^ degT ∧
      M.isHalt (run M t (startCfg M args)).state = true ∧
      M.accept (run M t (startCfg M args)).state = V (args 0) (args 1))
    (L : Language)
    (hmem : ∀ x, L x ↔ ∃ w : BinStr, w.length ≤ witnessBound cW degW x ∧ V x w = true) :
    ∀ x, L x ↔ SAT (verifierCNF M cT degT cW degW x) := by
  intro x
  rw [hmem x]
  exact witness_iff_SAT_witnessLenCNF habs hbound (witnessBound cW degW) x

/-- **Item 2 (capstone, conditional).**  The family is produced unconditionally
and its equivalence is unconditional; it becomes a Karp reduction as soon as the
named obligation holds. -/
theorem cookLevin_net_karp_conditional (L : Language) (h : InNP L) :
    ∃ cnf : BinStr → CNF, (∀ x, L x ↔ SAT (cnf x)) ∧
      (CookLevinObligation cnf → KarpReductionCNF L) := by
  obtain ⟨V, hV, degW, cW, hmem⟩ := h
  obtain ⟨M, degT, cT, habs, hbound⟩ := hV
  refine ⟨verifierCNF M cT degT cW degW, ?_, ?_⟩
  · exact verifierCNF_sat_iff habs hbound L hmem
  · intro hobl
    exact ⟨verifierCNF M cT degT cW degW, verifierCNF_sat_iff habs hbound L hmem,
      hobl.2, hobl.1⟩

/-! ## Comparison with the formula-based route -/

/-- **Comparison with `PVNP.CookLevin`.**  The formula-based obligation
`MachineToCircuit` (a fanout-free `Circuit` family) would also give the
language-level conclusion, through `inNP_to_sat_of_machine_to_circuit`.  It is
still open; `cookLevin_net` reaches the same conclusion from `InNP` alone, using
netlists (`Netlist`, a DAG), whose shared subcircuits are exactly what the
tableau construction needs.  The netlist analogue `MachineToCircuitNet` is
proved unconditionally in `PVNP.CookLevinNet`. -/
theorem formulaRoute_conditional
    (L : Language) (V : BinStr → BinStr → Bool) (c deg : Nat)
    (hMC : MachineToCircuit V c deg)
    (hmem : ∀ x : BinStr, L x ↔
      ∃ w : BinStr, w.length ≤ c * (x.length + 1) ^ deg ∧ V x w = true) :
    ∃ cnf : BinStr → CNF, ∀ x : BinStr, L x ↔ SAT (cnf x) := by
  obtain ⟨cv, hcv⟩ := inNP_to_sat_of_machine_to_circuit L V c deg hMC hmem
  exact ⟨fun x => tseitin (cv.circuit x), hcv⟩

/-! ## Axiom footprints -/

#print axioms sat_shiftCNF
#print axioms orCNF_sat_iff
#print axioms tseitinNet_length_le
#print axioms exactWitnessCNF_sat_iff
#print axioms witness_iff_SAT_witnessLenCNF
#print axioms cookLevin_net
#print axioms cookLevin_net_karp_conditional
#print axioms formulaRoute_conditional

end PVNP
