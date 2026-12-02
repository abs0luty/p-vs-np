/-
Computation tableaux as circuits: the machine → circuit half of Cook–Levin.

What this file does
-------------------
Given a deterministic machine `M : Machine k`, input tuple `args : Fin k → BinStr`
and a step budget `T`, we encode a candidate run of length `T` as a fixed-width
bit string (a *tableau*: one row per configuration, `T+1` rows) and build a
`Tseitin.Circuit` that checks the three defining clauses of a run:

  * row `0` is `startCfg M args`;
  * every consecutive pair of rows is related by `stepCfg M`;
  * the final row is halting and accepting.

The main theorem `sat_iff_run` proves the full equivalence: the circuit is
satisfiable exactly when `M` halts accepting on `args` within `T` steps.
Soundness (`sat_imp_acceptsWithin`) shows that any satisfying assignment
decodes to a genuine run — the circuit's local transition checks force the
decoded rows to be the deterministic orbit of `startCfg M args`.  Completeness
(`tableau_complete`) shows that the induced assignment `encSigma cfg T` of an
accepting run satisfies every clause.

Layout
------
Witness bits are indexed by `bitIdx Q k T t f j = (t * (k+6) + f) * (Q+T+1) + j`
where `f` tags the field of a row and the slot count `Q+T+1` indexes a one-hot
vector or a work-tape content slot.  One-hot fields represent the control state,
each input head position, and the left/right work-tape lengths; raw bits
represent the work cell and the left/right work-tape contents.  A run of `T`
steps from a blank tape never moves a head more than `T` cells, so `T+1` slots
suffice for every field.

Why this is the real content
----------------------------
`PVNP.CookLevin` isolates `MachineToCircuit` — constructing a `CircVerifier`
for a verifier `V` directly from a machine.  This file supplies the tableau
construction for a *fixed* input tuple, which is one half of that obligation.
The remaining gap is discussed in the report notes and at the end of the file:
the tableau takes the run itself as the witness, so the resulting circuit family
is indexed by both `x` and the verifier's witness rather than by `x` alone.
-/

import PVNP.Complexity
import PVNP.Tseitin

namespace PVNP

open Tseitin

namespace Tableau

/-! ## Circuit combinators

Core Lean has no literal circuit node, so constant circuits are built from a
dummy input variable `0`.  They are semantically constant; the dummy variable is
only ever input `0`, which lies below every tableau witness length because a row
is at least one bit wide. -/

/-- Constant-true circuit (mentions input `0` only). -/
def mkTrue : Circuit := .or (.inp 0) (.not (.inp 0))

/-- Constant-false circuit (mentions input `0` only). -/
def mkFalse : Circuit := .and (.inp 0) (.not (.inp 0))

/-- A circuit literal for a concrete Boolean. -/
def mkLit (b : Bool) : Circuit := if b then mkTrue else mkFalse

/-- Binary conjunction. -/
def mkAnd (a b : Circuit) : Circuit := .and a b

/-- Binary disjunction. -/
def mkOr (a b : Circuit) : Circuit := .or a b

/-- Conjunction of a list of circuits. -/
def mkAll : List Circuit → Circuit
  | [] => mkTrue
  | C :: Cs => .and C (mkAll Cs)

/-- Disjunction of a list of circuits. -/
def mkAny : List Circuit → Circuit
  | [] => mkFalse
  | C :: Cs => .or C (mkAny Cs)

/-- Exclusive or. -/
def mkXor (a b : Circuit) : Circuit :=
  .or (.and a (.not b)) (.and (.not a) b)

/-- Boolean equality of two circuits. -/
def mkEq (a b : Circuit) : Circuit := .not (mkXor a b)

/-- Implication. -/
def mkImp (a b : Circuit) : Circuit := .or (.not a) b

@[simp] theorem eval_mkTrue (σ : Nat → Bool) : Circuit.eval σ mkTrue = true := by
  cases h : σ 0 <;> simp [mkTrue, Circuit.eval, h]

@[simp] theorem eval_mkFalse (σ : Nat → Bool) : Circuit.eval σ mkFalse = false := by
  cases h : σ 0 <;> simp [mkFalse, Circuit.eval, h]

@[simp] theorem eval_mkLit (σ : Nat → Bool) (b : Bool) :
    Circuit.eval σ (mkLit b) = b := by
  cases b <;> simp [mkLit]

theorem eval_mkAll (σ : Nat → Bool) : ∀ L : List Circuit,
    Circuit.eval σ (mkAll L) = L.all (fun C => Circuit.eval σ C)
  | [] => by simp [mkAll]
  | C :: Cs => by
      simp [mkAll, List.all_cons, eval_mkAll σ Cs, Circuit.eval]

theorem eval_mkAny (σ : Nat → Bool) : ∀ L : List Circuit,
    Circuit.eval σ (mkAny L) = L.any (fun C => Circuit.eval σ C)
  | [] => by simp [mkAny]
  | C :: Cs => by
      simp [mkAny, List.any_cons, eval_mkAny σ Cs, Circuit.eval]


theorem eval_mkAll_iff (σ : Nat → Bool) (L : List Circuit) :
    Circuit.eval σ (mkAll L) = true ↔ ∀ C, C ∈ L → Circuit.eval σ C = true := by
  rw [eval_mkAll, List.all_eq_true]
@[simp] theorem eval_inp (σ : Nat → Bool) (i : Nat) : Circuit.eval σ (.inp i) = σ i := rfl

@[simp] theorem eval_mkAnd (σ : Nat → Bool) (a b : Circuit) :
    Circuit.eval σ (mkAnd a b) = (Circuit.eval σ a && Circuit.eval σ b) := rfl

@[simp] theorem eval_mkAll_nil (σ : Nat → Bool) : Circuit.eval σ (mkAll []) = true := by
  simp [mkAll]

@[simp] theorem eval_mkAll_cons (σ : Nat → Bool) (c : Circuit) (cs : List Circuit) :
    Circuit.eval σ (mkAll (c :: cs)) = true ↔
      Circuit.eval σ c = true ∧ Circuit.eval σ (mkAll cs) = true := by
  simp [mkAll, Circuit.eval]

@[simp] theorem eval_mkAll_append (σ : Nat → Bool) (a b : List Circuit) :
    Circuit.eval σ (mkAll (a ++ b)) = true ↔
      Circuit.eval σ (mkAll a) = true ∧ Circuit.eval σ (mkAll b) = true := by
  rw [eval_mkAll_iff, eval_mkAll_iff, eval_mkAll_iff]
  constructor
  · intro h
    exact ⟨fun C hC => h C (List.mem_append.mpr (Or.inl hC)),
           fun C hC => h C (List.mem_append.mpr (Or.inr hC))⟩
  · rintro ⟨h1, h2⟩ C hC
    rcases List.mem_append.mp hC with hC | hC
    · exact h1 C hC
    · exact h2 C hC

@[simp] theorem eval_mkAll_map (σ : Nat → Bool) {α : Type} (l : List α)
    (f : α → Circuit) :
    Circuit.eval σ (mkAll (l.map f)) = true ↔ ∀ a, a ∈ l → Circuit.eval σ (f a) = true := by
  rw [eval_mkAll_iff]
  constructor
  · intro h a ha; exact h (f a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro h C hC; rw [List.mem_map] at hC; obtain ⟨a, ha, rfl⟩ := hC; exact h a ha

@[simp] theorem eval_mkAll_flatMap (σ : Nat → Bool) {α : Type} (l : List α)
    (f : α → List Circuit) :
    Circuit.eval σ (mkAll (l.flatMap f)) = true ↔
      ∀ a, a ∈ l → Circuit.eval σ (mkAll (f a)) = true := by
  rw [eval_mkAll_iff]
  constructor
  · intro h a ha
    rw [eval_mkAll_iff]
    intro C hC
    exact h C (List.mem_flatMap.mpr ⟨a, ha, hC⟩)
  · intro h C hC
    rw [List.mem_flatMap] at hC
    obtain ⟨a, ha, hC⟩ := hC
    exact (eval_mkAll_iff σ (f a)).mp (h a ha) C hC


theorem eval_mkAny_iff (σ : Nat → Bool) (L : List Circuit) :
    Circuit.eval σ (mkAny L) = true ↔ ∃ C, C ∈ L ∧ Circuit.eval σ C = true := by
  rw [eval_mkAny, List.any_eq_true]

@[simp] theorem eval_mkEq (σ : Nat → Bool) (a b : Circuit) :
    Circuit.eval σ (mkEq a b) = true ↔ Circuit.eval σ a = Circuit.eval σ b := by
  cases ha : Circuit.eval σ a <;> cases hb : Circuit.eval σ b <;>
    simp [mkEq, mkXor, Circuit.eval, ha, hb]

theorem eval_mkEq_false (σ : Nat → Bool) (a b : Circuit) :
    Circuit.eval σ (mkEq a b) = false ↔ Circuit.eval σ a ≠ Circuit.eval σ b := by
  constructor
  · intro h he
    have := (eval_mkEq σ a b).mpr he
    rw [this] at h
    exact Bool.noConfusion h
  · intro h
    cases ha : Circuit.eval σ a <;> cases hb : Circuit.eval σ b <;>
      simp_all [mkEq, mkXor, Circuit.eval]

theorem eval_mkImp (σ : Nat → Bool) (a b : Circuit) :
    Circuit.eval σ (mkImp a b) = true ↔
      (Circuit.eval σ a = true → Circuit.eval σ b = true) := by
  cases ha : Circuit.eval σ a <;> cases hb : Circuit.eval σ b <;>
    simp [mkImp, Circuit.eval, ha, hb]

/-! ## A recursive enumeration of read patterns

`Option Bool` has three values; enumerate `Fin k → Option Bool` by repeatedly
extending a function on `Fin k` with one of the three values. -/

/-- Extend `g : Fin n → α` by a new value at position `0`, shifting the rest. -/
def consFin {α : Type} {n : Nat} (a : α) (g : Fin n → α) : Fin (n + 1) → α :=
  fun i => if h : i.1 = 0 then a else g ⟨i.1 - 1, by omega⟩

theorem consFin_zero {α : Type} {n : Nat} (a : α) (g : Fin n → α) :
    consFin a g 0 = a := by
  unfold consFin
  simp

theorem consFin_succ {α : Type} {n : Nat} (a : α) (g : Fin n → α) (j : Fin n) :
    consFin a g ⟨j.1 + 1, by omega⟩ = g j := by
  unfold consFin
  have h : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)).1 ≠ 0 := by simp
  rw [dif_neg h]
  congr 1

/-- All read patterns on `k` read-only tapes. -/
def allReads : (k : Nat) → List (Fin k → Option Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
      (allReads k).flatMap (fun g =>
        [consFin Option.none g, consFin (some false) g, consFin (some true) g])

theorem mem_allReads (k : Nat) (σ : Fin k → Option Bool) : σ ∈ allReads k := by
  induction k with
  | zero =>
      simp only [allReads, List.mem_singleton]
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      simp only [allReads, List.mem_flatMap]
      let g : Fin k → Option Bool := fun j => σ ⟨j.1 + 1, by omega⟩
      refine ⟨g, ih g, ?_⟩
      have hmem : consFin (σ 0) g ∈
          [consFin Option.none g, consFin (some false) g, consFin (some true) g] := by
        cases hv : σ 0 with
        | none => simp [hv]
        | some b => cases b <;> simp [hv]
      have heq : consFin (σ 0) g = σ := by
        funext i
        cases i using Fin.cases with
        | zero => simp [consFin_zero]
        | succ j =>
            have hj : j.succ = (⟨j.1 + 1, by omega⟩ : Fin (k + 1)) := rfl
            rw [hj, consFin_succ]
      rw [← heq]
      exact hmem

/-! ## Row layout

A witness bit is `bitIdx Q k T t f j = (t * fieldCount k + f) * slotCount Q T + j`.
The field tag `f` selects a component of row `t`; `j` selects a slot inside the
one-hot vector or content array of that component.  We use a single slot count
`Q + T + 1`, large enough for the state one-hot (`Q` slots) and for every other
one-hot/contents field (`T + 1` slots). -/

/-- Number of slots in every field of a row. -/
def slotCount (Q T : Nat) : Nat := Q + T + 1

/-- Number of fields in a row: state, `k` heads, left length, left contents,
work cell, right length, right contents. -/
def fieldCount (k : Nat) : Nat := k + 6

/-- Global witness-bit index of row `t`, field `f`, slot `j`. -/
def bitIdx (Q k T t f j : Nat) : Nat :=
  (t * fieldCount k + f) * slotCount Q T + j

theorem slotCount_pos (Q T : Nat) : 0 < slotCount Q T := by
  unfold slotCount; omega

theorem fieldCount_pos (k : Nat) : 0 < fieldCount k := by
  unfold fieldCount; omega

theorem bitIdx_mod (Q k T t f j : Nat) (hj : j < slotCount Q T) :
    bitIdx Q k T t f j % slotCount Q T = j := by
  unfold bitIdx
  rw [Nat.mul_comm (t * fieldCount k + f) (slotCount Q T)]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem bitIdx_divSlot (Q k T t f j : Nat) (hj : j < slotCount Q T) :
    bitIdx Q k T t f j / slotCount Q T = t * fieldCount k + f := by
  unfold bitIdx
  rw [Nat.mul_comm (t * fieldCount k + f) (slotCount Q T)]
  rw [Nat.mul_add_div (slotCount_pos Q T)]
  rw [Nat.div_eq_of_lt hj, Nat.add_zero]

theorem bitIdx_div_mod (Q k T t f j : Nat)
    (hj : j < slotCount Q T) (hf : f < fieldCount k) :
    (bitIdx Q k T t f j / slotCount Q T) % fieldCount k = f := by
  rw [bitIdx_divSlot Q k T t f j hj]
  rw [Nat.mul_comm t (fieldCount k)]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hf]

theorem bitIdx_div (Q k T t f j : Nat)
    (hj : j < slotCount Q T) (hf : f < fieldCount k) :
    bitIdx Q k T t f j / slotCount Q T / fieldCount k = t := by
  rw [bitIdx_divSlot Q k T t f j hj]
  rw [Nat.mul_comm t (fieldCount k)]
  rw [Nat.mul_add_div (fieldCount_pos k)]
  rw [Nat.div_eq_of_lt hf, Nat.add_zero]

/-- Index of the control state one-hot bit. -/
def iState (Q k T t j : Nat) : Nat := bitIdx Q k T t 0 j

/-- Index of input head `i`'s position one-hot bit. -/
def iHead (Q k T t i j : Nat) : Nat := bitIdx Q k T t (i + 1) j

/-- Index of the left work-tape length one-hot bit. -/
def iLeftLen (Q k T t j : Nat) : Nat := bitIdx Q k T t (k + 1) j

/-- Index of the left work-tape content bit. -/
def iLeftCont (Q k T t j : Nat) : Nat := bitIdx Q k T t (k + 2) j

/-- Index of the work cell bit. -/
def iCell (Q k T t : Nat) : Nat := bitIdx Q k T t (k + 3) 0

/-- Index of the right work-tape length one-hot bit. -/
def iRightLen (Q k T t j : Nat) : Nat := bitIdx Q k T t (k + 4) j

/-- Index of the right work-tape content bit. -/
def iRightCont (Q k T t j : Nat) : Nat := bitIdx Q k T t (k + 5) j

/-! ## Decoding one-hot fields -/

/-- The index of the (some) true bit of `f`, defaulting to `0` when there is
none.  Used only on rows whose one-hot fields have been constrained. -/
noncomputable def decOneHot (f : Nat → Bool) (n : Nat) (hn : 0 < n) : Fin n :=
  if h : ∃ i : Fin n, f i.1 = true then Classical.choose h else ⟨0, hn⟩

/-- A one-hot vector with its unique true bit at `i` decodes to `i`. -/
theorem decOneHot_of_unique {f : Nat → Bool} {n : Nat} (hn : 0 < n) {i : Fin n}
    (h : ∀ j : Fin n, f j.1 = true ↔ j = i) : decOneHot f n hn = i := by
  unfold decOneHot
  have hex : ∃ j : Fin n, f j.1 = true := ⟨i, (h i).mpr rfl⟩
  rw [dif_pos hex]
  apply Fin.ext
  have hspec := Classical.choose_spec hex
  have hci : Classical.choose hex = i := (h (Classical.choose hex)).mp hspec
  exact congrArg Fin.val hci

/-- When a true bit exists, the decoded index is one. -/
theorem decOneHot_spec {f : Nat → Bool} {n : Nat} (hn : 0 < n)
    (hex : ∃ i : Fin n, f i.1 = true) : f (decOneHot f n hn).1 = true := by
  unfold decOneHot
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-! ## Decoding a configuration row -/

/-- Decoded control state of row `t`. -/
noncomputable def decState (M : Machine k) (σ : Nat → Bool) (T t : Nat) : Fin M.Q :=
  decOneHot (fun j => σ (iState M.Q k T t j)) M.Q
    (Nat.zero_lt_of_lt M.start.2)

/-- Decoded position of input head `i` at row `t`. -/
noncomputable def decHead (M : Machine k) (σ : Nat → Bool) (T t : Nat)
    (i : Fin k) : Fin (slotCount M.Q T) :=
  decOneHot (fun j => σ (iHead M.Q k T t i.1 j)) (slotCount M.Q T)
    (slotCount_pos M.Q T)

/-- Decoded left work-tape length at row `t`. -/
noncomputable def decLeftLen (M : Machine k) (σ : Nat → Bool) (T t : Nat) :
    Fin (slotCount M.Q T) :=
  decOneHot (fun j => σ (iLeftLen M.Q k T t j)) (slotCount M.Q T)
    (slotCount_pos M.Q T)

/-- Decoded right work-tape length at row `t`. -/
noncomputable def decRightLen (M : Machine k) (σ : Nat → Bool) (T t : Nat) :
    Fin (slotCount M.Q T) :=
  decOneHot (fun j => σ (iRightLen M.Q k T t j)) (slotCount M.Q T)
    (slotCount_pos M.Q T)

/-- Contents read off the left work-tape field, all slots. -/
def decLeftCont (M : Machine k) (σ : Nat → Bool) (T t : Nat) : List Bool :=
  (List.range (slotCount M.Q T)).map (fun j => σ (iLeftCont M.Q k T t j))

/-- Contents read off the right work-tape field, all slots. -/
def decRightCont (M : Machine k) (σ : Nat → Bool) (T t : Nat) : List Bool :=
  (List.range (slotCount M.Q T)).map (fun j => σ (iRightCont M.Q k T t j))

/-- Decoded left work-tape part (head-first, exactly its length). -/
noncomputable def decLeft (M : Machine k) (σ : Nat → Bool) (T t : Nat) : List Bool :=
  (List.range (decLeftLen M σ T t).1).map (fun j => σ (iLeftCont M.Q k T t j))

/-- Decoded right work-tape part (exactly its length). -/
noncomputable def decRight (M : Machine k) (σ : Nat → Bool) (T t : Nat) : List Bool :=
  (List.range (decRightLen M σ T t).1).map (fun j => σ (iRightCont M.Q k T t j))

/-- Decoded work cell at row `t`. -/
def decCell (M : Machine k) (σ : Nat → Bool) (T t : Nat) : Bool :=
  σ (iCell M.Q k T t)

/-- Decoded work tape at row `t`. -/
noncomputable def decWork (M : Machine k) (σ : Nat → Bool) (T t : Nat) : Tape :=
  { left := decLeft M σ T t
    cell := decCell M σ T t
    right := decRight M σ T t }

/-- Decoded full configuration at row `t`, on input tuple `args`. -/
noncomputable def decRow (M : Machine k) (args : Fin k → BinStr) (σ : Nat → Bool)
    (T t : Nat) : Config k M :=
  { state := decState M σ T t
    inputs := fun i => ⟨args i, (decHead M σ T t i).1⟩
    work := decWork M σ T t }

/-! ## Encoding a tableau as a bit assignment

`encSigma M cfg T n` reads row `t`, field `f`, slot `j` off the index `n` and
returns the corresponding bit of `cfg t`.  It is used in the completeness
direction: the witness induced by a genuine run.  On the forward indices
`bitIdx Q k T t f j` (with valid `f`, `j`) it returns exactly the intended
field bit, which is what the lemmas below record. -/

/-- The bit assignment induced by a sequence of configurations. -/
noncomputable def encSigma (M : Machine k) (cfg : Nat → Config k M) (T n : Nat) : Bool :=
  let sc := slotCount M.Q T
  let fc := fieldCount k
  let j := n % sc
  let r := n / sc
  let t := r / fc
  let f := r % fc
  if _h0 : f = 0 then
    (if hj : j < M.Q then decide ((cfg t).state = ⟨j, hj⟩) else false)
  else if _h1 : f < k + 1 then
    (if hj : j < slotCount M.Q T then
       decide (((cfg t).inputs ⟨f - 1, by omega⟩).pos = j)
     else false)
  else if _h2 : f = k + 1 then
    (if hj : j < slotCount M.Q T then decide ((cfg t).work.left.length = j) else false)
  else if _h3 : f = k + 2 then
    (if hj : j < slotCount M.Q T then (cfg t).work.left[j]?.getD false else false)
  else if _h4 : f = k + 3 then
    (if j = 0 then (cfg t).work.cell else false)
  else if _h5 : f = k + 4 then
    (if hj : j < slotCount M.Q T then decide ((cfg t).work.right.length = j) else false)
  else
    (if hj : j < slotCount M.Q T then (cfg t).work.right[j]?.getD false else false)

/-! ### Field values of the induced assignment -/

theorem encSigma_state (M : Machine k) (cfg : Nat → Config k M) (T t j : Nat)
    (hjQ : j < M.Q) (hjsc : j < slotCount M.Q T) :
    encSigma M cfg T (bitIdx M.Q k T t 0 j)
      = decide ((cfg t).state = ⟨j, hjQ⟩) := by
  have hf : 0 < fieldCount k := fieldCount_pos k
  have hmod := bitIdx_mod M.Q k T t 0 j hjsc
  have hdiv := bitIdx_div M.Q k T t 0 j hjsc hf
  have hmodf := bitIdx_div_mod M.Q k T t 0 j hjsc hf
  simp only [encSigma, hmod, hdiv, hmodf]
  simp [hjQ]

theorem encSigma_head (M : Machine k) (cfg : Nat → Config k M) (T t : Nat)
    (i : Fin k) (j : Nat) (hjsc : j < slotCount M.Q T) :
    encSigma M cfg T (iHead M.Q k T t i.1 j)
      = decide (((cfg t).inputs i).pos = j) := by
  have hf : i.1 + 1 < fieldCount k := by unfold fieldCount; omega
  have hmod := bitIdx_mod M.Q k T t (i.1 + 1) j hjsc
  have hdiv := bitIdx_div M.Q k T t (i.1 + 1) j hjsc hf
  have hmodf := bitIdx_div_mod M.Q k T t (i.1 + 1) j hjsc hf
  simp only [iHead, encSigma, hmod, hdiv, hmodf]
  simp [hjsc]

theorem encSigma_leftLen (M : Machine k) (cfg : Nat → Config k M) (T t j : Nat)
    (hjsc : j < slotCount M.Q T) :
    encSigma M cfg T (iLeftLen M.Q k T t j)
      = decide ((cfg t).work.left.length = j) := by
  have hf : k + 1 < fieldCount k := by unfold fieldCount; omega
  have hmod := bitIdx_mod M.Q k T t (k + 1) j hjsc
  have hdiv := bitIdx_div M.Q k T t (k + 1) j hjsc hf
  have hmodf := bitIdx_div_mod M.Q k T t (k + 1) j hjsc hf
  simp only [iLeftLen, encSigma, hmod, hdiv, hmodf]
  simp [hjsc]

theorem encSigma_leftCont (M : Machine k) (cfg : Nat → Config k M) (T t j : Nat)
    (hjsc : j < slotCount M.Q T) :
    encSigma M cfg T (iLeftCont M.Q k T t j)
      = (cfg t).work.left[j]?.getD false := by
  have hf : k + 2 < fieldCount k := by unfold fieldCount; omega
  have hmod := bitIdx_mod M.Q k T t (k + 2) j hjsc
  have hdiv := bitIdx_div M.Q k T t (k + 2) j hjsc hf
  have hmodf := bitIdx_div_mod M.Q k T t (k + 2) j hjsc hf
  simp only [iLeftCont, encSigma, hmod, hdiv, hmodf]
  simp [hjsc]

theorem encSigma_cell (M : Machine k) (cfg : Nat → Config k M) (T t : Nat) :
    encSigma M cfg T (iCell M.Q k T t) = (cfg t).work.cell := by
  have hf : k + 3 < fieldCount k := by unfold fieldCount; omega
  have hmod := bitIdx_mod M.Q k T t (k + 3) 0 (slotCount_pos M.Q T)
  have hdiv := bitIdx_div M.Q k T t (k + 3) 0 (slotCount_pos M.Q T) hf
  have hmodf := bitIdx_div_mod M.Q k T t (k + 3) 0 (slotCount_pos M.Q T) hf
  simp only [iCell, encSigma, hmod, hdiv, hmodf]
  simp

theorem encSigma_rightLen (M : Machine k) (cfg : Nat → Config k M) (T t j : Nat)
    (hjsc : j < slotCount M.Q T) :
    encSigma M cfg T (iRightLen M.Q k T t j)
      = decide ((cfg t).work.right.length = j) := by
  have hf : k + 4 < fieldCount k := by unfold fieldCount; omega
  have hmod := bitIdx_mod M.Q k T t (k + 4) j hjsc
  have hdiv := bitIdx_div M.Q k T t (k + 4) j hjsc hf
  have hmodf := bitIdx_div_mod M.Q k T t (k + 4) j hjsc hf
  simp only [iRightLen, encSigma, hmod, hdiv, hmodf]
  simp [hjsc]

theorem encSigma_rightCont (M : Machine k) (cfg : Nat → Config k M) (T t j : Nat)
    (hjsc : j < slotCount M.Q T) :
    encSigma M cfg T (iRightCont M.Q k T t j)
      = (cfg t).work.right[j]?.getD false := by
  have hf : k + 5 < fieldCount k := by unfold fieldCount; omega
  have hmod := bitIdx_mod M.Q k T t (k + 5) j hjsc
  have hdiv := bitIdx_div M.Q k T t (k + 5) j hjsc hf
  have hmodf := bitIdx_div_mod M.Q k T t (k + 5) j hjsc hf
  simp only [iRightCont, encSigma, hmod, hdiv, hmodf]
  simp [hjsc]

/-! ## Circuit-construction helpers -/

/-- Reverse a head motion (left/right swap, stay fixed). -/
def swapDir : Dir → Dir
  | Dir.L => Dir.R
  | Dir.R => Dir.L
  | Dir.N => Dir.N

/-- One-hot bit `j` after shifting a one-hot vector by `d`.
`Dir.R` maps an old true bit at `p` to `p+1`, `Dir.L` maps `p` to `max(p-1,0)`,
`Dir.N` leaves it.  The vector has `sc` slots; `f` returns the current bit. -/
def contShift (sc : Nat) (f : Nat → Circuit) (d : Dir) (wFirst : Circuit)
    (j : Nat) : Circuit :=
  match d with
  | Dir.R => if j = 0 then wFirst else f (j - 1)
  | Dir.L => if _ : j + 1 < sc then f (j + 1) else mkFalse
  | Dir.N => f j

/-- One-hot bit `j` after shifting a one-hot vector.  Left motion saturates at
the first slot, so slot `0` collects the old slots `0` and `1`. -/
def ohShift (sc : Nat) (f : Nat → Circuit) (d : Dir) (j : Nat) : Circuit :=
  match d with
  | Dir.N => f j
  | Dir.R => if j = 0 then mkFalse else f (j - 1)
  | Dir.L => if j = 0 then mkOr (f 0) (f 1)
             else (if _ : j + 1 < sc then f (j + 1) else mkFalse)

/-- "The length one-hot vector has at least one true bit at a positive slot",
i.e. the tape side is non-empty. -/
def nonemptyLen (sc : Nat) (f : Nat → Circuit) : Circuit :=
  mkAny (List.map f (List.filter (fun j => decide (0 < j)) (List.range sc)))

/-- The current leftmost work cell (`left.headD false`). -/
def leftHeadD (M : Machine k) (T t : Nat) : Circuit :=
  mkAnd (nonemptyLen (slotCount M.Q T) (fun j => Circuit.inp (iLeftLen M.Q k T t j)))
        (Circuit.inp (iLeftCont M.Q k T t 0))

/-- The current rightmost work cell (`right.headD false`). -/
def rightHeadD (M : Machine k) (T t : Nat) : Circuit :=
  mkAnd (nonemptyLen (slotCount M.Q T) (fun j => Circuit.inp (iRightLen M.Q k T t j)))
        (Circuit.inp (iRightCont M.Q k T t 0))

/-- Expected work cell of the next row after writing `wv` and moving `wd`. -/
def cellNext (M : Machine k) (T t : Nat) (wv : Bool) (wd : Dir) : Circuit :=
  match wd with
  | Dir.N => mkLit wv
  | Dir.R => rightHeadD M T t
  | Dir.L => leftHeadD M T t

/-- Does input tape `i` read `o` at row `t`?  (A disjunction over the head
positions at which the input holds `o`.) -/
def readMatchTape (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (i : Fin k) (o : Option Bool) : Circuit :=
  mkAny (List.map (fun p => Circuit.inp (iHead M.Q k T t i.1 p))
    (List.filter (fun p => decide ((args i)[p]? = o)) (List.range (slotCount M.Q T))))

/-- The read pattern at row `t` is `ρ`. -/
def readMatch (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (ρ : Fin k → Option Bool) : Circuit :=
  mkAll (List.map (fun i => readMatchTape M args T t i (ρ i)) (List.finRange k))

/-- The work cell at row `t` is `w`. -/
def workMatch (M : Machine k) (T t : Nat) (w : Bool) : Circuit :=
  if w then Circuit.inp (iCell M.Q k T t) else .not (Circuit.inp (iCell M.Q k T t))

/-- The transition pattern `(q, ρ, w)` is the one active at row `t`. -/
def activeMatch (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (q : Fin M.Q) (ρ : Fin k → Option Bool) (w : Bool) : Circuit :=
  mkAnd (Circuit.inp (iState M.Q k T t q.1))
        (mkAnd (readMatch M args T t ρ) (workMatch M T t w))

/-- The expected bits of row `t+1` given that its predecessor row `t` takes the
transition with next state `q0`, work write `wv`, work-head motion `wd`, and
input-head motions `ids`.  Every clause equates an expected bit with the bit
stored in row `t+1`. -/
def nextRowConstraint (M : Machine k) (T t : Nat) (q0 : Fin M.Q) (wv : Bool)
    (wd : Dir) (ids : Fin k → Dir) : Circuit :=
  mkAll (
    List.map (fun q' => mkEq (mkLit (decide (q' = q0)))
        (Circuit.inp (iState M.Q k T (t + 1) q'.1))) (List.finRange M.Q) ++
    List.flatMap (fun i =>
      List.map (fun j => mkEq
        (ohShift (slotCount M.Q T) (fun j' => Circuit.inp (iHead M.Q k T t i.1 j'))
          (ids i) j)
        (Circuit.inp (iHead M.Q k T (t + 1) i.1 j))) (List.range (slotCount M.Q T)))
      (List.finRange k) ++
    List.map (fun j => mkEq
      (ohShift (slotCount M.Q T) (fun j' => Circuit.inp (iLeftLen M.Q k T t j')) wd j)
      (Circuit.inp (iLeftLen M.Q k T (t + 1) j))) (List.range (slotCount M.Q T)) ++
    List.map (fun j => mkEq
      (contShift (slotCount M.Q T) (fun j' => Circuit.inp (iLeftCont M.Q k T t j'))
        wd (mkLit wv) j)
      (Circuit.inp (iLeftCont M.Q k T (t + 1) j))) (List.range (slotCount M.Q T)) ++
    [mkEq (cellNext M T t wv wd) (Circuit.inp (iCell M.Q k T (t + 1)))] ++
    List.map (fun j => mkEq
      (ohShift (slotCount M.Q T) (fun j' => Circuit.inp (iRightLen M.Q k T t j'))
        (swapDir wd) j)
      (Circuit.inp (iRightLen M.Q k T (t + 1) j))) (List.range (slotCount M.Q T)) ++
    List.map (fun j => mkEq
      (contShift (slotCount M.Q T) (fun j' => Circuit.inp (iRightCont M.Q k T t j'))
        (swapDir wd) (mkLit wv) j)
      (Circuit.inp (iRightCont M.Q k T (t + 1) j))) (List.range (slotCount M.Q T))
  )

/-- The step constraint: if the transition pattern `(q, ρ, w)` is active at row
`t`, then row `t+1` is the corresponding deterministic update. -/
def transitionConstraint (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (q : Fin M.Q) (ρ : Fin k → Option Bool) (w : Bool) : Circuit :=
  let s := M.step q ρ w
  mkImp (activeMatch M args T t q ρ w)
        (nextRowConstraint M T t s.1 s.2.1 s.2.2.1 s.2.2.2)

/-- All transition checks at step `t`: one implication per read pattern. -/
def stepCircuit (M : Machine k) (args : Fin k → BinStr) (T t : Nat) : Circuit :=
  mkAll (List.flatMap (fun q =>
    List.flatMap (fun ρ =>
      List.map (fun w => transitionConstraint M args T t q ρ w) [false, true])
      (allReads k)) (List.finRange M.Q))

/-- Row `0` is the start configuration. -/
def startCircuit (M : Machine k) (args : Fin k → BinStr) (T : Nat) : Circuit :=
  mkAll (
    List.map (fun q => mkEq (mkLit (decide (q = M.start)))
        (Circuit.inp (iState M.Q k T 0 q.1))) (List.finRange M.Q) ++
    List.flatMap (fun i =>
      List.map (fun p => mkEq (mkLit (decide (p = 0)))
        (Circuit.inp (iHead M.Q k T 0 i.1 p))) (List.range (slotCount M.Q T)))
      (List.finRange k) ++
    List.map (fun j => mkEq (mkLit (decide (j = 0)))
      (Circuit.inp (iLeftLen M.Q k T 0 j))) (List.range (slotCount M.Q T)) ++
    List.map (fun j => mkEq mkFalse
      (Circuit.inp (iLeftCont M.Q k T 0 j))) (List.range (slotCount M.Q T)) ++
    [mkEq mkFalse (Circuit.inp (iCell M.Q k T 0))] ++
    List.map (fun j => mkEq (mkLit (decide (j = 0)))
      (Circuit.inp (iRightLen M.Q k T 0 j))) (List.range (slotCount M.Q T)) ++
    List.map (fun j => mkEq mkFalse
      (Circuit.inp (iRightCont M.Q k T 0 j))) (List.range (slotCount M.Q T))
  )

/-- At least one true bit in each one-hot field of row `t`.  This is what rules
out an over-shifted position (which would otherwise leave a one-hot field empty
without contradicting a bitwise equality). -/
def rowNonempty (M : Machine k) (T t : Nat) : Circuit :=
  mkAll (
    [mkAny (List.map (fun q => Circuit.inp (iState M.Q k T t q.1))
      (List.finRange M.Q))] ++
    List.map (fun i => mkAny (List.map (fun p => Circuit.inp (iHead M.Q k T t i.1 p))
      (List.range (slotCount M.Q T)))) (List.finRange k) ++
    [mkAny (List.map (fun j => Circuit.inp (iLeftLen M.Q k T t j))
      (List.range (slotCount M.Q T)))] ++
    [mkAny (List.map (fun j => Circuit.inp (iRightLen M.Q k T t j))
      (List.range (slotCount M.Q T)))]
  )

/-- The final row's control state is halting and accepting. -/
def finalCircuit (M : Machine k) (T : Nat) : Circuit :=
  mkAny (List.map (fun q => Circuit.inp (iState M.Q k T T q.1))
    (List.filter (fun q => M.isHalt q && M.accept q) (List.finRange M.Q)))

/-- The full tableau circuit: start row, row well-formedness, step constraints,
and the accepting final row. -/
def tableauCircuit (M : Machine k) (args : Fin k → BinStr) (T : Nat) : Circuit :=
  mkAll (
    [startCircuit M args T] ++
    List.map (fun t => rowNonempty M T t) (List.range (T + 1)) ++
    List.map (fun t => stepCircuit M args T t) (List.range T) ++
    [finalCircuit M T]
  )

/-! ## The semantic tableau

`Tableau M args T cfg` says that `cfg 0, …, cfg T` is a genuine run from
`startCfg M args` whose final control state is halting and accepting.  Because
`stepCfg` is deterministic, such a sequence is unique; the next two lemmas make
that precise and connect it to `run`. -/

/-- A run of length `T` that halts accepting. -/
def Tableau (M : Machine k) (args : Fin k → BinStr) (T : Nat)
    (cfg : Nat → Config k M) : Prop :=
  cfg 0 = startCfg M args ∧
  (∀ t, t < T → cfg (t + 1) = stepCfg M (cfg t)) ∧
  M.isHalt (cfg T).state = true ∧
  M.accept (cfg T).state = true

/-- The machine halts accepting on `args` within `T` steps. -/
def AcceptsWithin (M : Machine k) (args : Fin k → BinStr) (T : Nat) : Prop :=
  M.isHalt (run M T (startCfg M args)).state = true ∧
  M.accept (run M T (startCfg M args)).state = true

/-- A tableau is forced: its `t`-th row is `run M t (startCfg M args)`. -/
theorem tableau_forced {M : Machine k} {args : Fin k → BinStr} {T : Nat}
    {cfg : Nat → Config k M} (h : Tableau M args T cfg) :
    ∀ t, t ≤ T → cfg t = run M t (startCfg M args) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact h.1
  | succ n ih =>
      intro hn
      have hnT : n < T := by omega
      rw [h.2.1 n hnT, ih (by omega)]
      rfl

/-- Existence of a tableau is exactly acceptance within `T` steps. -/
theorem exists_tableau_iff (M : Machine k) (args : Fin k → BinStr) (T : Nat) :
    (∃ cfg, Tableau M args T cfg) ↔ AcceptsWithin M args T := by
  constructor
  · rintro ⟨cfg, h⟩
    have hT := tableau_forced h T (Nat.le_refl T)
    refine ⟨?_, ?_⟩
    · rw [← hT]; exact h.2.2.1
    · rw [← hT]; exact h.2.2.2
  · intro h
    refine ⟨fun t => run M t (startCfg M args), rfl, ?_, h.1, h.2⟩
    intro t _
    rfl

/-! ## List identities used by the decoding proofs -/

/-- Reading a list through its own indices recovers it. -/
theorem range_map_getD (l : List Bool) :
    (List.range l.length).map (fun j => l[j]?.getD false) = l := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map]
      simp only [List.map_cons, List.getElem?_cons_zero, Option.getD_some]
      congr 1
      rw [List.map_map]
      change (List.map (fun x => (b :: bs)[Nat.succ x]?.getD false)
            (List.range bs.length)) = bs
      rw [show (List.map (fun x => (b :: bs)[Nat.succ x]?.getD false)
            (List.range bs.length))
          = (List.map (fun x => bs[x]?.getD false) (List.range bs.length)) from by
        apply List.map_congr_left
        intro x _
        rw [Nat.succ_eq_add_one, List.getElem?_cons_succ]]
      exact ih

/-- Prepending a written cell shifts the content list by one. -/
theorem shiftR_map (wv : Bool) (g : Nat → Bool) (n : Nat) :
    (List.range (n + 1)).map (fun j => if j = 0 then wv else g (j - 1))
      = wv :: (List.range n).map g := by
  rw [List.range_succ_eq_map]
  simp only [List.map_cons]
  simp only [ite_true]
  congr 1
  rw [List.map_map]
  change (List.map (fun x => if Nat.succ x = 0 then wv else g (Nat.succ x - 1))
      (List.range n)) = (List.range n).map g
  apply List.map_congr_left
  intro x _
  rw [if_neg (by omega : ¬ Nat.succ x = 0)]
  rfl

/-- Dropping the head of a content list shifts the index down by one. -/
theorem shiftL_map (g : Nat → Bool) (n : Nat) :
    (List.range (n - 1)).map (fun j => g (j + 1))
      = ((List.range n).map g).tail := by
  cases n with
  | zero => simp
  | succ m =>
      have hsub : (m + 1) - 1 = m := by omega
      rw [hsub, List.range_succ_eq_map]
      simp only [List.map_cons, List.tail_cons]
      rw [List.map_map]
      change (List.map (fun j => g (j + 1)) (List.range m))
        = (List.map (fun x => g (Nat.succ x)) (List.range m))
      apply List.map_congr_left
      intro x _
      rfl

/-! ## Semantics of the local circuits -/

/-- Saturated position after one head motion. -/
def shiftIdx (p : Nat) : Dir → Nat
  | Dir.R => p + 1
  | Dir.L => p - 1
  | Dir.N => p

/-- Every one-hot field of row `t` has its unique true bit at the decoded
index.  This is the invariant the circuit establishes row by row. -/
def RowOk (M : Machine k) (σ : Nat → Bool) (T t : Nat) : Prop :=
  (∀ q : Fin M.Q, σ (iState M.Q k T t q.1) = true ↔ q = decState M σ T t) ∧
  (∀ (i : Fin k) (p : Fin (slotCount M.Q T)),
      σ (iHead M.Q k T t i.1 p.1) = true ↔ p = decHead M σ T t i) ∧
  (∀ j : Fin (slotCount M.Q T),
      σ (iLeftLen M.Q k T t j.1) = true ↔ j = decLeftLen M σ T t) ∧
  (∀ j : Fin (slotCount M.Q T),
      σ (iRightLen M.Q k T t j.1) = true ↔ j = decRightLen M σ T t)

/-- The configuration produced by a transition, before relating it to `stepCfg`. -/
def rawNext (M : Machine k) (c : Config k M) (q0 : Fin M.Q) (wv : Bool) (wd : Dir)
    (ids : Fin k → Dir) : Config k M :=
  { state := q0
    inputs := fun i => InTape.move (c.inputs i) (ids i)
    work := Tape.move (Tape.write c.work wv) wd }

theorem stepCfg_eq_rawNext (M : Machine k) (c : Config k M) :
    stepCfg M c = rawNext M c
      (M.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell).1
      (M.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.1
      (M.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.2.1
      (M.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.2.2 := rfl

theorem InTape.move_pos (t : InTape) (d : Dir) : (t.move d).pos = shiftIdx t.pos d := by
  cases d <;> rfl

@[simp] theorem eval_contShift_R (σ : Nat → Bool) (sc : Nat) (f : Nat → Circuit)
    (wFirst : Circuit) (j : Nat) :
    Circuit.eval σ (contShift sc f Dir.R wFirst j)
      = (if j = 0 then Circuit.eval σ wFirst else Circuit.eval σ (f (j - 1))) := by
  simp only [contShift]
  by_cases h : j = 0 <;> simp [h]

@[simp] theorem eval_contShift_L (σ : Nat → Bool) (sc : Nat) (f : Nat → Circuit)
    (wFirst : Circuit) (j : Nat) :
    Circuit.eval σ (contShift sc f Dir.L wFirst j)
      = (if _h : j + 1 < sc then Circuit.eval σ (f (j + 1)) else false) := by
  simp only [contShift]
  by_cases h : j + 1 < sc <;> simp [h]

@[simp] theorem eval_contShift_N (σ : Nat → Bool) (sc : Nat) (f : Nat → Circuit)
    (wFirst : Circuit) (j : Nat) :
    Circuit.eval σ (contShift sc f Dir.N wFirst j) = Circuit.eval σ (f j) := by
  simp only [contShift]


theorem decState_eq {M : Machine k} {σ : Nat → Bool} {T t : Nat} {q : Fin M.Q}
    (h : ∀ q' : Fin M.Q, σ (iState M.Q k T t q'.1) = true ↔ q' = q) :
    decState M σ T t = q := by
  unfold decState
  exact decOneHot_of_unique (Nat.zero_lt_of_lt M.start.2) h

theorem decHead_eq {M : Machine k} {σ : Nat → Bool} {T t : Nat} {i : Fin k}
    {p : Fin (slotCount M.Q T)}
    (h : ∀ p' : Fin (slotCount M.Q T),
      σ (iHead M.Q k T t i.1 p'.1) = true ↔ p' = p) :
    decHead M σ T t i = p := by
  unfold decHead
  exact decOneHot_of_unique (slotCount_pos M.Q T) h

theorem decLeftLen_eq {M : Machine k} {σ : Nat → Bool} {T t : Nat}
    {p : Fin (slotCount M.Q T)}
    (h : ∀ j : Fin (slotCount M.Q T),
      σ (iLeftLen M.Q k T t j.1) = true ↔ j = p) :
    decLeftLen M σ T t = p := by
  unfold decLeftLen
  exact decOneHot_of_unique (slotCount_pos M.Q T) h

theorem decRightLen_eq {M : Machine k} {σ : Nat → Bool} {T t : Nat}
    {p : Fin (slotCount M.Q T)}
    (h : ∀ j : Fin (slotCount M.Q T),
      σ (iRightLen M.Q k T t j.1) = true ↔ j = p) :
    decRightLen M σ T t = p := by
  unfold decRightLen
  exact decOneHot_of_unique (slotCount_pos M.Q T) h

theorem rowOk_of {M : Machine k} {σ : Nat → Bool} {T t : Nat}
    {qs : Fin M.Q} {ps : Fin k → Fin (slotCount M.Q T)}
    {ll rl : Fin (slotCount M.Q T)}
    (hs : ∀ q' : Fin M.Q, σ (iState M.Q k T t q'.1) = true ↔ q' = qs)
    (hh : ∀ (i : Fin k) (p' : Fin (slotCount M.Q T)),
      σ (iHead M.Q k T t i.1 p'.1) = true ↔ p' = ps i)
    (hl : ∀ j : Fin (slotCount M.Q T),
      σ (iLeftLen M.Q k T t j.1) = true ↔ j = ll)
    (hr : ∀ j : Fin (slotCount M.Q T),
      σ (iRightLen M.Q k T t j.1) = true ↔ j = rl) :
    RowOk M σ T t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q'; rw [decState_eq hs]; exact hs q'
  · intro i p'; rw [decHead_eq (fun p'' => hh i p'')]; exact hh i p'
  · intro j; rw [decLeftLen_eq hl]; exact hl j
  · intro j; rw [decRightLen_eq hr]; exact hr j

theorem eval_workMatch (M : Machine k) (σ : Nat → Bool) (T t : Nat) (w : Bool) :
    Circuit.eval σ (workMatch M T t w) = true ↔ w = decCell M σ T t := by
  unfold workMatch decCell
  cases w with
  | false =>
      simp only [Bool.false_eq_true, if_false, Circuit.eval]
      cases h : σ (iCell M.Q k T t) <;> simp [h]
  | true =>
      simp only [if_true, Circuit.eval]
      exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem eval_readMatchTape (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (σ : Nat → Bool) (i : Fin k) (o : Option Bool)
    (hhead : ∀ p : Fin (slotCount M.Q T),
      σ (iHead M.Q k T t i.1 p.1) = true ↔ p = decHead M σ T t i) :
    Circuit.eval σ (readMatchTape M args T t i o) = true ↔
      (args i)[(decHead M σ T t i).1]? = o := by
  unfold readMatchTape
  rw [eval_mkAny_iff]
  constructor
  · rintro ⟨C, hC, hCtrue⟩
    rw [List.mem_map] at hC
    obtain ⟨p, hpfil, hCp⟩ := hC
    rw [List.mem_filter] at hpfil
    obtain ⟨hprange, hpdec⟩ := hpfil
    have hp_lt : p < slotCount M.Q T := List.mem_range.mp hprange
    have ho : (args i)[p]? = o := of_decide_eq_true hpdec
    have he : σ (iHead M.Q k T t i.1 p) = true := by
      rw [← hCp] at hCtrue
      simpa [Circuit.eval] using hCtrue
    have hpeq : (⟨p, hp_lt⟩ : Fin (slotCount M.Q T)) = decHead M σ T t i :=
      (hhead ⟨p, hp_lt⟩).mp he
    have hval : (decHead M σ T t i).1 = p := by rw [← hpeq]
    rw [hval]; exact ho
  · intro ho
    let p : Fin (slotCount M.Q T) := decHead M σ T t i
    refine ⟨Circuit.inp (iHead M.Q k T t i.1 p.1), ?_, ?_⟩
    · rw [List.mem_map]
      refine ⟨p.1, ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr p.2, decide_eq_true (by rw [show p.1 = (decHead M σ T t i).1 from rfl, ho])⟩
    · exact (hhead p).mpr rfl

theorem eval_readMatch (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (σ : Nat → Bool) (ρ : Fin k → Option Bool)
    (hhead : ∀ (i : Fin k) (p : Fin (slotCount M.Q T)),
      σ (iHead M.Q k T t i.1 p.1) = true ↔ p = decHead M σ T t i) :
    Circuit.eval σ (readMatch M args T t ρ) = true ↔
      ∀ i, ρ i = (args i)[(decHead M σ T t i).1]? := by
  unfold readMatch
  rw [eval_mkAll_iff]
  constructor
  · intro h i
    have hmem : readMatchTape M args T t i (ρ i) ∈
        List.map (fun i => readMatchTape M args T t i (ρ i)) (List.finRange k) :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    exact ((eval_readMatchTape M args T t σ i (ρ i) (hhead i)).mp (h _ hmem)).symm
  · intro h C hC
    rw [List.mem_map] at hC
    obtain ⟨i, _, hfC⟩ := hC
    rw [← hfC]
    exact (eval_readMatchTape M args T t σ i (ρ i) (hhead i)).mpr (h i).symm

theorem eval_activeMatch (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (σ : Nat → Bool) (q : Fin M.Q) (ρ : Fin k → Option Bool) (w : Bool)
    (h : RowOk M σ T t) :
    Circuit.eval σ (activeMatch M args T t q ρ w) = true ↔
      (q = decState M σ T t ∧
        (∀ i, ρ i = (args i)[(decHead M σ T t i).1]?) ∧
        w = decCell M σ T t) := by
  unfold activeMatch
  simp only [mkAnd, Circuit.eval, Bool.and_eq_true]
  rw [h.1 q]
  constructor
  · rintro ⟨hq, hr, hw⟩
    exact ⟨hq, (eval_readMatch M args T t σ ρ h.2.1).mp hr,
      (eval_workMatch M σ T t w).mp hw⟩
  · rintro ⟨hq, hr, hw⟩
    exact ⟨hq, (eval_readMatch M args T t σ ρ h.2.1).mpr hr,
      (eval_workMatch M σ T t w).mpr hw⟩

theorem eval_nonemptyLen (sc : Nat) (f : Nat → Circuit) (σ : Nat → Bool)
    {p0 : Nat} (hp0 : p0 < sc)
    (hg : ∀ p, p < sc → (Circuit.eval σ (f p) = true ↔ p = p0)) :
    Circuit.eval σ (nonemptyLen sc f) = true ↔ 0 < p0 := by
  unfold nonemptyLen
  rw [eval_mkAny_iff]
  constructor
  · rintro ⟨C, hC, hCt⟩
    rw [List.mem_map] at hC
    obtain ⟨j, hjfil, hfj⟩ := hC
    rw [List.mem_filter] at hjfil
    obtain ⟨hjrange, hjdec⟩ := hjfil
    have hjlt : j < sc := List.mem_range.mp hjrange
    have hjpos : 0 < j := of_decide_eq_true hjdec
    have he : Circuit.eval σ (f j) = true := by rw [hfj]; exact hCt
    have := (hg j hjlt).mp he
    omega
  · intro hpos
    refine ⟨f p0, ?_, (hg p0 hp0).mpr rfl⟩
    rw [List.mem_map]
    refine ⟨p0, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr hp0, decide_eq_true hpos⟩

theorem eval_ohShift {g : Nat → Circuit} {σ : Nat → Bool} {sc p0 : Nat}
    (hsc : 2 ≤ sc) (hp0 : p0 < sc)
    (hg : ∀ p, p < sc → (Circuit.eval σ (g p) = true ↔ p = p0))
    (d : Dir) (j : Nat) (hj : j < sc) :
    Circuit.eval σ (ohShift sc g d j) = true ↔ j = shiftIdx p0 d := by
  cases d with
  | N => simpa [ohShift, shiftIdx] using hg j hj
  | R =>
      simp only [ohShift]
      by_cases hj0 : j = 0
      · subst j
        simp [shiftIdx]
      · have hsub : j - 1 < sc := by omega
        rw [if_neg hj0, hg (j - 1) hsub]
        simp only [shiftIdx]
        omega
  | L =>
      simp only [ohShift]
      by_cases hj0 : j = 0
      · subst j
        have h1 : 1 < sc := by omega
        simp only [ite_true, mkOr, Circuit.eval, Bool.or_eq_true, shiftIdx]
        rw [hg 0 (by omega), hg 1 h1]
        constructor
        · rintro (h | h) <;> omega
        · intro h; omega
      · have hjpos : 0 < j := by omega
        rw [if_neg hj0]
        by_cases hjc : j + 1 < sc
        · rw [dif_pos hjc, hg (j + 1) hjc]
          simp only [shiftIdx]
          omega
        · rw [dif_neg hjc, eval_mkFalse]
          simp only [shiftIdx]
          constructor
          · intro h; exact Bool.noConfusion h
          · intro h; exfalso; omega

/-! ## The induced assignment decodes back to the run -/

theorem decState_encSigma (M : Machine k) (cfg : Nat → Config k M) (T t : Nat) :
    decState M (encSigma M cfg T) T t = (cfg t).state := by
  apply decState_eq
  intro q'
  simp only [iState]
  rw [encSigma_state M cfg T t q'.1 q'.2 (by have := q'.2; unfold slotCount; omega)]
  rw [decide_eq_true_eq]
  exact eq_comm

theorem decHead_encSigma (M : Machine k) (cfg : Nat → Config k M) (T t : Nat)
    (i : Fin k) (hpos : ((cfg t).inputs i).pos < slotCount M.Q T) :
    decHead M (encSigma M cfg T) T t i
      = ⟨((cfg t).inputs i).pos, hpos⟩ := by
  apply decHead_eq
  intro p'
  rw [encSigma_head M cfg T t i p'.1 p'.2]
  rw [decide_eq_true_eq]
  constructor
  · intro h; apply Fin.ext; exact h.symm
  · intro h; rw [h]

theorem decLeftLen_encSigma (M : Machine k) (cfg : Nat → Config k M) (T t : Nat)
    (hlen : (cfg t).work.left.length < slotCount M.Q T) :
    decLeftLen M (encSigma M cfg T) T t
      = ⟨(cfg t).work.left.length, hlen⟩ := by
  apply decLeftLen_eq
  intro j
  rw [encSigma_leftLen M cfg T t j.1 j.2]
  rw [decide_eq_true_eq]
  constructor
  · intro h; apply Fin.ext; exact h.symm
  · intro h; rw [h]

theorem decRightLen_encSigma (M : Machine k) (cfg : Nat → Config k M) (T t : Nat)
    (hlen : (cfg t).work.right.length < slotCount M.Q T) :
    decRightLen M (encSigma M cfg T) T t
      = ⟨(cfg t).work.right.length, hlen⟩ := by
  apply decRightLen_eq
  intro j
  rw [encSigma_rightLen M cfg T t j.1 j.2]
  rw [decide_eq_true_eq]
  constructor
  · intro h; apply Fin.ext; exact h.symm
  · intro h; rw [h]

theorem decLeft_encSigma (M : Machine k) (cfg : Nat → Config k M) (T t : Nat)
    (hlen : (cfg t).work.left.length < slotCount M.Q T) :
    decLeft M (encSigma M cfg T) T t = (cfg t).work.left := by
  unfold decLeft
  rw [decLeftLen_encSigma M cfg T t hlen]
  rw [show (List.range (cfg t).work.left.length).map
        (fun j => encSigma M cfg T (iLeftCont M.Q k T t j))
      = (List.range (cfg t).work.left.length).map
        (fun j => (cfg t).work.left[j]?.getD false) from by
    apply List.map_congr_left
    intro j hj
    exact encSigma_leftCont M cfg T t j (by
      have := List.mem_range.mp hj; omega)]
  exact range_map_getD (cfg t).work.left

theorem decRight_encSigma (M : Machine k) (cfg : Nat → Config k M) (T t : Nat)
    (hlen : (cfg t).work.right.length < slotCount M.Q T) :
    decRight M (encSigma M cfg T) T t = (cfg t).work.right := by
  unfold decRight
  rw [decRightLen_encSigma M cfg T t hlen]
  rw [show (List.range (cfg t).work.right.length).map
        (fun j => encSigma M cfg T (iRightCont M.Q k T t j))
      = (List.range (cfg t).work.right.length).map
        (fun j => (cfg t).work.right[j]?.getD false) from by
    apply List.map_congr_left
    intro j hj
    exact encSigma_rightCont M cfg T t j (by
      have := List.mem_range.mp hj; omega)]
  exact range_map_getD (cfg t).work.right

theorem decCell_encSigma (M : Machine k) (cfg : Nat → Config k M) (T t : Nat) :
    decCell M (encSigma M cfg T) T t = (cfg t).work.cell :=
  encSigma_cell M cfg T t

theorem decRow_encSigma (M : Machine k) (args : Fin k → BinStr)
    (cfg : Nat → Config k M) (T t : Nat)
    (hdata : ∀ i, ((cfg t).inputs i).data = args i)
    (hpos : ∀ i, ((cfg t).inputs i).pos < slotCount M.Q T)
    (hlenL : (cfg t).work.left.length < slotCount M.Q T)
    (hlenR : (cfg t).work.right.length < slotCount M.Q T) :
    decRow M args (encSigma M cfg T) T t = cfg t := by
  unfold decRow decWork
  have hs := decState_encSigma M cfg T t
  have hL := decLeft_encSigma M cfg T t hlenL
  have hR := decRight_encSigma M cfg T t hlenR
  have hc := decCell_encSigma M cfg T t
  have hi : (fun i => (⟨args i, (decHead M (encSigma M cfg T) T t i).1⟩ : InTape))
      = (cfg t).inputs := by
    funext i
    have hh := decHead_encSigma M cfg T t i (hpos i)
    have heta : (cfg t).inputs i
        = ({ data := ((cfg t).inputs i).data, pos := ((cfg t).inputs i).pos } : InTape) := rfl
    rw [heta, InTape.mk.injEq]
    refine ⟨(hdata i).symm, ?_⟩
    rw [hh]
  simp only [hs, hi, hL, hc, hR]

/-! ## Size bounds along a run -/

theorem Tape.left_move_le (t : Tape) (d : Dir) :
    (Tape.move t d).left.length ≤ t.left.length + 1 := by
  cases d with
  | L => simp only [Tape.move, Tape.moveL, List.length_tail]; omega
  | R => simp only [Tape.move, Tape.moveR, List.length_cons]; omega
  | N => simp only [Tape.move]; omega

theorem Tape.right_move_le (t : Tape) (d : Dir) :
    (Tape.move t d).right.length ≤ t.right.length + 1 := by
  cases d with
  | L => simp only [Tape.move, Tape.moveL, List.length_cons]; omega
  | R => simp only [Tape.move, Tape.moveR, List.length_tail]; omega
  | N => simp only [Tape.move]; omega

theorem InTape.pos_move_le (t : InTape) (d : Dir) : (t.move d).pos ≤ t.pos + 1 := by
  cases d with
  | L => simp only [InTape.move, InTape.moveL]; omega
  | R => simp only [InTape.move, InTape.moveR]; omega
  | N => simp only [InTape.move]; omega

theorem stepCfg_left_le (M : Machine k) (c : Config k M) :
    (stepCfg M c).work.left.length ≤ c.work.left.length + 1 := by
  unfold stepCfg
  exact Tape.left_move_le (Tape.write c.work
    (M.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.1)
    (M.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.2.1

theorem stepCfg_right_le (M : Machine k) (c : Config k M) :
    (stepCfg M c).work.right.length ≤ c.work.right.length + 1 := by
  unfold stepCfg
  exact Tape.right_move_le (Tape.write c.work
    (M.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.1)
    (M.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.2.1

theorem stepCfg_inputs_pos_le (M : Machine k) (c : Config k M) (i : Fin k) :
    ((stepCfg M c).inputs i).pos ≤ (c.inputs i).pos + 1 := by
  show (InTape.move (c.inputs i)
    ((M.step c.state (fun j => InTape.read (c.inputs j)) c.work.cell).2.2.2 i)).pos
    ≤ (c.inputs i).pos + 1
  exact InTape.pos_move_le (c.inputs i)
    ((M.step c.state (fun j => InTape.read (c.inputs j)) c.work.cell).2.2.2 i)

theorem stepCfg_inputs_data (M : Machine k) (c : Config k M) (i : Fin k) :
    ((stepCfg M c).inputs i).data = (c.inputs i).data := by
  show (InTape.move (c.inputs i)
    ((M.step c.state (fun j => InTape.read (c.inputs j)) c.work.cell).2.2.2 i)).data
    = (c.inputs i).data
  cases (M.step c.state (fun j => InTape.read (c.inputs j)) c.work.cell).2.2.2 i <;> rfl

theorem run_left_le (M : Machine k) (t : Nat) (c : Config k M) :
    (run M t c).work.left.length ≤ c.work.left.length + t := by
  induction t generalizing c with
  | zero => simp [run]
  | succ n ih =>
      rw [show run M (n + 1) c = stepCfg M (run M n c) from rfl]
      have h := stepCfg_left_le M (run M n c)
      have := ih c
      omega

theorem run_right_le (M : Machine k) (t : Nat) (c : Config k M) :
    (run M t c).work.right.length ≤ c.work.right.length + t := by
  induction t generalizing c with
  | zero => simp [run]
  | succ n ih =>
      rw [show run M (n + 1) c = stepCfg M (run M n c) from rfl]
      have h := stepCfg_right_le M (run M n c)
      have := ih c
      omega

theorem run_head_le (M : Machine k) (t : Nat) (c : Config k M) (i : Fin k) :
    ((run M t c).inputs i).pos ≤ (c.inputs i).pos + t := by
  induction t generalizing c with
  | zero => simp [run]
  | succ n ih =>
      rw [show run M (n + 1) c = stepCfg M (run M n c) from rfl]
      have h := stepCfg_inputs_pos_le M (run M n c) i
      have := ih c
      omega

theorem run_inputs_data (M : Machine k) (t : Nat) (c : Config k M) (i : Fin k) :
    ((run M t c).inputs i).data = (c.inputs i).data := by
  induction t generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [show run M (n + 1) c = stepCfg M (run M n c) from rfl]
      rw [stepCfg_inputs_data M (run M n c) i, ih c]

/-- Starting from a blank tape, after `t` steps the left tape has at most `t`
cells. -/
theorem run_left_from_start (M : Machine k) (args : Fin k → BinStr) (t : Nat) :
    (run M t (startCfg M args)).work.left.length ≤ t := by
  have h := run_left_le M t (startCfg M args)
  have h0 : (startCfg M args).work.left.length = 0 := rfl
  rw [h0] at h; omega

theorem run_right_from_start (M : Machine k) (args : Fin k → BinStr) (t : Nat) :
    (run M t (startCfg M args)).work.right.length ≤ t := by
  have h := run_right_le M t (startCfg M args)
  have h0 : (startCfg M args).work.right.length = 0 := rfl
  rw [h0] at h; omega

theorem run_head_from_start (M : Machine k) (args : Fin k → BinStr) (t : Nat)
    (i : Fin k) : ((run M t (startCfg M args)).inputs i).pos ≤ t := by
  have h := run_head_le M t (startCfg M args) i
  have h0 : ((startCfg M args).inputs i).pos = 0 := rfl
  rw [h0] at h; omega

theorem run_inputs_data_from_start (M : Machine k) (args : Fin k → BinStr) (t : Nat)
    (i : Fin k) : ((run M t (startCfg M args)).inputs i).data = args i := by
  have h := run_inputs_data M t (startCfg M args) i
  have h0 : ((startCfg M args).inputs i).data = args i := rfl
  rw [h0] at h; exact h

/-- The slot count is at least two (a machine has a start state). -/
theorem slotCount_two_le (M : Machine k) (T : Nat) : 2 ≤ slotCount M.Q T := by
  unfold slotCount
  have := M.start.2
  omega

/-- `encSigma` of a configuration with bounded fields is one-hot wherever a
one-hot field is expected. -/
theorem rowOk_encSigma (M : Machine k) (cfg : Nat → Config k M) (T t : Nat)
    (hpos : ∀ i, ((cfg t).inputs i).pos < slotCount M.Q T)
    (hl : (cfg t).work.left.length < slotCount M.Q T)
    (hr : (cfg t).work.right.length < slotCount M.Q T) :
    RowOk M (encSigma M cfg T) T t := by
  apply rowOk_of
    (qs := (cfg t).state)
    (ps := fun i => (⟨((cfg t).inputs i).pos, hpos i⟩ : Fin (slotCount M.Q T)))
    (ll := (⟨(cfg t).work.left.length, hl⟩ : Fin (slotCount M.Q T)))
    (rl := (⟨(cfg t).work.right.length, hr⟩ : Fin (slotCount M.Q T)))
  · intro q'
    simp only [iState]
    rw [encSigma_state M cfg T t q'.1 q'.2 (by have := q'.2; unfold slotCount; omega)]
    rw [decide_eq_true_eq]
    exact eq_comm
  · intro i p'
    rw [encSigma_head M cfg T t i p'.1 p'.2]
    rw [decide_eq_true_eq]
    constructor
    · intro h; apply Fin.ext; exact h.symm
    · intro h; rw [h]
  · intro j
    rw [encSigma_leftLen M cfg T t j.1 j.2]
    rw [decide_eq_true_eq]
    constructor
    · intro h; apply Fin.ext; exact h.symm
    · intro h; rw [h]
  · intro j
    rw [encSigma_rightLen M cfg T t j.1 j.2]
    rw [decide_eq_true_eq]
    constructor
    · intro h; apply Fin.ext; exact h.symm
    · intro h; rw [h]


/-! ### Consequences of row one-hotness -/

@[simp] theorem eval_mkAny_map (σ : Nat → Bool) {α : Type} (l : List α)
    (f : α → Circuit) :
    Circuit.eval σ (mkAny (l.map f)) = true ↔
      ∃ a, a ∈ l ∧ Circuit.eval σ (f a) = true := by
  rw [eval_mkAny_iff]
  constructor
  · rintro ⟨C, hC, hCt⟩
    rw [List.mem_map] at hC
    obtain ⟨a, ha, rfl⟩ := hC
    exact ⟨a, ha, hCt⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨f a, List.mem_map.mpr ⟨a, ha, rfl⟩, h⟩

theorem eval_rowNonempty (M : Machine k) (σ : Nat → Bool) (T t : Nat) :
    Circuit.eval σ (rowNonempty M T t) = true ↔
      (∃ q, q ∈ List.finRange M.Q ∧ σ (iState M.Q k T t q.1) = true) ∧
      (∀ i, i ∈ List.finRange k →
        ∃ p, p ∈ List.range (slotCount M.Q T) ∧ σ (iHead M.Q k T t i.1 p) = true) ∧
      (∃ j, j ∈ List.range (slotCount M.Q T) ∧ σ (iLeftLen M.Q k T t j) = true) ∧
      (∃ j, j ∈ List.range (slotCount M.Q T) ∧ σ (iRightLen M.Q k T t j) = true) := by
  simp [rowNonempty]

theorem rowOk_head_eval {k : Nat} {M : Machine k} {σ : Nat → Bool} {T t : Nat}
    (h : RowOk M σ T t) (i : Fin k) (p : Nat)
    (hp : p < slotCount M.Q T) :
    σ (iHead M.Q k T t i.1 p) = true ↔ p = (decHead M σ T t i).1 := by
  have hh := h.2.1 i ⟨p, hp⟩
  constructor
  · intro hx; exact congrArg Fin.val (hh.mp hx)
  · intro hx; exact hh.mpr (Fin.ext hx)

theorem rowOk_leftLen_eval {k : Nat} {M : Machine k} {σ : Nat → Bool} {T t : Nat}
    (h : RowOk M σ T t) (j : Nat)
    (hj : j < slotCount M.Q T) :
    σ (iLeftLen M.Q k T t j) = true ↔ j = (decLeftLen M σ T t).1 := by
  have hh := h.2.2.1 ⟨j, hj⟩
  constructor
  · intro hx; exact congrArg Fin.val (hh.mp hx)
  · intro hx; exact hh.mpr (Fin.ext hx)

theorem rowOk_rightLen_eval {k : Nat} {M : Machine k} {σ : Nat → Bool} {T t : Nat}
    (h : RowOk M σ T t) (j : Nat)
    (hj : j < slotCount M.Q T) :
    σ (iRightLen M.Q k T t j) = true ↔ j = (decRightLen M σ T t).1 := by
  have hh := h.2.2.2 ⟨j, hj⟩
  constructor
  · intro hx; exact congrArg Fin.val (hh.mp hx)
  · intro hx; exact hh.mpr (Fin.ext hx)

/-- The head cell of a list encoded through its own indices. -/
theorem headD_range_map (g : Nat → Bool) (n : Nat) (hn : 0 < n) :
    ((List.range n).map g).headD false = g 0 := by
  cases n with
  | zero => omega
  | succ m =>
      rw [List.range_succ_eq_map]
      simp

/-- Under row one-hotness, `leftHeadD` evaluates to the leftmost cell. -/
theorem eval_leftHeadD {k : Nat} {M : Machine k} {σ : Nat → Bool} {T t : Nat}
    (h : RowOk M σ T t) :
    Circuit.eval σ (leftHeadD M T t) = (decLeft M σ T t).headD false := by
  unfold leftHeadD decLeft
  by_cases hpos : 0 < (decLeftLen M σ T t).1
  · have hne : Circuit.eval σ (nonemptyLen (slotCount M.Q T)
        (fun j => Circuit.inp (iLeftLen M.Q k T t j))) = true :=
      (eval_nonemptyLen (slotCount M.Q T)
        (fun j => Circuit.inp (iLeftLen M.Q k T t j)) σ
        (decLeftLen M σ T t).2 (fun p hp => rowOk_leftLen_eval h p hp)).mpr hpos
    rw [eval_mkAnd, hne, Bool.true_and]
    rw [headD_range_map (fun j => σ (iLeftCont M.Q k T t j))
      (decLeftLen M σ T t).1 hpos]
    rfl
  · have hne : Circuit.eval σ (nonemptyLen (slotCount M.Q T)
        (fun j => Circuit.inp (iLeftLen M.Q k T t j))) = false := by
      cases hb : Circuit.eval σ (nonemptyLen (slotCount M.Q T)
          (fun j => Circuit.inp (iLeftLen M.Q k T t j))) with
      | false => rfl
      | true =>
          exact absurd ((eval_nonemptyLen (slotCount M.Q T)
            (fun j => Circuit.inp (iLeftLen M.Q k T t j)) σ
            (decLeftLen M σ T t).2 (fun p hp => rowOk_leftLen_eval h p hp)).mp hb) hpos
    rw [eval_mkAnd, hne, Bool.false_and]
    have hzero : (decLeftLen M σ T t).1 = 0 := by omega
    simp [hzero]

theorem eval_rightHeadD {k : Nat} {M : Machine k} {σ : Nat → Bool} {T t : Nat}
    (h : RowOk M σ T t) :
    Circuit.eval σ (rightHeadD M T t) = (decRight M σ T t).headD false := by
  unfold rightHeadD decRight
  by_cases hpos : 0 < (decRightLen M σ T t).1
  · have hne : Circuit.eval σ (nonemptyLen (slotCount M.Q T)
        (fun j => Circuit.inp (iRightLen M.Q k T t j))) = true :=
      (eval_nonemptyLen (slotCount M.Q T)
        (fun j => Circuit.inp (iRightLen M.Q k T t j)) σ
        (decRightLen M σ T t).2 (fun p hp => rowOk_rightLen_eval h p hp)).mpr hpos
    rw [eval_mkAnd, hne, Bool.true_and]
    rw [headD_range_map (fun j => σ (iRightCont M.Q k T t j))
      (decRightLen M σ T t).1 hpos]
    rfl
  · have hne : Circuit.eval σ (nonemptyLen (slotCount M.Q T)
        (fun j => Circuit.inp (iRightLen M.Q k T t j))) = false := by
      cases hb : Circuit.eval σ (nonemptyLen (slotCount M.Q T)
          (fun j => Circuit.inp (iRightLen M.Q k T t j))) with
      | false => rfl
      | true =>
          exact absurd ((eval_nonemptyLen (slotCount M.Q T)
            (fun j => Circuit.inp (iRightLen M.Q k T t j)) σ
            (decRightLen M σ T t).2 (fun p hp => rowOk_rightLen_eval h p hp)).mp hb) hpos
    rw [eval_mkAnd, hne, Bool.false_and]
    have hzero : (decRightLen M σ T t).1 = 0 := by omega
    simp [hzero]


/-! ### Extraction of the circuit structure -/

theorem eval_stepCircuit_iff (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (σ : Nat → Bool) :
    Circuit.eval σ (stepCircuit M args T t) = true ↔
      ∀ (q : Fin M.Q) (ρ : Fin k → Option Bool) (w : Bool),
        Circuit.eval σ (transitionConstraint M args T t q ρ w) = true := by
  unfold stepCircuit
  rw [eval_mkAll_flatMap]
  constructor
  · intro h q ρ w
    have hq := h q (List.mem_finRange q)
    rw [eval_mkAll_flatMap] at hq
    have hρ := hq ρ (mem_allReads k ρ)
    rw [eval_mkAll_map] at hρ
    exact hρ w (by cases w <;> simp)
  · intro h q hq
    rw [eval_mkAll_flatMap]
    intro ρ hρ
    rw [eval_mkAll_map]
    intro w hw
    exact h q ρ w

theorem eval_tableauCircuit_iff (M : Machine k) (args : Fin k → BinStr) (T : Nat)
    (σ : Nat → Bool) :
    Circuit.eval σ (tableauCircuit M args T) = true ↔
      Circuit.eval σ (startCircuit M args T) = true ∧
      (∀ t, t < T + 1 → Circuit.eval σ (rowNonempty M T t) = true) ∧
      (∀ t, t < T → Circuit.eval σ (stepCircuit M args T t) = true) ∧
      Circuit.eval σ (finalCircuit M T) = true := by
  simp [tableauCircuit, List.mem_range]

theorem eval_finalCircuit_iff (M : Machine k) (T : Nat) (σ : Nat → Bool) :
    Circuit.eval σ (finalCircuit M T) = true ↔
      ∃ q, q ∈ List.finRange M.Q ∧ (M.isHalt q && M.accept q) = true ∧
        σ (iState M.Q k T T q.1) = true := by
  simp [finalCircuit, List.mem_filter]

/-- The start constraint forces row `0` to be the start configuration. -/
theorem start_sound (M : Machine k) (args : Fin k → BinStr) (T : Nat) (σ : Nat → Bool)
    (h : Circuit.eval σ (startCircuit M args T) = true) :
    RowOk M σ T 0 ∧ decRow M args σ T 0 = startCfg M args := by
  simp [startCircuit] at h
  obtain ⟨hs, hh, hll, _hlc, hcell, hrl, _hrc⟩ := h
  have hs' : ∀ q : Fin M.Q, σ (iState M.Q k T 0 q.1) = true ↔ q = M.start := by
    intro q
    rw [← hs q, decide_eq_true_eq]
  have hh' : ∀ (i : Fin k) (p : Fin (slotCount M.Q T)),
      σ (iHead M.Q k T 0 i.1 p.1) = true ↔ p = ⟨0, slotCount_pos M.Q T⟩ := by
    intro i p
    rw [← hh i p.1 p.2, decide_eq_true_eq]
    constructor
    · intro hp; exact Fin.ext hp
    · intro hp; exact congrArg Fin.val hp
  have hll' : ∀ j : Fin (slotCount M.Q T),
      σ (iLeftLen M.Q k T 0 j.1) = true ↔ j = ⟨0, slotCount_pos M.Q T⟩ := by
    intro j
    rw [← hll j.1 j.2, decide_eq_true_eq]
    constructor
    · intro hp; exact Fin.ext hp
    · intro hp; exact congrArg Fin.val hp
  have hrl' : ∀ j : Fin (slotCount M.Q T),
      σ (iRightLen M.Q k T 0 j.1) = true ↔ j = ⟨0, slotCount_pos M.Q T⟩ := by
    intro j
    rw [← hrl j.1 j.2, decide_eq_true_eq]
    constructor
    · intro hp; exact Fin.ext hp
    · intro hp; exact congrArg Fin.val hp
  have hcell' : decCell M σ T 0 = false := by
    unfold decCell; rw [← hcell]
  refine ⟨rowOk_of (qs := M.start)
    (ps := fun _ => (⟨0, slotCount_pos M.Q T⟩ : Fin (slotCount M.Q T)))
    (ll := ⟨0, slotCount_pos M.Q T⟩) (rl := ⟨0, slotCount_pos M.Q T⟩)
    hs' hh' hll' hrl', ?_⟩
  unfold decRow decWork startCfg
  simp only [hcell']
  have hL : decLeft M σ T 0 = [] := by
    unfold decLeft; rw [decLeftLen_eq hll']; rfl
  have hR : decRight M σ T 0 = [] := by
    unfold decRight; rw [decRightLen_eq hrl']; rfl
  have hIn : (fun i => (⟨args i, (decHead M σ T 0 i).1⟩ : InTape))
      = (fun i => (⟨args i, 0⟩ : InTape)) := by
    funext i; rw [decHead_eq (fun p' => hh' i p')]
  rw [decState_eq hs', hL, hR, hIn]
  rfl

/-- The final constraint forces the last row's state to halt accepting. -/
theorem final_sound (M : Machine k) (T : Nat) (σ : Nat → Bool)
    (hrow : RowOk M σ T T)
    (h : Circuit.eval σ (finalCircuit M T) = true) :
    M.isHalt (decState M σ T T) = true ∧ M.accept (decState M σ T T) = true := by
  rw [eval_finalCircuit_iff] at h
  obtain ⟨q, hq_mem, hq_acc, hq_bit⟩ := h
  have hq_eq : q = decState M σ T T := (hrow.1 q).mp hq_bit
  rw [← hq_eq]
  exact (Bool.and_eq_true _ _).mp hq_acc


/-- Update of a tape-side content list under a head motion. -/
def tapeSideUpdate (wv : Bool) (d : Dir) (l : List Bool) : List Bool :=
  match d with
  | Dir.R => wv :: l
  | Dir.L => l.tail
  | Dir.N => l

/-- The left content list after one work-head motion. -/
theorem decLeft_shift (M : Machine k) (σ : Nat → Bool) (T t : Nat) (wd : Dir) (wv : Bool)
    (hlenNext : (decLeftLen M σ T (t + 1)).1 = shiftIdx (decLeftLen M σ T t).1 wd)
    (hlenLt : shiftIdx (decLeftLen M σ T t).1 wd < slotCount M.Q T)
    (hcont : ∀ j, j < slotCount M.Q T →
        σ (iLeftCont M.Q k T (t + 1) j)
          = Circuit.eval σ (contShift (slotCount M.Q T)
              (fun j' => Circuit.inp (iLeftCont M.Q k T t j')) wd (mkLit wv) j)) :
    decLeft M σ T (t + 1) = tapeSideUpdate wv wd (decLeft M σ T t) := by
  unfold decLeft
  cases wd with
  | R =>
      rw [hlenNext]; simp only [shiftIdx, tapeSideUpdate]
      rw [show (List.range ((decLeftLen M σ T t).1 + 1)).map
            (fun j => σ (iLeftCont M.Q k T (t + 1) j))
          = (List.range ((decLeftLen M σ T t).1 + 1)).map
            (fun j => Circuit.eval σ (contShift (slotCount M.Q T)
              (fun j' => Circuit.inp (iLeftCont M.Q k T t j')) Dir.R (mkLit wv) j)) from by
        apply List.map_congr_left
        intro j hj
        exact hcont j (by have := List.mem_range.mp hj; omega)]
      rw [show (List.range ((decLeftLen M σ T t).1 + 1)).map
            (fun j => Circuit.eval σ (contShift (slotCount M.Q T)
              (fun j' => Circuit.inp (iLeftCont M.Q k T t j')) Dir.R (mkLit wv) j))
          = (List.range ((decLeftLen M σ T t).1 + 1)).map
            (fun j => if j = 0 then wv else σ (iLeftCont M.Q k T t (j - 1))) from by
        apply List.map_congr_left
        intro j _
        rw [eval_contShift_R]
        by_cases h0 : j = 0 <;> simp [h0, eval_mkLit]]
      rw [shiftR_map wv (fun j => σ (iLeftCont M.Q k T t j)) (decLeftLen M σ T t).1]
  | L =>
      rw [hlenNext]; simp only [shiftIdx, tapeSideUpdate]
      rw [show (List.range ((decLeftLen M σ T t).1 - 1)).map
            (fun j => σ (iLeftCont M.Q k T (t + 1) j))
          = (List.range ((decLeftLen M σ T t).1 - 1)).map
            (fun j => Circuit.eval σ (contShift (slotCount M.Q T)
              (fun j' => Circuit.inp (iLeftCont M.Q k T t j')) Dir.L (mkLit wv) j)) from by
        apply List.map_congr_left
        intro j hj
        exact hcont j (by have := List.mem_range.mp hj; omega)]
      rw [show (List.range ((decLeftLen M σ T t).1 - 1)).map
            (fun j => Circuit.eval σ (contShift (slotCount M.Q T)
              (fun j' => Circuit.inp (iLeftCont M.Q k T t j')) Dir.L (mkLit wv) j))
          = (List.range ((decLeftLen M σ T t).1 - 1)).map
            (fun j => σ (iLeftCont M.Q k T t (j + 1))) from by
        apply List.map_congr_left
        intro j hj
        rw [eval_contShift_L]
        have hjlt : j < (decLeftLen M σ T t).1 - 1 := List.mem_range.mp hj
        have hcur : (decLeftLen M σ T t).1 < slotCount M.Q T := (decLeftLen M σ T t).2
        have : j + 1 < slotCount M.Q T := by omega
        simp [this]]
      rw [shiftL_map (fun j => σ (iLeftCont M.Q k T t j)) (decLeftLen M σ T t).1]
  | N =>
      rw [hlenNext]; simp only [shiftIdx, tapeSideUpdate]
      rw [show (List.range (decLeftLen M σ T t).1).map
            (fun j => σ (iLeftCont M.Q k T (t + 1) j))
          = (List.range (decLeftLen M σ T t).1).map
            (fun j => σ (iLeftCont M.Q k T t j)) from by
        apply List.map_congr_left
        intro j hj
        have := hcont j (by have := List.mem_range.mp hj; omega)
        rw [this]
        simp [contShift]]

/-- The right content list after one work-head motion (mirrored). -/
theorem decRight_shift (M : Machine k) (σ : Nat → Bool) (T t : Nat) (wd : Dir) (wv : Bool)
    (hlenNext : (decRightLen M σ T (t + 1)).1 = shiftIdx (decRightLen M σ T t).1 (swapDir wd))
    (hlenLt : shiftIdx (decRightLen M σ T t).1 (swapDir wd) < slotCount M.Q T)
    (hcont : ∀ j, j < slotCount M.Q T →
        σ (iRightCont M.Q k T (t + 1) j)
          = Circuit.eval σ (contShift (slotCount M.Q T)
              (fun j' => Circuit.inp (iRightCont M.Q k T t j')) (swapDir wd) (mkLit wv) j)) :
    decRight M σ T (t + 1) = tapeSideUpdate wv (swapDir wd) (decRight M σ T t) := by
  unfold decRight
  cases wd with
  | R =>
      simp only [swapDir] at hlenNext hcont ⊢
      rw [hlenNext]; simp only [shiftIdx, tapeSideUpdate]
      rw [show (List.range ((decRightLen M σ T t).1 - 1)).map
            (fun j => σ (iRightCont M.Q k T (t + 1) j))
          = (List.range ((decRightLen M σ T t).1 - 1)).map
            (fun j => Circuit.eval σ (contShift (slotCount M.Q T)
              (fun j' => Circuit.inp (iRightCont M.Q k T t j')) Dir.L (mkLit wv) j)) from by
        apply List.map_congr_left
        intro j hj
        exact hcont j (by have := List.mem_range.mp hj; omega)]
      rw [show (List.range ((decRightLen M σ T t).1 - 1)).map
            (fun j => Circuit.eval σ (contShift (slotCount M.Q T)
              (fun j' => Circuit.inp (iRightCont M.Q k T t j')) Dir.L (mkLit wv) j))
          = (List.range ((decRightLen M σ T t).1 - 1)).map
            (fun j => σ (iRightCont M.Q k T t (j + 1))) from by
        apply List.map_congr_left
        intro j hj
        rw [eval_contShift_L]
        have hjlt : j < (decRightLen M σ T t).1 - 1 := List.mem_range.mp hj
        have hcur : (decRightLen M σ T t).1 < slotCount M.Q T := (decRightLen M σ T t).2
        have : j + 1 < slotCount M.Q T := by omega
        simp [this]]
      rw [shiftL_map (fun j => σ (iRightCont M.Q k T t j)) (decRightLen M σ T t).1]
  | L =>
      simp only [swapDir] at hlenNext hcont ⊢
      rw [hlenNext]; simp only [shiftIdx, tapeSideUpdate]
      rw [show (List.range ((decRightLen M σ T t).1 + 1)).map
            (fun j => σ (iRightCont M.Q k T (t + 1) j))
          = (List.range ((decRightLen M σ T t).1 + 1)).map
            (fun j => Circuit.eval σ (contShift (slotCount M.Q T)
              (fun j' => Circuit.inp (iRightCont M.Q k T t j')) Dir.R (mkLit wv) j)) from by
        apply List.map_congr_left
        intro j hj
        exact hcont j (by have := List.mem_range.mp hj; omega)]
      rw [show (List.range ((decRightLen M σ T t).1 + 1)).map
            (fun j => Circuit.eval σ (contShift (slotCount M.Q T)
              (fun j' => Circuit.inp (iRightCont M.Q k T t j')) Dir.R (mkLit wv) j))
          = (List.range ((decRightLen M σ T t).1 + 1)).map
            (fun j => if j = 0 then wv else σ (iRightCont M.Q k T t (j - 1))) from by
        apply List.map_congr_left
        intro j _
        rw [eval_contShift_R]
        by_cases h0 : j = 0 <;> simp [h0, eval_mkLit]]
      rw [shiftR_map wv (fun j => σ (iRightCont M.Q k T t j)) (decRightLen M σ T t).1]
  | N =>
      simp only [swapDir] at hlenNext hcont ⊢
      rw [hlenNext]; simp only [shiftIdx, tapeSideUpdate]
      rw [show (List.range (decRightLen M σ T t).1).map
            (fun j => σ (iRightCont M.Q k T (t + 1) j))
          = (List.range (decRightLen M σ T t).1).map
            (fun j => σ (iRightCont M.Q k T t j)) from by
        apply List.map_congr_left
        intro j hj
        have := hcont j (by have := List.mem_range.mp hj; omega)
        rw [this]
        simp [contShift]]


theorem eval_cellNext {k : Nat} {M : Machine k} {σ : Nat → Bool} {T t : Nat}
    (hrow : RowOk M σ T t) (wv : Bool) (wd : Dir) :
    Circuit.eval σ (cellNext M T t wv wd)
      = (Tape.move (Tape.write (decWork M σ T t) wv) wd).cell := by
  cases wd with
  | N => simp [cellNext, Tape.move, Tape.write]
  | R =>
      show Circuit.eval σ (rightHeadD M T t) = (decWork M σ T t).right.headD false
      rw [eval_rightHeadD hrow]; rfl
  | L =>
      show Circuit.eval σ (leftHeadD M T t) = (decWork M σ T t).left.headD false
      rw [eval_leftHeadD hrow]; rfl

/-- One step of the circuit at row `t` forces row `t+1` to be the raw update of
row `t`, provided row `t` is well formed. -/
theorem nextRow_sound (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (σ : Nat → Bool) (q0 : Fin M.Q) (wv : Bool) (wd : Dir) (ids : Fin k → Dir)
    (hrow : RowOk M σ T t)
    (hnn : Circuit.eval σ (rowNonempty M T (t + 1)) = true)
    (h : Circuit.eval σ (nextRowConstraint M T t q0 wv wd ids) = true) :
    RowOk M σ T (t + 1) ∧
      decRow M args σ T (t + 1) = rawNext M (decRow M args σ T t) q0 wv wd ids := by
  simp [nextRowConstraint] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hsc2 : 2 ≤ slotCount M.Q T := slotCount_two_le M T
  obtain ⟨hqne, hheadNe, hleftNe, hrightNe⟩ := (eval_rowNonempty M σ T (t + 1)).mp hnn
  -- state
  have hsNext : ∀ q' : Fin M.Q, σ (iState M.Q k T (t + 1) q'.1) = true ↔ q' = q0 := by
    intro q'; rw [← h1 q', decide_eq_true_eq]
  have hdecState : decState M σ T (t + 1) = q0 := decState_eq hsNext
  -- heads
  have hgh : ∀ (i : Fin k) (p : Nat), p < slotCount M.Q T →
      (Circuit.eval σ ((fun j' => Circuit.inp (iHead M.Q k T t i.1 j')) p) = true ↔
        p = (decHead M σ T t i).1) := by
    intro i p hp; simpa using rowOk_head_eval hrow i p hp
  have hps_lt : ∀ i : Fin k,
      shiftIdx (decHead M σ T t i).1 (ids i) < slotCount M.Q T := by
    intro i
    obtain ⟨pne, hpne_mem, hpne_true⟩ := hheadNe i (List.mem_finRange i)
    have hpne_lt : pne < slotCount M.Q T := List.mem_range.mp hpne_mem
    have hev : Circuit.eval σ (ohShift (slotCount M.Q T)
        (fun j' => Circuit.inp (iHead M.Q k T t i.1 j')) (ids i) pne) = true := by
      rw [h2 i pne hpne_lt]; exact hpne_true
    have hsh := (eval_ohShift (g := fun j' => Circuit.inp (iHead M.Q k T t i.1 j')) hsc2 (decHead M σ T t i).2 (hgh i) (ids i) pne hpne_lt).mp hev
    rw [← hsh]; exact hpne_lt
  have hheadUniq : ∀ (i : Fin k) (p' : Fin (slotCount M.Q T)),
      σ (iHead M.Q k T (t + 1) i.1 p'.1) = true ↔
        p' = (⟨shiftIdx (decHead M σ T t i).1 (ids i), hps_lt i⟩ :
          Fin (slotCount M.Q T)) := by
    intro i p'
    rw [← h2 i p'.1 p'.2]
    rw [eval_ohShift (g := fun j' => Circuit.inp (iHead M.Q k T t i.1 j')) hsc2 (decHead M σ T t i).2 (hgh i) (ids i) p'.1 p'.2]
    exact ⟨fun hh => Fin.ext hh, fun hh => congrArg Fin.val hh⟩
  have hdecHead : ∀ i : Fin k, decHead M σ T (t + 1) i
      = (⟨shiftIdx (decHead M σ T t i).1 (ids i), hps_lt i⟩ : Fin (slotCount M.Q T)) :=
    fun i => decHead_eq (hheadUniq i)
  -- left length
  have hgl : ∀ (p : Nat), p < slotCount M.Q T →
      (Circuit.eval σ ((fun j' => Circuit.inp (iLeftLen M.Q k T t j')) p) = true ↔
        p = (decLeftLen M σ T t).1) := by
    intro p hp; simpa using rowOk_leftLen_eval hrow p hp
  have hll_lt : shiftIdx (decLeftLen M σ T t).1 wd < slotCount M.Q T := by
    obtain ⟨j, hj_mem, hj_true⟩ := hleftNe
    have hj_lt : j < slotCount M.Q T := List.mem_range.mp hj_mem
    have hev : Circuit.eval σ (ohShift (slotCount M.Q T)
        (fun j' => Circuit.inp (iLeftLen M.Q k T t j')) wd j) = true := by
      rw [h3 j hj_lt]; exact hj_true
    have hsh := (eval_ohShift (g := fun j' => Circuit.inp (iLeftLen M.Q k T t j')) hsc2 (decLeftLen M σ T t).2 hgl wd j hj_lt).mp hev
    rw [← hsh]; exact hj_lt
  have hleftUniq : ∀ p' : Fin (slotCount M.Q T),
      σ (iLeftLen M.Q k T (t + 1) p'.1) = true ↔
        p' = (⟨shiftIdx (decLeftLen M σ T t).1 wd, hll_lt⟩ :
          Fin (slotCount M.Q T)) := by
    intro p'
    rw [← h3 p'.1 p'.2]
    rw [eval_ohShift (g := fun j' => Circuit.inp (iLeftLen M.Q k T t j')) hsc2 (decLeftLen M σ T t).2 hgl wd p'.1 p'.2]
    exact ⟨fun hh => Fin.ext hh, fun hh => congrArg Fin.val hh⟩
  have hdecLeftLen : decLeftLen M σ T (t + 1)
      = (⟨shiftIdx (decLeftLen M σ T t).1 wd, hll_lt⟩ : Fin (slotCount M.Q T)) :=
    decLeftLen_eq hleftUniq
  -- right length
  have hgr : ∀ (p : Nat), p < slotCount M.Q T →
      (Circuit.eval σ ((fun j' => Circuit.inp (iRightLen M.Q k T t j')) p) = true ↔
        p = (decRightLen M σ T t).1) := by
    intro p hp; simpa using rowOk_rightLen_eval hrow p hp
  have hrl_lt : shiftIdx (decRightLen M σ T t).1 (swapDir wd) < slotCount M.Q T := by
    obtain ⟨j, hj_mem, hj_true⟩ := hrightNe
    have hj_lt : j < slotCount M.Q T := List.mem_range.mp hj_mem
    have hev : Circuit.eval σ (ohShift (slotCount M.Q T)
        (fun j' => Circuit.inp (iRightLen M.Q k T t j')) (swapDir wd) j) = true := by
      rw [h6 j hj_lt]; exact hj_true
    have hsh := (eval_ohShift (g := fun j' => Circuit.inp (iRightLen M.Q k T t j')) hsc2 (decRightLen M σ T t).2 hgr (swapDir wd) j hj_lt).mp hev
    rw [← hsh]; exact hj_lt
  have hrightUniq : ∀ p' : Fin (slotCount M.Q T),
      σ (iRightLen M.Q k T (t + 1) p'.1) = true ↔
        p' = (⟨shiftIdx (decRightLen M σ T t).1 (swapDir wd), hrl_lt⟩ :
          Fin (slotCount M.Q T)) := by
    intro p'
    rw [← h6 p'.1 p'.2]
    rw [eval_ohShift (g := fun j' => Circuit.inp (iRightLen M.Q k T t j')) hsc2 (decRightLen M σ T t).2 hgr (swapDir wd) p'.1 p'.2]
    exact ⟨fun hh => Fin.ext hh, fun hh => congrArg Fin.val hh⟩
  have hdecRightLen : decRightLen M σ T (t + 1)
      = (⟨shiftIdx (decRightLen M σ T t).1 (swapDir wd), hrl_lt⟩ : Fin (slotCount M.Q T)) :=
    decRightLen_eq hrightUniq
  -- contents
  have hlenNextL : (decLeftLen M σ T (t + 1)).1 = shiftIdx (decLeftLen M σ T t).1 wd :=
    congrArg Fin.val hdecLeftLen
  have hlenNextR : (decRightLen M σ T (t + 1)).1
      = shiftIdx (decRightLen M σ T t).1 (swapDir wd) :=
    congrArg Fin.val hdecRightLen
  have hlEq : decLeft M σ T (t + 1) = tapeSideUpdate wv wd (decLeft M σ T t) :=
    decLeft_shift M σ T t wd wv hlenNextL hll_lt (fun j hj => (h4 j hj).symm)
  have hrEq : decRight M σ T (t + 1) = tapeSideUpdate wv (swapDir wd) (decRight M σ T t) :=
    decRight_shift M σ T t wd wv hlenNextR hrl_lt (fun j hj => (h7 j hj).symm)
  have hcEq : decCell M σ T (t + 1)
      = (Tape.move (Tape.write (decWork M σ T t) wv) wd).cell := by
    unfold decCell
    rw [← h5]
    exact eval_cellNext hrow wv wd
  refine ⟨?_, ?_⟩
  · exact rowOk_of (qs := q0)
      (ps := fun i => (⟨shiftIdx (decHead M σ T t i).1 (ids i), hps_lt i⟩ :
        Fin (slotCount M.Q T)))
      (ll := ⟨shiftIdx (decLeftLen M σ T t).1 wd, hll_lt⟩)
      (rl := ⟨shiftIdx (decRightLen M σ T t).1 (swapDir wd), hrl_lt⟩)
      hsNext hheadUniq hleftUniq hrightUniq
  · have hIn : (fun i => (⟨args i, (decHead M σ T (t + 1) i).1⟩ : InTape))
        = (fun i => InTape.move ((decRow M args σ T t).inputs i) (ids i)) := by
      funext i
      rw [show (decRow M args σ T t).inputs i
          = (⟨args i, (decHead M σ T t i).1⟩ : InTape) from rfl]
      rw [hdecHead i]
      change (⟨args i, shiftIdx (decHead M σ T t i).1 (ids i)⟩ : InTape)
        = InTape.move (⟨args i, (decHead M σ T t i).1⟩ : InTape) (ids i)
      cases ids i <;> rfl
    have hWork : decWork M σ T (t + 1)
        = Tape.move (Tape.write (decWork M σ T t) wv) wd := by
      unfold decWork
      cases wd with
      | R =>
          simp only [Tape.move, Tape.moveR, Tape.write]
          rw [hlEq, hcEq, hrEq]
          simp [tapeSideUpdate, swapDir, Tape.move, Tape.moveR, Tape.moveL, Tape.write, decWork]
      | L =>
          simp only [Tape.move, Tape.moveL, Tape.write]
          rw [hlEq, hcEq, hrEq]
          simp [tapeSideUpdate, swapDir, Tape.move, Tape.moveR, Tape.moveL, Tape.write, decWork]
      | N =>
          simp only [Tape.move, Tape.write]
          rw [hlEq, hcEq, hrEq]
          simp [tapeSideUpdate, swapDir, Tape.move, Tape.moveR, Tape.moveL, Tape.write, decWork]
    have hs : (decRow M args σ T (t + 1)).state
        = (rawNext M (decRow M args σ T t) q0 wv wd ids).state := by
      simp only [decRow, rawNext]; rw [hdecState]
    have hi : (decRow M args σ T (t + 1)).inputs
        = (rawNext M (decRow M args σ T t) q0 wv wd ids).inputs := by
      simp only [decRow, rawNext]; exact hIn
    have hw : (decRow M args σ T (t + 1)).work
        = (rawNext M (decRow M args σ T t) q0 wv wd ids).work := by
      simp only [decRow, rawNext]; exact hWork
    rw [show decRow M args σ T (t + 1)
          = (⟨(decRow M args σ T (t + 1)).state,
              (decRow M args σ T (t + 1)).inputs,
              (decRow M args σ T (t + 1)).work⟩ : Config k M) from rfl,
        show rawNext M (decRow M args σ T t) q0 wv wd ids
          = (⟨(rawNext M (decRow M args σ T t) q0 wv wd ids).state,
              (rawNext M (decRow M args σ T t) q0 wv wd ids).inputs,
              (rawNext M (decRow M args σ T t) q0 wv wd ids).work⟩ : Config k M) from rfl,
        Config.mk.injEq]
    exact ⟨hs, hi, hw⟩


/-- One step of the whole step circuit: given a well-formed row `t` and the
next row's non-emptiness, the circuit forces row `t+1` to be `stepCfg` of
row `t`. -/
theorem step_sound (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (σ : Nat → Bool)
    (hrow : RowOk M σ T t)
    (hnn : Circuit.eval σ (rowNonempty M T (t + 1)) = true)
    (hstep : Circuit.eval σ (stepCircuit M args T t) = true) :
    RowOk M σ T (t + 1) ∧
      decRow M args σ T (t + 1) = stepCfg M (decRow M args σ T t) := by
  let qD : Fin M.Q := decState M σ T t
  let reads : Fin k → Option Bool := fun i => (args i)[(decHead M σ T t i).1]?
  let wD : Bool := decCell M σ T t
  have hT := (eval_stepCircuit_iff M args T t σ).mp hstep qD reads wD
  have hact : Circuit.eval σ (activeMatch M args T t qD reads wD) = true :=
    (eval_activeMatch M args T t σ qD reads wD hrow).mpr ⟨rfl, fun i => rfl, rfl⟩
  have hT' : Circuit.eval σ (mkImp (activeMatch M args T t qD reads wD)
      (nextRowConstraint M T t (M.step qD reads wD).1 (M.step qD reads wD).2.1
        (M.step qD reads wD).2.2.1 (M.step qD reads wD).2.2.2)) = true := by
    simpa [transitionConstraint] using hT
  have hnext : Circuit.eval σ (nextRowConstraint M T t (M.step qD reads wD).1
      (M.step qD reads wD).2.1 (M.step qD reads wD).2.2.1 (M.step qD reads wD).2.2.2) = true :=
    (eval_mkImp σ _ _).mp hT' hact
  obtain ⟨hrowNext, hdec⟩ := nextRow_sound M args T t σ
    (M.step qD reads wD).1 (M.step qD reads wD).2.1 (M.step qD reads wD).2.2.1
    (M.step qD reads wD).2.2.2 hrow hnn hnext
  refine ⟨hrowNext, ?_⟩
  rw [hdec, show stepCfg M (decRow M args σ T t)
      = rawNext M (decRow M args σ T t)
          (M.step (decRow M args σ T t).state
            (fun i => InTape.read ((decRow M args σ T t).inputs i))
            (decRow M args σ T t).work.cell).1
          (M.step (decRow M args σ T t).state
            (fun i => InTape.read ((decRow M args σ T t).inputs i))
            (decRow M args σ T t).work.cell).2.1
          (M.step (decRow M args σ T t).state
            (fun i => InTape.read ((decRow M args σ T t).inputs i))
            (decRow M args σ T t).work.cell).2.2.1
          (M.step (decRow M args σ T t).state
            (fun i => InTape.read ((decRow M args σ T t).inputs i))
            (decRow M args σ T t).work.cell).2.2.2 from stepCfg_eq_rawNext M _]
  simp only [qD, reads, wD, decRow, InTape.read, decWork]


/-- **Soundness**: any satisfying assignment of the tableau circuit decodes to a
genuine run that halts accepting. -/
theorem tableau_sound (M : Machine k) (args : Fin k → BinStr) (T : Nat)
    (σ : Nat → Bool) (h : Circuit.eval σ (tableauCircuit M args T) = true) :
    Tableau M args T (decRow M args σ T) := by
  rw [eval_tableauCircuit_iff] at h
  obtain ⟨hstart, hnonempty, hstep, hfinal⟩ := h
  obtain ⟨hrow0, hdec0⟩ := start_sound M args T σ hstart
  have hrowAll : ∀ t, t ≤ T → RowOk M σ T t := by
    intro t
    induction t with
    | zero => intro _; exact hrow0
    | succ n ih =>
        intro hn
        exact (step_sound M args T n σ (ih (by omega))
          (hnonempty (n + 1) (by omega)) (hstep n (by omega))).1
  refine ⟨hdec0, ?_, ?_, ?_⟩
  · intro t ht
    exact (step_sound M args T t σ (hrowAll t (by omega))
      (hnonempty (t + 1) (by omega)) (hstep t ht)).2
  · exact (final_sound M T σ (hrowAll T (Nat.le_refl T)) hfinal).1
  · exact (final_sound M T σ (hrowAll T (Nat.le_refl T)) hfinal).2

/-- **Soundness, satisfiability form**: if the tableau circuit is satisfiable
for some assignment, then the machine halts accepting within `T` steps. -/
theorem sat_imp_acceptsWithin (M : Machine k) (args : Fin k → BinStr) (T : Nat)
    (h : ∃ σ, Circuit.eval σ (tableauCircuit M args T) = true) :
    AcceptsWithin M args T := by
  obtain ⟨σ, hσ⟩ := h
  exact (exists_tableau_iff M args T).mp ⟨decRow M args σ T, tableau_sound M args T σ hσ⟩


/-! ## What remains

The gate-count bound is proved: `numGates_tableauCircuit_le` states
`(tableauCircuit M args T).numGates ≤ (2*T+3) * (gateB M.Q k T + 1) + 2`,
where `gateB` is the explicit closed-form sum of the start, row, step, and
final bounds, built from the gadget bounds `numGates_ohShift_le`,
`numGates_contShift_le`, `numGates_nonemptyLen_le`, `numGates_leftHeadD_le`,
`numGates_rightHeadD_le`, `numGates_cellNext_le`, `numGates_readMatchTape_le`,
`numGates_readMatch_le`, `numGates_workMatch_le`, `numGates_activeMatch_le`,
`numGates_nextRowConstraint_le`, `numGates_transitionConstraint_le`,
`numGates_stepCircuit_le`, `numGates_startCircuit_le`,
`numGates_rowNonempty_le`, and `numGates_finalCircuit_le`.  For fixed `Q,k`
this is `O(T^3)` (dominant term `Q * 3^k * (k*sc+Q) * sc` with
`sc = Q+T+1`); no `C*(T+1)^3` corollary is stated because it would need
nonlinear arithmetic not available without Mathlib.
The remaining `MachineToCircuit` step is also open, for a structural reason:
the tableau witness is the run itself, so `tableauCircuit` is indexed by the
full input tuple `args`.  A `CircVerifier` for `V x ·` instead needs a circuit
that *computes* `stepCfg` from the verifier's witness bits, not one that checks
a supplied run.  See the `PVNP.CookLevin` header for the isolated obligation.
-/

#print axioms tableau_sound
#print axioms sat_imp_acceptsWithin
#print axioms exists_tableau_iff
#print axioms decRow_encSigma

/-! ## Completeness of the static clauses -/

theorem eval_startCircuit_iff (M : Machine k) (args : Fin k → BinStr) (T : Nat)
    (σ : Nat → Bool) :
    Circuit.eval σ (startCircuit M args T) = true ↔
      (∀ q : Fin M.Q, decide (q = M.start) = σ (iState M.Q k T 0 q.1)) ∧
      (∀ (i : Fin k) (p : Nat), p < slotCount M.Q T →
        decide (p = 0) = σ (iHead M.Q k T 0 i.1 p)) ∧
      (∀ j, j < slotCount M.Q T →
        decide (j = 0) = σ (iLeftLen M.Q k T 0 j)) ∧
      (∀ j, j < slotCount M.Q T → σ (iLeftCont M.Q k T 0 j) = false) ∧
      (σ (iCell M.Q k T 0) = false) ∧
      (∀ j, j < slotCount M.Q T →
        decide (j = 0) = σ (iRightLen M.Q k T 0 j)) ∧
      (∀ j, j < slotCount M.Q T → σ (iRightCont M.Q k T 0 j) = false) := by
  simp [startCircuit]

theorem eval_nextRowConstraint_iff (M : Machine k) (T t : Nat) (q0 : Fin M.Q)
    (wv : Bool) (wd : Dir) (ids : Fin k → Dir) (σ : Nat → Bool) :
    Circuit.eval σ (nextRowConstraint M T t q0 wv wd ids) = true ↔
      (∀ a : Fin M.Q, decide (a = q0) = σ (iState M.Q k T (t + 1) a.1)) ∧
      (∀ (a : Fin k) (a_1 : Nat), a_1 < slotCount M.Q T →
        Circuit.eval σ (ohShift (slotCount M.Q T)
          (fun j' => Circuit.inp (iHead M.Q k T t a.1 j')) (ids a) a_1)
          = σ (iHead M.Q k T (t + 1) a.1 a_1)) ∧
      (∀ a, a < slotCount M.Q T →
        Circuit.eval σ (ohShift (slotCount M.Q T)
          (fun j' => Circuit.inp (iLeftLen M.Q k T t j')) wd a)
          = σ (iLeftLen M.Q k T (t + 1) a)) ∧
      (∀ a, a < slotCount M.Q T →
        Circuit.eval σ (contShift (slotCount M.Q T)
          (fun j' => Circuit.inp (iLeftCont M.Q k T t j')) wd (mkLit wv) a)
          = σ (iLeftCont M.Q k T (t + 1) a)) ∧
      (Circuit.eval σ (cellNext M T t wv wd) = σ (iCell M.Q k T (t + 1))) ∧
      (∀ a, a < slotCount M.Q T →
        Circuit.eval σ (ohShift (slotCount M.Q T)
          (fun j' => Circuit.inp (iRightLen M.Q k T t j')) (swapDir wd) a)
          = σ (iRightLen M.Q k T (t + 1) a)) ∧
      (∀ a, a < slotCount M.Q T →
        Circuit.eval σ (contShift (slotCount M.Q T)
          (fun j' => Circuit.inp (iRightCont M.Q k T t j')) (swapDir wd) (mkLit wv) a)
          = σ (iRightCont M.Q k T (t + 1) a)) := by
  simp [nextRowConstraint]

/-- The start row of a tableau evaluates to true under its induced assignment. -/
theorem start_complete (M : Machine k) (args : Fin k → BinStr) (T : Nat)
    (cfg : Nat → Config k M) (h0 : cfg 0 = startCfg M args) :
    Circuit.eval (encSigma M cfg T) (startCircuit M args T) = true := by
  rw [eval_startCircuit_iff]
  have hjsc : ∀ j : Fin (slotCount M.Q T), j.1 < slotCount M.Q T := fun j => j.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    simp only [iState]
    rw [encSigma_state M cfg T 0 q.1 q.2 (by have := q.2; unfold slotCount; omega)]
    rw [h0]
    simp [startCfg, eq_comm]
  · intro i p hp
    rw [encSigma_head M cfg T 0 i p hp]
    rw [h0]
    simp [startCfg, eq_comm]
  · intro j hj
    rw [encSigma_leftLen M cfg T 0 j hj]
    rw [h0]
    simp [startCfg, Tape.blank, eq_comm]
  · intro j hj
    rw [encSigma_leftCont M cfg T 0 j hj]
    rw [h0]
    simp [startCfg, Tape.blank]
  · rw [encSigma_cell M cfg T 0]
    rw [h0]
    simp [startCfg, Tape.blank]
  · intro j hj
    rw [encSigma_rightLen M cfg T 0 j hj]
    rw [h0]
    simp [startCfg, Tape.blank, eq_comm]
  · intro j hj
    rw [encSigma_rightCont M cfg T 0 j hj]
    rw [h0]
    simp [startCfg, Tape.blank]

/-- Bound bundle for a tableau row. -/
theorem tableau_bounds (M : Machine k) (args : Fin k → BinStr) (T : Nat)
    (cfg : Nat → Config k M) (hcfg : Tableau M args T cfg) {t : Nat} (ht : t ≤ T) :
    (∀ i, ((cfg t).inputs i).pos < slotCount M.Q T) ∧
    (cfg t).work.left.length < slotCount M.Q T ∧
    (cfg t).work.right.length < slotCount M.Q T ∧
    (∀ i, ((cfg t).inputs i).data = args i) := by
  have htT := tableau_forced hcfg t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have := run_head_from_start M args t i
    rw [← htT] at this
    unfold slotCount; omega
  · have := run_left_from_start M args t
    rw [← htT] at this
    unfold slotCount; omega
  · have := run_right_from_start M args t
    rw [← htT] at this
    unfold slotCount; omega
  · intro i
    have := run_inputs_data_from_start M args t i
    rw [← htT] at this
    exact this

/-- Every one-hot field of a tableau row is non-empty. -/
theorem rowNonempty_complete (M : Machine k) (args : Fin k → BinStr) (T : Nat)
    (cfg : Nat → Config k M) (hcfg : Tableau M args T cfg) {t : Nat} (ht : t ≤ T) :
    Circuit.eval (encSigma M cfg T) (rowNonempty M T t) = true := by
  obtain ⟨hpos, hl, hr, _hd⟩ := tableau_bounds M args T cfg hcfg ht
  rw [eval_rowNonempty]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨(cfg t).state, List.mem_finRange _, ?_⟩
    simp only [iState]
    rw [encSigma_state M cfg T t (cfg t).state.1 (cfg t).state.2
      (by have := (cfg t).state.2; unfold slotCount; omega)]
    exact decide_eq_true rfl
  · intro i _
    refine ⟨((cfg t).inputs i).pos, List.mem_range.mpr (hpos i), ?_⟩
    rw [encSigma_head M cfg T t i ((cfg t).inputs i).pos (hpos i)]
    exact decide_eq_true rfl
  · refine ⟨(cfg t).work.left.length, List.mem_range.mpr hl, ?_⟩
    rw [encSigma_leftLen M cfg T t (cfg t).work.left.length hl]
    exact decide_eq_true rfl
  · refine ⟨(cfg t).work.right.length, List.mem_range.mpr hr, ?_⟩
    rw [encSigma_rightLen M cfg T t (cfg t).work.right.length hr]
    exact decide_eq_true rfl

/-- The final row of an accepting tableau evaluates the final constraint. -/
theorem final_complete (M : Machine k) (args : Fin k → BinStr) (T : Nat)
    (cfg : Nat → Config k M) (hcfg : Tableau M args T cfg) :
    Circuit.eval (encSigma M cfg T) (finalCircuit M T) = true := by
  rw [eval_finalCircuit_iff]
  refine ⟨(cfg T).state, List.mem_finRange _, ?_, ?_⟩
  · exact (Bool.and_eq_true _ _).mpr ⟨hcfg.2.2.1, hcfg.2.2.2⟩
  · simp only [iState]
    rw [encSigma_state M cfg T T (cfg T).state.1 (cfg T).state.2
      (by have := (cfg T).state.2; unfold slotCount; omega)]
    exact decide_eq_true rfl


/-! ## Completeness of the step clause -/

theorem cons_getD (a : Bool) (l : List Bool) (j : Nat) :
    ((a :: l)[j]?.getD false) = if j = 0 then a else l[j - 1]?.getD false := by
  cases j with
  | zero => simp
  | succ k => simp [List.getElem?_cons_succ]

theorem tapeSideUpdate_length (wv : Bool) (d : Dir) (l : List Bool) :
    (tapeSideUpdate wv d l).length = shiftIdx l.length d := by
  cases d <;> simp [tapeSideUpdate, shiftIdx, List.length_tail]

theorem contShift_eval_left (M : Machine k) (cfg : Nat → Config k M) (T t : Nat)
    (wd : Dir) (wv : Bool) (j : Nat) (hj : j < slotCount M.Q T)
    (hlen : (cfg t).work.left.length < slotCount M.Q T)
    (hcont : ∀ j', j' < slotCount M.Q T →
      encSigma M cfg T (iLeftCont M.Q k T t j') = (cfg t).work.left[j']?.getD false) :
    Circuit.eval (encSigma M cfg T)
        (contShift (slotCount M.Q T) (fun j' => Circuit.inp (iLeftCont M.Q k T t j'))
          wd (mkLit wv) j)
      = (tapeSideUpdate wv wd ((cfg t).work.left))[j]?.getD false := by
  cases wd with
  | R =>
      rw [eval_contShift_R, eval_mkLit, tapeSideUpdate, cons_getD]
      by_cases h0 : j = 0
      · simp [h0]
      · simp only [h0, if_false, eval_inp]
        rw [hcont (j - 1) (by omega)]
  | L =>
      rw [eval_contShift_L, tapeSideUpdate]
      by_cases hjc : j + 1 < slotCount M.Q T
      · simp only [hjc, dif_pos, eval_inp]
        rw [hcont (j + 1) hjc, List.getElem?_tail]
      · simp only [hjc, dif_neg, Bool.false_eq_true]
        rw [List.getElem?_tail, List.getElem?_eq_none (by omega)]
        simp
  | N =>
      rw [eval_contShift_N, tapeSideUpdate]
      exact hcont j hj

theorem contShift_eval_right (M : Machine k) (cfg : Nat → Config k M) (T t : Nat)
    (wd : Dir) (wv : Bool) (j : Nat) (hj : j < slotCount M.Q T)
    (hlen : (cfg t).work.right.length < slotCount M.Q T)
    (hcont : ∀ j', j' < slotCount M.Q T →
      encSigma M cfg T (iRightCont M.Q k T t j') = (cfg t).work.right[j']?.getD false) :
    Circuit.eval (encSigma M cfg T)
        (contShift (slotCount M.Q T) (fun j' => Circuit.inp (iRightCont M.Q k T t j'))
          (swapDir wd) (mkLit wv) j)
      = (tapeSideUpdate wv (swapDir wd) ((cfg t).work.right))[j]?.getD false := by
  cases wd with
  | R =>
      simp only [swapDir]
      rw [eval_contShift_L, tapeSideUpdate]
      by_cases hjc : j + 1 < slotCount M.Q T
      · simp only [hjc, dif_pos, eval_inp]
        rw [hcont (j + 1) hjc, List.getElem?_tail]
      · simp only [hjc, dif_neg, Bool.false_eq_true]
        rw [List.getElem?_tail, List.getElem?_eq_none (by omega)]
        simp
  | L =>
      simp only [swapDir]
      rw [eval_contShift_R, eval_mkLit, tapeSideUpdate, cons_getD]
      by_cases h0 : j = 0
      · simp [h0]
      · simp only [h0, if_false, eval_inp]
        rw [hcont (j - 1) (by omega)]
  | N =>
      simp only [swapDir]
      rw [eval_contShift_N, tapeSideUpdate]
      exact hcont j hj


/-- Completeness of a single `nextRowConstraint`: if row `t+1` is the raw update
of row `t`, the constraint evaluates to true under the induced assignment. -/
theorem nextRow_complete (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (cfg : Nat → Config k M) (q0 : Fin M.Q) (wv : Bool) (wd : Dir) (ids : Fin k → Dir)
    (hpos : ∀ i, ((cfg t).inputs i).pos < slotCount M.Q T)
    (hl : (cfg t).work.left.length < slotCount M.Q T)
    (hr : (cfg t).work.right.length < slotCount M.Q T)
    (hdat : ∀ i, ((cfg t).inputs i).data = args i)
    (hpos1 : ∀ i, ((cfg (t + 1)).inputs i).pos < slotCount M.Q T)
    (hl1 : (cfg (t + 1)).work.left.length < slotCount M.Q T)
    (hr1 : (cfg (t + 1)).work.right.length < slotCount M.Q T)
    (hdat1 : ∀ i, ((cfg (t + 1)).inputs i).data = args i)
    (hstep : cfg (t + 1) = rawNext M (cfg t) q0 wv wd ids) :
    Circuit.eval (encSigma M cfg T) (nextRowConstraint M T t q0 wv wd ids) = true := by
  have hrowT := rowOk_encSigma M cfg T t hpos hl hr
  have hdecT := decRow_encSigma M args cfg T t hdat hpos hl hr
  have hdecT1 := decRow_encSigma M args cfg T (t + 1) hdat1 hpos1 hl1 hr1
  have hstateT : decState M (encSigma M cfg T) T t = (cfg t).state := by
    simpa [decRow] using congrArg Config.state hdecT
  have hheadT : ∀ i, (decHead M (encSigma M cfg T) T t i).1 = ((cfg t).inputs i).pos := by
    intro i
    have := congrArg (fun c : Config k M => (c.inputs i).pos) hdecT
    simpa [decRow] using this
  have hleftT : decLeft M (encSigma M cfg T) T t = (cfg t).work.left := by
    have := congrArg (fun c : Config k M => c.work.left) hdecT
    simpa [decRow, decWork] using this
  have hrightT : decRight M (encSigma M cfg T) T t = (cfg t).work.right := by
    have := congrArg (fun c : Config k M => c.work.right) hdecT
    simpa [decRow, decWork] using this
  have hleftLenT : (decLeftLen M (encSigma M cfg T) T t).1 = (cfg t).work.left.length := by
    rw [← congrArg List.length hleftT]; simp [decLeft]
  have hrightLenT : (decRightLen M (encSigma M cfg T) T t).1 = (cfg t).work.right.length := by
    rw [← congrArg List.length hrightT]; simp [decRight]
  have hdw : decWork M (encSigma M cfg T) T t = (cfg t).work := by
    simpa [decRow, decWork] using congrArg Config.work hdecT
  have hstateQ : (cfg (t + 1)).state = q0 := by rw [hstep]; rfl
  have hheadQ : ∀ i, ((cfg (t + 1)).inputs i).pos
      = shiftIdx ((cfg t).inputs i).pos (ids i) := by
    intro i; rw [hstep]; unfold rawNext; exact InTape.move_pos _ _
  have hleftQ : (cfg (t + 1)).work.left = tapeSideUpdate wv wd ((cfg t).work.left) := by
    rw [hstep]; unfold rawNext; cases wd <;> rfl
  have hrightQ : (cfg (t + 1)).work.right
      = tapeSideUpdate wv (swapDir wd) ((cfg t).work.right) := by
    rw [hstep]; unfold rawNext; cases wd <;> rfl
  have hcellQ : (cfg (t + 1)).work.cell
      = (Tape.move (Tape.write (cfg t).work wv) wd).cell := by
    rw [hstep]; unfold rawNext; rfl
  have hleftLenQ : (cfg (t + 1)).work.left.length
      = shiftIdx ((cfg t).work.left.length) wd := by
    rw [hleftQ, tapeSideUpdate_length]
  have hrightLenQ : (cfg (t + 1)).work.right.length
      = shiftIdx ((cfg t).work.right.length) (swapDir wd) := by
    rw [hrightQ, tapeSideUpdate_length]
  have hsc2 : 2 ≤ slotCount M.Q T := slotCount_two_le M T
  rw [eval_nextRowConstraint_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp only [iState]
    rw [encSigma_state M cfg T (t + 1) a.1 a.2 (by have := a.2; unfold slotCount; omega)]
    rw [hstateQ]
    simp [eq_comm]
  · intro a a_1 ha1
    apply Bool.eq_iff_iff.mpr
    rw [eval_ohShift (g := fun j' => Circuit.inp (iHead M.Q k T t a.1 j')) hsc2
        (decHead M (encSigma M cfg T) T t a).2
        (fun p hp => by simpa using rowOk_head_eval hrowT a p hp) (ids a) a_1 ha1]
    rw [hheadT a]
    rw [encSigma_head M cfg T (t + 1) a a_1 ha1, hheadQ a, decide_eq_true_eq]
    exact eq_comm
  · intro a ha
    apply Bool.eq_iff_iff.mpr
    rw [eval_ohShift (g := fun j' => Circuit.inp (iLeftLen M.Q k T t j')) hsc2
        (decLeftLen M (encSigma M cfg T) T t).2
        (fun p hp => by simpa using rowOk_leftLen_eval hrowT p hp) wd a ha]
    rw [encSigma_leftLen M cfg T (t + 1) a ha, decide_eq_true_eq, hleftLenQ, ← hleftLenT]
    exact eq_comm
  · intro a ha
    rw [encSigma_leftCont M cfg T (t + 1) a ha, hleftQ]
    exact contShift_eval_left M cfg T t wd wv a ha hl
      (fun j' hj => encSigma_leftCont M cfg T t j' hj)
  · rw [encSigma_cell M cfg T (t + 1), hcellQ, ← hdw]
    exact eval_cellNext hrowT wv wd
  · intro a ha
    apply Bool.eq_iff_iff.mpr
    rw [eval_ohShift (g := fun j' => Circuit.inp (iRightLen M.Q k T t j')) hsc2
        (decRightLen M (encSigma M cfg T) T t).2
        (fun p hp => by simpa using rowOk_rightLen_eval hrowT p hp) (swapDir wd) a ha]
    rw [encSigma_rightLen M cfg T (t + 1) a ha, decide_eq_true_eq, hrightLenQ, ← hrightLenT]
    exact eq_comm
  · intro a ha
    rw [encSigma_rightCont M cfg T (t + 1) a ha, hrightQ]
    exact contShift_eval_right M cfg T t wd wv a ha hr
      (fun j' hj => encSigma_rightCont M cfg T t j' hj)


/-- Completeness of one step constraint under the induced assignment. -/
theorem step_complete (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (cfg : Nat → Config k M) (hcfg : Tableau M args T cfg) (ht : t < T) :
    Circuit.eval (encSigma M cfg T) (stepCircuit M args T t) = true := by
  obtain ⟨hposT, hlT, hrT, hdatT⟩ := tableau_bounds M args T cfg hcfg (by omega : t ≤ T)
  obtain ⟨hposT1, hlT1, hrT1, hdatT1⟩ := tableau_bounds M args T cfg hcfg (by omega : t + 1 ≤ T)
  have hrowT := rowOk_encSigma M cfg T t hposT hlT hrT
  have hdecT := decRow_encSigma M args cfg T t hdatT hposT hlT hrT
  have hstateT : decState M (encSigma M cfg T) T t = (cfg t).state := by
    simpa [decRow] using congrArg Config.state hdecT
  have hheadT : ∀ i, (decHead M (encSigma M cfg T) T t i).1 = ((cfg t).inputs i).pos := by
    intro i
    have := congrArg (fun c : Config k M => (c.inputs i).pos) hdecT
    simpa [decRow] using this
  have hdw : decWork M (encSigma M cfg T) T t = (cfg t).work := by
    simpa [decRow, decWork] using congrArg Config.work hdecT
  rw [eval_stepCircuit_iff]
  intro q ρ w
  rw [show Circuit.eval (encSigma M cfg T) (transitionConstraint M args T t q ρ w) = true ↔
        (Circuit.eval (encSigma M cfg T) (activeMatch M args T t q ρ w) = true →
         Circuit.eval (encSigma M cfg T) (nextRowConstraint M T t (M.step q ρ w).1
            (M.step q ρ w).2.1 (M.step q ρ w).2.2.1 (M.step q ρ w).2.2.2) = true) from by
      simp [transitionConstraint, eval_mkImp]]
  intro hact
  obtain ⟨hq, hreads, hw⟩ :=
    (eval_activeMatch M args T t (encSigma M cfg T) q ρ w hrowT).mp hact
  have hreadsEq : (fun i => InTape.read ((cfg t).inputs i))
      = (fun i => (args i)[(decHead M (encSigma M cfg T) T t i).1]?) := by
    funext i
    have hposi : ((cfg t).inputs i).pos = (decHead M (encSigma M cfg T) T t i).1 :=
      (hheadT i).symm
    have hdatai : ((cfg t).inputs i).data = args i := hdatT i
    unfold InTape.read
    rw [hdatai, hposi]
  have hcellEq : (cfg t).work.cell = decCell M (encSigma M cfg T) T t := by
    rw [← hdw]; rfl
  have hstepEq : cfg (t + 1)
      = rawNext M (cfg t) (M.step q ρ w).1 (M.step q ρ w).2.1
          (M.step q ρ w).2.2.1 (M.step q ρ w).2.2.2 := by
    rw [hcfg.2.1 t ht,
      show stepCfg M (cfg t) = rawNext M (cfg t)
          (M.step (cfg t).state (fun i => InTape.read ((cfg t).inputs i))
            (cfg t).work.cell).1
          (M.step (cfg t).state (fun i => InTape.read ((cfg t).inputs i))
            (cfg t).work.cell).2.1
          (M.step (cfg t).state (fun i => InTape.read ((cfg t).inputs i))
            (cfg t).work.cell).2.2.1
          (M.step (cfg t).state (fun i => InTape.read ((cfg t).inputs i))
            (cfg t).work.cell).2.2.2 from stepCfg_eq_rawNext M (cfg t)]
    have hMs : M.step (cfg t).state (fun i => InTape.read ((cfg t).inputs i))
        (cfg t).work.cell = M.step q ρ w := by
      rw [show (cfg t).state = decState M (encSigma M cfg T) T t from hstateT.symm,
        hreadsEq, hcellEq]
      congr 1
      · exact hq.symm
      · funext i; exact (hreads i).symm
      · exact hw.symm
    rw [hMs]
  exact nextRow_complete M args T t cfg (M.step q ρ w).1 (M.step q ρ w).2.1
    (M.step q ρ w).2.2.1 (M.step q ρ w).2.2.2
    hposT hlT hrT hdatT hposT1 hlT1 hrT1 hdatT1 hstepEq

/-- **Completeness**: every accepting tableau induces a satisfying assignment. -/
theorem tableau_complete (M : Machine k) (args : Fin k → BinStr) (T : Nat)
    (cfg : Nat → Config k M) (hcfg : Tableau M args T cfg) :
    Circuit.eval (encSigma M cfg T) (tableauCircuit M args T) = true := by
  rw [eval_tableauCircuit_iff]
  exact ⟨start_complete M args T cfg hcfg.1,
    (fun t ht => rowNonempty_complete M args T cfg hcfg (by omega)),
    (fun t ht => step_complete M args T t cfg hcfg ht),
    final_complete M args T cfg hcfg⟩

/-- **The full equivalence**: the tableau circuit is satisfiable exactly when
the machine halts accepting within `T` steps.  This removes the one-directional
caveat on `sat_imp_acceptsWithin`. -/
theorem sat_iff_run (M : Machine k) (args : Fin k → BinStr) (T : Nat) :
    (∃ σ, Circuit.eval σ (tableauCircuit M args T) = true) ↔ AcceptsWithin M args T := by
  constructor
  · exact sat_imp_acceptsWithin M args T
  · intro hacc
    obtain ⟨cfg, hcfg⟩ := (exists_tableau_iff M args T).mpr hacc
    exact ⟨encSigma M cfg T, tableau_complete M args T cfg hcfg⟩

/-! ## Gate-count bound -/

theorem sum_map_const {α : Type} (l : List α) (b : Nat) :
    (l.map (fun _ => b)).sum = l.length * b := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      rw [Nat.succ_mul]; omega

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (h : ∀ a, a ∈ l → (f a).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have ha : (f a).length ≤ B := h a (by simp)
      have has : (as.flatMap f).length ≤ as.length * B :=
        ih (fun b hb => h b (by simp [hb]))
      have := Nat.add_le_add ha has
      rw [show (as.length + 1) * B = as.length * B + B from by rw [Nat.succ_mul]]
      omega

theorem allReads_length_le (k : Nat) : (allReads k).length ≤ 3 ^ k := by
  induction k with
  | zero => simp [allReads]
  | succ k ih =>
      rw [allReads, List.length_flatMap]
      have h3 : List.map (fun g : Fin k → Option Bool =>
            ([consFin Option.none g, consFin (some false) g,
              consFin (some true) g] : List (Fin (k + 1) → Option Bool)).length)
          (allReads k) = List.map (fun _ => 3) (allReads k) := by
        apply List.map_congr_left
        intro g _
        simp
      rw [h3, sum_map_const (allReads k) 3]
      rw [show 3 ^ (k + 1) = 3 ^ k * 3 from Nat.pow_succ 3 k]
      exact Nat.mul_le_mul_right 3 ih

@[simp] theorem numGates_mkTrue : mkTrue.numGates = 2 := rfl
@[simp] theorem numGates_mkFalse : mkFalse.numGates = 2 := rfl

theorem numGates_mkLit_le (b : Bool) : (mkLit b).numGates ≤ 2 := by
  cases b <;> simp [mkLit]

theorem numGates_mkAnd_le (a b : Circuit) :
    (mkAnd a b).numGates ≤ a.numGates + b.numGates + 1 := by
  simp [mkAnd, Circuit.numGates] <;> omega

theorem numGates_mkImp_le (a b : Circuit) :
    (mkImp a b).numGates ≤ a.numGates + b.numGates + 2 := by
  simp [mkImp, Circuit.numGates] <;> omega

theorem numGates_mkEq_le (a b : Circuit) :
    (mkEq a b).numGates ≤ 2 * a.numGates + 2 * b.numGates + 6 := by
  simp [mkEq, mkXor, Circuit.numGates]
  omega

theorem numGates_mkAll_le (L : List Circuit) (B : Nat)
    (h : ∀ c, c ∈ L → c.numGates ≤ B) :
    (mkAll L).numGates ≤ L.length * (B + 1) + 2 := by
  induction L with
  | nil => simp [mkAll]
  | cons c cs ih =>
      have hc : c.numGates ≤ B := h c (by simp)
      have hcs : (mkAll cs).numGates ≤ cs.length * (B + 1) + 2 :=
        ih (fun d hd => h d (by simp [hd]))
      simp only [mkAll, Circuit.numGates, List.length_cons]
      rw [show (cs.length + 1) * (B + 1) = cs.length * (B + 1) + (B + 1) from by
        rw [Nat.succ_mul]]
      omega

theorem numGates_mkAny_le (L : List Circuit) (B : Nat)
    (h : ∀ c, c ∈ L → c.numGates ≤ B) :
    (mkAny L).numGates ≤ L.length * (B + 1) + 2 := by
  induction L with
  | nil => simp [mkAny]
  | cons c cs ih =>
      have hc : c.numGates ≤ B := h c (by simp)
      have hcs : (mkAny cs).numGates ≤ cs.length * (B + 1) + 2 :=
        ih (fun d hd => h d (by simp [hd]))
      simp only [mkAny, Circuit.numGates, List.length_cons]
      rw [show (cs.length + 1) * (B + 1) = cs.length * (B + 1) + (B + 1) from by
        rw [Nat.succ_mul]]
      omega


/-- Start-clause gate bound. -/
def startGateB (Q k T : Nat) : Nat :=
  (Q + k * slotCount Q T + 4 * slotCount Q T + 1) * 11 + 2

/-- Row-nonemptiness gate bound. -/
def rowGateB (Q k T : Nat) : Nat :=
  (k + 3) * ((slotCount Q T + 2) + 1) + 2

/-- Final-clause gate bound. -/
def finalGateB (Q : Nat) : Nat := Q + 3

/-- Read-match gate bound. -/
def readGateB (Q k T : Nat) : Nat := k * (slotCount Q T + 3) + 2

/-- Active-match gate bound. -/
def activeGateB (Q k T : Nat) : Nat := readGateB Q k T + 3

/-- Number of clauses in a `nextRowConstraint`. -/
def nextLenB (Q k T : Nat) : Nat := Q + k * slotCount Q T + 4 * slotCount Q T + 1

/-- Next-row constraint gate bound. -/
def nextGateB (Q k T : Nat) : Nat :=
  nextLenB Q k T * ((2 * slotCount Q T + 12) + 1) + 2

/-- Transition-constraint gate bound. -/
def transGateB (Q k T : Nat) : Nat := activeGateB Q k T + nextGateB Q k T + 2

/-- Step-circuit gate bound. -/
def stepGateB (Q k T : Nat) : Nat :=
  (Q * 3 ^ k * 2) * (transGateB Q k T + 1) + 2

/-- Combined gate bound for the whole tableau circuit. -/
def gateB (Q k T : Nat) : Nat :=
  startGateB Q k T + rowGateB Q k T + stepGateB Q k T + finalGateB Q

theorem numGates_ohShift_le (sc j : Nat) (f : Nat → Circuit) (d : Dir)
    (hf : ∀ p, (f p).numGates = 0) :
    (ohShift sc f d j).numGates ≤ 2 := by
  cases d with
  | N => simp only [ohShift]; rw [hf j]; omega
  | R =>
      by_cases h : j = 0
      · subst j; simp [ohShift]
      · simp only [ohShift]
        rw [if_neg h, hf (j - 1)]; omega
  | L =>
      by_cases h : j = 0
      · subst j
        simp only [ohShift, ite_true, mkOr, Circuit.numGates]
        rw [hf 0, hf 1]; omega
      · simp only [ohShift]
        rw [if_neg h]
        by_cases hc : j + 1 < sc
        · rw [dif_pos hc, hf (j + 1)]; omega
        · rw [dif_neg hc]; simp

theorem numGates_contShift_le (sc j : Nat) (f : Nat → Circuit) (d : Dir)
    (wFirst : Circuit) (hf : ∀ p, (f p).numGates = 0) (hw : wFirst.numGates ≤ 2) :
    (contShift sc f d wFirst j).numGates ≤ 2 := by
  cases d with
  | N => simp only [contShift]; rw [hf j]; omega
  | R =>
      simp only [contShift]
      by_cases h : j = 0
      · rw [if_pos h]; omega
      · rw [if_neg h, hf (j - 1)]; omega
  | L =>
      simp only [contShift]
      by_cases hc : j + 1 < sc
      · rw [dif_pos hc, hf (j + 1)]; omega
      · rw [dif_neg hc]; simp

theorem numGates_mkAny_inp_le (L : List Circuit) (h : ∀ c, c ∈ L → c.numGates = 0) :
    (mkAny L).numGates ≤ L.length + 2 := by
  have := numGates_mkAny_le L 0 (fun c hc => by have := h c hc; omega)
  simpa using this

theorem numGates_nonemptyLen_le (sc : Nat) (f : Nat → Circuit)
    (hf : ∀ p, (f p).numGates = 0) :
    (nonemptyLen sc f).numGates ≤ sc + 2 := by
  unfold nonemptyLen
  have hlen : (List.filter (fun j => decide (0 < j)) (List.range sc)).length ≤ sc := by
    have := List.length_filter_le (fun j => decide (0 < j)) (List.range sc)
    simpa using this
  have h := numGates_mkAny_inp_le
    (List.map f (List.filter (fun j => decide (0 < j)) (List.range sc)))
    (fun c hc => by
      rw [List.mem_map] at hc
      obtain ⟨p, _, rfl⟩ := hc
      exact hf p)
  rw [List.length_map] at h
  omega

theorem numGates_leftHeadD_le (M : Machine k) (T t : Nat) :
    (leftHeadD M T t).numGates ≤ slotCount M.Q T + 3 := by
  unfold leftHeadD
  have hn := numGates_nonemptyLen_le (slotCount M.Q T)
    (fun j => Circuit.inp (iLeftLen M.Q k T t j)) (fun j => rfl)
  have ha := numGates_mkAnd_le
    (nonemptyLen (slotCount M.Q T) (fun j => Circuit.inp (iLeftLen M.Q k T t j)))
    (Circuit.inp (iLeftCont M.Q k T t 0))
  have hi : (Circuit.inp (iLeftCont M.Q k T t 0)).numGates = 0 := rfl
  rw [hi] at ha
  omega

theorem numGates_rightHeadD_le (M : Machine k) (T t : Nat) :
    (rightHeadD M T t).numGates ≤ slotCount M.Q T + 3 := by
  unfold rightHeadD
  have hn := numGates_nonemptyLen_le (slotCount M.Q T)
    (fun j => Circuit.inp (iRightLen M.Q k T t j)) (fun j => rfl)
  have ha := numGates_mkAnd_le
    (nonemptyLen (slotCount M.Q T) (fun j => Circuit.inp (iRightLen M.Q k T t j)))
    (Circuit.inp (iRightCont M.Q k T t 0))
  have hi : (Circuit.inp (iRightCont M.Q k T t 0)).numGates = 0 := rfl
  rw [hi] at ha
  omega

theorem numGates_cellNext_le (M : Machine k) (T t : Nat) (wv : Bool) (wd : Dir) :
    (cellNext M T t wv wd).numGates ≤ slotCount M.Q T + 3 := by
  cases wd with
  | N =>
      simp only [cellNext]
      have := numGates_mkLit_le wv
      omega
  | R => simp only [cellNext]; exact numGates_rightHeadD_le M T t
  | L => simp only [cellNext]; exact numGates_leftHeadD_le M T t

theorem numGates_readMatchTape_le (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (i : Fin k) (o : Option Bool) :
    (readMatchTape M args T t i o).numGates ≤ slotCount M.Q T + 2 := by
  unfold readMatchTape
  have hlen : (List.filter (fun p => decide ((args i)[p]? = o))
      (List.range (slotCount M.Q T))).length ≤ slotCount M.Q T := by
    have := List.length_filter_le (fun p => decide ((args i)[p]? = o))
      (List.range (slotCount M.Q T))
    simpa using this
  have h := numGates_mkAny_inp_le
    (List.map (fun p => Circuit.inp (iHead M.Q k T t i.1 p))
      (List.filter (fun p => decide ((args i)[p]? = o)) (List.range (slotCount M.Q T))))
    (fun c hc => by rw [List.mem_map] at hc; obtain ⟨p, _, rfl⟩ := hc; rfl)
  rw [List.length_map] at h
  omega

theorem numGates_readMatch_le (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (ρ : Fin k → Option Bool) :
    (readMatch M args T t ρ).numGates ≤ readGateB M.Q k T := by
  unfold readMatch readGateB
  have h := numGates_mkAll_le
    (List.map (fun i => readMatchTape M args T t i (ρ i)) (List.finRange k))
    (slotCount M.Q T + 2)
    (fun c hc => by
      rw [List.mem_map] at hc
      obtain ⟨i, _, rfl⟩ := hc
      exact numGates_readMatchTape_le M args T t i (ρ i))
  rw [List.length_map, List.length_finRange] at h
  rw [show (slotCount M.Q T + 2) + 1 = slotCount M.Q T + 3 by omega] at h
  exact h

theorem numGates_workMatch_le (M : Machine k) (T t : Nat) (w : Bool) :
    (workMatch M T t w).numGates ≤ 1 := by
  cases w <;> simp [workMatch, Circuit.numGates]

theorem numGates_activeMatch_le (M : Machine k) (args : Fin k → BinStr) (T t : Nat)
    (q : Fin M.Q) (ρ : Fin k → Option Bool) (w : Bool) :
    (activeMatch M args T t q ρ w).numGates ≤ activeGateB M.Q k T := by
  unfold activeMatch activeGateB readGateB
  have hr := numGates_readMatch_le M args T t ρ
  have hw := numGates_workMatch_le M T t w
  have hin : (Circuit.inp (iState M.Q k T t q.1)).numGates = 0 := rfl
  have h1 := numGates_mkAnd_le (readMatch M args T t ρ) (workMatch M T t w)
  have h2 := numGates_mkAnd_le (Circuit.inp (iState M.Q k T t q.1))
    (mkAnd (readMatch M args T t ρ) (workMatch M T t w))
  rw [hin] at h2
  unfold readGateB at hr
  omega


theorem mkAll_bound_gen (L : List Circuit) (B lenB : Nat)
    (hm : ∀ c, c ∈ L → c.numGates ≤ B) (hl : L.length ≤ lenB) :
    (mkAll L).numGates ≤ lenB * (B + 1) + 2 := by
  have h := numGates_mkAll_le L B hm
  have h2 := Nat.mul_le_mul_right (B + 1) hl
  omega

theorem mkEq_inp_bound (a : Circuit) (i : Nat) (B : Nat) (ha : a.numGates ≤ B) :
    (mkEq a (Circuit.inp i)).numGates ≤ 2 * B + 6 := by
  have h := numGates_mkEq_le a (Circuit.inp i)
  have hi : (Circuit.inp i).numGates = 0 := rfl
  rw [hi] at h
  omega


theorem numGates_le_of_mem_map {α : Type} {l : List α} {f : α → Circuit} {B : Nat}
    (h : ∀ x, x ∈ l → (f x).numGates ≤ B) : ∀ c, c ∈ l.map f → c.numGates ≤ B := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  exact h x hx

theorem numGates_le_of_mem_flatMap {α : Type} {l : List α} {f : α → List Circuit} {B : Nat}
    (h : ∀ x, x ∈ l → ∀ c, c ∈ f x → c.numGates ≤ B) :
    ∀ c, c ∈ l.flatMap f → c.numGates ≤ B := by
  intro c hc
  obtain ⟨x, hx, hc'⟩ := List.mem_flatMap.mp hc
  exact h x hx c hc'

theorem numGates_le_of_mem_append {L₁ L₂ : List Circuit} {B : Nat}
    (h₁ : ∀ c, c ∈ L₁ → c.numGates ≤ B) (h₂ : ∀ c, c ∈ L₂ → c.numGates ≤ B) :
    ∀ c, c ∈ L₁ ++ L₂ → c.numGates ≤ B := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h₁ c h
  · exact h₂ c h

theorem numGates_nextRowConstraint_le (M : Machine k) (T t : Nat) (q0 : Fin M.Q)
    (wv : Bool) (wd : Dir) (ids : Fin k → Dir) :
    (nextRowConstraint M T t q0 wv wd ids).numGates ≤ nextGateB M.Q k T := by
  let L : List Circuit := List.map (fun q' => mkEq (mkLit (decide (q' = q0))) (Circuit.inp (iState M.Q k T (t + 1) q'.1))) (List.finRange M.Q) ++ List.flatMap (fun i => List.map (fun j => mkEq (ohShift (slotCount M.Q T) (fun j' => Circuit.inp (iHead M.Q k T t i.1 j')) (ids i) j) (Circuit.inp (iHead M.Q k T (t + 1) i.1 j))) (List.range (slotCount M.Q T))) (List.finRange k) ++ List.map (fun j => mkEq (ohShift (slotCount M.Q T) (fun j' => Circuit.inp (iLeftLen M.Q k T t j')) wd j) (Circuit.inp (iLeftLen M.Q k T (t + 1) j))) (List.range (slotCount M.Q T)) ++ List.map (fun j => mkEq (contShift (slotCount M.Q T) (fun j' => Circuit.inp (iLeftCont M.Q k T t j')) wd (mkLit wv) j) (Circuit.inp (iLeftCont M.Q k T (t + 1) j))) (List.range (slotCount M.Q T)) ++ [mkEq (cellNext M T t wv wd) (Circuit.inp (iCell M.Q k T (t + 1)))] ++ List.map (fun j => mkEq (ohShift (slotCount M.Q T) (fun j' => Circuit.inp (iRightLen M.Q k T t j')) (swapDir wd) j) (Circuit.inp (iRightLen M.Q k T (t + 1) j))) (List.range (slotCount M.Q T)) ++ List.map (fun j => mkEq (contShift (slotCount M.Q T) (fun j' => Circuit.inp (iRightCont M.Q k T t j')) (swapDir wd) (mkLit wv) j) (Circuit.inp (iRightCont M.Q k T (t + 1) j))) (List.range (slotCount M.Q T))
  have hEq : nextRowConstraint M T t q0 wv wd ids = mkAll L := rfl
  rw [hEq]
  have h1 : ∀ c, c ∈ (List.map (fun q' => mkEq (mkLit (decide (q' = q0))) (Circuit.inp (iState M.Q k T (t + 1) q'.1))) (List.finRange M.Q)) → c.numGates ≤ 2 * slotCount M.Q T + 12 :=
    numGates_le_of_mem_map (fun q' _ => by
      exact Nat.le_trans (mkEq_inp_bound _ _ 2 (numGates_mkLit_le _)) (by omega))
  have h2 : ∀ c, c ∈ (List.flatMap (fun i => List.map (fun j => mkEq (ohShift (slotCount M.Q T) (fun j' => Circuit.inp (iHead M.Q k T t i.1 j')) (ids i) j) (Circuit.inp (iHead M.Q k T (t + 1) i.1 j))) (List.range (slotCount M.Q T))) (List.finRange k)) → c.numGates ≤ 2 * slotCount M.Q T + 12 :=
    numGates_le_of_mem_flatMap (fun i _ c hc => by
      exact numGates_le_of_mem_map (fun j _ => by
        exact Nat.le_trans
          (mkEq_inp_bound _ _ 2 (numGates_ohShift_le _ _ _ _ (fun p => rfl)))
          (by omega)) c hc)
  have h3 : ∀ c, c ∈ (List.map (fun j => mkEq (ohShift (slotCount M.Q T) (fun j' => Circuit.inp (iLeftLen M.Q k T t j')) wd j) (Circuit.inp (iLeftLen M.Q k T (t + 1) j))) (List.range (slotCount M.Q T))) → c.numGates ≤ 2 * slotCount M.Q T + 12 :=
    numGates_le_of_mem_map (fun j _ => by
      exact Nat.le_trans
        (mkEq_inp_bound _ _ 2 (numGates_ohShift_le _ _ _ _ (fun p => rfl))) (by omega))
  have h4 : ∀ c, c ∈ (List.map (fun j => mkEq (contShift (slotCount M.Q T) (fun j' => Circuit.inp (iLeftCont M.Q k T t j')) wd (mkLit wv) j) (Circuit.inp (iLeftCont M.Q k T (t + 1) j))) (List.range (slotCount M.Q T))) → c.numGates ≤ 2 * slotCount M.Q T + 12 :=
    numGates_le_of_mem_map (fun j _ => by
      exact Nat.le_trans
        (mkEq_inp_bound _ _ 2
          (numGates_contShift_le _ _ _ _ _ (fun p => rfl) (numGates_mkLit_le wv)))
        (by omega))
  have h5 : ∀ c, c ∈ ([mkEq (cellNext M T t wv wd) (Circuit.inp (iCell M.Q k T (t + 1)))]) → c.numGates ≤ 2 * slotCount M.Q T + 12 := by
    intro c hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact Nat.le_trans
      (mkEq_inp_bound _ _ (slotCount M.Q T + 3) (numGates_cellNext_le M T t wv wd))
      (by omega)
  have h6 : ∀ c, c ∈ (List.map (fun j => mkEq (ohShift (slotCount M.Q T) (fun j' => Circuit.inp (iRightLen M.Q k T t j')) (swapDir wd) j) (Circuit.inp (iRightLen M.Q k T (t + 1) j))) (List.range (slotCount M.Q T))) → c.numGates ≤ 2 * slotCount M.Q T + 12 :=
    numGates_le_of_mem_map (fun j _ => by
      exact Nat.le_trans
        (mkEq_inp_bound _ _ 2 (numGates_ohShift_le _ _ _ _ (fun p => rfl))) (by omega))
  have h7 : ∀ c, c ∈ (List.map (fun j => mkEq (contShift (slotCount M.Q T) (fun j' => Circuit.inp (iRightCont M.Q k T t j')) (swapDir wd) (mkLit wv) j) (Circuit.inp (iRightCont M.Q k T (t + 1) j))) (List.range (slotCount M.Q T))) → c.numGates ≤ 2 * slotCount M.Q T + 12 :=
    numGates_le_of_mem_map (fun j _ => by
      exact Nat.le_trans
        (mkEq_inp_bound _ _ 2
          (numGates_contShift_le _ _ _ _ _ (fun p => rfl) (numGates_mkLit_le wv)))
        (by omega))
  have hcomb : ∀ c, c ∈ L → c.numGates ≤ 2 * slotCount M.Q T + 12 := by
    unfold L
    exact numGates_le_of_mem_append
      (numGates_le_of_mem_append
        (numGates_le_of_mem_append
          (numGates_le_of_mem_append
            (numGates_le_of_mem_append
              (numGates_le_of_mem_append h1 h2) h3) h4) h5) h6) h7
  refine Nat.le_trans
    (mkAll_bound_gen L (2 * slotCount M.Q T + 12) (nextLenB M.Q k T) hcomb ?hlen) ?hfin
  · unfold L
    simp only [List.length_append, List.length_map, List.length_finRange,
      List.length_range, List.length_cons, List.length_nil]
    have hhead : (List.flatMap (fun i : Fin k =>
        List.map (fun j =>
          mkEq (ohShift (slotCount M.Q T) (fun j' => Circuit.inp (iHead M.Q k T t i.1 j'))
              (ids i) j)
            (Circuit.inp (iHead M.Q k T (t + 1) i.1 j)))
          (List.range (slotCount M.Q T))) (List.finRange k)).length
        ≤ k * slotCount M.Q T := by
      have h := length_flatMap_le (List.finRange k)
        (fun i : Fin k => List.map (fun j =>
          mkEq (ohShift (slotCount M.Q T) (fun j' => Circuit.inp (iHead M.Q k T t i.1 j'))
              (ids i) j)
            (Circuit.inp (iHead M.Q k T (t + 1) i.1 j)))
          (List.range (slotCount M.Q T)))
        (slotCount M.Q T) (fun i _ => by simp)
      rw [List.length_finRange] at h
      exact h
    unfold nextLenB
    omega
  · unfold nextGateB
    omega

theorem numGates_transitionConstraint_le (M : Machine k) (args : Fin k → BinStr)
    (T t : Nat) (q : Fin M.Q) (ρ : Fin k → Option Bool) (w : Bool) :
    (transitionConstraint M args T t q ρ w).numGates ≤ transGateB M.Q k T := by
  have hEq : transitionConstraint M args T t q ρ w
      = mkImp (activeMatch M args T t q ρ w)
          (nextRowConstraint M T t (M.step q ρ w).1 (M.step q ρ w).2.1
            (M.step q ρ w).2.2.1 (M.step q ρ w).2.2.2) := rfl
  rw [hEq]
  unfold transGateB
  have ha := numGates_activeMatch_le M args T t q ρ w
  have hn := numGates_nextRowConstraint_le M T t (M.step q ρ w).1
    (M.step q ρ w).2.1 (M.step q ρ w).2.2.1 (M.step q ρ w).2.2.2
  have h := numGates_mkImp_le (activeMatch M args T t q ρ w)
    (nextRowConstraint M T t (M.step q ρ w).1 (M.step q ρ w).2.1
      (M.step q ρ w).2.2.1 (M.step q ρ w).2.2.2)
  omega

theorem numGates_stepCircuit_le (M : Machine k) (args : Fin k → BinStr) (T t : Nat) :
    (stepCircuit M args T t).numGates ≤ stepGateB M.Q k T := by
  let L : List Circuit := List.flatMap (fun q => List.flatMap (fun ρ =>
    List.map (fun w => transitionConstraint M args T t q ρ w) [false, true])
    (allReads k)) (List.finRange M.Q)
  have hEq : stepCircuit M args T t = mkAll L := rfl
  rw [hEq]
  have hmem : ∀ c, c ∈ L → c.numGates ≤ transGateB M.Q k T := by
    unfold L
    apply numGates_le_of_mem_flatMap (l := List.finRange M.Q)
      (f := fun q => List.flatMap (fun ρ => List.map
        (fun w => transitionConstraint M args T t q ρ w) [false, true]) (allReads k))
      (B := transGateB M.Q k T)
    intro q _ c hc
    exact numGates_le_of_mem_flatMap (l := allReads k)
      (f := fun ρ => List.map (fun w => transitionConstraint M args T t q ρ w) [false, true])
      (B := transGateB M.Q k T)
      (fun ρ _ c' hc' => numGates_le_of_mem_map (l := [false, true])
        (f := fun w => transitionConstraint M args T t q ρ w)
        (fun w _ => numGates_transitionConstraint_le M args T t q ρ w) c' hc') c hc
  have hlen : L.length ≤ M.Q * 3 ^ k * 2 := by
    unfold L
    have hinner : ∀ q, q ∈ List.finRange M.Q →
        (List.flatMap (fun ρ => List.map
          (fun w => transitionConstraint M args T t q ρ w) [false, true])
          (allReads k)).length ≤ 3 ^ k * 2 := by
      intro q _
      have h2 : ∀ ρ, ρ ∈ allReads k →
          (List.map (fun w => transitionConstraint M args T t q ρ w) [false, true]).length ≤ 2 := by
        intro ρ _; simp
      have h := length_flatMap_le (allReads k)
        (fun ρ => List.map (fun w => transitionConstraint M args T t q ρ w) [false, true]) 2 h2
      calc (List.flatMap (fun ρ => List.map
              (fun w => transitionConstraint M args T t q ρ w) [false, true])
              (allReads k)).length ≤ (allReads k).length * 2 := h
        _ ≤ 3 ^ k * 2 := Nat.mul_le_mul_right 2 (allReads_length_le k)
    have h := length_flatMap_le (List.finRange M.Q)
      (fun q => List.flatMap (fun ρ => List.map
        (fun w => transitionConstraint M args T t q ρ w) [false, true])
        (allReads k)) (3 ^ k * 2) hinner
    rw [List.length_finRange] at h
    calc (List.flatMap (fun q => List.flatMap (fun ρ => List.map
            (fun w => transitionConstraint M args T t q ρ w) [false, true])
            (allReads k)) (List.finRange M.Q)).length ≤ M.Q * (3 ^ k * 2) := h
      _ = M.Q * 3 ^ k * 2 := by rw [Nat.mul_assoc]
  refine Nat.le_trans
    (mkAll_bound_gen L (transGateB M.Q k T) (M.Q * 3 ^ k * 2) hmem hlen) ?_
  unfold stepGateB
  omega

theorem numGates_startCircuit_le (M : Machine k) (args : Fin k → BinStr) (T : Nat) :
    (startCircuit M args T).numGates ≤ startGateB M.Q k T := by
  let L : List Circuit := List.map (fun q => mkEq (mkLit (decide (q = M.start))) (Circuit.inp (iState M.Q k T 0 q.1))) (List.finRange M.Q) ++ List.flatMap (fun i => List.map (fun p => mkEq (mkLit (decide (p = 0))) (Circuit.inp (iHead M.Q k T 0 i.1 p))) (List.range (slotCount M.Q T))) (List.finRange k) ++ List.map (fun j => mkEq (mkLit (decide (j = 0))) (Circuit.inp (iLeftLen M.Q k T 0 j))) (List.range (slotCount M.Q T)) ++ List.map (fun j => mkEq mkFalse (Circuit.inp (iLeftCont M.Q k T 0 j))) (List.range (slotCount M.Q T)) ++ [mkEq mkFalse (Circuit.inp (iCell M.Q k T 0))] ++ List.map (fun j => mkEq (mkLit (decide (j = 0))) (Circuit.inp (iRightLen M.Q k T 0 j))) (List.range (slotCount M.Q T)) ++ List.map (fun j => mkEq mkFalse (Circuit.inp (iRightCont M.Q k T 0 j))) (List.range (slotCount M.Q T))
  have hEq : startCircuit M args T = mkAll L := rfl
  rw [hEq]
  have hA : ∀ c, c ∈ (List.map (fun q => mkEq (mkLit (decide (q = M.start)))
      (Circuit.inp (iState M.Q k T 0 q.1))) (List.finRange M.Q)) → c.numGates ≤ 10 :=
    numGates_le_of_mem_map (l := List.finRange M.Q)
      (f := fun q => mkEq (mkLit (decide (q = M.start))) (Circuit.inp (iState M.Q k T 0 q.1)))
      (B := 10) (fun q _ => Nat.le_trans (mkEq_inp_bound _ _ 2 (numGates_mkLit_le _)) (by omega))
  have hB : ∀ c, c ∈ (List.flatMap (fun i => List.map (fun p => mkEq (mkLit (decide (p = 0)))
      (Circuit.inp (iHead M.Q k T 0 i.1 p))) (List.range (slotCount M.Q T))) (List.finRange k)) →
      c.numGates ≤ 10 :=
    numGates_le_of_mem_flatMap (l := List.finRange k)
      (f := fun i => List.map (fun p => mkEq (mkLit (decide (p = 0)))
        (Circuit.inp (iHead M.Q k T 0 i.1 p))) (List.range (slotCount M.Q T))) (B := 10)
      (fun i _ c hc => numGates_le_of_mem_map (l := List.range (slotCount M.Q T))
        (f := fun p => mkEq (mkLit (decide (p = 0))) (Circuit.inp (iHead M.Q k T 0 i.1 p)))
        (B := 10) (fun p _ => Nat.le_trans (mkEq_inp_bound _ _ 2 (numGates_mkLit_le _)) (by omega)) c hc)
  have hC : ∀ c, c ∈ (List.map (fun j => mkEq (mkLit (decide (j = 0)))
      (Circuit.inp (iLeftLen M.Q k T 0 j))) (List.range (slotCount M.Q T))) → c.numGates ≤ 10 :=
    numGates_le_of_mem_map (l := List.range (slotCount M.Q T))
      (f := fun j => mkEq (mkLit (decide (j = 0))) (Circuit.inp (iLeftLen M.Q k T 0 j)))
      (B := 10) (fun j _ => Nat.le_trans (mkEq_inp_bound _ _ 2 (numGates_mkLit_le _)) (by omega))
  have hD : ∀ c, c ∈ (List.map (fun j => mkEq mkFalse
      (Circuit.inp (iLeftCont M.Q k T 0 j))) (List.range (slotCount M.Q T))) → c.numGates ≤ 10 :=
    numGates_le_of_mem_map (l := List.range (slotCount M.Q T))
      (f := fun j => mkEq mkFalse (Circuit.inp (iLeftCont M.Q k T 0 j)))
      (B := 10) (fun j _ => Nat.le_trans (mkEq_inp_bound _ _ 2 (by simp)) (by omega))
  have hE : ∀ c, c ∈ ([mkEq mkFalse (Circuit.inp (iCell M.Q k T 0))]) → c.numGates ≤ 10 := by
    intro c hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact Nat.le_trans (mkEq_inp_bound _ _ 2 (by simp)) (by omega)
  have hF : ∀ c, c ∈ (List.map (fun j => mkEq (mkLit (decide (j = 0)))
      (Circuit.inp (iRightLen M.Q k T 0 j))) (List.range (slotCount M.Q T))) → c.numGates ≤ 10 :=
    numGates_le_of_mem_map (l := List.range (slotCount M.Q T))
      (f := fun j => mkEq (mkLit (decide (j = 0))) (Circuit.inp (iRightLen M.Q k T 0 j)))
      (B := 10) (fun j _ => Nat.le_trans (mkEq_inp_bound _ _ 2 (numGates_mkLit_le _)) (by omega))
  have hG : ∀ c, c ∈ (List.map (fun j => mkEq mkFalse
      (Circuit.inp (iRightCont M.Q k T 0 j))) (List.range (slotCount M.Q T))) → c.numGates ≤ 10 :=
    numGates_le_of_mem_map (l := List.range (slotCount M.Q T))
      (f := fun j => mkEq mkFalse (Circuit.inp (iRightCont M.Q k T 0 j)))
      (B := 10) (fun j _ => Nat.le_trans (mkEq_inp_bound _ _ 2 (by simp)) (by omega))
  have hcomb : ∀ c, c ∈ L → c.numGates ≤ 10 := by
    unfold L
    exact numGates_le_of_mem_append
      (numGates_le_of_mem_append
        (numGates_le_of_mem_append
          (numGates_le_of_mem_append
            (numGates_le_of_mem_append
              (numGates_le_of_mem_append hA hB) hC) hD) hE) hF) hG
  refine Nat.le_trans
    (mkAll_bound_gen L 10 (nextLenB M.Q k T) hcomb ?hlen) ?hfin
  · unfold L
    simp only [List.length_append, List.length_map, List.length_finRange,
      List.length_range, List.length_cons, List.length_nil]
    have hhead : (List.flatMap (fun i : Fin k =>
        List.map (fun p => mkEq (mkLit (decide (p = 0)))
          (Circuit.inp (iHead M.Q k T 0 i.1 p))) (List.range (slotCount M.Q T)))
        (List.finRange k)).length ≤ k * slotCount M.Q T := by
      have h := length_flatMap_le (List.finRange k)
        (fun i : Fin k => List.map (fun p => mkEq (mkLit (decide (p = 0)))
          (Circuit.inp (iHead M.Q k T 0 i.1 p))) (List.range (slotCount M.Q T)))
        (slotCount M.Q T) (fun i _ => by simp)
      rw [List.length_finRange] at h
      exact h
    unfold nextLenB
    omega
  · unfold startGateB nextLenB
    omega


theorem numGates_finalCircuit_le (M : Machine k) (T : Nat) :
    (finalCircuit M T).numGates ≤ finalGateB M.Q := by
  unfold finalCircuit finalGateB
  have hlen : (List.filter (fun q => M.isHalt q && M.accept q)
      (List.finRange M.Q)).length ≤ M.Q := by
    have := List.length_filter_le (fun q => M.isHalt q && M.accept q) (List.finRange M.Q)
    simpa using this
  have h := numGates_mkAny_inp_le
    (List.map (fun q => Circuit.inp (iState M.Q k T T q.1))
      (List.filter (fun q => M.isHalt q && M.accept q) (List.finRange M.Q)))
    (fun c hc => by rw [List.mem_map] at hc; obtain ⟨q, _, rfl⟩ := hc; rfl)
  rw [List.length_map] at h
  omega

theorem numGates_rowNonempty_le (M : Machine k) (T t : Nat) :
    (rowNonempty M T t).numGates ≤ rowGateB M.Q k T := by
  let L : List Circuit :=
    [mkAny (List.map (fun q => Circuit.inp (iState M.Q k T t q.1)) (List.finRange M.Q))] ++
    List.map (fun i => mkAny (List.map (fun p => Circuit.inp (iHead M.Q k T t i.1 p))
      (List.range (slotCount M.Q T)))) (List.finRange k) ++
    [mkAny (List.map (fun j => Circuit.inp (iLeftLen M.Q k T t j))
      (List.range (slotCount M.Q T)))] ++
    [mkAny (List.map (fun j => Circuit.inp (iRightLen M.Q k T t j))
      (List.range (slotCount M.Q T)))]
  have hEq : rowNonempty M T t = mkAll L := rfl
  rw [hEq]
  have anyB : ∀ (A : List Circuit), (∀ c, c ∈ A → c.numGates = 0) →
      A.length ≤ slotCount M.Q T → (mkAny A).numGates ≤ slotCount M.Q T + 2 := by
    intro A hA hlen
    have := numGates_mkAny_inp_le A hA
    omega
  have hr1 : ∀ c, c ∈ [mkAny (List.map (fun q => Circuit.inp (iState M.Q k T t q.1))
      (List.finRange M.Q))] → c.numGates ≤ slotCount M.Q T + 2 := by
    intro c hc
    rw [List.mem_singleton] at hc
    rw [hc]
    apply anyB
    · intro c hc; rw [List.mem_map] at hc; obtain ⟨q, _, rfl⟩ := hc; rfl
    · rw [List.length_map, List.length_finRange]; unfold slotCount; omega
  have hr2 : ∀ c, c ∈ List.map (fun i => mkAny (List.map (fun p => Circuit.inp (iHead M.Q k T t i.1 p))
      (List.range (slotCount M.Q T)))) (List.finRange k) → c.numGates ≤ slotCount M.Q T + 2 :=
    numGates_le_of_mem_map (l := List.finRange k)
      (f := fun i => mkAny (List.map (fun p => Circuit.inp (iHead M.Q k T t i.1 p))
        (List.range (slotCount M.Q T)))) (B := slotCount M.Q T + 2)
      (fun i _ => anyB _ (fun c hc => by
        rw [List.mem_map] at hc; obtain ⟨p, _, rfl⟩ := hc; rfl)
        (by rw [List.length_map, List.length_range]; omega))
  have hr3 : ∀ c, c ∈ [mkAny (List.map (fun j => Circuit.inp (iLeftLen M.Q k T t j))
      (List.range (slotCount M.Q T)))] → c.numGates ≤ slotCount M.Q T + 2 := by
    intro c hc
    rw [List.mem_singleton] at hc
    rw [hc]
    apply anyB
    · intro c hc; rw [List.mem_map] at hc; obtain ⟨j, _, rfl⟩ := hc; rfl
    · rw [List.length_map, List.length_range]; omega
  have hr4 : ∀ c, c ∈ [mkAny (List.map (fun j => Circuit.inp (iRightLen M.Q k T t j))
      (List.range (slotCount M.Q T)))] → c.numGates ≤ slotCount M.Q T + 2 := by
    intro c hc
    rw [List.mem_singleton] at hc
    rw [hc]
    apply anyB
    · intro c hc; rw [List.mem_map] at hc; obtain ⟨j, _, rfl⟩ := hc; rfl
    · rw [List.length_map, List.length_range]; omega
  have hcomb : ∀ c, c ∈ L → c.numGates ≤ slotCount M.Q T + 2 := by
    unfold L
    exact numGates_le_of_mem_append
      (numGates_le_of_mem_append
        (numGates_le_of_mem_append hr1 hr2) hr3) hr4
  have hlen : L.length ≤ k + 3 := by
    unfold L
    simp only [List.length_append, List.length_map, List.length_finRange,
      List.length_cons, List.length_nil]
    omega
  refine Nat.le_trans
    (mkAll_bound_gen L (slotCount M.Q T + 2) (k + 3) hcomb hlen) ?_
  unfold rowGateB
  omega

theorem numGates_tableauCircuit_le (M : Machine k) (args : Fin k → BinStr) (T : Nat) :
    (tableauCircuit M args T).numGates ≤ (2 * T + 3) * (gateB M.Q k T + 1) + 2 := by
  let L : List Circuit :=
    [startCircuit M args T] ++
    List.map (fun t => rowNonempty M T t) (List.range (T + 1)) ++
    List.map (fun t => stepCircuit M args T t) (List.range T) ++
    [finalCircuit M T]
  have hEq : tableauCircuit M args T = mkAll L := rfl
  rw [hEq]
  have hStart : ∀ c, c ∈ [startCircuit M args T] → c.numGates ≤ gateB M.Q k T := by
    intro c hc
    rw [List.mem_singleton] at hc
    rw [hc]
    have := numGates_startCircuit_le M args T
    unfold gateB; omega
  have hRow : ∀ c, c ∈ List.map (fun t => rowNonempty M T t) (List.range (T + 1)) →
      c.numGates ≤ gateB M.Q k T :=
    numGates_le_of_mem_map (l := List.range (T + 1)) (f := fun t => rowNonempty M T t)
      (B := gateB M.Q k T) (fun t _ => by
        have := numGates_rowNonempty_le M T t
        unfold gateB; omega)
  have hStep : ∀ c, c ∈ List.map (fun t => stepCircuit M args T t) (List.range T) →
      c.numGates ≤ gateB M.Q k T :=
    numGates_le_of_mem_map (l := List.range T) (f := fun t => stepCircuit M args T t)
      (B := gateB M.Q k T) (fun t _ => by
        have := numGates_stepCircuit_le M args T t
        unfold gateB; omega)
  have hFinal : ∀ c, c ∈ [finalCircuit M T] → c.numGates ≤ gateB M.Q k T := by
    intro c hc
    rw [List.mem_singleton] at hc
    rw [hc]
    have := numGates_finalCircuit_le M T
    unfold gateB; omega
  have hcomb : ∀ c, c ∈ L → c.numGates ≤ gateB M.Q k T := by
    unfold L
    exact numGates_le_of_mem_append
      (numGates_le_of_mem_append
        (numGates_le_of_mem_append hStart hRow) hStep) hFinal
  have hlen : L.length ≤ 2 * T + 3 := by
    unfold L
    simp only [List.length_append, List.length_map, List.length_range,
      List.length_cons, List.length_nil]
    omega
  refine Nat.le_trans
    (mkAll_bound_gen L (gateB M.Q k T) (2 * T + 3) hcomb hlen) ?_
  omega


#print axioms sat_iff_run
#print axioms tableau_complete
#print axioms nextRow_complete
#print axioms start_complete
#print axioms numGates_tableauCircuit_le
#print axioms numGates_nextRowConstraint_le


end Tableau
end PVNP
