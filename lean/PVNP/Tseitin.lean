/-
Tseitin transformation: a verified CNF encoding of a Boolean circuit.

This file is self-contained (pure Lean 4 core, no Mathlib, no new axioms).
Circuits are fanout-free (tree-structured formulas) over AND/OR/NOT gates;
shared-subcircuit DAGs are *not* covered (see the report).

Main results:
  * `Tseitin.circuit_sat_iff_cnf_sat` / `Tseitin.cnf_sat_iff_circuit_sat`
  * `Tseitin.tseitin_num_clauses_le`     (≤ 3·numGates + 1 clauses)
  * `Tseitin.tseitin_clause_len_le`      (every clause has ≤ 3 literals)
  * `Tseitin.tseitin_num_clauses_le_size` (≤ 3·size + 1 clauses)
-/

namespace Tseitin

/-! ## Syntax and semantics of CNF -/

/-- A literal is a variable together with a polarity (`true` = positive). -/
structure Lit where
  var : Nat
  pos : Bool
deriving DecidableEq, Repr

/-- Truth of a literal under an assignment. -/
def Lit.eval (s : Nat → Bool) (l : Lit) : Bool :=
  if l.pos then s l.var else !(s l.var)

/-- Complement of a literal: same variable, flipped polarity. -/
def Lit.neg (l : Lit) : Lit := ⟨l.var, !l.pos⟩

@[simp] theorem Lit.eval_neg (s : Nat → Bool) (l : Lit) :
    Lit.eval s (Lit.neg l) = !(Lit.eval s l) := by
  cases l with
  | mk v p => cases p <;> simp [Lit.neg, Lit.eval]

/-- A clause is a disjunction of literals. -/
abbrev Clause := List Lit

/-- A CNF formula is a conjunction of clauses. -/
abbrev CNF := List Clause

/-- A clause is satisfied when some literal in it is true. -/
def Clause.sat (s : Nat → Bool) (c : Clause) : Prop :=
  ∃ l ∈ c, Lit.eval s l = true

/-- A CNF is satisfied when every clause is. -/
def CNF.sat (s : Nat → Bool) (f : CNF) : Prop :=
  ∀ c ∈ f, Clause.sat s c

/-- The model relation, in the requested style. -/
def Models (s : Nat → Bool) (f : CNF) : Prop := CNF.sat s f

/-- Satisfiability of a CNF. -/
def SAT (f : CNF) : Prop := ∃ s, Models s f

/-- Unsatisfiability of a CNF. -/
def UNSAT (f : CNF) : Prop := ∀ s, ¬ Models s f

@[simp] theorem Lit.eval_true (s : Nat → Bool) (v : Nat) :
    Lit.eval s ⟨v, true⟩ = s v := rfl

/-! ## Congruence lemmas for literal/clause evaluation -/

theorem Lit.eval_congr {s s' : Nat → Bool} {l : Lit} (h : s l.var = s' l.var) :
    Lit.eval s l = Lit.eval s' l := by
  cases l with
  | mk v p => cases p <;> simp [Lit.eval, h]

theorem Clause.sat_congr {s s' : Nat → Bool} {c : Clause}
    (h : ∀ l ∈ c, s l.var = s' l.var) :
    (Clause.sat s c ↔ Clause.sat s' c) := by
  constructor
  · rintro ⟨l, hl, he⟩
    exact ⟨l, hl, by rw [← Lit.eval_congr (h l hl)]; exact he⟩
  · rintro ⟨l, hl, he⟩
    exact ⟨l, hl, by rw [Lit.eval_congr (h l hl)]; exact he⟩

theorem CNF.sat_congr {s s' : Nat → Bool} {f : CNF}
    (h : ∀ c ∈ f, ∀ l ∈ c, s l.var = s' l.var) :
    (CNF.sat s f ↔ CNF.sat s' f) := by
  constructor
  · intro hf c hc
    exact (Clause.sat_congr (h c hc)).mp (hf c hc)
  · intro hf c hc
    exact (Clause.sat_congr (h c hc)).mpr (hf c hc)

/-! ## Boolean circuits (fanout-free, i.e. formulas) -/

/-- A Boolean circuit: inputs, and AND / OR / NOT gates. -/
inductive Circuit where
  | inp (i : Nat)
  | and (a b : Circuit)
  | or (a b : Circuit)
  | not (a : Circuit)

namespace Circuit

/-- Evaluation of a circuit under an input assignment. -/
def eval (σ : Nat → Bool) : Circuit → Bool
  | .inp i => σ i
  | .and a b => eval σ a && eval σ b
  | .or a b => eval σ a || eval σ b
  | .not a => !(eval σ a)

/-- Number of gates (non-input nodes). -/
def numGates : Circuit → Nat
  | .inp _ => 0
  | .and a b => a.numGates + b.numGates + 1
  | .or a b => a.numGates + b.numGates + 1
  | .not a => a.numGates + 1

/-- Total number of nodes (inputs plus gates). -/
def size : Circuit → Nat
  | .inp _ => 1
  | .and a b => a.size + b.size + 1
  | .or a b => a.size + b.size + 1
  | .not a => a.size + 1

/-- Largest input index occurring in the circuit (0 if there are none). -/
def maxInput : Circuit → Nat
  | .inp i => i
  | .and a b => max a.maxInput b.maxInput
  | .or a b => max a.maxInput b.maxInput
  | .not a => a.maxInput

/-- `InpMember i C` holds when input `i` occurs in `C`. -/
def InpMember (i : Nat) : Circuit → Prop
  | .inp j => i = j
  | .and a b => InpMember i a ∨ InpMember i b
  | .or a b => InpMember i a ∨ InpMember i b
  | .not a => InpMember i a

theorem InpMember_le_maxInput {i : Nat} :
    ∀ {C : Circuit}, InpMember i C → i ≤ C.maxInput
  | .inp j, h => by
      simp only [InpMember] at h
      simp [Circuit.maxInput]
      omega
  | .and a b, h => by
      simp only [InpMember] at h
      rcases h with h | h
      · have := InpMember_le_maxInput h; simp [maxInput]; omega
      · have := InpMember_le_maxInput h; simp [maxInput]; omega
  | .or a b, h => by
      simp only [InpMember] at h
      rcases h with h | h
      · have := InpMember_le_maxInput h; simp [maxInput]; omega
      · have := InpMember_le_maxInput h; simp [maxInput]; omega
  | .not a, h => by
      simp only [InpMember] at h
      have := InpMember_le_maxInput h; simp [maxInput]; omega

theorem numGates_le_size (C : Circuit) : C.numGates ≤ C.size := by
  induction C with
  | inp i => simp [numGates, size]
  | and a b iha ihb => simp [numGates, size]; omega
  | or a b iha ihb => simp [numGates, size]; omega
  | not a ih => simp [numGates, size]; omega

end Circuit

/-! ## The Tseitin clause templates

For a fresh gate variable `z` we emit the standard equivalence clauses. -/

/-- Clauses forcing `z ↔ (a ∧ b)`. -/
def andClauses (z a b : Lit) : CNF :=
  [[Lit.neg z, a], [Lit.neg z, b], [z, Lit.neg a, Lit.neg b]]

/-- Clauses forcing `z ↔ (a ∨ b)`. -/
def orClauses (z a b : Lit) : CNF :=
  [[z, Lit.neg a], [z, Lit.neg b], [Lit.neg z, a, b]]

/-- Clauses forcing `z ↔ ¬a`. -/
def notClauses (z a : Lit) : CNF :=
  [[z, a], [Lit.neg z, Lit.neg a]]

/-! ### Boolean cores of the clause-soundness arguments -/

theorem bool_and_iff (va vb vz : Bool)
    (h1 : (!vz) = true ∨ va = true) (h2 : (!vz) = true ∨ vb = true)
    (h3 : vz = true ∨ (!va) = true ∨ (!vb) = true) :
    vz = (va && vb) := by
  cases va <;> cases vb <;> cases vz <;> simp_all

theorem bool_or_iff (va vb vz : Bool)
    (h1 : vz = true ∨ (!va) = true) (h2 : vz = true ∨ (!vb) = true)
    (h3 : (!vz) = true ∨ va = true ∨ vb = true) :
    vz = (va || vb) := by
  cases va <;> cases vb <;> cases vz <;> simp_all

theorem bool_not_iff (va vz : Bool)
    (h1 : vz = true ∨ va = true) (h2 : (!vz) = true ∨ (!va) = true) :
    vz = !va := by
  cases va <;> cases vz <;> simp_all

theorem bool_and_complete (va vb vz : Bool) (h : vz = (va && vb)) :
    ((!vz) = true ∨ va = true) ∧ ((!vz) = true ∨ vb = true) ∧
      (vz = true ∨ (!va) = true ∨ (!vb) = true) := by
  cases va <;> cases vb <;> cases vz <;> simp_all

theorem bool_or_complete (va vb vz : Bool) (h : vz = (va || vb)) :
    (vz = true ∨ (!va) = true) ∧ (vz = true ∨ (!vb) = true) ∧
      ((!vz) = true ∨ va = true ∨ vb = true) := by
  cases va <;> cases vb <;> cases vz <;> simp_all

theorem bool_not_complete (va vz : Bool) (h : vz = !va) :
    (vz = true ∨ va = true) ∧ ((!vz) = true ∨ (!va) = true) := by
  cases va <;> cases vz <;> simp_all

/-! ### Soundness: the clauses force the gate value -/

theorem andClauses_sound (s : Nat → Bool) (z a b : Lit)
    (h : ∀ c ∈ andClauses z a b, Clause.sat s c) :
    Lit.eval s z = (Lit.eval s a && Lit.eval s b) := by
  have h1 : Lit.eval s (Lit.neg z) = true ∨ Lit.eval s a = true := by
    simpa [Clause.sat] using h [Lit.neg z, a] (by simp [andClauses])
  have h2 : Lit.eval s (Lit.neg z) = true ∨ Lit.eval s b = true := by
    simpa [Clause.sat] using h [Lit.neg z, b] (by simp [andClauses])
  have h3 : Lit.eval s z = true ∨ Lit.eval s (Lit.neg a) = true ∨
      Lit.eval s (Lit.neg b) = true := by
    simpa [Clause.sat] using h [z, Lit.neg a, Lit.neg b] (by simp [andClauses])
  simp only [Lit.eval_neg] at h1 h2 h3
  exact bool_and_iff _ _ _ h1 h2 h3

theorem orClauses_sound (s : Nat → Bool) (z a b : Lit)
    (h : ∀ c ∈ orClauses z a b, Clause.sat s c) :
    Lit.eval s z = (Lit.eval s a || Lit.eval s b) := by
  have h1 : Lit.eval s z = true ∨ Lit.eval s (Lit.neg a) = true := by
    simpa [Clause.sat] using h [z, Lit.neg a] (by simp [orClauses])
  have h2 : Lit.eval s z = true ∨ Lit.eval s (Lit.neg b) = true := by
    simpa [Clause.sat] using h [z, Lit.neg b] (by simp [orClauses])
  have h3 : Lit.eval s (Lit.neg z) = true ∨ Lit.eval s a = true ∨
      Lit.eval s b = true := by
    simpa [Clause.sat] using h [Lit.neg z, a, b] (by simp [orClauses])
  simp only [Lit.eval_neg] at h1 h2 h3
  exact bool_or_iff _ _ _ h1 h2 h3

theorem notClauses_sound (s : Nat → Bool) (z a : Lit)
    (h : ∀ c ∈ notClauses z a, Clause.sat s c) :
    Lit.eval s z = !(Lit.eval s a) := by
  have h1 : Lit.eval s z = true ∨ Lit.eval s a = true := by
    simpa [Clause.sat] using h [z, a] (by simp [notClauses])
  have h2 : Lit.eval s (Lit.neg z) = true ∨ Lit.eval s (Lit.neg a) = true := by
    simpa [Clause.sat] using h [Lit.neg z, Lit.neg a] (by simp [notClauses])
  simp only [Lit.eval_neg] at h2
  exact bool_not_iff _ _ h1 h2

/-! ### Completeness: the gate value satisfies the clauses -/

theorem andClauses_complete (s : Nat → Bool) (z a b : Lit)
    (h : Lit.eval s z = (Lit.eval s a && Lit.eval s b)) :
    ∀ c ∈ andClauses z a b, Clause.sat s c := by
  obtain ⟨e1, e2, e3⟩ := bool_and_complete (Lit.eval s a) (Lit.eval s b) (Lit.eval s z) h
  intro c hc
  simp only [andClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simpa [Clause.sat, Lit.eval_neg] using e1
  · simpa [Clause.sat, Lit.eval_neg] using e2
  · simpa [Clause.sat, Lit.eval_neg] using e3

theorem orClauses_complete (s : Nat → Bool) (z a b : Lit)
    (h : Lit.eval s z = (Lit.eval s a || Lit.eval s b)) :
    ∀ c ∈ orClauses z a b, Clause.sat s c := by
  obtain ⟨e1, e2, e3⟩ := bool_or_complete (Lit.eval s a) (Lit.eval s b) (Lit.eval s z) h
  intro c hc
  simp only [orClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simpa [Clause.sat, Lit.eval_neg] using e1
  · simpa [Clause.sat, Lit.eval_neg] using e2
  · simpa [Clause.sat, Lit.eval_neg] using e3

theorem notClauses_complete (s : Nat → Bool) (z a : Lit)
    (h : Lit.eval s z = !(Lit.eval s a)) :
    ∀ c ∈ notClauses z a, Clause.sat s c := by
  obtain ⟨e1, e2⟩ := bool_not_complete (Lit.eval s a) (Lit.eval s z) h
  intro c hc
  simp only [notClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  · simpa [Clause.sat, Lit.eval_neg] using e1
  · simpa [Clause.sat, Lit.eval_neg] using e2

/-! ## The Tseitin encoding

Each gate gets a fresh variable. Inputs keep their own index, gates are numbered
from `k` upward in post-order. -/

/-- Result of encoding a subcircuit: its clauses, output literal, next free gate variable. -/
structure Enc where
  cnf : CNF
  out : Lit
  k : Nat

/-- Tseitin encoding of `C`, starting the gate counter at `k`. -/
def enc : Circuit → Nat → Enc
  | .inp i, k => { cnf := [], out := ⟨i, true⟩, k := k }
  | .and a b, k =>
      { cnf := ((enc a k).cnf ++ (enc b (k + a.numGates)).cnf) ++
          andClauses ⟨k + a.numGates + b.numGates, true⟩ (enc a k).out (enc b (k + a.numGates)).out,
        out := ⟨k + a.numGates + b.numGates, true⟩,
        k := k + a.numGates + b.numGates + 1 }
  | .or a b, k =>
      { cnf := ((enc a k).cnf ++ (enc b (k + a.numGates)).cnf) ++
          orClauses ⟨k + a.numGates + b.numGates, true⟩ (enc a k).out (enc b (k + a.numGates)).out,
        out := ⟨k + a.numGates + b.numGates, true⟩,
        k := k + a.numGates + b.numGates + 1 }
  | .not a, k =>
      { cnf := (enc a k).cnf ++ notClauses ⟨k + a.numGates, true⟩ (enc a k).out,
        out := ⟨k + a.numGates, true⟩,
        k := k + a.numGates + 1 }

/-- The counter advances by exactly the number of gates. -/
theorem enc_k : ∀ (C : Circuit) (k : Nat), (enc C k).k = k + C.numGates
  | .inp i, k => by simp [enc, Circuit.numGates]
  | .and a b, k => by
      show k + a.numGates + b.numGates + 1 = k + (a.numGates + b.numGates + 1)
      omega
  | .or a b, k => by
      show k + a.numGates + b.numGates + 1 = k + (a.numGates + b.numGates + 1)
      omega
  | .not a, k => by
      show k + a.numGates + 1 = k + (a.numGates + 1)
      omega

/-- The output variable of a subcircuit is below the next free variable. -/
theorem out_var_lt : ∀ (C : Circuit) (k : Nat),
    (∀ i, Circuit.InpMember i C → i < k) → (enc C k).out.var < k + C.numGates
  | .inp i, k, hinp => by
      have hi : i < k := hinp i rfl
      show i < k + 0
      omega
  | .and a b, k, _ => by
      show k + a.numGates + b.numGates < k + (a.numGates + b.numGates + 1)
      omega
  | .or a b, k, _ => by
      show k + a.numGates + b.numGates < k + (a.numGates + b.numGates + 1)
      omega
  | .not a, k, _ => by
      show k + a.numGates < k + (a.numGates + 1)
      omega

/-! ### Bounding the variables occurring in the generated clauses -/

theorem andClauses_lit_var_le {N : Nat} {z a b l : Lit} {c : Clause}
    (hz : z.var ≤ N) (ha : a.var ≤ N) (hb : b.var ≤ N)
    (hc : c ∈ andClauses z a b) (hl : l ∈ c) : l.var ≤ N := by
  simp only [andClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · simpa [Lit.neg] using hz
    · simpa using ha
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · simpa [Lit.neg] using hz
    · simpa using hb
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · simpa using hz
    · simpa [Lit.neg] using ha
    · simpa [Lit.neg] using hb

theorem orClauses_lit_var_le {N : Nat} {z a b l : Lit} {c : Clause}
    (hz : z.var ≤ N) (ha : a.var ≤ N) (hb : b.var ≤ N)
    (hc : c ∈ orClauses z a b) (hl : l ∈ c) : l.var ≤ N := by
  simp only [orClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · simpa using hz
    · simpa [Lit.neg] using ha
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · simpa using hz
    · simpa [Lit.neg] using hb
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · simpa [Lit.neg] using hz
    · simpa using ha
    · simpa using hb

theorem notClauses_lit_var_le {N : Nat} {z a l : Lit} {c : Clause}
    (hz : z.var ≤ N) (ha : a.var ≤ N)
    (hc : c ∈ notClauses z a) (hl : l ∈ c) : l.var ≤ N := by
  simp only [notClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · simpa using hz
    · simpa using ha
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · simpa [Lit.neg] using hz
    · simpa [Lit.neg] using ha

/-- Every variable in the encoding of `C` (started at `k`) is below `k + numGates C`. -/
theorem enc_vars_bound : ∀ (C : Circuit) (k : Nat),
    (∀ i, Circuit.InpMember i C → i < k) →
    ∀ c ∈ (enc C k).cnf, ∀ l ∈ c, l.var < k + C.numGates
  | .inp i, k, _ => by
      intro c hc
      simp only [enc] at hc
      simp at hc
  | .and a b, k, hinp => by
      have hinp_a : ∀ i, Circuit.InpMember i a → i < k := fun i hi => hinp i (Or.inl hi)
      have hinp_b : ∀ i, Circuit.InpMember i b → i < k + a.numGates := by
        intro i hi; have := hinp i (Or.inr hi); omega
      have IHa := enc_vars_bound a k hinp_a
      have IHb := enc_vars_bound b (k + a.numGates) hinp_b
      have hao := out_var_lt a k hinp_a
      have hbo := out_var_lt b (k + a.numGates) hinp_b
      intro c hc l hl
      simp only [enc] at hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · have := IHa c hc l hl; show l.var < k + (a.numGates + b.numGates + 1); omega
        · have := IHb c hc l hl; show l.var < k + (a.numGates + b.numGates + 1); omega
      · have hz : (⟨k + a.numGates + b.numGates, true⟩ : Lit).var ≤ k + a.numGates + b.numGates := by simp
        have hA : (enc a k).out.var ≤ k + a.numGates + b.numGates := by have := hao; omega
        have hB : (enc b (k + a.numGates)).out.var ≤ k + a.numGates + b.numGates := by
          have := hbo; omega
        have := andClauses_lit_var_le hz hA hB hc hl
        show l.var < k + (a.numGates + b.numGates + 1); omega
  | .or a b, k, hinp => by
      have hinp_a : ∀ i, Circuit.InpMember i a → i < k := fun i hi => hinp i (Or.inl hi)
      have hinp_b : ∀ i, Circuit.InpMember i b → i < k + a.numGates := by
        intro i hi; have := hinp i (Or.inr hi); omega
      have IHa := enc_vars_bound a k hinp_a
      have IHb := enc_vars_bound b (k + a.numGates) hinp_b
      have hao := out_var_lt a k hinp_a
      have hbo := out_var_lt b (k + a.numGates) hinp_b
      intro c hc l hl
      simp only [enc] at hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · have := IHa c hc l hl; show l.var < k + (a.numGates + b.numGates + 1); omega
        · have := IHb c hc l hl; show l.var < k + (a.numGates + b.numGates + 1); omega
      · have hz : (⟨k + a.numGates + b.numGates, true⟩ : Lit).var ≤ k + a.numGates + b.numGates := by simp
        have hA : (enc a k).out.var ≤ k + a.numGates + b.numGates := by have := hao; omega
        have hB : (enc b (k + a.numGates)).out.var ≤ k + a.numGates + b.numGates := by
          have := hbo; omega
        have := orClauses_lit_var_le hz hA hB hc hl
        show l.var < k + (a.numGates + b.numGates + 1); omega
  | .not a, k, hinp => by
      have hinp_a : ∀ i, Circuit.InpMember i a → i < k := fun i hi => hinp i hi
      have IHa := enc_vars_bound a k hinp_a
      have hao := out_var_lt a k hinp_a
      intro c hc l hl
      simp only [enc] at hc
      rcases List.mem_append.mp hc with hc | hc
      · have := IHa c hc l hl; show l.var < k + (a.numGates + 1); omega
      · have hz : (⟨k + a.numGates, true⟩ : Lit).var ≤ k + a.numGates := by simp
        have hA : (enc a k).out.var ≤ k + a.numGates := by have := hao; omega
        have := notClauses_lit_var_le hz hA hc hl
        show l.var < k + (a.numGates + 1); omega

/-! ## Soundness direction: a model of the clauses respects the circuit

If a model satisfies the gate clauses, then the encoded output literal evaluates
to the circuit's value under that model. -/

theorem enc_model_correct (M : Nat → Bool) : ∀ (C : Circuit) (k : Nat),
    (∀ c ∈ (enc C k).cnf, Clause.sat M c) → Lit.eval M (enc C k).out = Circuit.eval M C
  | .inp i, k, _ => by simp [enc, Circuit.eval]
  | .and a b, k, h => by
      have h1 : ∀ c ∈ (enc a k).cnf, Clause.sat M c := by
        intro c hc; refine h c ?_
        simp only [enc]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc)))
      have h2 : ∀ c ∈ (enc b (k + a.numGates)).cnf, Clause.sat M c := by
        intro c hc; refine h c ?_
        simp only [enc]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hc)))
      have h3 : ∀ c ∈ andClauses ⟨k + a.numGates + b.numGates, true⟩ (enc a k).out
          (enc b (k + a.numGates)).out, Clause.sat M c := by
        intro c hc; refine h c ?_
        simp only [enc]
        exact List.mem_append.mpr (Or.inr hc)
      have e1 := enc_model_correct M a k h1
      have e2 := enc_model_correct M b (k + a.numGates) h2
      have rel := andClauses_sound M ⟨k + a.numGates + b.numGates, true⟩
        (enc a k).out (enc b (k + a.numGates)).out h3
      show Lit.eval M (⟨k + a.numGates + b.numGates, true⟩ : Lit) =
        (Circuit.eval M a && Circuit.eval M b)
      rw [rel, e1, e2]
  | .or a b, k, h => by
      have h1 : ∀ c ∈ (enc a k).cnf, Clause.sat M c := by
        intro c hc; refine h c ?_
        simp only [enc]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc)))
      have h2 : ∀ c ∈ (enc b (k + a.numGates)).cnf, Clause.sat M c := by
        intro c hc; refine h c ?_
        simp only [enc]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hc)))
      have h3 : ∀ c ∈ orClauses ⟨k + a.numGates + b.numGates, true⟩ (enc a k).out
          (enc b (k + a.numGates)).out, Clause.sat M c := by
        intro c hc; refine h c ?_
        simp only [enc]
        exact List.mem_append.mpr (Or.inr hc)
      have e1 := enc_model_correct M a k h1
      have e2 := enc_model_correct M b (k + a.numGates) h2
      have rel := orClauses_sound M ⟨k + a.numGates + b.numGates, true⟩
        (enc a k).out (enc b (k + a.numGates)).out h3
      show Lit.eval M (⟨k + a.numGates + b.numGates, true⟩ : Lit) =
        (Circuit.eval M a || Circuit.eval M b)
      rw [rel, e1, e2]
  | .not a, k, h => by
      have h1 : ∀ c ∈ (enc a k).cnf, Clause.sat M c := by
        intro c hc; refine h c ?_
        simp only [enc]
        exact List.mem_append.mpr (Or.inl hc)
      have h3 : ∀ c ∈ notClauses ⟨k + a.numGates, true⟩ (enc a k).out, Clause.sat M c := by
        intro c hc; refine h c ?_
        simp only [enc]
        exact List.mem_append.mpr (Or.inr hc)
      have e1 := enc_model_correct M a k h1
      have rel := notClauses_sound M ⟨k + a.numGates, true⟩ (enc a k).out h3
      show Lit.eval M (⟨k + a.numGates, true⟩ : Lit) = !(Circuit.eval M a)
      rw [rel, e1]

/-! ## Completeness direction: building a model from a satisfying input

`build σ C m k` extends a model `m` by defining each gate variable (in the same
order as `enc`) to the gate's value under the input assignment `σ`. -/

/-- Extend `m` so that gate variable `k + j` holds the value of the `j`-th gate. -/
def build (σ : Nat → Bool) : Circuit → (Nat → Bool) → Nat → (Nat → Bool)
  | .inp _, m, _ => m
  | .and a b, m, k =>
      fun w => if w = k + a.numGates + b.numGates then
        (Circuit.eval σ a && Circuit.eval σ b)
      else build σ b (build σ a m k) (k + a.numGates) w
  | .or a b, m, k =>
      fun w => if w = k + a.numGates + b.numGates then
        (Circuit.eval σ a || Circuit.eval σ b)
      else build σ b (build σ a m k) (k + a.numGates) w
  | .not a, m, k =>
      fun w => if w = k + a.numGates then !(Circuit.eval σ a) else build σ a m k w

/-- `build` leaves all variables below `k` untouched. -/
theorem build_agrees_below (σ : Nat → Bool) :
    ∀ (C : Circuit) (m : Nat → Bool) (k w : Nat), w < k → build σ C m k w = m w
  | .inp _, m, k, w, _ => rfl
  | .and a b, m, k, w, hw => by
      have hk1 : w < k + a.numGates := by omega
      have hkv : w ≠ k + a.numGates + b.numGates := by omega
      show (if w = k + a.numGates + b.numGates then
          (Circuit.eval σ a && Circuit.eval σ b)
        else build σ b (build σ a m k) (k + a.numGates) w) = m w
      rw [ite_eq_right hkv]
      rw [build_agrees_below σ b (build σ a m k) (k + a.numGates) w hk1]
      rw [build_agrees_below σ a m k w hw]
  | .or a b, m, k, w, hw => by
      have hk1 : w < k + a.numGates := by omega
      have hkv : w ≠ k + a.numGates + b.numGates := by omega
      show (if w = k + a.numGates + b.numGates then
          (Circuit.eval σ a || Circuit.eval σ b)
        else build σ b (build σ a m k) (k + a.numGates) w) = m w
      rw [ite_eq_right hkv]
      rw [build_agrees_below σ b (build σ a m k) (k + a.numGates) w hk1]
      rw [build_agrees_below σ a m k w hw]
  | .not a, m, k, w, hw => by
      have hkv : w ≠ k + a.numGates := by omega
      show (if w = k + a.numGates then !(Circuit.eval σ a) else build σ a m k w) = m w
      rw [ite_eq_right hkv]
      rw [build_agrees_below σ a m k w hw]

/-- The constructed model evaluates the output literal to the circuit's value. -/
theorem build_out (σ : Nat → Bool) :
    ∀ (C : Circuit) (k : Nat) (m : Nat → Bool),
      (∀ i, Circuit.InpMember i C → i < k) →
      (∀ i, Circuit.InpMember i C → m i = σ i) →
      Lit.eval (build σ C m k) (enc C k).out = Circuit.eval σ C
  | .inp i, k, m, hinp, hm => by
      have hmi : m i = σ i := hm i rfl
      show m i = σ i
      exact hmi
  | .and a b, k, m, _, _ => by
      show (if k + a.numGates + b.numGates = k + a.numGates + b.numGates then
          (Circuit.eval σ a && Circuit.eval σ b)
        else build σ b (build σ a m k) (k + a.numGates) (k + a.numGates + b.numGates))
        = (Circuit.eval σ a && Circuit.eval σ b)
      rw [ite_eq_left rfl]
  | .or a b, k, m, _, _ => by
      show (if k + a.numGates + b.numGates = k + a.numGates + b.numGates then
          (Circuit.eval σ a || Circuit.eval σ b)
        else build σ b (build σ a m k) (k + a.numGates) (k + a.numGates + b.numGates))
        = (Circuit.eval σ a || Circuit.eval σ b)
      rw [ite_eq_left rfl]
  | .not a, k, m, _, _ => by
      show (if k + a.numGates = k + a.numGates then !(Circuit.eval σ a)
        else build σ a m k (k + a.numGates)) = !(Circuit.eval σ a)
      rw [ite_eq_left rfl]

/-- The constructed model satisfies every clause produced by `enc`. -/
theorem build_sat (σ : Nat → Bool) :
    ∀ (C : Circuit) (k : Nat) (m : Nat → Bool),
      (∀ i, Circuit.InpMember i C → i < k) →
      (∀ i, Circuit.InpMember i C → m i = σ i) →
      ∀ c ∈ (enc C k).cnf, Clause.sat (build σ C m k) c
  | .inp i, k, m, hinp, hm => by
      intro c hc
      simp only [enc] at hc
      exact absurd hc (by simp)
  | .and a b, k, m, hinp, hm => by
      intro c hc
      have hinp_a : ∀ i, Circuit.InpMember i a → i < k := fun i hi => hinp i (Or.inl hi)
      have hinp_b : ∀ i, Circuit.InpMember i b → i < k + a.numGates := by
        intro i hi; have := hinp i (Or.inr hi); omega
      have hm_a : ∀ i, Circuit.InpMember i a → m i = σ i := fun i hi => hm i (Or.inl hi)
      have hm_b : ∀ i, Circuit.InpMember i b → (build σ a m k) i = σ i := by
        intro i hi
        rw [build_agrees_below σ a m k i (by have := hinp i (Or.inr hi); omega)]
        exact hm i (Or.inr hi)
      have hsatA := build_sat σ a k m hinp_a hm_a
      have hsatB := build_sat σ b (k + a.numGates) (build σ a m k) hinp_b hm_b
      have houtA := build_out σ a k m hinp_a hm_a
      have houtB := build_out σ b (k + a.numGates) (build σ a m k) hinp_b hm_b
      have hvarsA := enc_vars_bound a k hinp_a
      have hvarsB := enc_vars_bound b (k + a.numGates) hinp_b
      have hovA := out_var_lt a k hinp_a
      have hovB := out_var_lt b (k + a.numGates) hinp_b
      have hM1 : ∀ w, w < k + a.numGates → build σ (.and a b) m k w = build σ a m k w := by
        intro w hw
        have hkv : w ≠ k + a.numGates + b.numGates := by omega
        show (if w = k + a.numGates + b.numGates then
            (Circuit.eval σ a && Circuit.eval σ b)
          else build σ b (build σ a m k) (k + a.numGates) w) = build σ a m k w
        rw [ite_eq_right hkv]
        exact build_agrees_below σ b (build σ a m k) (k + a.numGates) w hw
      have hM2 : ∀ w, w < k + a.numGates + b.numGates →
          build σ (.and a b) m k w = build σ b (build σ a m k) (k + a.numGates) w := by
        intro w hw
        have hkv : w ≠ k + a.numGates + b.numGates := by omega
        show (if w = k + a.numGates + b.numGates then
            (Circuit.eval σ a && Circuit.eval σ b)
          else build σ b (build σ a m k) (k + a.numGates) w)
          = build σ b (build σ a m k) (k + a.numGates) w
        rw [ite_eq_right hkv]
      simp only [enc] at hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · refine (Clause.sat_congr ?_).mpr (hsatA c hc)
          intro l hl
          exact hM1 l.var (hvarsA c hc l hl)
        · refine (Clause.sat_congr ?_).mpr (hsatB c hc)
          intro l hl
          exact hM2 l.var (hvarsB c hc l hl)
      · have hkv : build σ (.and a b) m k (k + a.numGates + b.numGates)
            = (Circuit.eval σ a && Circuit.eval σ b) := by
          show (if k + a.numGates + b.numGates = k + a.numGates + b.numGates then
              (Circuit.eval σ a && Circuit.eval σ b)
            else build σ b (build σ a m k) (k + a.numGates) (k + a.numGates + b.numGates))
            = (Circuit.eval σ a && Circuit.eval σ b)
          rw [ite_eq_left rfl]
        have eA : Lit.eval (build σ (.and a b) m k) (enc a k).out = Circuit.eval σ a := by
          rw [Lit.eval_congr (hM1 (enc a k).out.var hovA)]
          exact houtA
        have eB : Lit.eval (build σ (.and a b) m k) (enc b (k + a.numGates)).out
            = Circuit.eval σ b := by
          rw [Lit.eval_congr (hM2 (enc b (k + a.numGates)).out.var hovB)]
          exact houtB
        have rel : Lit.eval (build σ (.and a b) m k)
              (⟨k + a.numGates + b.numGates, true⟩ : Lit)
            = (Lit.eval (build σ (.and a b) m k) (enc a k).out &&
               Lit.eval (build σ (.and a b) m k) (enc b (k + a.numGates)).out) := by
          show build σ (.and a b) m k (k + a.numGates + b.numGates) =
            (Lit.eval (build σ (.and a b) m k) (enc a k).out &&
             Lit.eval (build σ (.and a b) m k) (enc b (k + a.numGates)).out)
          rw [hkv, eA, eB]
        exact andClauses_complete (build σ (.and a b) m k)
          ⟨k + a.numGates + b.numGates, true⟩ (enc a k).out (enc b (k + a.numGates)).out
          rel c hc
  | .or a b, k, m, hinp, hm => by
      intro c hc
      have hinp_a : ∀ i, Circuit.InpMember i a → i < k := fun i hi => hinp i (Or.inl hi)
      have hinp_b : ∀ i, Circuit.InpMember i b → i < k + a.numGates := by
        intro i hi; have := hinp i (Or.inr hi); omega
      have hm_a : ∀ i, Circuit.InpMember i a → m i = σ i := fun i hi => hm i (Or.inl hi)
      have hm_b : ∀ i, Circuit.InpMember i b → (build σ a m k) i = σ i := by
        intro i hi
        rw [build_agrees_below σ a m k i (by have := hinp i (Or.inr hi); omega)]
        exact hm i (Or.inr hi)
      have hsatA := build_sat σ a k m hinp_a hm_a
      have hsatB := build_sat σ b (k + a.numGates) (build σ a m k) hinp_b hm_b
      have houtA := build_out σ a k m hinp_a hm_a
      have houtB := build_out σ b (k + a.numGates) (build σ a m k) hinp_b hm_b
      have hvarsA := enc_vars_bound a k hinp_a
      have hvarsB := enc_vars_bound b (k + a.numGates) hinp_b
      have hovA := out_var_lt a k hinp_a
      have hovB := out_var_lt b (k + a.numGates) hinp_b
      have hM1 : ∀ w, w < k + a.numGates → build σ (.or a b) m k w = build σ a m k w := by
        intro w hw
        have hkv : w ≠ k + a.numGates + b.numGates := by omega
        show (if w = k + a.numGates + b.numGates then
            (Circuit.eval σ a || Circuit.eval σ b)
          else build σ b (build σ a m k) (k + a.numGates) w) = build σ a m k w
        rw [ite_eq_right hkv]
        exact build_agrees_below σ b (build σ a m k) (k + a.numGates) w hw
      have hM2 : ∀ w, w < k + a.numGates + b.numGates →
          build σ (.or a b) m k w = build σ b (build σ a m k) (k + a.numGates) w := by
        intro w hw
        have hkv : w ≠ k + a.numGates + b.numGates := by omega
        show (if w = k + a.numGates + b.numGates then
            (Circuit.eval σ a || Circuit.eval σ b)
          else build σ b (build σ a m k) (k + a.numGates) w)
          = build σ b (build σ a m k) (k + a.numGates) w
        rw [ite_eq_right hkv]
      simp only [enc] at hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · refine (Clause.sat_congr ?_).mpr (hsatA c hc)
          intro l hl
          exact hM1 l.var (hvarsA c hc l hl)
        · refine (Clause.sat_congr ?_).mpr (hsatB c hc)
          intro l hl
          exact hM2 l.var (hvarsB c hc l hl)
      · have hkv : build σ (.or a b) m k (k + a.numGates + b.numGates)
            = (Circuit.eval σ a || Circuit.eval σ b) := by
          show (if k + a.numGates + b.numGates = k + a.numGates + b.numGates then
              (Circuit.eval σ a || Circuit.eval σ b)
            else build σ b (build σ a m k) (k + a.numGates) (k + a.numGates + b.numGates))
            = (Circuit.eval σ a || Circuit.eval σ b)
          rw [ite_eq_left rfl]
        have eA : Lit.eval (build σ (.or a b) m k) (enc a k).out = Circuit.eval σ a := by
          rw [Lit.eval_congr (hM1 (enc a k).out.var hovA)]
          exact houtA
        have eB : Lit.eval (build σ (.or a b) m k) (enc b (k + a.numGates)).out
            = Circuit.eval σ b := by
          rw [Lit.eval_congr (hM2 (enc b (k + a.numGates)).out.var hovB)]
          exact houtB
        have rel : Lit.eval (build σ (.or a b) m k)
              (⟨k + a.numGates + b.numGates, true⟩ : Lit)
            = (Lit.eval (build σ (.or a b) m k) (enc a k).out ||
               Lit.eval (build σ (.or a b) m k) (enc b (k + a.numGates)).out) := by
          show build σ (.or a b) m k (k + a.numGates + b.numGates) =
            (Lit.eval (build σ (.or a b) m k) (enc a k).out ||
             Lit.eval (build σ (.or a b) m k) (enc b (k + a.numGates)).out)
          rw [hkv, eA, eB]
        exact orClauses_complete (build σ (.or a b) m k)
          ⟨k + a.numGates + b.numGates, true⟩ (enc a k).out (enc b (k + a.numGates)).out
          rel c hc
  | .not a, k, m, hinp, hm => by
      intro c hc
      have hinp_a : ∀ i, Circuit.InpMember i a → i < k := fun i hi => hinp i hi
      have hm_a : ∀ i, Circuit.InpMember i a → m i = σ i := fun i hi => hm i hi
      have hsatA := build_sat σ a k m hinp_a hm_a
      have houtA := build_out σ a k m hinp_a hm_a
      have hvarsA := enc_vars_bound a k hinp_a
      have hovA := out_var_lt a k hinp_a
      have hM1 : ∀ w, w < k + a.numGates → build σ (.not a) m k w = build σ a m k w := by
        intro w hw
        have hkv : w ≠ k + a.numGates := by omega
        show (if w = k + a.numGates then !(Circuit.eval σ a) else build σ a m k w)
          = build σ a m k w
        rw [ite_eq_right hkv]
      simp only [enc] at hc
      rcases List.mem_append.mp hc with hc | hc
      · refine (Clause.sat_congr ?_).mpr (hsatA c hc)
        intro l hl
        exact hM1 l.var (hvarsA c hc l hl)
      · have hkv : build σ (.not a) m k (k + a.numGates) = !(Circuit.eval σ a) := by
          show (if k + a.numGates = k + a.numGates then !(Circuit.eval σ a)
            else build σ a m k (k + a.numGates)) = !(Circuit.eval σ a)
          rw [ite_eq_left rfl]
        have eA : Lit.eval (build σ (.not a) m k) (enc a k).out = Circuit.eval σ a := by
          rw [Lit.eval_congr (hM1 (enc a k).out.var hovA)]
          exact houtA
        have rel : Lit.eval (build σ (.not a) m k) (⟨k + a.numGates, true⟩ : Lit)
            = !(Lit.eval (build σ (.not a) m k) (enc a k).out) := by
          show build σ (.not a) m k (k + a.numGates)
            = !(Lit.eval (build σ (.not a) m k) (enc a k).out)
          rw [hkv, eA]
        exact notClauses_complete (build σ (.not a) m k) ⟨k + a.numGates, true⟩
          (enc a k).out rel c hc

/-! ## The full encoding and the main theorem -/

/-- The Tseitin CNF: gate clauses plus the unit clause fixing the output to true. -/
def tseitin (C : Circuit) : CNF :=
  (enc C (C.maxInput + 1)).cnf ++ [[(enc C (C.maxInput + 1)).out]]

/-- Every input of a circuit lies below `maxInput + 1`. -/
theorem inp_lt_maxInput_succ (C : Circuit) (i : Nat) (hi : Circuit.InpMember i C) :
    i < C.maxInput + 1 := by
  have := Circuit.InpMember_le_maxInput hi
  omega

/-- **Main theorem**: the Tseitin encoding is satisfiable iff the circuit is. -/
theorem circuit_sat_iff_cnf_sat (C : Circuit) :
    (∃ σ, Circuit.eval σ C = true) ↔ SAT (tseitin C) := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hinp : ∀ i, Circuit.InpMember i C → i < C.maxInput + 1 := fun i hi => inp_lt_maxInput_succ C i hi
    have hm : ∀ i, Circuit.InpMember i C → σ i = σ i := fun i _ => rfl
    have hsat := build_sat σ C (C.maxInput + 1) σ hinp hm
    have hout := build_out σ C (C.maxInput + 1) σ hinp hm
    refine ⟨build σ C σ (C.maxInput + 1), ?_⟩
    intro c hc
    simp only [tseitin] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hsat c hc
    · have hc' : c = [(enc C (C.maxInput + 1)).out] := by simpa using hc
      rw [hc']
      have hout' : Lit.eval (build σ C σ (C.maxInput + 1)) (enc C (C.maxInput + 1)).out = true := by
        rw [hout]; exact hσ
      exact ⟨(enc C (C.maxInput + 1)).out, by simp, hout'⟩
  · rintro ⟨M, hM⟩
    have h1 : ∀ c ∈ (enc C (C.maxInput + 1)).cnf, Clause.sat M c := by
      intro c hc
      refine hM c ?_
      simp only [tseitin]
      exact List.mem_append.mpr (Or.inl hc)
    have hunit : Clause.sat M [(enc C (C.maxInput + 1)).out] := by
      refine hM _ ?_
      simp only [tseitin]
      exact List.mem_append.mpr (Or.inr (by simp))
    have hout : Lit.eval M (enc C (C.maxInput + 1)).out = true := by
      rcases hunit with ⟨l, hl, he⟩
      rcases List.mem_singleton.mp hl with rfl
      exact he
    have hcorr := enc_model_correct M C (C.maxInput + 1) h1
    refine ⟨M, ?_⟩
    rw [← hcorr]; exact hout

/-- The statement under its conventional name (CNF-SAT iff circuit-SAT). -/
theorem cnf_sat_iff_circuit_sat (C : Circuit) :
    SAT (tseitin C) ↔ (∃ σ, Circuit.eval σ C = true) :=
  (circuit_sat_iff_cnf_sat C).symm

/-! ## Size bounds: the encoding is linear in the circuit -/

/-- `enc` produces at most `3 * numGates` clauses (3 per AND/OR gate, 2 per NOT). -/
theorem enc_num_clauses_le : ∀ (C : Circuit) (k : Nat), (enc C k).cnf.length ≤ 3 * C.numGates
  | .inp i, k => by simp [enc]
  | .and a b, k => by
      have ha := enc_num_clauses_le a k
      have hb := enc_num_clauses_le b (k + a.numGates)
      simp only [enc, andClauses, List.length_append, List.length_cons, List.length_nil,
        Circuit.numGates]
      omega
  | .or a b, k => by
      have ha := enc_num_clauses_le a k
      have hb := enc_num_clauses_le b (k + a.numGates)
      simp only [enc, orClauses, List.length_append, List.length_cons, List.length_nil,
        Circuit.numGates]
      omega
  | .not a, k => by
      have ha := enc_num_clauses_le a k
      simp only [enc, notClauses, List.length_append, List.length_cons, List.length_nil,
        Circuit.numGates]
      omega

/-- Every clause in the full encoding has at most 3 literals (the unit clause has 1). -/
theorem enc_clause_len_le : ∀ (C : Circuit) (k : Nat),
    ∀ c ∈ (enc C k).cnf, c.length ≤ 3
  | .inp i, k => by
      intro c hc
      simp only [enc] at hc
      exact absurd hc (by simp)
  | .and a b, k => by
      intro c hc
      simp only [enc] at hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact enc_clause_len_le a k c hc
        · exact enc_clause_len_le b (k + a.numGates) c hc
      · simp only [andClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> simp
  | .or a b, k => by
      intro c hc
      simp only [enc] at hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact enc_clause_len_le a k c hc
        · exact enc_clause_len_le b (k + a.numGates) c hc
      · simp only [orClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> simp
  | .not a, k => by
      intro c hc
      simp only [enc] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact enc_clause_len_le a k c hc
      · simp only [notClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl <;> simp

/-- **Linear size bound**: the full encoding has at most `3 * numGates C + 1` clauses. -/
theorem tseitin_num_clauses_le (C : Circuit) :
    (tseitin C).length ≤ 3 * C.numGates + 1 := by
  simp only [tseitin, List.length_append, List.length_cons, List.length_nil]
  have := enc_num_clauses_le C (C.maxInput + 1)
  omega

/-- All clauses of the full encoding have at most 3 literals. -/
theorem tseitin_clause_len_le (C : Circuit) : ∀ c ∈ tseitin C, c.length ≤ 3 := by
  intro c hc
  simp only [tseitin] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact enc_clause_len_le C (C.maxInput + 1) c hc
  · have hc' : c = [(enc C (C.maxInput + 1)).out] := by simpa using hc
    rw [hc']; simp

/-- Size bound in terms of the total circuit size: at most `3 * size C + 1` clauses. -/
theorem tseitin_num_clauses_le_size (C : Circuit) :
    (tseitin C).length ≤ 3 * C.size + 1 := by
  have h1 := tseitin_num_clauses_le C
  have h2 := Circuit.numGates_le_size C
  omega

end Tseitin

#print axioms Tseitin.circuit_sat_iff_cnf_sat
#print axioms Tseitin.cnf_sat_iff_circuit_sat
#print axioms Tseitin.tseitin_num_clauses_le
#print axioms Tseitin.tseitin_clause_len_le
#print axioms Tseitin.tseitin_num_clauses_le_size
