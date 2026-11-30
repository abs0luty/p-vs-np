/-
  A self-contained, axiom-free fragment of DPLL complexity.

  Scope
  -----
  * `CNF` is `List (List (Nat × Bool))`; a literal is `(variable, polarity)`.
  * `litSat`/`clauseSat`/`sat` give the ordinary Tarskian semantics.
  * `restrict v b f` is the DPLL restriction "set variable `v` to `b`".
  * `solve vs f` is a branching solver that explores the full tree and
    returns `(verdict, nodeCount)`. `vs` is a superset of the formula's
    variables, so the recursion is structural and terminates.
  * We prove: the verdict equals semantic satisfiability, and the node count
    is at most `2^(k+1) - 1` where `k` is the number of distinct variables.

  Nothing here assumes `P = NP` or `P ≠ NP`; the development is a faithful,
  machine-checked statement about one concrete algorithm.
-/

namespace DPLL

/-- Literal: variable index together with polarity
    (`true` = positive occurrence). -/
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
/-- An assignment. Only finitely many variables are relevant to any formula. -/
abbrev Assign := Nat → Bool

/-! ## Semantics -/

/-- Truth of a literal under an assignment. -/
def litSat (a : Assign) : Lit → Bool
  | (v, true)  => a v
  | (v, false) => !(a v)

/-- Truth of a clause: disjunction of its literals. -/
def clauseSat (a : Assign) (c : Clause) : Bool := c.any (litSat a)

/-- Truth of a CNF: conjunction of its clauses. -/
def sat (a : Assign) (f : CNF) : Bool := f.all (clauseSat a)

/-- Semantic satisfiability. -/
def Sat (f : CNF) : Prop := ∃ a : Assign, sat a f = true

/-- Update an assignment at a single variable. -/
def update (a : Assign) (v : Nat) (b : Bool) : Assign :=
  fun y => if y = v then b else a y

@[simp] theorem update_self (a : Assign) (v : Nat) (b : Bool) :
    update a v b v = b := by simp [update]

theorem update_of_ne (a : Assign) (v : Nat) (b : Bool) (y : Nat) (h : y ≠ v) :
    update a v b y = a y := by simp [update, h]

theorem update_id (a : Assign) (v : Nat) : update a v (a v) = a := by
  funext y
  by_cases h : y = v
  · subst h; simp [update]
  · simp [update, h]

/-! ## Generic list lemmas -/

/-- Filtering out literals that are false does not change a clause's truth. -/
theorem any_filter_eq {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false → q x = false) :
    (l.filter p).any q = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ih' : (t.filter p).any q = t.any q :=
      ih (fun x hx hpx => h x (List.mem_cons_of_mem a hx) hpx)
    cases hp : p a with
    | true =>
      rw [List.filter_cons_of_pos hp, List.any_cons, List.any_cons, ih']
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; exact Bool.false_ne_true)]
      rw [List.any_cons, h a List.mem_cons_self hp, ih']
      simp

/-- Pointwise equality of predicates preserves `any`. -/
theorem any_congr {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.any_cons, List.any_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Pointwise equality of predicates preserves `all`. -/
theorem all_congr {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-! ## Restriction -/

/-- Does the clause contain the literal `(v, b)` (i.e. one made true by `v := b`)? -/
def hasSatLit (v : Nat) (b : Bool) (c : Clause) : Bool :=
  c.any (fun l => decide (l.1 = v ∧ l.2 = b))

/-- Remove every literal on variable `v`. -/
def delVar (v : Nat) (c : Clause) : Clause :=
  c.filter (fun l => decide (l.1 ≠ v))

/-- Restrict one clause.  If it already contains a satisfied literal we drop it
    (recorded as `none`); otherwise we delete all literals on `v`. -/
def restrictClause (v : Nat) (b : Bool) (c : Clause) : Option Clause :=
  match hasSatLit v b c with
  | true  => none
  | false => some (delVar v c)

/-- DPLL restriction: set variable `v` to `b` throughout the formula. -/
def restrict (v : Nat) (b : Bool) (f : CNF) : CNF :=
  f.filterMap (restrictClause v b)

/-- `none` contributes `true` (a dropped, satisfied clause). -/
def optClauseSat (a : Assign) : Option Clause → Bool
  | none   => true
  | some c => clauseSat a c

@[simp] theorem optClauseSat_none (a : Assign) : optClauseSat a none = true := rfl
@[simp] theorem optClauseSat_some (a : Assign) (c : Clause) :
    optClauseSat a (some c) = clauseSat a c := rfl

/-! ## Correctness of restriction -/

theorem litSat_update_of_ne (a : Assign) (v : Nat) (b : Bool) (l : Lit)
    (h : l.1 ≠ v) : litSat (update a v b) l = litSat a l := by
  obtain ⟨w, p⟩ := l
  simp only at h
  cases p <;> simp [litSat, update, h]

theorem clauseSat_update_of_noVar (a : Assign) (v : Nat) (b : Bool) (c : Clause)
    (h : ∀ l ∈ c, l.1 ≠ v) : clauseSat (update a v b) c = clauseSat a c := by
  exact any_congr _ _ c (fun l hl => litSat_update_of_ne a v b l (h l hl))

theorem sat_update_of_noVar (a : Assign) (v : Nat) (b : Bool) (f : CNF)
    (h : ∀ c ∈ f, ∀ l ∈ c, l.1 ≠ v) : sat (update a v b) f = sat a f := by
  exact all_congr _ _ f (fun c hc => clauseSat_update_of_noVar a v b c (h c hc))

/-- If the clause contains `(v,b)` then under any assignment with `a v = b`
    the clause is true. -/
theorem clauseSat_of_hasSatLit (a : Assign) (v : Nat) (b : Bool) (c : Clause)
    (hav : a v = b) (h : hasSatLit v b c = true) : clauseSat a c = true := by
  unfold hasSatLit at h
  rw [List.any_eq_true] at h
  obtain ⟨l, hl, hdec⟩ := h
  rw [decide_eq_true_eq] at hdec
  obtain ⟨h1, h2⟩ := hdec
  unfold clauseSat
  rw [List.any_eq_true]
  refine ⟨l, hl, ?_⟩
  obtain ⟨w, p⟩ := l
  simp only at h1 h2
  rw [h1, h2]
  cases b <;> simp [litSat, hav]

/-- A literal on `v` that is not `(v,b)` is false when `a v = b`. -/
theorem litSat_eq_false_of_ne_pol (a : Assign) (v : Nat) (b : Bool) (l : Lit)
    (hav : a v = b) (h1 : l.1 = v) (h2 : l.2 ≠ b) : litSat a l = false := by
  obtain ⟨w, p⟩ := l
  simp only at h1 h2
  subst h1
  cases p <;> cases b <;> simp_all [litSat]

/-- With no satisfied `v`-literal, deleting all `v`-literals preserves truth. -/
theorem clauseSat_delVar_of_noSat (a : Assign) (v : Nat) (b : Bool) (c : Clause)
    (hav : a v = b) (h : hasSatLit v b c = false) :
    clauseSat a (delVar v c) = clauseSat a c := by
  unfold delVar
  refine any_filter_eq _ _ c ?_
  intro l hl hf
  rw [decide_eq_false_iff_not] at hf
  have hlv : l.1 = v := by simpa using hf
  have hpne : l.2 ≠ b := by
    intro hpe
    subst hpe
    have hnot := (List.any_eq_false).mp h l hl
    exact hnot (decide_eq_true_eq.mpr ⟨hlv, rfl⟩)
  exact litSat_eq_false_of_ne_pol a v b l hav hlv hpne

/-- Restriction preserves truth under the assignment that extends `a` by `v := b`. -/
theorem sat_restrict (a : Assign) (v : Nat) (b : Bool) (f : CNF) (hav : a v = b) :
    sat a (restrict v b f) = sat a f := by
  unfold sat restrict
  -- Reduce `all` over a `filterMap` to `all` over per-clause option values.
  have key : ∀ l : CNF,
      (l.filterMap (restrictClause v b)).all (clauseSat a) =
      l.all (fun c => optClauseSat a (restrictClause v b c)) := by
    intro l
    induction l with
    | nil => rfl
    | cons c t ih =>
      rw [List.filterMap_cons]
      simp only [List.all_cons]
      cases hh : hasSatLit v b c with
      | true =>
        have hr : restrictClause v b c = none := by simp [restrictClause, hh]
        rw [hr]
        simp only [optClauseSat_none, Bool.true_and]
        exact ih
      | false =>
        have hr : restrictClause v b c = some (delVar v c) := by simp [restrictClause, hh]
        rw [hr]
        simp only [optClauseSat_some, List.all_cons]
        rw [ih]
  rw [key]
  apply all_congr
  intro c _
  cases hh : hasSatLit v b c with
  | true  => simp [restrictClause, hh, optClauseSat, clauseSat_of_hasSatLit a v b c hav hh]
  | false => simp [restrictClause, hh, optClauseSat, clauseSat_delVar_of_noSat a v b c hav hh]

/-- The restricted formula never mentions `v`. -/
theorem restrict_noVar (v : Nat) (b : Bool) (f : CNF) (c : Clause) (hc : c ∈ restrict v b f)
    (l : Lit) (hl : l ∈ c) : l.1 ≠ v := by
  unfold restrict at hc
  rw [List.mem_filterMap] at hc
  obtain ⟨c0, _, hc0⟩ := hc
  unfold restrictClause at hc0
  cases hh : hasSatLit v b c0 with
  | true => simp [hh] at hc0
  | false =>
    simp only [hh, Option.some.injEq] at hc0
    subst hc0
    unfold delVar at hl
    rw [List.mem_filter] at hl
    have := hl.2
    rw [decide_eq_true_eq] at this
    exact this

/-! ## Variables of a formula -/

def clVars (c : Clause) : List Nat := c.map (fun l => l.1)
def fVars (f : CNF) : List Nat := f.flatMap clVars

theorem mem_clVars_iff (x : Nat) (c : Clause) : x ∈ clVars c ↔ ∃ p, (x, p) ∈ c := by
  unfold clVars
  rw [List.mem_map]
  constructor
  · rintro ⟨l, hl, hf⟩
    obtain ⟨w, p⟩ := l
    simp only at hf
    rw [hf] at hl
    exact ⟨p, hl⟩
  · rintro ⟨p, hp⟩
    exact ⟨(x, p), hp, rfl⟩

theorem mem_fVars_iff (x : Nat) (f : CNF) : x ∈ fVars f ↔ ∃ c ∈ f, x ∈ clVars c := by
  unfold fVars
  rw [List.mem_flatMap]

theorem flatMap_eq_nil_iff {α β : Type} (g : α → List β) (l : List α) :
    l.flatMap g = [] ↔ ∀ x ∈ l, g x = [] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.append_eq_nil_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact h2 x hx
    · intro h
      exact ⟨h a List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem a hx)⟩

theorem fVars_eq_nil_iff (f : CNF) : fVars f = [] ↔ ∀ c ∈ f, c = [] := by
  unfold fVars
  rw [flatMap_eq_nil_iff]
  constructor
  · intro h c hc; exact List.map_eq_nil_iff.mp (h c hc)
  · intro h c hc; exact List.map_eq_nil_iff.mpr (h c hc)

/-- With no variables left, truth is independent of the assignment and equals
    "there is no empty clause". -/
theorem sat_of_noVars (a : Assign) (f : CNF) (hf : fVars f = []) : sat a f = f.isEmpty := by
  revert hf
  induction f with
  | nil => intro _; rfl
  | cons c t ih =>
    intro hf
    have hall := (fVars_eq_nil_iff (c :: t)).mp hf
    have hc : c = [] := hall c List.mem_cons_self
    have ht : fVars t = [] :=
      (fVars_eq_nil_iff t).mpr (fun x hx => hall x (List.mem_cons_of_mem c hx))
    have ih' := ih ht
    have h1 : sat a (c :: t) = (clauseSat a c && sat a t) := rfl
    have h2 : clauseSat a c = false := by rw [hc]; rfl
    have h3 : (c :: t).isEmpty = false := List.isEmpty_cons
    rw [h1, h2, ih', h3]
    rfl

/-! ## Distinct variables -/

def insertV (v : Nat) (acc : List Nat) : List Nat :=
  if v ∈ acc then acc else v :: acc

def distinctVars (f : CNF) : List Nat := (fVars f).foldr insertV []

theorem mem_insertV_self (v : Nat) (acc : List Nat) : v ∈ insertV v acc := by
  unfold insertV
  by_cases h : v ∈ acc
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact List.mem_cons_self

theorem mem_insertV_of_mem {x v : Nat} {acc : List Nat} (h : x ∈ acc) :
    x ∈ insertV v acc := by
  unfold insertV
  by_cases hv : v ∈ acc
  · rw [if_pos hv]; exact h
  · rw [if_neg hv]; exact List.mem_cons_of_mem v h

theorem mem_foldr_insertV : ∀ (l : List Nat) (x : Nat), x ∈ l → x ∈ l.foldr insertV []
  | [], x, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx => by
    show x ∈ insertV y (ys.foldr insertV [])
    rcases List.mem_cons.mp hx with hxy | hx
    · rw [hxy]; exact mem_insertV_self y (ys.foldr insertV [])
    · exact mem_insertV_of_mem (mem_foldr_insertV ys x hx)

theorem mem_distinctVars {x : Nat} {f : CNF} (h : x ∈ fVars f) : x ∈ distinctVars f :=
  mem_foldr_insertV (fVars f) x h

/-! ## The solver

`solve vs f` explores the whole tree, branching on `v` whenever `v` is still
present in `f`.  It returns `(verdict, nodeCount)`.  The second component counts
every call, including the leaves. -/

def solve : List Nat → CNF → Bool × Nat
  | [], f => (f.isEmpty, 1)
  | v :: vs, f =>
      if v ∈ fVars f then
        ((solve vs (restrict v false f)).1 || (solve vs (restrict v true f)).1,
         1 + (solve vs (restrict v false f)).2 + (solve vs (restrict v true f)).2)
      else
        ((solve vs f).1, 1 + (solve vs f).2)

/-! ## Membership facts used by the recursion -/

theorem mem_tail_of_cons {v x : Nat} {vs : List Nat} (h : x ∈ v :: vs) (hne : x ≠ v) :
    x ∈ vs := by
  rcases List.mem_cons.mp h with h' | hx
  · exact absurd h' hne
  · exact hx

theorem restrictClause_some {v : Nat} {b : Bool} {c0 c : Clause}
    (h : restrictClause v b c0 = some c) : c = delVar v c0 := by
  unfold restrictClause at h
  cases hh : hasSatLit v b c0 with
  | true => simp [hh] at h
  | false => simp [hh] at h; exact h.symm

theorem delVar_subset {v : Nat} {c : Clause} {l : Lit} (h : l ∈ delVar v c) : l ∈ c :=
  (List.mem_filter.mp h).1

theorem mem_restrict_orig {v : Nat} {b : Bool} {f : CNF} {c : Clause}
    (h : c ∈ restrict v b f) : ∃ c0 ∈ f, c = delVar v c0 := by
  unfold restrict at h
  rw [List.mem_filterMap] at h
  obtain ⟨c0, hc0, hsome⟩ := h
  exact ⟨c0, hc0, restrictClause_some hsome⟩

theorem fVars_restrict_subset {v : Nat} {b : Bool} {f : CNF} {x : Nat}
    (h : x ∈ fVars (restrict v b f)) : x ∈ fVars f := by
  rw [mem_fVars_iff] at h
  obtain ⟨c, hc, hxc⟩ := h
  obtain ⟨c0, hc0, rfl⟩ := mem_restrict_orig hc
  obtain ⟨p, hp⟩ := (mem_clVars_iff x (delVar v c0)).mp hxc
  exact (mem_fVars_iff x f).mpr ⟨c0, hc0, (mem_clVars_iff x c0).mpr ⟨p, delVar_subset hp⟩⟩

theorem v_nmem_fVars_restrict (v : Nat) (b : Bool) (f : CNF) :
    ¬ v ∈ fVars (restrict v b f) := by
  intro h
  rw [mem_fVars_iff] at h
  obtain ⟨c, hc, hvc⟩ := h
  rw [mem_clVars_iff] at hvc
  obtain ⟨p, hp⟩ := hvc
  exact (restrict_noVar v b f c hc (v, p) hp) rfl

theorem subset_restrict (v : Nat) (b : Bool) (f : CNF) (vs : List Nat)
    (h : ∀ x, x ∈ fVars f → x ∈ v :: vs) :
    ∀ x, x ∈ fVars (restrict v b f) → x ∈ vs := by
  intro x hx
  have hxv : x ≠ v := fun hxv => v_nmem_fVars_restrict v b f (hxv ▸ hx)
  exact mem_tail_of_cons (h x (fVars_restrict_subset hx)) hxv

theorem subset_skip (v : Nat) (f : CNF) (vs : List Nat)
    (h : ∀ x, x ∈ fVars f → x ∈ v :: vs) (hv : ¬ v ∈ fVars f) :
    ∀ x, x ∈ fVars f → x ∈ vs := by
  intro x hx
  have hxv : x ≠ v := fun hxv => hv (hxv ▸ hx)
  exact mem_tail_of_cons (h x hx) hxv

/-! ## The branching rule -/

/-- DPLL branching: a formula is satisfiable iff one of the two restrictions is. -/
theorem Sat_split (v : Nat) (f : CNF) :
    Sat f ↔ Sat (restrict v false f) ∨ Sat (restrict v true f) := by
  constructor
  · rintro ⟨a, ha⟩
    cases h : a v
    · left
      refine ⟨a, ?_⟩
      rw [sat_restrict a v false f h]; exact ha
    · right
      refine ⟨a, ?_⟩
      rw [sat_restrict a v true f h]; exact ha
  · rintro (⟨a0, ha0⟩ | ⟨a0, ha0⟩)
    · refine ⟨update a0 v false, ?_⟩
      rw [← sat_restrict (update a0 v false) v false f (update_self a0 v false)]
      rw [sat_update_of_noVar a0 v false (restrict v false f)
            (fun c hc l hl => restrict_noVar v false f c hc l hl)]
      exact ha0
    · refine ⟨update a0 v true, ?_⟩
      rw [← sat_restrict (update a0 v true) v true f (update_self a0 v true)]
      rw [sat_update_of_noVar a0 v true (restrict v true f)
            (fun c hc l hl => restrict_noVar v true f c hc l hl)]
      exact ha0

/-! ## Solver correctness -/

theorem solve_correct (vs : List Nat) (f : CNF)
    (h : ∀ x, x ∈ fVars f → x ∈ vs) :
    (solve vs f).1 = true ↔ Sat f := by
  induction vs generalizing f with
  | nil =>
    have hf : fVars f = [] := by
      cases hvv : fVars f with
      | nil => rfl
      | cons x xs =>
        exact absurd (h x (by rw [hvv]; exact List.mem_cons_self)) List.not_mem_nil
    have hs : (solve [] f).1 = f.isEmpty := rfl
    rw [hs]
    constructor
    · intro he
      have hf' : f = [] := List.isEmpty_iff.mp he
      rw [hf']
      exact ⟨fun _ => false, rfl⟩
    · rintro ⟨a, ha⟩
      have hsat : sat a f = f.isEmpty := sat_of_noVars a f hf
      rw [← hsat]; exact ha
  | cons v vs ih =>
    by_cases hmem : v ∈ fVars f
    · have h1 := subset_restrict v false f vs h
      have h2 := subset_restrict v true f vs h
      have e1 := ih (restrict v false f) h1
      have e2 := ih (restrict v true f) h2
      have hs : (solve (v :: vs) f).1 =
          ((solve vs (restrict v false f)).1 || (solve vs (restrict v true f)).1) := by
        simp only [solve, if_pos hmem]
      rw [hs, Bool.or_eq_true, e1, e2]
      exact (Sat_split v f).symm
    · have hsub := subset_skip v f vs h hmem
      have e := ih f hsub
      have hs : (solve (v :: vs) f).1 = (solve vs f).1 := by
        simp only [solve, if_neg hmem]
      rw [hs, e]

/-! ## Node-count bound -/

theorem solve_nodes_bound (vs : List Nat) (f : CNF)
    (h : ∀ x, x ∈ fVars f → x ∈ vs) :
    (solve vs f).2 + 1 ≤ 2 ^ (vs.length + 1) := by
  induction vs generalizing f with
  | nil =>
    show (solve [] f).2 + 1 ≤ 2 ^ (([] : List Nat).length + 1)
    simp [solve]
  | cons v vs ih =>
    have hp : 2 ^ ((v :: vs).length + 1)
        = 2 ^ (vs.length + 1) + 2 ^ (vs.length + 1) := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_two]
    by_cases hmem : v ∈ fVars f
    · have h1 := subset_restrict v false f vs h
      have h2 := subset_restrict v true f vs h
      have e1 := ih (restrict v false f) h1
      have e2 := ih (restrict v true f) h2
      have hs : (solve (v :: vs) f).2 =
          1 + (solve vs (restrict v false f)).2 + (solve vs (restrict v true f)).2 := by
        simp only [solve, if_pos hmem]
      rw [hs, hp]
      omega
    · have hsub := subset_skip v f vs h hmem
      have e := ih f hsub
      have hs : (solve (v :: vs) f).2 = 1 + (solve vs f).2 := by
        simp only [solve, if_neg hmem]
      have hP : 1 ≤ 2 ^ (vs.length + 1) := Nat.one_le_pow (vs.length + 1) 2 (by decide)
      rw [hs, hp]
      omega

/-- Main complexity theorem: with `k = (distinctVars f).length` distinct
    variables, the node count is at most `2^(k+1) - 1`. -/
theorem solve_nodes_le (f : CNF) :
    (solve (distinctVars f) f).2 ≤ 2 ^ ((distinctVars f).length + 1) - 1 := by
  have h := solve_nodes_bound (distinctVars f) f (fun x hx => mem_distinctVars hx)
  have hlt : (solve (distinctVars f) f).2 < 2 ^ ((distinctVars f).length + 1) := by omega
  exact Nat.le_sub_one_of_lt hlt

/-! ## Corollary: exponential worst case

`solve_nodes_le` bounds the node count by `2^(k+1) - 1`, where `k` is the
number of distinct variables.  That bound is exponential in `k`; the concrete
full-tree solver formalised here therefore is **not** a polynomial-time
algorithm and does **not** witness `P = NP`.

Honest scope: `solve_nodes_le` is an *upper* bound.  A matching `Ω(2^k)` lower
bound, which would be required to make a literal `Θ(2^n)` claim, is not proved
in this file.  What is machine-checked here is the exponential worst-case upper
bound and the solver's semantic correctness. -/

/-- The main bound, re-indexed by the number of distinct variables `k`. -/
theorem exponential_worst_case_bound (f : CNF) (k : Nat)
    (hk : k = (distinctVars f).length) :
    (solve (distinctVars f) f).2 ≤ 2 ^ (k + 1) - 1 := by
  subst hk
  exact solve_nodes_le f

end DPLL
