/-
  Resolution proof system for CNF, with soundness, a verified small example
  (`PHP_2`, 3 pigeons into 2 holes), a partial DPLL-to-resolution extraction,
  and a definition of polynomial-size refutation families.

  Self-contained: pure Lean 4 core, no Mathlib, no new axioms, no `sorry`,
  no `native_decide`.

  Main results:
    * `Resolution.resolve_sat`      — the resolution rule is sound
    * `Resolution.refutable_sound`  — a refutation implies unsatisfiability
    * `Resolution.php2_refutable`   — an explicit refutation of `PHP_2`
    * `Resolution.php2_unsat`       — `PHP_2` is unsatisfiable
    * `Resolution.refutable_of_refutable_restrict` — DPLL restriction lifting
    * `Resolution.resolution_complete` — completeness: unsatisfiable implies
      refutable (semantic-tree labelling)
    * `Resolution.dpll_split_lemma` — the Davis–Putnam combination lemma
    * `Resolution.tree_refutes_refutable` — DPLL tree extraction, unconditional
    * `Resolution.PolySizeRefutations` — the polynomial-size family predicate
-/

import PVNP.Tseitin

namespace Resolution

open Tseitin

/-! ## The resolution rule

Terms are `Tseitin`'s: a literal is `⟨var, pos⟩`, a clause is `List Lit`, a CNF
is `List Clause`, and `Clause.sat` / `CNF.sat` are the Tarskian semantics.

Resolving on `v` takes the positive occurrence `v` from the first parent and the
negative occurrence `¬v` from the second, concatenating what remains.  We do not
deduplicate: duplicate literals in clauses are permitted and are semantically
harmless. -/

/-- Delete every occurrence of the literal `l` from the clause `c`. -/
def eraseLit (l : Lit) (c : Clause) : Clause :=
  c.filter (fun x => decide (x ≠ l))

/-- Resolve two clauses on the variable `v`, using `⟨v, true⟩` in `c₁` and
    `⟨v, false⟩` in `c₂`.  The caller supplies the membership proofs. -/
def resolve (v : Nat) (c₁ c₂ : Clause) : Clause :=
  eraseLit ⟨v, true⟩ c₁ ++ eraseLit ⟨v, false⟩ c₂

@[simp] theorem eval_mk_true (s : Nat → Bool) (v : Nat) :
    Lit.eval s (⟨v, true⟩ : Lit) = s v := rfl

@[simp] theorem eval_mk_false (s : Nat → Bool) (v : Nat) :
    Lit.eval s (⟨v, false⟩ : Lit) = !(s v) := rfl

theorem mem_eraseLit {x l : Lit} {c : Clause} :
    x ∈ eraseLit l c ↔ x ∈ c ∧ x ≠ l := by
  unfold eraseLit
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    rw [decide_eq_true_eq] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [decide_eq_true_eq]; exact h2⟩

/-- `eraseLit` removes the singleton of its own literal. -/
theorem eraseLit_self (l : Lit) : eraseLit l [l] = [] := by
  unfold eraseLit
  simp

/-- **Soundness of the resolution rule.**  If both parents are satisfied by `s`,
    so is the resolvent obtained by resolving on `v`. -/
theorem resolve_sat {s : Nat → Bool} {v : Nat} {c₁ c₂ : Clause}
    (_hp : (⟨v, true⟩ : Lit) ∈ c₁) (_hn : (⟨v, false⟩ : Lit) ∈ c₂)
    (h₁ : Clause.sat s c₁) (h₂ : Clause.sat s c₂) :
    Clause.sat s (resolve v c₁ c₂) := by
  obtain ⟨l₂, hl₂, he₂⟩ := h₂
  obtain ⟨l₁, hl₁, he₁⟩ := h₁
  unfold resolve
  cases hb : s v with
  | true =>
      -- the second parent's satisfied literal is not `¬v`
      have hne : l₂ ≠ (⟨v, false⟩ : Lit) := by
        rintro rfl
        rw [eval_mk_false, hb] at he₂
        simp at he₂
      refine ⟨l₂, ?_, he₂⟩
      rw [List.mem_append]
      exact Or.inr (mem_eraseLit.mpr ⟨hl₂, hne⟩)
  | false =>
      have hne : l₁ ≠ (⟨v, true⟩ : Lit) := by
        rintro rfl
        rw [eval_mk_true, hb] at he₁
        simp at he₁
      refine ⟨l₁, ?_, he₁⟩
      rw [List.mem_append]
      exact Or.inl (mem_eraseLit.mpr ⟨hl₁, hne⟩)

/-! ## Refutations

A refutation is a finite list of clauses.  Each line is either an initial
clause of `F` or the resolvent of two earlier lines, and the empty clause
occurs among the lines.  `Step` records one such justified line; `Proof`
records that every line of a list is justified by the preceding lines. -/

/-- A single justified proof line relative to the preceding lines `prev`. -/
inductive Step (F : CNF) : List Clause → Clause → Prop where
  /-- An initial clause of `F`. -/
  | init {prev : List Clause} (c : Clause) (h : c ∈ F) : Step F prev c
  /-- A resolvent of two earlier lines. -/
  | res {prev : List Clause} (ci cj : Clause) (v : Nat)
      (hi : ci ∈ prev) (hj : cj ∈ prev)
      (hp : (⟨v, true⟩ : Lit) ∈ ci) (hn : (⟨v, false⟩ : Lit) ∈ cj) :
      Step F prev (resolve v ci cj)

/-- A list of clauses in which every line is justified by the preceding ones. -/
inductive Proof (F : CNF) : List Clause → Prop where
  | nil : Proof F []
  | snoc {prev : List Clause} {c : Clause} :
      Proof F prev → Step F prev c → Proof F (prev ++ [c])

/-- `F` has a resolution refutation. -/
def Refutable (F : CNF) : Prop :=
  ∃ lines, Proof F lines ∧ [] ∈ lines

theorem Step.mono {F : CNF} {prev : List Clause} {c : Clause}
    (h : Step F prev c) (l : List Clause) : Step F (l ++ prev) c := by
  cases h with
  | init c hc => exact Step.init c hc
  | res ci cj v hi hj hp hn =>
      exact Step.res ci cj v
        (List.mem_append.mpr (Or.inr hi))
        (List.mem_append.mpr (Or.inr hj)) hp hn

theorem Proof.append {F : CNF} {l₁ l₂ : List Clause}
    (h₁ : Proof F l₁) (h₂ : Proof F l₂) : Proof F (l₁ ++ l₂) := by
  induction h₂ generalizing l₁ with
  | nil => simpa using h₁
  | @snoc prev c hp hstep ih =>
      have hih : Proof F (l₁ ++ prev) := ih h₁
      have hstep' : Step F (l₁ ++ prev) c := Step.mono hstep l₁
      have := Proof.snoc hih hstep'
      simpa [List.append_assoc] using this

/-- Given that all preceding lines hold under `s`, a justified line holds. -/
theorem step_sat {F : CNF} {prev : List Clause} {c : Clause} {s : Nat → Bool}
    (h : Step F prev c) (hF : CNF.sat s F)
    (hprev : ∀ d ∈ prev, Clause.sat s d) : Clause.sat s c := by
  cases h with
  | init c hc => exact hF c hc
  | res ci cj v hi hj hp hn =>
      exact resolve_sat hp hn (hprev ci hi) (hprev cj hj)

/-- Every line of a proof from `F` is satisfied by any model of `F`. -/
theorem proof_sat {F : CNF} {lines : List Clause} {s : Nat → Bool}
    (hF : CNF.sat s F) (hp : Proof F lines) :
    ∀ c ∈ lines, Clause.sat s c := by
  induction hp with
  | nil => intro c hc; exact absurd hc (by simp)
  | snoc hp hstep ih =>
      intro d hd
      rw [List.mem_append] at hd
      rcases hd with hd | hd
      · exact ih d hd
      · rw [List.mem_singleton] at hd
        subst hd
        exact step_sat hstep hF ih

/-- The empty clause is unsatisfiable. -/
theorem not_sat_nil (s : Nat → Bool) : ¬ Clause.sat s [] := by
  simp [Clause.sat]

/-- **Soundness.**  A resolvable formula is unsatisfiable, so no assignment
    satisfies it.  This is the core theorem of the module. -/
theorem refutable_sound {F : CNF} (h : Refutable F) : ¬ SAT F := by
  rintro ⟨s, hs⟩
  obtain ⟨lines, hp, hempty⟩ := h
  exact not_sat_nil s (proof_sat hs hp [] hempty)

/-- The same statement in the requested shape: no assignment satisfies `F`. -/
theorem soundness {F : CNF} (h : Refutable F) (s : Nat → Bool) : ¬ CNF.sat s F :=
  fun hs => refutable_sound h ⟨s, hs⟩

/-! ## Weakening the formula: adding a clause already present -/

theorem Step.drop_append {F : CNF} {c : Clause} {prev : List Clause} {d : Clause}
    (hc : c ∈ F) (h : Step (F ++ [c]) prev d) : Step F prev d := by
  cases h with
  | init d hd =>
      rcases List.mem_append.mp hd with hd | hd
      · exact Step.init d hd
      · rw [List.mem_singleton] at hd
        subst hd
        exact Step.init d hc
  | res ci cj v hi hj hp hn => exact Step.res ci cj v hi hj hp hn

theorem Proof.of_append_mem {F : CNF} {c : Clause} {lines : List Clause}
    (hc : c ∈ F) (h : Proof (F ++ [c]) lines) : Proof F lines := by
  induction h with
  | nil => exact Proof.nil
  | snoc hp hstep ih => exact Proof.snoc ih (Step.drop_append hc hstep)

theorem refutable_of_append_mem {F : CNF} {c : Clause} (hc : c ∈ F)
    (h : Refutable (F ++ [c])) : Refutable F := by
  obtain ⟨lines, hp, hempty⟩ := h
  exact ⟨lines, Proof.of_append_mem hc hp, hempty⟩

/-! ## A verified example: `PHP_2`

`PHP_2` is the pigeonhole principle for 3 pigeons and 2 holes.  Variable
`2·p + h` says "pigeon `p` sits in hole `h`".  There are three pigeon clauses
(each pigeon sits somewhere) and six hole clauses (no two pigeons share a
hole).  The refutation below is a concrete 19-line list ending in the empty
clause; all membership side conditions are discharged by computation (`decide`),
so the proof term is the check. -/

def p0 : Clause := [⟨0, true⟩, ⟨1, true⟩]
def p1 : Clause := [⟨2, true⟩, ⟨3, true⟩]
def p2 : Clause := [⟨4, true⟩, ⟨5, true⟩]
def h0a : Clause := [⟨0, false⟩, ⟨2, false⟩]
def h0b : Clause := [⟨0, false⟩, ⟨4, false⟩]
def h0c : Clause := [⟨2, false⟩, ⟨4, false⟩]
def h1a : Clause := [⟨1, false⟩, ⟨3, false⟩]
def h1b : Clause := [⟨1, false⟩, ⟨5, false⟩]
def h1c : Clause := [⟨3, false⟩, ⟨5, false⟩]

/-- The pigeonhole formula `PHP_2`: 3 pigeons, 2 holes. -/
def PHP2 : CNF := [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c]

/-- `PHP_2` has a resolution refutation. -/
theorem php2_refutable : Refutable PHP2 := by
  -- initial lines
  have s0 : Proof PHP2 [p0] :=
    Proof.snoc Proof.nil (Step.init p0 (by decide))
  have s1 : Proof PHP2 [p0, p1] :=
    Proof.snoc s0 (Step.init p1 (by decide))
  have s2 : Proof PHP2 [p0, p1, p2] :=
    Proof.snoc s1 (Step.init p2 (by decide))
  have s3 : Proof PHP2 [p0, p1, p2, h0a] :=
    Proof.snoc s2 (Step.init h0a (by decide))
  have s4 : Proof PHP2 [p0, p1, p2, h0a, h0b] :=
    Proof.snoc s3 (Step.init h0b (by decide))
  have s5 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c] :=
    Proof.snoc s4 (Step.init h0c (by decide))
  have s6 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a] :=
    Proof.snoc s5 (Step.init h1a (by decide))
  have s7 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b] :=
    Proof.snoc s6 (Step.init h1b (by decide))
  have s8 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c] :=
    Proof.snoc s7 (Step.init h1c (by decide))
  -- derived lines
  have s9 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c,
      resolve 3 p1 h1c] :=
    Proof.snoc s8 (Step.res p1 h1c 3 (by decide) (by decide) (by decide) (by decide))
  have s10 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c,
      resolve 3 p1 h1c, resolve 5 p2 (resolve 3 p1 h1c)] :=
    Proof.snoc s9 (Step.res p2 (resolve 3 p1 h1c) 5
      (by decide) (by decide) (by decide) (by decide))
  have s11 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c,
      resolve 3 p1 h1c, resolve 5 p2 (resolve 3 p1 h1c),
      resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a] :=
    Proof.snoc s10 (Step.res (resolve 5 p2 (resolve 3 p1 h1c)) h0a 2
      (by decide) (by decide) (by decide) (by decide))
  have s12 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c,
      resolve 3 p1 h1c, resolve 5 p2 (resolve 3 p1 h1c),
      resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a,
      resolve 4 (resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a) h0b] :=
    Proof.snoc s11 (Step.res (resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a) h0b 4
      (by decide) (by decide) (by decide) (by decide))
  have s13 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c,
      resolve 3 p1 h1c, resolve 5 p2 (resolve 3 p1 h1c),
      resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a,
      resolve 4 (resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a) h0b,
      resolve 2 p1 h0c] :=
    Proof.snoc s12 (Step.res p1 h0c 2 (by decide) (by decide) (by decide) (by decide))
  have s14 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c,
      resolve 3 p1 h1c, resolve 5 p2 (resolve 3 p1 h1c),
      resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a,
      resolve 4 (resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a) h0b,
      resolve 2 p1 h0c, resolve 4 p2 (resolve 2 p1 h0c)] :=
    Proof.snoc s13 (Step.res p2 (resolve 2 p1 h0c) 4
      (by decide) (by decide) (by decide) (by decide))
  have s15 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c,
      resolve 3 p1 h1c, resolve 5 p2 (resolve 3 p1 h1c),
      resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a,
      resolve 4 (resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a) h0b,
      resolve 2 p1 h0c, resolve 4 p2 (resolve 2 p1 h0c),
      resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a] :=
    Proof.snoc s14 (Step.res (resolve 4 p2 (resolve 2 p1 h0c)) h1a 3
      (by decide) (by decide) (by decide) (by decide))
  have s16 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c,
      resolve 3 p1 h1c, resolve 5 p2 (resolve 3 p1 h1c),
      resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a,
      resolve 4 (resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a) h0b,
      resolve 2 p1 h0c, resolve 4 p2 (resolve 2 p1 h0c),
      resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a,
      resolve 5 (resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a) h1b] :=
    Proof.snoc s15 (Step.res (resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a) h1b 5
      (by decide) (by decide) (by decide) (by decide))
  have s17 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c,
      resolve 3 p1 h1c, resolve 5 p2 (resolve 3 p1 h1c),
      resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a,
      resolve 4 (resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a) h0b,
      resolve 2 p1 h0c, resolve 4 p2 (resolve 2 p1 h0c),
      resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a,
      resolve 5 (resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a) h1b,
      resolve 1 p0 (resolve 5 (resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a) h1b)] :=
    Proof.snoc s16 (Step.res p0
      (resolve 5 (resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a) h1b) 1
      (by decide) (by decide) (by decide) (by decide))
  have s18 : Proof PHP2 [p0, p1, p2, h0a, h0b, h0c, h1a, h1b, h1c,
      resolve 3 p1 h1c, resolve 5 p2 (resolve 3 p1 h1c),
      resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a,
      resolve 4 (resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a) h0b,
      resolve 2 p1 h0c, resolve 4 p2 (resolve 2 p1 h0c),
      resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a,
      resolve 5 (resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a) h1b,
      resolve 1 p0 (resolve 5 (resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a) h1b),
      resolve 0
        (resolve 1 p0 (resolve 5 (resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a) h1b))
        (resolve 4 (resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a) h0b)] :=
    Proof.snoc s17 (Step.res
      (resolve 1 p0 (resolve 5 (resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a) h1b))
      (resolve 4 (resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a) h0b) 0
      (by decide) (by decide) (by decide) (by decide))
  exact ⟨_, s18, by decide⟩

/-- `PHP_2` is unsatisfiable. -/
theorem php2_unsat : ¬ SAT PHP2 :=
  refutable_sound php2_refutable

/-- The exhibited refutation terminates in the empty clause. -/
example : resolve 0
    (resolve 1 p0
      (resolve 5 (resolve 3 (resolve 4 p2 (resolve 2 p1 h0c)) h1a) h1b))
    (resolve 4 (resolve 2 (resolve 5 p2 (resolve 3 p1 h1c)) h0a) h0b)
    = ([] : Clause) := by decide

/-- `PHP_2` has no satisfying assignment. -/
theorem php2_not_sat (s : Nat → Bool) : ¬ CNF.sat s PHP2 :=
  soundness php2_refutable s

/-! ## DPLL to resolution: the derivation framework

`Derives F c` means that some resolution derivation from `F` contains the
clause `c`.  Replaying a proof whose initial clauses come from another
formula `G` is the engine of the extraction: if every clause of `G` is
derivable from `F`, every line of a proof from `G` is derivable from `F`. -/

/-- `c` appears in some resolution derivation from `F`. -/
def Derives (F : CNF) (c : Clause) : Prop :=
  ∃ lines, Proof F lines ∧ c ∈ lines

theorem derives_init {F : CNF} {c : Clause} (h : c ∈ F) : Derives F c :=
  ⟨[c], Proof.snoc Proof.nil (Step.init c h), by simp⟩

theorem derives_res {F : CNF} {c₁ c₂ : Clause} {v : Nat}
    (h₁ : Derives F c₁) (h₂ : Derives F c₂)
    (hp : (⟨v, true⟩ : Lit) ∈ c₁) (hn : (⟨v, false⟩ : Lit) ∈ c₂) :
    Derives F (resolve v c₁ c₂) := by
  obtain ⟨l₁, p₁, m₁⟩ := h₁
  obtain ⟨l₂, p₂, m₂⟩ := h₂
  have hmem₁ : c₁ ∈ l₁ ++ l₂ := List.mem_append.mpr (Or.inl m₁)
  have hmem₂ : c₂ ∈ l₁ ++ l₂ := List.mem_append.mpr (Or.inr m₂)
  refine ⟨l₁ ++ l₂ ++ [resolve v c₁ c₂], ?_, ?_⟩
  · have h := Proof.snoc (Proof.append p₁ p₂)
      (Step.res c₁ c₂ v hmem₁ hmem₂ hp hn)
    simpa [List.append_assoc] using h
  · simp

theorem derives_of_proof {F G : CNF} {lines : List Clause}
    (hG : ∀ c ∈ G, Derives F c) (hp : Proof G lines) :
    ∀ c ∈ lines, Derives F c := by
  induction hp with
  | nil => intro c hc; exact absurd hc (by simp)
  | snoc hp hstep ih =>
      intro d hd
      rw [List.mem_append] at hd
      rcases hd with hd | hd
      · exact ih d hd
      · rw [List.mem_singleton] at hd
        subst hd
        cases hstep with
        | init => rename_i hc; exact hG _ hc
        | res => rename_i ci cj v hi hj hpv hn
                 exact derives_res (ih ci hi) (ih cj hj) hpv hn

/-- Replay a refutation of `G` as a refutation of `F`, provided every clause of
    `G` is derivable from `F`. -/
theorem refutable_of_all_derives {F G : CNF}
    (hG : ∀ c ∈ G, Derives F c) (hr : Refutable G) : Refutable F := by
  obtain ⟨lines, hp, hempty⟩ := hr
  obtain ⟨l, pl, hl⟩ := derives_of_proof hG hp [] hempty
  exact ⟨l, pl, hl⟩

/-! ## DPLL restriction

`hasLit`, `restrictClause` and `restrict` implement the DPLL restriction.  When
the clause is satisfied by `v := b` it is dropped; otherwise the occurrence of
the opposite literal is deleted.  (Since the satisfied polarity is absent, this
is the same as deleting all literals on `v`.) -/

def hasLit (v : Nat) (b : Bool) (c : Clause) : Bool :=
  c.any (fun l => decide (l = (⟨v, b⟩ : Lit)))

theorem hasLit_true_iff {v : Nat} {b : Bool} {c : Clause} :
    hasLit v b c = true ↔ (⟨v, b⟩ : Lit) ∈ c := by
  unfold hasLit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hd⟩
    rw [decide_eq_true_eq] at hd
    rw [← hd]; exact hx
  · intro h
    exact ⟨_, h, by rw [decide_eq_true_eq]⟩

def restrictClause (v : Nat) (b : Bool) (c : Clause) : Option Clause :=
  if hasLit v b c then none
  else if hasLit v (!b) c then some (eraseLit ⟨v, !b⟩ c)
  else some c

def restrict (v : Nat) (b : Bool) (f : CNF) : CNF :=
  f.filterMap (restrictClause v b)

/-- Every clause of the restricted formula is derivable from `F` together with
    the unit clause fixing `v := b`. -/
theorem derives_of_mem_restrict {F : CNF} {v : Nat} {b : Bool} {c : Clause}
    (hc : c ∈ restrict v b F) : Derives (F ++ [[⟨v, b⟩]]) c := by
  unfold restrict at hc
  rw [List.mem_filterMap] at hc
  obtain ⟨c0, hc0F, hrc⟩ := hc
  have hc0 : Derives (F ++ [[⟨v, b⟩]]) c0 :=
    derives_init (List.mem_append.mpr (Or.inl hc0F))
  have hunit : Derives (F ++ [[⟨v, b⟩]]) [⟨v, b⟩] :=
    derives_init (List.mem_append.mpr (Or.inr (by simp)))
  unfold restrictClause at hrc
  split at hrc
  · simp at hrc
  · rename_i hb
    split at hrc
    · rename_i hnb
      simp only [Option.some.injEq] at hrc
      subst hrc
      have hmem : (⟨v, !b⟩ : Lit) ∈ c0 := hasLit_true_iff.mp hnb
      cases b
      · -- `b = false`: resolve `c0` with the unit on `v`
        have hres := derives_res hc0 hunit hmem (by simp)
        have heq : resolve v c0 [⟨v, false⟩] = eraseLit ⟨v, true⟩ c0 := by
          unfold resolve
          rw [eraseLit_self]
          simp
        rw [heq] at hres
        simpa using hres
      · -- `b = true`: resolve the unit with `c0`
        have hres := derives_res hunit hc0 (by simp) hmem
        have heq : resolve v [⟨v, true⟩] c0 = eraseLit ⟨v, false⟩ c0 := by
          unfold resolve
          rw [eraseLit_self]
          simp
        rw [heq] at hres
        simpa using hres
    · rename_i hnb
      simp only [Option.some.injEq] at hrc
      subst hrc
      exact hc0

/-- Restriction lifting: a refutation of the restricted formula yields a
    refutation of the formula with the unit assumption added. -/
theorem refutable_of_refutable_restrict {F : CNF} {v : Nat} {b : Bool}
    (h : Refutable (restrict v b F)) : Refutable (F ++ [[⟨v, b⟩]]) :=
  refutable_of_all_derives (fun _ hc => derives_of_mem_restrict hc) h

/-! ## Semantic-tree completeness

The Davis–Putnam combination step is proved here by the classical semantic-tree
(DPLL-labelling) argument.  Given `¬ SAT F`, label every node of the complete
assignment tree over the variables of `F` by a clause of `F` that is falsified
along the path to that node.  At a split on `v`, if the two children's labels
contain the two opposite literals of `v`, resolve them on `v`; otherwise copy up
the label that does not mention `v` (it is falsified at the parent as well).
The label at the root mentions no variable, hence is the empty clause, and
every label is derivable by resolution from `F`.  This yields
`resolution_complete` (`¬ SAT F → Refutable F`) and therefore the combination
lemma `dpll_split_lemma`, with no appeal to weakening. -/

/-- The variables occurring in a clause. -/
def clVars (c : Clause) : List Nat := c.map (fun l => l.var)

/-- The variables occurring in a CNF. -/
def fVars (F : CNF) : List Nat := F.flatMap clVars

theorem var_mem_fVars {l : Lit} {c : Clause} {F : CNF}
    (hl : l ∈ c) (hc : c ∈ F) : l.var ∈ fVars F := by
  unfold fVars clVars
  rw [List.mem_flatMap]
  exact ⟨c, hc, List.mem_map.mpr ⟨l, hl, rfl⟩⟩

theorem mem_tail_of_cons {v x : Nat} {vs : List Nat}
    (h : x ∈ v :: vs) (hne : x ≠ v) : x ∈ vs := by
  rcases List.mem_cons.mp h with h' | hx
  · exact absurd h' hne
  · exact hx

/-- A partial assignment: a value for some of the variables. -/
abbrev Partial := Nat → Option Bool

/-- Extend a partial assignment at `v`. -/
def upd (ρ : Partial) (v : Nat) (b : Bool) : Partial :=
  fun x => if x = v then some b else ρ x

@[simp] theorem upd_self (ρ : Partial) (v : Nat) (b : Bool) :
    upd ρ v b v = some b := by simp [upd]

theorem upd_of_ne (ρ : Partial) (v : Nat) (b : Bool) {x : Nat} (h : x ≠ v) :
    upd ρ v b x = ρ x := by simp [upd, h]

/-- The total assignment extending a partial one (unset variables are `false`). -/
def totalOf (ρ : Partial) : Nat → Bool := fun x => (ρ x).getD false

theorem some_totalOf {ρ : Partial} {x : Nat} (h : ρ x ≠ none) :
    ρ x = some (totalOf ρ x) := by
  cases hx : ρ x with
  | none => exact absurd hx h
  | some b => simp [totalOf, hx]

/-- `c` is falsified by the partial assignment `ρ`: every literal of `c` is
    assigned a value that makes it false. -/
def falsifiedBy (ρ : Partial) (c : Clause) : Prop :=
  ∀ l ∈ c, ρ l.var = some (!l.pos)

/-- A literal falsified under a total assignment determines its variable's value. -/
theorem eval_false_val {s : Nat → Bool} {l : Lit} (h : Lit.eval s l = false) :
    s l.var = !l.pos := by
  obtain ⟨v, p⟩ := l
  cases p <;> simp_all [Lit.eval]

/-- Boolean clause satisfaction, to make the clause search decidable without
    classical choice. -/
def clauseSatB (s : Nat → Bool) (c : Clause) : Bool :=
  c.any (fun l => Lit.eval s l)

theorem clauseSatB_iff {s : Nat → Bool} {c : Clause} :
    clauseSatB s c = true ↔ Clause.sat s c := by
  unfold clauseSatB Clause.sat
  rw [List.any_eq_true]

/-- In an unsatisfiable formula, every assignment leaves some clause with all
    of its literals false. -/
theorem exists_false_clause (s : Nat → Bool) (F : CNF) (h : ¬ CNF.sat s F) :
    ∃ c ∈ F, ∀ l ∈ c, Lit.eval s l = false := by
  induction F with
  | nil => exact absurd (fun c hc => by simp at hc) h
  | cons c t ih =>
      by_cases hc : clauseSatB s c = true
      · have hcsat : Clause.sat s c := clauseSatB_iff.mp hc
        have ht : ¬ CNF.sat s t := by
          intro hst
          exact h (fun d hd => by
            rcases List.mem_cons.mp hd with rfl | hd
            · exact hcsat
            · exact hst d hd)
        obtain ⟨d, hd, hdf⟩ := ih ht
        exact ⟨d, List.mem_cons_of_mem c hd, hdf⟩
      · have hall : ∀ l ∈ c, Lit.eval s l = false := by
          intro l hl
          cases hb : Lit.eval s l with
          | false => rfl
          | true => exact absurd (clauseSatB_iff.mpr ⟨l, hl, hb⟩) hc
        exact ⟨c, List.mem_cons_self, hall⟩

/-! ### Merging labels across a split -/

theorem copy_false_fals {ρ : Partial} {v : Nat} {C : Clause}
    (h : falsifiedBy (upd ρ v false) C) (hC : (⟨v, true⟩ : Lit) ∉ C) :
    falsifiedBy ρ C := by
  intro l hl
  obtain ⟨w, p⟩ := l
  have hvl : upd ρ v false w = some (!p) := h ⟨w, p⟩ hl
  by_cases hw : w = v
  · exfalso
    subst hw
    rw [upd_self] at hvl
    have hp : p = true := by
      have hh : (!p) = false := by injection hvl with hh; exact hh.symm
      cases p <;> simp_all
    subst hp
    exact hC hl
  · rw [upd_of_ne _ _ _ hw] at hvl
    exact hvl

theorem copy_true_fals {ρ : Partial} {v : Nat} {D : Clause}
    (h : falsifiedBy (upd ρ v true) D) (hD : (⟨v, false⟩ : Lit) ∉ D) :
    falsifiedBy ρ D := by
  intro l hl
  obtain ⟨w, p⟩ := l
  have hvl : upd ρ v true w = some (!p) := h ⟨w, p⟩ hl
  by_cases hw : w = v
  · exfalso
    subst hw
    rw [upd_self] at hvl
    have hp : p = false := by
      have hh : (!p) = true := by injection hvl with hh; exact hh.symm
      cases p <;> simp_all
    subst hp
    exact hD hl
  · rw [upd_of_ne _ _ _ hw] at hvl
    exact hvl

theorem resolve_fals {ρ : Partial} {v : Nat} {C D : Clause}
    (hC : falsifiedBy (upd ρ v false) C) (hD : falsifiedBy (upd ρ v true) D) :
    falsifiedBy ρ (resolve v C D) := by
  intro l hl
  unfold resolve at hl
  rw [List.mem_append] at hl
  obtain ⟨w, p⟩ := l
  rcases hl with hl | hl
  · obtain ⟨hmem, hne⟩ := mem_eraseLit.mp hl
    have hvl : upd ρ v false w = some (!p) := hC ⟨w, p⟩ hmem
    have hw : w ≠ v := by
      intro hw
      subst hw
      rw [upd_self] at hvl
      have hp : p = true := by
        have hh : (!p) = false := by injection hvl with hh; exact hh.symm
        cases p <;> simp_all
      subst hp
      exact hne rfl
    rwa [upd_of_ne _ _ _ hw] at hvl
  · obtain ⟨hmem, hne⟩ := mem_eraseLit.mp hl
    have hvl : upd ρ v true w = some (!p) := hD ⟨w, p⟩ hmem
    have hw : w ≠ v := by
      intro hw
      subst hw
      rw [upd_self] at hvl
      have hp : p = false := by
        have hh : (!p) = true := by injection hvl with hh; exact hh.symm
        cases p <;> simp_all
      subst hp
      exact hne rfl
    rwa [upd_of_ne _ _ _ hw] at hvl

/-! ### The labelling recursion -/

/-- Semantic-tree labelling: for every partial assignment there is a clause
    derivable from `F` and falsified by the assigned part. -/
theorem tree_label (F : CNF) (hunsat : ¬ SAT F) :
    ∀ (vs : List Nat) (ρ : Partial),
      (∀ x, x ∈ fVars F → ρ x ≠ none ∨ x ∈ vs) →
      ∃ c, Derives F c ∧ falsifiedBy ρ c
  | [], ρ, hdom => by
      have hn : ¬ CNF.sat (totalOf ρ) F := fun hs => hunsat ⟨totalOf ρ, hs⟩
      obtain ⟨c, hcF, hall⟩ := exists_false_clause (totalOf ρ) F hn
      refine ⟨c, derives_init hcF, ?_⟩
      intro l hl
      have hne : ρ l.var ≠ none := by
        rcases hdom l.var (var_mem_fVars hl hcF) with h | h
        · exact h
        · exact absurd h (by simp)
      calc ρ l.var = some (totalOf ρ l.var) := some_totalOf hne
        _ = some (!l.pos) := by rw [eval_false_val (hall l hl)]
  | v :: vs, ρ, hdom => by
      have ih : ∀ (ρ : Partial),
          (∀ x, x ∈ fVars F → ρ x ≠ none ∨ x ∈ vs) →
          ∃ c, Derives F c ∧ falsifiedBy ρ c := tree_label F hunsat vs
      have hdomF : ∀ x, x ∈ fVars F → upd ρ v false x ≠ none ∨ x ∈ vs := by
        intro x hx
        rcases hdom x hx with h | h
        · by_cases hxv : x = v
          · subst hxv; left; simp [upd]
          · left; rw [upd_of_ne _ _ _ hxv]; exact h
        · by_cases hxv : x = v
          · subst hxv; left; simp [upd]
          · right; exact mem_tail_of_cons h hxv
      have hdomT : ∀ x, x ∈ fVars F → upd ρ v true x ≠ none ∨ x ∈ vs := by
        intro x hx
        rcases hdom x hx with h | h
        · by_cases hxv : x = v
          · subst hxv; left; simp [upd]
          · left; rw [upd_of_ne _ _ _ hxv]; exact h
        · by_cases hxv : x = v
          · subst hxv; left; simp [upd]
          · right; exact mem_tail_of_cons h hxv
      obtain ⟨C, hderC, hfalsC⟩ := ih (upd ρ v false) hdomF
      obtain ⟨D, hderD, hfalsD⟩ := ih (upd ρ v true) hdomT
      by_cases hC : (⟨v, true⟩ : Lit) ∈ C
      · by_cases hD : (⟨v, false⟩ : Lit) ∈ D
        · exact ⟨resolve v C D, derives_res hderC hderD hC hD,
            resolve_fals hfalsC hfalsD⟩
        · exact ⟨D, hderD, copy_true_fals hfalsD hD⟩
      · exact ⟨C, hderC, copy_false_fals hfalsC hC⟩

/-- **Resolution completeness.**  Every unsatisfiable CNF has a refutation. -/
theorem resolution_complete {F : CNF} (h : ¬ SAT F) : Derives F [] := by
  obtain ⟨c, hder, hfals⟩ :=
    tree_label F h (fVars F) (fun _ => none) (by
      intro x hx
      exact Or.inr hx)
  have hc : c = [] := by
    cases c with
    | nil => rfl
    | cons l ls =>
        have := hfals l List.mem_cons_self
        simp at this
  rw [hc] at hder
  exact hder

/-! ## A complete DPLL tree

`TreeRefutes F` records a complete DPLL tree: a leaf is a node whose formula
contains the empty clause (all its clauses are already refuted), a unit node
propagates a unit clause, and a split node branches the two values of a
variable.  Restriction performs the simplification that unit propagation does:
satisfied clauses are removed and falsified literals are deleted.

The Davis–Putnam combination step is `dpll_split_lemma`, proved outright above
from resolution completeness (`resolution_complete`), so the extraction below is
unconditional. -/

inductive TreeRefutes : CNF → Prop where
  | empty (F : CNF) (h : [] ∈ F) : TreeRefutes F
  | unit (F : CNF) (v : Nat) (b : Bool) (hmem : [⟨v, b⟩] ∈ F)
      (hsub : TreeRefutes (restrict v b F)) : TreeRefutes F
  | split (F : CNF) (v : Nat)
      (hfalse : TreeRefutes (restrict v false F))
      (htrue : TreeRefutes (restrict v true F)) : TreeRefutes F

/-- The Davis–Putnam combination lemma: refutations of the two unit
    extensions of `F` combine into a refutation of `F`. -/
def DPLLSplitLemma : Prop :=
  ∀ (F : CNF) (v : Nat),
    Refutable (F ++ [[⟨v, true⟩]]) →
    Refutable (F ++ [[⟨v, false⟩]]) → Refutable F

/-- **The Davis–Putnam combination lemma, proved.**  If both unit extensions of
    `F` are refutable, then `F` is.  By soundness both extensions are
    unsatisfiable; a model of `F` would extend to a model of whichever extension
    matches its value at `v`, so `F` is unsatisfiable; then `resolution_complete`
    yields a refutation. -/
theorem dpll_split_lemma : DPLLSplitLemma := by
  intro F v h1 h2
  have hns1 : ¬ SAT (F ++ [[⟨v, true⟩]]) := refutable_sound h1
  have hns2 : ¬ SAT (F ++ [[⟨v, false⟩]]) := refutable_sound h2
  have hunsat : ¬ SAT F := by
    rintro ⟨s, hs⟩
    cases hb : s v with
    | true =>
        apply hns1
        refine ⟨s, ?_⟩
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hs c hc
        · rw [List.mem_singleton] at hc
          subst hc
          exact ⟨⟨v, true⟩, List.mem_cons_self, by simp [hb]⟩
    | false =>
        apply hns2
        refine ⟨s, ?_⟩
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hs c hc
        · rw [List.mem_singleton] at hc
          subst hc
          exact ⟨⟨v, false⟩, List.mem_cons_self, by simp [hb]⟩
  exact resolution_complete hunsat

/-- A complete DPLL tree yields a resolution refutation, unconditionally. -/
theorem tree_refutes_refutable :
    ∀ {F : CNF}, TreeRefutes F → Refutable F := by
  intro F ht
  induction ht with
  | empty F hmem =>
      exact ⟨[[]], Proof.snoc Proof.nil (Step.init [] hmem), by simp⟩
  | unit F v b hmem _ ih =>
      exact refutable_of_append_mem hmem (refutable_of_refutable_restrict ih)
  | split F v _ _ ihf iht =>
      exact dpll_split_lemma F v (refutable_of_refutable_restrict iht)
        (refutable_of_refutable_restrict ihf)

/-! ## Polynomial-size refutation families

The Cook–Reckhow framing (comment only, not formalised): a proof system is a
polynomial-time verifier whose range is the set of tautologies; `NP = coNP`
holds iff some proof system is polynomially bounded.  Resolution is one such
system, and a superpolynomial lower bound for a family of unsatisfiable CNFs
separates resolution from stronger systems — it does *not* separate `NP` from
`coNP`, because that would need a lower bound for *every* system (or `NP ≠
coNP` itself, which implies all such lower bounds nonconstructively).

What is formalised here is only the statement that a family admits
polynomial-size resolution refutations.  The interesting theorems (Haken's
`2^{Ω(n)}` bound for `PHP_n`, Urquhart's for Tseitin formulas) are lower
bounds and are not formalised; the predicate below is the upper-bound side. -/

/-- A unary function is bounded by a polynomial. -/
def IsPolyBound (p : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n, p n ≤ c * (n + 1) ^ k

/-- Size of a refutation: its number of lines. -/
def refutationSize (lines : List Clause) : Nat := lines.length

/-- A family `family n` of CNFs has polynomial-size resolution refutations if
    some polynomial bounds the length of a refutation of every member. -/
def PolySizeRefutations (family : Nat → CNF) : Prop :=
  ∃ p : Nat → Nat, IsPolyBound p ∧
    ∀ n, ∃ lines : List Clause,
      Proof (family n) lines ∧ [] ∈ lines ∧ refutationSize lines ≤ p n

/-- Polynomial-size refutability implies unsatisfiability for every member. -/
theorem poly_size_refutations_unsat {family : Nat → CNF}
    (h : PolySizeRefutations family) : ∀ n, ¬ SAT (family n) := by
  intro n
  obtain ⟨p, _hpoly, href⟩ := h
  obtain ⟨lines, hproof, hempty, _hsize⟩ := href n
  exact refutable_sound ⟨lines, hproof, hempty⟩

end Resolution
