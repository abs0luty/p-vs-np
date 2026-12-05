/-
Khrapchenko's lower bound for De Morgan formulas.

A De Morgan formula over `n` variables is built from `var i`, `neg`, `and` and
`or`.  It is fanout-free: it is a tree, so every subformula is used once and the
computed Boolean function is `eval φ x`.

Leaf convention.  We count *variable occurrences*: `var` contributes 1, `neg`
contributes nothing extra (a negated literal is still one leaf), and `and`/`or`
contribute the sum.  This is the usual "number of literals" measure; a literal
`x_i` or `¬x_i` counts as exactly one leaf.

Main results.
* `leaves_ge_n` : a formula computing `n`-bit parity has at least `n` leaves.
* `khrap_pos` / `khrap_neg` : Khrapchenko's combinatorial bound.  For a formula
  `φ` and sets `A ⊆ φ⁻¹(1)`, `B ⊆ φ⁻¹(0)`, the number of `edges A B` of ordered
  pairs `(a,b) ∈ A × B` differing in a single coordinate satisfies
  `edges A B ^ 2 ≤ leaves φ * card A * card B`.
* `parity_lower_bound` : any formula computing `n`-bit parity has at least
  `n^2` leaves.

The counting is entirely elementary: assignments are `Fin n → Bool`, the
universe is the recursively built list `assigns n`, and cardinalities are
`List.countP` over it.  No `sorry`, no `axiom`, no `native_decide`, no Mathlib.
-/
import PVNP.Basic

namespace PVNP
namespace Khrapchenko

/-! ## Assignments -/

/-- A Boolean assignment of `n` variables. -/
abbrev Assign (n : Nat) : Type := Fin n → Bool

/-! ## Fanout-free De Morgan formulas -/

/-- A De Morgan formula over `n` variables.  Fanout-freeness is structural: it is
an inductive tree, so each subformula is referenced once. -/
inductive Formula (n : Nat) : Type where
  /-- Variable `i`. -/
  | var : Fin n → Formula n
  /-- Negation. -/
  | neg : Formula n → Formula n
  /-- Conjunction. -/
  | and : Formula n → Formula n → Formula n
  /-- Disjunction. -/
  | or : Formula n → Formula n → Formula n

namespace Formula

variable {n : Nat}

/-- Evaluation of a formula on an assignment. -/
def eval : Formula n → Assign n → Bool
  | var i, x => x i
  | neg φ, x => !(φ.eval x)
  | and φ ψ, x => φ.eval x && ψ.eval x
  | or φ ψ, x => φ.eval x || ψ.eval x

/-- Number of leaves (variable occurrences).  Negations are free; a literal is
one leaf. -/
def leaves : Formula n → Nat
  | var _ => 1
  | neg φ => φ.leaves
  | and φ ψ => φ.leaves + ψ.leaves
  | or φ ψ => φ.leaves + ψ.leaves

/-- `occurs i φ` is true when variable `i` appears in `φ`. -/
def occurs (i : Fin n) : Formula n → Bool
  | var j => decide (i = j)
  | neg φ => φ.occurs i
  | and φ ψ => φ.occurs i || ψ.occurs i
  | or φ ψ => φ.occurs i || ψ.occurs i

end Formula

/-! ## Basic list operations on assignments

`init`, `last` and `extend` split and rebuild an assignment along the last
coordinate. -/

/-- The first `n` coordinates of an assignment of `n+1` variables. -/
def init {n : Nat} (x : Assign (n + 1)) : Assign n := fun i => x i.castSucc

/-- The last coordinate of an assignment of `n+1` variables. -/
def last {n : Nat} (x : Assign (n + 1)) : Bool := x (Fin.last n)

/-- Rebuild an assignment from its first `n` coordinates and a last coordinate. -/
def extend {n : Nat} (x : Assign n) (b : Bool) : Assign (n + 1) :=
  fun i => if h : (i : Nat) < n then x ⟨i, h⟩ else b

@[simp] theorem init_extend {n : Nat} (x : Assign n) (b : Bool) :
    init (extend x b) = x := by
  funext i
  simp [init, extend, Fin.val_castSucc]

@[simp] theorem last_extend {n : Nat} (x : Assign n) (b : Bool) :
    last (extend x b) = b := by
  simp [last, extend, Fin.val_last]

@[simp] theorem extend_castSucc {n : Nat} (x : Assign n) (b : Bool) (i : Fin n) :
    extend x b i.castSucc = x i := by
  simp [extend, Fin.val_castSucc]

@[simp] theorem extend_last {n : Nat} (x : Assign n) (b : Bool) :
    extend x b (Fin.last n) = b := by
  simp [extend, Fin.val_last]

/-- Every assignment is rebuilt from its initial segment and its last bit. -/
theorem extend_init_last {n : Nat} (x : Assign (n + 1)) :
    extend (init x) (last x) = x := by
  funext i
  induction i using Fin.reverseInduction with
  | last => simp [extend, last, Fin.val_last]
  | cast j ih => simp [extend, init, Fin.val_castSucc]

/-- The list of all assignments of `n` variables, built by splitting on the last
coordinate. -/
def assigns : (n : Nat) → List (Assign n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (assigns n).map (fun x => extend x false)
             ++ (assigns n).map (fun x => extend x true)

/-! ## Flipping one coordinate -/

/-- Flip coordinate `j` of an assignment. -/
def flipAt {n : Nat} (j : Fin n) (x : Assign n) : Assign n :=
  fun k => if k = j then !(x k) else x k

@[simp] theorem flipAt_self {n : Nat} (j : Fin n) (x : Assign n) :
    flipAt j x j = !(x j) := by
  simp [flipAt]

theorem flipAt_of_ne {n : Nat} {j k : Fin n} (x : Assign n) (h : k ≠ j) :
    flipAt j x k = x k := by
  simp [flipAt, h]

/-- Flipping a coordinate is an involution. -/
theorem flipAt_involutive {n : Nat} (j : Fin n) :
    ∀ x : Assign n, flipAt j (flipAt j x) = x := by
  intro x
  funext k
  by_cases h : k = j
  · subst h; simp [flipAt]
  · simp [flipAt, h]

/-- Flipping the last coordinate maps `extend x false` to `extend x true`. -/
@[simp] theorem flipAt_last_false {n : Nat} (x : Assign n) :
    flipAt (Fin.last n) (extend x false) = extend x true := by
  funext i
  induction i using Fin.reverseInduction with
  | last => simp [flipAt, extend, Fin.val_last]
  | cast j ih =>
      have hne : (j.castSucc : Fin (n + 1)) ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h
        rw [Fin.val_castSucc, Fin.val_last] at this; omega
      simp [flipAt, hne, extend, Fin.val_castSucc]

/-- Flipping the last coordinate maps `extend x true` to `extend x false`. -/
@[simp] theorem flipAt_last_true {n : Nat} (x : Assign n) :
    flipAt (Fin.last n) (extend x true) = extend x false := by
  funext i
  induction i using Fin.reverseInduction with
  | last => simp [flipAt, extend, Fin.val_last]
  | cast j ih =>
      have hne : (j.castSucc : Fin (n + 1)) ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h
        rw [Fin.val_castSucc, Fin.val_last] at this; omega
      simp [flipAt, hne, extend, Fin.val_castSucc]

/-- Flipping an early coordinate commutes with `extend`. -/
@[simp] theorem flipAt_castSucc_extend {n : Nat} (j : Fin n) (x : Assign n) (b : Bool) :
    flipAt (j.castSucc) (extend x b) = extend (flipAt j x) b := by
  funext i
  induction i using Fin.reverseInduction with
  | last =>
      have hne : (Fin.last n : Fin (n + 1)) ≠ j.castSucc := by
        intro h; have := congrArg Fin.val h
        rw [Fin.val_castSucc, Fin.val_last] at this; omega
      simp [flipAt, hne, extend, Fin.val_last]
  | cast k ih =>
      by_cases hkj : k = j
      · subst hkj
        simp [flipAt, extend, Fin.val_castSucc]
      · have hne : (k.castSucc : Fin (n + 1)) ≠ j.castSucc := by
          intro h; exact hkj (Fin.castSucc_inj.mp h)
        simp [flipAt, hkj, hne, extend, Fin.val_castSucc]

/-! ## Parity -/

/-- XOR of all coordinates, by recursion on the last coordinate. -/
def parity : (n : Nat) → Assign n → Bool
  | 0, _ => false
  | n + 1, x => xor (parity n (init x)) (last x)

@[simp] theorem parity_extend {n : Nat} (x : Assign n) (b : Bool) :
    parity (n + 1) (extend x b) = xor (parity n x) b := by
  simp [parity]

theorem xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

theorem xor_not_left (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

/-- Flipping any coordinate flips the parity. -/
theorem parity_flip : ∀ (n : Nat) (x : Assign n) (j : Fin n),
    parity n (flipAt j x) = !(parity n x)
  | 0, _, j => j.elim0
  | n + 1, x, j => by
      induction j using Fin.reverseInduction with
      | last =>
          have h1 : init (flipAt (Fin.last n) x) = init x := by
            funext i
            have hne : (i.castSucc : Fin (n + 1)) ≠ Fin.last n := by
              intro h; have := congrArg Fin.val h
              rw [Fin.val_castSucc, Fin.val_last] at this; omega
            simp [init, flipAt, hne]
          have h2 : last (flipAt (Fin.last n) x) = !(last x) := by
            simp [last, flipAt]
          rw [parity, h1, h2, parity, xor_not_right]
      | cast j' ih =>
          have h1 : init (flipAt (j'.castSucc) x) = flipAt j' (init x) := by
            funext i
            by_cases hij : i = j'
            · subst hij; simp [init, flipAt]
            · have hne : (i.castSucc : Fin (n + 1)) ≠ j'.castSucc := by
                intro h; exact hij (Fin.castSucc_inj.mp h)
              simp [init, flipAt, hij, hne]
          have h2 : last (flipAt (j'.castSucc) x) = last x := by
            have hne : (Fin.last n : Fin (n + 1)) ≠ j'.castSucc := by
              intro h; have := congrArg Fin.val h
              rw [Fin.val_castSucc, Fin.val_last] at this; omega
            simp [last, flipAt, hne]
          rw [parity, h1, h2, parity]
          rw [parity_flip n (init x) j', xor_not_left]

/-! ## Independence: a variable that does not occur cannot matter -/

theorem eval_congr_off {n : Nat} (φ : Formula n) (i : Fin n) :
    ∀ {x y : Assign n}, (∀ k, k ≠ i → x k = y k) → φ.occurs i = false →
      φ.eval x = φ.eval y := by
  induction φ with
  | var j =>
      intro x y hxy h
      simp only [Formula.occurs] at h
      have hne : i ≠ j := of_decide_eq_false h
      exact hxy j (Ne.symm hne)
  | neg φ ih =>
      intro x y hxy h
      simp only [Formula.occurs] at h
      simp only [Formula.eval]
      rw [ih hxy h]
  | and φ ψ ihφ ihψ =>
      intro x y hxy h
      simp only [Formula.occurs, Bool.or_eq_false_iff] at h
      simp only [Formula.eval]
      rw [ihφ hxy h.1, ihψ hxy h.2]
  | or φ ψ ihφ ihψ =>
      intro x y hxy h
      simp only [Formula.occurs, Bool.or_eq_false_iff] at h
      simp only [Formula.eval]
      rw [ihφ hxy h.1, ihψ hxy h.2]

/-! ## Counting primitives

Everything is `Nat`-valued counting over the explicit universe `assigns n`. -/

/-- `Nat` indicator of a Boolean. -/
def ind : Bool → Nat := fun b => if b = true then 1 else 0

@[simp] theorem ind_true : ind true = 1 := rfl
@[simp] theorem ind_false : ind false = 0 := rfl

theorem ind_and (p q : Bool) : ind (p && q) = ind p * ind q := by
  cases p <;> cases q <;> rfl

theorem ind_or {p q : Bool} (h : (p && q) = false) : ind (p || q) = ind p + ind q := by
  cases p <;> cases q <;> simp_all [ind]

theorem countP_eq_zero {α : Type} {L : List α} {p : α → Bool}
    (h : ∀ x, x ∈ L → p x = false) : List.countP p L = 0 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      rw [List.countP_cons]
      have ha : p a = false := h a (by simp)
      have ih' : List.countP p as = 0 := ih (fun x hx => h x (by simp [hx]))
      rw [ha, ih']; rfl

theorem countP_congr {α : Type} {L : List α} {p q : α → Bool}
    (h : ∀ x, p x = q x) : List.countP p L = List.countP q L := by
  induction L with
  | nil => rfl
  | cons a as ih => rw [List.countP_cons, List.countP_cons, ih, h a]

theorem countP_mono {α : Type} {L : List α} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) :
    List.countP p L ≤ List.countP q L := by
  induction L with
  | nil => simp
  | cons a as ih =>
      rw [List.countP_cons, List.countP_cons]
      have ih' := ih
      have hidx : (if p a = true then 1 else 0) ≤ (if q a = true then 1 else 0) := by
        by_cases hp : p a = true
        · have hq : q a = true := h a hp; simp [hp, hq]
        · have hz : (if p a = true then 1 else 0) = 0 := by simp [hp]
          rw [hz]; omega
      omega

theorem countP_split {α : Type} {L : List α} {p p1 p2 : α → Bool}
    (hp : ∀ x, p x = (p1 x || p2 x)) (hd : ∀ x, (p1 x && p2 x) = false) :
    List.countP p L = List.countP p1 L + List.countP p2 L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons, ih, hp a]
      have hpt : (if (p1 a || p2 a) = true then 1 else 0)
          = (if p1 a = true then 1 else 0) + (if p2 a = true then 1 else 0) := by
        cases h1 : p1 a <;> cases h2 : p2 a <;> simp_all
      rw [hpt]; omega

theorem countP_true {α : Type} (L : List α) :
    List.countP (fun _ => true) L = L.length := by
  induction L with
  | nil => rfl
  | cons a as ih => rw [List.countP_cons, ih]; rfl

/-- If `f` is true at most at the single element `i` of a `Nodup` list, the
count collapses to the indicator of `f i`. -/
theorem countP_unique {α : Type} [DecidableEq α] {L : List α} {i : α} {f : α → Bool}
    (hnd : L.Nodup) (hi : i ∈ L) (h : ∀ x, x ∈ L → x ≠ i → f x = false) :
    List.countP f L = ind (f i) := by
  induction L with
  | nil => exact absurd hi (by simp)
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hna, hnd'⟩ := hnd
      rw [List.countP_cons]
      by_cases hai : a = i
      · subst hai
        have hzero : List.countP f as = 0 :=
          countP_eq_zero (fun x hx => h x (by simp [hx]) (fun hxi => hna (hxi ▸ hx)))
        rw [hzero]; cases f a <;> rfl
      · have hfa : f a = false := h a (by simp) hai
        have hi' : i ∈ as := by
          rcases List.mem_cons.mp hi with h' | h'
          · exact absurd h'.symm hai
          · exact h'
        have ih' := ih hnd' hi' (fun x hx hxne => h x (by simp [hx]) hxne)
        rw [hfa, ih']; rfl

/-- Cardinality of the set of assignments satisfying a Boolean predicate. -/
def card {n : Nat} (p : Assign n → Bool) : Nat := List.countP p (assigns n)

theorem card_mono {n : Nat} {p q : Assign n → Bool}
    (h : ∀ x, p x = true → q x = true) : card p ≤ card q :=
  countP_mono h

theorem card_split {n : Nat} {p p1 p2 : Assign n → Bool}
    (hp : ∀ x, p x = (p1 x || p2 x)) (hd : ∀ x, (p1 x && p2 x) = false) :
    card p = card p1 + card p2 := countP_split hp hd

/-! ## Permutation invariance of the assignment universe

Flipping a coordinate is a permutation of `assigns n`, so `countP` is invariant
under it. -/

theorem countP_map' {α β : Type} {L : List α} {f : α → β} {p : β → Bool} :
    List.countP p (L.map f) = List.countP (fun x => p (f x)) L := by
  rw [List.countP_map]; rfl

theorem countP_perm : ∀ (n : Nat) (j : Fin n) (q : Assign n → Bool),
    List.countP q (assigns n)
      = List.countP (fun x => q (flipAt j x)) (assigns n)
  | 0, j, _ => j.elim0
  | n + 1, j, q => by
      induction j using Fin.reverseInduction with
      | last =>
          rw [assigns, List.countP_append, List.countP_append,
              countP_map', countP_map', countP_map', countP_map']
          have e0 : (fun x => q (flipAt (Fin.last n) (extend x false)))
              = (fun x => q (extend x true)) := by
            funext x; rw [flipAt_last_false]
          have e1 : (fun x => q (flipAt (Fin.last n) (extend x true)))
              = (fun x => q (extend x false)) := by
            funext x; rw [flipAt_last_true]
          rw [e0, e1]; omega
      | cast j' ih =>
          rw [assigns, List.countP_append, List.countP_append,
              countP_map', countP_map', countP_map', countP_map']
          have e0 : (fun x => q (flipAt (j'.castSucc) (extend x false)))
              = (fun x => q (extend (flipAt j' x) false)) := by
            funext x; rw [flipAt_castSucc_extend]
          have e1 : (fun x => q (flipAt (j'.castSucc) (extend x true)))
              = (fun x => q (extend (flipAt j' x) true)) := by
            funext x; rw [flipAt_castSucc_extend]
          rw [e0, e1]
          have h1 : List.countP (fun y => q (extend y false)) (assigns n)
              = List.countP (fun x => q (extend (flipAt j' x) false)) (assigns n) :=
            countP_perm n j' (fun y => q (extend y false))
          have h2 : List.countP (fun y => q (extend y true)) (assigns n)
              = List.countP (fun x => q (extend (flipAt j' x) true)) (assigns n) :=
            countP_perm n j' (fun y => q (extend y true))
          rw [h1, h2]

/-! ## Sizes of the parity fibres -/

theorem assigns_length : ∀ n : Nat, (assigns n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      rw [assigns, List.length_append, List.length_map, List.length_map,
          assigns_length n]
      have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.two_mul]
      rw [hp]

theorem bool_eq_false_of_ne_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

theorem bool_eq_true_of_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

/-- Splitting the parity count on the last coordinate. -/
theorem card_parT_succ (n : Nat) :
    card (fun x : Assign (n + 1) => parity (n + 1) x)
      = card (fun x : Assign n => parity n x)
        + card (fun x : Assign n => !(parity n x)) := by
  simp only [card, assigns, List.countP_append, countP_map', parity_extend,
    Bool.xor_false, Bool.xor_true]

theorem card_parF_succ (n : Nat) :
    card (fun x : Assign (n + 1) => !(parity (n + 1) x))
      = card (fun x : Assign n => !(parity n x))
        + card (fun x : Assign n => parity n x) := by
  simp only [card, assigns, List.countP_append, countP_map', parity_extend,
    Bool.xor_false, Bool.xor_true, Bool.not_not]

/-- The two parity fibres together exhaust the cube. -/
theorem card_parT_add_parF (n : Nat) :
    card (fun x : Assign n => parity n x) + card (fun x : Assign n => !(parity n x))
      = (assigns n).length := by
  have h := card_split (p := fun _ : Assign n => true)
      (p1 := fun x => parity n x) (p2 := fun x => !(parity n x))
      (fun x => by cases parity n x <;> rfl)
      (fun x => by cases parity n x <;> rfl)
  rw [← h]
  simp only [card, countP_true]

/-- `2^n` assignments have odd parity. -/
theorem card_parT_pow (n : Nat) :
    card (fun x : Assign (n + 1) => parity (n + 1) x) = 2 ^ n := by
  rw [card_parT_succ, card_parT_add_parF, assigns_length]

/-- `2^n` assignments have even parity. -/
theorem card_parF_pow (n : Nat) :
    card (fun x : Assign (n + 1) => !(parity (n + 1) x)) = 2 ^ n := by
  rw [card_parF_succ, Nat.add_comm, card_parT_add_parF, assigns_length]

/-! ## Edges between two sets of assignments -/

/-- Number of edges leaving `a` into `B`: how many one-coordinate flips of `a`
land in `B`. -/
def inner {n : Nat} (B : Assign n → Bool) (a : Assign n) : Nat :=
  List.countP (fun j => B (flipAt j a)) (List.finRange n)

/-- Accumulated edge count of the pair `(A,B)` over a list of assignments. -/
def edgesAux (n : Nat) : List (Assign n) → (Assign n → Bool) → (Assign n → Bool) → Nat
  | [], _, _ => 0
  | a :: as, A, B => ind (A a) * inner B a + edgesAux n as A B

/-- Khrapchenko's edge count between `A` and `B`: the number of ordered pairs
`(a,b) ∈ A × B` at Hamming distance exactly one.  Concretely this is
`∑_{a∈A} ∑_{j} [flipAt j a ∈ B]`; the map `(a,j) ↦ (a, flipAt j a)` is a
bijection onto the distance-one pairs, since a distance-one pair `(a,b)` has the
unique differing coordinate `j`. -/
def edges {n : Nat} (A B : Assign n → Bool) : Nat := edgesAux n (assigns n) A B

theorem inner_split {n : Nat} {B B1 B2 : Assign n → Bool}
    (hB : ∀ b, B b = (B1 b || B2 b)) (hd : ∀ b, (B1 b && B2 b) = false)
    (a : Assign n) :
    inner B a = inner B1 a + inner B2 a := by
  simp only [inner]
  exact countP_split (fun j => hB (flipAt j a)) (fun j => hd (flipAt j a))

/-- Additivity of the edge count in the left set. -/
theorem edgesAux_add_A (n : Nat) (L : List (Assign n)) (A A1 A2 B : Assign n → Bool)
    (hA : ∀ a, A a = (A1 a || A2 a)) (hd : ∀ a, (A1 a && A2 a) = false) :
    edgesAux n L A B = edgesAux n L A1 B + edgesAux n L A2 B := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      show ind (A a) * inner B a + edgesAux n as A B
        = (ind (A1 a) * inner B a + edgesAux n as A1 B)
          + (ind (A2 a) * inner B a + edgesAux n as A2 B)
      rw [ih, hA a, ind_or (hd a), Nat.add_mul]
      omega

/-- Additivity of the edge count in the right set. -/
theorem edgesAux_add_B (n : Nat) (L : List (Assign n)) (A B B1 B2 : Assign n → Bool)
    (hB : ∀ b, B b = (B1 b || B2 b)) (hd : ∀ b, (B1 b && B2 b) = false) :
    edgesAux n L A B = edgesAux n L A B1 + edgesAux n L A B2 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      show ind (A a) * inner B a + edgesAux n as A B
        = (ind (A a) * inner B1 a + edgesAux n as A B1)
          + (ind (A a) * inner B2 a + edgesAux n as A B2)
      rw [ih, inner_split hB hd a, Nat.mul_add]
      omega

theorem edges_add_A {n : Nat} {A A1 A2 B : Assign n → Bool}
    (hA : ∀ a, A a = (A1 a || A2 a)) (hd : ∀ a, (A1 a && A2 a) = false) :
    edges A B = edges A1 B + edges A2 B :=
  edgesAux_add_A n (assigns n) A A1 A2 B hA hd

theorem edges_add_B {n : Nat} {A B B1 B2 : Assign n → Bool}
    (hB : ∀ b, B b = (B1 b || B2 b)) (hd : ∀ b, (B1 b && B2 b) = false) :
    edges A B = edges A B1 + edges A B2 :=
  edgesAux_add_B n (assigns n) A B B1 B2 hB hd

/-- If every term `ind (A a) * inner B a` equals `c * ind (A a)`, the edge count
scales the cardinality of `A` by `c`. -/
theorem edgesAux_scale (n : Nat) (L : List (Assign n)) (A B : Assign n → Bool) (c : Nat)
    (h : ∀ a, ind (A a) * inner B a = c * ind (A a)) :
    edgesAux n L A B = c * List.countP A L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      show ind (A a) * inner B a + edgesAux n as A B
        = c * List.countP A (a :: as)
      rw [ih, h a, List.countP_cons, Nat.mul_add]
      simp only [ind]
      omega

/-- If every term equals the indicator of `q`, the accumulated edge count is the
cardinality of `q`. -/
theorem edgesAux_eq_countP (n : Nat) (L : List (Assign n)) (A B q : Assign n → Bool)
    (h : ∀ a, a ∈ L → ind (A a) * inner B a = ind (q a)) :
    edgesAux n L A B = List.countP q L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      show ind (A a) * inner B a + edgesAux n as A B = List.countP q (a :: as)
      rw [ih (fun x hx => h x (by simp [hx])), h a (by simp), List.countP_cons]
      simp only [ind]
      omega

theorem ne_not_self (v : Bool) : v ≠ !v := by
  cases v <;> simp

/-- On sets separated at coordinate `i` (one side agrees with `v`, the other with
`!v`), the degree of `a` collapses to a single indicator. -/
theorem inner_sep {n : Nat} {B : Assign n → Bool} {i : Fin n} {a : Assign n} {v : Bool}
    (hai : a i = v) (hB : ∀ b, B b = true → b i = !v) :
    inner B a = ind (B (flipAt i a)) := by
  simp only [inner]
  apply countP_unique (List.nodup_finRange n) (List.mem_finRange i)
  intro j _ hji
  have hflip : (flipAt j a) i = v := by
    rw [flipAt_of_ne a (Ne.symm hji)]; exact hai
  by_cases hb : B (flipAt j a) = true
  · have hff := hB _ hb
    rw [hflip] at hff
    exact absurd hff (ne_not_self v)
  · exact bool_eq_false_of_ne_true hb

/-- On separated sets, one edge term equals the indicator of the pairing. -/
theorem term_sep {n : Nat} {A B : Assign n → Bool} {i : Fin n} {v : Bool}
    (hA : ∀ a, A a = true → a i = v) (hB : ∀ b, B b = true → b i = !v)
    (a : Assign n) :
    ind (A a) * inner B a = ind (A a && B (flipAt i a)) := by
  by_cases ha : A a = true
  · have hai : a i = v := hA a ha
    have hinner : inner B a = ind (B (flipAt i a)) := inner_sep hai hB
    rw [hinner, ha]; simp
  · have haf : A a = false := bool_eq_false_of_ne_true ha
    rw [haf]; simp

/-- The edge count over a set separated at coordinate `i` is the cardinality of
the matched pairs. -/
theorem edges_eq_pairs {n : Nat} {A B : Assign n → Bool} {i : Fin n} {v : Bool}
    (hA : ∀ a, A a = true → a i = v) (hB : ∀ b, B b = true → b i = !v) :
    edges A B = card (fun a => A a && B (flipAt i a)) := by
  show edgesAux n (assigns n) A B
    = List.countP (fun a => A a && B (flipAt i a)) (assigns n)
  exact edgesAux_eq_countP n (assigns n) A B _ (fun a _ => term_sep hA hB a)

/-- On separated sets the edge count is at most `|A|`. -/
theorem edges_le_cardA_of_sep {n : Nat} {A B : Assign n → Bool} {i : Fin n} {v : Bool}
    (hA : ∀ a, A a = true → a i = v) (hB : ∀ b, B b = true → b i = !v) :
    edges A B ≤ card A := by
  rw [edges_eq_pairs hA hB]
  exact card_mono (fun a hq => by rw [Bool.and_eq_true] at hq; exact hq.1)

/-- On separated sets the edge count is at most `|B|`. -/
theorem edges_le_cardB_of_sep {n : Nat} {A B : Assign n → Bool} {i : Fin n} {v : Bool}
    (hA : ∀ a, A a = true → a i = v) (hB : ∀ b, B b = true → b i = !v) :
    edges A B ≤ card B := by
  rw [edges_eq_pairs hA hB]
  show List.countP (fun a => A a && B (flipAt i a)) (assigns n)
    ≤ List.countP B (assigns n)
  rw [countP_perm n i (fun a => A a && B (flipAt i a))]
  rw [show List.countP (fun x => A (flipAt i x) && B (flipAt i (flipAt i x))) (assigns n)
        = List.countP (fun x => A (flipAt i x) && B x) (assigns n) from
      countP_congr (fun x => by rw [flipAt_involutive i x])]
  exact countP_mono (fun x hx => by rw [Bool.and_eq_true] at hx; exact hx.2)

/-! ## The edge count of parity -/

theorem inner_parF_of_true {n : Nat} (a : Assign (n + 1))
    (ha : parity (n + 1) a = true) :
    inner (fun x : Assign (n + 1) => !(parity (n + 1) x)) a = n + 1 := by
  simp only [inner]
  have hfun : (fun j => !(parity (n + 1) (flipAt j a))) = (fun _ => true) := by
    funext j
    rw [parity_flip (n + 1) a j, ha]
    rfl
  rw [hfun, countP_true, List.length_finRange]

/-- Each odd-parity assignment has exactly `n+1` neighbours, all even. -/
theorem edges_parity (n : Nat) :
    edges (fun x : Assign (n + 1) => parity (n + 1) x)
          (fun x : Assign (n + 1) => !(parity (n + 1) x))
      = (n + 1) * card (fun x : Assign (n + 1) => parity (n + 1) x) := by
  unfold edges
  rw [edgesAux_scale (n + 1) (assigns (n + 1))
        (fun x => parity (n + 1) x) (fun x => !(parity (n + 1) x)) (n + 1)]
  · simp only [card]
  · intro a
    by_cases ha : parity (n + 1) a = true
    · rw [inner_parF_of_true a ha]; simp [ha]
    · have haf : parity (n + 1) a = false := bool_eq_false_of_ne_true ha
      simp [haf]

/-! ## The arithmetic core of Khrapchenko's induction

`khrap_arith` is the Cauchy–Schwarz step: from `u² ≤ L1 P m1` and `v² ≤ L2 P m2`
conclude `(u+v)² ≤ (L1+L2) P (m1+m2)`. -/

theorem amgm (X Y : Nat) : 2 * (X * Y) ≤ X * X + Y * Y := by
  rcases Nat.le_total X Y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d X]; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d Y]; omega

theorem sq_add (X Y : Nat) :
    (X + Y) * (X + Y) = X * X + (X * Y + (X * Y + Y * Y)) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm Y X]; omega

theorem fourXY (X Y : Nat) : 4 * (X * Y) ≤ (X + Y) * (X + Y) := by
  have h := amgm X Y; rw [sq_add]; omega

theorem mul3_swap (a b c : Nat) : a * b * c = a * c * b := by
  rw [Nat.mul_assoc, Nat.mul_comm b c, ← Nat.mul_assoc]

theorem khrap_arith (P L1 L2 m1 m2 u v : Nat)
    (hu : u * u ≤ L1 * P * m1) (hv : v * v ≤ L2 * P * m2) :
    (u + v) * (u + v) ≤ (L1 + L2) * P * (m1 + m2) := by
  have huv : (u * v) * (u * v) ≤ (L1 * P * m2) * (L2 * P * m1) := by
    have h1 : (u * u) * (v * v) ≤ (L1 * P * m1) * (L2 * P * m2) := Nat.mul_le_mul hu hv
    have e1 : (u * v) * (u * v) = (u * u) * (v * v) := by ac_rfl
    have e2 : (L1 * P * m1) * (L2 * P * m2) = (L1 * P * m2) * (L2 * P * m1) := by ac_rfl
    calc (u * v) * (u * v) = (u * u) * (v * v) := e1
      _ ≤ (L1 * P * m1) * (L2 * P * m2) := h1
      _ = (L1 * P * m2) * (L2 * P * m1) := e2
  have hsq : (2 * (u * v)) * (2 * (u * v))
      ≤ (L1 * P * m2 + L2 * P * m1) * (L1 * P * m2 + L2 * P * m1) := by
    rw [show (2 * (u * v)) * (2 * (u * v)) = 4 * ((u * v) * (u * v)) from by ac_rfl]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 huv) (fourXY _ _)
  have h2uv : 2 * (u * v) ≤ L1 * P * m2 + L2 * P * m1 :=
    Nat.mul_self_le_mul_self_iff.mp hsq
  have hexp : (u + v) * (u + v) = u*u + (u*v + (u*v + v*v)) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm v u]; omega
  have hsum : L1 * P * m1 + (L1 * P * m2 + L2 * P * m1) + L2 * P * m2
      = (L1 + L2) * P * (m1 + m2) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]; ac_rfl
  rw [hexp, ← hsum]
  have h2uv' : u*v + u*v ≤ L1 * P * m2 + L2 * P * m1 := by
    rw [← Nat.two_mul]; exact h2uv
  omega

/-! ## Khrapchenko's combinatorial bound

`khrap_pos` and `khrap_neg` are proved by mutual structural induction on the
formula.  The pair of orientations is what lets the negation case descend
without having to swap the two sets (edge counts are not proved symmetric here);
instead the polarity is flipped at each negation. -/

mutual
theorem khrap_pos (n : Nat) (φ : Formula n) (A B : Assign n → Bool)
    (hA : ∀ x, A x = true → φ.eval x = true)
    (hB : ∀ x, B x = true → φ.eval x = false) :
    edges A B * edges A B ≤ φ.leaves * card A * card B := by
  cases φ with
  | var i =>
      have h1 : edges A B ≤ card A := edges_le_cardA_of_sep (v := true) hA hB
      have h2 : edges A B ≤ card B := edges_le_cardB_of_sep (v := true) hA hB
      have := Nat.mul_le_mul h1 h2
      simpa [Formula.leaves] using this
  | neg ψ =>
      have hA' : ∀ x, A x = true → ψ.eval x = false := fun x hx => by
        have := hA x hx; simp only [Formula.eval] at this
        cases h : ψ.eval x <;> simp_all
      have hB' : ∀ x, B x = true → ψ.eval x = true := fun x hx => by
        have := hB x hx; simp only [Formula.eval] at this
        cases h : ψ.eval x <;> simp_all
      have := khrap_neg n ψ A B hA' hB'
      simpa [Formula.leaves] using this
  | and φ1 φ2 =>
      let B1 : Assign n → Bool := fun x => B x && !(φ1.eval x)
      let B2 : Assign n → Bool := fun x => B x && φ1.eval x && !(φ2.eval x)
      have hA1 : ∀ x, A x = true → φ1.eval x = true := fun x hx => by
        have := hA x hx; simp only [Formula.eval] at this
        rw [Bool.and_eq_true] at this; exact this.1
      have hA2 : ∀ x, A x = true → φ2.eval x = true := fun x hx => by
        have := hA x hx; simp only [Formula.eval] at this
        rw [Bool.and_eq_true] at this; exact this.2
      have hB1 : ∀ x, B1 x = true → φ1.eval x = false := fun x hx => by
        simp only [B1, Bool.and_eq_true] at hx
        cases h : φ1.eval x <;> simp_all
      have hB2 : ∀ x, B2 x = true → φ2.eval x = false := fun x hx => by
        simp only [B2, Bool.and_eq_true] at hx
        cases h : φ2.eval x <;> simp_all
      have hsplit : ∀ x, B x = (B1 x || B2 x) := fun x => by
        by_cases hbx : B x = true
        · have he := hB x hbx; simp only [Formula.eval] at he
          rw [Bool.and_eq_false_iff] at he
          simp only [B1, B2]
          rw [hbx]
          cases h1 : φ1.eval x <;> cases h2 : φ2.eval x <;> simp_all
        · have hbf : B x = false := bool_eq_false_of_ne_true hbx
          simp [B1, B2, hbf]
      have hdisj : ∀ x, (B1 x && B2 x) = false := fun x => by
        simp only [B1, B2]
        cases B x <;> cases φ1.eval x <;> cases φ2.eval x <;> rfl
      rw [edges_add_B (A := A) (B := B) (B1 := B1) (B2 := B2) hsplit hdisj,
          card_split (p := B) (p1 := B1) (p2 := B2) hsplit hdisj]
      exact khrap_arith (card A) φ1.leaves φ2.leaves (card B1) (card B2)
        (edges A B1) (edges A B2)
        (khrap_pos n φ1 A B1 hA1 hB1) (khrap_pos n φ2 A B2 hA2 hB2)
  | or φ1 φ2 =>
      let A1 : Assign n → Bool := fun x => A x && φ1.eval x
      let A2 : Assign n → Bool := fun x => A x && !(φ1.eval x) && φ2.eval x
      have hA1 : ∀ x, A1 x = true → φ1.eval x = true := fun x hx => by
        simp only [A1, Bool.and_eq_true] at hx; exact hx.2
      have hA2 : ∀ x, A2 x = true → φ2.eval x = true := fun x hx => by
        simp only [A2, Bool.and_eq_true] at hx; exact hx.2
      have hB1 : ∀ x, B x = true → φ1.eval x = false := fun x hx => by
        have he := hB x hx; simp only [Formula.eval] at he
        rw [Bool.or_eq_false_iff] at he; exact he.1
      have hB2 : ∀ x, B x = true → φ2.eval x = false := fun x hx => by
        have he := hB x hx; simp only [Formula.eval] at he
        rw [Bool.or_eq_false_iff] at he; exact he.2
      have hsplit : ∀ x, A x = (A1 x || A2 x) := fun x => by
        by_cases hax : A x = true
        · have he := hA x hax; simp only [Formula.eval] at he
          rw [Bool.or_eq_true] at he
          simp only [A1, A2]
          rw [hax]
          cases h1 : φ1.eval x <;> cases h2 : φ2.eval x <;> simp_all
        · have haf : A x = false := bool_eq_false_of_ne_true hax
          simp [A1, A2, haf]
      have hdisj : ∀ x, (A1 x && A2 x) = false := fun x => by
        simp only [A1, A2]
        cases A x <;> cases φ1.eval x <;> cases φ2.eval x <;> rfl
      rw [edges_add_A (A := A) (A1 := A1) (A2 := A2) (B := B) hsplit hdisj,
          card_split (p := A) (p1 := A1) (p2 := A2) hsplit hdisj]
      have hu : (edges A1 B) * (edges A1 B) ≤ φ1.leaves * card B * card A1 := by
        rw [mul3_swap φ1.leaves (card B) (card A1)]; exact khrap_pos n φ1 A1 B hA1 hB1
      have hv : (edges A2 B) * (edges A2 B) ≤ φ2.leaves * card B * card A2 := by
        rw [mul3_swap φ2.leaves (card B) (card A2)]; exact khrap_pos n φ2 A2 B hA2 hB2
      have hres := khrap_arith (card B) φ1.leaves φ2.leaves (card A1) (card A2)
        (edges A1 B) (edges A2 B) hu hv
      rw [mul3_swap (φ1.leaves + φ2.leaves) (card B) (card A1 + card A2)] at hres
      exact hres
/-- **Khrapchenko, negative orientation.**  For a formula `φ` and sets
`A ⊆ φ⁻¹(0)`, `B ⊆ φ⁻¹(1)`, the squared edge count is at most `leaves φ · |A| · |B|`. -/
theorem khrap_neg (n : Nat) (φ : Formula n) (A B : Assign n → Bool)
    (hA : ∀ x, A x = true → φ.eval x = false)
    (hB : ∀ x, B x = true → φ.eval x = true) :
    edges A B * edges A B ≤ φ.leaves * card A * card B := by
  cases φ with
  | var i =>
      have h1 : edges A B ≤ card A := edges_le_cardA_of_sep (v := false) hA hB
      have h2 : edges A B ≤ card B := edges_le_cardB_of_sep (v := false) hA hB
      have := Nat.mul_le_mul h1 h2
      simpa [Formula.leaves] using this
  | neg ψ =>
      have hA' : ∀ x, A x = true → ψ.eval x = true := fun x hx => by
        have := hA x hx; simp only [Formula.eval] at this
        cases h : ψ.eval x <;> simp_all
      have hB' : ∀ x, B x = true → ψ.eval x = false := fun x hx => by
        have := hB x hx; simp only [Formula.eval] at this
        cases h : ψ.eval x <;> simp_all
      have := khrap_pos n ψ A B hA' hB'
      simpa [Formula.leaves] using this
  | and φ1 φ2 =>
      let A1 : Assign n → Bool := fun x => A x && φ1.eval x
      let A2 : Assign n → Bool := fun x => A x && !(φ1.eval x)
      have hA1 : ∀ x, A1 x = true → φ2.eval x = false := fun x hx => by
        simp only [A1, Bool.and_eq_true] at hx
        have he := hA x hx.1; simp only [Formula.eval] at he
        rw [Bool.and_eq_false_iff] at he
        rcases he with h | h
        · cases hφ : φ1.eval x <;> simp_all
        · exact h
      have hA2 : ∀ x, A2 x = true → φ1.eval x = false := fun x hx => by
        simp only [A2, Bool.and_eq_true] at hx
        cases hφ : φ1.eval x <;> simp_all
      have hB1 : ∀ x, B x = true → φ1.eval x = true := fun x hx => by
        have he := hB x hx; simp only [Formula.eval] at he
        rw [Bool.and_eq_true] at he; exact he.1
      have hB2 : ∀ x, B x = true → φ2.eval x = true := fun x hx => by
        have he := hB x hx; simp only [Formula.eval] at he
        rw [Bool.and_eq_true] at he; exact he.2
      have hsplit : ∀ x, A x = (A1 x || A2 x) := fun x => by
        by_cases hax : A x = true
        · have he := hA x hax; simp only [Formula.eval] at he
          rw [Bool.and_eq_false_iff] at he
          simp only [A1, A2]
          rw [hax]
          cases h1 : φ1.eval x <;> cases h2 : φ2.eval x <;> simp_all
        · have haf : A x = false := bool_eq_false_of_ne_true hax
          simp [A1, A2, haf]
      have hdisj : ∀ x, (A1 x && A2 x) = false := fun x => by
        simp only [A1, A2]
        cases A x <;> cases φ1.eval x <;> rfl
      rw [edges_add_A (A := A) (A1 := A1) (A2 := A2) (B := B) hsplit hdisj,
          card_split (p := A) (p1 := A1) (p2 := A2) hsplit hdisj]
      have IH1 := khrap_neg n φ2 A1 B hA1 hB2
      have IH2 := khrap_neg n φ1 A2 B hA2 hB1
      have hu : (edges A1 B) * (edges A1 B) ≤ φ2.leaves * card B * card A1 := by
        rw [mul3_swap φ2.leaves (card B) (card A1)]; exact IH1
      have hv : (edges A2 B) * (edges A2 B) ≤ φ1.leaves * card B * card A2 := by
        rw [mul3_swap φ1.leaves (card B) (card A2)]; exact IH2
      have hres := khrap_arith (card B) φ2.leaves φ1.leaves (card A1) (card A2)
        (edges A1 B) (edges A2 B) hu hv
      rw [Nat.add_comm φ2.leaves φ1.leaves,
          mul3_swap (φ1.leaves + φ2.leaves) (card B) (card A1 + card A2)] at hres
      exact hres
  | or φ1 φ2 =>
      let B1 : Assign n → Bool := fun x => B x && φ1.eval x
      let B2 : Assign n → Bool := fun x => B x && !(φ1.eval x) && φ2.eval x
      have hB1 : ∀ x, B1 x = true → φ1.eval x = true := fun x hx => by
        simp only [B1, Bool.and_eq_true] at hx; exact hx.2
      have hB2 : ∀ x, B2 x = true → φ2.eval x = true := fun x hx => by
        simp only [B2, Bool.and_eq_true] at hx; exact hx.2
      have hA1 : ∀ x, A x = true → φ1.eval x = false := fun x hx => by
        have he := hA x hx; simp only [Formula.eval] at he
        rw [Bool.or_eq_false_iff] at he; exact he.1
      have hA2 : ∀ x, A x = true → φ2.eval x = false := fun x hx => by
        have he := hA x hx; simp only [Formula.eval] at he
        rw [Bool.or_eq_false_iff] at he; exact he.2
      have hsplit : ∀ x, B x = (B1 x || B2 x) := fun x => by
        by_cases hbx : B x = true
        · have he := hB x hbx; simp only [Formula.eval] at he
          rw [Bool.or_eq_true] at he
          simp only [B1, B2]
          rw [hbx]
          cases h1 : φ1.eval x <;> cases h2 : φ2.eval x <;> simp_all
        · have hbf : B x = false := bool_eq_false_of_ne_true hbx
          simp [B1, B2, hbf]
      have hdisj : ∀ x, (B1 x && B2 x) = false := fun x => by
        simp only [B1, B2]
        cases B x <;> cases φ1.eval x <;> cases φ2.eval x <;> rfl
      rw [edges_add_B (A := A) (B := B) (B1 := B1) (B2 := B2) hsplit hdisj,
          card_split (p := B) (p1 := B1) (p2 := B2) hsplit hdisj]
      exact khrap_arith (card A) φ1.leaves φ2.leaves (card B1) (card B2)
        (edges A B1) (edges A B2)
        (khrap_neg n φ1 A B1 hA1 hB1) (khrap_neg n φ2 A B2 hA2 hB2)
end

/-! ## The trivial linear bound: every variable must occur -/

theorem countP_or_le {α : Type} (p q : α → Bool) (L : List α) :
    List.countP (fun x => p x || q x) L ≤ List.countP p L + List.countP q L := by
  induction L with
  | nil => simp
  | cons a as ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      have hind : (if (p a || q a) = true then 1 else 0)
          ≤ (if p a = true then 1 else 0) + (if q a = true then 1 else 0) := by
        cases p a <;> cases q a <;> simp
      omega

/-- The number of distinct variables occurring in `φ` is at most its leaf count. -/
theorem occurs_count_le_leaves {n : Nat} (φ : Formula n) :
    (List.finRange n).countP (fun i => φ.occurs i) ≤ φ.leaves := by
  induction φ with
  | var j =>
      simp only [Formula.occurs, Formula.leaves]
      rw [show List.countP (fun i => decide (i = j)) (List.finRange n)
            = ind (decide (j = j)) from
          countP_unique (List.nodup_finRange n) (List.mem_finRange j)
            (fun x _ hx => by rw [decide_eq_false_iff_not]; exact hx)]
      simp
  | neg ψ ih =>
      simp only [Formula.occurs, Formula.leaves]
      exact ih
  | and φ ψ ihφ ihψ =>
      simp only [Formula.occurs, Formula.leaves]
      calc List.countP (fun i => φ.occurs i || ψ.occurs i) (List.finRange n)
          ≤ List.countP (fun i => φ.occurs i) (List.finRange n)
              + List.countP (fun i => ψ.occurs i) (List.finRange n) := countP_or_le _ _ _
        _ ≤ φ.leaves + ψ.leaves := by omega
  | or φ ψ ihφ ihψ =>
      simp only [Formula.occurs, Formula.leaves]
      calc List.countP (fun i => φ.occurs i || ψ.occurs i) (List.finRange n)
          ≤ List.countP (fun i => φ.occurs i) (List.finRange n)
              + List.countP (fun i => ψ.occurs i) (List.finRange n) := countP_or_le _ _ _
        _ ≤ φ.leaves + ψ.leaves := by omega

/-- A formula computing parity depends on every variable. -/
theorem occurs_all {n : Nat} (φ : Formula n) (hcomp : ∀ x, φ.eval x = parity n x) :
    ∀ i, φ.occurs i = true := by
  intro i
  by_cases hocc : φ.occurs i = true
  · exact hocc
  · exfalso
    have hoccf : φ.occurs i = false := bool_eq_false_of_ne_true hocc
    have hxy : ∀ k, k ≠ i →
        (fun _ : Fin n => false) k = (flipAt i (fun _ : Fin n => false)) k :=
      fun k hk => by rw [flipAt_of_ne (fun _ : Fin n => false) hk]
    have heq := eval_congr_off φ i hxy hoccf
    rw [hcomp, hcomp, parity_flip n (fun _ : Fin n => false) i] at heq
    exact absurd heq (ne_not_self (parity n (fun _ : Fin n => false)))

/-- **Linear lower bound.**  A formula computing `n`-bit parity has at least `n`
leaves, since each of the `n` variables must occur. -/
theorem leaves_ge_n {n : Nat} (φ : Formula n) (hcomp : ∀ x, φ.eval x = parity n x) :
    n ≤ φ.leaves := by
  have hall := occurs_all φ hcomp
  have hcnt : (List.finRange n).countP (fun i => φ.occurs i) = n := by
    rw [show (fun i => φ.occurs i) = (fun _ => true) from funext hall]
    rw [countP_true, List.length_finRange]
  calc n = (List.finRange n).countP (fun i => φ.occurs i) := hcnt.symm
    _ ≤ φ.leaves := occurs_count_le_leaves φ

/-! ## Khrapchenko's quadratic lower bound for parity -/

/-- **The `n+1` variable case.**  Any formula computing parity on `n+1` variables
has at least `(n+1)²` leaves. -/
theorem parity_lower_bound_succ (m : Nat) (φ : Formula (m + 1))
    (hcomp : ∀ x, φ.eval x = parity (m + 1) x) :
    (m + 1) * (m + 1) ≤ φ.leaves := by
  have hA : ∀ x, parity (m + 1) x = true → φ.eval x = true := fun x hx => by
    rw [hcomp x]; exact hx
  have hB : ∀ x, !(parity (m + 1) x) = true → φ.eval x = false := fun x hx => by
    rw [hcomp x]
    cases h : parity (m + 1) x <;> simp_all
  have hk := khrap_pos (m + 1) φ (fun x => parity (m + 1) x)
    (fun x => !(parity (m + 1) x)) hA hB
  rw [edges_parity m, card_parT_pow m, card_parF_pow m] at hk
  have hpos : 0 < 2 ^ m * 2 ^ m := Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos m)
  have hk' : ((m + 1) * (m + 1)) * (2 ^ m * 2 ^ m) ≤ φ.leaves * (2 ^ m * 2 ^ m) := by
    calc ((m + 1) * (m + 1)) * (2 ^ m * 2 ^ m)
        = ((m + 1) * 2 ^ m) * ((m + 1) * 2 ^ m) := by ac_rfl
      _ ≤ φ.leaves * 2 ^ m * 2 ^ m := hk
      _ = φ.leaves * (2 ^ m * 2 ^ m) := by rw [Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hk' hpos

/-- **Khrapchenko's theorem.**  Any fanout-free De Morgan formula computing
`n`-bit parity has at least `n²` leaves. -/
theorem parity_lower_bound : ∀ (n : Nat) (φ : Formula n),
    (∀ x, φ.eval x = parity n x) → n * n ≤ φ.leaves
  | 0, _, _ => Nat.zero_le _
  | m + 1, φ, hcomp => parity_lower_bound_succ m φ hcomp

end Khrapchenko
end PVNP
