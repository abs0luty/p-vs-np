/-
An explicit family of De Morgan formulas computing parity, matching Khrapchenko's
quadratic lower bound at powers of two.

`Khrapchenko.lean` proves that every fanout-free De Morgan formula computing
`n`-bit parity has at least `n^2` leaves.  This file supplies the matching upper
bound:

* `parityFormula n h` is a formula over `n > 0` variables computing `n`-bit
  parity.  It is built by splitting `n = a + b` with `a = ⌈n/2⌉ = (n+1)/2` and
  `b = ⌊n/2⌋ = n/2`, computing parity on each half recursively, and combining the
  two halves with `(p ∧ ¬q) ∨ (¬p ∧ q)`.  (For `n = 1` it is the literal `x₀`.)
* `eval_parityFormula` : the construction really computes parity.
* `leaves_parityFormula_succ_succ` : the leaf recurrence
  `L(n+2) = 2 * (L(a) + L(b))` for the split above.  The factor `2` is because
  the two recursive subformulas are each used twice (once plain, once negated),
  and the two negations cost no leaves.
* `leaves_parityFormula_pow` : `L(2^k) = (2^k)^2`, so the construction is optimal
  at powers of two.
* `leaves_parityFormula_closed` : for `n = 2^ℓ + k` with `k ≤ 2^ℓ`,
  `L(n) = 2^ℓ * (2^ℓ + 3k)` (the Yablonskii form).
* `leaves_parityFormula_le` : the resulting `L(n) ≤ (9/8) n^2` bound, stated in
  the exact integer form `8 * L(n) ≤ 9 * n * n`.
* `parity_exact_min_pow` : at `n = 2^k`, `(2^k)^2` leaves is the exact minimum.

No `sorry`, no `axiom`, no `native_decide`, no Mathlib.
-/
import PVNP.Khrapchenko

namespace PVNP
namespace Khrapchenko

/-! ## Reindexing formulas -/

namespace Formula

variable {m n : Nat}

/-- Reindex the variables of a formula along `f : Fin m → Fin n`. -/
def map (f : Fin m → Fin n) : Formula m → Formula n
  | var i => var (f i)
  | neg φ => neg (map f φ)
  | and φ ψ => and (map f φ) (map f ψ)
  | or φ ψ => or (map f φ) (map f ψ)

/-- Reindexing does not change the leaf count. -/
@[simp] theorem leaves_map (f : Fin m → Fin n) (φ : Formula m) :
    (map f φ).leaves = φ.leaves := by
  induction φ with
  | var i => rfl
  | neg φ ih => exact ih
  | and φ ψ ihφ ihψ => simp [map, leaves, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [map, leaves, ihφ, ihψ]

/-- Reindexing composes the assignment with the index map. -/
@[simp] theorem eval_map (f : Fin m → Fin n) (φ : Formula m) (x : Assign n) :
    (map f φ).eval x = φ.eval (fun i => x (f i)) := by
  induction φ with
  | var i => rfl
  | neg φ ih => simp [map, eval, ih]
  | and φ ψ ihφ ihψ => simp [map, eval, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [map, eval, ihφ, ihψ]

end Formula

/-! ## Splitting an assignment -/

/-- The first `a` coordinates of an assignment of `a + b` variables. -/
def pre {a b : Nat} (x : Assign (a + b)) : Assign a :=
  fun i => x ⟨i.val, by omega⟩

/-- The last `b` coordinates of an assignment of `a + b` variables. -/
def suf {a b : Nat} (x : Assign (a + b)) : Assign b :=
  fun i => x ⟨a + i.val, by omega⟩

/-- The embedding of the first `a` coordinates into `n = a + b` coordinates. -/
def embA {n a b : Nat} (h : a + b = n) : Fin a → Fin n :=
  fun i => ⟨i.val, by omega⟩

/-- The embedding of the last `b` coordinates (shifted by `a`) into `n = a + b`. -/
def embB {n a b : Nat} (h : a + b = n) : Fin b → Fin n :=
  fun i => ⟨a + i.val, by omega⟩

/-- The first `a` coordinates, phrased at an ambient size `n = a + b`. -/
def preN {n a b : Nat} (h : a + b = n) (x : Assign n) : Assign a :=
  fun i => x (embA h i)

/-- The last `b` coordinates, phrased at an ambient size `n = a + b`. -/
def sufN {n a b : Nat} (h : a + b = n) (x : Assign n) : Assign b :=
  fun i => x (embB h i)

@[simp] theorem pre_init {a b : Nat} (x : Assign (a + (b + 1))) :
    pre (init x) = pre x := by
  funext i
  apply congrArg x
  apply Fin.ext
  simp

@[simp] theorem init_suf {a b : Nat} (x : Assign (a + (b + 1))) :
    init (suf x) = suf (init x) := by
  funext j
  apply congrArg x
  apply Fin.ext
  simp

@[simp] theorem last_suf {a b : Nat} (x : Assign (a + (b + 1))) :
    last (suf x) = last x := by
  apply congrArg x
  apply Fin.ext
  simp

/-- **Parity splits across a decomposition `a + b`.**  The parity of a whole
assignment is the xor of the parity of its first `a` bits and its last `b`. -/
theorem parity_add : ∀ (a b : Nat) (x : Assign (a + b)),
    parity (a + b) x = xor (parity a (pre x)) (parity b (suf x))
  | a, 0, x => by
      have h : pre x = x := by
        funext i
        apply congrArg x
        apply Fin.ext
        simp
      rw [h]
      simp only [parity, Bool.xor_false]
      rfl
  | a, b + 1, x => by
      show xor (parity (a + b) (init x)) (last x)
        = xor (parity a (pre x)) (parity (b + 1) (suf x))
      rw [parity_add a b (init x)]
      show xor (xor (parity a (pre (init x))) (parity b (suf (init x)))) (last x)
        = xor (parity a (pre x)) (xor (parity b (init (suf x))) (last (suf x)))
      rw [pre_init x, init_suf x, last_suf x, Bool.xor_assoc]

/-- The ambient-indexed form of `parity_add`. -/
theorem parity_split_N {n a b : Nat} (h : a + b = n) (x : Assign n) :
    parity n x = xor (parity a (preN h x)) (parity b (sufN h x)) := by
  subst n
  exact parity_add a b x

/-- `xor` in the "two mutually exclusive disjuncts" shape used by the formula. -/
theorem xor_form (p q : Bool) : xor p q = ((p && !q) || (!p && q)) := by
  cases p <;> cases q <;> rfl

/-! ## The construction -/

/-- The split sizes: `a = ⌈n/2⌉`, `b = ⌊n/2⌋`, so that `a + b = n`. -/
def half (n : Nat) : Nat × Nat := ((n + 1) / 2, n / 2)

@[simp] theorem half_fst (n : Nat) : (half n).1 = (n + 1) / 2 := rfl
@[simp] theorem half_snd (n : Nat) : (half n).2 = n / 2 := rfl

theorem half_add (n : Nat) : (half n).1 + (half n).2 = n := by
  show (n + 1) / 2 + n / 2 = n
  omega

/-- **The parity formula.**  For `n > 0` variables, split `n = a + b` with
`a = ⌈n/2⌉`, `b = ⌊n/2⌋`, recurse on both halves, and combine with
`(p ∧ ¬q) ∨ (¬p ∧ q)`.  The `n = 1` base case is the single literal `x₀`. -/
def parityFormula : (n : Nat) → 0 < n → Formula n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => Formula.var ⟨0, by decide⟩
  | n + 2, _ =>
      let a := (n + 3) / 2
      let b := (n + 2) / 2
      let A : Formula (n + 2) :=
        Formula.map (embA (n := n + 2) (a := a) (b := b) (by omega))
          (parityFormula a (by omega))
      let B : Formula (n + 2) :=
        Formula.map (embB (n := n + 2) (a := a) (b := b) (by omega))
          (parityFormula b (by omega))
      Formula.or (Formula.and A (Formula.neg B)) (Formula.and (Formula.neg A) B)
termination_by n => n
decreasing_by all_goals simp_wf <;> omega

theorem split_succ_succ (n : Nat) :
    (n + 3) / 2 + (n + 2) / 2 = n + 2 := by omega

theorem half_pos_a (n : Nat) : 0 < (n + 3) / 2 := by omega

theorem half_pos_b (n : Nat) : 0 < (n + 2) / 2 := by omega

/-- **Correctness.**  `parityFormula n h` computes `n`-bit parity. -/
theorem eval_parityFormula : ∀ (n : Nat) (h : 0 < n) (x : Assign n),
    (parityFormula n h).eval x = parity n x := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro h x
      match n with
      | 0 => exact absurd h (Nat.lt_irrefl 0)
      | 1 =>
          rw [parityFormula.eq_2]
          simp [Formula.eval, parity, last]
      | k + 2 =>
          rw [parityFormula.eq_3]
          have hsplit : (k + 3) / 2 + (k + 2) / 2 = k + 2 := split_succ_succ k
          have ha : 0 < (k + 3) / 2 := half_pos_a k
          have hb : 0 < (k + 2) / 2 := half_pos_b k
          simp only [Formula.eval, Formula.eval_map]
          rw [show (parityFormula ((k + 3) / 2) (by omega)).eval
                (fun i => x (embA (n := k + 2) (by omega) i))
              = (parityFormula ((k + 3) / 2) (by omega)).eval
                (preN (n := k + 2) hsplit x) from rfl]
          rw [show (parityFormula ((k + 2) / 2) (by omega)).eval
                (fun i => x (embB (n := k + 2) (by omega) i))
              = (parityFormula ((k + 2) / 2) (by omega)).eval
                (sufN (n := k + 2) hsplit x) from rfl]
          rw [ih ((k + 3) / 2) (by omega) ha (preN (n := k + 2) hsplit x),
              ih ((k + 2) / 2) (by omega) hb (sufN (n := k + 2) hsplit x)]
          rw [parity_split_N hsplit x, xor_form]

/-! ## Leaf counts -/

/-- **The leaf recurrence.**  For the split `n+2 = a + b` with `a = (n+3)/2`,
`b = (n+2)/2`, the two subformulas are each used twice (plain and negated), and
negation costs no leaves, so
`leaves = 2 * (leaves a + leaves b)`. -/
theorem leaves_parityFormula_succ_succ (n : Nat) (h : 0 < n + 2) :
    (parityFormula (n + 2) h).leaves
      = 2 * ((parityFormula ((n + 3) / 2) (by omega)).leaves
           + (parityFormula ((n + 2) / 2) (by omega)).leaves) := by
  rw [parityFormula.eq_3]
  simp only [Formula.leaves, Formula.leaves_map]
  omega

/-- The leaf count is independent of the positivity proof. -/
theorem leaves_proof_irrel (n : Nat) (h1 h2 : 0 < n) :
    (parityFormula n h1).leaves = (parityFormula n h2).leaves :=
  congrArg Formula.leaves (congrArg (parityFormula n) (Subsingleton.elim h1 h2))

/-- Leaf count is transported along an equality of sizes. -/
theorem leaves_congr {m n : Nat} (h : m = n) {hm : 0 < m} {hn : 0 < n} :
    (parityFormula m hm).leaves = (parityFormula n hn).leaves := by
  cases h
  exact leaves_proof_irrel _ hm hn

/-- **Doubling recurrence.**  On an even size `2j`, both halves of the split have
size `j`, so `L(2j) = 4 * L(j)`. -/
theorem leaves_two_mul (j : Nat) (hj : 0 < j) (h2j : 0 < 2 * j) :
    (parityFormula (2 * j) h2j).leaves = 4 * (parityFormula j hj).leaves := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  show (parityFormula (2 * j' + 2) h2j).leaves = 4 * (parityFormula (j' + 1) hj).leaves
  rw [leaves_parityFormula_succ_succ (n := 2 * j')]
  rw [leaves_congr (m := (2 * j' + 3) / 2) (n := j' + 1) (hn := hj) (by omega)]
  rw [leaves_congr (m := (2 * j' + 2) / 2) (n := j' + 1) (hn := hj) (by omega)]
  omega

/-- **Tightness at powers of two.**  `L(2^k) = (2^k)^2`. -/
theorem leaves_parityFormula_pow (k : Nat) :
    ∀ (hk : 0 < 2 ^ k), (parityFormula (2 ^ k) hk).leaves = (2 ^ k) * (2 ^ k) := by
  induction k with
  | zero =>
      intro hk
      show (parityFormula 1 hk).leaves = 1 * 1
      rw [parityFormula.eq_2]
      rfl
  | succ k ih =>
      intro hk
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [leaves_congr (m := 2 ^ (k + 1)) (n := 2 * 2 ^ k)
        (hn := by have := Nat.two_pow_pos k; omega) hp]
      rw [leaves_two_mul (2 ^ k) (Nat.two_pow_pos k) (by have := Nat.two_pow_pos k; omega)]
      rw [ih (Nat.two_pow_pos k)]
      rw [hp]
      rw [show (4 : Nat) = 2 * 2 from rfl]
      ac_rfl

/-! ## Exact minimum at powers of two -/

/-- **Exact minimum at powers of two.**  On `2^k` variables, every formula
computing parity has at least `(2^k)^2` leaves, and `parityFormula` has exactly
that many. -/
theorem parity_exact_min_pow (k : Nat) :
    (∃ φ : Formula (2 ^ k),
        (∀ x, φ.eval x = parity (2 ^ k) x) ∧ φ.leaves = (2 ^ k) * (2 ^ k))
      ∧ (∀ φ : Formula (2 ^ k),
        (∀ x, φ.eval x = parity (2 ^ k) x) → (2 ^ k) * (2 ^ k) ≤ φ.leaves) := by
  constructor
  · exact ⟨parityFormula (2 ^ k) (Nat.two_pow_pos k),
      eval_parityFormula (2 ^ k) (Nat.two_pow_pos k),
      leaves_parityFormula_pow k (Nat.two_pow_pos k)⟩
  · intro φ hcomp
    exact parity_lower_bound (2 ^ k) φ hcomp


/-! ## Closed form (Yablonskii) and the 9/8 bound -/

theorem closed_even_arith (a b : Nat) :
    4 * (a * (a + 3 * b)) = (2 * a) * (2 * a + 3 * (2 * b)) := by
  rw [show 3 * (2 * b) = 2 * (3 * b) from by ac_rfl]
  rw [← Nat.mul_add]
  rw [show (4 : Nat) = 2 * 2 from rfl]
  ac_rfl

theorem closed_odd_arith (a b : Nat) :
    2 * (a * (a + 3 * (b + 1)) + a * (a + 3 * b))
      = (2 * a) * (2 * a + 3 * (2 * b + 1)) := by
  rw [Nat.mul_add 3 b 1, Nat.mul_one]
  rw [show a * (a + (3 * b + 3)) + a * (a + 3 * b)
        = a * ((a + (3 * b + 3)) + (a + 3 * b))
        from (Nat.mul_add a (a + (3 * b + 3)) (a + 3 * b)).symm]
  rw [show a + (3 * b + 3) + (a + 3 * b) = 2 * (a + 3 * b) + 3 from by omega]
  rw [show 3 * (2 * b + 1) = 2 * (3 * b) + 3 from by
        rw [Nat.mul_add, Nat.mul_one]; ac_rfl]
  rw [show 2 * a + (2 * (3 * b) + 3) = 2 * (a + 3 * b) + 3 from by
        rw [show 2 * a + (2 * (3 * b) + 3) = (2 * a + 2 * (3 * b)) + 3 from by omega,
            ← Nat.mul_add]]
  ac_rfl

/-- **Odd recurrence.**  `L(2j+1) = 2*(L(j+1) + L(j))`. -/
theorem leaves_two_mul_add_one (j : Nat) (hj : 0 < j) (hj1 : 0 < j + 1)
    (h2j : 0 < 2 * j + 1) :
    (parityFormula (2 * j + 1) h2j).leaves
      = 2 * ((parityFormula (j + 1) hj1).leaves
           + (parityFormula j hj).leaves) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  show (parityFormula (2 * j' + 1 + 2) h2j).leaves
      = 2 * ((parityFormula (j' + 1 + 1) hj1).leaves
           + (parityFormula (j' + 1) hj).leaves)
  rw [leaves_parityFormula_succ_succ (n := 2 * j' + 1)]
  rw [leaves_congr (m := (2 * j' + 1 + 3) / 2) (n := j' + 1 + 1) (hn := hj1) (by omega)]
  rw [leaves_congr (m := (2 * j' + 1 + 2) / 2) (n := j' + 1) (hn := hj) (by omega)]

/-- **Yablonskii closed form.**  For `n = 2^ℓ + k` with `k ≤ 2^ℓ`,
`L(n) = 2^ℓ * (2^ℓ + 3k)`. -/
theorem leaves_parityFormula_closed (ℓ : Nat) :
    ∀ (k : Nat), k ≤ 2 ^ ℓ → ∀ (h : 0 < 2 ^ ℓ + k),
      (parityFormula (2 ^ ℓ + k) h).leaves = 2 ^ ℓ * (2 ^ ℓ + 3 * k) := by
  induction ℓ with
  | zero =>
      intro k hk h
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · show (parityFormula 1 h).leaves = 1 * (1 + 3 * 0)
        rw [parityFormula.eq_2]
        rfl
      · show (parityFormula (2 * 1) h).leaves = 1 * (1 + 3 * 1)
        rw [leaves_two_mul 1 (by decide) (by decide)]
        rw [leaves_congr (m := 1) (n := 1) (hn := by omega) rfl]
        rw [parityFormula.eq_2]
        rfl
  | succ ℓ ih =>
      intro k hk h
      have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmod := Nat.mod_two_eq_zero_or_one k
      rcases hmod with hmod | hmod
      · obtain ⟨k', hk'⟩ : ∃ k', k = 2 * k' := by
          refine ⟨k / 2, ?_⟩
          have := Nat.div_add_mod k 2
          omega
        have hk'le : k' ≤ 2 ^ ℓ := by omega
        have he : 2 ^ (ℓ + 1) + k = 2 * (2 ^ ℓ + k') := by rw [hk', hp]; omega
        have hpos : 0 < 2 ^ ℓ + k' := by have := Nat.two_pow_pos ℓ; omega
        have hpos2 : 0 < 2 * (2 ^ ℓ + k') := by omega
        rw [leaves_congr (m := 2 ^ (ℓ + 1) + k) (n := 2 * (2 ^ ℓ + k')) (hm := h) (hn := hpos2) he]
        rw [leaves_two_mul (2 ^ ℓ + k') hpos hpos2]
        rw [ih k' hk'le hpos]
        rw [hk', hp]
        exact closed_even_arith (2 ^ ℓ) k'
      · obtain ⟨k', hk'⟩ : ∃ k', k = 2 * k' + 1 := by
          refine ⟨k / 2, ?_⟩
          have := Nat.div_add_mod k 2
          omega
        have hk'le : k' ≤ 2 ^ ℓ := by omega
        have hk'le1 : k' + 1 ≤ 2 ^ ℓ := by omega
        have he : 2 ^ (ℓ + 1) + k = 2 * (2 ^ ℓ + k') + 1 := by rw [hk', hp]; omega
        have hpos : 0 < 2 ^ ℓ + k' := by have := Nat.two_pow_pos ℓ; omega
        have hpos1 : 0 < (2 ^ ℓ + k') + 1 := by omega
        have hodd : 0 < 2 * (2 ^ ℓ + k') + 1 := by omega
        rw [leaves_congr (m := 2 ^ (ℓ + 1) + k) (n := 2 * (2 ^ ℓ + k') + 1) (hm := h) (hn := hodd) he]
        rw [leaves_two_mul_add_one (2 ^ ℓ + k') hpos hpos1 hodd]
        have hih : (parityFormula (2 ^ ℓ + k' + 1) hpos1).leaves
            = 2 ^ ℓ * (2 ^ ℓ + 3 * (k' + 1)) := ih (k' + 1) hk'le1 hpos1
        rw [hih]
        rw [ih k' hk'le hpos]
        rw [hk', hp]
        exact closed_odd_arith (2 ^ ℓ) k'


/-- The `9/8` arithmetic bound, exact integer form: `8 * 2^ℓ(2^ℓ+3k) ≤ 9(2^ℓ+k)^2`. -/
theorem closed_bound_arith (a k : Nat) :
    8 * (a * (a + 3 * k)) ≤ 9 * (a + k) * (a + k) := by
  have h := fourXY (2 * a) (a + 3 * k)
  have e1 : 4 * ((2 * a) * (a + 3 * k)) = 8 * (a * (a + 3 * k)) := by
    rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl
  have e2 : 2 * a + (a + 3 * k) = 3 * (a + k) := by rw [Nat.mul_add]; omega
  have e3 : (3 * (a + k)) * (3 * (a + k)) = 9 * (a + k) * (a + k) := by
    rw [show (9 : Nat) = 3 * 3 from rfl]; ac_rfl
  calc 8 * (a * (a + 3 * k)) = 4 * ((2 * a) * (a + 3 * k)) := e1.symm
    _ ≤ (2 * a + (a + 3 * k)) * (2 * a + (a + 3 * k)) := h
    _ = (3 * (a + k)) * (3 * (a + k)) := by rw [e2]
    _ = 9 * (a + k) * (a + k) := e3

/-- **The `9/8` bound, parametrised form.**  For `k ≤ 2^ℓ`,
`8 * L(2^ℓ + k) ≤ 9 * (2^ℓ + k)^2`. -/
theorem leaves_parityFormula_le_pow (ℓ k : Nat) (hk : k ≤ 2 ^ ℓ)
    (h : 0 < 2 ^ ℓ + k) :
    8 * (parityFormula (2 ^ ℓ + k) h).leaves ≤ 9 * (2 ^ ℓ + k) * (2 ^ ℓ + k) := by
  rw [leaves_parityFormula_closed ℓ k hk h]
  exact closed_bound_arith (2 ^ ℓ) k

/-- **Every positive `n` is `2^ℓ + k` with `k ≤ 2^ℓ`.** -/
theorem exists_pow2_decomp {n : Nat} (hn : 0 < n) :
    ∃ ℓ k, n = 2 ^ ℓ + k ∧ k ≤ 2 ^ ℓ := by
  refine ⟨n.log2, n - 2 ^ n.log2, ?_, ?_⟩
  · have hle := Nat.log2_self_le (Nat.ne_of_gt hn)
    omega
  · have hlt : n < 2 ^ (n.log2 + 1) :=
      (Nat.log2_lt (Nat.ne_of_gt hn)).mp (by omega)
    have hp : 2 ^ (n.log2 + 1) = 2 * 2 ^ n.log2 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hlt
    have hle := Nat.log2_self_le (Nat.ne_of_gt hn)
    omega

/-- **The Yablonskii `9/8` bound for all `n`.**  Exact integer form:
`8 * L(n) ≤ 9 * n^2`, i.e. `L(n) ≤ (9/8) n^2`. -/
theorem leaves_parityFormula_le (n : Nat) (hn : 0 < n) (h : 0 < n) :
    8 * (parityFormula n h).leaves ≤ 9 * n * n := by
  obtain ⟨ℓ, k, rfl, hk⟩ := exists_pow2_decomp hn
  exact leaves_parityFormula_le_pow ℓ k hk h

end Khrapchenko
end PVNP
