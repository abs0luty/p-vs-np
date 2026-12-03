/-
Foundations for algebraic (arithmetic) circuit complexity, in the style of
Valiant's VP/VNP.

This file is deliberately independent of Mathlib: the project has none.  Lean 4
core does not provide the algebraic hierarchy (`CommSemiring`, `Field`, ...), so
we introduce the small interface we actually use -- a commutative semiring --
and instantiate it at `Int` and `Rat`.  A field is a commutative semiring, and
the definitions below use only addition and multiplication, so they apply to
any field through that instance (the concrete field used in the examples is
`Rat`).

Contents
--------
* `ArithCircuit R`: circuits over `R` with leaves `const a`, `var i` and gates
  `add`, `mul`; `size` (number of nodes), `formalDegree` (degree of the formal
  polynomial computed when no cancellation is exploited), `VarsBelow b`
  (every variable index is below `b`) and `eval` under an assignment
  `Nat → R`.
* `Fam R`: a polynomial family, one polynomial in countably many variables per
  input size `n`.  Only finitely many coordinates are relevant at each `n`.
* `InVP`: polynomial-size, polynomial-degree, polynomially many variables.
* `InVNP`: exponential sums `∑_{e : Fin (r n) → Bool} g_n(x, e)` of a single
  `VP` verifier `g`, with `r` polynomially bounded.
* `InVP.add`, `InVP.mul`: `VP` is closed under pointwise sums and products.
* `InVP.zero`, `InVP.one`, `InVP.proj`: small, constant-free examples.
* `VP_subset_VNP`: `VP ⊆ VNP`, with the zero-witness padding.
* `perm`, `permRowProduct`, `permRowProduct_in_VP`: the permanent as an exponential
  sum, and a polynomial-size verifier for the monomial indexed by a
  permutation.  The precise remaining gap for the literal `perm ∈ VNP`
  statement is recorded in the final section.

No `sorry`, no `axiom`, no `native_decide`; everything is pure Lean 4 core.

Relationship to the Boolean side
--------------------------------
`VP` and `VNP` are *non-uniform algebraic* classes: a family in `VP` has a
circuit family with polynomially many gates and polynomially many variables,
and no uniformity condition is imposed.  They are the algebraic analogues of
`P/poly` and `NP/poly` in the Boolean world, not of `P` and `NP`.  In
particular, `perm ∉ VP` (Valiant's conjecture) would not imply `P ≠ NP`, and
`VP = VNP` would not imply `P = NP`; the two theories are linked only through
the (still open) question of whether Boolean circuit lower bounds follow from
algebraic ones, e.g. via the permanent/determinant route.  This file makes no
claim in either direction.
-/
import PVNP.Basic

namespace PVNP

/-! ## A minimal commutative-semiring interface

Lean 4 core has no algebra hierarchy, so we carry exactly the laws used by
`eval` and by the closure proofs.  A field satisfies these laws; `Int` and
`Rat` are the two concrete instances below. -/

class CommSemiring (α : Type u) extends Add α, Mul α, Zero α, One α where
  add_assoc : ∀ a b c : α, a + b + c = a + (b + c)
  add_comm : ∀ a b : α, a + b = b + a
  zero_add : ∀ a : α, 0 + a = a
  add_zero : ∀ a : α, a + 0 = a
  mul_assoc : ∀ a b c : α, a * b * c = a * (b * c)
  mul_comm : ∀ a b : α, a * b = b * a
  one_mul : ∀ a : α, 1 * a = a
  mul_one : ∀ a : α, a * 1 = a
  zero_mul : ∀ a : α, 0 * a = 0
  mul_zero : ∀ a : α, a * 0 = 0
  left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : α, (a + b) * c = a * c + b * c

instance : CommSemiring Int where
  add := Int.add
  mul := Int.mul
  zero := 0
  one := 1
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

instance : CommSemiring Rat where
  add := Rat.add
  mul := Rat.mul
  zero := 0
  one := 1
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  mul_one := Rat.mul_one
  zero_mul := Rat.zero_mul
  mul_zero := Rat.mul_zero
  left_distrib := Rat.mul_add
  right_distrib := Rat.add_mul

/-! ## Arithmetic circuits -/

/-- Arithmetic circuits over `R`: constants, variables, addition, multiplication.
`var i` reads the `i`-th coordinate of the ambient assignment. -/
inductive ArithCircuit (R : Type u) where
  | const (a : R)
  | var (i : Nat)
  | add (p q : ArithCircuit R)
  | mul (p q : ArithCircuit R)
deriving Repr

namespace ArithCircuit

variable {R : Type u}

/-- Number of nodes (leaves included). -/
def size : ArithCircuit R → Nat
  | const _ => 1
  | var _ => 1
  | add p q => p.size + q.size + 1
  | mul p q => p.size + q.size + 1

/-- Degree of the formal polynomial computed by the circuit.  This is a bound
on the true degree: it never uses cancellation, and `add` takes the maximum. -/
def formalDegree : ArithCircuit R → Nat
  | const _ => 0
  | var _ => 1
  | add p q => max p.formalDegree q.formalDegree
  | mul p q => p.formalDegree + q.formalDegree

/-- Every variable index occurring in the circuit is below `b`. -/
def VarsBelow : ArithCircuit R → Nat → Prop
  | const _, _ => True
  | var i, b => i < b
  | add p q, b => p.VarsBelow b ∧ q.VarsBelow b
  | mul p q, b => p.VarsBelow b ∧ q.VarsBelow b

theorem varsBelow_mono : ∀ (c : ArithCircuit R) {b b' : Nat},
    c.VarsBelow b → b ≤ b' → c.VarsBelow b'
  | const _, _, _, _, _ => trivial
  | var _, _, _, h, hb => Nat.lt_of_lt_of_le h hb
  | add p q, _, _, h, hb =>
      ⟨varsBelow_mono p h.1 hb, varsBelow_mono q h.2 hb⟩
  | mul p q, _, _, h, hb =>
      ⟨varsBelow_mono p h.1 hb, varsBelow_mono q h.2 hb⟩

variable [CommSemiring R]

/-- Evaluate the circuit under the assignment `σ : Nat → R`. -/
def eval (σ : Nat → R) : ArithCircuit R → R
  | const a => a
  | var i => σ i
  | add p q => eval σ p + eval σ q
  | mul p q => eval σ p * eval σ q

/-- If two assignments agree below every variable index occurring in the
circuit, the circuit has the same value on them. -/
theorem eval_congr (c : ArithCircuit R) {σ τ : Nat → R} {b : Nat}
    (hv : c.VarsBelow b) (h : ∀ i, i < b → σ i = τ i) :
    c.eval σ = c.eval τ := by
  induction c with
  | const a => rfl
  | var i =>
      show σ i = τ i
      exact h i hv
  | add p q ihp ihq =>
      obtain ⟨hp, hq⟩ := hv
      show p.eval σ + q.eval σ = p.eval τ + q.eval τ
      rw [ihp hp, ihq hq]
  | mul p q ihp ihq =>
      obtain ⟨hp, hq⟩ := hv
      show p.eval σ * q.eval σ = p.eval τ * q.eval τ
      rw [ihp hp, ihq hq]

end ArithCircuit

/-! ## Arithmetic helpers for combining polynomial bounds

All bounds have the normalised shape `(n + 2) ^ k`, with the base at least `2`.
This is the same normalisation as `PVNP/Arith.lean` uses for Boolean circuit
sizes, and it makes the exponents add under sums and products. -/

theorem pow_two_ge_three {P : Nat} (hP : 2 ≤ P) : 3 ≤ P ^ 2 := by
  have hmul : 2 * 2 ≤ P * P := Nat.mul_le_mul hP hP
  rw [Nat.pow_two]
  omega

/-- Sums and products of circuits with size at most `P^k₁`, `P^k₂` stay below
`P^(k₁+k₂+2)`. -/
theorem add_sizes_le_pow {P a b k₁ k₂ : Nat} (hP : 2 ≤ P)
    (ha : a ≤ P ^ k₁) (hb : b ≤ P ^ k₂) :
    a + b + 1 ≤ P ^ (k₁ + k₂ + 2) := by
  have hPpos : 0 < P := by omega
  have hk₁ : k₁ ≤ k₁ + k₂ := by omega
  have hk₂ : k₂ ≤ k₁ + k₂ := by omega
  have ha' : a ≤ P ^ (k₁ + k₂) := Nat.le_trans ha (Nat.pow_le_pow_right hPpos hk₁)
  have hb' : b ≤ P ^ (k₁ + k₂) := Nat.le_trans hb (Nat.pow_le_pow_right hPpos hk₂)
  have h1 : 1 ≤ P ^ (k₁ + k₂) := Nat.one_le_pow _ _ hPpos
  have h3 : a + b + 1 ≤ 3 * P ^ (k₁ + k₂) := by omega
  have h4 : 3 ≤ P ^ 2 := pow_two_ge_three hP
  have h5 : 3 * P ^ (k₁ + k₂) ≤ P ^ 2 * P ^ (k₁ + k₂) :=
    Nat.mul_le_mul_right _ h4
  have h6 : P ^ 2 * P ^ (k₁ + k₂) = P ^ (k₁ + k₂ + 2) := by
    rw [Nat.mul_comm, ← Nat.pow_add]
  omega

/-- The max of two degrees stays below the sum bound. -/
theorem max_degrees_le_pow {P d₁ d₂ k₁ k₂ : Nat} (hP : 2 ≤ P)
    (h1 : d₁ ≤ P ^ k₁) (h2 : d₂ ≤ P ^ k₂) :
    max d₁ d₂ ≤ P ^ (k₁ + k₂ + 2) := by
  have h := add_sizes_le_pow hP h1 h2
  omega

/-- The sum of two degrees stays below the same bound. -/
theorem sum_degrees_le_pow {P d₁ d₂ k₁ k₂ : Nat} (hP : 2 ≤ P)
    (h1 : d₁ ≤ P ^ k₁) (h2 : d₂ ≤ P ^ k₂) :
    d₁ + d₂ ≤ P ^ (k₁ + k₂ + 2) := by
  have h := add_sizes_le_pow hP h1 h2
  omega

/-! ## Polynomial families and VP -/

/-- A polynomial family: for each input size `n`, a function of an ambient
assignment.  At size `n` only the first polynomially many coordinates are meant
to be read; `VarsBelow` in the circuit enforces that. -/
abbrev Fam (R : Type u) : Type u := (n : Nat) → (Nat → R) → R

namespace Fam

variable {R : Type u} [CommSemiring R]

/-- Pointwise sum of families. -/
def add (f g : Fam R) : Fam R := fun n σ => f n σ + g n σ

/-- Pointwise product of families. -/
def mul (f g : Fam R) : Fam R := fun n σ => f n σ * g n σ

/-- The constant-zero family. -/
def zero : Fam R := fun _ _ => 0

/-- The constant-one family. -/
def one : Fam R := fun _ _ => 1

/-- The projection onto variable `0`.  This is a constant-free family. -/
def proj : Fam R := fun _ σ => σ 0

end Fam

variable {R : Type u} [CommSemiring R]

/-- A circuit computes `f` when its value is `f`'s value on every assignment. -/
def Computes (c : ArithCircuit R) (f : (Nat → R) → R) : Prop :=
  ∀ σ, c.eval σ = f σ

/-- `f ∈ VP`: there is a single polynomial exponent `k` such that for every
`n` some circuit computes `f n`, has at most `(n+2)^k` nodes, formal degree at
most `(n+2)^k`, and reads only variables below `(n+2)^k`.

The standard definition allows separate polynomial size and degree bounds and
an arbitrary constant factor; the base `n+2` and a single exponent absorb both,
because the index `k` is existentially quantified once per family. -/
def InVP (f : Fam R) : Prop :=
  ∃ k : Nat, ∀ n, ∃ c : ArithCircuit R,
    Computes c (f n) ∧
    c.VarsBelow ((n + 2) ^ k) ∧
    c.size ≤ (n + 2) ^ k ∧
    c.formalDegree ≤ (n + 2) ^ k

theorem InVP.add {f g : Fam R} (hf : InVP f) (hg : InVP g) :
    InVP (Fam.add f g) := by
  obtain ⟨k₁, hk₁⟩ := hf
  obtain ⟨k₂, hk₂⟩ := hg
  refine ⟨k₁ + k₂ + 2, fun n => ?_⟩
  obtain ⟨c₁, hcomp₁, hvars₁, hsize₁, hdeg₁⟩ := hk₁ n
  obtain ⟨c₂, hcomp₂, hvars₂, hsize₂, hdeg₂⟩ := hk₂ n
  refine ⟨ArithCircuit.add c₁ c₂, ?_, ?_, ?_, ?_⟩
  · intro σ
    show c₁.eval σ + c₂.eval σ = f n σ + g n σ
    rw [hcomp₁ σ, hcomp₂ σ]
  · have hP : 2 ≤ n + 2 := by omega
    have hpos : 0 < n + 2 := by omega
    have hk₁' : k₁ ≤ k₁ + k₂ + 2 := by omega
    have hk₂' : k₂ ≤ k₁ + k₂ + 2 := by omega
    exact ⟨ArithCircuit.varsBelow_mono c₁ hvars₁ (Nat.pow_le_pow_right hpos hk₁'),
           ArithCircuit.varsBelow_mono c₂ hvars₂ (Nat.pow_le_pow_right hpos hk₂')⟩
  · show c₁.size + c₂.size + 1 ≤ (n + 2) ^ (k₁ + k₂ + 2)
    exact add_sizes_le_pow (by omega) hsize₁ hsize₂
  · show max c₁.formalDegree c₂.formalDegree ≤ (n + 2) ^ (k₁ + k₂ + 2)
    exact max_degrees_le_pow (by omega) hdeg₁ hdeg₂

theorem InVP.mul {f g : Fam R} (hf : InVP f) (hg : InVP g) :
    InVP (Fam.mul f g) := by
  obtain ⟨k₁, hk₁⟩ := hf
  obtain ⟨k₂, hk₂⟩ := hg
  refine ⟨k₁ + k₂ + 2, fun n => ?_⟩
  obtain ⟨c₁, hcomp₁, hvars₁, hsize₁, hdeg₁⟩ := hk₁ n
  obtain ⟨c₂, hcomp₂, hvars₂, hsize₂, hdeg₂⟩ := hk₂ n
  refine ⟨ArithCircuit.mul c₁ c₂, ?_, ?_, ?_, ?_⟩
  · intro σ
    show c₁.eval σ * c₂.eval σ = f n σ * g n σ
    rw [hcomp₁ σ, hcomp₂ σ]
  · have hpos : 0 < n + 2 := by omega
    have hk₁' : k₁ ≤ k₁ + k₂ + 2 := by omega
    have hk₂' : k₂ ≤ k₁ + k₂ + 2 := by omega
    exact ⟨ArithCircuit.varsBelow_mono c₁ hvars₁ (Nat.pow_le_pow_right hpos hk₁'),
           ArithCircuit.varsBelow_mono c₂ hvars₂ (Nat.pow_le_pow_right hpos hk₂')⟩
  · show c₁.size + c₂.size + 1 ≤ (n + 2) ^ (k₁ + k₂ + 2)
    exact add_sizes_le_pow (by omega) hsize₁ hsize₂
  · show c₁.formalDegree + c₂.formalDegree ≤ (n + 2) ^ (k₁ + k₂ + 2)
    exact sum_degrees_le_pow (by omega) hdeg₁ hdeg₂

/-- The constant-zero family is in `VP`. -/
theorem InVP.zero : InVP (Fam.zero (R := R)) := by
  refine ⟨1, fun n => ⟨ArithCircuit.const 0, ?_, ?_, ?_, ?_⟩⟩
  · intro σ; rfl
  · trivial
  · show (1 : Nat) ≤ (n + 2) ^ 1
    rw [Nat.pow_one]
    omega
  · show (0 : Nat) ≤ (n + 2) ^ 1
    omega

/-- The constant-one family is in `VP`. -/
theorem InVP.one : InVP (Fam.one (R := R)) := by
  refine ⟨1, fun n => ⟨ArithCircuit.const 1, ?_, ?_, ?_, ?_⟩⟩
  · intro σ; rfl
  · trivial
  · show (1 : Nat) ≤ (n + 2) ^ 1
    rw [Nat.pow_one]
    omega
  · show (0 : Nat) ≤ (n + 2) ^ 1
    omega

/-- The coordinate projection `x ↦ x₀` is in `VP` with a constant-free
circuit of size `1` and degree `1`. -/
theorem InVP.proj : InVP (Fam.proj (R := R)) := by
  refine ⟨1, fun n => ⟨ArithCircuit.var 0, ?_, ?_, ?_, ?_⟩⟩
  · intro σ; rfl
  · show (0 : Nat) < (n + 2) ^ 1
    rw [Nat.pow_one]
    omega
  · show (1 : Nat) ≤ (n + 2) ^ 1
    rw [Nat.pow_one]
    omega
  · show (1 : Nat) ≤ (n + 2) ^ 1
    rw [Nat.pow_one]
    omega

/-! ## VNP: exponential sums of a VP verifier -/

/-- Sum of `h` over all Boolean assignments to `m` bits, built by recursion so
that no `Finset` or big-operator library is needed. -/
def witnessSum : (m : Nat) → ((Fin m → Bool) → R) → R
  | 0, h => h (fun i => Fin.elim0 i)
  | m + 1, h =>
      witnessSum m (fun e => h (fun i => if hi : (i : Nat) < m then e ⟨i, hi⟩ else true)) +
      witnessSum m (fun e => h (fun i => if hi : (i : Nat) < m then e ⟨i, hi⟩ else false))

/-- Combine an assignment `x` on the first `N` coordinates with a Boolean
witness on coordinates `N, …, N+m-1`; coordinates beyond remain `x`.

`N` is the number of *input* variables read by the family at this size.  It must
be supplied separately: a family such as the permanent of an `n × n` matrix has
`n*n` input variables, not `n`, and the witness block must start after all of
them.  (Forcing `N = n` would make the VNP sum independent of the input
coordinates `n, …, n*n-1`, which the permanent is not.)

The fallback to `x i` (rather than `0`) makes the zero-witness case
definitionally an extension of `x`, which is what the `VP ⊆ VNP` proof needs. -/
def combine (N : Nat) (x : Nat → R) {m : Nat} (e : Fin m → Bool) : Nat → R :=
  fun i =>
    if _ : i < N then x i
    else if hi : i - N < m then (if e ⟨i - N, hi⟩ then (1 : R) else 0)
    else x i

theorem combine_zero (N : Nat) (x : Nat → R) :
    combine N x (m := 0) (fun i => Fin.elim0 i) = x := by
  funext i
  simp [combine]

/-- `f ∈ VNP`: `f` is an exponential sum of a `VP` verifier over polynomially
many Boolean witnesses.

`N n` is the number of input variables of `f n` (required to be polynomial),
`r n` is the witness length, and the verifier `g ∈ VP` is a single polynomial
family (not a different one for each witness), evaluated on the assignment that
keeps `x` on the first `N n` coordinates and puts the witness bits on
`N n, …, N n + r n - 1`. -/
def InVNP (f : Fam R) : Prop :=
  ∃ (N : Nat → Nat) (kN : Nat) (r : Nat → Nat) (kr : Nat) (g : Fam R),
    (∀ n, N n ≤ (n + 2) ^ kN) ∧
    (∀ n, r n ≤ (n + 2) ^ kr) ∧
    InVP g ∧
    ∀ n σ, f n σ = witnessSum (r n) (fun e => g n (combine (N n) σ e))

/-- **`VP ⊆ VNP`.**  A family in `VP` is an exponential sum with zero
witnesses: the sum has a single term, and `combine` with `m = 0` returns `x`
exactly.  No padding or advice is needed in this direction. -/
theorem VP_subset_VNP {f : Fam R} (hf : InVP f) : InVNP f := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨fun n => (n + 2) ^ k, k, fun _ => 0, 0, f, ?_, ?_, ⟨k, hk⟩, ?_⟩
  · intro n
    exact Nat.le_refl _
  · intro n
    show 0 ≤ (n + 2) ^ 0
    exact Nat.zero_le _
  · intro n σ
    show f n σ = witnessSum 0 (fun e => f n (combine ((n + 2) ^ k) σ e))
    show f n σ = f n (combine ((n + 2) ^ k) σ (fun i => Fin.elim0 i))
    rw [combine_zero]

end PVNP

namespace PVNP

variable {R : Type u} [CommSemiring R]

/-! ## Finite sums, products and enumeration of function spaces

No `Finset` or big-operator library is available, so sums and products over
`Fin n` are defined by recursion on `n`.  `sumFunctions` enumerates all
functions `Fin n → Fin n`, which is the witness space of the permanent. -/

/-- Sum of `f 0, …, f (k-1)`. -/
def natSum : (k : Nat) → (Nat → R) → R
  | 0, _ => 0
  | k + 1, f => natSum k f + f k

/-- Product of `f 0, …, f (k-1)`. -/
def natProd : (k : Nat) → (Nat → R) → R
  | 0, _ => 1
  | k + 1, f => natProd k f * f k

/-- Sum over `Fin k`. -/
def finSum {k : Nat} (f : Fin k → R) : R :=
  natSum k (fun j => if h : j < k then f ⟨j, h⟩ else 0)

/-- Product over `Fin k`. -/
def finProd {k : Nat} (f : Fin k → R) : R :=
  natProd k (fun j => if h : j < k then f ⟨j, h⟩ else 1)

theorem natSum_zero : ∀ {k : Nat} {f : Nat → R},
    (∀ j, j < k → f j = 0) → natSum k f = 0
  | 0, f, _ => rfl
  | Nat.succ k, f, h => by
      show natSum k f + f k = 0
      rw [natSum_zero (fun j hj => h j (by omega)), h k (by omega)]
      exact CommSemiring.zero_add 0

theorem natSum_congr : ∀ {k : Nat} {f g : Nat → R},
    (∀ j, j < k → f j = g j) → natSum k f = natSum k g
  | 0, f, g, _ => rfl
  | Nat.succ k, f, g, h => by
      show natSum k f + f k = natSum k g + g k
      rw [natSum_congr (fun j hj => h j (by omega)), h k (by omega)]

theorem natProd_congr : ∀ {k : Nat} {f g : Nat → R},
    (∀ j, j < k → f j = g j) → natProd k f = natProd k g
  | 0, f, g, _ => rfl
  | Nat.succ k, f, g, h => by
      show natProd k f * f k = natProd k g * g k
      rw [natProd_congr (fun j hj => h j (by omega)), h k (by omega)]

/-- A sum over `Fin k` with a single nonzero term. -/
theorem natSum_eq_single : ∀ {k : Nat} {f : Nat → R} {a : Nat} {v : R},
    a < k → f a = v → (∀ j, j < k → j ≠ a → f j = 0) → natSum k f = v
  | 0, f, a, v, ha, _, _ => by omega
  | Nat.succ k, f, a, v, ha, hfa, hzero => by
      show natSum k f + f k = v
      by_cases hak : a = k
      · have hk : natSum k f = 0 :=
          natSum_zero (fun j hj => hzero j (by omega) (by omega))
        rw [hk, ← hak, hfa, CommSemiring.zero_add]
      · have hak' : a < k := by omega
        have hk : f k = 0 := hzero k (by omega) (by omega)
        have ih : natSum k f = v :=
          natSum_eq_single hak' hfa (fun j hj hja => hzero j (by omega) hja)
        rw [ih, hk, CommSemiring.add_zero]

def natSumNat : (k : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => natSumNat k f + f k

theorem natSumNat_congr : ∀ {k : Nat} {f g : Nat → Nat},
    (∀ j, j < k → f j = g j) → natSumNat k f = natSumNat k g
  | 0, f, g, _ => rfl
  | k + 1, f, g, h => by
      show natSumNat k f + f k = natSumNat k g + g k
      rw [natSumNat_congr (fun j hj => h j (by omega)), h k (by omega)]

theorem natSumNat_zero (k : Nat) : natSumNat k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natSumNat, ih]

theorem natSumNat_eq_single : ∀ {k : Nat} {f : Nat → Nat} {a v : Nat},
    a < k → f a = v → (∀ j, j < k → j ≠ a → f j = 0) → natSumNat k f = v
  | 0, f, a, v, ha, _, _ => (Nat.not_lt_zero a ha).elim
  | Nat.succ k, f, a, v, ha, hfa, hzero => by
      show natSumNat k f + f k = v
      by_cases hak : a = k
      · have hk0 : natSumNat k f = natSumNat k (fun _ => 0) :=
          natSumNat_congr (k := k) (f := f) (g := fun _ => 0) (fun j hj => hzero j (Nat.lt_succ_of_lt hj) (by omega))
        rw [hk0, natSumNat_zero k, ← hak, hfa, Nat.zero_add]
      · have hak' : a < k := by omega
        have hk : f k = 0 := hzero k (by omega) (by omega)
        have ih : natSumNat k f = v :=
          natSumNat_eq_single hak' hfa (fun j hj hja => hzero j (by omega) hja)
        rw [ih, hk, Nat.add_zero]

def countOnes {n : Nat} (row : Fin n → Bool) : Nat :=
  natSumNat n (fun j => if h : j < n then (if row ⟨j, h⟩ then 1 else 0) else 0)

/-! ## The permanent -/

/-- A function `Fin n → Fin n` is a permutation when every column has exactly
one preimage.  For finite sets this is equivalent to being injective and
surjective; this formulation is the one the arithmetic verifier computes
directly (it is a product of column-count indicators), so the permanent's
summand and the verifier's column condition agree definitionally. -/
def IsPerm {n : Nat} (σ : Fin n → Fin n) : Prop :=
  ∀ j : Fin n, countOnes (fun i => decide (σ i = j)) = 1

instance isPermDecidable {n : Nat} (σ : Fin n → Fin n) : Decidable (IsPerm σ) := by
  unfold IsPerm
  infer_instance

/-- The product over rows of the entries selected by `τ`:
`∏ i, x_{i, τ(i)}`.  The variable `x_{i,j}` has index `i * n + j`. -/
def prodRows {n : Nat} (σ : Nat → R) (τ : Fin n → Fin n) : R :=
  finProd (fun i : Fin n => σ (i.val * n + (τ i).val))

/-- Extend `f : Fin r → Fin n` by sending the new last coordinate to `j`. -/
def extendFunN {n r : Nat} (f : Fin r → Fin n) (j : Fin n) : Fin (r + 1) → Fin n :=
  fun i => if h : (i : Nat) < r then f ⟨i, h⟩ else j

/-- Sum over all functions `Fin r → Fin n`, by recursion on `r`.

The recursion is on the number of *rows* while the number of columns `n` is
fixed.  This is important: enumerating functions `Fin n → Fin n` by recursing on
`n` and restricting earlier coordinates to `Fin (n-1)` would miss functions
whose early values use the last column.  (The previous version of this file did
exactly that, so `perm` was not the permanent; see the note at the end of the
file.) -/
def sumFunRect (n : Nat) : (r : Nat) → ((Fin r → Fin n) → R) → R
  | 0, h => h (fun i => Fin.elim0 i)
  | r + 1, h =>
      sumFunRect n r (fun f => finSum (fun j : Fin n => h (extendFunN f j)))

/-- Sum over all functions `Fin n → Fin n`. -/
def sumFunctions (n : Nat) (h : (Fin n → Fin n) → R) : R :=
  sumFunRect n n h

/-- The permanent family, as the sum over all functions of the product over
rows, supported on permutations:

`perm n σ = ∑_{τ : Fin n → Fin n} [τ is a permutation] ∏ i, σ (i * n + τ(i))`.

Equivalently, since non-permutations contribute zero, this is the usual sum
over permutations.  Variables are encoded as `x_{i,j} ↦ i * n + j`. -/
def perm (n : Nat) (σ : Nat → R) : R :=
  sumFunctions n (fun τ => if IsPerm τ then prodRows σ τ else 0)

/-- The permanent at size `0` is `1`. -/
theorem perm_zero (σ : Nat → R) : perm 0 σ = 1 := by
  have hempty : IsPerm (fun i : Fin 0 => Fin.elim0 i) := by
    intro j
    exact Fin.elim0 j
  unfold perm sumFunctions
  rw [show sumFunRect 0 0 (fun τ => if IsPerm τ then prodRows σ τ else 0)
        = (if IsPerm (fun i : Fin 0 => Fin.elim0 i)
            then prodRows σ (fun i : Fin 0 => Fin.elim0 i) else 0) from rfl]
  rw [if_pos hempty]
  simp [prodRows, finProd, natProd]

/-! ## A polynomial-size verifier for the permanent's monomials

The verifier reads `x_{i,j}` at coordinate `i * n + j` and a Boolean witness
matrix `y_{i,j}` at coordinate `n * n + i * n + j`, and computes

`∏ i, ∑ j, y_{i,j} * x_{i,j}`.

On a permutation matrix `y_{i,j} = [τ(i) = j]` this is `∏ i, x_{i,τ(i)}`, the
monomial indexed by `τ`.  It is the product-over-rows verifier of the
permanent; the only missing ingredient for the literal `VNP` statement is the
permutation-matrix indicator (see the final section). -/

/-- The verifier polynomial for the permanent, in the coordinates described
above. -/
def permRowProduct (n : Nat) (σ : Nat → R) : R :=
  natProd n (fun i => natSum n (fun j => σ (n * n + i * n + j) * σ (i * n + j)))

/-- Sum of the circuits `f 0, …, f (k-1)`. -/
def sumRange : (k : Nat) → (Nat → ArithCircuit R) → ArithCircuit R
  | 0, _ => ArithCircuit.const 0
  | k + 1, f => ArithCircuit.add (sumRange k f) (f k)

/-- Product of the circuits `f 0, …, f (k-1)`. -/
def prodRange : (k : Nat) → (Nat → ArithCircuit R) → ArithCircuit R
  | 0, _ => ArithCircuit.const 1
  | k + 1, f => ArithCircuit.mul (prodRange k f) (f k)

/-- One row of the verifier: `∑ j, y_{i,j} * x_{i,j}`. -/
def rowCircuit (n i : Nat) : ArithCircuit R :=
  sumRange n (fun j => ArithCircuit.mul (ArithCircuit.var (n * n + i * n + j))
                                        (ArithCircuit.var (i * n + j)))

/-- The verifier circuit: the product over rows of `rowCircuit`. -/
def permRowProductCircuit (n : Nat) : ArithCircuit R :=
  prodRange n (fun i => rowCircuit n i)

/-- Evaluation of a sum of circuits. -/
theorem eval_sumRange (σ : Nat → R) : ∀ (k : Nat) (f : Nat → ArithCircuit R),
    (sumRange k f).eval σ = natSum k (fun j => (f j).eval σ)
  | 0, _ => rfl
  | k + 1, f => by
      show (sumRange k f).eval σ + (f k).eval σ =
        natSum k (fun j => (f j).eval σ) + (f k).eval σ
      rw [eval_sumRange σ k f]

/-- Evaluation of a product of circuits. -/
theorem eval_prodRange (σ : Nat → R) : ∀ (k : Nat) (f : Nat → ArithCircuit R),
    (prodRange k f).eval σ = natProd k (fun j => (f j).eval σ)
  | 0, _ => rfl
  | k + 1, f => by
      show (prodRange k f).eval σ * (f k).eval σ =
        natProd k (fun j => (f j).eval σ) * (f k).eval σ
      rw [eval_prodRange σ k f]

theorem size_sumRange_le : ∀ (k : Nat) (f : Nat → ArithCircuit R) (b : Nat),
    (∀ j, j < k → (f j).size ≤ b) → (sumRange k f).size ≤ (b + 1) * (k + 1)
  | 0, _, b, _ => by
      show 1 ≤ (b + 1) * 1
      omega
  | k + 1, f, b, h => by
      show (sumRange k f).size + (f k).size + 1 ≤ (b + 1) * (k + 1 + 1)
      have ih := size_sumRange_le k f b (fun j hj => h j (by omega))
      have hk := h k (by omega)
      rw [Nat.mul_succ]
      omega

theorem size_prodRange_le : ∀ (k : Nat) (f : Nat → ArithCircuit R) (b : Nat),
    (∀ j, j < k → (f j).size ≤ b) → (prodRange k f).size ≤ (b + 1) * (k + 1)
  | 0, _, b, _ => by
      show 1 ≤ (b + 1) * 1
      omega
  | k + 1, f, b, h => by
      show (prodRange k f).size + (f k).size + 1 ≤ (b + 1) * (k + 1 + 1)
      have ih := size_prodRange_le k f b (fun j hj => h j (by omega))
      have hk := h k (by omega)
      rw [Nat.mul_succ]
      omega

theorem degree_sumRange_le : ∀ (k : Nat) (f : Nat → ArithCircuit R) (d : Nat),
    (∀ j, j < k → (f j).formalDegree ≤ d) → (sumRange k f).formalDegree ≤ d
  | 0, _, d, _ => by
      show 0 ≤ d
      omega
  | k + 1, f, d, h => by
      show max (sumRange k f).formalDegree (f k).formalDegree ≤ d
      exact Nat.max_le.2
        ⟨degree_sumRange_le k f d (fun j hj => h j (by omega)), h k (by omega)⟩

theorem degree_prodRange_le : ∀ (k : Nat) (f : Nat → ArithCircuit R) (d : Nat),
    (∀ j, j < k → (f j).formalDegree ≤ d) → (prodRange k f).formalDegree ≤ d * k
  | 0, _, d, _ => by
      show 0 ≤ d * 0
      omega
  | k + 1, f, d, h => by
      show (prodRange k f).formalDegree + (f k).formalDegree ≤ d * (k + 1)
      have ih := degree_prodRange_le k f d (fun j hj => h j (by omega))
      have hk := h k (by omega)
      rw [Nat.mul_succ]
      omega

theorem varsBelow_sumRange : ∀ (k : Nat) (f : Nat → ArithCircuit R) (b : Nat),
    (∀ j, j < k → (f j).VarsBelow b) → (sumRange k f).VarsBelow b
  | 0, _, _, _ => trivial
  | k + 1, f, b, h => by
      show (sumRange k f).VarsBelow b ∧ (f k).VarsBelow b
      exact ⟨varsBelow_sumRange k f b (fun j hj => h j (by omega)), h k (by omega)⟩

theorem varsBelow_prodRange : ∀ (k : Nat) (f : Nat → ArithCircuit R) (b : Nat),
    (∀ j, j < k → (f j).VarsBelow b) → (prodRange k f).VarsBelow b
  | 0, _, _, _ => trivial
  | k + 1, f, b, h => by
      show (prodRange k f).VarsBelow b ∧ (f k).VarsBelow b
      exact ⟨varsBelow_prodRange k f b (fun j hj => h j (by omega)), h k (by omega)⟩

omit [CommSemiring R] in
theorem size_mul_var_var (a b : Nat) :
    (ArithCircuit.mul (ArithCircuit.var (R := R) a) (ArithCircuit.var (R := R) b)).size = 3 := rfl

theorem size_rowCircuit_le (n i : Nat) : (rowCircuit (R := R) n i).size ≤ 4 * (n + 1) := by
  unfold rowCircuit
  have h := size_sumRange_le (R := R) n
    (fun j => ArithCircuit.mul (ArithCircuit.var (n * n + i * n + j))
                               (ArithCircuit.var (i * n + j))) 3
    (fun _ _ => Nat.le_of_eq (size_mul_var_var _ _))
  simpa using h

theorem degree_rowCircuit_le (n i : Nat) : (rowCircuit (R := R) n i).formalDegree ≤ 2 := by
  unfold rowCircuit
  apply degree_sumRange_le (R := R)
  intro j _
  show (2 : Nat) ≤ 2
  exact Nat.le_refl 2

/-- Index arithmetic: for `i, j < n`, both `x` and `y` coordinates lie below
`2 * (n * n)`. -/
theorem x_index_lt_sq (n i j : Nat) (hi : i < n) (hj : j < n) :
    i * n + j < n * n := by
  have hlt : i * n + j < (i + 1) * n := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hj (i * n)
  have hle : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  exact Nat.lt_of_lt_of_le hlt hle

theorem x_index_lt (n i j : Nat) (hi : i < n) (hj : j < n) :
    i * n + j < 2 * (n * n) :=
  Nat.lt_of_lt_of_le (x_index_lt_sq n i j hi hj) (by omega)

theorem y_index_lt (n i j : Nat) (hi : i < n) (hj : j < n) :
    n * n + i * n + j < 2 * (n * n) := by
  have hx := x_index_lt_sq n i j hi hj
  have hlt : n * n + (i * n + j) < n * n + n * n :=
    Nat.add_lt_add_left hx (n * n)
  have he : n * n + n * n = 2 * (n * n) := by omega
  rw [Nat.add_assoc]
  rw [he] at hlt
  exact hlt

theorem varsBelow_rowCircuit (n i b : Nat) (hi : i < n) (hb : 2 * (n * n) ≤ b) :
    (rowCircuit (R := R) n i).VarsBelow b := by
  unfold rowCircuit
  apply varsBelow_sumRange (R := R)
  intro j hj
  constructor
  · exact Nat.lt_of_lt_of_le (y_index_lt n i j hi hj) hb
  · exact Nat.lt_of_lt_of_le (x_index_lt n i j hi hj) hb

theorem two_sq_le_pow_twelve (n : Nat) : 2 * (n * n) ≤ (n + 2) ^ 12 := by
  have h1 : n * n ≤ (n + 2) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h2 : 2 ≤ (n + 2) ^ 10 := by
    have hp : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
    have hd : (2 : Nat) ≤ 2 ^ 10 := by decide
    exact Nat.le_trans hd hp
  have hm : 2 * (n * n) ≤ (n + 2) ^ 10 * (n + 2) ^ 2 := Nat.mul_le_mul h2 h1
  have he : (n + 2) ^ 10 * (n + 2) ^ 2 = (n + 2) ^ 12 := by
    rw [← Nat.pow_add]
  rw [he] at hm
  exact hm

theorem two_mul_le_pow_twelve (n : Nat) : 2 * n ≤ (n + 2) ^ 12 := by
  have h1 : 2 * n ≤ (n + 2) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h2 : (n + 2) ^ 2 ≤ (n + 2) ^ 12 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.le_trans h1 h2

theorem size_permRowProductCircuit_le (n : Nat) :
    (permRowProductCircuit (R := R) n).size ≤ (n + 2) ^ 12 := by
  unfold permRowProductCircuit
  have h := size_prodRange_le (R := R) n (fun i => rowCircuit n i) (4 * (n + 1))
    (fun i _ => size_rowCircuit_le n i)
  have hm : 1 ≤ n + 1 := by omega
  have hle : 4 * (n + 1) + 1 ≤ 18 * (n + 1) := by omega
  have hbound : (4 * (n + 1) + 1) * (n + 1) ≤ 18 * (n + 1) ^ 2 := by
    calc
      (4 * (n + 1) + 1) * (n + 1) ≤ (18 * (n + 1)) * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) hle
      _ = 18 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
  have h18 : 18 ≤ (n + 2) ^ 6 := by
    have hp : 2 ^ 6 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have hd : (18 : Nat) ≤ 2 ^ 6 := by decide
    exact Nat.le_trans hd hp
  have hsq : (n + 1) ^ 2 ≤ (n + 2) ^ 6 := by
    have h1 : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (n + 2) ^ 2 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans h1 h2
  have hpow : 18 * (n + 1) ^ 2 ≤ (n + 2) ^ 12 := by
    have hm' := Nat.mul_le_mul h18 hsq
    have he : (n + 2) ^ 6 * (n + 2) ^ 6 = (n + 2) ^ 12 := by rw [← Nat.pow_add]
    rw [he] at hm'
    exact hm'
  exact Nat.le_trans h (Nat.le_trans hbound hpow)

theorem degree_permRowProductCircuit_le (n : Nat) :
    (permRowProductCircuit (R := R) n).formalDegree ≤ (n + 2) ^ 12 := by
  unfold permRowProductCircuit
  have h := degree_prodRange_le (R := R) n (fun i => rowCircuit n i) 2
    (fun i _ => degree_rowCircuit_le n i)
  exact Nat.le_trans h (two_mul_le_pow_twelve n)

theorem varsBelow_permRowProductCircuit (n : Nat) :
    (permRowProductCircuit (R := R) n).VarsBelow ((n + 2) ^ 12) := by
  unfold permRowProductCircuit
  apply varsBelow_prodRange (R := R)
  intro i hi
  exact varsBelow_rowCircuit n i ((n + 2) ^ 12) hi (two_sq_le_pow_twelve n)

theorem eval_rowCircuit (n i : Nat) (σ : Nat → R) :
    (rowCircuit (R := R) n i).eval σ =
      natSum n (fun j => σ (n * n + i * n + j) * σ (i * n + j)) := by
  unfold rowCircuit
  rw [eval_sumRange]
  simp only [ArithCircuit.eval]

theorem eval_permRowProductCircuit (n : Nat) (σ : Nat → R) :
    (permRowProductCircuit (R := R) n).eval σ = permRowProduct n σ := by
  unfold permRowProductCircuit permRowProduct
  rw [eval_prodRange]
  have h : (fun i => (rowCircuit n i).eval σ) =
      (fun i => natSum n (fun j => σ (n * n + i * n + j) * σ (i * n + j))) :=
    funext (fun i => eval_rowCircuit n i σ)
  rw [h]

/-- The verifier circuit family computes the product-over-rows polynomial. -/
theorem permRowProduct_computes (n : Nat) :
    Computes (permRowProductCircuit (R := R) n) (permRowProduct n) :=
  fun σ => eval_permRowProductCircuit n σ

/-- **The product-over-rows verifier is in `VP`.**  It has size at most
`(n+2)^12`, formal degree at most `(n+2)^12`, and reads only variables below
`(n+2)^12` (in particular below the `2 * n * n` coordinates used by the `x` and
`y` blocks). -/
theorem permRowProduct_in_VP : InVP (permRowProduct (R := R)) := by
  refine ⟨12, fun n => ⟨permRowProductCircuit (R := R) n, permRowProduct_computes n, ?_, ?_, ?_⟩⟩
  · exact varsBelow_permRowProductCircuit n
  · exact size_permRowProductCircuit_le n
  · exact degree_permRowProductCircuit_le n

/-! ## The permanent: what is proved, and the precise remaining gap

What is proved above:

* `perm` is the sum over all functions `τ : Fin n → Fin n` of the monomial
  `∏ i, x_{i,τ(i)}`, supported on the permutations (`IsPerm`).
* `permRowProduct` is the product-over-rows polynomial
  `∏ i, ∑ j, y_{i,j} * x_{i,j}` in the `x`- and Boolean-witness coordinates.
* `permRowProduct_in_VP` shows that this verifier is in `VP` (size and degree
  bounds, polynomially many variables).

What is *not* proved, and why it is genuinely extra work rather than a missing
placeholder:

`InVNP` requires a *single* polynomial-size circuit `g` whose Boolean sums give
`perm`.  The natural choice is

  `g(x, y) = permIndicator(y) * permRowProduct(x, y)`,

where `permIndicator(y)` is `1` when `y` is the permutation matrix of some `τ`
and `0` otherwise.  Over an arbitrary field this indicator is a polynomial in
the Boolean variables `y_{i,j}` only under a characteristic/interpolation
hypothesis.  The row condition "`∑ j, y_{i,j} = 1`" needs a univariate
polynomial `δ` with `δ(1) = 1` and `δ(t) = 0` for `t = 0, 2, …, n`; over
`F₂` such a polynomial cannot exist for `n ≥ 3`, because `3` and `1` are the
same field element.  Over a field of characteristic zero (or characteristic
larger than `n`) `δ` exists by Lagrange interpolation, but constructing the
interpolation circuits, proving the summation identity over all `2^(n²)`
Boolean matrices, and packaging the result in `InVNP` is a substantial
development not undertaken here.

Thus this file lands the syntax, `VP`/`VNP`, the closure lemmas, `VP ⊆ VNP`,
the permanent family, and the `VP` verifier; the literal statement
`perm ∈ VNP` is left open exactly at the permutation-matrix indicator.  Note
also that `perm ∉ VP` (Valiant's conjecture) is open, and that neither
`VP = VNP` nor `perm ∉ VP` bears directly on `P` versus `NP`; see the module
header.
-/

end PVNP
