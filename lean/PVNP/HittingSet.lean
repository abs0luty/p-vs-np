/-
Hitting sets for affine orbits of sparse polynomials, over the concrete field
`F₃ = Fin 3`.

This file formalises the *statement* of an orbit hitting-set theorem in the
sense of the recent literature (ECCC TR26-283, Bhargava--Sengupta: an explicit
hitting set of size `O(n³ s² d)` for affine orbits of `n`-variate degree-`d`
`s`-sparse polynomials over characteristic zero) and *one small verified
instance* over `F₃`.  The general theorem is not formalised; only the definition
of the notion and an exhaustive finite instance `n = 1`, `d = 1`, `s ≤ 2`,
`p = 3`.

Contents
--------
* `F3`, `fadd`, `fmul`, `fpow`: the field `F₃ = Fin 3` with arithmetic computed
  directly on `Nat` representatives (`Fin` carries no usable algebra instances
  in Lean core), so that everything reduces by kernel computation.
* `Monomial`, `Poly`: an `n`-variate polynomial as a list of
  (exponent vector, coefficient) pairs; `Monomial.deg` (sum of the exponent
  vector), `Poly.degree` (maximum monomial degree), `Poly.sparsity` (length),
  and `Poly.eval` under an assignment `List F3`.
* `AffineMap`, `AffineMap.apply`, `AffineMap.invertible`, `affineImage`: an
  invertible affine substitution `x ↦ a·x + b` and its action on a univariate
  polynomial (expansion via `polyMul`/`powPoly`).
* `affineImage_eval_agree_decide`: on the whole instance family, the expanded
  image evaluates exactly as substitution of the affine map into the original
  polynomial.  This certifies that `affineImage` really is the affine orbit.
* `polyCases`: the complete list of degree-≤-1, sparsity-≤-2 univariate
  polynomials over `F₃` (43 elements), with `poly_mem_of_reasonable` proving
  every such polynomial occurs in it.
* `hitset_univ_decide`, `hitset_two_decide`: exhaustive `decide` checks that
  `H = F₃` (size 3) and `H = {0,1}` (size 2) hit every invertible affine image
  of every nonzero polynomial in the family.
* `hittingSet_Fvals`, `hittingSet_pair`: the corresponding `Prop`-level
  theorems over *all* polynomials of degree ≤ 1 and sparsity ≤ 2.
* `no_vanishing_orbit_hitting`: the literal reading of the task phrase ("every
  polynomial has some affine image that *vanishes* at some `h ∈ H`") is
  **impossible**: the nonzero constant polynomial has no vanishing affine
  image.  The meaningful (and literature-standard) notion is the *non*-vanishing
  one, which is what the theorems above establish.  See the module docstring at
  the end for the precise comparison.

No `sorry`, no `axiom`, no `native_decide`; everything is pure Lean 4 core, and
the instance is discharged by kernel `decide`.
-/
import PVNP.Basic

namespace PVNP

/-! ## The field `F₃ = Fin 3`

`Fin 3` carries no usable `Add`/`Mul` field interface in Lean core, so we define
the operations by hand on `Nat` representatives.  Reduction to `Fin` is by the
proof that the representative is `< 3`. -/

abbrev F3 : Type := Fin 3

/-- `0 : F₃`. -/
def fzero : F3 := ⟨0, by decide⟩
/-- `1 : F₃`. -/
def fone : F3 := ⟨1, by decide⟩
/-- `2 : F₃`. -/
def ftwo : F3 := ⟨2, by decide⟩

/-- Addition in `F₃`, on `Nat` representatives modulo 3. -/
def fadd (a b : F3) : F3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Multiplication in `F₃`, on `Nat` representatives modulo 3. -/
def fmul (a b : F3) : F3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Power in `F₃`. -/
def fpow (a : F3) (e : Nat) : F3 := ⟨a.val ^ e % 3, Nat.mod_lt _ (by decide)⟩

/-- The three field elements, as an explicit list. -/
def Fvals : List F3 := [fzero, fone, ftwo]

/-- Every element of `F₃` is one of `0, 1, 2`. -/
theorem F3_mem (x : F3) : x ∈ Fvals := by
  obtain ⟨v, _⟩ := x
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  simp only [Fvals, fzero, fone, ftwo, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-! ## Polynomials as lists of (exponent vector, coefficient) pairs -/

/-- A monomial: an exponent vector (one entry per variable) and a coefficient. -/
structure Monomial where
  exps : List Nat
  coeff : F3
deriving DecidableEq, Repr

/-- An `n`-variate polynomial, as a list of monomials.  Duplicate exponent
vectors are not merged: the representation is a raw sum of monomials, which is
all evaluation and degree need. -/
abbrev Poly : Type := List Monomial

/-- Sum of a list of naturals. -/
def sumNatL : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNatL xs

@[simp] theorem sumNatL_nil : sumNatL [] = 0 := rfl
@[simp] theorem sumNatL_cons (x : Nat) (xs : List Nat) :
    sumNatL (x :: xs) = x + sumNatL xs := rfl

namespace Monomial

/-- Degree of a monomial: the sum of its exponent vector. -/
def deg (m : Monomial) : Nat := sumNatL m.exps

/-- Evaluate a monomial at an assignment: `coeff · ∏ σ i ^ exps i`.  The
exponent vector and the assignment are zipped; for a well-formed polynomial of
arity `n` the two lists both have length `n`. -/
def eval (m : Monomial) (σ : List F3) : F3 :=
  fmul m.coeff
    (List.foldr (fun p acc => fmul (fpow p.2 p.1) acc) fone (m.exps.zip σ))

end Monomial

/-- Sum of a list of field elements. -/
def sumF : List F3 → F3
  | [] => fzero
  | a :: t => fadd a (sumF t)

namespace Poly

/-- Evaluate a polynomial at an assignment: sum of the monomial evaluations. -/
def eval (p : Poly) (σ : List F3) : F3 :=
  sumF (p.map (fun m => Monomial.eval m σ))

/-- Degree of a polynomial: the maximum monomial degree (`0` for the empty
polynomial). -/
def degree : Poly → Nat
  | [] => 0
  | m :: t => Nat.max m.deg (degree t)

/-- Sparsity of a polynomial: the number of monomials. -/
def sparsity (p : Poly) : Nat := p.length

/-- Computable check that every monomial carries a length-`1` exponent vector
(i.e. the polynomial is genuinely univariate). -/
def expsLen1B (p : Poly) : Bool := p.all (fun m => decide (m.exps.length = 1))

end Poly

/-! ## Affine maps and the affine orbit -/

/-- An affine map `x ↦ a·x + b` on `F₃`. -/
structure AffineMap where
  a : F3
  b : F3
deriving DecidableEq, Repr

/-- Apply an affine map. -/
def AffineMap.apply (A : AffineMap) (x : F3) : F3 := fadd (fmul A.a x) A.b

/-- An affine map is invertible when its linear part is nonzero.  Over the field
`F₃` this is exactly `a = 1` or `a = 2`.  Phrased on the `Nat` representative so
that `Decidable` synthesis is immediate. -/
def AffineMap.invertible (A : AffineMap) : Prop := A.a.val ≠ 0

instance (A : AffineMap) : Decidable A.invertible :=
  inferInstanceAs (Decidable (A.a.val ≠ 0))

/-- The complete list of affine maps `F₃ → F₃` (nine of them). -/
def affineMaps : List AffineMap :=
  Fvals.flatMap (fun a => Fvals.map (fun b => ⟨a, b⟩))

/-- Polynomial multiplication.  Exponent vectors are added componentwise; like
terms are *not* merged.  This is used only on univariate (length-`1`)
exponent vectors, where `zipWith` is exact. -/
def polyMul (p q : Poly) : Poly :=
  p.flatMap (fun mp =>
    q.map (fun mq => ⟨mp.exps.zipWith (· + ·) mq.exps, fmul mp.coeff mq.coeff⟩))

/-- Powers of a polynomial. -/
def powPoly (q : Poly) : Nat → Poly
  | 0 => [⟨[0], fone⟩]
  | n + 1 => polyMul q (powPoly q n)

/-- The polynomial `b + a·X` representing the affine map `A` as a linear
polynomial. -/
def linPoly (A : AffineMap) : Poly := [⟨[0], A.b⟩, ⟨[1], A.a⟩]

/-- The image of a single monomial under substitution `x ↦ a·x + b`:
`coeff · (b + a·X)^deg`. -/
def monomialImage (A : AffineMap) (m : Monomial) : Poly :=
  (powPoly (linPoly A) m.deg).map (fun q => ⟨q.exps, fmul m.coeff q.coeff⟩)

/-- The affine image of a polynomial under substitution `x ↦ a·x + b`: expand
each monomial.  (Univariate; exponent vectors are length `1`.) -/
def affineImage (A : AffineMap) (p : Poly) : Poly :=
  p.flatMap (monomialImage A)

/-- Evaluate a univariate polynomial at a point. -/
def evalAt (p : Poly) (x : F3) : F3 := Poly.eval p [x]

/-! ## The instance family and its complete enumeration

The family is all univariate polynomials of degree `≤ 1` and sparsity `≤ 2`
over `F₃`.  Every monomial has exponent vector `[0]` or `[1]` and an arbitrary
coefficient, giving six monomials; every such polynomial is a list of length
`≤ 2` over those six, giving `1 + 6 + 36 = 43` polynomials. -/

/-- The exponent vectors of degree-≤-1 univariate monomials. -/
def exps01 : List (List Nat) := [[0], [1]]

/-- All monomials occurring in the family: exponent vector `[0]` or `[1]`,
arbitrary coefficient. -/
def monomAll : List Monomial :=
  exps01.flatMap (fun e => Fvals.map (fun c => ⟨e, c⟩))

/-- Every polynomial of degree `≤ 1` and sparsity `≤ 2` over `F₃`, as an
explicit list of length 43. -/
def polyCases : List Poly :=
  [[]] ++ (monomAll.map (fun m => [m]) ++
    monomAll.flatMap (fun m => monomAll.map (fun m' => [m, m'])))

/-- The polynomial `0 + 1·X⁰`, i.e. the constant `1`.  It is the witness that
the "vanishing" reading of a hitting set is impossible. -/
def constOne : Poly := [⟨[0], fone⟩]

/-! ### Completeness of the enumeration -/

/-- A monomial with exponent vector `[0]` or `[1]` belongs to `monomAll`. -/
theorem monom_mem_of_exps {e : List Nat} {c : F3}
    (he : e = [0] ∨ e = [1]) : Monomial.mk e c ∈ monomAll := by
  rcases he with rfl | rfl
  · refine List.mem_flatMap.mpr ⟨[0], ?_, ?_⟩
    · simp [exps01]
    · exact List.mem_map.mpr ⟨c, F3_mem c, rfl⟩
  · refine List.mem_flatMap.mpr ⟨[1], ?_, ?_⟩
    · simp [exps01]
    · exact List.mem_map.mpr ⟨c, F3_mem c, rfl⟩

/-- Every univariate monomial of degree `≤ 1` is in `monomAll`. -/
theorem monom_mem {m : Monomial} (hlen : m.exps.length = 1) (hdeg : m.deg ≤ 1) :
    m ∈ monomAll := by
  obtain ⟨e, c⟩ := m
  cases e with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil =>
      have ha : a ≤ 1 := by
        simpa [Monomial.deg, sumNatL_cons, sumNatL_nil] using hdeg
      have hcases : a = 0 ∨ a = 1 := by omega
      exact monom_mem_of_exps (c := c) (by rcases hcases with h | h <;> simp [h])
    | cons b t' =>
      simp only [List.length_cons] at hlen
      omega

/-- `[]` is in `polyCases`. -/
theorem mem_polyCases_nil : ([] : Poly) ∈ polyCases := by
  simp only [polyCases, List.mem_append]
  left
  simp

/-- A one-term polynomial is in `polyCases`. -/
theorem mem_polyCases_single {a : Monomial} (ha : a ∈ monomAll) : [a] ∈ polyCases := by
  simp only [polyCases, List.mem_append]
  right; left
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

/-- A two-term polynomial is in `polyCases`. -/
theorem mem_polyCases_pair {a b : Monomial} (ha : a ∈ monomAll) (hb : b ∈ monomAll) :
    [a, b] ∈ polyCases := by
  simp only [polyCases, List.mem_append]
  right; right
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

/-- Any list of length `≤ 2` over `monomAll` is in `polyCases`. -/
theorem poly_mem {p : Poly} (hlen : p.length ≤ 2) (hall : ∀ m ∈ p, m ∈ monomAll) :
    p ∈ polyCases := by
  cases p with
  | nil => exact mem_polyCases_nil
  | cons a tl =>
    cases tl with
    | nil => exact mem_polyCases_single (hall a (by simp))
    | cons b rest =>
      cases rest with
      | nil => exact mem_polyCases_pair (hall a (by simp)) (hall b (by simp))
      | cons c t =>
        simp only [List.length_cons] at hlen
        omega

/-- Each monomial of a polynomial has degree at most the degree of the
polynomial. -/
theorem deg_le_degree {p : Poly} {m : Monomial} (hm : m ∈ p) : m.deg ≤ p.degree := by
  induction p with
  | nil => exact absurd hm (by simp)
  | cons a t ih =>
    show m.deg ≤ Nat.max a.deg (Poly.degree t)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

/-- The family predicate: univariate, degree `≤ 1`, sparsity `≤ 2`.  Stated as
an `abbrev` so instance search unfolds it for `Decidable`. -/
abbrev Reasonable (p : Poly) : Prop :=
  p.expsLen1B = true ∧ p.degree ≤ 1 ∧ p.sparsity ≤ 2

/-- Every reasonable polynomial occurs in `polyCases`. -/
theorem poly_mem_of_reasonable {p : Poly} (h : Reasonable p) : p ∈ polyCases := by
  obtain ⟨hexp, hdeg, hsp⟩ := h
  refine poly_mem ?_ ?_
  · simpa [Poly.sparsity] using hsp
  · intro m hm
    have hlen : m.exps.length = 1 :=
      of_decide_eq_true ((List.all_eq_true.mp hexp) m hm)
    have hdle : m.deg ≤ 1 := Nat.le_trans (deg_le_degree hm) hdeg
    exact monom_mem hlen hdle

/-! ## Decision procedures -/

/-- `p` is nonzero at `x` (as a decidable `Bool`). -/
def nzB (p : Poly) (x : F3) : Bool := decide (evalAt p x ≠ fzero)

/-- `p` is not the zero function on `F₃`.  For the degree-≤-1 family this is
equivalent to being a nonzero polynomial. -/
def nonzeroB (p : Poly) : Bool := nzB p fzero || nzB p fone || nzB p ftwo

/-- `H` hits the affine orbit of `p`: every invertible affine image of `p` is
nonzero somewhere on `H`. -/
def hitsAll (H : List F3) (p : Poly) : Bool :=
  affineMaps.all (fun A =>
    !(decide (A.invertible)) || H.any (fun x => nzB (affineImage A p) x))

/-- `H` is a hitting set for the whole enumerated family, as a `Bool`. -/
def hitsetOK (H : List F3) : Bool :=
  polyCases.all (fun p => !(nonzeroB p) || hitsAll H p)

/-! ## The verified instance -/

/-- Exhaustive check: `H = F₃` (all three points) is a hitting set for the
family.  Kernel `decide`, no native code. -/
theorem hitset_univ_decide : hitsetOK Fvals = true := by decide

/-- Exhaustive check: the two-point set `{0, 1}` is already a hitting set. -/
theorem hitset_two_decide : hitsetOK [fzero, fone] = true := by decide

/-- Exhaustive check that `affineImage` really is substitution: on the whole
family, evaluating the expanded image at `x` agrees with evaluating the original
polynomial at `A.apply x`. -/
theorem affineImage_eval_agree_decide :
    polyCases.all (fun p =>
      affineMaps.all (fun A =>
        Fvals.all (fun x =>
          decide (evalAt (affineImage A p) x = Poly.eval p [AffineMap.apply A x])))) = true := by
  decide

/-- Every affine map is in `affineMaps`. -/
theorem A_mem (A : AffineMap) : A ∈ affineMaps := by
  obtain ⟨a, b⟩ := A
  exact List.mem_flatMap.mpr ⟨a, F3_mem a, List.mem_map.mpr ⟨b, F3_mem b, rfl⟩⟩

/-- Auxiliary: turn a passing `Bool` hitting check into the `Prop` statement on
the enumerated family. -/
theorem hitset_of_decide {H : List F3} (hOK : hitsetOK H = true)
    {p : Poly} (hp : p ∈ polyCases) (hnz : nonzeroB p = true)
    {A : AffineMap} (hA : A ∈ affineMaps) (hinv : A.invertible) :
    ∃ x ∈ H, evalAt (affineImage A p) x ≠ fzero := by
  have h1 : (!(nonzeroB p) || hitsAll H p) = true :=
    (List.all_eq_true.mp hOK) p hp
  rw [hnz, Bool.not_true, Bool.false_or] at h1
  have h2 : (!(decide (A.invertible)) || H.any (fun x => nzB (affineImage A p) x)) =
      true :=
    (List.all_eq_true.mp h1) A hA
  have hdec : decide (A.invertible) = true := by simp [hinv]
  rw [hdec, Bool.not_true, Bool.false_or] at h2
  obtain ⟨x, hx, hxz⟩ := List.any_eq_true.mp h2
  exact ⟨x, hx, of_decide_eq_true hxz⟩

/-- **Main instance, `H = F₃`.**  Every nonzero univariate polynomial over `F₃`
of degree `≤ 1` and sparsity `≤ 2` has the property that each of its invertible
affine images is nonzero somewhere on `F₃`.  Equivalently, `F₃` is a hitting
set for the family of affine images. -/
theorem hittingSet_Fvals :
    ∀ p : Poly, Reasonable p → nonzeroB p = true →
      ∀ A : AffineMap, A.invertible →
        ∃ x ∈ Fvals, evalAt (affineImage A p) x ≠ fzero := by
  intro p hp hnz A hinv
  exact hitset_of_decide hitset_univ_decide (poly_mem_of_reasonable hp) hnz
    (A_mem A) hinv

/-- **Main instance, `H = {0,1}`.**  The two-point set `{0,1} ⊆ F₃` is already a
hitting set for the family. -/
theorem hittingSet_pair :
    ∀ p : Poly, Reasonable p → nonzeroB p = true →
      ∀ A : AffineMap, A.invertible →
        ∃ x ∈ [fzero, fone], evalAt (affineImage A p) x ≠ fzero := by
  intro p hp hnz A hinv
  exact hitset_of_decide hitset_two_decide (poly_mem_of_reasonable hp) hnz
    (A_mem A) hinv

/-- Sanity check that the `Bool` test is not vacuous: the empty set is **not** a
hitting set (there are nonzero polynomials in the family, e.g. `X`). -/
theorem hitset_empty_fails : hitsetOK [] = false := by decide

/-- Tightness: no singleton `{x}` is a hitting set.  A linear image can be
shifted to vanish at the single point of `H`.  Together with `hitset_two_decide`
this pins the minimum size in this instance at exactly `2`. -/
theorem hitset_singletons_fail : Fvals.all (fun x => !(hitsetOK [x])) = true := by
  decide

/-! ## The two readings of "hitting set"

The task phrase "every polynomial in the family has some affine image that
*vanishes* at some `h ∈ H` is the negation of the standard notion below.  It is
**impossible** for any `H`: the nonzero constant polynomial has no vanishing
affine image.  We record both the standard definition and the impossibility of
the literal one. -/

/-- The standard (literature) notion: `H` is an affine-orbit hitting set when
every nonzero polynomial in the family has every invertible affine image nonzero
somewhere on `H`. -/
def IsAffineOrbitHittingSet (H : List F3) : Prop :=
  ∀ p : Poly, Reasonable p → nonzeroB p = true →
    ∀ A : AffineMap, A.invertible →
      ∃ x ∈ H, evalAt (affineImage A p) x ≠ fzero

/-- The literal (vanishing) reading: every nonzero polynomial has some invertible
affine image that vanishes at some point of `H`. -/
def VanishingOrbitHitting (H : List F3) : Prop :=
  ∀ p : Poly, Reasonable p → nonzeroB p = true →
    ∃ A : AffineMap, A.invertible ∧ ∃ x, x ∈ H ∧
      evalAt (affineImage A p) x = fzero

/-- `F₃` is an affine-orbit hitting set in the standard sense. -/
theorem Fvals_isAffineOrbitHittingSet : IsAffineOrbitHittingSet Fvals :=
  hittingSet_Fvals

/-- Every affine image of the constant `1` is `1` everywhere, so it never
vanishes on `F₃`. -/
theorem constOne_image_ne_decide :
    affineMaps.all (fun A =>
      Fvals.all (fun x =>
        decide (evalAt (affineImage A constOne) x ≠ fzero))) = true := by
  decide

/-- Pointwise form of `constOne_image_ne_decide`. -/
theorem constOne_image_ne (A : AffineMap) (x : F3) :
    evalAt (affineImage A constOne) x ≠ fzero := by
  have h := List.all_eq_true.mp constOne_image_ne_decide A (A_mem A)
  exact of_decide_eq_true ((List.all_eq_true.mp h) x (F3_mem x))

/-- `constOne` is a reasonable, nonzero polynomial. -/
theorem constOne_reasonable : Reasonable constOne := by decide

theorem constOne_nonzero : nonzeroB constOne = true := by decide

/-- **The literal "vanishing" notion is vacuous.**  No set `H` whatsoever can
satisfy it, because the nonzero constant `1` has no vanishing affine image. -/
theorem no_vanishing_orbit_hitting (H : List F3) : ¬ VanishingOrbitHitting H := by
  intro hV
  obtain ⟨A, _, x, _, hx0⟩ := hV constOne constOne_reasonable constOne_nonzero
  exact constOne_image_ne A x hx0

/-- Consequently there is no `H` satisfying the literal reading. -/
theorem not_exists_vanishing_orbit_hitting :
    ¬ ∃ H : List F3, VanishingOrbitHitting H :=
  fun ⟨H, hH⟩ => no_vanishing_orbit_hitting H hH

/-! ## What this does and does not establish

The general theorem (ECCC TR26-283, Bhargava--Sengupta) produces, for every
`n, d, s`, an explicit set `H ⊆ F^n` of size `O(n³ s² d)` that hits the affine
orbit of every nonzero `n`-variate degree-`d` `s`-sparse polynomial over a
characteristic-zero field.  What is formalised here is:

* the *definitions* (`Poly`, `degree`, `sparsity`, `eval`, `affineImage`,
  `IsAffineOrbitHittingSet`), for arbitrary `n` at the level of exponent
  vectors but with `affineImage` specialised to `n = 1`;
* *one instance*: `n = 1`, `d = 1`, `s ≤ 2`, `p = 3`, with `H = F₃` (size 3)
  and `H = {0,1}` (size 2), checked exhaustively by kernel `decide`;
* the observation that the literal "vanishing" reading is unsatisfiable.

It does **not** prove the `O(n³ s² d)` bound, the construction of the hitting
set, or the theorem for characteristic zero / arbitrary `n, d, s`.  Scaling up
would require (i) the explicit hitting-set construction and its size analysis,
which is a number-theoretic/algebraic argument over `ℚ` or a large-characteristic
field, (ii) a field with a usable algebra hierarchy (Mathlib's `Field`, or a
substantially larger hand-rolled development) to reason about polynomial
identities rather than `decide` a finite enumeration, and (iii) a non-enumerative
argument (the finite check is `43 × 9 × 3` here and grows as
`(p·(d+1))^s · |GL| · |H|`, infeasible beyond tiny parameters).  `n = 1` also
makes the bound `O(n³ s² d)` numerically loose (`8` versus the actual optimum
`2`), so this instance validates the *notion*, not the *bound*.
-/

end PVNP

/-! ## Axiom footprints -/

#print axioms PVNP.hitset_univ_decide
#print axioms PVNP.hitset_two_decide
#print axioms PVNP.affineImage_eval_agree_decide
#print axioms PVNP.hittingSet_Fvals
#print axioms PVNP.hittingSet_pair
#print axioms PVNP.no_vanishing_orbit_hitting
#print axioms PVNP.Fvals_isAffineOrbitHittingSet
#print axioms PVNP.hitset_empty_fails
#print axioms PVNP.hitset_singletons_fail
