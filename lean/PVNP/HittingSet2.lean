/-
Hitting sets for affine orbits of sparse polynomials, bivariate instance.

This file extends `PVNP/HittingSet.lean` from `n = 1` to `n = 2` over
`F₃ = Fin 3`.  The family is all *bivariate* polynomials of total degree `≤ 1`
and sparsity `≤ 2`; a polynomial is again a raw list of (exponent vector,
coefficient) monomials, and `affineImage2` is the expanded affine substitution
`x ↦ A x + b` with `A` a `2 × 2` matrix.

Contents
--------
* `Point2`, `allPoints2`: the nine points of `F₃²`.
* `AffineMap2`: an affine map `x ↦ A x + b` (two rows, a translation), its
  determinant, and invertibility (`det ≠ 0`), together with the enumeration
  `affineMaps2` (all `3⁶ = 729` maps) and `glAffine2` (the `432 = 48 · 9`
  invertible maps).
* `powPoly2`, `linForm2`, `productForms`, `monomialImage2`, `affineImage2`:
  expansion of each monomial under the substitution, using `[0,0]`-indexed
  constants so that bivariate exponent vectors stay length `2`.
* `monomAll2` (9 monomials), `polyCases2` (91 polynomials), and the completeness
  theorem `poly_mem_of_reasonable2`: every at-most-two-term bivariate polynomial
  of degree `≤ 1` occurs in the enumeration.
* `hitset2_triple_decide`, `hittingSet2_triple`: the three-point set
  `{(0,0),(1,0),(0,1)}` is a non-vanishing affine-orbit hitting set.
* `no_smaller_hittingSet`: *no* set with at most two points is a hitting set;
  the exhaustive witness search `small_subsets_fail_decide` is discharged by
  kernel `decide`.  Hence the minimum size in this instance is exactly `3`.

The proof of minimality uses `X = X₀` as the failing polynomial: for every
candidate `H` of size `≤ 2` there is an invertible affine map whose image of `X`
vanishes at every point of `H` (equivalently, `H` is contained in an affine
line, the zero set of a nonzero affine-linear function).

No `sorry`, no `axiom`, no `native_decide`; everything is Lean 4 core and the
finite statements are discharged by kernel `decide`.
-/
import PVNP.HittingSet

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace PVNP

/-! ## The plane `F₃²` -/

/-- A point of `F₃²`. -/
abbrev Point2 : Type := F3 × F3

/-- A point as the assignment list consumed by `Poly.eval`. -/
def Point2.toList (x : Point2) : List F3 := [x.1, x.2]

/-- The nine points of the plane, in lexicographic order. -/
def allPoints2 : List Point2 :=
  Fvals.flatMap (fun x => Fvals.map (fun y => (x, y)))

/-- Every point of `F₃²` occurs in `allPoints2`. -/
theorem point2_mem (x : Point2) : x ∈ allPoints2 := by
  obtain ⟨a, b⟩ := x
  exact List.mem_flatMap.mpr ⟨a, F3_mem a, List.mem_map.mpr ⟨b, F3_mem b, rfl⟩⟩

theorem allPoints2_length : allPoints2.length = 9 := by decide

/-! ## The remaining field operations -/

/-- Negation in `F₃`. -/
def fneg (a : F3) : F3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Subtraction in `F₃`. -/
def fsub (a b : F3) : F3 := fadd a (fneg b)

/-! ### Kernel-friendly field operations

`fadd`/`fmul` use `Nat` representatives modulo `3`, which is fine for the
definitions but makes kernel reduction of the finite checks expensive.  The
`F`-suffixed variants below use pattern matching on the representative.  The
lemmas `faddF_is_fadd`, `fmulF_is_fmul`, `fpowF_zero`, `fpowF_one` certify that
they compute the same field operations; the finite checks are run with the fast
versions. -/

/-- Addition in `F₃` by case analysis (equal to `fadd`). -/
def faddF (a b : F3) : F3 :=
  match a.val with
  | 0 => b
  | 1 =>
    match b.val with
    | 0 => fone
    | 1 => ftwo
    | _ => fzero
  | _ =>
    match b.val with
    | 0 => ftwo
    | 1 => fzero
    | _ => fone

/-- Multiplication in `F₃` by case analysis (equal to `fmul`). -/
def fmulF (a b : F3) : F3 :=
  match a.val with
  | 0 => fzero
  | 1 => b
  | _ =>
    match b.val with
    | 0 => fzero
    | 1 => ftwo
    | _ => fone

/-- Powers in `F₃` by repeated fast multiplication. -/
def fpowF (a : F3) : Nat → F3
  | 0 => fone
  | n + 1 => fmulF a (fpowF a n)

/-- Sum of a list of field elements. -/
def sumFF : List F3 → F3
  | [] => fzero
  | a :: t => faddF a (sumFF t)

namespace MonomialF

/-- Evaluate a monomial with the fast field operations. -/
def eval (m : Monomial) (σ : List F3) : F3 :=
  fmulF m.coeff
    (List.foldr (fun p acc => fmulF (fpowF p.2 p.1) acc) fone (m.exps.zip σ))

end MonomialF

namespace PolyF

/-- Evaluate a polynomial with the fast field operations. -/
def eval (p : Poly) (σ : List F3) : F3 :=
  sumFF (p.map (fun m => MonomialF.eval m σ))

end PolyF

/-! ## Affine maps of the plane -/

/-- An affine map `x ↦ A x + b` of `F₃²`, stored by its four matrix entries and
two translation entries. -/
structure AffineMap2 where
  a00 : F3
  a01 : F3
  a10 : F3
  a11 : F3
  b0 : F3
  b1 : F3
deriving DecidableEq, Repr

namespace AffineMap2

/-- Apply the affine map to a point. -/
def apply (A : AffineMap2) (x0 x1 : F3) : Point2 :=
  (fadd (fadd (fmul A.a00 x0) (fmul A.a01 x1)) A.b0,
   fadd (fadd (fmul A.a10 x0) (fmul A.a11 x1)) A.b1)

/-- Apply the affine map to a point, as a point. -/
def applyPoint (A : AffineMap2) (x : Point2) : Point2 := A.apply x.1 x.2

/-- Determinant of the linear part. -/
def det (A : AffineMap2) : F3 :=
  fsub (fmul A.a00 A.a11) (fmul A.a01 A.a10)

/-- Invertibility: the linear part has nonzero determinant.  Phrased on the `Nat`
representative so that `Decidable` synthesis is immediate. -/
def invertible (A : AffineMap2) : Prop := A.det.val ≠ 0

end AffineMap2

instance (A : AffineMap2) : Decidable A.invertible :=
  inferInstanceAs (Decidable (A.det.val ≠ 0))

/-- The complete list of affine maps `F₃² → F₃²` (all `3⁶ = 729`). -/
def affineMaps2 : List AffineMap2 :=
  Fvals.flatMap (fun a00 =>
    Fvals.flatMap (fun a01 =>
      Fvals.flatMap (fun a10 =>
        Fvals.flatMap (fun a11 =>
          Fvals.flatMap (fun b0 =>
            Fvals.map (fun b1 => ⟨a00, a01, a10, a11, b0, b1⟩))))))

/-- Every affine map occurs in `affineMaps2`. -/
theorem A_mem2 (A : AffineMap2) : A ∈ affineMaps2 := by
  obtain ⟨a00, a01, a10, a11, b0, b1⟩ := A
  exact List.mem_flatMap.mpr ⟨a00, F3_mem a00,
    List.mem_flatMap.mpr ⟨a01, F3_mem a01,
      List.mem_flatMap.mpr ⟨a10, F3_mem a10,
        List.mem_flatMap.mpr ⟨a11, F3_mem a11,
          List.mem_flatMap.mpr ⟨b0, F3_mem b0,
            List.mem_map.mpr ⟨b1, F3_mem b1, rfl⟩⟩⟩⟩⟩⟩

/-- The invertible affine maps: `48 · 9 = 432` of them. -/
def glAffine2 : List AffineMap2 :=
  affineMaps2.filter (fun A => decide A.invertible)

/-- Membership in `glAffine2` gives invertibility. -/
theorem glAffine2_invertible {A : AffineMap2} (h : A ∈ glAffine2) : A.invertible :=
  of_decide_eq_true (List.mem_filter.mp h).2

/-- There are `48` invertible linear maps and `432` invertible affine maps. -/
theorem glAffine2_length : glAffine2.length = 432 := by decide

/-- The affine maps with zero translation, i.e. the `2 × 2` matrices. -/
def linMaps2 : List AffineMap2 :=
  affineMaps2.filter (fun A => decide (A.b0 = fzero ∧ A.b1 = fzero))

theorem linMaps2_length : linMaps2.length = 81 := by decide

/-- The invertible matrices among them. -/
def glLin2 : List AffineMap2 :=
  linMaps2.filter (fun A => decide A.invertible)

/-- `GL(2, F₃)` has `48 = (9 - 1)(9 - 3)` elements. -/
theorem glLin2_length : glLin2.length = 48 := by decide

/-! ## Expansion of a monomial under an affine substitution

For a monomial `c · ∏ᵢ Xᵢ^{eᵢ}`, the substituted monomial is
`c · ∏ᵢ (bᵢ + ∑ⱼ aᵢⱼ Xⱼ)^{eᵢ}`.  The product is expanded with `polyMul`; the
constant polynomial uses exponent vector `[0,0]` so that bivariate exponent
vectors are preserved. -/

/-- The constant polynomial `1` in two variables. -/
def one2 : Poly := [⟨[0, 0], fone⟩]

/-- Polynomial multiplication with the fast coefficient multiplication. -/
def polyMulF (p q : Poly) : Poly :=
  p.flatMap (fun mp =>
    q.map (fun mq => ⟨mp.exps.zipWith (· + ·) mq.exps, fmulF mp.coeff mq.coeff⟩))

/-- Powers of a bivariate polynomial. -/
def powPoly2 (q : Poly) : Nat → Poly
  | 0 => one2
  | n + 1 => polyMulF q (powPoly2 q n)

/-- The `i`-th row of the affine map, as a linear polynomial
`bᵢ + aᵢ₀ X₀ + aᵢ₁ X₁`. -/
def linForm2 (A : AffineMap2) : Nat → Poly
  | 0 => [⟨[0, 0], A.b0⟩, ⟨[1, 0], A.a00⟩, ⟨[0, 1], A.a01⟩]
  | 1 => [⟨[0, 0], A.b1⟩, ⟨[1, 0], A.a10⟩, ⟨[0, 1], A.a11⟩]
  | _ => one2

/-- `∏ᵢ (linForm2 A i)^{esᵢ}`, accumulated with the variable index `i`.  The
exponent cases `0` and `1` avoid the general power machinery: a zero exponent is
dropped and an exponent one contributes a single linear form. -/
def productFormsAux (A : AffineMap2) : Nat → List Nat → Poly
  | _, [] => one2
  | i, e :: es =>
      let rest := productFormsAux A (i + 1) es
      match e with
      | 0 => rest
      | 1 => polyMulF (linForm2 A i) rest
      | _ => polyMulF (powPoly2 (linForm2 A i) e) rest

/-- The substituted linear monomial `∏ᵢ (linForm2 A i)^{esᵢ}`. -/
def productForms (A : AffineMap2) (es : List Nat) : Poly :=
  productFormsAux A 0 es

/-- The expanded image of a single monomial under the affine substitution. -/
def monomialImage2 (A : AffineMap2) (m : Monomial) : Poly :=
  (productForms A m.exps).map (fun q => ⟨q.exps, fmulF m.coeff q.coeff⟩)

/-- The expanded affine image of a polynomial: expand each monomial. -/
def affineImage2 (A : AffineMap2) (p : Poly) : Poly :=
  p.flatMap (monomialImage2 A)

/-- Evaluate a polynomial at a point of the plane. -/
def evalAt2 (p : Poly) (x : Point2) : F3 := PolyF.eval p x.toList

/-! ## The instance family and its complete enumeration

Every bivariate monomial of degree `≤ 1` has exponent vector `(0,0)`, `(1,0)` or
`(0,1)`; with three coefficients this gives nine monomials.  A polynomial of
sparsity `≤ 2` is a list of length `≤ 2` over them, giving `1 + 9 + 81 = 91`
polynomials. -/

/-- The exponent vectors of degree-`≤ 1` bivariate monomials. -/
def expsLin2 : List (List Nat) := [[0, 0], [1, 0], [0, 1]]

/-- All monomials occurring in the family. -/
def monomAll2 : List Monomial :=
  expsLin2.flatMap (fun e => Fvals.map (fun c => ⟨e, c⟩))

/-- Every bivariate polynomial of degree `≤ 1` and sparsity `≤ 2` over `F₃`. -/
def polyCases2 : List Poly :=
  [[]] ++ (monomAll2.map (fun m => [m]) ++
    monomAll2.flatMap (fun m => monomAll2.map (fun m' => [m, m'])))

/-- Computable check that every monomial carries a length-`2` exponent vector
(i.e. the polynomial is genuinely bivariate). -/
def expsLen2B (p : Poly) : Bool := p.all (fun m => decide (m.exps.length = 2))

/-- The family predicate: bivariate, degree `≤ 1`, sparsity `≤ 2`. -/
abbrev Reasonable2 (p : Poly) : Prop :=
  expsLen2B p = true ∧ p.degree ≤ 1 ∧ p.sparsity ≤ 2

theorem monomAll2_length : monomAll2.length = 9 := by decide

theorem polyCases2_length : polyCases2.length = 91 := by decide

theorem affineMaps2_length : affineMaps2.length = 729 := by decide

/-! ### The fast field operations compute the field operations

These are exhaustive checks over the three field elements. -/

theorem faddF_is_fadd :
    Fvals.all (fun a => Fvals.all (fun b => decide (faddF a b = fadd a b))) = true := by
  decide

theorem fmulF_is_fmul :
    Fvals.all (fun a => Fvals.all (fun b => decide (fmulF a b = fmul a b))) = true := by
  decide

theorem fpowF_zero : Fvals.all (fun a => decide (fpowF a 0 = fpow a 0)) = true := by
  decide

theorem fpowF_one : Fvals.all (fun a => decide (fpowF a 1 = fpow a 1)) = true := by
  decide

/-- The fast evaluator agrees with the standard evaluator on the whole family. -/
theorem evalF_eq_eval_decide :
    polyCases2.all (fun p =>
      allPoints2.all (fun x =>
        decide (PolyF.eval p x.toList = Poly.eval p x.toList))) = true := by
  decide

/-! ### Completeness of the enumeration -/

/-- A monomial with exponent vector `[0,0]`, `[1,0]` or `[0,1]` belongs to
`monomAll2`. -/
theorem monom2_mem_of_exps {e : List Nat} {c : F3}
    (he : e = [0, 0] ∨ e = [1, 0] ∨ e = [0, 1]) : Monomial.mk e c ∈ monomAll2 := by
  rcases he with rfl | rfl | rfl
  · refine List.mem_flatMap.mpr ⟨[0, 0], ?_, ?_⟩
    · simp [expsLin2]
    · exact List.mem_map.mpr ⟨c, F3_mem c, rfl⟩
  · refine List.mem_flatMap.mpr ⟨[1, 0], ?_, ?_⟩
    · simp [expsLin2]
    · exact List.mem_map.mpr ⟨c, F3_mem c, rfl⟩
  · refine List.mem_flatMap.mpr ⟨[0, 1], ?_, ?_⟩
    · simp [expsLin2]
    · exact List.mem_map.mpr ⟨c, F3_mem c, rfl⟩

/-- Every bivariate monomial of degree `≤ 1` is in `monomAll2`. -/
theorem monom_mem2 {m : Monomial} (hlen : m.exps.length = 2) (hdeg : m.deg ≤ 1) :
    m ∈ monomAll2 := by
  obtain ⟨e, c⟩ := m
  cases e with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      cases t' with
      | nil =>
        have hle : a + b ≤ 1 := by
          simpa [Monomial.deg] using hdeg
        have ha : a = 0 ∨ a = 1 := by omega
        have hb : b = 0 ∨ b = 1 := by omega
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact monom2_mem_of_exps (Or.inl rfl)
        · exact monom2_mem_of_exps (Or.inr (Or.inr rfl))
        · exact monom2_mem_of_exps (Or.inr (Or.inl rfl))
        · omega
      | cons c' t'' => simp at hlen

/-- `[]` is in `polyCases2`. -/
theorem mem_polyCases2_nil : ([] : Poly) ∈ polyCases2 := by
  simp only [polyCases2, List.mem_append]
  left
  simp

/-- A one-term polynomial is in `polyCases2`. -/
theorem mem_polyCases2_single {a : Monomial} (ha : a ∈ monomAll2) :
    [a] ∈ polyCases2 := by
  simp only [polyCases2, List.mem_append]
  right; left
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

/-- A two-term polynomial is in `polyCases2`. -/
theorem mem_polyCases2_pair {a b : Monomial} (ha : a ∈ monomAll2) (hb : b ∈ monomAll2) :
    [a, b] ∈ polyCases2 := by
  simp only [polyCases2, List.mem_append]
  right; right
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

/-- Any list of length `≤ 2` over `monomAll2` is in `polyCases2`. -/
theorem poly_mem2 {p : Poly} (hlen : p.length ≤ 2) (hall : ∀ m ∈ p, m ∈ monomAll2) :
    p ∈ polyCases2 := by
  cases p with
  | nil => exact mem_polyCases2_nil
  | cons a tl =>
    cases tl with
    | nil => exact mem_polyCases2_single (hall a (by simp))
    | cons b rest =>
      cases rest with
      | nil => exact mem_polyCases2_pair (hall a (by simp)) (hall b (by simp))
      | cons c t =>
        simp only [List.length_cons] at hlen
        omega

/-- Every reasonable bivariate polynomial occurs in `polyCases2`. -/
theorem poly_mem_of_reasonable2 {p : Poly} (h : Reasonable2 p) : p ∈ polyCases2 := by
  obtain ⟨hexp, hdeg, hsp⟩ := h
  refine poly_mem2 ?_ ?_
  · simpa [Poly.sparsity] using hsp
  · intro m hm
    have hlen : m.exps.length = 2 :=
      of_decide_eq_true ((List.all_eq_true.mp hexp) m hm)
    have hdle : m.deg ≤ 1 := Nat.le_trans (deg_le_degree hm) hdeg
    exact monom_mem2 hlen hdle

/-- Every monomial of a reasonable bivariate polynomial is a family monomial. -/
theorem monoms_of_reasonable2 {p : Poly} (h : Reasonable2 p) :
    ∀ m ∈ p, m ∈ monomAll2 := by
  obtain ⟨hexp, hdeg, _⟩ := h
  intro m hm
  have hlen : m.exps.length = 2 :=
    of_decide_eq_true ((List.all_eq_true.mp hexp) m hm)
  have hdle : m.deg ≤ 1 := Nat.le_trans (deg_le_degree hm) hdeg
  exact monom_mem2 hlen hdle

/-! ## Decision procedures -/

/-- `p` is nonzero at `x` (as a decidable `Bool`). -/
def nzB2 (p : Poly) (x : Point2) : Bool := decide (evalAt2 p x ≠ fzero)

/-- `p` is not the zero function on `F₃²`.  For the degree-`≤ 1` family this is
equivalent to being a nonzero polynomial. -/
def nonzeroB2 (p : Poly) : Bool := allPoints2.any (fun x => nzB2 p x)

/-- `p` is nonzero at a point, evaluated directly (no expansion). -/
def nzPoint (p : Poly) (y : Point2) : Bool := decide (PolyF.eval p y.toList ≠ fzero)

/-- `H` hits the affine orbit of `p`: every invertible affine image of `p` is
nonzero somewhere on `H`.  This is tested on the image of the points of `H`
under the affine map (the equivalent form of the substitution test; the
equivalence is certified by `affineImage2_eval_agree_decide`), which avoids
expanding a polynomial in the inner loop. -/
def hitsAll2 (H : List Point2) (p : Poly) : Bool :=
  glAffine2.all (fun A => H.any (fun x => nzPoint p (A.applyPoint x)))

/-- `H` is a hitting set for the whole enumerated family, as a `Bool`. -/
def hitsetOK2 (H : List Point2) : Bool :=
  polyCases2.all (fun p => !(nonzeroB2 p) || hitsAll2 H p)

/-! ## The verified instance -/

/-- The three points `(0,0)`, `(1,0)`, `(0,1)`: an affine basis of the plane. -/
def hitTriple : List Point2 := [(fzero, fzero), (fone, fzero), (fzero, fone)]

theorem hitTriple_length : hitTriple.length = 3 := by decide

/-- Exhaustive check: the three-point affine basis `{(0,0),(1,0),(0,1)}` is a
hitting set. -/
theorem hitset2_triple_decide : hitsetOK2 hitTriple = true := by decide

/-- Exhaustive check: the empty set is not a hitting set. -/
theorem hitset2_empty_fails : hitsetOK2 [] = false := by decide

/-! ### The substitution identity for a single monomial

`affineImage2` expands each monomial.  The identity
`eval (monomialImage2 A m) x = eval m (A x + b)` is checked exhaustively on the
nine family monomials, the `432` invertible affine maps and the nine points.
It is then lifted to polynomials by additivity, so the polynomial-level
identity needs no enumeration. -/

theorem monomImage2_eval_agree_decide :
    monomAll2.all (fun m =>
      (glAffine2.map (fun A => (monomialImage2 A m, A))).all (fun pair =>
        allPoints2.all (fun x =>
          decide (PolyF.eval pair.1 x.toList =
            MonomialF.eval m (pair.2.applyPoint x).toList)))) = true := by
  decide

/-- Pointwise substitution identity for a family monomial. -/
theorem monomImage2_eval_agree {m : Monomial} (hm : m ∈ monomAll2)
    {A : AffineMap2} (hA : A ∈ glAffine2) {x : Point2} (hx : x ∈ allPoints2) :
    PolyF.eval (monomialImage2 A m) x.toList =
      MonomialF.eval m (A.applyPoint x).toList := by
  have h1 := (List.all_eq_true.mp monomImage2_eval_agree_decide) m hm
  have h2 := (List.all_eq_true.mp h1) (monomialImage2 A m, A)
    (List.mem_map.mpr ⟨A, hA, rfl⟩)
  exact of_decide_eq_true ((List.all_eq_true.mp h2) x hx)

/-! ### Additivity of the evaluator -/

theorem faddF_assoc : ∀ a b c : F3, faddF (faddF a b) c = faddF a (faddF b c) := by
  decide

theorem faddF_zero : ∀ a : F3, faddF fzero a = a := by
  decide

theorem sumFF_append : ∀ a b : List F3, sumFF (a ++ b) = faddF (sumFF a) (sumFF b)
  | [], b => by simp [sumFF, faddF_zero]
  | x :: t, b => by
      simp only [List.cons_append, sumFF, sumFF_append t b]
      exact (faddF_assoc x (sumFF t) (sumFF b)).symm

/-- Evaluation of a concatenation of polynomials. -/
theorem polyF_eval_append (p q : Poly) (σ : List F3) :
    PolyF.eval (p ++ q) σ = faddF (PolyF.eval p σ) (PolyF.eval q σ) := by
  simp only [PolyF.eval, List.map_append, sumFF_append]

/-- Evaluation of a `flatMap` of polynomials. -/
theorem polyF_eval_flatMap (p : Poly) (f : Monomial → Poly) (σ : List F3) :
    PolyF.eval (p.flatMap f) σ = sumFF (p.map (fun m => PolyF.eval (f m) σ)) := by
  induction p with
  | nil => simp [PolyF.eval, sumFF]
  | cons m t ih =>
      rw [List.flatMap_cons, polyF_eval_append, ih]
      rfl

/-- Sums of pointwise equal lists of field elements agree. -/
theorem sumFF_map_congr {p : Poly} {f g : Monomial → F3}
    (h : ∀ m ∈ p, f m = g m) : sumFF (p.map f) = sumFF (p.map g) := by
  induction p with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, sumFF]
      rw [h a (by simp), ih (fun m hm => h m (by simp [hm]))]

/-- The substitution identity for polynomials: the expanded affine image of `p`
evaluates exactly as `p` at the mapped point. -/
theorem affineImage2_eval_agree {p : Poly} (hp : ∀ m ∈ p, m ∈ monomAll2)
    {A : AffineMap2} (hA : A ∈ glAffine2) (x : Point2) :
    evalAt2 (affineImage2 A p) x = PolyF.eval p (A.applyPoint x).toList := by
  rw [evalAt2, affineImage2, polyF_eval_flatMap]
  show sumFF (p.map (fun m => PolyF.eval (monomialImage2 A m) x.toList))
      = sumFF (p.map (fun m => MonomialF.eval m (A.applyPoint x).toList))
  exact sumFF_map_congr (fun m hm => monomImage2_eval_agree (hp m hm) hA (point2_mem x))

/-- Auxiliary: turn a passing `Bool` hitting check into the `Prop` statement on
the enumerated family. -/
theorem hitset2_of_decide {H : List Point2} (hOK : hitsetOK2 H = true)
    {p : Poly} (hp : Reasonable2 p) (hnz : nonzeroB2 p = true)
    {A : AffineMap2} (hA : A ∈ affineMaps2) (hinv : A.invertible) :
    ∃ x ∈ H, evalAt2 (affineImage2 A p) x ≠ fzero := by
  have h1 : (!(nonzeroB2 p) || hitsAll2 H p) = true :=
    (List.all_eq_true.mp hOK) p (poly_mem_of_reasonable2 hp)
  rw [hnz, Bool.not_true, Bool.false_or] at h1
  have hAg : A ∈ glAffine2 := List.mem_filter.mpr ⟨hA, by simp [hinv]⟩
  have h2 : H.any (fun x => nzPoint p (A.applyPoint x)) = true :=
    (List.all_eq_true.mp h1) A hAg
  obtain ⟨x, hx, hxz⟩ := List.any_eq_true.mp h2
  -- `hxz : nzPoint p (A.applyPoint x) = true`, i.e. `p` is nonzero at the image
  -- of `x`; the expanded image agrees with that by the substitution lemma.
  have hsub := affineImage2_eval_agree (monoms_of_reasonable2 hp) hAg x
  have hne : PolyF.eval p (A.applyPoint x).toList ≠ fzero := of_decide_eq_true hxz
  exact ⟨x, hx, by rw [hsub]; exact hne⟩

/-- The standard (non-vanishing) affine-orbit hitting-set notion for the
bivariate family. -/
def IsAffineOrbitHittingSet2 (H : List Point2) : Prop :=
  ∀ p : Poly, Reasonable2 p → nonzeroB2 p = true →
    ∀ A : AffineMap2, A.invertible →
      ∃ x ∈ H, evalAt2 (affineImage2 A p) x ≠ fzero

/-- **Main instance, three points.**  The affine basis `{(0,0),(1,0),(0,1)}`
is an affine-orbit hitting set for the bivariate degree-`≤ 1`, sparsity-`≤ 2`
family over `F₃`. -/
theorem hittingSet2_triple : IsAffineOrbitHittingSet2 hitTriple := by
  intro p hp hnz A hinv
  exact hitset2_of_decide hitset2_triple_decide hp hnz (A_mem2 A) hinv

/-! ## Minimality: no set of at most two points is a hitting set

The witness is the polynomial `X₀`.  For any candidate `H` of size `≤ 2` there is
an invertible affine map whose image of `X₀` vanishes at every point of `H`
(this is the statement that `H` lies on a line).  The existential over `H` is a
finite kernel check over all `1 + 9 + 81 = 91` concrete candidate lists. -/

/-- The polynomial `X₀`, the witness for minimality. -/
def Xp : Poly := [⟨[1, 0], fone⟩]

theorem Xp_reasonable : Reasonable2 Xp := by decide

theorem Xp_nonzero : nonzeroB2 Xp = true := by decide

/-- `X₀` is a family monomial. -/
theorem Xp_monom_mem : (⟨[1, 0], fone⟩ : Monomial) ∈ monomAll2 := by decide

/-- Every monomial of `X₀` is a family monomial. -/
theorem Xp_monoms : ∀ m ∈ Xp, m ∈ monomAll2 := by
  intro m hm
  simp only [Xp, List.mem_cons, List.not_mem_nil, or_false] at hm
  rw [hm]
  exact Xp_monom_mem

/-- Some invertible affine image of `X₀` vanishes on all of `H` (tested on the
image of the points of `H`, using the substitution identity). -/
def XvanishesOn (H : List Point2) : Bool :=
  glAffine2.any (fun A => H.all (fun x => !(nzPoint Xp (A.applyPoint x))))

/-- All candidate sets of at most two points: `[]`, the nine singletons, and the
`81` ordered pairs. -/
def subsetsLe2 : List (List Point2) :=
  [] :: (allPoints2.map (fun x => [x]) ++
    allPoints2.flatMap (fun x => allPoints2.map (fun y => [x, y])))

theorem subsetsLe2_length : subsetsLe2.length = 91 := by decide

/-- Exhaustive check: each candidate set of at most two points is defeated by an
invertible affine image of `X₀`. -/
theorem small_subsets_fail_decide :
    subsetsLe2.all (fun H => XvanishesOn H) = true := by decide

/-- Any list of at most two points is one of the candidates. -/
theorem subsetsLe2_mem {H : List Point2} (hlen : H.length ≤ 2) : H ∈ subsetsLe2 := by
  cases H with
  | nil => simp [subsetsLe2]
  | cons a tl =>
    cases tl with
    | nil =>
      simp only [subsetsLe2, List.mem_cons, List.mem_append]
      right; left
      exact List.mem_map.mpr ⟨a, point2_mem a, rfl⟩
    | cons b rest =>
      cases rest with
      | nil =>
        simp only [subsetsLe2, List.mem_cons, List.mem_append]
        right; right
        exact List.mem_flatMap.mpr
          ⟨a, point2_mem a, List.mem_map.mpr ⟨b, point2_mem b, rfl⟩⟩
      | cons c t =>
        simp only [List.length_cons] at hlen
        omega

/-- No candidate set of at most two points is an affine-orbit hitting set. -/
theorem small_subsets_not_hitting {H : List Point2} (h : H ∈ subsetsLe2) :
    ¬ IsAffineOrbitHittingSet2 H := by
  have hX : XvanishesOn H = true :=
    (List.all_eq_true.mp small_subsets_fail_decide) H h
  intro hhit
  obtain ⟨A, hA, hz⟩ := List.any_eq_true.mp hX
  have hinv : A.invertible := glAffine2_invertible hA
  obtain ⟨x, hxH, hxne⟩ := hhit Xp Xp_reasonable Xp_nonzero A hinv
  have hz' : (!(nzPoint Xp (A.applyPoint x))) = true :=
    (List.all_eq_true.mp hz) x hxH
  have hz'' : nzPoint Xp (A.applyPoint x) = false := by simpa using hz'
  have hne : ¬ (PolyF.eval Xp (A.applyPoint x).toList ≠ fzero) :=
    of_decide_eq_false hz''
  -- Transfer the vanishing back to the expanded image.
  have hsub := affineImage2_eval_agree Xp_monoms hA x
  have hpos : PolyF.eval Xp (A.applyPoint x).toList ≠ fzero := by
    rw [← hsub]
    exact hxne
  exact hne hpos

/-- **Minimality.**  Every set of at most two points fails to hit the family. -/
theorem no_smaller_hittingSet {H : List Point2} (hlen : H.length ≤ 2) :
    ¬ IsAffineOrbitHittingSet2 H :=
  small_subsets_not_hitting (subsetsLe2_mem hlen)

/-- **The minimum is exactly three.**  The three-point affine basis is a hitting
set, and no set of at most two points is. -/
theorem min_hitting_set_is_three :
    IsAffineOrbitHittingSet2 hitTriple ∧
      ∀ H : List Point2, H.length ≤ 2 → ¬ IsAffineOrbitHittingSet2 H :=
  ⟨hittingSet2_triple, fun _ hlen => no_smaller_hittingSet hlen⟩

/-! ## Relation to the univariate instance and to the general bound

The general theorem (not formalised here) gives, for `n` variables, degree `d`
and sparsity `s`, an explicit hitting set of size `O(n³ s² d)`.  At `n = 2`,
`d = 1`, `s = 2` one has `n³ = 8` and `n³ s² d = 32`, while the verified
minimum here is `3`; the explicit set `{(0,0),(1,0),(0,1)}` has size `3`, well
inside that bound.

The structural reason the minimum is `3 = n + 1` for `n = 2`: under invertible
affine maps, a nonzero linear polynomial ranges over exactly the nonzero affine
*nonconstant* linear functions, whose zero sets are the affine lines.  Hence a
set `H` is a hitting set precisely when it is not contained in any line; over
`F₃` every affine basis (any `3` non-collinear points) works, and any `≤ 2`
points are collinear.  This is the same phenomenon as the univariate instance,
where the minimum is `2 = 1 + 1`: a nonzero linear polynomial ranges over all
nonconstant affine functions `x ↦ ax + b`, whose zero sets are single points.
So the instance family validates the *notion* exactly; the `O(n³ s² d)` bound is
loose by a factor `≈ n³ s² d / (n+1) = 32/3` at these parameters.

The univariate file `PVNP.HittingSet` proves the same style of statement at
`n = 1`, with `H = {0,1}` minimal.  Its `AffineMap` is the `1 × 1` case of
`AffineMap2` (`a00 = a`, `b0 = b`), and its `affineImage` is the `1 × 1` case of
`affineImage2`; the completeness proof here is the direct arity-`2` analogue of
`poly_mem_of_reasonable`, and the bridging lemma `hitset2_of_decide` mirrors
`hitset_of_decide`. -/

end PVNP

/-! ## Axiom footprints -/

#print axioms PVNP.affineMaps2_length
#print axioms PVNP.glAffine2_length
#print axioms PVNP.linMaps2_length
#print axioms PVNP.glLin2_length
#print axioms PVNP.polyCases2_length
#print axioms PVNP.hitTriple_length
#print axioms PVNP.subsetsLe2_length
#print axioms PVNP.poly_mem_of_reasonable2
#print axioms PVNP.evalF_eq_eval_decide
#print axioms PVNP.hitset2_triple_decide
#print axioms PVNP.monomImage2_eval_agree_decide
#print axioms PVNP.polyF_eval_flatMap
#print axioms PVNP.affineImage2_eval_agree
#print axioms PVNP.hittingSet2_triple
#print axioms PVNP.hitset2_empty_fails
#print axioms PVNP.small_subsets_fail_decide
#print axioms PVNP.no_smaller_hittingSet
#print axioms PVNP.min_hitting_set_is_three
