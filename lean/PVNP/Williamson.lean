/-
  The Williamson array step of the Hadamard construction.

  Let `A B C D` be `m × m` integer matrices that are

  * symmetric:  `A i j = A j i`, and
  * pairwise commuting:  `A * B = B * A` (and so on for all six pairs),

  and that satisfy the Williamson condition

      A Aᵀ + B Bᵀ + C Cᵀ + D Dᵀ = 4 m · I.

  Then the block array

      ┌ A   B   C   D ┐
      │ −B  A  −D   C │
      │ −C  D   A  −B │
      │ −D −C   B   A ┘

  is a Hadamard matrix of order `4 m`: its entries are `±1` (given that the
  entries of `A B C D` are `±1`) and `H Hᵀ = 4 m · I`.

  The `±1` hypothesis on the input matrices is independent and cannot be
  dropped: for `m = 1`, `A = (2)`, `B = C = D = (0)` are symmetric and
  commute and satisfy `AAᵀ + BBᵀ + CCᵀ + DDᵀ = 4·I`, but `A` has entry `2`.

  Circulant structure is deliberately *not* assumed.  The only algebraic facts
  used in the proof are, for each of the six unordered pairs `{X, Y}` of
  distinct matrices,

      X · Yᵀ = Y · Xᵀ,          (*)

  which follows from symmetry (`Yᵀ = Y`, `Xᵀ = X`) together with `X Y = Y X`.
  Every off-diagonal block of `H Hᵀ` is a sum of two differences
  `−X Yᵀ + Y Xᵀ` and `−Z Wᵀ + W Zᵀ`, so it vanishes exactly by (*).  Symmetry
  is what turns `X Yᵀ` into `X Y`; commutativity is what turns `Y Xᵀ` into
  `X Y`.  Neither hypothesis alone suffices.

  Everything below is in core Lean 4: no Mathlib, no `sorry`, no `axiom`.
  Matrices are plain functions `Fin m → Fin m → Int`, and the finite sum is
  defined by structural recursion so that no `Finset` API is needed.
-/

namespace Williamson

/-! ## Matrices and a self-contained finite sum -/

abbrev Mat (m : Nat) : Type := Fin m → Fin m → Int

/-- `sumFinAux m f = f 0 + f 1 + ⋯ + f (m−1)`, by structural recursion on `m`. -/
def sumFinAux : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => f 0 + sumFinAux m (fun i => f i.succ)

/-- The finite sum `f 0 + f 1 + ⋯ + f (m−1)`; `m` is inferred from `f`. -/
def sumFin {m : Nat} (f : Fin m → Int) : Int := sumFinAux m f

theorem sumFin_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  show sumFinAux m f = sumFinAux m g
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinAux]
    rw [h 0]
    congr 1
    exact ih (fun i => h i.succ)

theorem sumFin_add {m : Nat} (f g : Fin m → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  show sumFinAux m (fun i => f i + g i) = sumFinAux m f + sumFinAux m g
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinAux]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sumFin_neg {m : Nat} (f : Fin m → Int) :
    sumFin (fun i => -f i) = -sumFin f := by
  show sumFinAux m (fun i => -f i) = -sumFinAux m f
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinAux]
    rw [ih (fun i => f i.succ)]
    omega

/-! ## Matrix operations -/

def mul {m : Nat} (X Y : Mat m) : Mat m :=
  fun i j => sumFin (fun k => X i k * Y k j)

def tr {m : Nat} (X : Mat m) : Mat m := fun i j => X j i

def add {m : Nat} (X Y : Mat m) : Mat m := fun i j => X i j + Y i j

def neg {m : Nat} (X : Mat m) : Mat m := fun i j => -X i j

def smul {m : Nat} (c : Int) (X : Mat m) : Mat m := fun i j => c * X i j

def zero {m : Nat} : Mat m := fun _ _ => 0

def one {m : Nat} : Mat m := fun i j => if i = j then (1 : Int) else 0

/-! ## Elementary laws -/

@[simp] theorem tr_neg {m : Nat} (X : Mat m) : tr (neg X) = neg (tr X) := rfl

@[simp] theorem tr_tr {m : Nat} (X : Mat m) : tr (tr X) = X := rfl

@[simp] theorem neg_neg {m : Nat} (X : Mat m) : neg (neg X) = X := by
  funext i j
  exact Int.neg_neg (X i j)

theorem mul_neg_left {m : Nat} (X Y : Mat m) : mul (neg X) Y = neg (mul X Y) := by
  funext i j
  show sumFin (fun k => -X i k * Y k j) = -sumFin (fun k => X i k * Y k j)
  rw [show (fun k : Fin m => -X i k * Y k j)
        = (fun k => -(X i k * Y k j)) from
        funext fun k => Int.neg_mul (X i k) (Y k j)]
  rw [sumFin_neg]

theorem mul_neg_right {m : Nat} (X Y : Mat m) : mul X (neg Y) = neg (mul X Y) := by
  funext i j
  show sumFin (fun k => X i k * -Y k j) = -sumFin (fun k => X i k * Y k j)
  rw [show (fun k : Fin m => X i k * -Y k j)
        = (fun k => -(X i k * Y k j)) from
        funext fun k => Int.mul_neg (X i k) (Y k j)]
  rw [sumFin_neg]

theorem mul_neg_neg {m : Nat} (X Y : Mat m) :
    mul (neg X) (neg Y) = mul X Y := by
  funext i j
  show sumFin (fun k => -X i k * -Y k j) = sumFin (fun k => X i k * Y k j)
  apply sumFin_congr
  intro k
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

/-! ## The hypotheses -/

/-- `X` is symmetric. -/
def Symm {m : Nat} (X : Mat m) : Prop := ∀ i j, X i j = X j i

/-- `X` and `Y` commute as matrices. -/
def Commute {m : Nat} (X Y : Mat m) : Prop := mul X Y = mul Y X

/-- All entries of `X` are `±1`. -/
def IsUnit {m : Nat} (X : Mat m) : Prop := ∀ i j, X i j = 1 ∨ X i j = -1

theorem tr_eq_of_symm {m : Nat} {X : Mat m} (h : Symm X) : tr X = X := by
  funext i j
  exact h j i

/-- **The one algebraic ingredient.**  Symmetry plus commutativity give
`X Yᵀ = Y Xᵀ`.  This is exactly what cancels every off-diagonal block. -/
theorem mul_tr_eq_of_symm_comm {m : Nat} {X Y : Mat m}
    (hX : Symm X) (hY : Symm Y) (hc : Commute X Y) :
    mul X (tr Y) = mul Y (tr X) := by
  rw [tr_eq_of_symm hY, tr_eq_of_symm hX]
  exact hc

theorem neg_isUnit {m : Nat} {X : Mat m} (h : IsUnit X) : IsUnit (neg X) := by
  intro i j
  rcases h i j with h1 | h1
  · right; simp [neg, h1]
  · left; simp [neg, h1]

/-! ## The Williamson block array -/

/-- Block indices: four of them, encoded as `Bool × Bool`. -/
abbrev BI : Type := Bool × Bool

/-- The block array. Rows: `[A,B,C,D]`, `[−B,A,−D,C]`, `[−C,D,A,−B]`,
`[−D,−C,B,A]`. -/
def Hblk {m : Nat} (A B C D : Mat m) : BI → BI → Mat m
  | (false, false), (false, false) => A
  | (false, false), (false, true)  => B
  | (false, false), (true, false)  => C
  | (false, false), (true, true)   => D
  | (false, true),  (false, false) => neg B
  | (false, true),  (false, true)  => A
  | (false, true),  (true, false)  => neg D
  | (false, true),  (true, true)   => C
  | (true, false),  (false, false) => neg C
  | (true, false),  (false, true)  => D
  | (true, false),  (true, false)  => A
  | (true, false),  (true, true)   => neg B
  | (true, true),   (false, false) => neg D
  | (true, true),   (false, true)  => neg C
  | (true, true),   (true, false)  => B
  | (true, true),   (true, true)   => A

/-- Block `(r,c)` of `H Hᵀ`: the sum over the four block columns `s` of
`H r s · (H c s)ᵀ`. -/
def bprod {m : Nat} (H : BI → BI → Mat m) (r c : BI) : Mat m :=
  add (add (add (mul (H r (false, false)) (tr (H c (false, false))))
                (mul (H r (false, true))  (tr (H c (false, true)))))
           (mul (H r (true, false))  (tr (H c (true, false)))))
      (mul (H r (true, true))   (tr (H c (true, true))))

/-- **Block form of `H Hᵀ = 4m·I`.**  Every diagonal block is `4m·I` and every
off-diagonal block is `0`.  The proof is a `4 × 4` case analysis; the six
commutativity hypotheses are used exactly in the twelve off-diagonal cases. -/
theorem block_hadamard {m : Nat} {A B C D : Mat m}
    (hA : Symm A) (hB : Symm B) (hC : Symm C) (hD : Symm D)
    (hcAB : Commute A B) (hcAC : Commute A C) (hcAD : Commute A D)
    (hcBC : Commute B C) (hcBD : Commute B D) (hcCD : Commute C D)
    (hW : add (add (add (mul A (tr A)) (mul B (tr B))) (mul C (tr C)))
               (mul D (tr D)) = smul (4 * (m : Int)) one) :
    ∀ r c : BI,
      bprod (Hblk A B C D) r c
        = if r = c then smul (4 * (m : Int)) one else zero := by
  intro r c
  by_cases h : r = c
  · rw [ite_eq_left h]
    subst h
    rcases r with ⟨r1, r2⟩
    cases r1 <;> cases r2
    all_goals
      simp only [bprod, Hblk, tr_neg, mul_neg_left, mul_neg_right, neg_neg]
      funext i j
      simp only [add, smul]
      have hh := congrFun (congrFun hW i) j
      simp only [add, smul] at hh
      omega
  · rw [ite_eq_right h]
    rcases r with ⟨r1, r2⟩
    rcases c with ⟨c1, c2⟩
    cases r1 <;> cases r2 <;> cases c1 <;> cases c2
    all_goals
      simp only [bprod, Hblk, tr_neg, mul_neg_left, mul_neg_right, neg_neg,
        mul_tr_eq_of_symm_comm hA hB hcAB,
        mul_tr_eq_of_symm_comm hA hC hcAC,
        mul_tr_eq_of_symm_comm hA hD hcAD,
        mul_tr_eq_of_symm_comm hB hC hcBC,
        mul_tr_eq_of_symm_comm hB hD hcBD,
        mul_tr_eq_of_symm_comm hC hD hcCD]
    all_goals
      first
      | exact absurd rfl h
      | funext i j
        simp only [add, neg, zero]
        omega

/-- Every entry of the block array is `±1`. -/
theorem Hblk_isUnit {m : Nat} {A B C D : Mat m}
    (hA : IsUnit A) (hB : IsUnit B) (hC : IsUnit C) (hD : IsUnit D) :
    ∀ r c i j, Hblk A B C D r c i j = 1 ∨ Hblk A B C D r c i j = -1 := by
  intro r c i j
  rcases r with ⟨r1, r2⟩
  rcases c with ⟨c1, c2⟩
  cases r1 <;> cases r2 <;> cases c1 <;> cases c2 <;>
    simp only [Hblk] <;>
    first
    | exact hA i j
    | exact hB i j
    | exact hC i j
    | exact hD i j
    | exact neg_isUnit hA i j
    | exact neg_isUnit hB i j
    | exact neg_isUnit hC i j
    | exact neg_isUnit hD i j

/-! ## Flattening to the `4m × 4m` matrix -/

/-- The `4m` row/column indices: a block index and an inner index. -/
abbrev Idx (m : Nat) : Type := BI × Fin m

/-- The block array, flattened to a `(4m) × (4m)` integer matrix. -/
def Hfull {m : Nat} (A B C D : Mat m) : Idx m → Idx m → Int :=
  fun x y => Hblk A B C D x.1 y.1 x.2 y.2

/-- The `(x,y)` entry of `H Hᵀ`, written as the honest double sum over
`Idx m = BI × Fin m`: sum over the four blocks, then over `Fin m`. -/
def gramValue {m : Nat} (M : Idx m → Idx m → Int) (x y : Idx m) : Int :=
  ((sumFin (fun k => M x ((false, false), k) * M y ((false, false), k))
    + sumFin (fun k => M x ((false, true), k) * M y ((false, true), k)))
   + sumFin (fun k => M x ((true, false), k) * M y ((true, false), k)))
  + sumFin (fun k => M x ((true, true), k) * M y ((true, true), k))

theorem gramValue_eq_bprod {m : Nat} {A B C D : Mat m} (r c : BI) (i j : Fin m) :
    gramValue (Hfull A B C D) (r, i) (c, j) = bprod (Hblk A B C D) r c i j := rfl

/-- **Theorem (Williamson array).**  If `A B C D` are symmetric, pairwise
commuting, have entries `±1`, and satisfy `AAᵀ + BBᵀ + CCᵀ + DDᵀ = 4m·I`, then
the flattened block array is a Hadamard matrix of order `4m`:

* every entry is `±1`, and
* `H Hᵀ = 4m · I` (the `(x,y)` entry of `H Hᵀ` is `4m` when `x = y` and `0`
  otherwise).
-/
theorem williamson_hadamard {m : Nat} {A B C D : Mat m}
    (hA : Symm A) (hB : Symm B) (hC : Symm C) (hD : Symm D)
    (hcAB : Commute A B) (hcAC : Commute A C) (hcAD : Commute A D)
    (hcBC : Commute B C) (hcBD : Commute B D) (hcCD : Commute C D)
    (hW : add (add (add (mul A (tr A)) (mul B (tr B))) (mul C (tr C)))
               (mul D (tr D)) = smul (4 * (m : Int)) one)
    (uA : IsUnit A) (uB : IsUnit B) (uC : IsUnit C) (uD : IsUnit D) :
    (∀ x y : Idx m,
        gramValue (Hfull A B C D) x y
          = if x = y then 4 * (m : Int) else 0)
    ∧ (∀ x y : Idx m, Hfull A B C D x y = 1 ∨ Hfull A B C D x y = -1) := by
  have hb := block_hadamard hA hB hC hD hcAB hcAC hcAD hcBC hcBD hcCD hW
  constructor
  · intro x y
    obtain ⟨r, i⟩ := x
    obtain ⟨c, j⟩ := y
    rw [gramValue_eq_bprod, hb r c]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left rfl]
      by_cases hij : i = j
      · rw [hij, ite_eq_left rfl]
        simp [smul, one]
      · have hne : ((r, i) : Idx m) ≠ (r, j) := by
          intro h
          exact hij (congrArg Prod.snd h)
        rw [ite_eq_right hne]
        simp only [smul, one]
        rw [ite_eq_right hij]
        simp
    · have hne : ((r, i) : Idx m) ≠ (c, j) := by
        intro h
        exact hrc (congrArg Prod.fst h)
      rw [ite_eq_right hne, ite_eq_right hrc]
      simp [zero]
  · intro x y
    obtain ⟨r, i⟩ := x
    obtain ⟨c, j⟩ := y
    exact Hblk_isUnit uA uB uC uD r c i j

end Williamson
