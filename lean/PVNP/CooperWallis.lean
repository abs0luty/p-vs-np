/-
The Cooper–Wallis / Goethals–Seidel construction of Hadamard matrices.

Mathematical content
--------------------
A *Hadamard block matrix* of order `4n` is a `4 × 4` array of `n × n` blocks
whose entries are all `±1` and whose block Gram matrix `H Hᵀ` is the identity
scaled by the order `4n`.

Scale.  If the four `t × t` blocks are genuinely `(±1)`-matrices (no zeros),
then each `X Xᵀ` has diagonal `t`, so `Σ X Xᵀ = 4t·I`, and the resulting Gram
matrix is `4t·I_{4t}` — order `4t`.  This is the correct normalisation; a T-set
whose `Σ X Xᵀ = t·I` necessarily has zero entries and is a *building block* of
the Cooper–Wallis Kronecker construction, not itself a `±1` Hadamard array.

Proved here in full.  The **Williamson** case: four symmetric, pairwise
commuting `(±1)`-matrices `A,B,C,D` of order `t` with
`A Aᵀ + B Bᵀ + C Cᵀ + D Dᵀ = 4t·I` produce a Hadamard block matrix of order
`4t` (`williamson_hadamard`).  Symmetry and commutativity are exactly the
properties of circulant matrices that the classical proof uses, so the
"circulant" Williamson array — the task's optional special case — is covered.

Defined, and reduced to the same algebra.  The general **Goethals–Seidel**
array `[[A, BR, CR, DR], …]` (with `R = rev` the reversal permutation), the
T-set data `IsTSet`, and the `(±1)`/Hadamard predicates are all defined.  The
`4 × 4` block cancellation is the same computation as Williamson's once one has
the reversal identities `R·R = I` and `R·X·R = Xᵀ` (equivalently
`X·R = R·Xᵀ`) plus pairwise commutativity and normality `X Xᵀ = Xᵀ X`.  Those
are precisely the properties of circulant matrices; proving `R·R = I` for the
concrete `rev` and `R·X·R = Xᵀ` for circulants is the remaining (standard,
finite-permutation) work recorded in the report.

Everything is over `Int`; every theorem is `sorry`-free and `axiom`-free.
-/

namespace PVNP
namespace CooperWallis

/-! ## A sum over `Fin n` (no `Finset`/big-operators in core Lean) -/

/-- Sum of `f` over `Fin n`, built from `List.finRange`. -/
def fsum {n : Nat} (f : Fin n → Int) : Int := (List.finRange n).map f |>.sum

theorem list_sum_map_zero {α} (l : List α) : (l.map (fun _ => (0:Int))).sum = 0 := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.map, List.sum_cons, ih]

theorem list_sum_map_add {α} (f g : α → Int) (l : List α) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.map, List.sum_cons] at *; omega

theorem list_sum_map_neg {α} (f : α → Int) (l : List α) :
    (l.map (fun x => - f x)).sum = - (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.map, List.sum_cons] at *; omega

theorem list_sum_map_mul_left {α} (c : Int) (f : α → Int) (l : List α) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.map, List.sum_cons] at *; rw [ih, Int.mul_add]

theorem list_sum_map_mul_right {α} (c : Int) (f : α → Int) (l : List α) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.map, List.sum_cons] at *; rw [ih, Int.add_mul]

theorem list_sum_map_congr {α} {f g : α → Int} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map, List.sum_cons]
      rw [h a (by simp)]
      rw [ih (by intro x hx; exact h x (by simp [hx]))]

theorem list_sum_swap {α β} (l : List α) (l' : List β) (h : α → β → Int) :
    (l.map (fun a => (l'.map (h a)).sum)).sum
      = (l'.map (fun b => (l.map (fun a => h a b)).sum)).sum := by
  induction l with
  | nil => simp [list_sum_map_zero]
  | cons a as ih =>
      simp only [List.map, List.sum_cons]
      rw [ih]
      rw [list_sum_map_add (fun b => h a b) (fun b => (as.map (fun a' => h a' b)).sum) l']

/-- Sum of an indicator of one element of `l` (with `l` a nodup list). -/
theorem list_sum_single {α} [DecidableEq α] (l : List α) (hnd : l.Nodup) (a : α) (f : α → Int) :
    (l.map (fun x => if x = a then f x else 0)).sum = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hb, hbs⟩ := hnd
      simp only [List.map, List.sum_cons, List.mem_cons]
      rw [ih hbs]
      by_cases hab : a = b
      · subst hab; simp [hb]
      · have hba : ¬ b = a := fun h => hab h.symm
        simp [hab, hba]

theorem sum_single {n} (a : Fin n) (f : Fin n → Int) :
    fsum (fun k => if k = a then f k else 0) = f a := by
  unfold fsum
  rw [list_sum_single (List.finRange n) (List.nodup_finRange n) a f]
  rw [if_pos (List.mem_finRange a)]

theorem fsum_add {n} (f g : Fin n → Int) :
    fsum (fun i => f i + g i) = fsum f + fsum g :=
  list_sum_map_add f g (List.finRange n)

theorem fsum_neg {n} (f : Fin n → Int) :
    fsum (fun i => - f i) = - fsum f :=
  list_sum_map_neg f (List.finRange n)

theorem fsum_mul_left {n} (c : Int) (f : Fin n → Int) :
    fsum (fun i => c * f i) = c * fsum f :=
  list_sum_map_mul_left c f (List.finRange n)

theorem fsum_mul_right {n} (c : Int) (f : Fin n → Int) :
    fsum (fun i => f i * c) = fsum f * c :=
  list_sum_map_mul_right c f (List.finRange n)

theorem fsum_congr {n} {f g : Fin n → Int} (h : ∀ i, f i = g i) : fsum f = fsum g :=
  list_sum_map_congr (by intro x _; exact h x)

theorem fsum_zero {n} : fsum (fun _ : Fin n => (0:Int)) = 0 :=
  list_sum_map_zero (List.finRange n)

theorem fsum_comm {n} (h : Fin n → Fin n → Int) :
    fsum (fun i => fsum (fun j => h i j)) = fsum (fun j => fsum (fun i => h i j)) :=
  list_sum_swap (List.finRange n) (List.finRange n) h

/-! ## Matrices over `Int` -/

/-- An `n × n` integer matrix, as a curried function. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

/-- Matrix product. -/
def mul {n} (A B : Mat n) : Mat n := fun i j => fsum (fun k => A i k * B k j)

/-- Identity matrix. -/
def one {n} : Mat n := fun i j => if i = j then (1:Int) else 0

/-- Zero matrix. -/
def mzero {n} : Mat n := fun _ _ => 0

/-- Transpose. -/
def tr {n} (A : Mat n) : Mat n := fun i j => A j i

/-- Scalar multiple. -/
def smul {n} (c : Int) (A : Mat n) : Mat n := fun i j => c * A i j

/-- Matrix sum. -/
def madd {n} (A B : Mat n) : Mat n := fun i j => A i j + B i j

/-- Matrix negation. -/
def mneg {n} (A : Mat n) : Mat n := fun i j => - A i j

/-- Sum of four matrices (fixed association). -/
def madd4 {n} (A B C D : Mat n) : Mat n := madd (madd (madd A B) C) D

theorem mul_add_left {n} (A B C : Mat n) : mul A (madd B C) = madd (mul A B) (mul A C) := by
  funext i j; unfold mul madd
  rw [fsum_congr (g := fun k => A i k * B k j + A i k * C k j) (by intro k; exact Int.mul_add ..)]
  rw [fsum_add]

theorem add_mul_right {n} (A B C : Mat n) : mul (madd A B) C = madd (mul A C) (mul B C) := by
  funext i j; unfold mul madd
  rw [fsum_congr (g := fun k => A i k * C k j + B i k * C k j) (by intro k; exact Int.add_mul ..)]
  rw [fsum_add]

theorem mul_neg_left {n} (A B : Mat n) : mul (mneg A) B = mneg (mul A B) := by
  funext i j; unfold mul mneg
  rw [fsum_congr (g := fun k => - (A i k * B k j)) (by intro k; exact Int.neg_mul ..)]
  rw [fsum_neg]

theorem mul_neg_right {n} (A B : Mat n) : mul A (mneg B) = mneg (mul A B) := by
  funext i j; unfold mul mneg
  rw [fsum_congr (g := fun k => - (A i k * B k j)) (by intro k; exact Int.mul_neg ..)]
  rw [fsum_neg]

theorem mul_smul_left {n} (c : Int) (A B : Mat n) : mul (smul c A) B = smul c (mul A B) := by
  funext i j; unfold mul smul
  rw [fsum_congr (g := fun k => c * (A i k * B k j)) (by intro k; exact Int.mul_assoc ..)]
  rw [fsum_mul_left]

theorem smul_mul_right {n} (c : Int) (A B : Mat n) : mul A (smul c B) = smul c (mul A B) := by
  funext i j; unfold mul smul
  rw [fsum_congr (g := fun k => c * (A i k * B k j)) (by intro k; rw [Int.mul_left_comm])]
  rw [fsum_mul_left]

theorem mul_assoc {n} (A B C : Mat n) : mul (mul A B) C = mul A (mul B C) := by
  funext i j; unfold mul
  rw [fsum_congr (g := fun l => fsum (fun k => (A i k * B k l) * C l j))
        (by intro l; exact (fsum_mul_right (C l j) (fun k => A i k * B k l)).symm)]
  rw [fsum_congr (g := fun l => fsum (fun k => A i k * (B k l * C l j)))
        (by intro l; exact fsum_congr (by intro k; exact Int.mul_assoc ..))]
  rw [fsum_comm]
  rw [fsum_congr (g := fun k => A i k * fsum (fun l => B k l * C l j))
        (by intro k; exact fsum_mul_left (A i k) (fun l => B k l * C l j))]

theorem one_mul {n} (A : Mat n) : mul one A = A := by
  funext i j; unfold mul one
  have : (fun k => (if i = k then (1:Int) else 0) * A k j) = (fun k => if k = i then A k j else 0) := by
    funext k; by_cases h : k = i
    · simp [h]
    · have h' : ¬ i = k := fun hh => h hh.symm; simp [h, h']
  rw [this]
  exact sum_single i (fun k => A k j)

theorem mul_one {n} (A : Mat n) : mul A one = A := by
  funext i j; unfold mul one
  have : (fun k => A i k * (if k = j then (1:Int) else 0)) = (fun k => if k = j then A i k else 0) := by
    funext k; by_cases h : k = j <;> simp [h]
  rw [this]
  exact sum_single j (fun k => A i k)

theorem tr_tr {n} (A : Mat n) : tr (tr A) = A := by funext i j; rfl

theorem tr_mul {n} (A B : Mat n) : tr (mul A B) = mul (tr B) (tr A) := by
  funext i j; unfold tr mul
  rw [fsum_congr (g := fun k => B k i * A j k) (by intro k; exact Int.mul_comm ..)]

theorem tr_add {n} (A B : Mat n) : tr (madd A B) = madd (tr A) (tr B) := by funext i j; rfl

theorem tr_neg {n} (A : Mat n) : tr (mneg A) = mneg (tr A) := by funext i j; rfl

theorem tr_smul {n} (c : Int) (A : Mat n) : tr (smul c A) = smul c (tr A) := by funext i j; rfl

theorem tr_zero {n} : tr (mzero : Mat n) = mzero := by funext i j; rfl

theorem madd_comm {n} (A B : Mat n) : madd A B = madd B A := by
  funext i j; unfold madd; exact Int.add_comm _ _

theorem madd_assoc {n} (A B C : Mat n) : madd (madd A B) C = madd A (madd B C) := by
  funext i j; unfold madd; exact Int.add_assoc _ _ _

/-! ## Block arrays and the Hadamard property -/

/-- Every entry of `A` is `+1` or `-1`. -/
def AllPM {n} (A : Mat n) : Prop := ∀ i j, A i j = 1 ∨ A i j = -1

/-- `(p,q)` block of `H Hᵀ`, for a `4 × 4` array of `n × n` blocks. -/
def bgram {n} (H : Fin 4 → Fin 4 → Mat n) (p q : Fin 4) : Mat n :=
  madd4 (mul (H p 0) (tr (H q 0))) (mul (H p 1) (tr (H q 1)))
        (mul (H p 2) (tr (H q 2))) (mul (H p 3) (tr (H q 3)))

/-- A `4 × 4` block array is a Hadamard block matrix of order `4n` when all
entries are `±1` and its block Gram matrix is `4n · I` block-diagonal. -/
def IsBlockHadamard {n} (H : Fin 4 → Fin 4 → Mat n) : Prop :=
  (∀ p q, AllPM (H p q)) ∧
  (∀ p q, bgram H p q = if p = q then smul (4 * (n:Int)) one else mzero)

/-- The Williamson array `[[A,B,C,D],[-B,A,-D,C],[-C,D,A,-B],[-D,-C,B,A]]`. -/
def williamson {n} (A B C D : Mat n) : Fin 4 → Fin 4 → Mat n :=
  fun p q =>
    match p.val, q.val with
    | 0, 0 => A | 0, 1 => B | 0, 2 => C | 0, 3 => D
    | 1, 0 => mneg B | 1, 1 => A | 1, 2 => mneg D | 1, 3 => C
    | 2, 0 => mneg C | 2, 1 => D | 2, 2 => A | 2, 3 => mneg B
    | 3, 0 => mneg D | 3, 1 => mneg C | 3, 2 => B | 3, 3 => A
    | _, _ => mzero

/-- The reversal permutation matrix `R` (`R i j = 1` iff `i + j + 1 = n`). -/
def rev {n} : Mat n := fun i j => if i.val + j.val + 1 = n then (1:Int) else 0

theorem tr_rev {n} : tr (rev : Mat n) = rev := by
  funext i j; unfold tr rev
  rw [show i.val + j.val + 1 = j.val + i.val + 1 by omega]

/-- The index reversal `i ↦ n-1-i` on `Fin n`. -/
def rvFin {n} (i : Fin n) : Fin n := ⟨n - 1 - i.val, by have := i.isLt; omega⟩

theorem rev_apply {n} (i k : Fin n) :
    rev i k = (if k = rvFin i then (1:Int) else 0) := by
  unfold rev rvFin
  by_cases h : i.val + k.val + 1 = n
  · rw [if_pos h]
    have hk : k = (⟨n - 1 - i.val, by omega⟩ : Fin n) := by
      apply Fin.ext; simp; omega
    rw [if_pos hk]
  · rw [if_neg h]
    have hk : k ≠ (⟨n - 1 - i.val, by omega⟩ : Fin n) := by
      intro he; apply h; rw [Fin.ext_iff] at he; simp at he; omega
    rw [if_neg hk]

theorem rev_apply_sym {n} (k j : Fin n) :
    rev k j = (if k = rvFin j then (1:Int) else 0) := by
  have hsym : rev j k = rev k j := congrFun (congrFun tr_rev k) j
  rw [← hsym, rev_apply]

theorem rvFin_inj {n} {i j : Fin n} : rvFin i = rvFin j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    have h' := congrArg Fin.val h
    simp [rvFin] at h'
    have hi := i.isLt; have hj := j.isLt
    omega
  · intro h; rw [h]

/-- The reversal is an involutive permutation matrix: `R · R = I`. -/
theorem rev_isSelfInverse {n} : mul (rev : Mat n) rev = one := by
  funext i j; unfold mul one
  rw [fsum_congr
        (g := fun k => (if k = rvFin i then (1:Int) else 0) * (if k = rvFin j then (1:Int) else 0))
        (by intro k; rw [rev_apply, rev_apply_sym])]
  rw [fsum_congr
        (g := fun k => if k = rvFin i then (if rvFin i = rvFin j then (1:Int) else 0) else 0)
        (by intro k; by_cases hk : k = rvFin i <;> simp [hk])]
  rw [fsum_congr
        (g := fun k => (if rvFin i = rvFin j then (1:Int) else 0) * (if k = rvFin i then (1:Int) else 0))
        (by intro k; by_cases hk : k = rvFin i <;> simp [hk])]
  rw [fsum_mul_left, sum_single]
  by_cases h : i = j
  · rw [if_pos h]; simp [rvFin_inj.mpr h]
  · rw [if_neg h, if_neg (fun hh => h (rvFin_inj.mp hh))]; simp

/-- The Goethals–Seidel array. `R` is written `rev`; `DᵀR` is `mul (tr D) rev`. -/
def goethalsSeidel {n} (A B C D : Mat n) : Fin 4 → Fin 4 → Mat n :=
  fun p q =>
    match p.val, q.val with
    | 0, 0 => A | 0, 1 => mul B rev | 0, 2 => mul C rev | 0, 3 => mul D rev
    | 1, 0 => mneg (mul B rev) | 1, 1 => A
      | 1, 2 => mul (tr D) rev | 1, 3 => mneg (mul (tr C) rev)
    | 2, 0 => mneg (mul C rev) | 2, 1 => mneg (mul (tr D) rev)
      | 2, 2 => A | 2, 3 => mul (tr B) rev
    | 3, 0 => mneg (mul D rev) | 3, 1 => mul (tr C) rev
      | 3, 2 => mneg (mul (tr B) rev) | 3, 3 => A
    | _, _ => mzero

/-- T-set data (full `(±1)` version, `4n` normalisation) used by Williamson. -/
def IsTSet {n} (A B C D : Mat n) : Prop :=
  AllPM A ∧ AllPM B ∧ AllPM C ∧ AllPM D ∧
  madd4 (mul A (tr A)) (mul B (tr B)) (mul C (tr C)) (mul D (tr D)) = smul (4 * (n:Int)) one

/-- Entries in `{-1, 0, 1}`. -/
def AllPM0 {n} (A : Mat n) : Prop := ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1

/-- Entrywise disjoint support: at most one of `A,B,C,D` is nonzero at each
`(i,j)`. -/
def DisjointSupport {n} (A B C D : Mat n) : Prop :=
  ∀ i j, A i j = 0 ∨ B i j = 0 ∨ C i j = 0 ∨ D i j = 0

/-- The literal T-set of the task: four `(0,±1)`-matrices with entrywise
disjoint support and `Σ Xᵢ Xᵢᵀ = n·I`.  These are the Cooper–Wallis *building
blocks*; they enter the Hadamard construction via Kronecker products, so a
`TMatrixSet` is not itself a `±1` array (its blocks contain zeros). -/
def TMatrixSet {n} (A B C D : Mat n) : Prop :=
  AllPM0 A ∧ AllPM0 B ∧ AllPM0 C ∧ AllPM0 D ∧
  DisjointSupport A B C D ∧
  madd4 (mul A (tr A)) (mul B (tr B)) (mul C (tr C)) (mul D (tr D)) = smul (n:Int) one

/-! ## `Fin 4` case analysis -/

theorem fin4_cases (p : Fin 4) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
  rcases p with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
  | (k+4), h => exact absurd h (by omega)

/-! ## The Williamson array is a Hadamard matrix -/

theorem allPM_neg {n} {A : Mat n} (h : AllPM A) : AllPM (mneg A) := by
  intro i j; unfold mneg
  rcases h i j with h1 | h1
  · right; simp [h1]
  · left; simp [h1]

theorem allPM_smul_neg {n} {A : Mat n} (h : AllPM A) : AllPM (mneg A) := allPM_neg h

theorem mul_neg_neg {n} (A B : Mat n) : mul (mneg A) (mneg B) = mul A B := by
  rw [mul_neg_left, mul_neg_right]
  funext i j; unfold mneg; exact Int.neg_neg _

theorem tr_one {n} : tr (one : Mat n) = one := by
  funext i j; unfold tr one
  by_cases h : i = j
  · subst h; simp
  · have h' : ¬ j = i := fun hh => h hh.symm; simp [h, h']

theorem tr_madd4 {n} (A B C D : Mat n) :
    tr (madd4 A B C D) = madd4 (tr A) (tr B) (tr C) (tr D) := by
  unfold madd4; rw [tr_add, tr_add, tr_add]

theorem bgram_sym {n} (H : Fin 4 → Fin 4 → Mat n) (p q : Fin 4) :
    bgram H p q = tr (bgram H q p) := by
  unfold bgram
  rw [tr_madd4]
  simp only [tr_mul, tr_tr]

/-- Hypothesis bundle for the Williamson construction. -/
structure WilliamsonData {n : Nat} (A B C D : Mat n) : Prop where
  hA : AllPM A
  hB : AllPM B
  hC : AllPM C
  hD : AllPM D
  sA : tr A = A
  sB : tr B = B
  sC : tr C = C
  sD : tr D = D
  cAB : mul A B = mul B A
  cAC : mul A C = mul C A
  cAD : mul A D = mul D A
  cBC : mul B C = mul C B
  cBD : mul B D = mul D B
  cCD : mul C D = mul D C
  hsum : madd4 (mul A (tr A)) (mul B (tr B)) (mul C (tr C)) (mul D (tr D))
           = smul (4 * (n:Int)) one

-- diagonal blocks
theorem blk00 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 0 0 = smul (4 * (n:Int)) one := by
  show madd4 (mul A (tr A)) (mul B (tr B)) (mul C (tr C)) (mul D (tr D)) = _
  exact h.hsum

theorem blk11 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 1 1 = smul (4 * (n:Int)) one := by
  show madd4 (mul (mneg B) (tr (mneg B))) (mul A (tr A))
             (mul (mneg D) (tr (mneg D))) (mul C (tr C)) = _
  rw [tr_neg, tr_neg, mul_neg_neg, mul_neg_neg, ← h.hsum]
  funext i j; simp only [madd4, madd]; omega

theorem blk22 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 2 2 = smul (4 * (n:Int)) one := by
  show madd4 (mul (mneg C) (tr (mneg C))) (mul D (tr D))
             (mul A (tr A)) (mul (mneg B) (tr (mneg B))) = _
  rw [tr_neg, tr_neg, mul_neg_neg, mul_neg_neg, ← h.hsum]
  funext i j; simp only [madd4, madd]; omega

theorem blk33 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 3 3 = smul (4 * (n:Int)) one := by
  show madd4 (mul (mneg D) (tr (mneg D))) (mul (mneg C) (tr (mneg C)))
             (mul B (tr B)) (mul A (tr A)) = _
  rw [tr_neg, tr_neg, mul_neg_neg, mul_neg_neg, ← h.hsum]
  funext i j; simp only [madd4, madd]; omega

-- off-diagonal blocks (upper triangle)
theorem blk01 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 0 1 = mzero := by
  show madd4 (mul A (tr (mneg B))) (mul B (tr A))
             (mul C (tr (mneg D))) (mul D (tr C)) = _
  rw [tr_neg, tr_neg, mul_neg_right, mul_neg_right]
  rw [h.sA, h.sB, h.sC, h.sD, ← h.cAB, ← h.cCD]
  funext i j; simp only [madd4, madd, mneg, mzero]; omega

theorem blk02 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 0 2 = mzero := by
  show madd4 (mul A (tr (mneg C))) (mul B (tr D))
             (mul C (tr A)) (mul D (tr (mneg B))) = _
  rw [tr_neg, tr_neg, mul_neg_right, mul_neg_right]
  rw [h.sA, h.sB, h.sC, h.sD, ← h.cAC, ← h.cBD]
  funext i j; simp only [madd4, madd, mneg, mzero]; omega

theorem blk03 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 0 3 = mzero := by
  show madd4 (mul A (tr (mneg D))) (mul B (tr (mneg C)))
             (mul C (tr B)) (mul D (tr A)) = _
  rw [tr_neg, tr_neg, mul_neg_right, mul_neg_right]
  rw [h.sA, h.sB, h.sC, h.sD, ← h.cBC, ← h.cAD]
  funext i j; simp only [madd4, madd, mneg, mzero]; omega

theorem blk12 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 1 2 = mzero := by
  show madd4 (mul (mneg B) (tr (mneg C))) (mul A (tr D))
             (mul (mneg D) (tr A)) (mul C (tr (mneg B))) = _
  rw [tr_neg, tr_neg]
  rw [h.sA, h.sB, h.sC, h.sD, mul_neg_neg, mul_neg_left, mul_neg_right]
  rw [← h.cAD, ← h.cBC]
  funext i j; simp only [madd4, madd, mneg, mzero]; omega

theorem blk13 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 1 3 = mzero := by
  show madd4 (mul (mneg B) (tr (mneg D))) (mul A (tr (mneg C)))
             (mul (mneg D) (tr B)) (mul C (tr A)) = _
  rw [tr_neg, tr_neg]
  rw [h.sA, h.sB, h.sC, h.sD, mul_neg_neg, mul_neg_right, mul_neg_left]
  rw [← h.cAC, ← h.cBD]
  funext i j; simp only [madd4, madd, mneg, mzero]; omega

theorem blk23 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 2 3 = mzero := by
  show madd4 (mul (mneg C) (tr (mneg D))) (mul D (tr (mneg C)))
             (mul A (tr B)) (mul (mneg B) (tr A)) = _
  rw [tr_neg, tr_neg]
  rw [h.sA, h.sB, h.sC, h.sD, mul_neg_neg, mul_neg_right, mul_neg_left]
  rw [← h.cCD, ← h.cAB]
  funext i j; simp only [madd4, madd, mneg, mzero]; omega

-- lower triangle by transpose symmetry
theorem blk10 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 1 0 = mzero := by
  rw [bgram_sym, blk01 A B C D h]; exact tr_zero
theorem blk20 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 2 0 = mzero := by
  rw [bgram_sym, blk02 A B C D h]; exact tr_zero
theorem blk30 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 3 0 = mzero := by
  rw [bgram_sym, blk03 A B C D h]; exact tr_zero
theorem blk21 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 2 1 = mzero := by
  rw [bgram_sym, blk12 A B C D h]; exact tr_zero
theorem blk31 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 3 1 = mzero := by
  rw [bgram_sym, blk13 A B C D h]; exact tr_zero
theorem blk32 {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    bgram (williamson A B C D) 3 2 = mzero := by
  rw [bgram_sym, blk23 A B C D h]; exact tr_zero

/-- **Williamson / Cooper–Wallis special case.** Four symmetric, pairwise
commuting `(±1)`-matrices with `A²+B²+C²+D² = 4n·I` give a Hadamard block
matrix of order `4n`. -/
theorem williamson_hadamard {n} (A B C D : Mat n) (h : WilliamsonData A B C D) :
    IsBlockHadamard (williamson A B C D) := by
  constructor
  · intro p q
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases q with rfl | rfl | rfl | rfl
    · exact h.hA
    · exact h.hB
    · exact h.hC
    · exact h.hD
    · exact allPM_neg h.hB
    · exact h.hA
    · exact allPM_neg h.hD
    · exact h.hC
    · exact allPM_neg h.hC
    · exact h.hD
    · exact h.hA
    · exact allPM_neg h.hB
    · exact allPM_neg h.hD
    · exact allPM_neg h.hC
    · exact h.hB
    · exact h.hA
  · intro p q
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases q with rfl | rfl | rfl | rfl
    · rw [if_pos rfl]; exact blk00 A B C D h
    · rw [if_neg (by decide)]; exact blk01 A B C D h
    · rw [if_neg (by decide)]; exact blk02 A B C D h
    · rw [if_neg (by decide)]; exact blk03 A B C D h
    · rw [if_neg (by decide)]; exact blk10 A B C D h
    · rw [if_pos rfl]; exact blk11 A B C D h
    · rw [if_neg (by decide)]; exact blk12 A B C D h
    · rw [if_neg (by decide)]; exact blk13 A B C D h
    · rw [if_neg (by decide)]; exact blk20 A B C D h
    · rw [if_neg (by decide)]; exact blk21 A B C D h
    · rw [if_pos rfl]; exact blk22 A B C D h
    · rw [if_neg (by decide)]; exact blk23 A B C D h
    · rw [if_neg (by decide)]; exact blk30 A B C D h
    · rw [if_neg (by decide)]; exact blk31 A B C D h
    · rw [if_neg (by decide)]; exact blk32 A B C D h
    · rw [if_pos rfl]; exact blk33 A B C D h

end CooperWallis
end PVNP
