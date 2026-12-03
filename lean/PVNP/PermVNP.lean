/-
The permanent is in VNP, over a field of characteristic zero or characteristic
larger than the matrix size.

The construction is the standard one.  A Boolean witness `y` is interpreted as
an `n × n` matrix.  The verifier is

  `g(x,y) = I(y) * ∏ i, ∑ j, y_{i,j} x_{i,j}`

where `I` is a polynomial that equals `1` exactly on permutation matrices and
`0` on every other Boolean matrix.  `I` is built from two univariate factors:

* `eps(t) = 1 - t(1 - t)` is `1` at `t = 0, 1`;
* `delta(t) = t * ∏_{k=2}^{n} (k - t) * (∏_{k=2}^{n} (k - 1))⁻¹` is `1` at
  `t = 1` and `0` at `t = 0, 2, …, n`.

Then `I(y) = ∏_i delta(∑_j y_{i,j}) * ∏_j delta(∑_i y_{i,j}) * ∏_{i,j} eps(y_{i,j})`.

The inverse in `delta` exists when every `k = 2, …, n` is invertible, which
holds exactly when the characteristic is `0` or `> n` (the hypothesis `hchar`
below).  Over `F₂` with `n ≥ 3` it fails: `2 = 0`, and `delta` cannot separate
the row sums `1` and `3`, which coincide in `F₂`.

This file also fixes an enumeration bug in `ArithCircuit.sumFunctions`: the
original recursion forced the first row to map to column `0`, so `perm` was not
the permanent.  `sumFunRect` enumerates rectangular function spaces correctly.
-/
import PVNP.ArithCircuit

namespace PVNP

universe u

/-! ## A field structure

Lean 4 core has no algebra hierarchy and the project defines its own
`CommSemiring`.  We extend it with additive inverses, a division operation and
the field axioms that the indicator construction needs. -/

class Field (R : Type u) extends CommSemiring R where
  neg : R → R
  sub : R → R → R
  add_left_neg : ∀ a : R, neg a + a = 0
  sub_eq_add_neg : ∀ a b : R, sub a b = a + neg b
  inv : R → R
  inv_mul_cancel : ∀ {a : R}, a ≠ 0 → inv a * a = 1
  mul_ne_zero : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0
  zero_ne_one : (0 : R) ≠ 1

variable {R : Type u}

/-- The natural-number cast `k ↦ 1 + ⋯ + 1` (`k` times). -/
def nCast [CommSemiring R] (k : Nat) : R := natSum k (fun _ => 1)

theorem nCast_zero [CommSemiring R] : nCast (R := R) 0 = 0 := rfl

theorem nCast_succ [CommSemiring R] (k : Nat) :
    nCast (R := R) (k + 1) = nCast k + 1 := rfl

theorem nCast_one [CommSemiring R] : nCast (R := R) 1 = 1 := by
  show (0 : R) + 1 = 1
  rw [CommSemiring.zero_add]

theorem nCast_add [CommSemiring R] (a b : Nat) :
    nCast (R := R) (a + b) = nCast a + nCast b := by
  induction b with
  | zero => rw [Nat.add_zero, nCast_zero, CommSemiring.add_zero]
  | succ b ih =>
      rw [Nat.add_succ, nCast_succ, ih, nCast_succ]
      exact CommSemiring.add_assoc (nCast (R := R) a) (nCast b) 1

/-! ### Elementary consequences of the field axioms -/

theorem add_neg_cancel [Field R] (a : R) : a + Field.neg a = 0 := by
  rw [CommSemiring.add_comm]
  exact Field.add_left_neg a

theorem sub_self [Field R] (a : R) : Field.sub a a = 0 := by
  rw [Field.sub_eq_add_neg]
  exact add_neg_cancel a

/-- `-1`. -/
def negOne [Field R] : R := Field.neg 1

theorem one_add_negOne [Field R] : (1 : R) + negOne = 0 := by
  rw [CommSemiring.add_comm]
  exact Field.add_left_neg 1

theorem negOne_mul [Field R] (a : R) : negOne * a = Field.neg a := by
  have h1 : a + negOne * a = 0 := by
    calc a + negOne * a = 1 * a + negOne * a := by rw [CommSemiring.one_mul]
      _ = (1 + negOne) * a := (CommSemiring.right_distrib 1 negOne a).symm
      _ = 0 * a := by rw [one_add_negOne]
      _ = 0 := CommSemiring.zero_mul a
  have h2 : a + Field.neg a = 0 := add_neg_cancel a
  have hc : Field.neg a + (a + negOne * a) = Field.neg a + (a + Field.neg a) := by
    rw [h1, h2]
  calc negOne * a = 0 + negOne * a := (CommSemiring.zero_add _).symm
    _ = (Field.neg a + a) + negOne * a := by rw [Field.add_left_neg]
    _ = Field.neg a + (a + negOne * a) := CommSemiring.add_assoc _ _ _
    _ = Field.neg a + (a + Field.neg a) := hc
    _ = (Field.neg a + a) + Field.neg a := (CommSemiring.add_assoc _ _ _).symm
    _ = 0 + Field.neg a := by rw [Field.add_left_neg]
    _ = Field.neg a := CommSemiring.zero_add _

theorem nCast_pred [Field R] (k : Nat) (hk : 1 ≤ k) :
    nCast (R := R) k + negOne * 1 = nCast (k - 1) := by
  have hk' : k = (k - 1) + 1 := by omega
  conv => lhs; rw [hk']
  rw [nCast_succ, CommSemiring.mul_one,
      CommSemiring.add_assoc (nCast (R := R) (k - 1)) 1 negOne,
      one_add_negOne, CommSemiring.add_zero]

/-- A product of nonzero factors is nonzero (field has no zero divisors). -/
theorem natProd_ne_zero [Field R] : ∀ (k : Nat) (f : Nat → R),
    (∀ j, j < k → f j ≠ 0) → natProd k f ≠ 0
  | 0, f, _ => by
      show (1 : R) ≠ 0
      exact fun h => Field.zero_ne_one h.symm
  | k + 1, f, h => by
      show natProd k f * f k ≠ 0
      exact Field.mul_ne_zero
        (natProd_ne_zero k f (fun j hj => h j (by omega)))
        (h k (by omega))

/-- A product vanishes if one of its factors does. -/
theorem natProd_eq_zero_of_factor [CommSemiring R] :
    ∀ (k : Nat) (f : Nat → R) (a : Nat), a < k → f a = 0 → natProd k f = 0
  | 0, f, a, ha, _ => by omega
  | k + 1, f, a, ha, hfa => by
      show natProd k f * f k = 0
      by_cases hak : a = k
      · rw [hak] at hfa
        rw [hfa, CommSemiring.mul_zero]
      · have hak' : a < k := by omega
        rw [natProd_eq_zero_of_factor k f a hak' hfa, CommSemiring.zero_mul]

/-! ## The indicator polynomials -/

variable [Field R]

/-- `t ↦ 1 - t(1 - t)`: `1` at `0` and `1`, and a polynomial of degree `2`. -/
def epsVal (t : R) : R := 1 + negOne * (t * (1 + negOne * t))

/-- `∏_{k=2}^{n} (k - 1)`, the constant inverted in `deltaVal`. -/
def deltaDenom (n : Nat) : R :=
  natProd (n - 1) (fun idx => nCast (idx + 2) + negOne * 1)

/-- `delta(t) = t * ∏_{k=2}^{n} (k - t) * (∏_{k=2}^{n} (k - 1))⁻¹`. -/
def deltaVal (n : Nat) (t : R) : R :=
  t * natProd (n - 1) (fun idx => nCast (idx + 2) + negOne * t) *
    Field.inv (deltaDenom n)

theorem epsVal_zero : epsVal (R := R) 0 = 1 := by
  unfold epsVal
  simp [CommSemiring.zero_mul, CommSemiring.mul_zero, CommSemiring.add_zero]

theorem epsVal_one : epsVal (R := R) 1 = 1 := by
  unfold epsVal
  simp [CommSemiring.mul_one, one_add_negOne, CommSemiring.mul_zero, CommSemiring.add_zero]

theorem deltaDenom_ne_zero {n : Nat}
    (hchar : ∀ k, 2 ≤ k → k ≤ n → nCast (R := R) k ≠ 0) :
    deltaDenom (R := R) n ≠ 0 := by
  unfold deltaDenom
  apply natProd_ne_zero
  intro idx hidx
  rw [nCast_pred (idx + 2) (by omega)]
  have hidx1 : idx + 2 - 1 = idx + 1 := by omega
  rw [hidx1]
  -- `nCast (idx+1) ≠ 0`, where `1 ≤ idx+1 ≤ n`
  by_cases h1 : idx + 1 = 1
  · rw [h1, nCast_one]
    exact fun h => Field.zero_ne_one h.symm
  · have h2 : 2 ≤ idx + 1 := by omega
    have h3 : idx + 1 ≤ n := by omega
    exact hchar (idx + 1) h2 h3

theorem deltaVal_zero (n : Nat) : deltaVal (R := R) n 0 = 0 := by
  unfold deltaVal
  rw [CommSemiring.zero_mul, CommSemiring.zero_mul]

theorem deltaVal_one {n : Nat}
    (hchar : ∀ k, 2 ≤ k → k ≤ n → nCast (R := R) k ≠ 0) :
    deltaVal (R := R) n 1 = 1 := by
  unfold deltaVal
  rw [CommSemiring.one_mul, CommSemiring.mul_comm]
  exact Field.inv_mul_cancel (deltaDenom_ne_zero hchar)

theorem deltaVal_nCast_zero {n k : Nat} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    deltaVal (R := R) n (nCast k) = 0 := by
  unfold deltaVal
  have hidx : k - 2 < n - 1 := by omega
  have hfac : nCast (R := R) (k - 2 + 2) + negOne * nCast k = 0 := by
    have hk : k - 2 + 2 = k := by omega
    rw [hk, negOne_mul]
    exact add_neg_cancel (nCast k)
  rw [natProd_eq_zero_of_factor (n - 1)
        (fun idx => nCast (R := R) (idx + 2) + negOne * nCast k) (k - 2) hidx hfac,
      CommSemiring.mul_zero, CommSemiring.zero_mul]

theorem deltaVal_nCast_one {n : Nat}
    (hchar : ∀ k, 2 ≤ k → k ≤ n → nCast (R := R) k ≠ 0) :
    deltaVal (R := R) n (nCast 1) = 1 := by
  rw [nCast_one]
  exact deltaVal_one hchar


/-! ## Combinatorial core: splitting witness sums and collapsing rows

These lemmas are about the Boolean witness enumeration `witnessSum`; they do not
use the field structure beyond the commutative semiring laws. -/

def extendBit {m : Nat} (e : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  fun i => if hi : (i : Nat) < m then e ⟨i, hi⟩ else b

theorem witnessSum_congr : ∀ {m : Nat} {f g : (Fin m → Bool) → R},
    (∀ e, f e = g e) → witnessSum m f = witnessSum m g
  | 0, f, g, h => h _
  | m + 1, f, g, h => by
      show witnessSum m (fun e => f (extendBit e true)) + witnessSum m (fun e => f (extendBit e false))
        = witnessSum m (fun e => g (extendBit e true)) + witnessSum m (fun e => g (extendBit e false))
      rw [witnessSum_congr (fun e => h (extendBit e true)),
          witnessSum_congr (fun e => h (extendBit e false))]

theorem witnessSum_zero : ∀ (m : Nat), witnessSum m (fun _ => (0 : R)) = 0
  | 0 => rfl
  | m + 1 => by
      show witnessSum m (fun _ => (0:R)) + witnessSum m (fun _ => (0:R)) = 0
      rw [witnessSum_zero m]
      exact CommSemiring.add_zero 0

-- ===== Nat-valued sums =====
def allFalse (n : Nat) : Fin n → Bool := fun _ => false

def onehotRow {n : Nat} (j : Fin n) : Fin n → Bool := fun i => decide (i = j)

theorem countOnes_allFalse (n : Nat) : countOnes (allFalse n) = 0 := by
  unfold countOnes allFalse
  rw [natSumNat_congr (k := n) (g := fun _ => 0) (fun j hj => by simp)]
  exact natSumNat_zero n

theorem countOnes_onehot {n : Nat} (j : Fin n) : countOnes (onehotRow j) = 1 := by
  unfold countOnes onehotRow
  refine natSumNat_eq_single (a := (j : Nat)) j.isLt ?_ ?_
  · have hjn : (j : Nat) < n := j.isLt
    simp [hjn]
  · intro x hx hxj
    simp only [dif_pos hx]
    have : (⟨x, hx⟩ : Fin n) ≠ j := by
      intro h; apply hxj; exact congrArg Fin.val h
    simp [this]

theorem countOnes_extendBit {n : Nat} (e : Fin n → Bool) (b : Bool) :
    countOnes (extendBit e b) = countOnes e + (if b then 1 else 0) := by
  unfold countOnes
  show natSumNat (n+1) (fun j => if h : j < n+1 then (if extendBit e b ⟨j,h⟩ then 1 else 0) else 0)
     = natSumNat n (fun j => if h : j < n then (if e ⟨j,h⟩ then 1 else 0) else 0) + (if b then 1 else 0)
  rw [show natSumNat (n+1) (fun j => if h : j < n+1 then (if extendBit e b ⟨j,h⟩ then 1 else 0) else 0)
       = natSumNat n (fun j => if h : j < n+1 then (if extendBit e b ⟨j,h⟩ then 1 else 0) else 0)
         + (if h : n < n+1 then (if extendBit e b ⟨n,h⟩ then 1 else 0) else 0) from rfl]
  have hcongr : natSumNat n (fun j => if h : j < n+1 then (if extendBit e b ⟨j,h⟩ then 1 else 0) else 0)
       = natSumNat n (fun j => if h : j < n then (if e ⟨j,h⟩ then 1 else 0) else 0) := by
    apply natSumNat_congr
    intro j hj
    have hj' : j < n+1 := by omega
    rw [dif_pos hj, dif_pos hj']
    have he : extendBit e b ⟨j, hj'⟩ = e ⟨j, hj⟩ := by
      unfold extendBit; simp [hj]
    rw [he]
  rw [hcongr]
  have hn : (if h : n < n+1 then (if extendBit e b ⟨n,h⟩ then 1 else 0) else 0) = (if b then 1 else 0) := by
    rw [dif_pos (by omega : n < n+1)]
    unfold extendBit; simp
  rw [hn]

theorem witnessSum_supported_empty {n : Nat} (K : (Fin n → Bool) → R) :
    witnessSum n (fun e => if countOnes e = 0 then K e else 0) = K (allFalse n) := by
  induction n with
  | zero =>
      show (if countOnes (fun i => Fin.elim0 i) = 0 then K (fun i => Fin.elim0 i) else 0) = K (allFalse 0)
      have hc : countOnes (fun i => Fin.elim0 i) = 0 := by
        unfold countOnes; rfl
      rw [if_pos hc]
      congr 1
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      show witnessSum n (fun e => (if countOnes (extendBit e true) = 0 then K (extendBit e true) else 0))
         + witnessSum n (fun e => (if countOnes (extendBit e false) = 0 then K (extendBit e false) else 0))
        = K (allFalse (n+1))
      have ht : witnessSum n (fun e => (if countOnes (extendBit e true) = 0 then K (extendBit e true) else 0)) = 0 := by
        rw [witnessSum_congr (f := fun e => (if countOnes (extendBit e true) = 0 then K (extendBit e true) else 0)) (g := fun _ => 0)]
        · exact witnessSum_zero n
        · intro e
          rw [countOnes_extendBit]
          simp
      have hf : witnessSum n (fun e => (if countOnes (extendBit e false) = 0 then K (extendBit e false) else 0))
          = K (allFalse (n+1)) := by
        have hc : (fun e => (if countOnes (extendBit e false) = 0 then K (extendBit e false) else 0))
            = (fun e => if countOnes e = 0 then (fun e' => K (extendBit e' false)) e else 0) := by
          funext e
          rw [countOnes_extendBit]; simp
        rw [hc, ih (fun e' => K (extendBit e' false))]
        congr 1
        funext i
        unfold extendBit allFalse
        by_cases hi : (i:Nat) < n <;> simp [hi]
      rw [ht, hf]
      exact CommSemiring.zero_add _


-- ===== Fin embeddings =====
theorem extendBit_onehot_false {n : Nat} (j : Fin n) :
    extendBit (onehotRow j) false = onehotRow (Fin.castSucc j) := by
  funext i
  unfold extendBit onehotRow
  by_cases h : (i:Nat) < n
  · rw [dif_pos h]
    by_cases he : (⟨(i:Nat), h⟩ : Fin n) = j
    · have hi_eq : i = Fin.castSucc j := by
        apply Fin.ext
        show (i:Nat) = (Fin.castSucc j : Fin (n+1)).val
        rw [Fin.val_castSucc]
        exact congrArg Fin.val he
      simp [he, hi_eq]
    · have hi_ne : i ≠ Fin.castSucc j := by
        intro hh
        apply he
        apply Fin.ext
        have hv := congrArg Fin.val hh
        rw [Fin.val_castSucc] at hv
        exact hv
      simp [he, hi_ne]
  · rw [dif_neg h]
    have hi_ne : i ≠ Fin.castSucc j := by
      intro hh
      have hv := congrArg Fin.val hh
      rw [Fin.val_castSucc] at hv
      omega
    simp [hi_ne]

theorem extendBit_allFalse_true (n : Nat) :
    extendBit (allFalse n) true = onehotRow (Fin.last n) := by
  funext i
  unfold extendBit allFalse onehotRow
  by_cases h : (i:Nat) < n
  · rw [dif_pos h]
    have hi_ne : i ≠ Fin.last n := by
      intro hh
      have hv := congrArg Fin.val hh
      rw [Fin.val_last] at hv
      omega
    simp [hi_ne]
  · rw [dif_neg h]
    have hi_eq : i = Fin.last n := by
      apply Fin.ext
      show (i:Nat) = (Fin.last n : Fin (n+1)).val
      rw [Fin.val_last]; omega
    simp [hi_eq]

-- finSum splits off the last index
theorem finSum_succ (n : Nat) (f : Fin (n+1) → R) :
    finSum f = finSum (fun j : Fin n => f (Fin.castSucc j)) + f (Fin.last n) := by
  unfold finSum
  show natSum (n+1) (fun j => if h : j < n+1 then f ⟨j,h⟩ else 0)
     = natSum n (fun j => if h : j < n then f (Fin.castSucc ⟨j,h⟩) else 0) + f (Fin.last n)
  rw [show natSum (n+1) (fun j => if h : j < n+1 then f ⟨j,h⟩ else 0)
       = natSum n (fun j => if h : j < n+1 then f ⟨j,h⟩ else 0)
         + (if h : n < n+1 then f ⟨n,h⟩ else 0) from rfl]
  have hc : natSum n (fun j => if h : j < n+1 then f ⟨j,h⟩ else 0)
          = natSum n (fun j => if h : j < n then f (Fin.castSucc ⟨j,h⟩) else 0) := by
    apply natSum_congr
    intro j hj
    have hj' : j < n+1 := by omega
    rw [dif_pos hj', dif_pos hj]
    exact congrArg f (Fin.ext rfl)
  rw [hc]
  have hn : (if h : n < n+1 then f ⟨n,h⟩ else 0) = f (Fin.last n) := by
    rw [dif_pos (by omega : n < n+1)]
    exact congrArg f (Fin.ext rfl)
  rw [hn]

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ j, f j = g j) :
    finSum f = finSum g := by
  unfold finSum
  apply natSum_congr
  intro j hj
  simp only [dif_pos hj]
  exact h _

-- The row collapse
theorem witnessSum_count_eq_one (n : Nat) (H : (Fin n → Bool) → R) :
    witnessSum n (fun row => if countOnes row = 1 then H row else 0)
      = finSum (fun j : Fin n => H (onehotRow j)) := by
  induction n with
  | zero =>
      show (if countOnes (fun i => Fin.elim0 i) = 1 then H (fun i => Fin.elim0 i) else 0) = finSum (fun j : Fin 0 => H (onehotRow j))
      have hc : countOnes (fun i => Fin.elim0 i) = 0 := by unfold countOnes; rfl
      rw [hc, if_neg (by omega : ¬ ((0:Nat) = 1))]
      show (0:R) = natSum 0 (fun j => if h : j < 0 then H (onehotRow ⟨j,h⟩) else 0)
      rfl
  | succ n ih =>
      show witnessSum n (fun e => (if countOnes (extendBit e true) = 1 then H (extendBit e true) else 0))
         + witnessSum n (fun e => (if countOnes (extendBit e false) = 1 then H (extendBit e false) else 0))
        = finSum (fun j : Fin (n+1) => H (onehotRow j))
      have ht : witnessSum n (fun e => (if countOnes (extendBit e true) = 1 then H (extendBit e true) else 0))
          = H (onehotRow (Fin.last n)) := by
        rw [witnessSum_congr (f := fun e => (if countOnes (extendBit e true) = 1 then H (extendBit e true) else 0))
              (g := fun e => if countOnes e = 0 then (fun e' => H (extendBit e' true)) e else 0)]
        · rw [witnessSum_supported_empty (K := fun e => H (extendBit e true)), extendBit_allFalse_true]
        · intro e
          rw [countOnes_extendBit]
          simp only [if_true]
          by_cases h : countOnes e = 0
          · simp [h]
          · have hh : countOnes e + 1 ≠ 1 := by omega
            simp [h, hh]
      have hf : witnessSum n (fun e => (if countOnes (extendBit e false) = 1 then H (extendBit e false) else 0))
          = finSum (fun j : Fin n => H (onehotRow (Fin.castSucc j))) := by
        rw [witnessSum_congr (f := fun e => (if countOnes (extendBit e false) = 1 then H (extendBit e false) else 0))
              (g := fun e => if countOnes e = 1 then (fun e' => H (extendBit e' false)) e else 0)]
        · rw [ih (fun e => H (extendBit e false))]
          exact finSum_congr (fun j => by rw [extendBit_onehot_false])
        · intro e
          rw [countOnes_extendBit]
          simp only [if_false]
          simp
      rw [ht, hf, finSum_succ]
      exact CommSemiring.add_comm _ _



theorem add_shuffle (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d) = a + (b + (c + d)) := by rw [CommSemiring.add_assoc a b (c + d)]
    _ = a + ((b + c) + d) := by rw [← CommSemiring.add_assoc b c d]
    _ = (a + (b + c)) + d := by rw [← CommSemiring.add_assoc a (b + c) d]
    _ = (a + (c + b)) + d := by rw [CommSemiring.add_comm b c]
    _ = ((a + c) + b) + d := by rw [← CommSemiring.add_assoc a c b]
    _ = (a + c) + (b + d) := by rw [CommSemiring.add_assoc (a + c) b d]

/-- Sum of two witness-summable functions. -/
theorem witnessSum_add : ∀ {m : Nat} {f g : (Fin m → Bool) → R},
    witnessSum m (fun e => f e + g e) = witnessSum m f + witnessSum m g
  | 0, f, g => rfl
  | m + 1, f, g => by
      show witnessSum m (fun e => (f (extendBit e true) + g (extendBit e true)))
         + witnessSum m (fun e => (f (extendBit e false) + g (extendBit e false)))
        = (witnessSum m (fun e => f (extendBit e true)) + witnessSum m (fun e => f (extendBit e false)))
        + (witnessSum m (fun e => g (extendBit e true)) + witnessSum m (fun e => g (extendBit e false)))
      rw [witnessSum_add, witnessSum_add]
      exact add_shuffle _ _ _ _

/-- Concatenate two Boolean strings: first `a` bits from `e1`, last `b` from `e2`. -/
def joinBits {a b : Nat} (e1 : Fin a → Bool) (e2 : Fin b → Bool) : Fin (a + b) → Bool :=
  fun i => if hi : (i : Nat) < a then e1 ⟨i, hi⟩ else e2 ⟨(i : Nat) - a, by omega⟩

theorem joinBits_zero_right {a : Nat} (e1 : Fin a → Bool) :
    joinBits e1 (fun i => Fin.elim0 i) = e1 := by
  funext i
  have h : (i : Nat) < a := by simpa using i.isLt
  simp [joinBits, h]

theorem extendBit_joinBits {a b : Nat} (e1 : Fin a → Bool) (e2 : Fin b → Bool) (c : Bool) :
    extendBit (joinBits e1 e2) c = joinBits e1 (extendBit e2 c) := by
  funext i
  have hi := i.isLt
  show (if h : (i:Nat) < a + b then joinBits e1 e2 ⟨i,h⟩ else c)
      = (if h : (i:Nat) < a then e1 ⟨i,h⟩ else extendBit e2 c ⟨(i:Nat)-a, by omega⟩)
  by_cases ha : (i:Nat) < a
  · have hab : (i:Nat) < a + b := by omega
    simp [joinBits, ha, hab]
  · by_cases hb : (i:Nat) < a + b
    · have hlt : (i:Nat) - a < b := by omega
      simp [joinBits, extendBit, ha, hb, hlt]
    · have heq : (i:Nat) = a + b := by omega
      have hnb : ¬ (i:Nat) - a < b := by omega
      simp [joinBits, extendBit, ha, hb, hnb, heq]
      intro h; omega

/-- Split a witness sum into its first `a` bits and last `b` bits. -/
theorem witnessSum_split (a b : Nat) (H : (Fin (a + b) → Bool) → R) :
    witnessSum (a + b) H =
      witnessSum a (fun e1 => witnessSum b (fun e2 => H (joinBits e1 e2))) := by
  induction b with
  | zero =>
      simp only [Nat.add_zero]
      refine witnessSum_congr (fun e1 => ?_)
      change H e1 = H (joinBits e1 (fun i => Fin.elim0 i))
      rw [joinBits_zero_right]
  | succ b ih =>
      show witnessSum ((a + b) + 1) H =
        witnessSum a (fun e1 => witnessSum (b + 1) (fun e2 => H (joinBits e1 e2)))
      show witnessSum (a+b) (fun e => H (extendBit e true)) +
           witnessSum (a+b) (fun e => H (extendBit e false)) = _
      rw [ih (fun e => H (extendBit e true)), ih (fun e => H (extendBit e false))]
      rw [← witnessSum_add]
      refine witnessSum_congr (fun e1 => ?_)
      have h1 : witnessSum b (fun e2 => H (extendBit (joinBits e1 e2) true))
          = witnessSum b (fun e2 => H (joinBits e1 (extendBit e2 true))) :=
        witnessSum_congr (fun e2 => by rw [extendBit_joinBits])
      have h2 : witnessSum b (fun e2 => H (extendBit (joinBits e1 e2) false))
          = witnessSum b (fun e2 => H (joinBits e1 (extendBit e2 false))) :=
        witnessSum_congr (fun e2 => by rw [extendBit_joinBits])
      rw [h1, h2]
      rfl

/-! ## From witness bits to Boolean matrices

The witness is a Boolean string of length `n * r`, read as `r` rows of `n`
bits.  The length is written `n * r` (not `r * n`) so that `n * (r+1)` is
*definitionally* `n * r + n`; this makes the row-by-row splitting of
`witnessSum` go through without arithmetic casts. -/

/-- Index arithmetic: `i * n + j < n * r` when `i < r` and `j < n`. -/
theorem idx_lt_mul {i j r n : Nat} (hi : i < r) (hj : j < n) : i * n + j < n * r := by
  have h1 : i * n + j < i * n + n := Nat.add_lt_add_left hj (i * n)
  have h2 : i * n + n = (i + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
  have h3 : (i + 1) * n ≤ r * n := Nat.mul_le_mul_right n (by omega)
  have h1' : i * n + j < (i + 1) * n := by rw [h2] at h1; exact h1
  have h4 : i * n + j < r * n := Nat.lt_of_lt_of_le h1' h3
  rwa [Nat.mul_comm r n] at h4

/-- Decode a Boolean string of length `n * r` as an `r × n` Boolean matrix
(row-major). -/
def decodeMat (n r : Nat) (e : Fin (n * r) → Bool) : Fin r → Fin n → Bool :=
  fun i j => e ⟨i.val * n + j.val, idx_lt_mul i.isLt j.isLt⟩

/-- Append a row to a Boolean matrix. -/
def snocRow {n r : Nat} (M : Fin r → Fin n → Bool) (row : Fin n → Bool) :
    Fin (r + 1) → Fin n → Bool :=
  fun i j => if h : (i : Nat) < r then M ⟨i, h⟩ j else row j

/-- The one-hot matrix of a function `Fin r → Fin n`. -/
def matOfFun {n r : Nat} (f : Fin r → Fin n) : Fin r → Fin n → Bool :=
  fun i j => onehotRow (f i) j

theorem snocRow_matOfFun {n r : Nat} (f : Fin r → Fin n) (j : Fin n) :
    snocRow (matOfFun f) (onehotRow j) = matOfFun (extendFunN f j) := by
  funext i j'
  unfold snocRow matOfFun extendFunN
  by_cases h : (i : Nat) < r <;> simp [h]

/-- Sum over a Boolean row, as an element of `R`. -/
def rowSumR {n : Nat} (row : Fin n → Bool) : R :=
  natSum n (fun j => if h : j < n then (if row ⟨j, h⟩ then (1 : R) else 0) else 0)

theorem nCast_bit (b : Bool) : nCast (R := R) (if b then 1 else 0) = (if b then (1 : R) else 0) := by
  cases b <;> simp [nCast_zero, nCast_one]

/-- Casts distribute over the natural-valued sums used by `countOnes`. -/
theorem natSum_nCast (k : Nat) (g : Nat → Nat) :
    natSum k (fun j => nCast (R := R) (g j)) = nCast (natSumNat k g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show natSum k (fun j => nCast (g j)) + nCast (g k) = nCast (natSumNat k g + g k)
      rw [ih, nCast_add]

theorem rowSumR_eq_nCast_countOnes {n : Nat} (row : Fin n → Bool) :
    rowSumR row = nCast (R := R) (countOnes row) := by
  unfold rowSumR countOnes
  rw [show natSum n (fun j => if h : j < n then (if row ⟨j, h⟩ then (1 : R) else 0) else 0)
        = natSum n (fun j => nCast (R := R)
            (if h : j < n then (if row ⟨j, h⟩ then 1 else 0) else 0)) from by
      apply natSum_congr
      intro j hj
      rw [dif_pos hj, dif_pos hj]
      exact (nCast_bit _).symm]
  rw [natSum_nCast]

theorem natSumNat_le : ∀ (k : Nat) (g : Nat → Nat),
    (∀ j, j < k → g j ≤ 1) → natSumNat k g ≤ k
  | 0, g, _ => Nat.zero_le _
  | k + 1, g, hg => by
      show natSumNat k g + g k ≤ k + 1
      have h1 := natSumNat_le k g (fun j hj => hg j (by omega))
      have h2 := hg k (by omega)
      omega

theorem countOnes_le {n : Nat} (row : Fin n → Bool) : countOnes row ≤ n := by
  unfold countOnes
  apply natSumNat_le
  intro j hj
  rw [dif_pos hj]
  by_cases hb : row ⟨j, hj⟩ <;> simp [hb]

/-- `delta` evaluated at a row sum is exactly the indicator of "row sum = 1". -/
theorem deltaVal_rowSumR {n : Nat}
    (hchar : ∀ k, 2 ≤ k → k ≤ n → nCast (R := R) k ≠ 0)
    (row : Fin n → Bool) :
    deltaVal (R := R) n (rowSumR (R := R) row) = if countOnes row = 1 then (1 : R) else 0 := by
  rw [rowSumR_eq_nCast_countOnes]
  by_cases h0 : countOnes row = 0
  · rw [h0, nCast_zero, deltaVal_zero (R := R) n]
    rw [if_neg (by omega : ¬ ((0 : Nat) = 1))]
  · by_cases h1 : countOnes row = 1
    · rw [h1, nCast_one, deltaVal_one (R := R) (n := n) hchar]
      simp
    · have h2 : 2 ≤ countOnes row := by omega
      have h3 : countOnes row ≤ n := countOnes_le row
      rw [deltaVal_nCast_zero (R := R) h2 h3]
      simp [h1]

/-- **Row collapse.**  Summing a row over all Boolean choices, weighted by
`delta` of its sum, picks out exactly the one-hot rows. -/
theorem witnessSum_delta_row (n : Nat)
    (hchar : ∀ k, 2 ≤ k → k ≤ n → nCast (R := R) k ≠ 0)
    (K : (Fin n → Bool) → R) :
    witnessSum n (fun row => deltaVal n (rowSumR row) * K row)
      = finSum (fun j : Fin n => K (onehotRow j)) := by
  rw [witnessSum_congr (f := fun row => deltaVal n (rowSumR row) * K row)
        (g := fun row => if countOnes row = 1 then K row else 0)]
  · exact witnessSum_count_eq_one n K
  · intro row
    rw [deltaVal_rowSumR hchar]
    by_cases hc : countOnes row = 1 <;> simp [hc, CommSemiring.one_mul, CommSemiring.zero_mul]

/-- Pull a constant out of a witness sum. -/
theorem witnessSum_mul_left : ∀ (m : Nat) (c : R) (f : (Fin m → Bool) → R),
    witnessSum m (fun e => c * f e) = c * witnessSum m f
  | 0, c, f => rfl
  | m + 1, c, f => by
      show witnessSum m (fun e => c * f (extendBit e true))
         + witnessSum m (fun e => c * f (extendBit e false))
        = c * (witnessSum m (fun e => f (extendBit e true))
             + witnessSum m (fun e => f (extendBit e false)))
      rw [witnessSum_mul_left, witnessSum_mul_left, ← CommSemiring.left_distrib]

/-- Row-delta product for a Boolean matrix. -/
def rowDeltaProd (n r : Nat) (M : Fin r → Fin n → Bool) : R :=
  finProd (fun i : Fin r => deltaVal (R := R) n (rowSumR (R := R) (fun j => M i j)))

theorem finProd_congr {n : Nat} {f g : Fin n → R} (h : ∀ j, f j = g j) :
    finProd f = finProd g := by
  unfold finProd
  apply natProd_congr
  intro j hj
  simp only [dif_pos hj]
  exact h _

theorem finProd_succ (n : Nat) (f : Fin (n+1) → R) :
    finProd f = finProd (fun j : Fin n => f (Fin.castSucc j)) * f (Fin.last n) := by
  unfold finProd
  show natProd (n+1) (fun j => if h : j < n+1 then f ⟨j,h⟩ else 1)
     = natProd n (fun j => if h : j < n then f (Fin.castSucc ⟨j,h⟩) else 1) * f (Fin.last n)
  rw [show natProd (n+1) (fun j => if h : j < n+1 then f ⟨j,h⟩ else 1)
       = natProd n (fun j => if h : j < n+1 then f ⟨j,h⟩ else 1)
         * (if h : n < n+1 then f ⟨n,h⟩ else 1) from rfl]
  have hc : natProd n (fun j => if h : j < n+1 then f ⟨j,h⟩ else 1)
          = natProd n (fun j => if h : j < n then f (Fin.castSucc ⟨j,h⟩) else 1) := by
    apply natProd_congr
    intro j hj
    have hj' : j < n+1 := by omega
    rw [dif_pos hj', dif_pos hj]
    exact congrArg f (Fin.ext rfl)
  rw [hc]
  have hn : (if h : n < n+1 then f ⟨n,h⟩ else 1) = f (Fin.last n) := by
    rw [dif_pos (by omega : n < n+1)]
    exact congrArg f (Fin.ext rfl)
  rw [hn]

theorem rowDeltaProd_snoc (n r : Nat) (M : Fin r → Fin n → Bool) (row : Fin n → Bool) :
    rowDeltaProd (R := R) n (r + 1) (snocRow M row)
      = rowDeltaProd (R := R) n r M * deltaVal (R := R) n (rowSumR (R := R) row) := by
  unfold rowDeltaProd
  rw [finProd_succ]
  congr 1
  · apply finProd_congr
    intro i
    show deltaVal (R := R) n (rowSumR (R := R) (fun j => snocRow M row (Fin.castSucc i) j))
        = deltaVal (R := R) n (rowSumR (R := R) (fun j => M i j))
    have hrow : (fun j => snocRow M row (Fin.castSucc i) j) = (fun j => M i j) := by
      funext j
      simp only [snocRow, Fin.val_castSucc]
      rw [dif_pos i.isLt]
    rw [hrow]
  · show deltaVal (R := R) n (rowSumR (R := R) (fun j => snocRow M row (Fin.last r) j))
        = deltaVal (R := R) n (rowSumR (R := R) row)
    have hrow : (fun j => snocRow M row (Fin.last r) j) = row := by
      funext j
      unfold snocRow
      rw [dif_neg (by rw [Fin.val_last]; omega : ¬ (Fin.last r).val < r)]
    rw [hrow]

/-- Decoding after appending a row's bits. -/
theorem decode_join (n r : Nat) (e1 : Fin (n * r) → Bool) (e2 : Fin n → Bool) :
    decodeMat n (r + 1) (joinBits e1 e2) = snocRow (decodeMat n r e1) e2 := by
  funext i j
  by_cases hi : (i : Nat) < r
  · have hidx : (i : Nat) * n + j.val < n * r := idx_lt_mul hi j.isLt
    simp [decodeMat, snocRow, joinBits, Fin.val_mk, hi, hidx]
  · have hir : (i : Nat) = r := by have := i.isLt; omega
    have hnidx : ¬ ((i : Nat) * n + j.val < n * r) := by
      have hm : (i : Nat) * n = r * n := by rw [hir]
      have hm2 : r * n = n * r := Nat.mul_comm r n
      omega
    have hsub : ((i : Nat) * n + j.val) - n * r = j.val := by
      have hm : (i : Nat) * n = r * n := by rw [hir]
      have hm2 : r * n = n * r := Nat.mul_comm r n
      omega
    simp [decodeMat, snocRow, joinBits, Fin.val_mk, hi, hnidx, hsub]

/-- **Row-by-row enumeration.**  Summing the row-delta product over all Boolean
strings of length `n * r` equals summing over all functions `Fin r → Fin n`. -/
theorem witnessSum_rowDeltas (n : Nat)
    (hchar : ∀ k, 2 ≤ k → k ≤ n → nCast (R := R) k ≠ 0)
    (r : Nat) (Φ : (Fin r → Fin n → Bool) → R) :
    witnessSum (n * r) (fun e => rowDeltaProd n r (decodeMat n r e) * Φ (decodeMat n r e))
      = sumFunRect n r (fun f => Φ (matOfFun f)) := by
  induction r with
  | zero =>
      show (1 : R) * Φ (decodeMat n 0 (fun i => Fin.elim0 i))
        = Φ (matOfFun (fun i : Fin 0 => Fin.elim0 i))
      rw [CommSemiring.one_mul]
      congr 1
      funext i
      exact Fin.elim0 i
  | succ r ih =>
      show witnessSum (n * r + n)
        (fun e => rowDeltaProd n (r + 1) (decodeMat n (r + 1) e) * Φ (decodeMat n (r + 1) e))
        = sumFunRect n (r + 1) (fun f => Φ (matOfFun f))
      rw [witnessSum_split (n * r) n]
      -- collapse the last row, then apply the induction hypothesis
      have hstep : (fun e1 : Fin (n * r) → Bool =>
            witnessSum n (fun e2 => rowDeltaProd n (r + 1) (decodeMat n (r + 1) (joinBits e1 e2))
              * Φ (decodeMat n (r + 1) (joinBits e1 e2))))
          = (fun e1 : Fin (n * r) → Bool =>
            rowDeltaProd n r (decodeMat n r e1) *
              finSum (fun j : Fin n => Φ (snocRow (decodeMat n r e1) (onehotRow j)))) := by
        funext e1
        rw [show (fun e2 : Fin n → Bool =>
              rowDeltaProd n (r + 1) (decodeMat n (r + 1) (joinBits e1 e2))
                * Φ (decodeMat n (r + 1) (joinBits e1 e2)))
            = (fun e2 : Fin n → Bool =>
              rowDeltaProd n r (decodeMat n r e1) *
                (deltaVal n (rowSumR e2) * Φ (snocRow (decodeMat n r e1) e2))) from by
          funext e2
          rw [decode_join, rowDeltaProd_snoc]
          exact CommSemiring.mul_assoc (rowDeltaProd (R := R) n r (decodeMat n r e1))
            (deltaVal (R := R) n (rowSumR (R := R) e2)) (Φ (snocRow (decodeMat n r e1) e2))]
        rw [witnessSum_mul_left]
        rw [witnessSum_delta_row n hchar (K := fun e2 => Φ (snocRow (decodeMat n r e1) e2))]
      rw [hstep]
      rw [ih (Φ := fun M => finSum (fun j : Fin n => Φ (snocRow M (onehotRow j))))]
      -- match the `sumFunRect` recursion
      rw [show (fun f : Fin r → Fin n =>
              finSum (fun j : Fin n => Φ (snocRow (matOfFun f) (onehotRow j))))
            = (fun f : Fin r → Fin n =>
              finSum (fun j : Fin n => Φ (matOfFun (n := n) (r := r + 1) (extendFunN f j)))) from by
          funext f
          apply finSum_congr
          intro j
          rw [snocRow_matOfFun]]
      rfl



/-! ## The concrete verifier and the summation identity -/

/-- The bit at position `(i,j)` of a Boolean matrix, as an element of `R`. -/
def matBit (n : Nat) (M : Fin n → Fin n → Bool) (i j : Nat) : R :=
  if hi : i < n then (if hj : j < n then (if M ⟨i, hi⟩ ⟨j, hj⟩ then (1 : R) else 0) else 0) else 0

/-- Row sums of the verifier's witness block. -/
def permRowSum (n : Nat) (σ : Nat → R) (i : Nat) : R :=
  natSum n (fun j => σ (n * n + i * n + j))

/-- Column sums of the verifier's witness block. -/
def permColSum (n : Nat) (σ : Nat → R) (j : Nat) : R :=
  natSum n (fun i => σ (n * n + i * n + j))

/-- The `eps` factor over the whole witness block. -/
def permEpsProd (n : Nat) (σ : Nat → R) : R :=
  natProd n (fun i => natProd n (fun j => epsVal (σ (n * n + i * n + j))))

/-- The permutation-matrix indicator. -/
def permIndicator (n : Nat) (σ : Nat → R) : R :=
  natProd n (fun i => deltaVal n (permRowSum n σ i)) *
  natProd n (fun j => deltaVal n (permColSum n σ j)) *
  permEpsProd n σ

/-- The VNP verifier: indicator times the product-over-rows polynomial. -/
def permVerifier (n : Nat) (σ : Nat → R) : R :=
  permIndicator n σ * permRowProduct n σ

/-- The part of the verifier that P4 leaves to `Φ`, as a function of the
decoded witness matrix. -/
def permPhi (n : Nat) (σ : Nat → R) (M : Fin n → Fin n → Bool) : R :=
  natProd n (fun j => deltaVal n (natSum n (fun i => matBit n M i j))) *
  natProd n (fun i => natProd n (fun j => epsVal (matBit n M i j))) *
  natProd n (fun i => natSum n (fun j => matBit n M i j * σ (i * n + j)))

variable [Field R]

theorem natProd_one (k : Nat) : natProd (R := R) k (fun _ => 1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [natProd, ih, CommSemiring.one_mul]

theorem natProd_fin {n : Nat} (g' : Nat → R) (g : Fin n → R)
    (h : ∀ i (hi : i < n), g' i = g ⟨i, hi⟩) : natProd n g' = finProd g := by
  unfold finProd
  apply natProd_congr
  intro j hj
  rw [dif_pos hj]
  exact h j hj

/-- Combining an input assignment with a witness bit at a `y` coordinate. -/
theorem combine_y (n : Nat) (σ : Nat → R) (e : Fin (n * n) → Bool)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    combine (n * n) σ e (n * n + i * n + j)
      = (if e ⟨i * n + j, x_index_lt_sq n i j hi hj⟩ then (1 : R) else 0) := by
  unfold combine
  have hge : ¬ (n * n + i * n + j < n * n) := by omega
  rw [dif_neg hge]
  have hlt : (n * n + i * n + j) - n * n < n * n := by
    have := x_index_lt_sq n i j hi hj; omega
  rw [dif_pos hlt]
  have hfin : (⟨(n * n + i * n + j) - n * n, hlt⟩ : Fin (n * n))
      = ⟨i * n + j, x_index_lt_sq n i j hi hj⟩ := by
    apply Fin.ext
    show (n * n + i * n + j) - n * n = i * n + j
    omega
  rw [hfin]

/-- Combining leaves `x` coordinates unchanged. -/
theorem combine_x (n : Nat) (σ : Nat → R) (e : Fin (n * n) → Bool)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    combine (n * n) σ e (i * n + j) = σ (i * n + j) := by
  unfold combine
  rw [dif_pos (x_index_lt_sq n i j hi hj)]

theorem bit_eq (n : Nat) (e : Fin (n * n) → Bool) (i j : Nat) (hi : i < n) (hj : j < n) :
    (if e ⟨i * n + j, x_index_lt_sq n i j hi hj⟩ then (1 : R) else 0)
      = (if decodeMat n n e ⟨i, hi⟩ ⟨j, hj⟩ then (1 : R) else 0) := rfl

theorem permRowSum_combine (n : Nat) (σ : Nat → R) (e : Fin (n * n) → Bool)
    (i : Fin n) :
    permRowSum n (combine (n * n) σ e) i.val
      = rowSumR (R := R) (fun j => decodeMat n n e i j) := by
  unfold permRowSum rowSumR
  apply natSum_congr
  intro j hj
  rw [combine_y n σ e i.val j i.isLt hj, dif_pos hj] <;>
    exact bit_eq n e i.val j i.isLt hj

theorem permColSum_combine (n : Nat) (σ : Nat → R) (e : Fin (n * n) → Bool)
    (j : Fin n) :
    permColSum n (combine (n * n) σ e) j.val
      = rowSumR (R := R) (fun i => decodeMat n n e i j) := by
  unfold permColSum rowSumR
  apply natSum_congr
  intro i hi
  rw [combine_y n σ e i j.val hi j.isLt, dif_pos hi] <;>
    exact bit_eq n e i j.val hi j.isLt

theorem permEpsProd_combine (n : Nat) (σ : Nat → R) (e : Fin (n * n) → Bool) :
    permEpsProd n (combine (n * n) σ e)
      = natProd n (fun i => natProd n (fun j => epsVal (matBit n (decodeMat n n e) i j))) := by
  unfold permEpsProd
  apply natProd_congr
  intro i hi
  apply natProd_congr
  intro j hj
  rw [combine_y n σ e i j hi hj]
  congr 1
  unfold matBit
  rw [dif_pos hi, dif_pos hj] <;> exact bit_eq n e i j hi hj

theorem permRowProduct_combine (n : Nat) (σ : Nat → R) (e : Fin (n * n) → Bool) :
    permRowProduct n (combine (n * n) σ e)
      = natProd n (fun i => natSum n (fun j => matBit n (decodeMat n n e) i j * σ (i * n + j))) := by
  unfold permRowProduct
  apply natProd_congr
  intro i hi
  apply natSum_congr
  intro j hj
  rw [combine_y n σ e i j hi hj, combine_x n σ e i j hi hj]
  congr 1
  unfold matBit
  rw [dif_pos hi, dif_pos hj] <;> exact bit_eq n e i j hi hj

theorem mul4_regroup (a b c d : R) : ((a * b) * c) * d = a * ((b * c) * d) := by
  rw [CommSemiring.mul_assoc (a*b) c d, CommSemiring.mul_assoc a b (c*d),
      ← CommSemiring.mul_assoc b c d]

/-- The bridge: on a combined assignment the verifier is the row-delta product
times `permPhi` of the decoded matrix. -/
theorem permVerifier_combine (n : Nat) (σ : Nat → R) (e : Fin (n * n) → Bool) :
    permVerifier n (combine (n * n) σ e)
      = rowDeltaProd n n (decodeMat n n e) * permPhi n σ (decodeMat n n e) := by
  unfold permVerifier permIndicator permPhi
  have hrow : natProd n (fun i => deltaVal n (permRowSum n (combine (n * n) σ e) i))
      = finProd (fun i : Fin n =>
          deltaVal (R := R) n (rowSumR (R := R) (fun j => decodeMat n n e i j))) := by
    rw [show natProd n (fun i => deltaVal n (permRowSum n (combine (n * n) σ e) i))
          = natProd n (fun i => if h : i < n then
              deltaVal n (rowSumR (fun j => decodeMat n n e ⟨i, h⟩ j)) else 1) from by
        apply natProd_congr
        intro i hi
        rw [dif_pos hi, permRowSum_combine n σ e ⟨i, hi⟩]]
    rfl
  have hcol : natProd n (fun j => deltaVal n (permColSum n (combine (n * n) σ e) j))
      = natProd n (fun j => deltaVal n (natSum n (fun i => matBit n (decodeMat n n e) i j))) := by
    apply natProd_congr
    intro j hj
    rw [permColSum_combine n σ e ⟨j, hj⟩]
    congr 1
    -- rowSumR (fun i => decodeMat i ⟨j,hj⟩) = natSum (matBit)
    unfold rowSumR
    apply natSum_congr
    intro i hi
    rw [dif_pos hi]
    unfold matBit
    rw [dif_pos hi, dif_pos hj]
  have heps : permEpsProd n (combine (n * n) σ e)
      = natProd n (fun i => natProd n (fun j => epsVal (matBit n (decodeMat n n e) i j))) :=
    permEpsProd_combine n σ e
  have hrp : permRowProduct n (combine (n * n) σ e)
      = natProd n (fun i => natSum n (fun j => matBit n (decodeMat n n e) i j * σ (i * n + j))) :=
    permRowProduct_combine n σ e
  rw [hrow, hcol, heps, hrp]
  exact mul4_regroup _ _ _ _

theorem sumFunRect_congr (n r : Nat) {Ψ Ψ' : (Fin r → Fin n) → R}
    (h : ∀ f, Ψ f = Ψ' f) : sumFunRect n r Ψ = sumFunRect n r Ψ' := by
  induction r with
  | zero => exact h _
  | succ r ih =>
      show sumFunRect n r (fun f => finSum (fun j => Ψ (extendFunN f j)))
        = sumFunRect n r (fun f => finSum (fun j => Ψ' (extendFunN f j)))
      apply ih
      intro f
      apply finSum_congr
      intro j
      exact h _


theorem countOnes_congr {n : Nat} {r1 r2 : Fin n → Bool}
    (h : ∀ i, r1 i = r2 i) : countOnes r1 = countOnes r2 := by
  unfold countOnes
  apply natSumNat_congr
  intro j hj
  rw [dif_pos hj, dif_pos hj, h]

theorem matBit_col_eq {n : Nat} (M : Fin n → Fin n → Bool) (j : Nat) (hj : j < n) :
    natSum n (fun i => matBit n M i j) = rowSumR (R := R) (fun i => M i ⟨j, hj⟩) := by
  unfold rowSumR
  apply natSum_congr
  intro i hi
  unfold matBit
  simp only [dif_pos hi, dif_pos hj]

theorem deltaVal_matBit_col {n : Nat}
    (hchar : ∀ k, 2 ≤ k → k ≤ n → nCast (R := R) k ≠ 0)
    (M : Fin n → Fin n → Bool) (j : Nat) (hj : j < n) :
    deltaVal n (natSum n (fun i => matBit n M i j))
      = if countOnes (fun i => M i ⟨j, hj⟩) = 1 then (1 : R) else 0 := by
  rw [matBit_col_eq M j hj]
  exact deltaVal_rowSumR hchar _

theorem colCount_matOfFun {n : Nat} (f : Fin n → Fin n) (j : Fin n) :
    countOnes (fun i => matOfFun f i j) = countOnes (fun i => decide (f i = j)) := by
  apply countOnes_congr
  intro i
  unfold matOfFun onehotRow
  by_cases h : j = f i
  · simp [h]
  · have h' : ¬ (f i = j) := fun hh => h hh.symm
    simp [h, h']

/-- The column-delta product of `permPhi` on a one-hot matrix is the
permutation indicator. -/
theorem colProd_matOfFun (n : Nat)
    (hchar : ∀ k, 2 ≤ k → k ≤ n → nCast (R := R) k ≠ 0) (f : Fin n → Fin n) :
    natProd n (fun j => deltaVal n (natSum n (fun i => matBit n (matOfFun f) i j)))
      = if IsPerm f then (1 : R) else 0 := by
  by_cases hperm : IsPerm f
  · rw [if_pos hperm]
    rw [show natProd n (fun j => deltaVal n (natSum n (fun i => matBit n (matOfFun f) i j)))
          = natProd n (fun _ => (1 : R)) from by
      apply natProd_congr
      intro j hj
      rw [deltaVal_matBit_col hchar (matOfFun f) j hj, colCount_matOfFun]
      rw [if_pos (hperm ⟨j, hj⟩)]]
    exact natProd_one n
  · rw [if_neg hperm]
    have hnex : ∃ j : Fin n, countOnes (fun i => decide (f i = j)) ≠ 1 := by
      simpa [IsPerm] using (Classical.not_forall.mp hperm)
    obtain ⟨j, hj⟩ := hnex
    apply natProd_eq_zero_of_factor (n) _ j.val j.isLt
    rw [deltaVal_matBit_col hchar (matOfFun f) j.val j.isLt, colCount_matOfFun]
    rw [if_neg hj]

theorem epsProd_matOfFun (n : Nat) (f : Fin n → Fin n) :
    natProd n (fun i => natProd n (fun j => epsVal (matBit n (matOfFun f) i j))) = (1 : R) := by
  have hinner : ∀ (i : Nat) (hi : i < n),
      natProd n (fun j => epsVal (matBit n (matOfFun f) i j)) = (1 : R) := by
    intro i hi
    rw [show natProd n (fun j => epsVal (matBit n (matOfFun f) i j))
          = natProd n (fun _ => (1 : R)) from by
      apply natProd_congr
      intro j hj
      unfold matBit
      rw [dif_pos hi, dif_pos hj]
      by_cases hb : (matOfFun f ⟨i, hi⟩ ⟨j, hj⟩ = true)
      · simp [hb, epsVal_one]
      · simp [hb, epsVal_zero]]
    exact natProd_one n
  rw [show natProd n (fun i => natProd n (fun j => epsVal (matBit n (matOfFun f) i j)))
        = natProd n (fun _ => (1 : R)) from by
    apply natProd_congr
    intro i hi
    exact hinner i hi]
  exact natProd_one n

theorem rowProd_matOfFun (n : Nat) (σ : Nat → R) (f : Fin n → Fin n) :
    natProd n (fun i => natSum n (fun j => matBit n (matOfFun f) i j * σ (i * n + j)))
      = prodRows σ f := by
  have hrow : ∀ (i : Nat) (hi : i < n),
      natSum n (fun j => matBit n (matOfFun f) i j * σ (i * n + j))
        = σ (i * n + (f ⟨i, hi⟩).val) := by
    intro i hi
    refine natSum_eq_single (a := (f ⟨i, hi⟩).val) (f := fun j => matBit n (matOfFun f) i j * σ (i * n + j))
      (v := σ (i * n + (f ⟨i, hi⟩).val)) (f ⟨i, hi⟩).isLt ?_ ?_
    · unfold matBit
      rw [dif_pos hi, dif_pos (f ⟨i, hi⟩).isLt]
      congr 1
      unfold matOfFun onehotRow
      simp
      rw [CommSemiring.one_mul]
    · intro j hj hja
      unfold matBit
      rw [dif_pos hi, dif_pos hj]
      have hne : (⟨j, hj⟩ : Fin n) ≠ f ⟨i, hi⟩ := by
        intro he; apply hja; exact congrArg Fin.val he
      simp [matOfFun, onehotRow, hne, CommSemiring.zero_mul]
  rw [show natProd n (fun i => natSum n (fun j => matBit n (matOfFun f) i j * σ (i * n + j)))
        = natProd n (fun i => if h : i < n then σ (i * n + (f ⟨i, h⟩).val) else 1) from by
      apply natProd_congr
      intro i hi
      rw [dif_pos hi, hrow i hi]]
  exact natProd_fin _ (fun i : Fin n => σ (i.val * n + (f i).val))
    (fun i hi => by rw [dif_pos hi])

theorem permPhi_matOfFun (n : Nat)
    (hchar : ∀ k, 2 ≤ k → k ≤ n → nCast (R := R) k ≠ 0)
    (σ : Nat → R) (f : Fin n → Fin n) :
    permPhi n σ (matOfFun f) = if IsPerm f then prodRows σ f else 0 := by
  unfold permPhi
  rw [colProd_matOfFun n hchar f, epsProd_matOfFun n f, rowProd_matOfFun n σ f]
  by_cases h : IsPerm f
  · simp [h, CommSemiring.one_mul]
  · simp [h, CommSemiring.zero_mul]

/-- **The sum identity.**  Summing the VNP verifier over all Boolean witnesses
gives the permanent, under the characteristic hypothesis. -/
theorem witnessSum_permVerifier (n : Nat)
    (hchar : ∀ k, 2 ≤ k → k ≤ n → nCast (R := R) k ≠ 0) (σ : Nat → R) :
    witnessSum (n * n) (fun e => permVerifier n (combine (n * n) σ e)) = perm n σ := by
  rw [witnessSum_congr (fun e => permVerifier_combine n σ e)]
  rw [witnessSum_rowDeltas n hchar n (permPhi n σ)]
  rw [sumFunRect_congr n n (fun f => permPhi_matOfFun n hchar σ f)]
  unfold perm sumFunctions
  rfl


/-! ## A polynomial-size circuit for the indicator -/

def linSubCircuit (k : Nat) (t : ArithCircuit R) : ArithCircuit R :=
  ArithCircuit.add (ArithCircuit.const (nCast (R := R) k))
    (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) t)

def deltaCircuit (n : Nat) (t : ArithCircuit R) : ArithCircuit R :=
  ArithCircuit.mul
    (ArithCircuit.mul t (prodRange (n - 1) (fun idx => linSubCircuit (idx + 2) t)))
    (ArithCircuit.const (Field.inv (deltaDenom n)))

def rowSumCircuit (n i : Nat) : ArithCircuit R :=
  sumRange n (fun j => ArithCircuit.var (n * n + i * n + j))

def colSumCircuit (n j : Nat) : ArithCircuit R :=
  sumRange n (fun i => ArithCircuit.var (n * n + i * n + j))

def epsCircuit (v : ArithCircuit R) : ArithCircuit R :=
  ArithCircuit.add (ArithCircuit.const 1)
    (ArithCircuit.mul (ArithCircuit.const (negOne (R := R)))
      (ArithCircuit.mul v (ArithCircuit.add (ArithCircuit.const 1)
        (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) v))))

def epsBlockCircuit (n : Nat) : ArithCircuit R :=
  prodRange n (fun i => prodRange n (fun j => epsCircuit (ArithCircuit.var (n * n + i * n + j))))

def indicatorCircuit (n : Nat) : ArithCircuit R :=
  ArithCircuit.mul
    (ArithCircuit.mul
      (prodRange n (fun i => deltaCircuit n (rowSumCircuit n i)))
      (prodRange n (fun j => deltaCircuit n (colSumCircuit n j))))
    (epsBlockCircuit n)

theorem eval_linSubCircuit (k : Nat) (t : ArithCircuit R) (σ : Nat → R) :
    (linSubCircuit k t).eval σ = nCast k + negOne * t.eval σ := by
  simp [linSubCircuit, ArithCircuit.eval]

theorem eval_deltaCircuit (n : Nat) (t : ArithCircuit R) (σ : Nat → R) :
    (deltaCircuit n t).eval σ = deltaVal n (t.eval σ) := by
  unfold deltaCircuit deltaVal
  show (t.eval σ * (prodRange (n - 1) (fun idx => linSubCircuit (idx + 2) t)).eval σ)
      * Field.inv (deltaDenom n)
    = (t.eval σ * natProd (n - 1) (fun idx => nCast (idx + 2) + negOne * t.eval σ))
      * Field.inv (deltaDenom n)
  rw [eval_prodRange]
  rw [show natProd (n - 1) (fun idx => (linSubCircuit (idx + 2) t).eval σ)
        = natProd (n - 1) (fun idx => nCast (idx + 2) + negOne * t.eval σ) from by
      apply natProd_congr
      intro j hj
      rw [eval_linSubCircuit]]

theorem eval_rowSumCircuit (n i : Nat) (σ : Nat → R) :
    (rowSumCircuit n i).eval σ = permRowSum n σ i := by
  unfold rowSumCircuit permRowSum
  rw [eval_sumRange]
  simp [ArithCircuit.eval]

theorem eval_colSumCircuit (n j : Nat) (σ : Nat → R) :
    (colSumCircuit n j).eval σ = permColSum n σ j := by
  unfold colSumCircuit permColSum
  rw [eval_sumRange]
  simp [ArithCircuit.eval]

theorem eval_epsCircuit (v : ArithCircuit R) (σ : Nat → R) :
    (epsCircuit v).eval σ = epsVal (v.eval σ) := by
  unfold epsCircuit epsVal
  simp [ArithCircuit.eval]

theorem eval_epsBlockCircuit (n : Nat) (σ : Nat → R) :
    (epsBlockCircuit n).eval σ = permEpsProd n σ := by
  unfold epsBlockCircuit permEpsProd
  rw [eval_prodRange]
  apply natProd_congr
  intro i hi
  rw [eval_prodRange]
  apply natProd_congr
  intro j hj
  rw [eval_epsCircuit]
  simp [ArithCircuit.eval]

theorem eval_indicatorCircuit (n : Nat) (σ : Nat → R) :
    (indicatorCircuit n).eval σ = permIndicator n σ := by
  unfold indicatorCircuit permIndicator
  show ((prodRange n (fun i => deltaCircuit n (rowSumCircuit n i))).eval σ
        * (prodRange n (fun j => deltaCircuit n (colSumCircuit n j))).eval σ)
        * (epsBlockCircuit n).eval σ
    = (natProd n (fun i => deltaVal n (permRowSum n σ i))
        * natProd n (fun j => deltaVal n (permColSum n σ j))) * permEpsProd n σ
  rw [eval_prodRange, eval_prodRange, eval_epsBlockCircuit]
  rw [show natProd n (fun i => (deltaCircuit n (rowSumCircuit n i)).eval σ)
        = natProd n (fun i => deltaVal n (permRowSum n σ i)) from by
      apply natProd_congr
      intro i hi
      rw [eval_deltaCircuit, eval_rowSumCircuit]]
  rw [show natProd n (fun j => (deltaCircuit n (colSumCircuit n j)).eval σ)
        = natProd n (fun j => deltaVal n (permColSum n σ j)) from by
      apply natProd_congr
      intro j hj
      rw [eval_deltaCircuit, eval_colSumCircuit]]


/-! ## Polynomial size and degree bounds

Each constructor is handled by itself, so `omega` only ever sees small numerals
and a handful of atoms; the circuit is never unfolded as a whole.  All bounds
are coarse powers `(n+2)^e` with `e ≤ 100`. -/

theorem add_sizes_le_pow' {P a b k1 k2 K : Nat} (hP : 2 ≤ P)
    (ha : a ≤ P ^ k1) (hb : b ≤ P ^ k2) (hK : k1 + k2 + 2 ≤ K) :
    a + b + 1 ≤ P ^ K :=
  Nat.le_trans (add_sizes_le_pow hP ha hb) (Nat.pow_le_pow_right (by omega) hK)

theorem sum_degrees_le_pow' {P d1 d2 k1 k2 K : Nat} (hP : 2 ≤ P)
    (h1 : d1 ≤ P ^ k1) (h2 : d2 ≤ P ^ k2) (hK : k1 + k2 + 2 ≤ K) :
    d1 + d2 ≤ P ^ K :=
  Nat.le_trans (sum_degrees_le_pow hP h1 h2) (Nat.pow_le_pow_right (by omega) hK)

theorem max_degrees_le_pow' {P d1 d2 k1 k2 K : Nat} (hP : 2 ≤ P)
    (h1 : d1 ≤ P ^ k1) (h2 : d2 ≤ P ^ k2) (hK : k1 + k2 + 2 ≤ K) :
    max d1 d2 ≤ P ^ K :=
  Nat.le_trans (max_degrees_le_pow hP h1 h2) (Nat.pow_le_pow_right (by omega) hK)

theorem size_prodRange_pow' {P len k : Nat} (hP : 2 ≤ P) (hlen : len + 1 ≤ P)
    (f : Nat → ArithCircuit R) (h : ∀ j, j < len → (f j).size ≤ P ^ k) :
    (prodRange len f).size ≤ P ^ (k + 2) := by
  have hb := size_prodRange_le len f (P ^ k) h
  have hpk : 1 ≤ P ^ k := Nat.one_le_pow k P (by omega)
  have ha : P ^ k + 1 ≤ 2 * P ^ k := by omega
  have hb2 : 2 * P ^ k ≤ P * P ^ k := Nat.mul_le_mul_right _ hP
  have hc : P * P ^ k = P ^ (k + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have h1 : P ^ k + 1 ≤ P ^ (k + 1) := Nat.le_trans ha (Nat.le_trans hb2 (Nat.le_of_eq hc))
  have h2 : (P ^ k + 1) * (len + 1) ≤ P ^ (k + 1) * P := by
    calc (P ^ k + 1) * (len + 1) ≤ P ^ (k + 1) * (len + 1) := Nat.mul_le_mul_right _ h1
      _ ≤ P ^ (k + 1) * P := Nat.mul_le_mul_left _ hlen
  have h3 : P ^ (k + 1) * P = P ^ (k + 2) := by rw [← Nat.pow_succ]
  exact Nat.le_trans hb (Nat.le_trans h2 (Nat.le_of_eq h3))

theorem degree_prodRange_pow' {P len k : Nat} (hP : 2 ≤ P) (hlen : len ≤ P)
    (f : Nat → ArithCircuit R) (h : ∀ j, j < len → (f j).formalDegree ≤ P ^ k) :
    (prodRange len f).formalDegree ≤ P ^ (k + 1) := by
  have hb := degree_prodRange_le len f (P ^ k) h
  have h1 : P ^ k * len ≤ P ^ k * P := Nat.mul_le_mul_left _ hlen
  have h2 : P ^ k * P = P ^ (k + 1) := by rw [← Nat.pow_succ]
  exact Nat.le_trans hb (Nat.le_trans h1 (Nat.le_of_eq h2))

theorem size_rowSumCircuit_le' (i : Nat) :
    (rowSumCircuit (R := R) n i).size ≤ (n + 2) ^ 2 := by
  unfold rowSumCircuit
  have h := size_sumRange_le n (fun j => ArithCircuit.var (R := R) (n * n + i * n + j)) 1
    (fun _ _ => by show (1 : Nat) ≤ 1; omega)
  have hh := Nat.mul_le_mul (show (2 : Nat) ≤ n + 2 by omega) (show (n + 1 : Nat) ≤ n + 2 by omega)
  exact Nat.le_trans h (by simpa [Nat.pow_two] using hh)

theorem degree_rowSumCircuit_le' (i : Nat) :
    (rowSumCircuit (R := R) n i).formalDegree ≤ (n + 2) ^ 2 := by
  unfold rowSumCircuit
  have h := degree_sumRange_le n (fun j => ArithCircuit.var (R := R) (n * n + i * n + j)) 1
    (fun _ _ => by show (1 : Nat) ≤ 1; omega)
  have h1 : (1 : Nat) ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 (n + 2) (by omega)
  omega

theorem vars_rowSumCircuit' (i : Nat) (hi : i < n) :
    (rowSumCircuit (R := R) n i).VarsBelow ((n + 2) ^ 100) := by
  unfold rowSumCircuit
  apply varsBelow_sumRange
  intro j hj
  exact Nat.lt_of_lt_of_le (y_index_lt n i j hi hj)
    (Nat.le_trans (two_sq_le_pow_twelve n) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem size_colSumCircuit_le' (j : Nat) :
    (colSumCircuit (R := R) n j).size ≤ (n + 2) ^ 2 := by
  unfold colSumCircuit
  have h := size_sumRange_le n (fun i => ArithCircuit.var (R := R) (n * n + i * n + j)) 1
    (fun _ _ => by show (1 : Nat) ≤ 1; omega)
  have hh := Nat.mul_le_mul (show (2 : Nat) ≤ n + 2 by omega) (show (n + 1 : Nat) ≤ n + 2 by omega)
  exact Nat.le_trans h (by simpa [Nat.pow_two] using hh)

theorem degree_colSumCircuit_le' (j : Nat) :
    (colSumCircuit (R := R) n j).formalDegree ≤ (n + 2) ^ 2 := by
  unfold colSumCircuit
  have h := degree_sumRange_le n (fun i => ArithCircuit.var (R := R) (n * n + i * n + j)) 1
    (fun _ _ => by show (1 : Nat) ≤ 1; omega)
  have h1 : (1 : Nat) ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 (n + 2) (by omega)
  omega

theorem vars_colSumCircuit' (j : Nat) (hj : j < n) :
    (colSumCircuit (R := R) n j).VarsBelow ((n + 2) ^ 100) := by
  unfold colSumCircuit
  apply varsBelow_sumRange
  intro i hi
  exact Nat.lt_of_lt_of_le (y_index_lt n i j hi hj)
    (Nat.le_trans (two_sq_le_pow_twelve n) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem size_linSubCircuit_le' (k : Nat) (t : ArithCircuit R) (hk : t.size ≤ (n + 2) ^ 2) :
    (linSubCircuit (R := R) k t).size ≤ (n + 2) ^ 6 := by
  have hP : 2 ≤ n + 2 := by omega
  have hc : (ArithCircuit.const (nCast (R := R) k)).size ≤ (n + 2) ^ 0 := by show (1 : Nat) ≤ 1; omega
  have hm : (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) t).size ≤ (n + 2) ^ (0 + 2 + 2) :=
    add_sizes_le_pow hP hc hk
  show (ArithCircuit.add (ArithCircuit.const (nCast (R := R) k))
        (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) t)).size ≤ (n + 2) ^ 6
  exact add_sizes_le_pow' hP hc hm (by omega)

theorem degree_linSubCircuit_le' (k : Nat) (t : ArithCircuit R) (hk : t.formalDegree ≤ (n + 2) ^ 2) :
    (linSubCircuit (R := R) k t).formalDegree ≤ (n + 2) ^ 6 := by
  have hP : 2 ≤ n + 2 := by omega
  have hc : (ArithCircuit.const (nCast (R := R) k)).formalDegree ≤ (n + 2) ^ 0 := by show (0 : Nat) ≤ 1; omega
  have hm : (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) t).formalDegree ≤ (n + 2) ^ (0 + 2 + 2) :=
    sum_degrees_le_pow hP hc hk
  show (ArithCircuit.add (ArithCircuit.const (nCast (R := R) k))
        (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) t)).formalDegree ≤ (n + 2) ^ 6
  exact max_degrees_le_pow' hP hc hm (by omega)

theorem vars_linSubCircuit' (k : Nat) (t : ArithCircuit R) (hv : t.VarsBelow ((n + 2) ^ 100)) :
    (linSubCircuit (R := R) k t).VarsBelow ((n + 2) ^ 100) := by
  unfold linSubCircuit
  exact ⟨trivial, ⟨trivial, hv⟩⟩

theorem size_deltaCircuit_le' (t : ArithCircuit R) (hk : t.size ≤ (n + 2) ^ 2) :
    (deltaCircuit (R := R) n t).size ≤ (n + 2) ^ 14 := by
  have hP : 2 ≤ n + 2 := by omega
  have hlin : ∀ j, j < n - 1 → (linSubCircuit (R := R) (j + 2) t).size ≤ (n + 2) ^ 6 :=
    fun j _ => size_linSubCircuit_le' (j + 2) t hk
  have hfac : (prodRange (n - 1) (fun idx => linSubCircuit (R := R) (idx + 2) t)).size ≤ (n + 2) ^ 8 :=
    size_prodRange_pow' hP (by omega : (n - 1) + 1 ≤ n + 2) _ hlin
  have hmul : (ArithCircuit.mul t (prodRange (n - 1) (fun idx => linSubCircuit (R := R) (idx + 2) t))).size
      ≤ (n + 2) ^ (2 + 8 + 2) := add_sizes_le_pow hP hk hfac
  have hc : (ArithCircuit.const (Field.inv (R := R) (deltaDenom (R := R) n))).size ≤ (n + 2) ^ 0 := by
    show (1 : Nat) ≤ 1; omega
  show (ArithCircuit.mul (ArithCircuit.mul t
        (prodRange (n - 1) (fun idx => linSubCircuit (R := R) (idx + 2) t)))
        (ArithCircuit.const (Field.inv (R := R) (deltaDenom (R := R) n)))).size ≤ (n + 2) ^ 14
  exact add_sizes_le_pow' hP hmul hc (by omega)

theorem degree_deltaCircuit_le' (t : ArithCircuit R) (hk : t.formalDegree ≤ (n + 2) ^ 2) :
    (deltaCircuit (R := R) n t).formalDegree ≤ (n + 2) ^ 14 := by
  have hP : 2 ≤ n + 2 := by omega
  have hlin : ∀ j, j < n - 1 → (linSubCircuit (R := R) (j + 2) t).formalDegree ≤ (n + 2) ^ 6 :=
    fun j _ => degree_linSubCircuit_le' (j + 2) t hk
  have hfac : (prodRange (n - 1) (fun idx => linSubCircuit (R := R) (idx + 2) t)).formalDegree
      ≤ (n + 2) ^ 7 :=
    degree_prodRange_pow' hP (by omega : n - 1 ≤ n + 2) _ hlin
  have hmul : (ArithCircuit.mul t (prodRange (n - 1) (fun idx => linSubCircuit (R := R) (idx + 2) t))).formalDegree
      ≤ (n + 2) ^ (2 + 7 + 2) := sum_degrees_le_pow hP hk hfac
  have hc : (ArithCircuit.const (Field.inv (R := R) (deltaDenom (R := R) n))).formalDegree ≤ (n + 2) ^ 0 := by
    show (0 : Nat) ≤ 1; omega
  show (ArithCircuit.mul (ArithCircuit.mul t
        (prodRange (n - 1) (fun idx => linSubCircuit (R := R) (idx + 2) t)))
        (ArithCircuit.const (Field.inv (R := R) (deltaDenom (R := R) n)))).formalDegree ≤ (n + 2) ^ 14
  exact sum_degrees_le_pow' hP hmul hc (by omega)

theorem vars_deltaCircuit' (t : ArithCircuit R) (hv : t.VarsBelow ((n + 2) ^ 100)) :
    (deltaCircuit (R := R) n t).VarsBelow ((n + 2) ^ 100) := by
  have hlin : ∀ j, j < n - 1 →
      (linSubCircuit (R := R) (j + 2) t).VarsBelow ((n + 2) ^ 100) :=
    fun j _ => vars_linSubCircuit' (j + 2) t hv
  have hfac : (prodRange (n - 1) (fun idx => linSubCircuit (R := R) (idx + 2) t)).VarsBelow ((n + 2) ^ 100) :=
    varsBelow_prodRange (n - 1) (fun idx => linSubCircuit (R := R) (idx + 2) t) _ hlin
  unfold deltaCircuit
  exact ⟨⟨hv, hfac⟩, trivial⟩

theorem size_rowDeltaProd_le :
    (prodRange n (fun i => deltaCircuit (R := R) n (rowSumCircuit (R := R) n i))).size ≤ (n + 2) ^ 20 := by
  have hP : 2 ≤ n + 2 := by omega
  have hf : ∀ i, i < n → (deltaCircuit (R := R) n (rowSumCircuit (R := R) n i)).size ≤ (n + 2) ^ 14 :=
    fun i _ => size_deltaCircuit_le' _ (size_rowSumCircuit_le' i)
  have h := size_prodRange_pow' hP (by omega : n + 1 ≤ n + 2) _ hf
  exact Nat.le_trans h (Nat.pow_le_pow_right (by omega) (by omega))

theorem size_colDeltaProd_le :
    (prodRange n (fun j => deltaCircuit (R := R) n (colSumCircuit (R := R) n j))).size ≤ (n + 2) ^ 20 := by
  have hP : 2 ≤ n + 2 := by omega
  have hf : ∀ j, j < n → (deltaCircuit (R := R) n (colSumCircuit (R := R) n j)).size ≤ (n + 2) ^ 14 :=
    fun j _ => size_deltaCircuit_le' _ (size_colSumCircuit_le' j)
  have h := size_prodRange_pow' hP (by omega : n + 1 ≤ n + 2) _ hf
  exact Nat.le_trans h (Nat.pow_le_pow_right (by omega) (by omega))

theorem degree_rowDeltaProd_le :
    (prodRange n (fun i => deltaCircuit (R := R) n (rowSumCircuit (R := R) n i))).formalDegree ≤ (n + 2) ^ 20 := by
  have hP : 2 ≤ n + 2 := by omega
  have hf : ∀ i, i < n → (deltaCircuit (R := R) n (rowSumCircuit (R := R) n i)).formalDegree ≤ (n + 2) ^ 14 :=
    fun i _ => degree_deltaCircuit_le' _ (degree_rowSumCircuit_le' i)
  have h := degree_prodRange_pow' hP (by omega : n ≤ n + 2) _ hf
  exact Nat.le_trans h (Nat.pow_le_pow_right (by omega) (by omega))

theorem degree_colDeltaProd_le :
    (prodRange n (fun j => deltaCircuit (R := R) n (colSumCircuit (R := R) n j))).formalDegree ≤ (n + 2) ^ 20 := by
  have hP : 2 ≤ n + 2 := by omega
  have hf : ∀ j, j < n → (deltaCircuit (R := R) n (colSumCircuit (R := R) n j)).formalDegree ≤ (n + 2) ^ 14 :=
    fun j _ => degree_deltaCircuit_le' _ (degree_colSumCircuit_le' j)
  have h := degree_prodRange_pow' hP (by omega : n ≤ n + 2) _ hf
  exact Nat.le_trans h (Nat.pow_le_pow_right (by omega) (by omega))

theorem vars_rowDeltaProd_le :
    (prodRange n (fun i => deltaCircuit (R := R) n (rowSumCircuit (R := R) n i))).VarsBelow ((n + 2) ^ 100) := by
  apply varsBelow_prodRange
  intro i hi
  exact vars_deltaCircuit' _ (vars_rowSumCircuit' i hi)

theorem vars_colDeltaProd_le :
    (prodRange n (fun j => deltaCircuit (R := R) n (colSumCircuit (R := R) n j))).VarsBelow ((n + 2) ^ 100) := by
  apply varsBelow_prodRange
  intro j hj
  exact vars_deltaCircuit' _ (vars_colSumCircuit' j hj)


set_option maxHeartbeats 1000000 in
theorem size_epsCircuit_le' (v : ArithCircuit R) (hv : v.size ≤ (n + 2) ^ 2) :
    (epsCircuit (R := R) v).size ≤ (n + 2) ^ 14 := by
  have hP : 2 ≤ n + 2 := by omega
  have hc : (ArithCircuit.const (1 : R)).size ≤ (n + 2) ^ 0 := by show (1 : Nat) ≤ 1; omega
  have hcn : (ArithCircuit.const (negOne (R := R))).size ≤ (n + 2) ^ 0 := by show (1 : Nat) ≤ 1; omega
  have hm1 : (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) v).size ≤ (n + 2) ^ (0 + 2 + 2) :=
    add_sizes_le_pow hP hcn hv
  have ha1 : (ArithCircuit.add (ArithCircuit.const (1 : R))
        (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) v)).size ≤ (n + 2) ^ (0 + 4 + 2) :=
    add_sizes_le_pow hP hc hm1
  have hm2 : (ArithCircuit.mul v (ArithCircuit.add (ArithCircuit.const (1 : R))
        (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) v))).size ≤ (n + 2) ^ (2 + 6 + 2) :=
    add_sizes_le_pow hP hv ha1
  have hm3 : (ArithCircuit.mul (ArithCircuit.const (negOne (R := R)))
        (ArithCircuit.mul v (ArithCircuit.add (ArithCircuit.const (1 : R))
          (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) v)))).size ≤ (n + 2) ^ (0 + 10 + 2) :=
    add_sizes_le_pow hP hcn hm2
  unfold epsCircuit
  exact add_sizes_le_pow' hP hc hm3 (by omega)

set_option maxHeartbeats 1000000 in
theorem degree_epsCircuit_le' (v : ArithCircuit R) (hv : v.formalDegree ≤ (n + 2) ^ 2) :
    (epsCircuit (R := R) v).formalDegree ≤ (n + 2) ^ 14 := by
  have hP : 2 ≤ n + 2 := by omega
  have hc : (ArithCircuit.const (1 : R)).formalDegree ≤ (n + 2) ^ 0 := by show (0 : Nat) ≤ 1; omega
  have hcn : (ArithCircuit.const (negOne (R := R))).formalDegree ≤ (n + 2) ^ 0 := by show (0 : Nat) ≤ 1; omega
  have hm1 : (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) v).formalDegree ≤ (n + 2) ^ (0 + 2 + 2) :=
    sum_degrees_le_pow hP hcn hv
  have ha1 : (ArithCircuit.add (ArithCircuit.const (1 : R))
        (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) v)).formalDegree ≤ (n + 2) ^ (0 + 4 + 2) :=
    max_degrees_le_pow' hP hc hm1 (by omega)
  have hm2 : (ArithCircuit.mul v (ArithCircuit.add (ArithCircuit.const (1 : R))
        (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) v))).formalDegree ≤ (n + 2) ^ (2 + 6 + 2) :=
    sum_degrees_le_pow hP hv ha1
  have hm3 : (ArithCircuit.mul (ArithCircuit.const (negOne (R := R)))
        (ArithCircuit.mul v (ArithCircuit.add (ArithCircuit.const (1 : R))
          (ArithCircuit.mul (ArithCircuit.const (negOne (R := R))) v)))).formalDegree ≤ (n + 2) ^ (0 + 10 + 2) :=
    sum_degrees_le_pow hP hcn hm2
  unfold epsCircuit
  exact max_degrees_le_pow' hP hc hm3 (by omega)

theorem vars_epsCircuit' (v : ArithCircuit R) (hv : v.VarsBelow ((n + 2) ^ 100)) :
    (epsCircuit (R := R) v).VarsBelow ((n + 2) ^ 100) := by
  unfold epsCircuit
  exact ⟨trivial, ⟨trivial, ⟨hv, ⟨trivial, ⟨trivial, hv⟩⟩⟩⟩⟩

theorem size_epsBlockCircuit_le :
    (epsBlockCircuit (R := R) n).size ≤ (n + 2) ^ 20 := by
  have hP : 2 ≤ n + 2 := by omega
  have hvar : ∀ i j, i < n → j < n →
      (ArithCircuit.var (R := R) (n * n + i * n + j)).size ≤ (n + 2) ^ 2 := by
    intro i j _ _; show (1 : Nat) ≤ (n + 2) ^ 2; exact Nat.one_le_pow 2 (n + 2) (by omega)
  have heps : ∀ i j, i < n → j < n →
      (epsCircuit (R := R) (ArithCircuit.var (R := R) (n * n + i * n + j))).size ≤ (n + 2) ^ 14 :=
    fun i j hi hj => size_epsCircuit_le' _ (hvar i j hi hj)
  have hinner : ∀ i, i < n →
      (prodRange n (fun j => epsCircuit (R := R) (ArithCircuit.var (R := R) (n * n + i * n + j)))).size
        ≤ (n + 2) ^ 16 := by
    intro i hi
    exact size_prodRange_pow' hP (by omega : n + 1 ≤ n + 2) _ (fun j hj => heps i j hi hj)
  have houter : (prodRange n (fun i => prodRange n (fun j =>
        epsCircuit (R := R) (ArithCircuit.var (R := R) (n * n + i * n + j))))).size ≤ (n + 2) ^ 18 :=
    size_prodRange_pow' hP (by omega : n + 1 ≤ n + 2) _ hinner
  unfold epsBlockCircuit
  exact Nat.le_trans houter (Nat.pow_le_pow_right (by omega) (by omega))

theorem degree_epsBlockCircuit_le :
    (epsBlockCircuit (R := R) n).formalDegree ≤ (n + 2) ^ 20 := by
  have hP : 2 ≤ n + 2 := by omega
  have hvar : ∀ i j, i < n → j < n →
      (ArithCircuit.var (R := R) (n * n + i * n + j)).formalDegree ≤ (n + 2) ^ 2 := by
    intro i j _ _; show (1 : Nat) ≤ (n + 2) ^ 2; exact Nat.one_le_pow 2 (n + 2) (by omega)
  have heps : ∀ i j, i < n → j < n →
      (epsCircuit (R := R) (ArithCircuit.var (R := R) (n * n + i * n + j))).formalDegree ≤ (n + 2) ^ 14 :=
    fun i j hi hj => degree_epsCircuit_le' _ (hvar i j hi hj)
  have hinner : ∀ i, i < n →
      (prodRange n (fun j => epsCircuit (R := R) (ArithCircuit.var (R := R) (n * n + i * n + j)))).formalDegree
        ≤ (n + 2) ^ 15 := by
    intro i hi
    exact degree_prodRange_pow' hP (by omega : n ≤ n + 2) _ (fun j hj => heps i j hi hj)
  have houter : (prodRange n (fun i => prodRange n (fun j =>
        epsCircuit (R := R) (ArithCircuit.var (R := R) (n * n + i * n + j))))).formalDegree ≤ (n + 2) ^ 16 :=
    degree_prodRange_pow' hP (by omega : n ≤ n + 2) _ hinner
  unfold epsBlockCircuit
  exact Nat.le_trans houter (Nat.pow_le_pow_right (by omega) (by omega))

theorem vars_epsBlockCircuit_le :
    (epsBlockCircuit (R := R) n).VarsBelow ((n + 2) ^ 100) := by
  unfold epsBlockCircuit
  apply varsBelow_prodRange
  intro i hi
  apply varsBelow_prodRange
  intro j hj
  apply vars_epsCircuit'
  show (n * n + i * n + j) < (n + 2) ^ 100
  exact Nat.lt_of_lt_of_le (y_index_lt n i j hi hj)
    (Nat.le_trans (two_sq_le_pow_twelve n) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem size_indicatorCircuit_le :
    (indicatorCircuit (R := R) n).size ≤ (n + 2) ^ 100 := by
  have hP : 2 ≤ n + 2 := by omega
  have hAB : (ArithCircuit.mul
        (prodRange n (fun i => deltaCircuit (R := R) n (rowSumCircuit (R := R) n i)))
        (prodRange n (fun j => deltaCircuit (R := R) n (colSumCircuit (R := R) n j)))).size
      ≤ (n + 2) ^ (20 + 20 + 2) := add_sizes_le_pow hP size_rowDeltaProd_le size_colDeltaProd_le
  unfold indicatorCircuit
  exact add_sizes_le_pow' hP hAB size_epsBlockCircuit_le (by omega)

theorem degree_indicatorCircuit_le :
    (indicatorCircuit (R := R) n).formalDegree ≤ (n + 2) ^ 100 := by
  have hP : 2 ≤ n + 2 := by omega
  have hAB : (ArithCircuit.mul
        (prodRange n (fun i => deltaCircuit (R := R) n (rowSumCircuit (R := R) n i)))
        (prodRange n (fun j => deltaCircuit (R := R) n (colSumCircuit (R := R) n j)))).formalDegree
      ≤ (n + 2) ^ (20 + 20 + 2) := sum_degrees_le_pow hP degree_rowDeltaProd_le degree_colDeltaProd_le
  unfold indicatorCircuit
  exact sum_degrees_le_pow' hP hAB degree_epsBlockCircuit_le (by omega)

theorem vars_indicatorCircuit_le :
    (indicatorCircuit (R := R) n).VarsBelow ((n + 2) ^ 100) := by
  unfold indicatorCircuit
  exact ⟨⟨vars_rowDeltaProd_le, vars_colDeltaProd_le⟩, vars_epsBlockCircuit_le⟩

theorem permIndicator_in_VP : InVP (permIndicator (R := R)) := by
  refine ⟨100, fun n => ⟨indicatorCircuit n, ?_, ?_, ?_, ?_⟩⟩
  · intro σ; exact eval_indicatorCircuit n σ
  · exact vars_indicatorCircuit_le
  · exact size_indicatorCircuit_le
  · exact degree_indicatorCircuit_le

theorem permVerifier_in_VP : InVP (permVerifier (R := R)) :=
  InVP.mul permIndicator_in_VP (permRowProduct_in_VP (R := R))

theorem perm_in_VNP (hchar : ∀ (n k : Nat), 2 ≤ k → k ≤ n → nCast (R := R) k ≠ 0) :
    InVNP (perm (R := R)) := by
  refine ⟨fun n => n * n, 2, fun n => n * n, 2, permVerifier, ?_, ?_, permVerifier_in_VP, ?_⟩
  · intro n; show n * n ≤ (n + 2) ^ 2; rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  · intro n; show n * n ≤ (n + 2) ^ 2; rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  · intro n σ; exact (witnessSum_permVerifier n (hchar n) σ).symm

end PVNP
