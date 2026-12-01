/-
Legendre pairs and the bordered two-circulant Hadamard construction.

A *Legendre pair* of odd length `ℓ` is a pair of `±1` sequences `a b` on
`Fin ℓ` whose periodic autocorrelations sum to `-2` at every nonzero shift:

  `P a s + P b s = -2`,   `s ≠ 0`,
  `P x s = Σ_j x j * x (j + s)`   (indices mod `ℓ`).

The bordered two-circulant array of order `2ℓ + 2` (Fletcher–Gysin–Seberry) is
Hadamard.  Everything is over `Int` (so subtraction is available) and uses no
`sorry` and no axioms.  The `Fin ℓ → Int` interface is obtained by periodising.
-/

namespace PVNP
namespace Legendre

/-! ## Window sums

`wsum x c n = x c + x (c+1) + ⋯ + x (c+n-1)`.  Recursing on the *window
length* keeps every lemma a straight induction, and cyclic shifts are handled
by periodicity rather than by any reindexing bijection. -/

/-- Sum of `n` consecutive values of `x`, starting at `c`. -/
def wsum (x : Nat → Int) (c : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => x c + wsum x (c + 1) n

@[simp] theorem wsum_zero (x : Nat → Int) (c : Nat) : wsum x c 0 = 0 := rfl

theorem wsum_succ (x : Nat → Int) (c n : Nat) :
    wsum x c (n + 1) = x c + wsum x (c + 1) n := rfl

theorem wsum_congr {x y : Nat → Int} (h : ∀ k, x k = y k) (c n : Nat) :
    wsum x c n = wsum y c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [wsum]
    rw [h c, ih (c + 1)]

theorem wsum_add (x y : Nat → Int) (c n : Nat) :
    wsum (fun k => x k + y k) c n = wsum x c n + wsum y c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [wsum]
    rw [ih (c + 1)]
    omega

theorem wsum_const (v : Int) (c n : Nat) :
    wsum (fun _ => v) c n = (n : Int) * v := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    simp only [wsum]
    rw [ih (c + 1), Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem wsum_one (c n : Nat) : wsum (fun _ => (1 : Int)) c n = (n : Int) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [wsum]
    rw [ih (c + 1), Int.natCast_add, Int.natCast_one]
    omega

theorem wsum_zero_fun (c n : Nat) : wsum (fun _ => (0 : Int)) c n = 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [wsum, ih]

theorem wsum_succ_right (x : Nat → Int) (c n : Nat) :
    wsum x c (n + 1) = wsum x c n + x (c + n) := by
  induction n generalizing c with
  | zero => simp [wsum]
  | succ n ih =>
    rw [wsum_succ x c (n + 1)]
    rw [ih (c + 1)]
    rw [← Int.add_assoc]
    have hidx : (c + 1) + n = c + (n + 1) := by omega
    rw [hidx, wsum_succ x c n]

theorem wsum_split (x : Nat → Int) (c m n : Nat) :
    wsum x c (m + n) = wsum x c m + wsum x (c + m) n := by
  induction m generalizing c with
  | zero => simp [wsum]
  | succ m ih =>
    have h1 : (m + 1) + n = (m + n) + 1 := by omega
    rw [h1]
    simp only [wsum]
    rw [ih (c + 1)]
    have hidx : (c + 1) + m = c + (m + 1) := by omega
    rw [hidx]
    omega

/-- Shifting the argument of the summand shifts the window. -/
theorem wsum_shift (x : Nat → Int) (k c n : Nat) :
    wsum (fun s => x (k + s)) c n = wsum x (k + c) n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [wsum]
    rw [ih (c + 1)]
    have hidx : k + (c + 1) = (k + c) + 1 := by omega
    rw [hidx]

/-- A periodic sequence has the same window sum at every starting point. -/
theorem wsum_shift_periodic (x : Nat → Int) {ℓ : Nat}
    (hper : ∀ k, x (k + ℓ) = x k) (c : Nat) :
    wsum x c ℓ = wsum x 0 ℓ := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have h1 : wsum x c (ℓ + 1) = x c + wsum x (c + 1) ℓ := rfl
    have h2 : wsum x c (ℓ + 1) = wsum x c ℓ + x (c + ℓ) := wsum_succ_right x c ℓ
    have heq : x c + wsum x (c + 1) ℓ = wsum x c ℓ + x (c + ℓ) := by rw [← h1, h2]
    rw [hper c] at heq
    have hstep : wsum x (c + 1) ℓ = wsum x c ℓ := by omega
    rw [hstep]
    exact ih

theorem wsum_mul_left (v : Int) (x : Nat → Int) (c n : Nat) :
    wsum (fun k => v * x k) c n = v * wsum x c n := by
  induction n generalizing c with
  | zero => rw [wsum_zero, wsum_zero, Int.mul_zero]
  | succ n ih =>
    simp only [wsum]
    rw [ih (c + 1), Int.mul_add]

theorem wsum_mul_right (v : Int) (x : Nat → Int) (c n : Nat) :
    wsum (fun k => x k * v) c n = wsum x c n * v := by
  induction n generalizing c with
  | zero => rw [wsum_zero, wsum_zero, Int.zero_mul]
  | succ n ih =>
    simp only [wsum]
    rw [ih (c + 1), Int.add_mul]

/-- Restricting an equality of two sequences to a window. -/
theorem wsum_congr_lt {f g : Nat → Int} (n c : Nat)
    (h : ∀ i, i < n → f (c + i) = g (c + i)) :
    wsum f c n = wsum g c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [wsum_succ f c n, wsum_succ g c n]
    have h0 : f c = g c := by simpa using h 0 (Nat.succ_pos n)
    rw [h0]
    congr 1
    apply ih (c + 1)
    intro i hi
    have hstep := h (i + 1) (by omega)
    have hidx : c + (i + 1) = (c + 1) + i := by omega
    rwa [hidx] at hstep

/-- Reversing a window preserves its sum. -/
theorem wsum_rev (x : Nat → Int) (c n : Nat) :
    wsum x c n = wsum (fun j => x (c + n - 1 - j)) 0 n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [wsum_succ_right x c n]
    rw [wsum_succ (fun j => x (c + (n + 1) - 1 - j)) 0 n]
    have h0 : x (c + (n + 1) - 1 - 0) = x (c + n) := by
      have : c + (n + 1) - 1 - 0 = c + n := by omega
      rw [this]
    rw [h0]
    have htail : wsum (fun j => x (c + (n + 1) - 1 - j)) 1 n
        = wsum (fun j => x (c + n - 1 - j)) 0 n := by
      rw [← wsum_shift (fun j => x (c + (n + 1) - 1 - j)) 1 0 n]
      apply wsum_congr
      intro j
      have hidx : c + (n + 1) - 1 - (1 + j) = c + n - 1 - j := by omega
      rw [hidx]
    rw [htail, ← ih c]
    omega

/-- Reflection of a period is a permutation of that period, so it preserves
the sum. -/
theorem wsum_reflect (x : Nat → Int) {ℓ : Nat}
    (hper : ∀ k, x (k + ℓ) = x k) (c : Nat) (hc : ℓ ≤ c) :
    wsum (fun j => x (c - j)) 0 ℓ = wsum x 0 ℓ := by
  have hrev := wsum_rev x (c - ℓ + 1) ℓ
  have hfun : (fun j => x ((c - ℓ + 1) + ℓ - 1 - j)) = (fun j => x (c - j)) := by
    funext j
    congr 1; omega
  rw [hfun] at hrev
  rw [← hrev]
  exact wsum_shift_periodic x hper (c - ℓ + 1)

/-- Interchange of summation order for two window sums. -/
theorem wsum_swap (g : Nat → Nat → Int) (m n : Nat) :
    wsum (fun s => wsum (fun k => g k s) 0 m) 0 n
      = wsum (fun k => wsum (fun s => g k s) 0 n) 0 m := by
  induction n with
  | zero => simp [wsum, wsum_zero_fun]
  | succ n ih =>
    rw [wsum_succ_right (fun s => wsum (fun k => g k s) 0 m) 0 n]
    simp only [Nat.zero_add]
    rw [ih]
    rw [wsum_congr (x := fun k => wsum (fun s => g k s) 0 (n + 1))
          (y := fun k => wsum (fun s => g k s) 0 n + g k n)
          (fun k => by simpa [Nat.zero_add] using wsum_succ_right (fun s => g k s) 0 n) 0 m]
    rw [wsum_add]

/-! ## Periodic autocorrelation on `Fin ℓ → Int` -/

/-- Periodic sequence associated with `x : Fin ℓ → Int`. -/
def toPeriodic {ℓ : Nat} (hℓ : 0 < ℓ) (x : Fin ℓ → Int) : Nat → Int :=
  fun k => x ⟨k % ℓ, Nat.mod_lt k hℓ⟩

/-- The periodic autocorrelation `P x s = Σ_j x j * x (j+s)`, on `Fin ℓ`. -/
def autocorr {ℓ : Nat} (hℓ : 0 < ℓ) (x : Fin ℓ → Int) (s : Fin ℓ) : Int :=
  wsum (fun k => toPeriodic hℓ x k * toPeriodic hℓ x (k + s.val)) 0 ℓ

/-- The sum of a sequence over one period. -/
def seqSum {ℓ : Nat} (hℓ : 0 < ℓ) (x : Fin ℓ → Int) : Int :=
  wsum (toPeriodic hℓ x) 0 ℓ

/-- `x` has all entries `±1`. -/
def IsPMOne {ℓ : Nat} (x : Fin ℓ → Int) : Prop := ∀ j, x j = 1 ∨ x j = -1

theorem pmOne_mul_self {x : Nat → Int} {j : Nat}
    (h : ∀ k, x k = 1 ∨ x k = -1) : x j * x j = 1 := by
  rcases h j with h | h <;> rw [h] <;> decide

theorem toPeriodic_pmOne {ℓ : Nat} (hℓ : 0 < ℓ) {x : Fin ℓ → Int}
    (h : IsPMOne x) : ∀ k, toPeriodic hℓ x k = 1 ∨ toPeriodic hℓ x k = -1 := by
  intro k
  exact h _

theorem toPeriodic_periodic {ℓ : Nat} (hℓ : 0 < ℓ) (x : Fin ℓ → Int) (k : Nat) :
    toPeriodic hℓ x (k + ℓ) = toPeriodic hℓ x k := by
  unfold toPeriodic
  congr 1
  apply Fin.ext
  exact Nat.add_mod_right k ℓ

/-- **Autocorrelation sum identity.**  Summing the autocorrelation over all
shifts gives the square of the total sum. -/
theorem sum_autocorr_eq_sq {ℓ : Nat} (_hℓ : 0 < ℓ) (x : Nat → Int)
    (hper : ∀ k, x (k + ℓ) = x k) :
    wsum (fun s => wsum (fun k => x k * x (k + s)) 0 ℓ) 0 ℓ
      = wsum x 0 ℓ * wsum x 0 ℓ := by
  rw [wsum_swap (fun k s => x k * x (k + s)) ℓ ℓ]
  have hfac : ∀ k, wsum (fun s => x k * x (k + s)) 0 ℓ
      = x k * wsum (fun s => x (k + s)) 0 ℓ := by
    intro k; rw [wsum_mul_left]
  rw [wsum_congr (fun k => hfac k) 0 ℓ]
  have hshift : ∀ k, wsum (fun s => x (k + s)) 0 ℓ = wsum x 0 ℓ := by
    intro k
    rw [wsum_shift]
    exact wsum_shift_periodic x hper k
  rw [wsum_congr (x := fun k => x k * wsum (fun s => x (k + s)) 0 ℓ)
        (y := fun k => x k * wsum x 0 ℓ)
        (fun k => by rw [hshift k]) 0 ℓ]
  rw [wsum_mul_right]

/-- The zero-shift autocorrelation is `ℓ` for a `±1` sequence. -/
theorem autocorr_zero {ℓ : Nat} (x : Nat → Int)
    (hpm : ∀ k, x k = 1 ∨ x k = -1) :
    wsum (fun k => x k * x (k + 0)) 0 ℓ = (ℓ : Int) := by
  rw [wsum_congr (x := fun k => x k * x (k + 0)) (y := fun _ => (1 : Int))
        (fun k => by rw [Nat.add_zero]; exact pmOne_mul_self hpm) 0 ℓ]
  exact wsum_one 0 ℓ

/-! ## The Diophantine consequence -/

/-- Two natural squares summing to `2` are both `1`. -/
theorem nat_sq_sum_two {u v : Nat} (h : u * u + v * v = 2) :
    u * u = 1 ∧ v * v = 1 := by
  have hu : u ≤ 1 := by
    rcases Nat.lt_or_ge u 2 with h2 | h2
    · omega
    · exfalso
      have h4 : 4 ≤ u * u := by
        have := Nat.mul_le_mul h2 h2
        simpa using this
      omega
  have hv : v ≤ 1 := by
    rcases Nat.lt_or_ge v 2 with h2 | h2
    · omega
    · exfalso
      have h4 : 4 ≤ v * v := by
        have := Nat.mul_le_mul h2 h2
        simpa using this
      omega
  rcases Nat.eq_zero_or_pos u with hu0 | hu0
  · rw [hu0] at h ⊢
    rcases Nat.eq_zero_or_pos v with hv0 | hv0
    · rw [hv0] at h ⊢; simp at h
    · have hv1 : v = 1 := by omega
      rw [hv1] at h ⊢; simp at h
  · have hu1 : u = 1 := by omega
    rcases Nat.eq_zero_or_pos v with hv0 | hv0
    · rw [hu1, hv0] at h ⊢; simp at h
    · have hv1 : v = 1 := by omega
      rw [hu1, hv1]
      exact ⟨rfl, rfl⟩

/-- Two integer squares summing to `2` are both `1`. -/
theorem int_sq_sum_two {x y : Int} (h : x * x + y * y = 2) :
    x * x = 1 ∧ y * y = 1 := by
  have hx : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := Int.natAbs_mul_self
  have hy : ((y.natAbs * y.natAbs : Nat) : Int) = y * y := Int.natAbs_mul_self
  have hnat : x.natAbs * x.natAbs + y.natAbs * y.natAbs = 2 := by
    have hZ : ((x.natAbs * x.natAbs : Nat) : Int)
        + ((y.natAbs * y.natAbs : Nat) : Int) = 2 := by
      rw [hx, hy]; exact h
    rw [← Int.natCast_add] at hZ
    have h2 : (2 : Int) = ((2 : Nat) : Int) := rfl
    exact Int.ofNat_inj.mp (hZ.trans h2)
  obtain ⟨hu, hv⟩ := nat_sq_sum_two hnat
  exact ⟨by rw [← hx, hu, Int.natCast_one], by rw [← hy, hv, Int.natCast_one]⟩

/-- An integer whose square is `1` is `1` or `-1`. -/
theorem int_sq_eq_one {x : Int} (h : x * x = 1) : x = 1 ∨ x = -1 := by
  have hx : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := Int.natAbs_mul_self
  have hn1 : ((x.natAbs * x.natAbs : Nat) : Int) = ((1 : Nat) : Int) := by
    rw [hx, h, Int.natCast_one]
  have hn : x.natAbs * x.natAbs = 1 := Int.ofNat_inj.mp hn1
  have hu : x.natAbs = 1 := by
    rcases Nat.eq_zero_or_pos x.natAbs with h0 | hpos
    · rw [h0] at hn; simp at hn
    · have hu1 : x.natAbs ≤ 1 := by
        rcases Nat.lt_or_ge x.natAbs 2 with h2 | h2
        · omega
        · exfalso
          have h4 : 4 ≤ x.natAbs * x.natAbs := by
            have := Nat.mul_le_mul h2 h2; simpa using this
          omega
      omega
  have := (Int.natAbs_eq_iff (a := x) (n := 1)).mp hu
  simpa using this

/-! ## The sum identity on `Fin ℓ`, and the Diophantine consequence -/

/-- Autocorrelation at a natural shift, before restricting to `Fin ℓ`. -/
def autocorrNat {ℓ : Nat} (hℓ : 0 < ℓ) (x : Fin ℓ → Int) (s : Nat) : Int :=
  wsum (fun k => toPeriodic hℓ x k * toPeriodic hℓ x (k + s)) 0 ℓ

theorem autocorr_eq_nat {ℓ : Nat} (hℓ : 0 < ℓ) (x : Fin ℓ → Int) (s : Fin ℓ) :
    autocorr hℓ x s = autocorrNat hℓ x s.val := rfl

/-- **Sum identity on `Fin ℓ`**: `Σ_s P x s = (Σ_j x j)²`. -/
theorem autocorrNat_sum {ℓ : Nat} (hℓ : 0 < ℓ) (x : Fin ℓ → Int) :
    wsum (fun s => autocorrNat hℓ x s) 0 ℓ
      = seqSum hℓ x * seqSum hℓ x :=
  sum_autocorr_eq_sq hℓ (toPeriodic hℓ x) (toPeriodic_periodic hℓ x)

theorem autocorrNat_zero {ℓ : Nat} (hℓ : 0 < ℓ) {x : Fin ℓ → Int}
    (hpm : IsPMOne x) : autocorrNat hℓ x 0 = (ℓ : Int) := by
  unfold autocorrNat
  exact autocorr_zero (toPeriodic hℓ x) (toPeriodic_pmOne hℓ hpm)

/-- Split off the first term of a window sum. -/
theorem wsum_cons_shift (G : Nat → Int) (m : Nat) :
    wsum G 0 (m + 1) = G 0 + wsum (fun i => G (1 + i)) 0 m := by
  rw [wsum_succ]
  congr 1
  rw [← wsum_shift G 1 0 m]

/-- The summand `P a s + P b s`, as a natural-shift sequence. -/
def pairAutocorr {ℓ : Nat} (hℓ : 0 < ℓ) (a b : Fin ℓ → Int) (s : Nat) : Int :=
  autocorrNat hℓ a s + autocorrNat hℓ b s

/-- **The Diophantine constraint.**  If `a b` are `±1` and `P a s + P b s = -2`
at every nonzero shift, then `(Σa)² + (Σb)² = 2`. -/
theorem sum_sq_of_legendre {ℓ : Nat} (hℓ : 0 < ℓ) (a b : Fin ℓ → Int)
    (ha : IsPMOne a) (hb : IsPMOne b)
    (hc : ∀ s : Fin ℓ, s.val ≠ 0 → autocorr hℓ a s + autocorr hℓ b s = -2) :
    seqSum hℓ a * seqSum hℓ a + seqSum hℓ b * seqSum hℓ b = 2 := by
  have hL : wsum (pairAutocorr hℓ a b) 0 ℓ
      = seqSum hℓ a * seqSum hℓ a + seqSum hℓ b * seqSum hℓ b := by
    unfold pairAutocorr
    rw [wsum_add, autocorrNat_sum hℓ a, autocorrNat_sum hℓ b]
  have hsplit : wsum (pairAutocorr hℓ a b) 0 ℓ
      = pairAutocorr hℓ a b 0 + wsum (fun i => pairAutocorr hℓ a b (1 + i)) 0 (ℓ - 1) := by
    have hw : wsum (pairAutocorr hℓ a b) 0 ℓ
        = wsum (pairAutocorr hℓ a b) 0 ((ℓ - 1) + 1) := by
      congr 1; omega
    rw [hw, wsum_cons_shift (pairAutocorr hℓ a b) (ℓ - 1)]
  have hG0 : pairAutocorr hℓ a b 0 = (ℓ : Int) + (ℓ : Int) := by
    unfold pairAutocorr
    rw [autocorrNat_zero hℓ ha, autocorrNat_zero hℓ hb]
  have hGwin : wsum (fun i => pairAutocorr hℓ a b (1 + i)) 0 (ℓ - 1)
      = ((ℓ - 1 : Nat) : Int) * (-2) := by
    rw [wsum_congr_lt (n := ℓ - 1) (c := 0)
          (f := fun i => pairAutocorr hℓ a b (1 + i)) (g := fun _ => (-2 : Int))]
    · exact wsum_const (-2) 0 (ℓ - 1)
    · intro i hi
      have hs : 1 + i < ℓ := by omega
      have hne : (⟨1 + i, hs⟩ : Fin ℓ).val ≠ 0 := by
        show 1 + i ≠ 0
        omega
      have hc' := hc ⟨1 + i, hs⟩ hne
      rw [autocorr_eq_nat hℓ a, autocorr_eq_nat hℓ b] at hc'
      unfold pairAutocorr
      simpa [Nat.zero_add] using hc'
  have htotal : wsum (pairAutocorr hℓ a b) 0 ℓ
      = (ℓ : Int) + (ℓ : Int) + ((ℓ - 1 : Nat) : Int) * (-2) := by
    rw [hsplit, hG0, hGwin]
  rw [← hL, htotal]
  omega

/-- **Each Legendre-pair sum is `±1`.** -/
theorem seqSum_sq_eq_one {ℓ : Nat} (hℓ : 0 < ℓ) (a b : Fin ℓ → Int)
    (ha : IsPMOne a) (hb : IsPMOne b)
    (hc : ∀ s : Fin ℓ, s.val ≠ 0 → autocorr hℓ a s + autocorr hℓ b s = -2) :
    seqSum hℓ a * seqSum hℓ a = 1 ∧ seqSum hℓ b * seqSum hℓ b = 1 :=
  int_sq_sum_two (sum_sq_of_legendre hℓ a b ha hb hc)

/-- **Each Legendre-pair sum is `1` or `-1`.** -/
theorem seqSum_eq_one_or_neg_one {ℓ : Nat} (hℓ : 0 < ℓ) (a b : Fin ℓ → Int)
    (ha : IsPMOne a) (hb : IsPMOne b)
    (hc : ∀ s : Fin ℓ, s.val ≠ 0 → autocorr hℓ a s + autocorr hℓ b s = -2) :
    (seqSum hℓ a = 1 ∨ seqSum hℓ a = -1) ∧
      (seqSum hℓ b = 1 ∨ seqSum hℓ b = -1) :=
  ⟨int_sq_eq_one (seqSum_sq_eq_one hℓ a b ha hb hc).1,
   int_sq_eq_one (seqSum_sq_eq_one hℓ a b ha hb hc).2⟩

/-! ## The bordered two-circulant array

The order is `2ℓ+2`.  Rows and columns `0,1` are the border; the remaining
`2ℓ` are two blocks of `ℓ`.  The block core is

  `[[ A, B ], [ Bᵀ, -Aᵀ ]]`,

`A, B` the circulants of `a, b`; the `2×2` corner is `[[-1,-1],[-1,1]]`, the
first border row across the core is all `1`, and the second is `1` over the
first block and `-1` over the second.  This is the Fletcher–Gysin–Seberry
layout. -/

/-- Circulant entry: row `i`, column `j` carries `x` at shift `j - i`. -/
def circEntry {ℓ : Nat} (hℓ : 0 < ℓ) (x : Fin ℓ → Int) (i j : Nat) : Int :=
  toPeriodic hℓ x (j + ℓ - i)

/-- The `(r,c)` entry of the bordered two-circulant array. -/
def entry {ℓ : Nat} (hℓ : 0 < ℓ) (a b : Fin ℓ → Int) (r c : Nat) : Int :=
  if r = 0 then
    (if c = 0 then -1 else if c = 1 then -1 else 1)
  else if r = 1 then
    (if c = 0 then -1
     else if c = 1 then 1
     else if c - 2 < ℓ then 1 else -1)
  else
    (if c = 0 then 1
     else if c = 1 then (if r - 2 < ℓ then 1 else -1)
     else
       (let i := r - 2
        let j := c - 2
        if i < ℓ then
          (if j < ℓ then circEntry hℓ a i j else circEntry hℓ b i (j - ℓ))
        else
          (if j < ℓ then circEntry hℓ b j (i - ℓ)
           else -circEntry hℓ a (j - ℓ) (i - ℓ))))

/-- **Every entry is `±1`.** -/
theorem entry_pmOne {ℓ : Nat} (hℓ : 0 < ℓ) (a b : Fin ℓ → Int)
    (ha : ∀ k, toPeriodic hℓ a k = 1 ∨ toPeriodic hℓ a k = -1)
    (hb : ∀ k, toPeriodic hℓ b k = 1 ∨ toPeriodic hℓ b k = -1) :
    ∀ r c, entry hℓ a b r c = 1 ∨ entry hℓ a b r c = -1 := by
  intro r c
  unfold entry circEntry
  split_ifs <;>
    first
      | exact ha _
      | exact hb _
      | (left; rfl)
      | (right; rfl)

end Legendre
end PVNP
