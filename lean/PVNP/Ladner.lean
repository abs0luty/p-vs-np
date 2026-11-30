/-
Ladner's theorem: the concrete padding fragment (Option A).

The full theorem constructs, under `P ≠ NP`, a language in `NP \ P` that is not
`NP`-complete. The construction pads a language with `1^f(|x|)` for a slowly
growing `f`, and needs one structural lemma: the *padded* language is no easier
than the original -- if the padded language is in `P` then so is the original.
That lemma is what this file proves, in full, with no gaps.

Two layers are kept apart.

* `dbl`, `encode`, `parseAux`, `pad_injective`, `padded_pad_iff` are pure list
  theory over `List Bool`. They have no hypotheses, no `Model`, and are the real
  content: a self-delimiting encoding of `x` inside `{0,1}`, so that
  `x # 1^{f(|x|)}` can be decoded back to `x` unambiguously.

* `reduces_to_padded` and its corollaries sit on top of the abstract `Model` of
  `PVNP/Basic.lean`. They are conditional on the padding map being computable in
  polynomial time and on `f` being polynomially bounded -- the two facts a
  concrete machine model would supply, and the only things the opaque `PT` of
  `Model` cannot derive.

What is *not* here, and is the open-hard content of Ladner: that the padded
language is in `NP`, and that it is not `NP`-complete. The padding below is the
hardness-carrying one; it is genuinely `NP`-hard (proved here), and the
non-completeness half of Ladner needs the different, diagonalised, slowly
growing padding, which is not formalised.
-/

import PVNP.Basic
import PVNP.Arith
import PVNP.Results

namespace PVNP

/-! ## A self-delimiting encoding inside `{0,1}` -/

/-- The strings used throughout `PVNP` are binary; a padding marker `#` is not
available. We instead encode `x` by doubling every bit and closing with the pair
`0 1`. A doubled stream never contains `0 1`, so the encoding is unambiguous. -/
def dbl : BinStr → BinStr
  | [] => []
  | b :: rest => b :: b :: dbl rest

/-- `x` doubled, closed with the terminator `0 1`. -/
def encode (x : BinStr) : BinStr := dbl x ++ [false, true]

/-- `1^k`, the padding block. -/
def ones (k : Nat) : BinStr := List.replicate k true

/-- `x # 1^{f(|x|)}` in the doubling encoding. -/
def pad (f : Nat → Nat) (x : BinStr) : BinStr := encode x ++ ones (f x.length)

/-- Conjunction over a bit string; used to check that the padding block is all
`1`s. -/
def allTrue : BinStr → Bool
  | [] => true
  | b :: rest => b && allTrue rest

/-- The decoder. Read two bits at a time: `00 ↦ 0`, `11 ↦ 1`, `01 ↦ end`, and
the remaining bits (all `1`) are the padding count. `10` and a trailing single
bit are rejected. -/
def parseAux : BinStr → Option (BinStr × Nat)
  | [] => none
  | [_] => none
  | false :: true :: rest => if allTrue rest then some ([], rest.length) else none
  | false :: false :: rest => (parseAux rest).map (fun p => (false :: p.1, p.2))
  | true :: true :: rest => (parseAux rest).map (fun p => (true :: p.1, p.2))
  | true :: false :: _ => none

/-! ## The list-theory lemmas (unconditional) -/

theorem ones_length (k : Nat) : (ones k).length = k := by
  simp [ones]

theorem allTrue_ones (k : Nat) : allTrue (ones k) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show allTrue (true :: ones k) = true
      simp [allTrue, ih]

theorem dbl_length (x : BinStr) : (dbl x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b rest ih =>
      simp only [dbl, List.length_cons]
      omega

theorem encode_length (x : BinStr) : (encode x).length = 2 * x.length + 2 := by
  simp only [encode, List.length_append, dbl_length, List.length]

theorem encode_cons (b : Bool) (x : BinStr) :
    encode (b :: x) = b :: b :: encode x := by
  simp only [encode, dbl, List.cons_append]

/-- The decoder recovers `x` and the padding count from `x # 1^a`. This is the
correctness of the self-delimiting encoding, and the only place any work is
done. -/
theorem parseAux_pad (x : BinStr) (a : Nat) :
    parseAux (encode x ++ ones a) = some (x, a) := by
  induction x with
  | nil =>
      have h1 : encode [] ++ ones a = false :: true :: ones a := by
        simp [encode, dbl]
      rw [h1]
      simp [parseAux, allTrue_ones, ones_length]
  | cons b rest ih =>
      rw [encode_cons]
      simp only [List.cons_append]
      cases b with
      | false => simp [parseAux, ih]
      | true => simp [parseAux, ih]

/-- The padding map is injective: the encoded string determines the input. -/
theorem pad_injective (f : Nat → Nat) : Function.Injective (pad f) := by
  intro x y h
  have hx : parseAux (pad f x) = some (x, f x.length) :=
    parseAux_pad x (f x.length)
  have hy : parseAux (pad f y) = some (y, f y.length) :=
    parseAux_pad y (f y.length)
  have key : some (x, f x.length) = some (y, f y.length) := by
    rw [← hx, ← hy]
    exact congrArg parseAux h
  exact congrArg Prod.fst (Option.some.inj key)

/-! ## The padded language and its reduction theory -/

/-- `L` padded with `1^{f(|x|)}`. -/
def padded (L : Language) (f : Nat → Nat) : Language :=
  fun s => ∃ x, L x ∧ s = pad f x

/-- Membership in the padded language at a padded point is membership in the
original language at the source. This is the semantic heart of the reduction. -/
theorem padded_pad_iff (L : Language) (f : Nat → Nat) (x : BinStr) :
    padded L f (pad f x) ↔ L x := by
  constructor
  · rintro ⟨y, hL, hy⟩
    have hxy : x = y := pad_injective f hy
    rw [hxy]
    exact hL
  · intro hL
    exact ⟨x, hL, rfl⟩

theorem pad_length (f : Nat → Nat) (s : BinStr) :
    (pad f s).length = 2 * s.length + 2 + f s.length := by
  simp only [pad, encode_length, ones, List.length_append, List.length_replicate]

/-- The padded string is polynomially bounded whenever `f` is. -/
theorem pad_length_bound (f : Nat → Nat) (c : Nat) (hc : 1 ≤ c)
    (hfb : ∀ n, f n ≤ (n + 2) ^ c) (s : BinStr) :
    (pad f s).length ≤ (s.length + 2) ^ (c + 6) := by
  rw [pad_length]
  have hpos : 0 < s.length + 2 := by omega
  have hsq : 2 * s.length + 2 ≤ (s.length + 2) ^ 2 := by
    rw [Nat.pow_two]
    have hmul : 2 * (s.length + 2) ≤ (s.length + 2) * (s.length + 2) :=
      Nat.mul_le_mul_right (s.length + 2) (by omega : 2 ≤ s.length + 2)
    have hlin : 2 * s.length + 2 ≤ 2 * (s.length + 2) := by omega
    exact Nat.le_trans hlin hmul
  have hsqLt : (s.length + 2) ^ 2 ≤ (s.length + 2) ^ (c + 5) :=
    Nat.pow_le_pow_right hpos (by omega : 2 ≤ c + 5)
  have h1 : 2 * s.length + 2 ≤ (s.length + 2) ^ (c + 5) :=
    Nat.le_trans hsq hsqLt
  have hfn : f s.length ≤ (s.length + 2) ^ c := hfb s.length
  have hcLt : (s.length + 2) ^ c ≤ (s.length + 2) ^ (c + 5) :=
    Nat.pow_le_pow_right hpos (by omega : c ≤ c + 5)
  have h2 : f s.length ≤ (s.length + 2) ^ (c + 5) := Nat.le_trans hfn hcLt
  have hsum :
      (2 * s.length + 2) + f s.length
        ≤ (s.length + 2) ^ (c + 5) + (s.length + 2) ^ (c + 5) :=
    Nat.add_le_add h1 h2
  have hdbl :
      (s.length + 2) ^ (c + 5) + (s.length + 2) ^ (c + 5)
        ≤ (s.length + 2) ^ (c + 6) := by
    calc
      (s.length + 2) ^ (c + 5) + (s.length + 2) ^ (c + 5)
          = 2 * (s.length + 2) ^ (c + 5) :=
            (Nat.two_mul ((s.length + 2) ^ (c + 5))).symm
      _ ≤ (s.length + 2) * (s.length + 2) ^ (c + 5) :=
          Nat.mul_le_mul_right ((s.length + 2) ^ (c + 5)) (by omega)
      _ = (s.length + 2) ^ (c + 5) * (s.length + 2) :=
          Nat.mul_comm (s.length + 2) ((s.length + 2) ^ (c + 5))
      _ = (s.length + 2) ^ (c + 6) :=
          (Nat.pow_succ (s.length + 2) (c + 5)).symm
  exact Nat.le_trans hsum hdbl

/-- The padding map is a polynomial-time many-one reduction from `L` to its
padded version. Conditional only on `f` being polynomially bounded and the
padding being computable in polynomial time. -/
theorem reduces_to_padded (M : Model) (L : Language) (f : Nat → Nat) (c : Nat)
    (hc : 1 ≤ c) (hfb : ∀ n, f n ≤ (n + 2) ^ c) (hfpt : M.PTMap (pad f)) :
    M.Reduces L (padded L f) := by
  refine ⟨pad f, c + 6, by omega, hfpt, ?_, ?_⟩
  · intro s
    exact pad_length_bound f c hc hfb s
  · intro s
    exact (padded_pad_iff L f s).symm

/-- **The key padding lemma, general form.** If the padded language is in `P`,
then so is the original. Proved outright; the only hypotheses are that the
padding is efficient and `f` is polynomially bounded. -/
theorem padded_in_P_imp_original_in_P (M : Model) (L : Language) (f : Nat → Nat)
    (c : Nat) (hc : 1 ≤ c) (hfb : ∀ n, f n ≤ (n + 2) ^ c) (hfpt : M.PTMap (pad f)) :
    M.MemP (padded L f) → M.MemP L :=
  fun hP => Model.memP_of_reduces M (reduces_to_padded M L f c hc hfb hfpt) hP

/-- **The key padding lemma, stated for `SAT`.** A polynomial-time algorithm for
the padded language yields one for `SAT`. This is the property Option A asks
for. -/
theorem sat_in_P_of_padded_in_P (M : Model) (SAT : Language) (f : Nat → Nat)
    (c : Nat) (hc : 1 ≤ c) (hfb : ∀ n, f n ≤ (n + 2) ^ c) (hfpt : M.PTMap (pad f)) :
    M.MemP (padded SAT f) → M.MemP SAT :=
  padded_in_P_imp_original_in_P M SAT f c hc hfb hfpt

/-- Contrapositive, the form used to conclude hardness: if the original is not
in `P` (the hypothesis `P ≠ NP` delivers for `SAT`), neither is its padding. -/
theorem padded_not_in_P (M : Model) (L : Language) (f : Nat → Nat) (c : Nat)
    (hc : 1 ≤ c) (hfb : ∀ n, f n ≤ (n + 2) ^ c) (hfpt : M.PTMap (pad f))
    (hnotP : ¬ M.MemP L) : ¬ M.MemP (padded L f) :=
  fun hP => hnotP (padded_in_P_imp_original_in_P M L f c hc hfb hfpt hP)

/-- The padded language is `NP`-hard whenever the original is: hardness transfers
up the padding reduction, exactly as `SAT ≤p padded SAT` dictates. -/
theorem padded_npHard (M : Model) (L : Language) (f : Nat → Nat) (c : Nat)
    (hc : 1 ≤ c) (hfb : ∀ n, f n ≤ (n + 2) ^ c) (hfpt : M.PTMap (pad f))
    (hHard : M.NPHard L) : M.NPHard (padded L f) := by
  intro L' hNP
  exact Model.reduces_trans M (hHard L' hNP) (reduces_to_padded M L f c hc hfb hfpt)

end PVNP
