/-
The Minimum Circuit Size Problem over the fanout-free `Tseitin.Circuit` syntax.

Encoding of truth tables
------------------------
A truth table on `n` inputs is a binary string `tt : BinStr`.  Its `i`-th bit is
the value of the function on the input whose `n` input bits (least significant
bit first) form the binary expansion of `i`:

    input bit `j` (for `j < n`)  =  bit `j` of `i`.

`numOf n σ : Nat` computes that index from an assignment `σ : Nat → Bool` by
`numOf n σ = Σ_{j<n} (if σ j then 2^j else 0)`; it only reads the first `n`
bits of `σ`.  Conversely, `bitOf tt i` (from `PVNP.CookLevin`) reads bit `i` of
`tt`, defaulting to `false` past the end.  Hence `tt` is a truth table on `n`
inputs exactly when its first `2^n` bits are the function values; extra bits
are ignored, and a canonical instance has `tt.length = 2^n`.

Main definitions and results
----------------------------
* `MCSP n s tt` — some circuit with `numGates ≤ s`, all inputs `< n`, computes
  `tt` on every input.
* `mcsp_mono` — monotonicity in the gate bound `s`.
* `mcsp_zero_false` — no circuit reads only inputs `< 0`, so `MCSP 0` is false.
* `mcsp_lookup_upper` — a lookup circuit with `6 * 2^n` gates computes any
  truth table on `n` inputs, for `n > 0`.

This is the definitional core only.  A circuit codec, the witness form of the
predicate, and a conditional proof that `MCSP` is in `NP` are *not* in this
file; they would require a `Machine 2` circuit evaluator, the same obligation
that `PVNP.CookLevin` isolates as `MachineToCircuit`.
-/

import PVNP.CookLevin

namespace PVNP

open Tseitin

/-! ## Indexing truth tables -/

/-- The number whose first `n` binary digits (least significant first) are the
first `n` bits of `σ`.  Only the bits `σ 0, …, σ (n-1)` are read. -/
def numOf : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, σ => numOf n σ + (if σ n then 2 ^ n else 0)

/-- `numOf n σ` is a valid index into a length-`2^n` truth table. -/
theorem numOf_lt (n : Nat) (σ : Nat → Bool) : numOf n σ < 2 ^ n := by
  induction n with
  | zero => simp [numOf]
  | succ n ih =>
      rw [numOf]
      rw [Nat.pow_succ]
      split <;> omega

/-- `numOf` depends only on the first `n` bits. -/
theorem numOf_congr (n : Nat) (σ τ : Nat → Bool)
    (h : ∀ j, j < n → σ j = τ j) : numOf n σ = numOf n τ := by
  induction n with
  | zero => simp [numOf]
  | succ n ih =>
      have hn : σ n = τ n := h n (Nat.lt_succ_self n)
      have hlow : numOf n σ = numOf n τ := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))
      rw [numOf, numOf, hlow, hn]

/-! ## A lookup circuit -/

/-- A constant gate built from input `0`: `x ∨ ¬x` or `x ∧ ¬x`. -/
def constCirc (b : Bool) : Circuit :=
  if b then .or (.inp 0) (.not (.inp 0)) else .and (.inp 0) (.not (.inp 0))

theorem eval_constCirc (b : Bool) (σ : Nat → Bool) :
    Circuit.eval σ (constCirc b) = b := by
  cases b <;> cases h : σ 0 <;> simp [constCirc, Circuit.eval, h]

/-- A full binary decision tree over inputs `0, …, n-1`, with leaves read from
the truth-table function `tt`.  At level `n+1` the variable `n` is split: the
`false` branch keeps the low indices, the `true` branch shifts them by `2^n`. -/
def ttCircAux : Nat → (Nat → Bool) → Circuit
  | 0, tt => constCirc (tt 0)
  | n + 1, tt =>
      .or (.and (.not (.inp n)) (ttCircAux n tt))
          (.and (.inp n) (ttCircAux n (fun i => tt (2 ^ n + i))))

/-- The decision tree computes the truth-table function. -/
theorem eval_ttCircAux (n : Nat) (tt : Nat → Bool) (σ : Nat → Bool) :
    Circuit.eval σ (ttCircAux n tt) = tt (numOf n σ) := by
  induction n generalizing tt with
  | zero => simp [ttCircAux, eval_constCirc, numOf]
  | succ n ih =>
      have hA : Circuit.eval σ (ttCircAux n tt) = tt (numOf n σ) := ih tt
      have hB : Circuit.eval σ (ttCircAux n (fun i => tt (2 ^ n + i)))
          = tt (2 ^ n + numOf n σ) := ih (fun i => tt (2 ^ n + i))
      simp only [ttCircAux, Circuit.eval, hA, hB]
      have hkey : numOf (n + 1) σ = if σ n then 2 ^ n + numOf n σ else numOf n σ := by
        rw [numOf]
        cases hb : σ n <;> simp [hb] <;> omega
      rw [hkey]
      cases hb : σ n <;> simp [hb]

/-- Every input of the decision tree is below `max n 1` (the constant leaves use
input `0`). -/
theorem ttCircAux_inp (n : Nat) (tt : Nat → Bool) (i : Nat)
    (h : Circuit.InpMember i (ttCircAux n tt)) : i < max n 1 := by
  induction n generalizing tt i with
  | zero =>
      simp only [ttCircAux] at h
      by_cases hb : tt 0
      · simp [constCirc, hb, Circuit.InpMember] at h
        omega
      · simp [constCirc, hb, Circuit.InpMember] at h
        omega
  | succ n ih =>
      simp only [ttCircAux, Circuit.InpMember] at h
      rcases h with h | h
      · rcases h with h | h
        · omega
        · have := ih tt i h; omega
      · rcases h with h | h
        · omega
        · have := ih (fun i => tt (2 ^ n + i)) i h; omega

/-- Gate count of the decision tree: `numGates + 4 ≤ 6 * 2^n`. -/
theorem ttCircAux_gates (n : Nat) (tt : Nat → Bool) :
    (ttCircAux n tt).numGates + 4 ≤ 6 * 2 ^ n := by
  induction n generalizing tt with
  | zero =>
      by_cases hb : tt 0
      · simp [ttCircAux, constCirc, Circuit.numGates, hb]
      · simp [ttCircAux, constCirc, Circuit.numGates, hb]
  | succ n ih =>
      have ha := ih tt
      have hb := ih (fun i => tt (2 ^ n + i))
      simp only [ttCircAux, Circuit.numGates, Nat.pow_succ]
      omega

/-! ## The predicate -/

/-- **Minimum Circuit Size Problem.**  There is a circuit with at most `s`
gates, reading only inputs `< n`, whose value on every input equals the truth
table `tt` (indexed by `numOf`). -/
def MCSP (n s : Nat) (tt : BinStr) : Prop :=
  ∃ C : Circuit, C.numGates ≤ s ∧
    (∀ i, Circuit.InpMember i C → i < n) ∧
    ∀ σ : Nat → Bool, Circuit.eval σ C = bitOf tt (numOf n σ)

/-- MCSP is monotone in the gate bound. -/
theorem mcsp_mono {n s s' : Nat} {tt : BinStr} (hss : s ≤ s') :
    MCSP n s tt → MCSP n s' tt := by
  rintro ⟨C, hg, hi, he⟩
  exact ⟨C, Nat.le_trans hg hss, hi, he⟩

/-- Every circuit has an input leaf. -/
theorem Circuit.exists_inp (C : Circuit) : ∃ i, Circuit.InpMember i C := by
  induction C with
  | inp i => exact ⟨i, rfl⟩
  | and a b iha ihb => obtain ⟨i, hi⟩ := iha; exact ⟨i, Or.inl hi⟩
  | or a b iha ihb => obtain ⟨i, hi⟩ := iha; exact ⟨i, Or.inl hi⟩
  | not a ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, hi⟩

/-- There is no circuit with all inputs `< 0`, so `MCSP 0` is always false. -/
theorem mcsp_zero_false (s : Nat) (tt : BinStr) : ¬ MCSP 0 s tt := by
  rintro ⟨C, _hg, hi, _he⟩
  obtain ⟨i, hi'⟩ := Circuit.exists_inp C
  have := hi i hi'
  omega

/-- **Trivial upper bound.**  For `n > 0` a lookup circuit with `6 * 2^n` gates
computes any truth table on `n` inputs. -/
theorem mcsp_lookup_upper (n : Nat) (hn : 0 < n) (_s : Nat) (tt : BinStr) :
    MCSP n (6 * 2 ^ n) tt := by
  refine ⟨ttCircAux n (bitOf tt), ?_, ?_, ?_⟩
  · have := ttCircAux_gates n (bitOf tt); omega
  · intro i hi
    have := ttCircAux_inp n (bitOf tt) i hi
    omega
  · intro σ
    exact eval_ttCircAux n (bitOf tt) σ

end PVNP
