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
        cases σ n <;> simp <;> omega
      rw [hkey]
      cases σ n <;> simp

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

/-! ## A binary circuit codec

Circuits are encoded in prefix notation with two-bit tags:
* `inp i`   ↦ `false` followed by `i` `true`s and a terminating `false`;
* `not a`   ↦ `true false` then `encC a`;
* `and a b` ↦ `true true false` then `encC a` then `encC b`;
* `or a b`  ↦ `true true true` then `encC a` then `encC b`.

The parser is fueled (each step consumes at least one bit), so termination is
structural in the fuel.  `parseC_mono` lets a successful parse be replayed with
more fuel, which makes `parseC_enc` straightforward.
-/

/-- Unary encoding of a number: `k` `true`s and a terminating `false`. -/
def encNat (k : Nat) : BinStr := List.replicate k true ++ [false]

/-- Consume the leading `true`s up to (and including) the first `false`.  On a
string of all `true`s it consumes everything and returns `(count, [])`. -/
def takeUnary : BinStr → Nat × BinStr
  | [] => (0, [])
  | true :: rest => ((takeUnary rest).1 + 1, (takeUnary rest).2)
  | false :: rest => (0, rest)

theorem takeUnary_replicate (k : Nat) (rest : BinStr) :
    takeUnary (List.replicate k true ++ false :: rest) = (k, rest) := by
  induction k with
  | zero => simp [takeUnary]
  | succ k ih =>
      rw [List.replicate_succ]
      show takeUnary (true :: (List.replicate k true ++ false :: rest)) = (k + 1, rest)
      simp only [takeUnary]
      rw [ih]

theorem takeUnary_encNat (k : Nat) (rest : BinStr) :
    takeUnary (encNat k ++ rest) = (k, rest) := by
  unfold encNat
  have h : List.replicate k true ++ [false] ++ rest
      = List.replicate k true ++ false :: rest := by simp
  rw [h, takeUnary_replicate]

/-- Second component of `takeUnary` is a suffix, so no longer. -/
theorem takeUnary_len_le (bs : BinStr) : (takeUnary bs).2.length ≤ bs.length := by
  induction bs with
  | nil => simp [takeUnary]
  | cons b rest ih =>
      cases b with
      | false => simp [takeUnary]
      | true =>
          simp only [takeUnary, List.length_cons]
          omega

/-- First component of `takeUnary` counts symbols of the input. -/
theorem takeUnary_fst_le (bs : BinStr) : (takeUnary bs).1 ≤ bs.length := by
  induction bs with
  | nil => simp [takeUnary]
  | cons b rest ih =>
      cases b with
      | false => simp [takeUnary]
      | true =>
          simp only [takeUnary, List.length_cons]
          omega

/-- Binary encoding of a fanout-free circuit. -/
def encC : Circuit → BinStr
  | .inp i => false :: encNat i
  | .not a => true :: false :: encC a
  | .and a b => true :: true :: false :: (encC a ++ encC b)
  | .or a b => true :: true :: true :: (encC a ++ encC b)

/-- A fueled parser for `encC`. -/
def parseC : Nat → BinStr → Option (Circuit × BinStr)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rest =>
      let (i, r) := takeUnary rest
      some (.inp i, r)
  | f + 1, true :: false :: rest =>
      match parseC f rest with
      | some (a, r) => some (.not a, r)
      | none => none
  | f + 1, true :: true :: false :: rest =>
      match parseC f rest with
      | none => none
      | some (a, r1) =>
          match parseC f r1 with
          | none => none
          | some (b, r2) => some (.and a b, r2)
  | f + 1, true :: true :: true :: rest =>
      match parseC f rest with
      | none => none
      | some (a, r1) =>
          match parseC f r1 with
          | none => none
          | some (b, r2) => some (.or a b, r2)
  | _ + 1, true :: [] => none
  | _ + 1, true :: true :: [] => none

/-- A successful parse is stable under increasing the fuel. -/
theorem parseC_mono : ∀ (f : Nat) (bs : BinStr) (p : Circuit × BinStr),
    parseC f bs = some p → ∀ g, f ≤ g → parseC g bs = some p := by
  intro f
  induction f with
  | zero => intro bs p h; simp [parseC] at h
  | succ f ih =>
      intro bs p h g hfg
      cases g with
      | zero => omega
      | succ g =>
          have hg : f ≤ g := by omega
          cases bs with
          | nil => simp [parseC] at h
          | cons b rest =>
              cases b with
              | false =>
                  simp only [parseC] at h ⊢
                  exact h
              | true =>
                  cases rest with
                  | nil => simp [parseC] at h
                  | cons b2 rest2 =>
                      cases b2 with
                      | false =>
                          simp only [parseC] at h
                          cases h1 : parseC f rest2 with
                          | none => rw [h1] at h; simp at h
                          | some q =>
                              have h1' := ih rest2 q h1 g hg
                              rw [h1] at h
                              dsimp only at h
                              simp only [parseC]
                              rw [h1']
                              dsimp only
                              exact h
                      | true =>
                          cases rest2 with
                          | nil => simp [parseC] at h
                          | cons b3 rest3 =>
                              cases b3 with
                              | false =>
                                  simp only [parseC] at h
                                  cases h1 : parseC f rest3 with
                                  | none => rw [h1] at h; simp at h
                                  | some q =>
                                      have h1' := ih rest3 q h1 g hg
                                      rw [h1] at h
                                      dsimp only at h
                                      cases h2 : parseC f q.2 with
                                      | none => rw [h2] at h; dsimp only at h; simp at h
                                      | some q2 =>
                                          have h2' := ih q.2 q2 h2 g hg
                                          rw [h2] at h
                                          dsimp only at h
                                          simp only [parseC]
                                          rw [h1']
                                          dsimp only
                                          rw [h2']
                                          dsimp only
                                          exact h
                              | true =>
                                  simp only [parseC] at h
                                  cases h1 : parseC f rest3 with
                                  | none => rw [h1] at h; simp at h
                                  | some q =>
                                      have h1' := ih rest3 q h1 g hg
                                      rw [h1] at h
                                      dsimp only at h
                                      cases h2 : parseC f q.2 with
                                      | none => rw [h2] at h; dsimp only at h; simp at h
                                      | some q2 =>
                                          have h2' := ih q.2 q2 h2 g hg
                                          rw [h2] at h
                                          dsimp only at h
                                          simp only [parseC]
                                          rw [h1']
                                          dsimp only
                                          rw [h2']
                                          dsimp only
                                          exact h

/-- The parser inverts the encoder, with exactly one unit of fuel to spare. -/
theorem parseC_enc : ∀ (C : Circuit) (rest : BinStr),
    parseC ((encC C).length + 1) (encC C ++ rest) = some (C, rest) := by
  intro C
  induction C with
  | inp i =>
      intro rest
      have hL : (encC (.inp i)).length + 1 = (i + 2) + 1 := by
        simp only [encC, encNat, List.length_cons, List.length_nil, List.length_append,
          List.length_replicate]
        try omega
      rw [hL]
      have happ : encC (.inp i) ++ rest = false :: (encNat i ++ rest) := rfl
      rw [happ]
      simp only [parseC]
      rw [takeUnary_encNat]
  | not a iha =>
      intro rest
      have hL : (encC (.not a)).length + 1 = ((encC a).length + 2) + 1 := by
        simp only [encC, List.length_cons]
        try omega
      rw [hL]
      have happ : encC (.not a) ++ rest = true :: false :: (encC a ++ rest) := rfl
      rw [happ]
      simp only [parseC]
      have h := parseC_mono ((encC a).length + 1) (encC a ++ rest) (a, rest)
        (iha rest) ((encC a).length + 2) (by omega)
      rw [h]
  | and a b iha ihb =>
      intro rest
      have hL : (encC (.and a b)).length + 1
          = ((encC a).length + (encC b).length + 3) + 1 := by
        simp only [encC, List.length_cons, List.length_append]
        try omega
      rw [hL]
      have happ : encC (.and a b) ++ rest
          = true :: true :: false :: (encC a ++ encC b ++ rest) := rfl
      rw [happ]
      simp only [parseC]
      rw [List.append_assoc]
      have ha := parseC_mono ((encC a).length + 1) (encC a ++ (encC b ++ rest))
        (a, encC b ++ rest) (iha (encC b ++ rest))
        ((encC a).length + (encC b).length + 3) (by omega)
      rw [ha]
      dsimp only
      have hb := parseC_mono ((encC b).length + 1) (encC b ++ rest) (b, rest)
        (ihb rest) ((encC a).length + (encC b).length + 3) (by omega)
      rw [hb]
  | or a b iha ihb =>
      intro rest
      have hL : (encC (.or a b)).length + 1
          = ((encC a).length + (encC b).length + 3) + 1 := by
        simp only [encC, List.length_cons, List.length_append]
        try omega
      rw [hL]
      have happ : encC (.or a b) ++ rest
          = true :: true :: true :: (encC a ++ encC b ++ rest) := rfl
      rw [happ]
      simp only [parseC]
      rw [List.append_assoc]
      have ha := parseC_mono ((encC a).length + 1) (encC a ++ (encC b ++ rest))
        (a, encC b ++ rest) (iha (encC b ++ rest))
        ((encC a).length + (encC b).length + 3) (by omega)
      rw [ha]
      dsimp only
      have hb := parseC_mono ((encC b).length + 1) (encC b ++ rest) (b, rest)
        (ihb rest) ((encC a).length + (encC b).length + 3) (by omega)
      rw [hb]

/-- Decode a circuit, using the whole input as fuel. -/
def decodeCircuit (w : BinStr) : Option Circuit :=
  (parseC (w.length + 1) w).map Prod.fst

theorem decodeCircuit_enc (C : Circuit) : decodeCircuit (encC C) = some C := by
  unfold decodeCircuit
  have h := parseC_enc C []
  rw [List.append_nil] at h
  have hmono := parseC_mono ((encC C).length + 1) (encC C) (C, []) h
    ((encC C).length + 1) (Nat.le_refl _)
  rw [hmono]
  rfl

/-- **Linear size bound.**  Below `n` input variables, the encoding length is
linear in the number of gates, with coefficient `n + 6`. -/
theorem encC_length : ∀ (C : Circuit) (n : Nat),
    (∀ i, Circuit.InpMember i C → i < n) →
    (encC C).length ≤ (n + 3) * (C.numGates + 1) + 3 * C.numGates := by
  intro C n
  induction C generalizing n with
  | inp i =>
      intro hi
      have hi' := hi i rfl
      simp [encC, encNat, Circuit.numGates]
      omega
  | not a iha =>
      intro hi
      have hia := iha n (fun i h => hi i h)
      simp only [encC, List.length_cons, Circuit.numGates]
      have hP : (n + 3) * (a.numGates + 1 + 1)
          = (n + 3) * (a.numGates + 1) + (n + 3) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hP]
      omega
  | and a b iha ihb =>
      intro hi
      have hia := iha n (fun i h => hi i (Or.inl h))
      have hib := ihb n (fun i h => hi i (Or.inr h))
      simp only [encC, List.length_cons, List.length_append, Circuit.numGates]
      have hP : (n + 3) * (a.numGates + b.numGates + 1 + 1)
          = (n + 3) * (a.numGates + 1) + (n + 3) * (b.numGates + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [hP]
      omega
  | or a b iha ihb =>
      intro hi
      have hia := iha n (fun i h => hi i (Or.inl h))
      have hib := ihb n (fun i h => hi i (Or.inr h))
      simp only [encC, List.length_cons, List.length_append, Circuit.numGates]
      have hP : (n + 3) * (a.numGates + b.numGates + 1 + 1)
          = (n + 3) * (a.numGates + 1) + (n + 3) * (b.numGates + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [hP]
      omega

/-! ## MCSP as a witness condition -/

/-- **Witness-encoding formulation.**  `MCSP` holds iff some binary string codes
a circuit that meets the gate bound, reads only inputs `< n`, and computes the
truth table. -/
theorem mcsp_iff_witness (n s : Nat) (tt : BinStr) :
    MCSP n s tt ↔
      ∃ (w : BinStr) (C : Circuit),
        decodeCircuit w = some C ∧ C.numGates ≤ s ∧
          (∀ i, Circuit.InpMember i C → i < n) ∧
          ∀ σ : Nat → Bool, Circuit.eval σ C = bitOf tt (numOf n σ) := by
  constructor
  · rintro ⟨C, hg, hi, he⟩
    exact ⟨encC C, C, decodeCircuit_enc C, hg, hi, he⟩
  · rintro ⟨_w, C, _hdec, hg, hi, he⟩
    exact ⟨C, hg, hi, he⟩

/-! ## Instances: encoding `(n, s, tt)` -/

/-- An instance is `n` and `s` in unary followed by the truth table `tt`. -/
def encInst (n s : Nat) (tt : BinStr) : BinStr := encNat n ++ (encNat s ++ tt)

/-- Split an instance into its unary `n`, unary `s`, and truth table. -/
def decInst (bs : BinStr) : Option (Nat × Nat × BinStr) :=
  some ((takeUnary bs).1,
        (takeUnary (takeUnary bs).2).1,
        (takeUnary (takeUnary bs).2).2)

theorem decInst_enc (n s : Nat) (tt : BinStr) :
    decInst (encInst n s tt) = some (n, s, tt) := by
  unfold decInst encInst
  rw [takeUnary_encNat]
  rw [takeUnary_encNat]

/-- The decoded parameters and truth table are no longer than the instance. -/
theorem decInst_spec (bs : BinStr) (n s : Nat) (tt : BinStr)
    (h : decInst bs = some (n, s, tt)) :
    n ≤ bs.length ∧ s ≤ bs.length ∧ tt.length ≤ bs.length := by
  unfold decInst at h
  injection h with h'
  have hn : n = (takeUnary bs).1 := (congrArg Prod.fst h').symm
  have hs : s = (takeUnary (takeUnary bs).2).1 :=
    (congrArg (fun p => p.2.1) h').symm
  have htt : tt = (takeUnary (takeUnary bs).2).2 :=
    (congrArg (fun p => p.2.2) h').symm
  subst hn; subst hs; subst htt
  exact ⟨takeUnary_fst_le bs,
    Nat.le_trans (takeUnary_fst_le (takeUnary bs).2) (takeUnary_len_le bs),
    Nat.le_trans (takeUnary_len_le (takeUnary bs).2) (takeUnary_len_le bs)⟩

/-! ## A Boolean checker for the input-range condition -/

/-- Decide `∀ i, InpMember i C → i < n` by structural recursion. -/
def inputsLt (n : Nat) : Circuit → Bool
  | .inp i => decide (i < n)
  | .and a b => inputsLt n a && inputsLt n b
  | .or a b => inputsLt n a && inputsLt n b
  | .not a => inputsLt n a

theorem inputsLt_correct (n : Nat) (C : Circuit) :
    inputsLt n C = true ↔ ∀ i, Circuit.InpMember i C → i < n := by
  induction C with
  | inp i => simp [inputsLt, Circuit.InpMember, decide_eq_true_eq]
  | and a b iha ihb =>
      simp only [inputsLt, Bool.and_eq_true]
      constructor
      · rintro ⟨ha, hb⟩ i (hi | hi)
        · exact iha.mp ha i hi
        · exact ihb.mp hb i hi
      · intro h
        exact ⟨iha.mpr (fun i hi => h i (Or.inl hi)),
               ihb.mpr (fun i hi => h i (Or.inr hi))⟩
  | or a b iha ihb =>
      simp only [inputsLt, Bool.and_eq_true]
      constructor
      · rintro ⟨ha, hb⟩ i (hi | hi)
        · exact iha.mp ha i hi
        · exact ihb.mp hb i hi
      · intro h
        exact ⟨iha.mpr (fun i hi => h i (Or.inl hi)),
               ihb.mpr (fun i hi => h i (Or.inr hi))⟩
  | not a iha =>
      simp only [inputsLt]
      constructor
      · intro ha i hi; exact iha.mp ha i hi
      · intro h; exact iha.mpr (fun i hi => h i hi)

/-! ## A Boolean checker for the truth table -/

/-- Recursively check a circuit against a truth-table function on `n` inputs.
At level `n+1` it checks both settings of variable `n`, passing `y` for the
already-fixed higher variables. -/
def tableEq : Nat → (Nat → Bool) → (Nat → Bool) → Circuit → Bool
  | 0, y, tt, C => decide (Circuit.eval y C = tt 0)
  | n + 1, y, tt, C =>
      tableEq n (fun j => if j = n then false else y j) tt C &&
      tableEq n (fun j => if j = n then true else y j) (fun i => tt (2 ^ n + i)) C

/-- `tableEq n y tt C` holds exactly when `C` agrees with the truth-table
function `tt` on every assignment agreeing with `y` above `n`. -/
theorem tableEq_correct (n : Nat) (y tt : Nat → Bool) (C : Circuit) :
    tableEq n y tt C = true ↔
      ∀ σ : Nat → Bool, (∀ j, n ≤ j → σ j = y j) →
        Circuit.eval σ C = tt (numOf n σ) := by
  induction n generalizing y tt with
  | zero =>
      simp only [tableEq, decide_eq_true_eq]
      constructor
      · intro h σ hagree
        have hσ : σ = y := funext (fun j => hagree j (Nat.zero_le j))
        rw [hσ]
        simpa [numOf] using h
      · intro h
        exact h y (fun j _ => rfl)
  | succ n ih =>
      have hA := ih (fun j => if j = n then false else y j) tt
      have hB := ih (fun j => if j = n then true else y j) (fun i => tt (2 ^ n + i))
      show (tableEq n (fun j => if j = n then false else y j) tt C &&
            tableEq n (fun j => if j = n then true else y j)
              (fun i => tt (2 ^ n + i)) C) = true ↔
          ∀ σ : Nat → Bool, (∀ j, n + 1 ≤ j → σ j = y j) →
            Circuit.eval σ C = tt (numOf (n + 1) σ)
      rw [Bool.and_eq_true, hA, hB]
      constructor
      · rintro ⟨hlo, hhi⟩ σ hagree
        cases hb : σ n with
        | true =>
            have hagree1 : ∀ j, n ≤ j → σ j = (fun j => if j = n then true else y j) j := by
              intro j hj
              by_cases hjn : j = n
              · subst hjn; simp [hb]
              · have hjn' : n + 1 ≤ j := by omega
                have h := hagree j hjn'
                simp [hjn, h]
            have he := hhi σ hagree1
            rw [he]
            have hnum : numOf (n + 1) σ = 2 ^ n + numOf n σ := by
              rw [numOf]; simp [hb]; try omega
            rw [hnum]
        | false =>
            have hagree0 : ∀ j, n ≤ j → σ j = (fun j => if j = n then false else y j) j := by
              intro j hj
              by_cases hjn : j = n
              · subst hjn; simp [hb]
              · have hjn' : n + 1 ≤ j := by omega
                have h := hagree j hjn'
                simp [hjn, h]
            have he := hlo σ hagree0
            rw [he]
            have hnum : numOf (n + 1) σ = numOf n σ := by
              rw [numOf, hb]; simp
            rw [hnum]
      · intro H
        constructor
        · intro σ hagree
          have hσn : σ n = false := by
            have := hagree n (Nat.le_refl n)
            simpa using this
          have hagreeY : ∀ j, n + 1 ≤ j → σ j = y j := by
            intro j hj
            have h1 := hagree j (by omega)
            have hjn : j ≠ n := by omega
            simpa [hjn] using h1
          have he := H σ hagreeY
          rw [he]
          have hnum : numOf (n + 1) σ = numOf n σ := by rw [numOf, hσn]; simp
          rw [hnum]
        · intro σ hagree
          have hσn : σ n = true := by
            have := hagree n (Nat.le_refl n)
            simpa using this
          have hagreeY : ∀ j, n + 1 ≤ j → σ j = y j := by
            intro j hj
            have h1 := hagree j (by omega)
            have hjn : j ≠ n := by omega
            simpa [hjn] using h1
          have he := H σ hagreeY
          rw [he]
          have hnum : numOf (n + 1) σ = 2 ^ n + numOf n σ := by
            rw [numOf]; simp [hσn]; try omega
          rw [hnum]

/-- When the circuit reads only inputs `< n`, `tableEq` at the all-`false`
prefix is equivalent to agreeing with the truth table on every assignment. -/
theorem tableEq_iff_mcsp (n : Nat) (tt : BinStr) (C : Circuit)
    (hi : ∀ i, Circuit.InpMember i C → i < n) :
    tableEq n (fun _ => false) (bitOf tt) C = true ↔
      ∀ σ : Nat → Bool, Circuit.eval σ C = bitOf tt (numOf n σ) := by
  have h := tableEq_correct n (fun _ => false) (bitOf tt) C
  constructor
  · intro ht σ
    let σ' : Nat → Bool := fun j => if j < n then σ j else false
    have hagree : ∀ j, n ≤ j → σ' j = (fun _ : Nat => false) j := by
      intro j hj; simp [σ']; omega
    have h1 := h.mp ht σ' hagree
    have h2 : Circuit.eval σ C = Circuit.eval σ' C :=
      Circuit.eval_ext_lt C n hi (by intro j hj; simp [σ', hj])
    have h3 : numOf n σ' = numOf n σ :=
      numOf_congr n σ' σ (by intro j hj; simp [σ', hj])
    rw [h2, h1, h3]
  · intro H
    exact h.mpr (fun σ _ => H σ)

/-! ## The language and its concrete verifier -/

/-- The language of encoded MCSP instances (with a canonical length-`2^n` truth
table). -/
def MCSPLang (x : BinStr) : Prop :=
  ∃ n s tt, decInst x = some (n, s, tt) ∧ tt.length = 2 ^ n ∧ MCSP n s tt

/-- The concrete verifier: decode the instance and witness, check the gate
bound, the input range, and the truth table. -/
def mcspVerify (x w : BinStr) : Bool :=
  match decInst x, decodeCircuit w with
  | some (n, s, tt), some C =>
      decide (tt.length = 2 ^ n) && decide (C.numGates ≤ s) &&
        inputsLt n C && tableEq n (fun _ => false) (bitOf tt) C
  | _, _ => false

theorem mcspVerify_eq_true_iff (x w : BinStr) (n s : Nat) (tt : BinStr) (C : Circuit)
    (hx : decInst x = some (n, s, tt)) (hw : decodeCircuit w = some C) :
    mcspVerify x w = true ↔
      tt.length = 2 ^ n ∧ C.numGates ≤ s ∧
        inputsLt n C = true ∧ tableEq n (fun _ => false) (bitOf tt) C = true := by
  simp [mcspVerify, hx, hw, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Membership is exactly the unbounded witness condition of `mcspVerify`. -/
theorem mcsp_lang_iff_verify (x : BinStr) :
    MCSPLang x ↔ ∃ w, mcspVerify x w = true := by
  constructor
  · rintro ⟨n, s, tt, hx, hlen, C, hg, hi, he⟩
    refine ⟨encC C, ?_⟩
    exact (mcspVerify_eq_true_iff x (encC C) n s tt C hx (decodeCircuit_enc C)).mpr
      ⟨hlen, hg, (inputsLt_correct n C).mpr hi, (tableEq_iff_mcsp n tt C hi).mpr he⟩
  · rintro ⟨w, hw⟩
    cases hx : decInst x with
    | none =>
        unfold mcspVerify at hw
        rw [hx] at hw
        simp at hw
    | some p =>
        obtain ⟨n, s, tt⟩ := p
        cases hc : decodeCircuit w with
        | none =>
            unfold mcspVerify at hw
            rw [hx, hc] at hw
            simp at hw
        | some C =>
            obtain ⟨hlen, hg, hinp, htab⟩ :=
              (mcspVerify_eq_true_iff x w n s tt C hx hc).mp hw
            have hi : ∀ i, Circuit.InpMember i C → i < n := (inputsLt_correct n C).mp hinp
            exact ⟨n, s, tt, hx, hlen, C, hg, hi, (tableEq_iff_mcsp n tt C hi).mp htab⟩

/-- **Polynomial witness bound.**  Any encoded witness can be replaced by the
encoding of an actual circuit whose gate count is bounded by `s`; decoding gives
`s ≤ |x|` and `n ≤ |x|`, so the encoding has length at most `50 * (|x|+1)^2`. -/
theorem mcsp_witness_bound (x : BinStr) (n s : Nat) (tt : BinStr) (C : Circuit)
    (hx : decInst x = some (n, s, tt)) (hg : C.numGates ≤ s)
    (hi : ∀ i, Circuit.InpMember i C → i < n) :
    (encC C).length ≤ 50 * (x.length + 1) ^ 2 := by
  obtain ⟨hnx, hsx, _httx⟩ := decInst_spec x n s tt hx
  have hClen := encC_length C n hi
  have hgx : C.numGates ≤ x.length := Nat.le_trans hg hsx
  have hL1 : (n + 3) * (C.numGates + 1) + 3 * C.numGates
      ≤ (x.length + 3) * (x.length + 1) + 3 * x.length := by
    have h1 : n + 3 ≤ x.length + 3 := by omega
    have h2 : C.numGates + 1 ≤ x.length + 1 := by omega
    have hm := Nat.mul_le_mul h1 h2
    have h3 : 3 * C.numGates ≤ 3 * x.length := Nat.mul_le_mul_left 3 hgx
    omega
  have hL2 : (x.length + 3) * (x.length + 1) + 3 * x.length
      ≤ 50 * ((x.length + 1) * (x.length + 1)) := by
    have hlin : x.length + 6 ≤ 50 * (x.length + 1) := by omega
    have hm := Nat.mul_le_mul_right (x.length + 1) hlin
    have hm' : (x.length + 6) * (x.length + 1)
        ≤ 50 * ((x.length + 1) * (x.length + 1)) := by
      rw [← Nat.mul_assoc]
      exact hm
    have hsplit : (x.length + 6) * (x.length + 1)
        = (x.length + 3) * (x.length + 1) + 3 * (x.length + 1) := by
      rw [show x.length + 6 = (x.length + 3) + 3 by omega, Nat.add_mul]
    have hle : (x.length + 3) * (x.length + 1) + 3 * x.length
        ≤ (x.length + 6) * (x.length + 1) := by
      rw [hsplit]
      have h3 : 3 * x.length ≤ 3 * (x.length + 1) := Nat.mul_le_mul_left 3 (by omega)
      omega
    exact Nat.le_trans hle hm'
  have hpow : (x.length + 1) ^ 2 = (x.length + 1) * (x.length + 1) := by
    rw [Nat.pow_succ, Nat.pow_one]
  rw [hpow]
  exact Nat.le_trans hClen (Nat.le_trans hL1 hL2)

/-- **Bounded witness form.**  Membership is witnessed by a circuit code of
length polynomial in the instance length. -/
theorem mcsp_verify_iff (x : BinStr) :
    MCSPLang x ↔
      ∃ w, w.length ≤ 50 * (x.length + 1) ^ 2 ∧ mcspVerify x w = true := by
  constructor
  · rintro ⟨n, s, tt, hx, hlen, C, hg, hi, he⟩
    refine ⟨encC C, mcsp_witness_bound x n s tt C hx hg hi, ?_⟩
    exact (mcspVerify_eq_true_iff x (encC C) n s tt C hx (decodeCircuit_enc C)).mpr
      ⟨hlen, hg, (inputsLt_correct n C).mpr hi, (tableEq_iff_mcsp n tt C hi).mpr he⟩
  · rintro ⟨w, _hb, hw⟩
    exact (mcsp_lang_iff_verify x).mpr ⟨w, hw⟩

/-! ## Membership in NP, conditional on the machine construction

`MCSPVerifierPolyTime` is the one genuinely missing piece: an explicit
`Machine 2` in `PVNP.Complexity` that decodes an instance and a circuit code and
runs the evaluation/inspection of `mcspVerify` in polynomial time.  Building
such an interpreter (a circuit evaluator over `2^n` inputs, with decoding and
arithmetic) is the machine-level half of the statement and is not formalised
here.  We name it as a `Prop` and prove `InNP` from it; it is a definitional
obligation, never an axiom. -/

/-- The unproved obligation: `mcspVerify` is computable in polynomial time. -/
def MCSPVerifierPolyTime : Prop := PolyTime2 mcspVerify

/-- Alias matching the requested name. -/
abbrev MVVerifierPolyTime : Prop := MCSPVerifierPolyTime

/-- **`MCSP ∈ NP`, conditional on the verifier machine.**  The bounded-witness
bound is a theorem; only `PolyTime2 mcspVerify` is assumed as a hypothesis. -/
theorem mcsp_inNP_of_verifier (h : MCSPVerifierPolyTime) : InNP MCSPLang := by
  refine ⟨mcspVerify, h, 2, 50, ?_⟩
  intro x
  exact mcsp_verify_iff x

/-! ## Sanity checks -/

/-- A concrete non-trivial instance: `n = 1`, `s = 1`, truth table
`[true, false]` (the function `¬x`). -/
example : MCSP 1 1 [true, false] := by
  refine ⟨.not (.inp 0), by simp [Circuit.numGates], ?_, ?_⟩
  · intro i hi
    simp only [Circuit.InpMember] at hi
    omega
  · intro σ
    cases h : σ 0 <;> simp [numOf, bitOf, Circuit.eval, h]

example : ¬ MCSP 0 0 [] := mcsp_zero_false 0 []

/-! ## Axiom footprints -/

#print axioms mcsp_mono
#print axioms mcsp_lookup_upper
#print axioms decodeCircuit_enc
#print axioms parseC_enc
#print axioms encC_length
#print axioms mcsp_iff_witness
#print axioms decInst_enc
#print axioms inputsLt_correct
#print axioms tableEq_correct
#print axioms tableEq_iff_mcsp
#print axioms mcspVerify_eq_true_iff
#print axioms mcsp_lang_iff_verify
#print axioms mcsp_witness_bound
#print axioms mcsp_verify_iff
#print axioms mcsp_inNP_of_verifier

end PVNP
