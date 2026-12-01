/-
The reachable half of Cook–Levin: encoding a verifier's acceptance as CNF
satisfiability.

What is proved here
-------------------
`Tseitin` supplies a verified circuit → CNF translation
(`Tseitin.circuit_sat_iff_cnf_sat`).  The missing ingredient for Cook–Levin is
machine-computation → circuit.  This file builds everything *downstream* of
that missing step, and isolates the step itself as an explicit hypothesis:

  * witness ⇄ assignment encoding (`bitOf`, `decode`) with round-trip lemmas;
  * circuits depend only on the input variables they actually mention;
  * for a circuit `C` that computes a verifier `V x ·` on witnesses of length
    `≤ p`, and that reads only input variables `< p`:
        (∃ w, |w| ≤ p ∧ V x w = true)  ↔  SAT (tseitin C);
  * the CNF has `≤ 3 * numGates C + 1` clauses, hence polynomially many
    whenever the circuit family has polynomially many gates;
  * a `CircVerifier` bundle collects the circuit family, its correctness, its
    input-range condition and a polynomial gate bound, and the two theorems
    above are restated for it;
  * a reduction theorem at the language level: if membership is exactly the
    witness condition of a circuit verifier, then membership iff the CNF family
    is satisfiable.

What is *not* proved (the precise gap)
--------------------------------------
The hypothesis `CircVerifier` is *not* derived from the machine model in
`PVNP/Complexity.lean`.  In particular this file does **not** construct, for an
arbitrary polynomial-time machine `M`, a circuit family whose gates trace `M`'s
configurations over a polynomial number of steps, nor does it prove such a
family has polynomially many gates.  That tableau construction (equivalently,
the fact that every polynomial-time computation has polynomial-size circuits,
P ⊆ P/poly) is the only missing piece.  Consequently no Cook–Levin theorem is
claimed for the machine model; only the encodings after the circuit is in hand
are proved.  See `PVNP.CookLevin` report notes.
-/

import PVNP.Complexity
import PVNP.Tseitin

namespace PVNP

open Tseitin

/-! ## Witnesses and assignments -/

/-- The `i`-th bit of a witness, `false` past the end.  This is the
assignment a witness induces on the circuit's input variables. -/
def bitOf (w : BinStr) (i : Nat) : Bool := w[i]?.getD false

/-- The witness of length `n` read off an assignment. -/
def decode (σ : Nat → Bool) (n : Nat) : BinStr := (List.range n).map σ

/-- `decode σ n` has exactly `n` bits. -/
theorem decode_length (σ : Nat → Bool) (n : Nat) : (decode σ n).length = n := by
  simp [decode]

/-- On the first `n` positions, `bitOf` inverts `decode`. -/
theorem bitOf_decode (σ : Nat → Bool) (n i : Nat) (hi : i < n) :
    bitOf (decode σ n) i = σ i := by
  unfold bitOf decode
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

/-! ## Evaluation depends only on the inputs a circuit mentions -/

/-- Two assignments that agree on every input variable occurring in `C`
evaluate `C` identically. -/
theorem Circuit.eval_ext {σ σ' : Nat → Bool} (C : Circuit)
    (h : ∀ i, Circuit.InpMember i C → σ i = σ' i) :
    Circuit.eval σ C = Circuit.eval σ' C := by
  induction C with
  | inp i => exact h i rfl
  | and a b iha ihb =>
      simp only [Circuit.eval]
      rw [iha (fun i hi => h i (Or.inl hi)), ihb (fun i hi => h i (Or.inr hi))]
  | or a b iha ihb =>
      simp only [Circuit.eval]
      rw [iha (fun i hi => h i (Or.inl hi)), ihb (fun i hi => h i (Or.inr hi))]
  | not a iha =>
      simp only [Circuit.eval]
      rw [iha (fun i hi => h i hi)]

/-- Two assignments that agree on all indices below `N` evaluate identically
every circuit whose input variables all lie below `N`. -/
theorem Circuit.eval_ext_lt {σ σ' : Nat → Bool} (C : Circuit) (N : Nat)
    (hrange : ∀ i, Circuit.InpMember i C → i < N)
    (h : ∀ i, i < N → σ i = σ' i) :
    Circuit.eval σ C = Circuit.eval σ' C :=
  Circuit.eval_ext C (fun i hi => h i (hrange i hi))

/-! ## The core equivalence for a fixed circuit -/

/-- **Witness ⇒ SAT for a fixed circuit.**  If `C` computes `V x ·` on all
witnesses of length `≤ p`, and `C` reads only input variables `< p`, then the
existence of an accepting witness is equivalent to satisfiability of the
Tseitin encoding of `C`.

The forward direction feeds the witness's bits to the circuit and applies the
Tseitin completeness direction; the reverse direction reads a model's first `p`
input bits off as a witness and uses that `C` ignores the rest. -/
theorem witness_sat_iff (V : BinStr → BinStr → Bool) (x : BinStr) (p : Nat)
    (C : Circuit)
    (hcorrect : ∀ w : BinStr, w.length ≤ p → Circuit.eval (bitOf w) C = V x w)
    (hrange : ∀ i, Circuit.InpMember i C → i < p) :
    (∃ w : BinStr, w.length ≤ p ∧ V x w = true) ↔ SAT (tseitin C) := by
  constructor
  · rintro ⟨w, hlen, hV⟩
    refine (circuit_sat_iff_cnf_sat C).mp ⟨bitOf w, ?_⟩
    rw [hcorrect w hlen]
    exact hV
  · rintro hSAT
    obtain ⟨σ, hσ⟩ := (circuit_sat_iff_cnf_sat C).mpr hSAT
    refine ⟨decode σ p, ?_, ?_⟩
    · rw [decode_length]
      exact Nat.le_refl p
    · rw [← hcorrect (decode σ p) (by rw [decode_length]; exact Nat.le_refl p)]
      have hagree : Circuit.eval (bitOf (decode σ p)) C = Circuit.eval σ C :=
        Circuit.eval_ext_lt C p hrange (fun i hi => bitOf_decode σ p i hi)
      rw [hagree]
      exact hσ

/-- Clause-count form: the encoding of a circuit has at most `3 * numGates + 1`
clauses.  This is the abstract half of the polynomial size bound; it becomes a
bound in `|x|` once `numGates` of the family is bounded by a polynomial. -/
theorem cnf_num_clauses_le (C : Circuit) :
    (tseitin C).length ≤ 3 * C.numGates + 1 :=
  tseitin_num_clauses_le C

/-! ## A circuit verifier bundle -/

/-- A verifier presented by a circuit family.

`V x w` is the verifier, `bound x` the maximum witness length considered,
`circuit x` the circuit with the witness bits on free input variables
`0, 1, …, bound x - 1`.  The fields record exactly the interface the
Cook–Levin encoding consumes:
* `correct`  — the circuit computes `V x ·` on every admissible witness;
* `reads_below` — it reads no input variable `≥ bound x`;
* `gates_poly` — its gate count is bounded by a polynomial in `|x|`. -/
structure CircVerifier where
  V : BinStr → BinStr → Bool
  bound : BinStr → Nat
  circuit : BinStr → Circuit
  correct : ∀ x w, w.length ≤ bound x → Circuit.eval (bitOf w) (circuit x) = V x w
  reads_below : ∀ x i, Circuit.InpMember i (circuit x) → i < bound x
  gates_poly : ∃ a d : Nat, ∀ x, (circuit x).numGates ≤ a * (x.length + 1) ^ d

namespace CircVerifier

/-- **The main equivalence**: for each `x`, an accepting witness of length at
most the verifier's bound exists iff the CNF `tseitin (circuit x)` is
satisfiable. -/
theorem sat_iff (cv : CircVerifier) (x : BinStr) :
    (∃ w : BinStr, w.length ≤ cv.bound x ∧ cv.V x w = true)
      ↔ SAT (tseitin (cv.circuit x)) :=
  witness_sat_iff cv.V x (cv.bound x) (cv.circuit x)
    (fun w hw => cv.correct x w hw)
    (fun i hi => cv.reads_below x i hi)

/-- The number of clauses is at most `3 * numGates + 1`. -/
theorem cnf_length_le (cv : CircVerifier) (x : BinStr) :
    (tseitin (cv.circuit x)).length ≤ 3 * (cv.circuit x).numGates + 1 :=
  cnf_num_clauses_le (cv.circuit x)

/-- **Polynomial size bound**: if the gate count of the family is bounded by
`a * (|x| + 1) ^ d`, then the clause count is bounded by
`3 * a * (|x| + 1) ^ d + 1`, a polynomial in `|x|`. -/
theorem cnf_length_poly (cv : CircVerifier) :
    ∃ a d : Nat, ∀ x : BinStr,
      (tseitin (cv.circuit x)).length ≤ 3 * a * (x.length + 1) ^ d + 1 := by
  obtain ⟨a, d, hgate⟩ := cv.gates_poly
  refine ⟨a, d, fun x => ?_⟩
  have h1 := cnf_length_le cv x
  have h2 := hgate x
  have h3 : 3 * (cv.circuit x).numGates + 1
      ≤ 3 * (a * (x.length + 1) ^ d) + 1 := by
    have := Nat.mul_le_mul_left 3 h2
    omega
  have heq : 3 * (a * (x.length + 1) ^ d) + 1
      = 3 * a * (x.length + 1) ^ d + 1 := by
    rw [Nat.mul_assoc]
  rw [heq] at h3
  omega

/-- The equivalence with the witness bound written as the polynomial
`c * (|x| + 1) ^ deg` used in `PVNP.InNP`. -/
theorem sat_iff_poly (cv : CircVerifier) (c deg : Nat)
    (hbound : ∀ x, cv.bound x = c * (x.length + 1) ^ deg) (x : BinStr) :
    (∃ w : BinStr, w.length ≤ c * (x.length + 1) ^ deg ∧ cv.V x w = true)
      ↔ SAT (tseitin (cv.circuit x)) := by
  rw [← hbound x]
  exact cv.sat_iff x

end CircVerifier

/-! ## Reduction at the language level -/

/-- **The assembled reduction.**  If membership in `L` is exactly "there is a
witness of length `≤ c * (|x| + 1) ^ deg` accepted by the verifier `cv.V`", then
membership in `L` is equivalent to satisfiability of the Tseitin CNF of the
circuit family.  This is the target shape of the Cook–Levin reduction; the
circuit family and its polynomial gate count are supplied by `cv`. -/
theorem reduces_to_sat_of_circuit_verifier
    (L : Language) (cv : CircVerifier) (c deg : Nat)
    (hbound : ∀ x, cv.bound x = c * (x.length + 1) ^ deg)
    (hmem : ∀ x, L x ↔
      ∃ w : BinStr, w.length ≤ c * (x.length + 1) ^ deg ∧ cv.V x w = true) :
    ∀ x : BinStr, (L x ↔ SAT (tseitin (cv.circuit x))) := by
  intro x
  rw [hmem x]
  exact cv.sat_iff_poly c deg hbound x

/-! ## The isolated machine → circuit step

The one thing Cook–Levin needs and this file does *not* do is turn a machine
(or a `PolyTime2` verifier) into a polynomial-size circuit family.  We name
that obligation as a `Prop` so the dependency is explicit.  It is a definition,
not an axiom: nothing here assumes it, and no theorem below is proved from it
except by taking it as an ordinary hypothesis. -/

/-- **The unproved obligation.**  `V` is computed by a `CircVerifier` whose
witness bound is `c * (|x| + 1) ^ deg` and whose gate count is polynomial.
Constructing this from `PVNP.Complexity.Machine` would be the tableau /
P ⊆ P/poly step. -/
def MachineToCircuit (V : BinStr → BinStr → Bool) (c deg : Nat) : Prop :=
  ∃ cv : CircVerifier,
    (∀ x w, cv.V x w = V x w) ∧
    (∀ x, cv.bound x = c * (x.length + 1) ^ deg)

/-- **Conditional reduction.**  Supplying `MachineToCircuit V c deg` yields a
circuit family for which the verifier's witness condition is equivalent to CNF
satisfiability of that family.  This is a theorem, not an assumption: the
obligation is a hypothesis. -/
theorem sat_iff_of_machine_to_circuit
    (V : BinStr → BinStr → Bool) (c deg : Nat)
    (hMC : MachineToCircuit V c deg) :
    ∃ cv : CircVerifier,
      (∀ x w, cv.V x w = V x w) ∧
      (∀ x, cv.bound x = c * (x.length + 1) ^ deg) ∧
      (∀ x, (∃ w : BinStr, w.length ≤ c * (x.length + 1) ^ deg ∧ V x w = true)
        ↔ SAT (tseitin (cv.circuit x))) := by
  obtain ⟨cv, hV, hb⟩ := hMC
  refine ⟨cv, hV, hb, fun x => ?_⟩
  constructor
  · rintro ⟨w, hl, hv⟩
    exact (cv.sat_iff_poly c deg hb x).mp ⟨w, hl, by rw [hV x w]; exact hv⟩
  · rintro hs
    obtain ⟨w, hl, hv⟩ := (cv.sat_iff_poly c deg hb x).mpr hs
    exact ⟨w, hl, by rw [← hV x w]; exact hv⟩

/-- **Reduction of an NP language, conditional on the machine→circuit step.**
If membership in `L` is exactly the witness condition of `V` with the standard
polynomial witness bound, and `V` admits the machine→circuit construction, then
`L` is recognised by the satisfiability of the resulting CNF family. -/
theorem inNP_to_sat_of_machine_to_circuit
    (L : Language) (V : BinStr → BinStr → Bool) (c deg : Nat)
    (hMC : MachineToCircuit V c deg)
    (hmem : ∀ x : BinStr, L x ↔
      ∃ w : BinStr, w.length ≤ c * (x.length + 1) ^ deg ∧ V x w = true) :
    ∃ cv : CircVerifier, ∀ x : BinStr, (L x ↔ SAT (tseitin (cv.circuit x))) := by
  obtain ⟨cv, _hV, _hb, hsat⟩ := sat_iff_of_machine_to_circuit V c deg hMC
  exact ⟨cv, fun x => (hmem x).trans (hsat x)⟩

/-! ## A non-vacuous sanity check

The `CircVerifier` interface is inhabited by a concrete, non-trivial example:
the two-bit conjunction verifier `V x w = w₀ ∧ w₁`, computed by the circuit
`inp 0 ∧ inp 1` with witness bound `2`.  This makes the main theorems above
instantiable rather than merely conditional. -/

/-- Example verifier: both of the first two witness bits are true. -/
def exampleV : BinStr → BinStr → Bool :=
  fun _ w => w[0]?.getD false && w[1]?.getD false

/-- Example circuit: `input 0 ∧ input 1`. -/
def exampleCircuit : BinStr → Circuit :=
  fun _ => .and (.inp 0) (.inp 1)

/-- The example packaged as a `CircVerifier` (witness bound `2`, one gate). -/
def exampleVerifier : CircVerifier where
  V := exampleV
  bound := fun _ => 2
  circuit := exampleCircuit
  correct := by
    intro x w _
    show Circuit.eval (bitOf w) (.and (.inp 0) (.inp 1)) =
      (w[0]?.getD false && w[1]?.getD false)
    rfl
  reads_below := by
    intro x i hi
    rcases hi with hi | hi
    · simp only [Circuit.InpMember] at hi
      omega
    · simp only [Circuit.InpMember] at hi
      omega
  gates_poly := by
    refine ⟨1, 0, fun x => ?_⟩
    simp [exampleCircuit, Circuit.numGates]

/-- The assembled equivalence for the example, with no further hypotheses. -/
example (x : BinStr) :
    (∃ w : BinStr, w.length ≤ 2 ∧ exampleV x w = true)
      ↔ SAT (tseitin (exampleCircuit x)) :=
  exampleVerifier.sat_iff x

/-! ## Axiom footprints -/

#print axioms witness_sat_iff
#print axioms CircVerifier.sat_iff
#print axioms CircVerifier.cnf_length_poly
#print axioms reduces_to_sat_of_circuit_verifier
#print axioms sat_iff_of_machine_to_circuit
#print axioms inNP_to_sat_of_machine_to_circuit

end PVNP
