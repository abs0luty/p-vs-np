/-
Deutsch's problem and the smallest exact quantum-versus-classical query separation.

Design note
-----------
Everything here is exact rational arithmetic; there is no floating point, no
`native_decide`, no `sorry`, and no `axiom`.  The field of amplitudes is

  `Q2 = ℚ(√2)`, represented as pairs `⟨a, b⟩` meaning `a + b√2`

with `√2 * √2 = 2`, so multiplication is

  `(a + b√2)(c + d√2) = (ac + 2bd) + (ad + bc)√2`.

The inverse of `a + b√2` is `(a - b√2) / (a² - 2b²)`, which is the conjugate
formula; it uses `Rat`'s built-in division.  The extraction of a measurement
probability from an amplitude is the task's `prob ⟨a,b⟩ = a² + 2b²`.  Along the
Deutsch circuit every amplitude is either rational (`b = 0`) or a pure multiple
of `√2` (`a = 0`), and on both classes `a² + 2b²` is the genuine squared real
value, so the extracted probabilities are the physical ones.

Contents
--------
* `Q2`: the field operations, the commutative-ring axioms (proved as separate
  theorems), and the concrete identities `√2 · (1/√2) = 1`, `prob (1/√2) = 1/2`.
* `QState`, `State2`: one- and two-qubit states.
* The gates `Hadamard`, `BitFlip`, `Phase` (one qubit), their two-qubit lifts
  `H1`, `H2`, `X1`, `X2`, `Z1`, `Z2`, and the oracle `O_f` on `|x,y> ↦ |x,y⊕f x>`.
* `finalState f`: Deutsch's circuit `|0>|1> → H⊗H → O_f → H_1 → measure`.
* `deutsch_quantum_correct`: for every `f : Bool → Bool`, the measured first bit
  is `f 0 ⊕ f 1` with probability exactly `1`.
* `DTree` and `DTree.classical_lower`: every deterministic classical decision
  tree that computes `f 0 ⊕ f 1` for all four `f` makes at least `2` oracle
  queries (the bound proved is stronger than depth: at least two query nodes).
* `deutsch_separation`: one formal statement combining the two bounds.  Since
  `finalState` is `H_1 ∘ O_f ∘ (H_1 ∘ H_2)` with a single syntactic occurrence
  of `f`, it is a genuine one-query quantum procedure (`OneOracleCall`).

Gap
---
A full `Field` instance for `Q2` would need `mul_inv_cancel`.  The inverse is
defined and the concrete inverse relation `√2 · (1/√2) = 1` is proved, but the
symbolic cancellation law is not formalised.  Nothing in the separation theorem
uses it.  Likewise the commutative-ring laws are supplied as individual
theorems rather than packaged into a typeclass instance, because Lean 4 core
ships no algebraic hierarchy (the project defines its own `CommSemiring` in
`PVNP.ArithCircuit`; this file stays independent of it).

Query-model note
----------------
The separation is unconditional and exact in the oracle query model: the
function problem `f ↦ f 0 ⊕ f 1` (no promise) on two-bit Boolean oracles is
solved by a one-query quantum procedure and requires two queries classically.  Note the scope: the promise problem is
decided by a deterministic two-query algorithm, so it lies in `P^A` as well as
`BQP^A`; this is a *query-complexity* separation, not a separation of the
classes `P^A` and `BQP^A`.  The language-level oracle separations behind the
`P = BQP` barrier are Simon's problem and the recursive Fourier sampling of
Bernstein–Vazirani (1997), where the quantum advantage is superpolynomial.
-/

-- Several proofs feed `simp only` a superset of the `Rat`/`Q2` lemmas that the
-- particular goal needs; the redundant entries are harmless, so silence the
-- "unused simp argument" linter locally.
set_option linter.unusedSimpArgs false

namespace PVNP

namespace Deutsch

/-! ## The exact field `Q2 = ℚ(√2)` -/

/-- An element `a + b√2` of `ℚ(√2)`, with `a, b : ℚ`. -/
structure Q2 where
  a : Rat
  b : Rat
deriving DecidableEq, Repr

namespace Q2

/-- Extensionality, registered so that `ext` splits a `Q2` equality into its two
rational coordinates. -/
@[ext] theorem ext' {x y : Q2} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x with
  | mk xa xb =>
    cases y with
    | mk ya yb =>
      simp only at ha hb
      rw [ha, hb]

def zero : Q2 := ⟨0, 0⟩

def one : Q2 := ⟨1, 0⟩

/-- The embedding `r ↦ r + 0·√2`. -/
def ofRat (r : Rat) : Q2 := ⟨r, 0⟩

def add (x y : Q2) : Q2 := ⟨x.a + y.a, x.b + y.b⟩

def neg (x : Q2) : Q2 := ⟨-x.a, -x.b⟩

def sub (x y : Q2) : Q2 := ⟨x.a - y.a, x.b - y.b⟩

def mul (x y : Q2) : Q2 := ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩

/-- The inverse of `a + b√2` is `(a - b√2)/(a² - 2b²)`. -/
def inv (x : Q2) : Q2 :=
  let d := x.a * x.a - 2 * (x.b * x.b)
  ⟨x.a / d, -(x.b / d)⟩

/-- `1/2`, written via `Rat.normalize` so that it is reducible by `decide`. -/
def half : Rat := Rat.normalize 1 2

/-- `√2`. -/
def sqrt2 : Q2 := ⟨0, 1⟩

/-- `1/√2 = √2/2 = ⟨0, 1/2⟩`. -/
def invSqrt2 : Q2 := ⟨0, half⟩

/-- Probability of an amplitude `a + b√2` when `a * b = 0`, which holds for every amplitude in
the Deutsch circuit below: `a² + 2b²`.  For a general `a + b√2` the squared real modulus also has
the cross term `2√2·ab`; no theorem here uses `prob` outside the `a * b = 0` class. -/
def prob (x : Q2) : Rat := x.a * x.a + 2 * (x.b * x.b)

/-! ### Commutative-ring laws -/

theorem add_comm (x y : Q2) : add x y = add y x := by
  ext <;> simp only [add, Rat.add_comm]

theorem add_assoc (x y z : Q2) : add (add x y) z = add x (add y z) := by
  ext <;> simp only [add, Rat.add_assoc]

theorem zero_add (x : Q2) : add zero x = x := by
  ext <;> simp only [add, zero, Rat.zero_add]

theorem add_zero (x : Q2) : add x zero = x := by
  ext <;> simp only [add, zero, Rat.add_zero]

/-- A commutativity lemma for `Rat` multiplication, needed by the associativity
expansion below. -/
theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

theorem mul_comm (x y : Q2) : mul x y = mul y x := by
  ext <;> simp only [mul]
  · rw [Rat.mul_comm x.a y.a, Rat.mul_comm x.b y.b]
  · rw [Rat.mul_comm x.a y.b, Rat.mul_comm x.b y.a, Rat.add_comm]

theorem mul_assoc (x y z : Q2) : mul (mul x y) z = mul x (mul y z) := by
  ext <;> simp only [mul, Rat.mul_add, Rat.add_mul, Rat.mul_assoc, Rat.mul_comm,
    rat_mul_left_comm, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]

theorem one_mul (x : Q2) : mul one x = x := by
  ext <;> simp only [mul, one, Rat.one_mul, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]

theorem mul_one (x : Q2) : mul x one = x := by
  ext <;> simp only [mul, one, Rat.one_mul, Rat.mul_one, Rat.zero_mul, Rat.mul_zero,
    Rat.add_zero, Rat.zero_add]

theorem zero_mul (x : Q2) : mul zero x = zero := by
  ext <;> simp only [mul, zero, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]

theorem mul_zero (x : Q2) : mul x zero = zero := by
  ext <;> simp only [mul, zero, Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add]

theorem mul_add (x y z : Q2) : mul x (add y z) = add (mul x y) (mul x z) := by
  ext <;> simp only [mul, add, Rat.mul_add, Rat.add_mul, Rat.add_assoc, Rat.add_comm,
    Rat.add_left_comm]

theorem add_mul (x y z : Q2) : mul (add x y) z = add (mul x z) (mul y z) := by
  ext <;> simp only [mul, add, Rat.mul_add, Rat.add_mul, Rat.add_assoc, Rat.add_comm,
    Rat.add_left_comm]

theorem add_neg_cancel (x : Q2) : add x (neg x) = zero := by
  ext <;> simp only [add, neg, zero, Rat.add_neg_cancel]

theorem sub_eq_add_neg (x y : Q2) : sub x y = add x (neg y) := by
  ext <;> simp only [sub, add, neg, Rat.sub_eq_add_neg]

theorem neg_neg (x : Q2) : neg (neg x) = x := by
  ext <;> simp only [neg, Rat.neg_neg]

/-! ### Concrete arithmetic used by the circuit -/

theorem sqrt2_mul_invSqrt2 : mul sqrt2 invSqrt2 = one := by
  simp only [mul, sqrt2, invSqrt2, half, one, Rat.add_def, Rat.mul_def, Rat.sub_def,
    Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add]
  decide

theorem invSqrt2_mul_sqrt2 : mul invSqrt2 sqrt2 = one := by
  rw [mul_comm, sqrt2_mul_invSqrt2]

theorem prob_invSqrt2 : prob invSqrt2 = half := by
  simp only [prob, invSqrt2, half, Rat.add_def, Rat.mul_def, Rat.sub_def, Rat.zero_mul,
    Rat.mul_zero, Rat.add_zero, Rat.zero_add]
  decide

theorem prob_neg_invSqrt2 : prob (neg invSqrt2) = half := by
  simp only [prob, neg, invSqrt2, half, Rat.neg, Rat.add_def, Rat.mul_def, Rat.sub_def,
    Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add]
  decide

theorem prob_ofRat (r : Rat) : prob (ofRat r) = r * r := by
  simp only [prob, ofRat, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]

end Q2

/-! ## One- and two-qubit states and gates -/

/-- A one-qubit state `(α, β)` over `Q2`, with `α` the `|0>` amplitude and `β`
the `|1>` amplitude. -/
structure QState where
  alpha : Q2
  beta : Q2
deriving DecidableEq, Repr

/-- A two-qubit state with amplitudes over `|00>, |01>, |10>, |11>`. -/
structure State2 where
  a00 : Q2
  a01 : Q2
  a10 : Q2
  a11 : Q2
deriving DecidableEq, Repr

/-- The one-qubit Hadamard gate `H = (1/√2)[[1,1],[1,-1]]`. -/
def Hadamard (s : QState) : QState :=
  { alpha := Q2.mul Q2.invSqrt2 (Q2.add s.alpha s.beta)
    beta := Q2.mul Q2.invSqrt2 (Q2.sub s.alpha s.beta) }

/-- The bit-flip gate `X`. -/
def BitFlip (s : QState) : QState :=
  { alpha := s.beta, beta := s.alpha }

/-- The phase gate `Z`, which negates the `|1>` amplitude. -/
def Phase (s : QState) : QState :=
  { alpha := s.alpha, beta := Q2.neg s.beta }

theorem BitFlip_involutive (s : QState) : BitFlip (BitFlip s) = s := by
  cases s with
  | mk al be => rfl

/-- Hadamard on the first (most significant) qubit. -/
def H1 (s : State2) : State2 :=
  { a00 := Q2.mul Q2.invSqrt2 (Q2.add s.a00 s.a10)
    a01 := Q2.mul Q2.invSqrt2 (Q2.add s.a01 s.a11)
    a10 := Q2.mul Q2.invSqrt2 (Q2.sub s.a00 s.a10)
    a11 := Q2.mul Q2.invSqrt2 (Q2.sub s.a01 s.a11) }

/-- Hadamard on the second (least significant) qubit. -/
def H2 (s : State2) : State2 :=
  { a00 := Q2.mul Q2.invSqrt2 (Q2.add s.a00 s.a01)
    a01 := Q2.mul Q2.invSqrt2 (Q2.sub s.a00 s.a01)
    a10 := Q2.mul Q2.invSqrt2 (Q2.add s.a10 s.a11)
    a11 := Q2.mul Q2.invSqrt2 (Q2.sub s.a10 s.a11) }

/-- Bit-flip on the first qubit. -/
def X1 (s : State2) : State2 :=
  { a00 := s.a10, a01 := s.a11, a10 := s.a00, a11 := s.a01 }

/-- Bit-flip on the second qubit. -/
def X2 (s : State2) : State2 :=
  { a00 := s.a01, a01 := s.a00, a10 := s.a11, a11 := s.a10 }

/-- Phase gate on the first qubit. -/
def Z1 (s : State2) : State2 :=
  { a00 := s.a00, a01 := s.a01, a10 := Q2.neg s.a10, a11 := Q2.neg s.a11 }

/-- Phase gate on the second qubit. -/
def Z2 (s : State2) : State2 :=
  { a00 := s.a00, a01 := Q2.neg s.a01, a10 := s.a10, a11 := Q2.neg s.a11 }

/-- `H ⊗ H`, applied to a two-qubit state. -/
def HH (s : State2) : State2 := H1 (H2 s)

/-- The initial state `|0>|1> = |01>`. -/
def initial2 : State2 :=
  { a00 := Q2.zero, a01 := Q2.one, a10 := Q2.zero, a11 := Q2.zero }

/-- The oracle `O_f : |x,y> ↦ |x, y ⊕ f x>`, written out on the four basis
states.  It only permutes amplitudes, so it is exact and unitary. -/
def oracle (f : Bool → Bool) (s : State2) : State2 :=
  match f false, f true with
  | false, false => s
  | false, true  => { a00 := s.a00, a01 := s.a01, a10 := s.a11, a11 := s.a10 }
  | true,  false => { a00 := s.a01, a01 := s.a00, a10 := s.a10, a11 := s.a11 }
  | true,  true  => { a00 := s.a01, a01 := s.a00, a10 := s.a11, a11 := s.a10 }

/-- Deutsch's circuit: `|0>|1>`, then `H⊗H`, then the oracle, then `H` on the
first qubit.  (The subsequent measurement is handled by `prob0`/`prob1`.) -/
def finalState (f : Bool → Bool) : State2 :=
  H1 (oracle f (HH initial2))

/-- Probability that the first qubit is measured `|0>`. -/
def prob0 (s : State2) : Rat := Q2.prob s.a00 + Q2.prob s.a01

/-- Probability that the first qubit is measured `|1>`. -/
def prob1 (s : State2) : Rat := Q2.prob s.a10 + Q2.prob s.a11

/-- Probability that the first qubit is measured as `b`. -/
def probFirst (b : Bool) (s : State2) : Rat := if b then prob1 s else prob0 s

/-- The promised answer `f 0 ⊕ f 1`. -/
def answer (f : Bool → Bool) : Bool := Bool.xor (f false) (f true)

/-! ## The quantum algorithm -/

/-- The state just after `H ⊗ H` applied to `|0>|1>`: the four amplitudes are
`1/2, -1/2, 1/2, -1/2`. -/
theorem initial_after_hadamard :
    HH initial2 =
      { a00 := Q2.ofRat Q2.half
        a01 := Q2.neg (Q2.ofRat Q2.half)
        a10 := Q2.ofRat Q2.half
        a11 := Q2.neg (Q2.ofRat Q2.half) } := by
  simp only [HH, H1, H2, initial2, Q2.zero, Q2.one, Q2.add, Q2.sub, Q2.neg, Q2.mul,
    Q2.ofRat, Q2.invSqrt2, Q2.half, Rat.neg, Rat.add_def, Rat.mul_def, Rat.sub_def,
    Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add]
  decide

/-- For every `f : Bool → Bool`, the first qubit after the circuit is measured
as `f 0 ⊕ f 1` with probability exactly `1`. -/
theorem deutsch_quantum_correct (f : Bool → Bool) :
    probFirst (answer f) (finalState f) = 1 := by
  cases h0 : f false <;> cases h1 : f true <;>
  simp only [finalState, HH, oracle, answer, probFirst, prob0, prob1, Q2.prob,
    H1, H2, initial2, Q2.zero, Q2.one, Q2.add, Q2.sub, Q2.neg, Q2.mul,
    Q2.invSqrt2, Q2.half, h0, h1,
    Rat.add_def, Rat.mul_def, Rat.sub_def] <;>
  decide

/-- The two first-qubit probabilities sum to one on the output state, so the
measurement distribution is complete. -/
theorem deutsch_quantum_normalized (f : Bool → Bool) :
    prob0 (finalState f) + prob1 (finalState f) = 1 := by
  cases h0 : f false <;> cases h1 : f true <;>
  simp only [finalState, HH, oracle, prob0, prob1, Q2.prob,
    H1, H2, initial2, Q2.zero, Q2.one, Q2.add, Q2.sub, Q2.neg, Q2.mul,
    Q2.invSqrt2, Q2.half, h0, h1,
    Rat.add_def, Rat.mul_def, Rat.sub_def] <;>
  decide

/-- The complementary bit has probability exactly zero. -/
theorem deutsch_quantum_wrong_bit (f : Bool → Bool) :
    probFirst (!answer f) (finalState f) = 0 := by
  cases h0 : f false <;> cases h1 : f true <;>
  simp only [finalState, HH, oracle, answer, probFirst, prob0, prob1, Q2.prob,
    H1, H2, initial2, Q2.zero, Q2.one, Q2.add, Q2.sub, Q2.neg, Q2.mul,
    Q2.invSqrt2, Q2.half, h0, h1,
    Rat.add_def, Rat.mul_def, Rat.sub_def] <;>
  decide

/-- A procedure that factors through exactly one oracle application: a fixed
pre-oracle state, the oracle, and an oracle-free post-processing. -/
def OneOracleCall (A : (Bool → Bool) → State2) : Prop :=
  ∃ pre : State2, ∃ post : State2 → State2, ∀ f : Bool → Bool, A f = post (oracle f pre)

/-- Deutsch's circuit is a genuine one-query quantum procedure. -/
theorem finalState_one_query : OneOracleCall finalState :=
  ⟨HH initial2, H1, fun _ => rfl⟩

/-! ## The classical lower bound

A deterministic classical algorithm with oracle access to `f : Bool → Bool` is
an adaptive decision tree.  Internal nodes query `f b` for a bit `b`; leaves
carry an output.  `queries` counts the internal nodes. -/

inductive DTree where
  | leaf (out : Bool)
  | query (b : Bool) (lo hi : DTree)

namespace DTree

/-- Run the tree on an oracle `f`. -/
def eval : DTree → (Bool → Bool) → Bool
  | leaf o, _ => o
  | query b lo hi, f => if f b then eval hi f else eval lo f

/-- Number of oracle queries in the tree. -/
def queries : DTree → Nat
  | leaf _ => 0
  | query _ lo hi => queries lo + queries hi + 1

/-- The tree computes the Deutsch answer on every two-bit function. -/
def correct (t : DTree) : Prop :=
  ∀ f : Bool → Bool, eval t f = Bool.xor (f false) (f true)

/-- A zero-query tree is a leaf. -/
theorem queries_eq_zero {t : DTree} (h : queries t = 0) : ∃ o : Bool, t = leaf o := by
  cases t with
  | leaf o => exact ⟨o, rfl⟩
  | query b lo hi =>
      simp only [queries] at h
      omega

/-- **Classical lower bound.**  Any deterministic decision tree that computes
`f 0 ⊕ f 1` for all four Boolean functions must make at least two queries.

The proof is the direct case analysis on a depth-one tree: a tree with at most
one query is either a constant leaf or a single query `f b` with two constant
leaves.  In the latter case the value at `b` is fixed to `false` and the answer
is `o0`, while `f 0 ⊕ f 1` can be forced to `!o0` by taking the other function
value to be `!o0`; so the tree is wrong on that function, contradicting
`correct`. -/
theorem classical_lower (t : DTree) (hc : t.correct) : 2 ≤ t.queries := by
  by_cases hlt : t.queries < 2
  · exfalso
    have hle : t.queries ≤ 1 := by omega
    cases t with
    | leaf o =>
        cases o with
        | false =>
            exact absurd (hc (fun x => x)) (by decide)
        | true =>
            exact absurd (hc (fun _ => false)) (by decide)
    | query b lo hi =>
        simp only [queries] at hle
        have hl : lo.queries = 0 := by omega
        have hh : hi.queries = 0 := by omega
        rcases queries_eq_zero hl with ⟨o0, rfl⟩
        rcases queries_eq_zero hh with ⟨o1, rfl⟩
        let f : Bool → Bool := fun x => if x = b then false else Bool.not o0
        have hfb : f b = false := by simp [f]
        have hxor : Bool.xor (f false) (f true) = Bool.not o0 := by
          cases b <;> simp [f, Bool.xor]
        have hq := hc f
        simp only [eval, hfb, hxor] at hq
        cases o0 <;> simp at hq
  · omega

end DTree

/-! ## The separation -/

/-- **Deutsch separation.**  For the function problem "compute `f 0 ⊕ f 1` on a
two-bit Boolean oracle `f`" (no promise), there is a quantum procedure using one oracle call
that succeeds with probability `1`, while every deterministic classical
decision tree needs at least two queries.

This is the exact, unconditional separation in the oracle query model.  It is
not an oracle separating `P^A` from `BQP^A` — the promise problem is itself in
`P^A` — so it is a finite analogue of a quantum advantage, not the
relativisation barrier itself. -/
theorem deutsch_separation :
    OneOracleCall finalState ∧
    (∀ f : Bool → Bool, probFirst (answer f) (finalState f) = 1) ∧
    (∀ t : DTree, DTree.correct t → 2 ≤ DTree.queries t) :=
  ⟨finalState_one_query, deutsch_quantum_correct, DTree.classical_lower⟩

/-- The numerical gap: one quantum query is strictly fewer than two classical
queries. -/
theorem deutsch_query_gap : (1 : Nat) < 2 := by decide

end Deutsch

end PVNP
