/-
Deutsch–Jozsa for `n = 2`, exactly, over `Q(sqrt 2)`.

This file is **standalone**: it imports nothing and uses only Lean core.  It is
a self-contained companion to `PVNP/Deutsch.lean` and
`PVNP/BernsteinVazirani.lean`; the field `Q2 = Q(sqrt 2)`, its operations and
the `decide +kernel` proof style are copied from those files rather than
imported, so the development has no dependencies.

Everything is exact: amplitudes live in `Q2 = Q(sqrt 2)`, represented as pairs
`a + b sqrt 2` of rationals; probabilities are extracted as `a^2 + 2 b^2`.
Every amplitude produced by the three-qubit circuit is a pure multiple of
`sqrt 2` (its rational part is zero), so this extraction is the genuine
squared modulus of a real amplitude.  There is no `sorry`, no `axiom`, and no
`native_decide`; every computation is checked by the kernel.

Contents
--------
* `Q2`: the field operations and the operation `prob a = a^2 + 2 b^2`.
* `State3 = Fin 4 -> Bool -> Q2`: three-qubit states, the input register
  indexed by `Fin 4` (`00, 01, 10, 11`) and the ancilla by `Bool`.
* The gates `HIn` (two-qubit Hadamard on the input register), `HAn` (Hadamard
  on the ancilla), the phase oracle `oracle f : |x,y> -> |x, y xor f x>`, and
  the circuit `circuit f = HIn . O_f . (HAn . HIn)` sending
  `|0,0,1> -> H^{⊗3} -> O_f -> H^{⊗2} ⊗ I`.
* `walsh f x = sum_y (-1)^{f y + x.y}`: the (real, integer) Walsh sum.
* `circuit_amp`: the exact amplitude of `|x>|b>` after the circuit is
  `±(1/(4 sqrt 2)) * walsh f x`.
* `circuit_prob`: the probability of reading input string `x` is
  `walsh f x ^ 2 / 16` — the full output distribution.
* `dj_constant_*`, `dj_balanced_*`: the outcome is `00` with probability `1`
  exactly when `f` is constant; for balanced `f` the outcome is a nonzero
  string with probability `1` (in fact, for `n = 2` it is deterministic:
  `dj_balanced_deterministic`).
* `Tree`: deterministic classical decision trees querying `f x`, and the
  exact lower bound: no tree of depth `≤ 2` decides the promise
  (`no_correct_shallow`), while `djTree` of depth `3` does.  The adversary is
  `exists_balanced_two_false`: for any two queried points there is a balanced
  function answering `false` at both, so it is indistinguishable from the
  constant-`false` function along the `false` branch.
* `dj_separation`: one quantum oracle call versus three classical queries.
-/

set_option linter.unusedSimpArgs false

namespace PVNP

namespace DeutschJozsa

/-! ## The ring `Q(sqrt 2)` (add, neg, mul; no inverse or Field instance is used) -/

/-- An element `a + b sqrt 2` of `Q(sqrt 2)`, with `a, b : Rat`. -/
structure Q2 where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

namespace Q2

def add (x y : Q2) : Q2 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : Q2) : Q2 := ⟨-x.re, -x.im⟩
def sub (x y : Q2) : Q2 := ⟨x.re - y.re, x.im - y.im⟩
/-- `(a + b sqrt 2)(c + d sqrt 2) = (ac + 2bd) + (ad + bc) sqrt 2`. -/
def mul (x y : Q2) : Q2 :=
  ⟨x.re * y.re + 2 * (x.im * y.im), x.re * y.im + x.im * y.re⟩
def zero : Q2 := ⟨0, 0⟩
def one : Q2 := ⟨1, 0⟩

instance : Add Q2 := ⟨add⟩
instance : Neg Q2 := ⟨neg⟩
instance : Sub Q2 := ⟨sub⟩
instance : Mul Q2 := ⟨mul⟩
instance : Zero Q2 := ⟨zero⟩
instance : One Q2 := ⟨one⟩
instance (n : Nat) : OfNat Q2 n := ⟨⟨(n : Rat), 0⟩⟩

@[ext] theorem ext (x y : Q2) (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

/-- `1/2`. -/
def half : Q2 := ⟨1 / 2, 0⟩
/-- `1/sqrt 2 = sqrt 2 / 2 = (0, 1/2)`. -/
def invSqrt2 : Q2 := ⟨0, 1 / 2⟩

/-- A phase `(-1)^b`. -/
def sign (b : Bool) : Q2 := if b then -1 else 1

/-- The squared modulus of an amplitude `a + b sqrt 2` when `a * b = 0`.  Every
amplitude in the circuit below is a pure multiple of `sqrt 2` (its rational
part is zero), so this is the physical probability. -/
def prob (x : Q2) : Rat := x.re * x.re + 2 * (x.im * x.im)

theorem neg_mul_neg (a b : Rat) : (-a) * (-b) = a * b := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

/-- Probability is invariant under negation. -/
theorem prob_neg (x : Q2) : prob (neg x) = prob x := by
  simp only [prob, neg, neg_mul_neg]

end Q2

/-! ## Three-qubit states and gates

A three-qubit state is a function of the two-bit input register `x : Fin 4`
and the ancilla bit `y : Bool`.  The index encoding of `Fin 4` is the usual
`0 = 00`, `1 = 01`, `2 = 10`, `3 = 11`, with the first bit (the `2`'s place)
the high bit. -/

abbrev State3 : Type := Fin 4 → Bool → Q2

/-- The input `|0,0,1>`: both input qubits `0`, ancilla `1`. -/
def init3 : State3 := fun x y => if x = 0 then (if y then 1 else 0) else 0

/-- `sum4 g = g 0 + g 1 + g 2 + g 3`. -/
def sum4 (g : Fin 4 → Q2) : Q2 := g 0 + g 1 + g 2 + g 3

/-- The low bit of an index. -/
def bit0 (x : Fin 4) : Bool := decide (x.val % 2 = 1)

/-- The high bit of an index. -/
def bit1 (x : Fin 4) : Bool := decide (2 ≤ x.val)

/-- The parity of the two-bit dot product `x . y`. -/
def dot (x y : Fin 4) : Bool := (bit0 x && bit0 y) != (bit1 x && bit1 y)

/-- `(-1)^(x . y)`. -/
def sign2 (x y : Fin 4) : Q2 := Q2.sign (dot x y)

/-- Exhaustion of `Fin 4` by its four elements. -/
theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ x : Fin 4, P x := by
  intro x
  match x with
  | ⟨n, hn⟩ =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | Nat.succ (Nat.succ (Nat.succ (Nat.succ k))) => omega

/-- `H ⊗ H` on the input register, in closed form
`(H^{⊗2} psi) x = (1/2) sum_y (-1)^(x.y) psi y`. -/
def HIn (psi : State3) : State3 := fun x y =>
  Q2.half * sum4 (fun x' => sign2 x x' * psi x' y)

/-- The Hadamard gate on the ancilla:
`(H psi) x |0> = (psi x |0> + psi x |1>)/sqrt 2`,
`(H psi) x |1> = (psi x |0> - psi x |1>)/sqrt 2`. -/
def HAn (psi : State3) : State3 := fun x y =>
  Q2.invSqrt2 *
    (if y then Q2.sub (psi x false) (psi x true)
          else Q2.add (psi x false) (psi x true))

/-- The oracle `O_f : |x,y> -> |x, y xor f x>`.  It only permutes amplitudes. -/
def oracle (f : Fin 4 → Bool) (psi : State3) : State3 := fun x y =>
  psi x (y != f x)

/-- The Deutsch–Jozsa circuit `|0,0,1> -> H^{⊗3} -> O_f -> H^{⊗2} ⊗ I`. -/
def circuit (f : Fin 4 → Bool) : State3 :=
  HIn (oracle f (HAn (HIn init3)))

/-- The normalization constant `1/(4 sqrt 2) = sqrt 2 / 8 = (0, 1/8)`. -/
def c4 : Q2 := ⟨0, 1 / 8⟩

/-- The Walsh sum `sum_y (-1)^(f y + x.y)`, an integer written in `Q2`. -/
def walsh (f : Fin 4 → Bool) (x : Fin 4) : Q2 :=
  sign2 x 0 * Q2.sign (f 0) + sign2 x 1 * Q2.sign (f 1) +
  sign2 x 2 * Q2.sign (f 2) + sign2 x 3 * Q2.sign (f 3)

/-- Probability of reading the input string `x`, summed over the ancilla.  As with `prob`, this is
the physical probability when the amplitudes have zero rational part — true for every state produced by
`circuit` (`circuit_re_zero`); in general the squared modulus also has a cross term. -/
def probInput (psi : State3) (x : Fin 4) : Rat :=
  Q2.prob (psi x false) + Q2.prob (psi x true)

/-! ## The amplitude produced by the circuit -/

/-- **Amplitude formula.**  After the circuit the amplitude of `|x, b>` is
`(1/(4 sqrt 2)) * walsh f x` when `b = 0`, and its negative when `b = 1`. -/
theorem circuit_amp (f : Fin 4 → Bool) (x : Fin 4) (y : Bool) :
    circuit f x y =
      (if y then Q2.neg (Q2.mul c4 (walsh f x)) else Q2.mul c4 (walsh f x)) := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3
  all_goals
    revert x
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
      (cases y <;>
        simp only [circuit, HIn, HAn, oracle, init3, sum4, c4, walsh, sign2, dot,
          bit0, bit1, Q2.half, Q2.invSqrt2, Q2.sign, Q2.add, Q2.neg, Q2.sub, Q2.mul,
          Q2.zero, Q2.one, h0, h1, h2, h3] <;>
        decide +kernel)

/-- The Walsh sum is an integer: it has zero `sqrt 2` component. -/
theorem walsh_im_zero (f : Fin 4 → Bool) (x : Fin 4) : (walsh f x).im = 0 := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3
  all_goals
    revert x
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
      (simp only [walsh, sign2, dot, bit0, bit1, Q2.sign, Q2.add, Q2.mul, Q2.neg,
        Q2.zero, Q2.one, h0, h1, h2, h3] <;>
      decide +kernel)

/-- **Validity of the probability extraction.**  Every amplitude produced by
the circuit is a pure multiple of `sqrt 2`: its rational part is zero.  Hence
`prob a = a.re^2 + 2 a.im^2` is the genuine squared modulus of the real
amplitude, with no missing cross term. -/
theorem circuit_re_zero (f : Fin 4 → Bool) (x : Fin 4) (y : Bool) :
    (circuit f x y).re = 0 := by
  rw [circuit_amp]
  cases y
  · show (Q2.mul c4 (walsh f x)).re = 0
    simp [Q2.mul, c4, walsh_im_zero, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
  · show (Q2.neg (Q2.mul c4 (walsh f x))).re = 0
    simp [Q2.neg, Q2.mul, c4, walsh_im_zero, Rat.mul_zero, Rat.zero_mul, Rat.add_zero,
      Rat.neg_zero]

/-- **Probability formula / full distribution.**  The probability of reading
input string `x` is `walsh f x ^ 2 / 16`, a rational.  This is
`|amplitude|^2` summed over the ancilla; since the amplitude of `|x,0>` is
`(0, walsh/8)` and that of `|x,1>` is its negative, both contribute
`2 * (walsh/8)^2 = walsh^2/32`. -/
theorem circuit_prob (f : Fin 4 → Bool) (x : Fin 4) :
    probInput (circuit f) x = (walsh f x).re * (walsh f x).re / 16 := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3
  all_goals
    revert x
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
      (simp only [probInput, circuit, HIn, HAn, oracle, init3, sum4, c4, walsh,
        sign2, dot, bit0, bit1, Q2.prob, Q2.half, Q2.invSqrt2, Q2.sign, Q2.add,
        Q2.neg, Q2.sub, Q2.mul, Q2.zero, Q2.one, h0, h1, h2, h3] <;>
      decide +kernel)

/-! ## The promise and the outcome classification -/

/-- Number of `true` values, as a `Nat`. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

/-- The Hamming weight of a two-bit Boolean function. -/
def trueCount (f : Fin 4 → Bool) : Nat :=
  b2n (f 0) + b2n (f 1) + b2n (f 2) + b2n (f 3)

/-- `f` is balanced: exactly two of its four values are `true`. -/
def isBalanced (f : Fin 4 → Bool) : Bool := trueCount f == 2

/-- `f` is constant: all four values agree. -/
def isConstant (f : Fin 4 → Bool) : Bool :=
  (f 0 == f 1) && (f 1 == f 2) && (f 2 == f 3)

/-- The Deutsch–Jozsa promise: `f` is constant or balanced. -/
def promised (f : Fin 4 → Bool) : Prop :=
  isConstant f = true ∨ isBalanced f = true

/-- A constant `f` yields outcome `00` with probability `1`. -/
theorem dj_constant_zero (f : Fin 4 → Bool) :
    isConstant f = true → probInput (circuit f) 0 = 1 := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3
  all_goals
    intro hf
    simp only [probInput, circuit, HIn, HAn, oracle, init3, sum4, c4, walsh, sign2,
      dot, bit0, bit1, Q2.prob, Q2.half, Q2.invSqrt2, Q2.sign, Q2.add, Q2.neg,
      Q2.sub, Q2.mul, Q2.zero, Q2.one, isConstant, h0, h1, h2, h3] at hf ⊢
    first
    | decide +kernel
    | (exact absurd hf (by decide +kernel))

/-- A constant `f` gives probability `0` to every nonzero input string. -/
theorem dj_constant_nonzero (f : Fin 4 → Bool) :
    isConstant f = true → ∀ x : Fin 4, x ≠ 0 → probInput (circuit f) x = 0 := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3
  all_goals
    intro hf x hx
    revert x
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
      (intro hx <;>
        simp only [probInput, circuit, HIn, HAn, oracle, init3, sum4, c4, walsh,
          sign2, dot, bit0, bit1, Q2.prob, Q2.half, Q2.invSqrt2, Q2.sign, Q2.add,
          Q2.neg, Q2.sub, Q2.mul, Q2.zero, Q2.one, isConstant, h0, h1, h2, h3] at hf ⊢ <;>
        first
        | (exact absurd rfl hx)
        | decide +kernel
        | (exact absurd hf (by decide +kernel)))

/-- A balanced `f` gives probability `0` to the outcome `00`. -/
theorem dj_balanced_zero (f : Fin 4 → Bool) :
    isBalanced f = true → probInput (circuit f) 0 = 0 := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3
  all_goals
    intro hf
    simp only [probInput, circuit, HIn, HAn, oracle, init3, sum4, c4, walsh, sign2,
      dot, bit0, bit1, Q2.prob, Q2.half, Q2.invSqrt2, Q2.sign, Q2.add, Q2.neg,
      Q2.sub, Q2.mul, Q2.zero, Q2.one, isBalanced, trueCount, b2n, h0, h1, h2, h3] at hf ⊢
    first
    | decide +kernel
    | (exact absurd hf (by decide +kernel))

/-- A balanced `f` puts total probability `1` on the nonzero outcomes. -/
theorem dj_balanced_nonzero_total (f : Fin 4 → Bool) :
    isBalanced f = true →
      probInput (circuit f) 1 + probInput (circuit f) 2 + probInput (circuit f) 3 = 1 := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3
  all_goals
    intro hf
    simp only [probInput, circuit, HIn, HAn, oracle, init3, sum4, c4, walsh, sign2,
      dot, bit0, bit1, Q2.prob, Q2.half, Q2.invSqrt2, Q2.sign, Q2.add, Q2.neg,
      Q2.sub, Q2.mul, Q2.zero, Q2.one, isBalanced, trueCount, b2n, h0, h1, h2, h3] at hf ⊢
    first
    | decide +kernel
    | (exact absurd hf (by decide +kernel))

/-- The nonzero outcome of a balanced function: the "direction" `w` with
`(-1)^f = ±(-1)^(x.w)`.  For `n = 2` every balanced `f` is of this form. -/
def balancedOutcome (f : Fin 4 → Bool) : Fin 4 :=
  if f 0 then
    (if f 1 then 2 else if f 2 then 1 else 3)
  else
    (if f 1 then (if f 2 then 3 else 1) else 2)

/-- **For `n = 2` the balanced case is deterministic.**  There is a single
nonzero input string `balancedOutcome f` with probability `1`; all others have
probability `0`.  This is the exact full distribution in the balanced case. -/
theorem dj_balanced_deterministic (f : Fin 4 → Bool) :
    isBalanced f = true →
      probInput (circuit f) (balancedOutcome f) = 1 ∧
        ∀ x : Fin 4, x ≠ balancedOutcome f → probInput (circuit f) x = 0 := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3
  all_goals
    intro hf
    refine ⟨?_, ?_⟩
    · simp only [probInput, circuit, HIn, HAn, oracle, init3, sum4, c4, walsh, sign2,
        dot, bit0, bit1, Q2.prob, Q2.half, Q2.invSqrt2, Q2.sign, Q2.add, Q2.neg,
        Q2.sub, Q2.mul, Q2.zero, Q2.one, isBalanced, trueCount, b2n,
        balancedOutcome, h0, h1, h2, h3] at hf ⊢
      first
      | decide +kernel
      | (exact absurd hf (by decide +kernel))
    · intro x hx
      -- `balancedOutcome f` is now a concrete index; enumerate `x`.
      have hz : balancedOutcome f = balancedOutcome f := rfl
      revert x
      refine fin4_cases ?_ ?_ ?_ ?_ <;>
        (intro hx <;>
          simp only [probInput, circuit, HIn, HAn, oracle, init3, sum4, c4, walsh,
            sign2, dot, bit0, bit1, Q2.prob, Q2.half, Q2.invSqrt2, Q2.sign, Q2.add,
            Q2.neg, Q2.sub, Q2.mul, Q2.zero, Q2.one, isBalanced, trueCount, b2n,
            balancedOutcome, h0, h1, h2, h3] at hf hx ⊢ <;>
          first
          | (exact absurd rfl hx)
          | decide +kernel
          | (exact absurd hf (by decide +kernel)))

/-- **Outcome `00` iff constant.**  On a promised function, the outcome `00`
has probability exactly `1` if and only if `f` is constant. -/
theorem dj_outcome_iff (f : Fin 4 → Bool) (hp : promised f) :
    probInput (circuit f) 0 = 1 ↔ isConstant f = true := by
  constructor
  · intro h
    rcases hp with hc | hb
    · exact hc
    · have hz := dj_balanced_zero f hb
      rw [hz] at h
      exact absurd h (by decide)
  · exact dj_constant_zero f

/-- The circuit makes exactly one oracle call. -/
def OneOracleCall3 (A : (Fin 4 → Bool) → State3) : Prop :=
  ∃ pre : State3, ∃ post : State3 → State3,
    ∀ f : Fin 4 → Bool, A f = post (oracle f pre)

/-- The Deutsch–Jozsa circuit is a one-query quantum procedure. -/
theorem circuit_one_oracle : OneOracleCall3 circuit :=
  ⟨HAn (HIn init3), HIn, fun _ => rfl⟩

/-! ## The deterministic classical query model

A deterministic algorithm with oracle access to `f : Fin 4 → Bool` is an
adaptive binary decision tree.  Internal nodes carry a query point `q : Fin 4`
and two subtrees; leaves output `true` for "balanced" and `false` for
"constant". -/

inductive Tree where
  | leaf (out : Bool)
  | node (q : Fin 4) (lo hi : Tree)
  deriving Repr

namespace Tree

/-- Run the tree on the oracle `f`. -/
def eval : Tree → (Fin 4 → Bool) → Bool
  | leaf o, _ => o
  | node q lo hi, f => if f q then eval hi f else eval lo f

/-- Depth (worst-case number of queries). -/
def depth : Tree → Nat
  | leaf _ => 0
  | node _ lo hi => 1 + Nat.max (depth lo) (depth hi)

/-- The tree decides the promise: on every constant or balanced `f` it outputs
`true` iff `f` is balanced. -/
def Correct (t : Tree) : Prop :=
  ∀ f : Fin 4 → Bool, promised f → eval t f = isBalanced f

end Tree

/-! ### The adversary lemma

Any two queried points are avoided by some balanced function taking the value
`false` there; such a function is indistinguishable from the constant-`false`
function along a branch that has so far answered `false`.  The witness is
found by exhaustive search over the `16` Boolean functions on `Fin 4`, encoded
as `Fin 16` so that `decide` can perform the search. -/

/-- Decode a `Fin 16` into a Boolean function on `Fin 4`. -/
def fin4val (k : Fin 16) : Fin 4 → Bool := fun i =>
  if i = 0 then decide (k.val % 2 = 1)
  else if i = 1 then decide ((k.val / 2) % 2 = 1)
  else if i = 2 then decide ((k.val / 4) % 2 = 1)
  else decide ((k.val / 8) % 2 = 1)

/-- **Adversary.**  For any two points `x, y` there is a balanced function
which is `false` at both. -/
theorem exists_balanced_two_false (x y : Fin 4) :
    ∃ f : Fin 4 → Bool, isBalanced f = true ∧ f x = false ∧ f y = false := by
  have h : ∀ x y : Fin 4, ∃ k : Fin 16,
      isBalanced (fin4val k) = true ∧ fin4val k x = false ∧ fin4val k y = false := by
    decide
  obtain ⟨k, hk⟩ := h x y
  exact ⟨fin4val k, hk⟩

/-- The all-`false` function is constant. -/
theorem isConstant_const_false : isConstant (fun _ => false) = true := by
  decide +kernel

/-- The all-`false` function is not balanced. -/
theorem isBalanced_const_false : isBalanced (fun _ => false) = false := by
  decide +kernel

/-- **Classical lower bound.**  No decision tree of depth at most `2` decides
the promise.  Along the all-`false` branch the tree sees a constant function;
the adversary lemma produces a balanced function giving the same answers, so
the two reach the same leaf with different correct outputs. -/
theorem no_correct_shallow (t : Tree) (hd : Tree.depth t ≤ 2) :
    ¬ Tree.Correct t := by
  intro hc
  cases t with
  | leaf o =>
      have h1 := hc (fun _ => false) (Or.inl isConstant_const_false)
      simp only [Tree.eval] at h1
      rw [isBalanced_const_false] at h1
      obtain ⟨b, hb, -, -⟩ := exists_balanced_two_false 0 0
      have h2 := hc b (Or.inr hb)
      simp only [Tree.eval] at h2
      rw [hb] at h2
      rw [h1] at h2
      exact absurd h2 (by decide)
  | node q lo hi =>
      have hd' : Nat.max (Tree.depth lo) (Tree.depth hi) ≤ 1 := by
        simp only [Tree.depth] at hd
        omega
      have hdlo : Tree.depth lo ≤ 1 :=
        Nat.le_trans (Nat.le_max_left _ _) hd'
      have h1 := hc (fun _ => false) (Or.inl isConstant_const_false)
      simp [Tree.eval, isBalanced_const_false] at h1
      cases lo with
      | leaf o =>
          simp [Tree.eval] at h1
          obtain ⟨b, hb, hbq, -⟩ := exists_balanced_two_false q q
          have h2 := hc b (Or.inr hb)
          simp [Tree.eval, hbq] at h2
          rw [hb] at h2
          rw [h1] at h2
          exact absurd h2 (by decide)
      | node q2 lo2 hi2 =>
          have hdl2 : Tree.depth lo2 = 0 := by
            have hm : Nat.max (Tree.depth lo2) (Tree.depth hi2) = 0 := by
              simp only [Tree.depth] at hdlo
              omega
            have hle : Tree.depth lo2 ≤ 0 :=
              Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_eq hm)
            omega
          cases lo2 with
          | leaf o =>
              simp [Tree.eval] at h1
              obtain ⟨b, hb, hbq, hbq2⟩ := exists_balanced_two_false q q2
              have h2 := hc b (Or.inr hb)
              simp [Tree.eval, hbq, hbq2] at h2
              rw [hb] at h2
              rw [h1] at h2
              exact absurd h2 (by decide)
          | node _ _ _ =>
              simp only [Tree.depth] at hdl2
              omega

/-- **Three classical queries are necessary.** -/
theorem classical_three_needed (t : Tree) (hc : Tree.Correct t) :
    3 ≤ Tree.depth t := by
  rcases Nat.lt_or_ge (Tree.depth t) 3 with hlt | hge
  · have hle : Tree.depth t ≤ 2 := by omega
    exact False.elim (no_correct_shallow t hle hc)
  · exact hge

/-- An explicit depth-three strategy: query `0`, `1`, `2` and output
`false` exactly when all three answers agree.  On a promised function, three
agreeing values force constancy; otherwise the function is balanced. -/
def djTree : Tree :=
  .node 0
    (.node 1
      (.node 2 (.leaf false) (.leaf true))
      (.node 2 (.leaf true) (.leaf true)))
    (.node 1
      (.node 2 (.leaf true) (.leaf true))
      (.node 2 (.leaf true) (.leaf false)))

/-- The depth-three tree decides the promise. -/
theorem djTree_correct : Tree.Correct djTree := by
  intro f hf
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
    simp only [promised, isConstant, isBalanced, trueCount, b2n, Tree.eval, djTree,
      h0, h1, h2, h3] at hf ⊢ <;>
    first
    | decide +kernel
    | (exact absurd hf (by decide +kernel))

/-- The explicit tree has depth `3`. -/
theorem djTree_depth : Tree.depth djTree = 3 := by
  decide +kernel

/-- **Three classical queries suffice.** -/
theorem classical_three_suffice :
    ∃ t : Tree, Tree.Correct t ∧ Tree.depth t = 3 :=
  ⟨djTree, djTree_correct, djTree_depth⟩

/-- **Classical query complexity is exactly three.** -/
theorem classical_exactly_three :
    (∃ t : Tree, Tree.Correct t ∧ Tree.depth t = 3) ∧
      ∀ t : Tree, Tree.Correct t → 3 ≤ Tree.depth t :=
  ⟨classical_three_suffice, classical_three_needed⟩

/-! ## The separation -/

/-- **Deutsch–Jozsa separation for `n = 2`.**  One quantum oracle call decides
the promise with certainty: outcome `00` with probability `1` iff `f` is
constant, and a nonzero outcome with probability `1` if `f` is balanced.
Every deterministic classical decision tree needs at least three queries, and
three suffice. -/
theorem dj_separation :
    OneOracleCall3 circuit ∧
    (∀ f : Fin 4 → Bool, isConstant f = true →
        probInput (circuit f) 0 = 1 ∧
          ∀ x : Fin 4, x ≠ 0 → probInput (circuit f) x = 0) ∧
    (∀ f : Fin 4 → Bool, isBalanced f = true →
        probInput (circuit f) 0 = 0 ∧
          probInput (circuit f) 1 + probInput (circuit f) 2 +
            probInput (circuit f) 3 = 1) ∧
    (∀ t : Tree, Tree.Correct t → 3 ≤ Tree.depth t) ∧
    (∃ t : Tree, Tree.Correct t ∧ Tree.depth t = 3) :=
  ⟨circuit_one_oracle,
   fun f hf => ⟨dj_constant_zero f hf, fun x hx => dj_constant_nonzero f hf x hx⟩,
   fun f hf => ⟨dj_balanced_zero f hf, dj_balanced_nonzero_total f hf⟩,
   classical_three_needed,
   classical_three_suffice⟩

end DeutschJozsa

end PVNP
