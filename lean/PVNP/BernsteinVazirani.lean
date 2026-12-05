/-
Bernstein--Vazirani for two qubits, over `Q(sqrt 2)`.

Everything is exact: amplitudes live in `Q2 = Q(sqrt 2)` represented as pairs
`a + b sqrt 2` of rationals, probabilities are extracted as rationals
`a^2 + 2 b^2` (exact here because every amplitude in the circuit is real with zero √2-part, hence
`a b = 0`), and every computation is checked by the kernel
(`decide +kernel`).  No `native_decide`, no `sorry`, no `axiom`.

The file contains:

* the ring `Q2` and the constants `1/sqrt 2 = (0, 1/2)`, `sqrt 2 = (0, 1)`;
* two-qubit state vectors as functions `Fin 4 -> Q2` (and the general
  `QState n = Fin (2^n) -> Q2`);
* the Hadamard `H^{⊗ 2}`, defined by the closed formula
  `(H psi) x = (1/2) * sum_y (-1)^(x . y) psi y`,
  together with the single-qubit Hadamards whose coefficient matrix is proved
  to be the tensor product of the two one-qubit matrices;
* the phase oracle `O_s : |x> -> (-1)^(s . x) |x>`, the `X` gates, and the
  algorithm `|00> -> H^{⊗2} -> O_s -> H^{⊗2}`;
* a proof that for each of the four secrets the final state is the basis state
  `|s>` and the measured probability is `1`;
* a deterministic classical query model as a binary decision tree, and a proof
  that no tree of depth at most one computes all four secrets, while an
  explicit depth-two tree does;
* the separation theorem bundling these facts.
-/

namespace PVNP

/-! ## The field `Q(sqrt 2)` -/

/-- An element `a + b sqrt 2` of `Q(sqrt 2)`, with `a b : Rat`. -/
structure Q2 where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

namespace Q2

def add (x y : Q2) : Q2 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : Q2) : Q2 := ⟨-x.re, -x.im⟩
/-- `(a + b sqrt 2)(c + d sqrt 2) = (ac + 2bd) + (ad + bc) sqrt 2`. -/
def mul (x y : Q2) : Q2 :=
  ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def zero : Q2 := ⟨0, 0⟩
def one : Q2 := ⟨1, 0⟩

instance : Add Q2 := ⟨add⟩
instance : Neg Q2 := ⟨neg⟩
instance : Mul Q2 := ⟨mul⟩
instance : Zero Q2 := ⟨zero⟩
instance : One Q2 := ⟨one⟩
instance (n : Nat) : OfNat Q2 n := ⟨⟨(n : Rat), 0⟩⟩

@[ext] theorem ext (x y : Q2) (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

/-- `1/2` as an element of `Q(sqrt 2)`. -/
def half : Q2 := ⟨1 / 2, 0⟩
/-- `1/sqrt 2 = sqrt 2 / 2 = (0, 1/2)`. -/
def invSqrt2 : Q2 := ⟨0, 1 / 2⟩
/-- `sqrt 2 = (0, 1)`. -/
def sqrt2 : Q2 := ⟨0, 1⟩

/-- The defining property of `1/sqrt 2`: its square is `1/2`. -/
theorem invSqrt2_mul_self : invSqrt2 * invSqrt2 = half := by decide +kernel

/-- `sqrt 2` squared is `2`. -/
theorem sqrt2_mul_self : sqrt2 * sqrt2 = 2 := by decide +kernel

/-- `sqrt 2 * (1/sqrt 2) = 1`. -/
theorem sqrt2_mul_invSqrt2 : sqrt2 * invSqrt2 = 1 := by decide +kernel

/-- `(1/sqrt 2) * sqrt 2 = 1`. -/
theorem invSqrt2_mul_sqrt2 : invSqrt2 * sqrt2 = 1 := by decide +kernel

/-- The rational point `1/2` really is `(1/2, 0)`. -/
theorem half_components : half.re = 1 / 2 ∧ half.im = 0 := by decide +kernel

/-- The point `1/sqrt 2` really is `(0, 1/2)`. -/
theorem invSqrt2_components : invSqrt2.re = 0 ∧ invSqrt2.im = 1 / 2 := by
  decide +kernel

/-- A phase `(-1)^k`, as an element of `Q(sqrt 2)`. -/
def sign (k : Bool) : Q2 := if k then -1 else 1

theorem sign_mul_self (k : Bool) : sign k * sign k = 1 := by
  cases k <;> decide +kernel

theorem sign_mul_one (k : Bool) : sign k * 1 = sign k := by
  cases k <;> decide +kernel

theorem sign_mul_zero (k : Bool) : sign k * 0 = 0 := by
  cases k <;> decide +kernel

end Q2

/-! ## Two-bit indices

`QState 2` is `Fin (2^2) = Fin 4`.  The encoding below makes `0,1,2,3`
correspond to `00,01,10,11`, the first bit being the high bit. -/

/-- The state space of `n` qubits: amplitudes indexed by `Fin (2^n)`. -/
abbrev QState (n : Nat) : Type := Fin (2 ^ n) → Q2

/-- A two-qubit state. -/
abbrev State : Type := QState 2

/-- Encode a pair of bits as `0,1,2,3` (`00,01,10,11`). -/
def enc : Bool × Bool → Fin (2 ^ 2)
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

/-- The low bit of an index. -/
def b0 (x : Fin (2 ^ 2)) : Bool := decide (x.val % 2 = 1)

/-- The high bit of an index. -/
def b1 (x : Fin (2 ^ 2)) : Bool := decide (2 ≤ x.val)

/-- The two bits of an index, high bit first. -/
def bits (x : Fin (2 ^ 2)) : Bool × Bool := (b1 x, b0 x)

/-- Exhaustion of `Fin 4` by its four elements. -/
theorem fin4_cases {P : Fin (2 ^ 2) → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ x : Fin (2 ^ 2), P x := by
  intro x
  match x with
  | ⟨n, hn⟩ =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | Nat.succ (Nat.succ (Nat.succ (Nat.succ k))) => omega

/-- Decoding then encoding recovers the index. -/
theorem enc_bits (x : Fin (2 ^ 2)) : enc (b1 x, b0 x) = x := by
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel

/-- The two-bit dot product modulo 2, as a Boolean (the parity of `x . y`). -/
def dotFin (x y : Fin (2 ^ 2)) : Bool :=
  (b0 x && b0 y) != (b1 x && b1 y)

/-- `(-1)^(x . y)` for two-bit `x,y`. -/
def sign2 (x y : Fin (2 ^ 2)) : Q2 := Q2.sign (dotFin x y)

/-- The same dot product on explicit bit pairs. -/
def dotB (s x : Bool × Bool) : Bool := (s.1 && x.1) != (s.2 && x.2)

/-- On encoded indices the two dot products agree. -/
theorem dotFin_eq_dotB (x y : Fin (2 ^ 2)) :
    dotFin x y = dotB (bits x) (bits y) := by
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (revert y; refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel)

/-! ## States, Hadamard, `X` gates -/

/-- A basis state. -/
def basis (y : Fin (2 ^ 2)) : State := fun x => if x = y then 1 else 0

/-- The all-zero input `|00>`. -/
def init : State := basis 0

/-- `sum4 f = f 0 + f 1 + f 2 + f 3`. -/
def sum4 (f : Fin (2 ^ 2) → Q2) : Q2 := f 0 + f 1 + f 2 + f 3

/-- The two-qubit Hadamard, defined by the required closed formula
`(H psi) x = (1/2) sum_y (-1)^(x.y) psi y`. -/
def H2 (psi : State) : State := fun x =>
  Q2.half * sum4 (fun y => sign2 x y * psi y)

/-- The defining formula, stated as a theorem. -/
theorem hadamard2_formula (psi : State) (x : Fin (2 ^ 2)) :
    H2 psi x = Q2.half * sum4 (fun y => sign2 x y * psi y) := rfl

/-- The Hadamard is exactly `(1/2) sum_y (-1)^(x.y) psi y` in unfolded form. -/
theorem hadamard2_unfolded (psi : State) (x : Fin (2 ^ 2)) :
    H2 psi x =
      Q2.half *
        (sign2 x 0 * psi 0 + sign2 x 1 * psi 1 +
         sign2 x 2 * psi 2 + sign2 x 3 * psi 3) := rfl

/-- The one-qubit phase `(-1)^(a b)`. -/
def bsign (a b : Bool) : Q2 := if a && b then -1 else 1

/-- One entry of the one-qubit Hadamard matrix. -/
def h1 (a b : Bool) : Q2 := Q2.invSqrt2 * bsign a b

/-- Hadamard on the low qubit. -/
def Hq0 (psi : State) : State := fun x =>
  Q2.invSqrt2 *
    (bsign (b0 x) false * psi (enc (b1 x, false)) +
     bsign (b0 x) true * psi (enc (b1 x, true)))

/-- Hadamard on the high qubit. -/
def Hq1 (psi : State) : State := fun x =>
  Q2.invSqrt2 *
    (bsign (b1 x) false * psi (enc (false, b0 x)) +
     bsign (b1 x) true * psi (enc (true, b0 x)))

/-- The coefficient matrix of `H ⊗ H`: the product of the two one-qubit
Hadamard entries. -/
def tensorCoeff (x y : Fin (2 ^ 2)) : Q2 :=
  h1 (b1 x) (b1 y) * h1 (b0 x) (b0 y)

/-- The closed-form coefficient `(1/2)(-1)^(x.y)` is exactly the tensor
product of the one-qubit Hadamard coefficients.  This is the precise sense in
which the formula defining `H2` is `H^{⊗ 2}`. -/
theorem tensorCoeff_eq (x y : Fin (2 ^ 2)) :
    tensorCoeff x y = Q2.half * sign2 x y := by
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (revert y; refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel)

/-- Applying the two one-qubit Hadamards in sequence to a basis state agrees
with the closed-form two-qubit Hadamard. -/
theorem Hq0_Hq1_basis (y : Fin (2 ^ 2)) :
    Hq1 (Hq0 (basis y)) = H2 (basis y) := by
  funext x
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (revert y; refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel)

/-- The same agreement on the all-zero input. -/
theorem Hq0_Hq1_init : Hq1 (Hq0 init) = H2 init := by
  funext x
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel

/-- Flip the low bit of an index. -/
def flip0 (x : Fin (2 ^ 2)) : Fin (2 ^ 2) := enc (b1 x, !b0 x)

/-- Flip the high bit of an index. -/
def flip1 (x : Fin (2 ^ 2)) : Fin (2 ^ 2) := enc (!b1 x, b0 x)

/-- The `X` gate on the low qubit. -/
def X0 (psi : State) : State := fun x => psi (flip0 x)

/-- The `X` gate on the high qubit. -/
def X1 (psi : State) : State := fun x => psi (flip1 x)

theorem flip0_involutive (x : Fin (2 ^ 2)) : flip0 (flip0 x) = x := by
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel

theorem flip1_involutive (x : Fin (2 ^ 2)) : flip1 (flip1 x) = x := by
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel

theorem X0_involutive (psi : State) : X0 (X0 psi) = psi := by
  funext x
  simp [X0, flip0_involutive]

theorem X1_involutive (psi : State) : X1 (X1 psi) = psi := by
  funext x
  simp [X1, flip1_involutive]

theorem flip0_eq_iff (x y : Fin (2 ^ 2)) : flip0 x = y ↔ x = flip0 y := by
  constructor
  · intro h
    rw [← h, flip0_involutive]
  · intro h
    rw [h]
    exact flip0_involutive y

theorem flip1_eq_iff (x y : Fin (2 ^ 2)) : flip1 x = y ↔ x = flip1 y := by
  constructor
  · intro h
    rw [← h, flip1_involutive]
  · intro h
    rw [h]
    exact flip1_involutive y

/-- `X0` sends the basis state at `y` to the basis state at the flipped
index. -/
theorem X0_basis (y : Fin (2 ^ 2)) : X0 (basis y) = basis (flip0 y) := by
  funext x
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (revert y; refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel)

/-- `X1` sends the basis state at `y` to the basis state at the flipped
index. -/
theorem X1_basis (y : Fin (2 ^ 2)) : X1 (basis y) = basis (flip1 y) := by
  funext x
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (revert y; refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel)

/-! ## The phase oracle -/

/-- The phase oracle for secret `s`: `|x> |-> (-1)^(s.x) |x>`. -/
def oracle (s : Bool × Bool) (psi : State) : State := fun x =>
  Q2.sign (dotB s (bits x)) * psi x

/-- The oracle in unfolded form: it multiplies the amplitude at `x` by
`(-1)^(s.x)`. -/
theorem oracle_apply (s : Bool × Bool) (psi : State) (x : Fin (2 ^ 2)) :
    oracle s psi x = Q2.sign (dotB s (bits x)) * psi x := rfl

/-- On a basis state the oracle is a phase. -/
theorem oracle_basis (s : Bool × Bool) (y : Fin (2 ^ 2)) :
    oracle s (basis y) =
      fun x => if x = y then Q2.sign (dotB s (bits y)) else 0 := by
  funext x
  by_cases h : x = y
  · subst h
    simp [oracle, basis, Q2.sign_mul_one]
  · simp [oracle, basis, h, Q2.sign_mul_zero]


/-! ## The Bernstein--Vazirani circuit

The circuit has one oracle invocation:
`|00> -> H^{⊗2} -> O_s -> H^{⊗2} -> measure`. -/

/-- The state produced by the BV circuit on secret `s`. -/
def bvState (s : Bool × Bool) : State := H2 (oracle s (H2 init))

/-- After the first Hadamard the state is the uniform superposition, with
rational amplitudes `1/2` (all four signs are `+1` because `x . 00 = 0`). -/
theorem bv_initial_uniform (x : Fin (2 ^ 2)) : H2 init x = Q2.half := by
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel

/-- The amplitudes are `(±1/2, 0)` after the first Hadamard and the phase
oracle; in particular they have zero `sqrt 2` component. -/
theorem bv_after_oracle_amplitudes (s : Bool × Bool) (x : Fin (2 ^ 2)) :
    (oracle s (H2 init) x = Q2.half ∨ oracle s (H2 init) x = -Q2.half) ∧
    (oracle s (H2 init) x).im = 0 := by
  revert s x
  rintro ⟨a, b⟩
  cases a <;> cases b <;>
    (refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel)

/-- For every secret `s`, the final amplitude at `x` is `1` when `x = s` and
`0` otherwise: the algorithm is deterministic. -/
theorem bv_final (s : Bool × Bool) (x : Fin (2 ^ 2)) :
    bvState s x = if x = enc s then 1 else 0 := by
  revert s x
  rintro ⟨a, b⟩
  cases a <;> cases b <;>
    (refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel)

/-- The final state is exactly the basis state `|s>`. -/
theorem bv_final_basis (s : Bool × Bool) : bvState s = basis (enc s) := by
  funext x
  rw [bv_final s x]
  rfl

/-- In particular the amplitude of the secret is `1`. -/
theorem bv_final_amplitude (s : Bool × Bool) : bvState s (enc s) = 1 := by
  rw [bv_final s (enc s)]
  simp

/-- The final amplitude of the secret is the rational `(1, 0)`, with no
`sqrt 2` component. -/
theorem bv_final_components (s : Bool × Bool) :
    (bvState s (enc s)).re = 1 ∧ (bvState s (enc s)).im = 0 := by
  rw [bv_final_amplitude]
  decide +kernel

/-- The circuit uses exactly one oracle invocation: this is definitional in
the construction of `bvState`. -/
theorem bv_one_oracle (s : Bool × Bool) :
    bvState s = H2 (oracle s (H2 init)) := rfl

/-! ## Probability extraction -/

/-- The probability of the amplitude `a + b sqrt 2` when `a * b = 0` — true for every amplitude
in this circuit (proved below: the √2-part is zero throughout) — is `a^2 + 2 b^2`, a rational.  For a
general real amplitude the squared modulus also has the cross term `2ab√2`; and the field names
`re`/`im` are historical — the second coordinate is the √2 coefficient, not an imaginary part. -/
def prob (psi : State) (x : Fin (2 ^ 2)) : Rat :=
  (psi x).re * (psi x).re + 2 * ((psi x).im * (psi x).im)

/-- The probability of outcome `x` is `1` for the secret and `0` elsewhere. -/
theorem bv_prob_final (s : Bool × Bool) (x : Fin (2 ^ 2)) :
    prob (bvState s) x = if x = enc s then 1 else 0 := by
  unfold prob
  rw [bv_final s x]
  revert s x
  rintro ⟨a, b⟩
  cases a <;> cases b <;>
    (refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel)

/-- The correct outcome is obtained with probability `1`. -/
theorem bv_prob_outcome (s : Bool × Bool) :
    prob (bvState s) (enc s) = 1 := by
  rw [bv_prob_final s (enc s)]
  simp

/-- Every other outcome has probability `0`. -/
theorem bv_prob_other (s : Bool × Bool) {x : Fin (2 ^ 2)}
    (h : x ≠ enc s) : prob (bvState s) x = 0 := by
  rw [bv_prob_final s x]
  simp [h]

/-- The distribution is normalised. -/
theorem bv_total_prob (s : Bool × Bool) :
    prob (bvState s) 0 + prob (bvState s) 1 +
    prob (bvState s) 2 + prob (bvState s) 3 = 1 := by
  rw [bv_prob_final s 0, bv_prob_final s 1,
      bv_prob_final s 2, bv_prob_final s 3]
  revert s
  rintro ⟨a, b⟩
  cases a <;> cases b <;> decide +kernel

/-- Determinism: the measured outcome is `s` with probability one and every
other outcome with probability zero. -/
theorem bv_deterministic (s : Bool × Bool) :
    prob (bvState s) (enc s) = 1 ∧
      ∀ x : Fin (2 ^ 2), x ≠ enc s → prob (bvState s) x = 0 :=
  ⟨bv_prob_outcome s, fun _ h => bv_prob_other s h⟩

/-! ## The deterministic classical query model

A deterministic algorithm making at most `q` queries is a binary decision tree
of depth `q`.  A node labelled `x` asks for the bit `s . x`; the two branches
are the answers `0` and `1`.  A leaf outputs a guessed secret. -/

/-- A deterministic classical decision tree. -/
inductive Tree where
  | leaf (out : Bool × Bool)
  | node (q : Bool × Bool) (lo hi : Tree)

namespace Tree

/-- Evaluate the tree on secret `s`. -/
def eval : Tree → Bool × Bool → Bool × Bool
  | .leaf o, _ => o
  | .node q lo hi, s => if dotB s q then eval hi s else eval lo s

/-- Number of queries on the longest branch. -/
def depth : Tree → Nat
  | .leaf _ => 0
  | .node _ lo hi => 1 + Nat.max (depth lo) (depth hi)

/-- The tree computes the secret on every input. -/
def Correct (t : Tree) : Prop := ∀ s : Bool × Bool, eval t s = s

end Tree

/-- A secret different from `o`. -/
def other : Bool × Bool → Bool × Bool
  | (false, false) => (false, true)
  | (false, true) => (true, false)
  | (true, false) => (true, true)
  | (true, true) => (false, false)

theorem other_ne (o : Bool × Bool) : other o ≠ o := by
  rcases o with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- One query cannot identify the secret: for every query `q` and every
guess function `g`, some secret is guessed wrongly.  The proof is the
adversary argument: the two secrets in a fibre of `s |-> s . q` give the same
answer, hence the same guess. -/
theorem one_query_insufficient (q : Bool × Bool) (g : Bool → Bool × Bool) :
    ¬ ∀ s : Bool × Bool, g (dotB s q) = s := by
  intro h
  rcases q with ⟨q1, q2⟩
  cases q1 <;> cases q2
  · have h1 := h (false, false)
    have h2 := h (false, true)
    have hd : dotB (false, false) (false, false) =
        dotB (false, true) (false, false) := rfl
    rw [hd] at h1
    exact (by decide : (false, false) ≠ (false, true)) (h1.symm.trans h2)
  · have h1 := h (false, false)
    have h2 := h (true, false)
    have hd : dotB (false, false) (false, true) =
        dotB (true, false) (false, true) := rfl
    rw [hd] at h1
    exact (by decide : (false, false) ≠ (true, false)) (h1.symm.trans h2)
  · have h1 := h (false, false)
    have h2 := h (false, true)
    have hd : dotB (false, false) (true, false) =
        dotB (false, true) (true, false) := rfl
    rw [hd] at h1
    exact (by decide : (false, false) ≠ (false, true)) (h1.symm.trans h2)
  · have h1 := h (false, false)
    have h2 := h (true, true)
    have hd : dotB (false, false) (true, true) =
        dotB (true, true) (true, true) := rfl
    rw [hd] at h1
    exact (by decide : (false, false) ≠ (true, true)) (h1.symm.trans h2)

/-- No correct tree has depth at most one. -/
theorem no_correct_one_query (t : Tree) (hd : Tree.depth t ≤ 1) :
    ¬ Tree.Correct t := by
  intro hc
  cases t with
  | leaf o =>
      have hne : other o ≠ o := other_ne o
      have h := hc (other o)
      exact hne h.symm
  | node q lo hi =>
      have hmax : Nat.max (Tree.depth lo) (Tree.depth hi) ≤ 0 := by
        simp [Tree.depth] at hd
        omega
      have hlo : Tree.depth lo = 0 := by
        have := Nat.le_trans (Nat.le_max_left (Tree.depth lo) (Tree.depth hi)) hmax
        omega
      have hhi : Tree.depth hi = 0 := by
        have := Nat.le_trans (Nat.le_max_right (Tree.depth lo) (Tree.depth hi)) hmax
        omega
      cases lo with
      | leaf oL =>
          cases hi with
          | leaf oH =>
              let g : Bool → Bool × Bool := fun a => if a then oH else oL
              have hg : ∀ s : Bool × Bool, g (dotB s q) = s := by
                intro s
                have := hc s
                simpa [Tree.eval, g] using this
              exact one_query_insufficient q g hg
          | node _ _ _ => simp [Tree.depth] at hhi
      | node _ _ _ => simp [Tree.depth] at hlo

/-- An explicit depth-two strategy: query the high bit, then the low bit. -/
def bvTree : Tree :=
  .node (true, false)
    (.node (false, true) (.leaf (false, false)) (.leaf (false, true)))
    (.node (false, true) (.leaf (true, false)) (.leaf (true, true)))

theorem bvTree_correct : Tree.Correct bvTree := by
  intro s
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> decide +kernel

theorem bvTree_depth : Tree.depth bvTree = 2 := by decide +kernel

/-- Two classical queries suffice. -/
theorem classical_two_suffice :
    ∃ t : Tree, Tree.Correct t ∧ Tree.depth t = 2 :=
  ⟨bvTree, bvTree_correct, bvTree_depth⟩

/-- Two classical queries are necessary. -/
theorem classical_two_needed (t : Tree) (hc : Tree.Correct t) :
    2 ≤ Tree.depth t := by
  rcases Nat.lt_or_ge (Tree.depth t) 2 with hlt | hge
  · have hle : Tree.depth t ≤ 1 := by omega
    exact False.elim (no_correct_one_query t hle hc)
  · exact hge

/-- Exactly two classical queries are required. -/
theorem classical_exactly_two :
    (∃ t : Tree, Tree.Correct t ∧ Tree.depth t = 2) ∧
      ∀ t : Tree, Tree.Correct t → 2 ≤ Tree.depth t :=
  ⟨classical_two_suffice, classical_two_needed⟩

/-! ## The separation -/

/-- Bernstein--Vazirani for two bits: the quantum circuit uses one oracle
invocation and succeeds deterministically for all four secrets, while the
deterministic classical query model needs exactly two queries. -/
theorem bv_separation :
    (∀ s : Bool × Bool, bvState s = basis (enc s)) ∧
    (∀ s : Bool × Bool, prob (bvState s) (enc s) = 1) ∧
    (∃ t : Tree, Tree.Correct t ∧ Tree.depth t = 2) ∧
    (∀ t : Tree, Tree.Correct t → 2 ≤ Tree.depth t) :=
  ⟨bv_final_basis, bv_prob_outcome, classical_two_suffice, classical_two_needed⟩

end PVNP
