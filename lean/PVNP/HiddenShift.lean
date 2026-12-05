/-
Hidden shift on `Z2^2` for the bent function `f(x) = x1 * x2`, exactly.

This file is **standalone**: it imports nothing and uses only Lean core.  It is
a self-contained companion to `PVNP/DeutschJozsa.lean` and follows its style
(the finite-state / `decide +kernel` proof discipline, and the helper
`fin4_cases` that exhausts `Fin 4`).

`Fin 4` encodes the two-bit string as `0 = 00`, `1 = 01`, `2 = 10`,
`3 = 11`, the high bit being the first coordinate.  We write
`f(x) = (-1)^{x1 x2}` for the bent function and, for a shift `s : Z2^2`,
`g_s(x) = f(x ⊕ s)` for its translate.

Amplitudes
----------
Every amplitude in the circuit below is a rational number: only the two-qubit
Hadamard `H^{⊗2}` (with the global factor `1/2`) and the `±1` phases
`g_s(x)`, `f(y)` occur, so no `sqrt 2` ever appears.  We therefore work
directly in `Rat` (`Amp := Rat`).  As a consequence the state is a *real*
amplitude vector and the probability of an outcome `x` is the square of its
amplitude, `probOut psi x = psi x * psi x`.

The algorithm (and a correction of the problem statement)
---------------------------------------------------------
For a bent `f` the standard hidden-shift algorithm is

  `|+>^{⊗2}  --O_s-->  |ψ_s>  --H-->  --×sign(f̂)-->  --H-->  |s>`

where `|+>^{⊗2} = Σ_x (1/2)|x>` is the **uniform** superposition,
`O_s : |x> ↦ g_s(x)|x>` is the phase oracle, and `f̂(y) = (1/4) Σ_x f(x)(-1)^{x·y}`
is the Walsh transform of `f`.  The key structural facts are:

* `O_s` sends the uniform state to `|ψ_s> = Σ_x (1/2) f(x ⊕ s) |x>`;
* the four states `|ψ_0>,…,|ψ_3>` are orthonormal, because every nonzero
  derivative of a bent function is balanced;
* the single unitary `U = H · (×sign f̂) · H` maps `|ψ_s> ↦ |s>` for every `s`.

A small but genuine correction.  The task text proposes preparing
`|ψ_f> = Σ_x f(x)|x>` and then querying `O_s`.  With the phase oracle that
variant is *not* correct: `O_s |ψ_f>(x) = (1/2) f(x) f(x ⊕ s)` is the
"derivative" state.  For this quadratic `f` its Hadamard transform is already
a single basis state `±|ℓ_s>` (where `ℓ_s(x) = x1 s2 ⊕ x2 s1` still encodes
`s`), but the mandated correction `× sign(f̂)` only multiplies it by a global
sign and the **second** `H` spreads it into the signed `±1/2` pattern
`(1/2)(±1, ±1, ±1, ±1)` — never into `|s>`.  (For `s = 0` the oracle multiplies
by `f` itself and the outcome is the uniform superposition.)  The state that
is to be shifted is the **uniform** superposition, and the oracle produces
`|ψ_s>`; we formalise that standard algorithm, whose exact final-state identity
`alg s = |s>` is proven below.  With the uniform preparation the correction is
exactly `sign(f̂)`, computed from `f` alone, and the outcome is deterministically
`|s>`.

Contents
--------
* `Amp`, `State = Fin 4 → Rat`, the bits, the dot product `sign2`, the bent
  function `fval`, the group addition `xor4` and its shifts `gshift`.
* `H2`, the phase oracle `oracle s`, and the prepared uniform state.
* `walsh f y`, the Walsh sum; `correctSign f y = sign (f̂(y))` and the
  diagonal correction map `correction f`.  `correctSign_fval` shows the
  correction of our `f` is `(1,1,1,-1)` and `walsh_fval_abs` shows every
  Walsh coefficient is `±2` (bentness), so `sign(f̂)` is well-defined.
* `alg s = H2 (correction fval (H2 (oracle s uniform)))` and
  `alg_correct : alg s = |s>` — the exact final-state identity.
* `alg_prob`, `alg_prob_zero`: the outcome is `s` with probability `1`.
* `alg_one_oracle`: exactly one oracle call.
* `Tree`, `Tree.eval`, `Tree.depth`, `Tree.Correct`: deterministic classical
  decision trees with oracle access to `g_s` and output in `Fin 4` (the shift).
* `exists_two_plus`, `exists_two_plus_two`, `two_shifts_agree`: the adversary
  combinatorics — any two queried points admit two *distinct* shifts agreeing
  (`+1`) there.
* `no_correct_shallow`, `classical_three_needed`: no decision tree of depth
  `≤ 2` decides the promise.
* `hsTree`, `hsTree_correct`, `hsTree_depth`, `classical_three_suffice`: an
  explicit depth-three tree.
* `hidden_shift_separation`: one quantum query versus exactly three classical.

No `sorry`, no `axiom`, no `native_decide`; every computation is checked by
the kernel.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false

namespace PVNP

namespace HiddenShift

/-! ## The amplitude field and the two-bit domain -/

/-- Rational amplitudes.  The circuit below never produces a non-rational
number, so `Q(sqrt 2)` degenerates to `Q` and we take `Amp = Rat`. -/
abbrev Amp := Rat

/-- A two-qubit state, indexed by `Fin 4`. -/
abbrev State := Fin 4 → Amp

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

/-- Every element of `Fin 4` has a distinct partner. -/
theorem exists_ne_fin4 (o : Fin 4) : ∃ s : Fin 4, s ≠ o := by
  by_cases h : o = 0
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨0, by intro he; exact h he.symm⟩

/-- The low bit (the second coordinate). -/
def bit0 (x : Fin 4) : Bool := decide (x.val % 2 = 1)

/-- The high bit (the first coordinate). -/
def bit1 (x : Fin 4) : Bool := decide (2 ≤ x.val)

/-- The parity of the two-bit dot product `x · y`. -/
def dot (x y : Fin 4) : Bool := (bit0 x && bit0 y) != (bit1 x && bit1 y)

/-- `(-1)^(x · y)` as a real sign. -/
def sign2 (x y : Fin 4) : Amp := if dot x y then -1 else 1

/-- The bent exponent `x1 * x2`: the high bit times the low bit. -/
def bentArg (x : Fin 4) : Bool := bit1 x && bit0 x

/-- The bent function `f(x) = (-1)^{x1 x2}`. -/
def fval : Fin 4 → Amp := fun x => if bentArg x then -1 else 1

/-- Addition in `Z2^2`, i.e. bitwise xor of the two-bit encodings. -/
def xor4 (a b : Fin 4) : Fin 4 :=
  ⟨a.val ^^^ b.val, by
    have h : a.val ^^^ b.val < 2 ^ 2 :=
      Nat.xor_lt_two_pow (by simpa using a.isLt) (by simpa using b.isLt)
    simpa using h⟩

/-- The shift of the bent function by `s`: `g_s(x) = f(x ⊕ s)`. -/
def gshift (s : Fin 4) : Fin 4 → Amp := fun x => fval (xor4 x s)

/-! ## Gates and states -/

/-- `sum4 g = g 0 + g 1 + g 2 + g 3`. -/
def sum4 (g : Fin 4 → Amp) : Amp := g 0 + g 1 + g 2 + g 3

/-- `H ⊗ H` on the two qubits, in closed form
`(H^{⊗2} psi) x = (1/2) sum_y (-1)^(x·y) psi y`. -/
def H2 (psi : State) : State := fun x =>
  (1 / 2) * sum4 (fun y => sign2 x y * psi y)

/-- The phase oracle `O_s : |x> ↦ g_s(x)|x>`. -/
def oracle (s : Fin 4) (psi : State) : State := fun x => gshift s x * psi x

/-- The uniform state `|+>^{⊗2} = Σ_x (1/2)|x>`. -/
def uniform : State := fun _ => 1 / 2

/-- `|ψ_s> = O_s |+>^{⊗2}`, the state whose shift we must read off. -/
def shiftedState (s : Fin 4) : State := oracle s uniform

/-- The computational basis state `|s>`. -/
def basisState (s : Fin 4) : State := fun x => if x = s then 1 else 0

/-- `O_s` applied to the uniform state leaves the amplitude `(1/2) f(x ⊕ s)`. -/
theorem shiftedState_amp (s x : Fin 4) :
    shiftedState s x = (1 / 2) * fval (xor4 x s) := by
  simp only [shiftedState, oracle, uniform, gshift]
  exact Rat.mul_comm _ _

/-! ## The Walsh transform and the correction `sign(f̂)` -/

/-- The Walsh sum `sum_x f(x) (-1)^(x·y)`.  For the bent `f` it equals
`4 * f̂(y)`. -/
def walsh (f : Fin 4 → Amp) (y : Fin 4) : Amp :=
  sum4 (fun x => f x * sign2 x y)

/-- The sign of the Walsh coefficient `f̂(y)`, a `±1` phase.  It is computed
from `f` alone.  For a bent function `f̂(y)` is never zero, so this is
well-defined; `walsh_fval_abs` records that fact for our `f`. -/
def correctSign (f : Fin 4 → Amp) (y : Fin 4) : Amp :=
  if walsh f y < 0 then -1 else 1

/-- The diagonal correction gate `psi y ↦ sign(f̂(y)) * psi y`. -/
def correction (f : Fin 4 → Amp) (psi : State) : State :=
  fun y => correctSign f y * psi y

/-- **Bentness.**  Every Walsh coefficient of `f(x) = x1 x2` is `±2`, so none
vanishes and `sign(f̂)` is well-defined from `f` alone. -/
theorem walsh_fval_abs (y : Fin 4) :
    walsh fval y = 2 ∨ walsh fval y = -2 := by
  revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp only [walsh, sum4, sign2, dot, bit0, bit1, fval, bentArg] <;>
    decide +kernel

/-- **The correction of our `f`.**  `sign(f̂)` is the sign pattern
`(1, 1, 1, -1)`; in particular it coincides with `f` itself (the bent
function `x1 x2` is self-dual, `f̂ = f/2`).  It depends only on `f`. -/
theorem correctSign_fval (y : Fin 4) : correctSign fval y = fval y := by
  revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp only [correctSign, walsh, sum4, sign2, dot, bit0, bit1, fval, bentArg] <;>
    decide +kernel

/-- The correction is a genuine `±1` phase (well-defined from `f`). -/
theorem correctSign_fval_spec (y : Fin 4) :
    correctSign fval y = 1 ∨ correctSign fval y = -1 := by
  rw [correctSign_fval]
  simp only [fval, bentArg, bit0, bit1]
  revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;> decide +kernel

/-! ## The algorithm and its exact final state -/

/-- The hidden-shift algorithm:
`|+>^{⊗2} -> O_s -> H^{⊗2} -> (× sign f̂) -> H^{⊗2}`. -/
def alg (s : Fin 4) : State :=
  H2 (correction fval (H2 (shiftedState s)))

/-- The algorithm makes exactly one oracle call. -/
def OneOracleCall (A : Fin 4 → State) : Prop :=
  ∃ pre : State, ∃ post : State → State,
    ∀ s : Fin 4, A s = post (oracle s pre)

theorem alg_one_oracle : OneOracleCall alg :=
  ⟨uniform, fun psi => H2 (correction fval (H2 psi)), fun _ => rfl⟩

/-- The exact amplitude of `alg s` at every basis state. -/
theorem alg_amp (s x : Fin 4) : alg s x = basisState s x := by
  revert s
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (revert x
     refine fin4_cases ?_ ?_ ?_ ?_ <;>
       (simp only [alg, shiftedState, oracle, H2, correction, basisState, uniform,
         gshift, fval, bentArg, bit0, bit1, dot, sign2, sum4, walsh, correctSign,
         xor4] <;>
        decide +kernel))

/-- **The final state is exactly `|s>`.**  After one oracle call the algorithm
produces the computational basis state `|s>` with amplitude `1` and every
other amplitude `0`. -/
theorem alg_correct (s : Fin 4) : alg s = basisState s :=
  funext (alg_amp s)

/-- Probability of outcome `x` from a real state `psi`. -/
def probOut (psi : State) (x : Fin 4) : Amp := psi x * psi x

/-- **Determinism.**  The outcome `s` has probability exactly `1`. -/
theorem alg_prob (s : Fin 4) : probOut (alg s) s = 1 := by
  rw [alg_correct]
  simp [probOut, basisState]

/-- Every other outcome has probability `0`. -/
theorem alg_prob_zero (s x : Fin 4) (hx : x ≠ s) : probOut (alg s) x = 0 := by
  rw [alg_correct]
  simp only [probOut, basisState]
  rw [if_neg hx]
  simp

/-- The full deterministic readout: `alg s = |s>` and the outcome `s` is read
with probability `1`. -/
theorem alg_deterministic (s : Fin 4) :
    alg s = basisState s ∧ probOut (alg s) s = 1 ∧
      ∀ x : Fin 4, x ≠ s → probOut (alg s) x = 0 :=
  ⟨alg_correct s, alg_prob s, fun x hx => alg_prob_zero s x hx⟩

/-! ## The deterministic classical query model

A deterministic classical algorithm with oracle access to `g_s` is an adaptive
decision tree.  Each internal node queries a point `q : Fin 4`; if the answer
is `-1` we descend to `hi`, otherwise to `lo`.  (Since every `g_s(x)` is
`±1`, "otherwise" means `+1`.)  Leaves output a shift in `Fin 4`. -/

inductive Tree where
  | leaf (out : Fin 4)
  | node (q : Fin 4) (lo hi : Tree)
  deriving Repr

namespace Tree

/-- Run the tree on the oracle `g`. -/
def eval : Tree → (Fin 4 → Amp) → Fin 4
  | leaf o, _ => o
  | node q lo hi, g => if g q = -1 then eval hi g else eval lo g

/-- Depth: the worst-case number of queries. -/
def depth : Tree → Nat
  | leaf _ => 0
  | node _ lo hi => 1 + Nat.max (depth lo) (depth hi)

/-- The tree decides the promise: on the oracle `g_s` it outputs `s`. -/
def Correct (t : Tree) : Prop := ∀ s : Fin 4, eval t (gshift s) = s

/-- Evaluation at a leaf. -/
theorem eval_leaf (o : Fin 4) (g : Fin 4 → Amp) : eval (leaf o) g = o := rfl

/-- On a `-1` answer the tree takes the `hi` branch. -/
theorem eval_node_neg (q : Fin 4) (lo hi : Tree) (g : Fin 4 → Amp)
    (h : g q = -1) : eval (node q lo hi) g = eval hi g := by
  simp only [eval]
  rw [if_pos h]

/-- On a `+1` answer the tree takes the `lo` branch. -/
theorem eval_node_pos (q : Fin 4) (lo hi : Tree) (g : Fin 4 → Amp)
    (h : g q = 1) : eval (node q lo hi) g = eval lo g := by
  simp only [eval]
  rw [if_neg (by rw [h]; decide)]

end Tree

/-! ### The adversary

For any point `q` exactly one shift (`q ⊕ 3`) makes `g_s(q) = -1`; the other
three make it `+1`.  Hence any two queried points are avoided by at least two
distinct shifts, which are indistinguishable along the all-`+1` branch. -/

/-- Every value of a shifted bent function is `±1`. -/
theorem gshift_spec (s x : Fin 4) : gshift s x = 1 ∨ gshift s x = -1 := by
  simp only [gshift, fval]
  by_cases h : bentArg (xor4 x s) = true <;> simp [h]

/-- **Any single point admits two distinct `+1` shifts.** -/
theorem exists_two_plus (q : Fin 4) :
    ∃ s s' : Fin 4, s ≠ s' ∧ gshift s q = 1 ∧ gshift s' q = 1 := by
  revert q
  decide +kernel

/-- **Any two points admit two distinct `+1` shifts.**  This is the adversary
combinatorics: at most two of the four shifts are excluded by the answers at
`q` and `r`, so at least two remain. -/
theorem exists_two_plus_two (q r : Fin 4) :
    ∃ s s' : Fin 4, s ≠ s' ∧
      gshift s q = 1 ∧ gshift s r = 1 ∧
      gshift s' q = 1 ∧ gshift s' r = 1 := by
  revert q r
  decide +kernel

/-- **Two shifts agree at any two points.**  Restated as the task asks: for any
two query points there are `s ≠ s'` with `g_s` and `g_s'` agreeing at both. -/
theorem two_shifts_agree (a b : Fin 4) :
    ∃ s s' : Fin 4, s ≠ s' ∧
      gshift s a = gshift s' a ∧ gshift s b = gshift s' b := by
  obtain ⟨s, s', hne, hsa, hsb, hs'a, hs'b⟩ := exists_two_plus_two a b
  exact ⟨s, s', hne, by rw [hsa, hs'a], by rw [hsb, hs'b]⟩

/-- **Classical lower bound: two queries never suffice.**  Every two distinct
shifts that answer `+1` at both queried points follow the same all-`+1` path
to the same leaf, so the tree cannot output both. -/
theorem no_correct_shallow (t : Tree) (hd : Tree.depth t ≤ 2) :
    ¬ Tree.Correct t := by
  intro hc
  cases t with
  | leaf o =>
      -- A leaf is wrong for any shift other than its output.
      obtain ⟨s, hs⟩ := exists_ne_fin4 o
      have h := hc s
      rw [Tree.eval_leaf] at h
      exact hs h.symm
  | node q lo hi =>
      have hd' : Nat.max (Tree.depth lo) (Tree.depth hi) ≤ 1 := by
        simp only [Tree.depth] at hd
        omega
      have hdlo : Tree.depth lo ≤ 1 :=
        Nat.le_trans (Nat.le_max_left _ _) hd'
      cases lo with
      | leaf o =>
          -- Both shifts reach the leaf `o` along the all-`+1` branch.
          obtain ⟨s, s', hne, hs, hs'⟩ := exists_two_plus q
          have e1 : Tree.eval (Tree.node q (Tree.leaf o) hi) (gshift s) = o := by
            rw [Tree.eval_node_pos _ _ _ _ hs, Tree.eval_leaf]
          have e2 : Tree.eval (Tree.node q (Tree.leaf o) hi) (gshift s') = o := by
            rw [Tree.eval_node_pos _ _ _ _ hs', Tree.eval_leaf]
          have c1 := hc s
          have c2 := hc s'
          rw [e1] at c1
          rw [e2] at c2
          exact hne (c1.symm.trans c2)
      | node r lo2 hi2 =>
          -- The second-level `lo` of a depth-`≤ 2` tree is a leaf.
          have hmax0 : Nat.max (Tree.depth lo2) (Tree.depth hi2) ≤ 0 := by
            simp only [Tree.depth] at hdlo
            omega
          have hdl2 : Tree.depth lo2 = 0 :=
            Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_max_left _ _) hmax0)
          cases lo2 with
          | leaf o =>
              -- Both shifts reach the leaf `o` along the all-`+1` path.
              obtain ⟨s, s', hne, hsq, hsr, hs'q, hs'r⟩ :=
                exists_two_plus_two q r
              have e1 : Tree.eval
                  (Tree.node q (Tree.node r (Tree.leaf o) hi2) hi) (gshift s) = o := by
                rw [Tree.eval_node_pos _ _ _ _ hsq,
                  Tree.eval_node_pos _ _ _ _ hsr, Tree.eval_leaf]
              have e2 : Tree.eval
                  (Tree.node q (Tree.node r (Tree.leaf o) hi2) hi) (gshift s') = o := by
                rw [Tree.eval_node_pos _ _ _ _ hs'q,
                  Tree.eval_node_pos _ _ _ _ hs'r, Tree.eval_leaf]
              have c1 := hc s
              have c2 := hc s'
              rw [e1] at c1
              rw [e2] at c2
              exact hne (c1.symm.trans c2)
          | node _ _ _ =>
              simp only [Tree.depth] at hdl2
              omega

/-- **Three classical queries are necessary.** -/
theorem classical_three_needed (t : Tree) (hc : Tree.Correct t) :
    3 ≤ Tree.depth t := by
  rcases Nat.lt_or_ge (Tree.depth t) 3 with hlt | hge
  · have hle : Tree.depth t ≤ 2 := by omega
    exact absurd hc (no_correct_shallow t hle)
  · exact hge

/-! ### A depth-three tree

Query `0`, `1`, `2` in turn: the first `q` answering `-1` certifies
`s = q ⊕ 3`; if all answer `+1` then `s = 0`.  Concretely `0 ⊕ 3 = 3`,
`1 ⊕ 3 = 2`, `2 ⊕ 3 = 1`. -/

/-- The explicit depth-three strategy. -/
def hsTree : Tree :=
  .node 0
    (.node 1
      (.node 2 (.leaf 0) (.leaf 1))
      (.leaf 2))
    (.leaf 3)

/-- **Three classical queries suffice.** -/
theorem hsTree_correct : Tree.Correct hsTree := by
  intro s
  revert s
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (simp only [Tree.eval, hsTree, gshift, fval, bentArg, bit0, bit1, xor4,
      sign2, dot] <;>
     decide +kernel)

/-- The explicit tree has depth `3`. -/
theorem hsTree_depth : Tree.depth hsTree = 3 := by
  decide +kernel

theorem classical_three_suffice :
    ∃ t : Tree, Tree.Correct t ∧ Tree.depth t = 3 :=
  ⟨hsTree, hsTree_correct, hsTree_depth⟩

/-- **Classical query complexity is exactly three.** -/
theorem classical_exactly_three :
    (∃ t : Tree, Tree.Correct t ∧ Tree.depth t = 3) ∧
      ∀ t : Tree, Tree.Correct t → 3 ≤ Tree.depth t :=
  ⟨classical_three_suffice, classical_three_needed⟩

/-! ## The separation -/

/-- **Hidden-shift separation on `Z2^2` for the bent function `x1 x2`.**

Quantum: the algorithm `alg` makes exactly one oracle call and, for every
shift `s`, produces the state `|s>` with probability `1`.

Classical: every deterministic decision tree that decides the promise uses at
least three queries, and three suffice.  So the gap is `1` versus `3`. -/
theorem hidden_shift_separation :
    OneOracleCall alg ∧
    (∀ s : Fin 4, alg s = basisState s) ∧
    (∀ s : Fin 4, probOut (alg s) s = 1 ∧
      ∀ x : Fin 4, x ≠ s → probOut (alg s) x = 0) ∧
    (∀ t : Tree, Tree.Correct t → 3 ≤ Tree.depth t) ∧
    (∃ t : Tree, Tree.Correct t ∧ Tree.depth t = 3) :=
  ⟨alg_one_oracle,
   alg_correct,
   fun s => ⟨alg_prob s, fun x hx => alg_prob_zero s x hx⟩,
   classical_three_needed,
   classical_three_suffice⟩

end HiddenShift

end PVNP
