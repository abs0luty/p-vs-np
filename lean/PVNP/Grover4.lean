/-
Grover's search at `N = 4`, exactly, and the one-query quantum versus
four-query classical separation for the "zero or one marked item" promise.

This file is **standalone**: it imports nothing and uses only Lean core.  It is
a self-contained companion to `PVNP/Deutsch.lean` and
`PVNP/DeutschJozsa.lean`; the style (explicit state/gate definitions, exact
arithmetic, `fin4_cases` exhaustion, and `decide` on closed goals) follows those
files, but nothing is imported.  Because every amplitude in the `N = 4` Grover
iteration is rational, the field `Q2 = Q(sqrt 2)` of the Deutsch development is
not needed here: the amplitude field is `Rat` itself, which is exact.

Quantum part
------------
* `State4 = Fin 4 -> Rat`, the amplitude vector of a two-qubit state.
* `psi` is the uniform state with amplitude `1/2` at each of the four points.
* `phaseOracle t` is the phase oracle marking `t`: it negates the amplitude at
  `t` and fixes the other three.
* `diffuse` is the diffusion operator `D = 2|psi><psi| - I`, written as the
  standard inversion about the mean:
  `(D v) x = (2/4) * (v 0 + v 1 + v 2 + v 3) - v x = (1/2) * sum - v x`.
* `groverIteration t = diffuse (phaseOracle t psi)`: one Grover iteration.
* `diffuse_phase_psi_apply` and `grover_exact`: `D (O_t psi) = basis t` at every
  co-ordinate, hence as a state equality.  This is the exactness statement: at
  `N = 4` a single iteration rotates the uniform state all the way onto the
  marked basis vector.
* `grover_success`, `grover_orthogonal`: measuring the final state in the
  computational basis yields `t` with probability `1` and every other outcome
  with probability `0`.
* `OneOracleCall`, `grover_one_query`: `groverIteration` has exactly one
  syntactic occurrence of the phase oracle, so it is a genuine one-query
  quantum procedure (the Deutsch/DeutschJozsa predicate, adapted to `Fin 4`).

Classical part
--------------
* `markCount f` counts the marked points of a membership oracle
  `f : Fin 4 -> Bool`; `promised f` is `markCount f <= 1`, i.e. the promise
  "zero or exactly one marked item".
* `answer f : Option (Fin 4)` is `none` if nothing is marked and `some t` for
  the unique marked point (under the promise the search order is irrelevant).
* `DTree` is the deterministic adaptive decision-tree model.  Leaves carry an
  output in `Option (Fin 4)`; internal nodes query `f q` for a chosen point
  `q : Fin 4`.  `queries` counts all internal nodes (not just the depth), so a
  lower bound on `queries` bounds every root-to-leaf path as well.
* `fullTree` queries `0, 1, 2, 3` in order and outputs `answer`: four queries
  suffice (`fullTree_correct`, `fullTree_queries`).
* `classical_lower`: every correct tree has `4 <= queries`.  The adversary
  argument is implemented through the list `path t f` of points queried on the
  run against `f`: its length is at most `queries t`, and with at most three
  queried points one of the four points is unqueried.  The all-`false` oracle
  and the oracle marking that unqueried point agree on every queried point, so
  the tree follows the same path and returns the same output on both, though
  the two promised answers (`none` and `some u`) differ.

One-query classical lower bound (randomized)
--------------------------------------------
A deterministic algorithm making one query is a pair `(q, g)`: it queries the
point `q` and outputs `g b`, where `b = f q` is the membership answer.  On the
uniform prior over the five instances `none, some 0, some 1, some 2, some 3`
(each with probability `1/5`), `errTotal q g` counts the errors on the five
instances; the average error is `errTotal q g / 5`.
* `errTotal_ge_three`: every deterministic one-query algorithm errs on at least
  three of the five instances, so its average error is at least `3/5 > 1/2`.
  (Four of the five instances answer `false` to the single query `q`; one
  output value can match at most one of those four, so at least three errors
  come from them alone.)
* `errTotal_ge_half` restates this as `5 <= 2 * errTotal`, i.e. average error
  at least `1/2`.
* `bestRule` (query `0`, output `some 0` on a positive answer and `none`
  otherwise) attains `errTotal = 3`, i.e. average error exactly `3/5`; see
  `bestRule_error` and `one_query_optimum`.

Residual.  The passage from "every deterministic one-query algorithm has
uniform-prior error at least `3/5`" to "every randomized one-query algorithm
has uniform-prior error at least `1/2`" is the standard mixture argument: a
randomized algorithm with finite randomness is a distribution over pairs
`(q, g)`, and its expected error is the corresponding mixture of the
deterministic errors, each at least `3/5`.  No probability space is formalised
here, so this step is stated but not proved; the deterministic bound above is
the substantive content.

Separation
----------
`grover4_separation` bundles: one exact quantum query (`grover_one_query`,
`grover_exact`, `grover_success`), four classical queries necessary and
sufficient (`classical_lower`, `fullTree_correct`, `fullTree_queries`), and the
one-query classical lower bound `5 <= 2 * errTotal` on the uniform prior.

Everything is exact rational arithmetic.  There is no `sorry`, no `axiom`, no
`native_decide`; `decide` is used only on closed decidable goals, and every
computation is checked by the kernel.
-/

set_option linter.unusedSimpArgs false

namespace PVNP

namespace Grover4

/-! ## The state space and the exact Grover iteration -/

/-- `1/2`, written via `Rat.normalize` so that closed computations reduce. -/
def half : Rat := Rat.normalize 1 2

/-- A two-qubit state: an amplitude for each point of `Fin 4`. -/
abbrev State4 : Type := Fin 4 → Rat

/-- The uniform state: amplitude `1/2` at each of the four points. -/
def psi : State4 := fun _ => half

/-- The computational basis state at `t`. -/
def basis (t : Fin 4) : State4 := fun x => if x = t then 1 else 0

/-- `sum4 v = v 0 + v 1 + v 2 + v 3`. -/
def sum4 (v : State4) : Rat := v 0 + v 1 + v 2 + v 3

/-- Probability of measuring outcome `x` from the amplitude vector `v`. -/
def probAt (v : State4) (x : Fin 4) : Rat := v x * v x

/-- The phase oracle marking `t`: negate the amplitude at `t`, fix the rest. -/
def phaseOracle (t : Fin 4) (v : State4) : State4 :=
  fun x => if x = t then - v x else v x

/-- The diffusion operator `D = 2|psi><psi| - I`, i.e. inversion about the
mean: `(D v) x = (2/4) * (sum_y v y) - v x = (1/2) * sum4 v - v x`. -/
def diffuse (v : State4) : State4 := fun x => half * sum4 v - v x

/-- One Grover iteration: the phase oracle followed by diffusion. -/
def groverIteration (t : Fin 4) : State4 := diffuse (phaseOracle t psi)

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

/-- The uniform state has total amplitude `2`. -/
theorem sum4_psi : sum4 psi = 2 := by
  simp only [sum4, psi, half, Rat.add_def]
  decide

/-- Every basis state has total amplitude `1`. -/
theorem sum4_basis (t : Fin 4) : sum4 (basis t) = 1 := by
  revert t
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (simp only [sum4, basis] <;>
      simp only [Rat.add_def] <;> decide)

/-- **Exactness of one Grover iteration at `N = 4`, co-ordinate form.**
For every marked point `t` and every outcome `x`, one iteration
`D . O_t` applied to the uniform state has amplitude `1` at `t` and `0`
elsewhere. -/
theorem diffuse_phase_psi_apply (t x : Fin 4) :
    diffuse (phaseOracle t psi) x = basis t x := by
  revert x
  revert t
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (simp only [diffuse, phaseOracle, psi, basis, sum4, half,
      Rat.add_def, Rat.mul_def, Rat.sub_def] <;> decide)

/-- **Exactness of one Grover iteration at `N = 4`.**  `D (O_t psi) = basis t`
for every marked point `t`. -/
theorem grover_exact (t : Fin 4) : groverIteration t = basis t := by
  funext x
  exact diffuse_phase_psi_apply t x

/-- The final state is normalized. -/
theorem grover_normalized (t : Fin 4) : sum4 (groverIteration t) = 1 := by
  rw [grover_exact]
  exact sum4_basis t

/-- Measuring the final state in the computational basis yields the marked
point `t` with probability exactly `1`. -/
theorem grover_success (t : Fin 4) : probAt (groverIteration t) t = 1 := by
  rw [grover_exact]
  simp [probAt, basis]

/-- Every other outcome has probability exactly `0`. -/
theorem grover_orthogonal (t x : Fin 4) (hx : x ≠ t) :
    probAt (groverIteration t) x = 0 := by
  rw [grover_exact]
  simp [probAt, basis, hx]

/-! ## One oracle call -/

/-- A procedure with one syntactic oracle use: a fixed pre-oracle state, the
phase oracle, and an oracle-free post-processing. -/
def OneOracleCall (A : Fin 4 → State4) : Prop :=
  ∃ pre : State4, ∃ post : State4 → State4,
    ∀ t : Fin 4, A t = post (phaseOracle t pre)

/-- The Grover iteration is a genuine one-query quantum procedure: it is
`diffuse` applied to `phaseOracle t psi`, with a single occurrence of the
oracle. -/
theorem grover_one_query : OneOracleCall groverIteration :=
  ⟨psi, diffuse, fun _ => rfl⟩

/-! ## The classical query model

A deterministic algorithm with oracle access to the membership function
`f : Fin 4 -> Bool` is an adaptive decision tree.  Internal nodes query `f q`
for a chosen point `q`; leaves output an element of `Option (Fin 4)`
(`none` for "nothing marked", `some t` for "`t` is marked").  The promise is
`markCount f <= 1`. -/

/-- Number of marked points. -/
def markCount (f : Fin 4 → Bool) : Nat :=
  (if f 0 then 1 else 0) + (if f 1 then 1 else 0) +
    (if f 2 then 1 else 0) + (if f 3 then 1 else 0)

/-- The promise: zero or exactly one marked item. -/
def promised (f : Fin 4 → Bool) : Prop := markCount f ≤ 1

/-- The promised answer: `none` if nothing is marked, and the unique marked
point otherwise.  Under `promised`, the search order does not matter. -/
def answer (f : Fin 4 → Bool) : Option (Fin 4) :=
  if f 0 then some 0 else if f 1 then some 1 else
    if f 2 then some 2 else if f 3 then some 3 else none

/-- Deterministic adaptive decision trees with five possible leaf outputs. -/
inductive DTree where
  | leaf (out : Option (Fin 4))
  | node (q : Fin 4) (lo hi : DTree)

namespace DTree

/-- Run the tree on the oracle `f`. -/
def eval : DTree → (Fin 4 → Bool) → Option (Fin 4)
  | leaf o, _ => o
  | node q lo hi, f => if f q then eval hi f else eval lo f

/-- Number of internal nodes, i.e. the total number of oracle calls in the
whole tree. -/
def queries : DTree → Nat
  | leaf _ => 0
  | node _ lo hi => queries lo + queries hi + 1

/-- The points queried on the run against `f`, in order. -/
def path : DTree → (Fin 4 → Bool) → List (Fin 4)
  | leaf _, _ => []
  | node q lo hi, f => q :: (if f q then path hi f else path lo f)

/-- The path against `f` has at most `queries t` entries. -/
theorem path_length_le (t : DTree) (f : Fin 4 → Bool) :
    (path t f).length ≤ queries t := by
  induction t generalizing f with
  | leaf o => simp [path, queries]
  | node q lo hi ihl ihh =>
      cases hq : f q
      · simp only [path, queries, List.length_cons, hq, Bool.false_eq_true, ite_false]
        have := ihl f
        omega
      · simp only [path, queries, List.length_cons, hq, ite_true]
        have := ihh f
        omega

/-- **Dependence on the queried points.**  If `g` agrees with `f` on every
point queried on the run of `t` against `f`, then the two runs produce the same
output. -/
theorem eval_agree {t : DTree} {f g : Fin 4 → Bool}
    (h : ∀ x, x ∈ path t f → g x = f x) : eval t g = eval t f := by
  induction t generalizing f g with
  | leaf o => rfl
  | node q lo hi ihl ihh =>
      cases hfq : f q
      · have hpath : path (node q lo hi) f = q :: path lo f := by
          simp only [path, hfq, Bool.false_eq_true, ite_false]
        have hq : g q = f q := h q (by rw [hpath]; exact List.mem_cons_self)
        have hgq : g q = false := by rw [hq, hfq]
        have h' : ∀ x, x ∈ path lo f → g x = f x := by
          intro x hx
          exact h x (by rw [hpath]; exact List.mem_cons_of_mem q hx)
        simp only [eval, hgq, hfq, Bool.false_eq_true, ite_false]
        exact ihl h'
      · have hpath : path (node q lo hi) f = q :: path hi f := by
          simp only [path, hfq, ite_true]
        have hq : g q = f q := h q (by rw [hpath]; exact List.mem_cons_self)
        have hgq : g q = true := by rw [hq, hfq]
        have h' : ∀ x, x ∈ path hi f → g x = f x := by
          intro x hx
          exact h x (by rw [hpath]; exact List.mem_cons_of_mem q hx)
        simp only [eval, hgq, hfq, ite_true]
        exact ihh h'

end DTree

/-- The tree decides the promise: on every promised oracle it outputs
`answer f`. -/
def Correct (t : DTree) : Prop :=
  ∀ f : Fin 4 → Bool, promised f → DTree.eval t f = answer f

/-! ### Pigeonhole: a list of at most three points misses one of the four

The next two lemmas are the counting ingredient of the adversary argument. -/

/-- If every element of a `Nodup` target list lies in `l`, the target list is no
longer than `l`. -/
theorem subset_length {s l : List (Fin 4)}
    (hnd : s.Nodup) (hsub : ∀ x, x ∈ s → x ∈ l) : s.length ≤ l.length := by
  induction s generalizing l with
  | nil => simp
  | cons a s' ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hanot, hnd'⟩ := hnd
      have ha : a ∈ l := hsub a List.mem_cons_self
      have hsub' : ∀ x, x ∈ s' → x ∈ l.erase a := by
        intro x hx
        have hxl : x ∈ l := hsub x (List.mem_cons_of_mem a hx)
        have hxa : x ≠ a := by
          intro h
          subst h
          exact hanot hx
        exact (List.mem_erase_of_ne hxa).mpr hxl
      have hlen : s'.length ≤ (l.erase a).length := ih hnd' hsub'
      have hpos : 0 < l.length := List.length_pos_of_mem ha
      have herase : (l.erase a).length = l.length - 1 :=
        List.length_erase_of_mem (l := l) (a := a) ha
      rw [List.length_cons]
      omega

/-- A list of fewer than four points misses one of the four points. -/
theorem exists_not_mem {l : List (Fin 4)} (h : l.length < 4) : ∃ u, u ∉ l := by
  by_cases hex : ∃ u, u ∉ l
  · exact hex
  · exfalso
    have hall : ∀ u : Fin 4, u ∈ l := by
      intro u
      by_cases hu : u ∈ l
      · exact hu
      · exact absurd ⟨u, hu⟩ hex
    have hnd : ([0,1,2,3] : List (Fin 4)).Nodup := by decide
    have hsub : ∀ x : Fin 4, x ∈ ([0,1,2,3] : List (Fin 4)) → x ∈ l := by
      intro x _
      exact hall x
    have hle := subset_length hnd hsub
    simp at hle
    omega

/-! ### Four queries suffice -/

/-- Query `0, 1, 2, 3` in order and output the promised answer. -/
def fullTree : DTree :=
  .node 0
    (.node 1
      (.node 2
        (.node 3 (.leaf none) (.leaf (some 3)))
        (.leaf (some 2)))
      (.leaf (some 1)))
    (.leaf (some 0))

/-- The explicit tree computes `answer` on every oracle. -/
theorem eval_fullTree (f : Fin 4 → Bool) : DTree.eval fullTree f = answer f := by
  simp [DTree.eval, answer, fullTree]

/-- The explicit tree decides the promise. -/
theorem fullTree_correct : Correct fullTree := fun f _ => eval_fullTree f

/-- The explicit tree makes exactly four queries. -/
theorem fullTree_queries : DTree.queries fullTree = 4 := by decide

/-! ### Four queries are necessary -/

/-- The all-`false` oracle is promised. -/
theorem promised_const_false : promised (fun _ => false) := by
  simp [promised, markCount]

/-- The oracle marking exactly `u` is promised, with `markCount = 1`. -/
theorem markCount_marked (u : Fin 4) :
    markCount (fun x => decide (x = u)) = 1 := by
  revert u
  refine fin4_cases ?_ ?_ ?_ ?_ <;> decide

/-- The all-`false` oracle answers `none`. -/
theorem answer_const_false : answer (fun _ => false) = none := rfl

/-- The oracle marking exactly `u` answers `some u`. -/
theorem answer_marked (u : Fin 4) :
    answer (fun x => decide (x = u)) = some u := by
  revert u
  refine fin4_cases ?_ ?_ ?_ ?_ <;> decide

/-- **Classical lower bound.**  Every deterministic decision tree that decides
the "zero or one marked" promise makes at least four oracle queries.

Adversary: the all-`false` run queries at most `queries t <= 3` points, so some
`u` is unqueried.  The oracle marking `u` gives the same answers on the whole
run, hence the same leaf, but its promised answer is `some u` rather than
`none`. -/
theorem classical_lower (t : DTree) (hc : Correct t) : 4 ≤ DTree.queries t := by
  by_cases hq : 4 ≤ DTree.queries t
  · exact hq
  · exfalso
    have hle : DTree.queries t ≤ 3 := by omega
    have hlen := DTree.path_length_le t (fun _ => false)
    have hlt : (DTree.path t (fun _ => false)).length < 4 := by omega
    obtain ⟨u, hu⟩ := exists_not_mem hlt
    let g : Fin 4 → Bool := fun x => decide (x = u)
    have hmark : markCount g = 1 := by
      show markCount (fun x => decide (x = u)) = 1
      exact markCount_marked u
    have hpg : promised g := by
      show markCount g ≤ 1
      omega
    have hpf : promised (fun _ => false) := promised_const_false
    have hagree : ∀ x, x ∈ DTree.path t (fun _ => false) →
        g x = (fun _ => false) x := by
      intro x hx
      have hxu : x ≠ u := fun h => hu (h ▸ hx)
      simp [g, hxu]
    have heval : DTree.eval t g = DTree.eval t (fun _ => false) :=
      DTree.eval_agree hagree
    have h1 : DTree.eval t (fun _ => false) = answer (fun _ => false) := hc _ hpf
    have h2 : DTree.eval t g = answer g := hc g hpg
    rw [h2, answer_marked u] at heval
    rw [h1, answer_const_false] at heval
    exact absurd heval (by simp)

/-- **Classical query complexity is exactly four.**  Four queries suffice, and
every correct deterministic tree needs at least four. -/
theorem classical_exact_four :
    (∃ t : DTree, Correct t ∧ DTree.queries t = 4) ∧
      ∀ t : DTree, Correct t → 4 ≤ DTree.queries t :=
  ⟨⟨fullTree, fullTree_correct, fullTree_queries⟩, classical_lower⟩

/-! ## The one-query classical lower bound on the uniform prior

A deterministic one-query algorithm is a pair `(q, g)`: query the point `q`,
then output `g b` where `b = f q` is the answer bit.  The prior is uniform over
the five instances `none, some 0, some 1, some 2, some 3`, each with
probability `1/5`. -/

/-- The bit returned by querying `q` on instance `s`. -/
def bitAt (q : Fin 4) (s : Option (Fin 4)) : Bool := decide (s = some q)

/-- Error indicator of the algorithm `(q, g)` on instance `s`. -/
def errAt (q : Fin 4) (g : Bool → Option (Fin 4)) (s : Option (Fin 4)) : Nat :=
  if g (bitAt q s) == s then 0 else 1

/-- Error indicator of the same algorithm with its two answers `g false = v0`
and `g true = v1` exposed as plain values. -/
def errAtV (q : Fin 4) (v0 v1 : Option (Fin 4)) (s : Option (Fin 4)) : Nat :=
  if (if bitAt q s then v1 else v0) == s then 0 else 1

/-- Total number of errors on the five instances of the uniform prior. -/
def errTotal (q : Fin 4) (g : Bool → Option (Fin 4)) : Nat :=
  errAt q g none + errAt q g (some 0) + errAt q g (some 1) +
    errAt q g (some 2) + errAt q g (some 3)

/-- The same total with the two answers exposed. -/
def errTotalV (q : Fin 4) (v0 v1 : Option (Fin 4)) : Nat :=
  errAtV q v0 v1 none + errAtV q v0 v1 (some 0) + errAtV q v0 v1 (some 1) +
    errAtV q v0 v1 (some 2) + errAtV q v0 v1 (some 3)

/-- Exhaustion of `Option (Fin 4)` by its five values. -/
theorem option4_cases {P : Option (Fin 4) → Prop}
    (h0 : P none) (h1 : P (some 0)) (h2 : P (some 1)) (h3 : P (some 2))
    (h4 : P (some 3)) : ∀ v : Option (Fin 4), P v := by
  intro v
  match v with
  | none => exact h0
  | some x =>
      match x with
      | ⟨n, hn⟩ =>
        match n with
        | 0 => exact h1
        | 1 => exact h2
        | 2 => exact h3
        | 3 => exact h4
        | Nat.succ (Nat.succ (Nat.succ (Nat.succ k))) => omega

/-- The two-answer form of the error indicator agrees with the functional
form. -/
theorem errAtV_eq (q : Fin 4) (g : Bool → Option (Fin 4)) (s : Option (Fin 4)) :
    errAt q g s = errAtV q (g false) (g true) s := by
  simp only [errAt, errAtV]
  cases hb : bitAt q s <;>
    simp only [hb, Bool.false_eq_true, ite_false, ite_true]

/-- **Every deterministic one-query algorithm errs on at least three of the
five instances** (so its uniform-prior average error is at least `3/5`). -/
theorem errTotalV_ge_three (q : Fin 4) (v0 v1 : Option (Fin 4)) :
    3 ≤ errTotalV q v0 v1 := by
  revert q v0 v1
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    refine option4_cases ?_ ?_ ?_ ?_ ?_ <;>
    refine option4_cases ?_ ?_ ?_ ?_ ?_ <;>
    decide

/-- The functional form of the three-error lower bound. -/
theorem errTotal_ge_three (q : Fin 4) (g : Bool → Option (Fin 4)) :
    3 ≤ errTotal q g := by
  simp only [errTotal, errTotalV]
  rw [errAtV_eq, errAtV_eq, errAtV_eq, errAtV_eq, errAtV_eq]
  exact errTotalV_ge_three q (g false) (g true)

/-- **One-query classical lower bound, as a rational bound on the average.**
With average error `errTotal / 5` on the uniform prior, the inequality
`5 <= 2 * errTotal` says exactly that the average error is at least `1/2`. -/
theorem errTotal_ge_half (q : Fin 4) (g : Bool → Option (Fin 4)) :
    5 ≤ 2 * errTotal q g := by
  have := errTotal_ge_three q g
  omega

/-- The optimal one-query strategy: query `0`, answer `some 0` on a positive
answer and `none` otherwise. -/
def bestRule : Bool → Option (Fin 4) := fun b => if b then some 0 else none

/-- Its error count on the five instances is exactly three. -/
theorem bestRule_error : errTotal 0 bestRule = 3 := by
  simp only [errTotal, errAt, bitAt, bestRule]
  decide

/-- **Exact optimum for one classical query.**  Every one-query deterministic
algorithm errs on at least three of the five instances, and `bestRule` attains
three; the optimal uniform-prior error is therefore exactly `3/5`. -/
theorem one_query_optimum :
    (∀ (q : Fin 4) (g : Bool → Option (Fin 4)), 3 ≤ errTotal q g) ∧
      errTotal 0 bestRule = 3 :=
  ⟨errTotal_ge_three, bestRule_error⟩

/-! ## The separation -/

/-- **Grover at `N = 4`: one exact quantum query versus four classical
queries.**

For the "zero or exactly one marked item" promise on four points:
* one Grover iteration is exactly one oracle call (`grover_one_query`), sends
  the uniform state onto the marked basis state (`grover_exact`), and yields
  the marked point with probability `1` (`grover_success`);
* four classical queries suffice (`fullTree`) and are necessary
  (`classical_lower`);
* any deterministic one-query classical algorithm errs on at least three of the
  five uniform-prior instances (`errTotal_ge_half`), so its average error is at
  least `1/2`; the optimal one-query error is exactly `3/5`
  (`one_query_optimum`). -/
theorem grover4_separation :
    OneOracleCall groverIteration ∧
    (∀ t : Fin 4, groverIteration t = basis t) ∧
    (∀ t : Fin 4, probAt (groverIteration t) t = 1) ∧
    (∃ t : DTree, Correct t ∧ DTree.queries t = 4) ∧
    (∀ t : DTree, Correct t → 4 ≤ DTree.queries t) ∧
    (∀ (q : Fin 4) (g : Bool → Option (Fin 4)), 5 ≤ 2 * errTotal q g) :=
  ⟨grover_one_query, grover_exact, grover_success,
   ⟨fullTree, fullTree_correct, fullTree_queries⟩, classical_lower,
   errTotal_ge_half⟩

/-- The query gap: one quantum query is strictly fewer than four classical
queries. -/
theorem grover4_query_gap : (1 : Nat) < 4 := by decide

end Grover4

end PVNP
