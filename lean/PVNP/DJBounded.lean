/-
Deutsch–Jozsa at `n = 2`: the bounded-error (coin-flipping) classical picture,
exactly, and its comparison with the exact one-query quantum circuit.

This file builds on `PVNP/DeutschJozsa.lean` (it imports it and reuses the
classical decision-tree model `Tree`, `Tree.eval`, `Tree.depth`, and the
predicates `isConstant`, `isBalanced`, `promised`).  Everything here is exact:
errors are counted with `Nat`, and the randomized algorithms are finite families
of deterministic trees with integer weights (a common denominator is kept
explicit).  There is no `sorry`, no `axiom`, and no `native_decide`.

The instances
-------------
At `n = 2` a Boolean function `f : Fin 4 → Bool` is *constant* when all four
values agree (2 functions) and *balanced* when exactly two are `true`
(`C(4,2) = 6` functions).  The Deutsch–Jozsa promise is "constant or balanced",
giving `8` instances.  These are enumerated by `pf : Fin 8 → (Fin 4 → Bool)`.

The classical model
-------------------
A deterministic algorithm is a decision tree `Tree` querying `f q` at internal
nodes.  `errOn t f` is `1` or `0` depending on whether `t` outputs the wrong
class on the promised function `f`, and `errTotal t` sums the errors over the
`8` instances (the uniform prior).  A randomized algorithm is a finite list of
deterministic trees with `Nat` weights; `werr` is the weighted error numerator
and `totW` the sum of the weights, so the error on `f` is `werr ts f / totW ts`.

What is true at `n = 2` (and stated precisely)
----------------------------------------------
* `errTotal_ge_two`: *every* depth-`≤ 2` deterministic tree errs on at least `2`
  of the `8` instances, hence the uniform-prior error of any mixture is at least
  `2/8 = 1/4`.
* `rand_lower_2`: every randomized `≤ 2`-query algorithm has a promised function
  on which its error is at least `1/4`.  The guarantee is a *worst-case over the
  functions* guarantee (`∃ f`); it is equally a uniform-prior bound, because for
  these depth-`≤ 2` trees the two optimal values coincide (`alg14_exact` and
  `rand_lower_2`).
* `alg14_exact`: an explicit `4`-tree mixture (each weight `1`) whose error is
  *exactly* `1/4` on every promised function.  This is optimal, and it
  **refutes** the claim that two queries cannot beat error `1/3`
  (`alg14_beats_third`).
* `alg13_exact`: the textbook two-query strategy (query two uniform points;
  differing answers ⇒ balanced; equal answers ⇒ guess with bias `2/3` constant,
  `1/3` balanced), with error *exactly* `1/3` on every promised function.  It is
  valid but not optimal (`1/4 < 1/3`).
* `errP4_ge_two` and `rand_lower_1`: every randomized `≤ 1`-query algorithm has
  a promised function on which its error is at least `1/2`.  This is a
  *worst-case* statement; on the *uniform* prior a one-query (in fact
  zero-query) algorithm attains error `1/4` (`leafTrue_uniform`), so the
  uniform-prior version of the `1/2` bound is false.
* `alg1q_exact`: a matching `≤ 1`-query mixture (two trees, weights `1`,`1`)
  with error exactly `1/2` on every promised function.

Quantum comparison
------------------
`DeutschJozsa.circuit` makes one oracle call and decides the promise with error
`0`; `quantum_vs_classical` records that a single quantum query attains what two
classical queries need error `≥ 1/4` for, while exact classical decision still
needs three (`DeutschJozsa.classical_three_needed` and
`DeutschJozsa.classical_three_suffice`).
-/

import PVNP.DeutschJozsa

set_option linter.unusedSimpArgs false

open PVNP.DeutschJozsa

namespace PVNP

namespace DJBounded

/-! ## The eight promised instances -/

/-- The eight functions `Fin 4 → Bool` promised to be constant or balanced,
enumerated.  Order: `cF, 0011, 0101, 0110, 1001, 1010, 1100, cT`, reading the
four values at `0,1,2,3` as bits. -/
def pf (k : Fin 8) : Fin 4 → Bool :=
  match k.val with
  | 0 => fun _ => false
  | 1 => fun x => decide (x = 2 ∨ x = 3)
  | 2 => fun x => decide (x = 1 ∨ x = 3)
  | 3 => fun x => decide (x = 1 ∨ x = 2)
  | 4 => fun x => decide (x = 0 ∨ x = 3)
  | 5 => fun x => decide (x = 0 ∨ x = 2)
  | 6 => fun x => decide (x = 0 ∨ x = 1)
  | _ => fun _ => true

/-- The eight instances as a list. -/
def allpf : List (Fin 4 → Bool) :=
  [pf 0, pf 1, pf 2, pf 3, pf 4, pf 5, pf 6, pf 7]

/-- Exhaustion of `Fin 8` by its eight elements. -/
theorem fin8_cases {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ k, P k := by
  intro k
  match k with
  | ⟨n, hn⟩ =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | 7 => exact h7
    | Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ k))))))) =>
        omega

/-- Every enumerated instance satisfies the promise. -/
theorem pf_promised (k : Fin 8) : promised (pf k) :=
  fin8_cases (P := fun k => promised (pf k))
    (by unfold promised; decide +kernel) (by unfold promised; decide +kernel)
    (by unfold promised; decide +kernel) (by unfold promised; decide +kernel)
    (by unfold promised; decide +kernel) (by unfold promised; decide +kernel)
    (by unfold promised; decide +kernel) (by unfold promised; decide +kernel) k

/-- The constant instances are exactly indices `0` (`cF`) and `7` (`cT`). -/
theorem pf_isConstant (k : Fin 8) : isConstant (pf k) = true ↔ (k = 0 ∨ k = 7) :=
  fin8_cases (P := fun k => isConstant (pf k) = true ↔ (k = 0 ∨ k = 7))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k

/-- The balanced instances are exactly indices `1` through `6`. -/
theorem pf_isBalanced (k : Fin 8) :
    isBalanced (pf k) = true ↔ (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) :=
  fin8_cases (P := fun k => isBalanced (pf k) = true ↔
      (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k

/-- The eight enumerated instances consist of exactly two constant and six
balanced functions (so the promise has `8` members at `n = 2`). -/
theorem pf_count :
    (isConstant (pf 0)) = true ∧ (isConstant (pf 7)) = true ∧
      (isBalanced (pf 1)) = true ∧ (isBalanced (pf 2)) = true ∧
      (isBalanced (pf 3)) = true ∧ (isBalanced (pf 4)) = true ∧
      (isBalanced (pf 5)) = true ∧ (isBalanced (pf 6)) = true := by
  decide +kernel

/-! ## Error of a deterministic tree on the uniform prior -/

/-- Error indicator of the tree `t` on the (promised) instance `f`: `1` when
the tree's output `Tree.eval t f` disagrees with the correct class
`isBalanced f`. -/
def errOn (t : Tree) (f : Fin 4 → Bool) : Nat :=
  if Tree.eval t f = isBalanced f then 0 else 1

/-- Sum of `g` over the eight promised instances (the uniform prior). -/
def sum8 (g : (Fin 4 → Bool) → Nat) : Nat :=
  g (pf 0) + g (pf 1) + g (pf 2) + g (pf 3) +
    g (pf 4) + g (pf 5) + g (pf 6) + g (pf 7)

/-- Sum of `g` over the four functions `{cF, 0011, 1100, cT}` (the worst-case
prior for a single query). -/
def sum4p (g : (Fin 4 → Bool) → Nat) : Nat :=
  g (pf 0) + g (pf 1) + g (pf 6) + g (pf 7)

/-- Total number of errors of `t` over the eight promised instances, i.e. the
numerator of its uniform-prior error. -/
def errTotal (t : Tree) : Nat := sum8 (fun f => errOn t f)

/-- Number of errors of `t` over the four-function prior `{cF, 0011, 1100, cT}`. -/
def errP4 (t : Tree) : Nat := sum4p (fun f => errOn t f)

/-! ## Classifying shallow trees -/

/-- A tree of depth `0` is a leaf. -/
theorem depth_zero (t : Tree) (h : Tree.depth t = 0) : ∃ o, t = Tree.leaf o := by
  cases t with
  | leaf o => exact ⟨o, rfl⟩
  | node q l r =>
      simp only [Tree.depth] at h
      omega

/-- A tree of depth `≤ 1` is either a leaf, or a node whose two children are
leaves. -/
theorem depth_one (t : Tree) (h : Tree.depth t ≤ 1) :
    (∃ o, t = Tree.leaf o) ∨
      (∃ q a b, t = Tree.node q (Tree.leaf a) (Tree.leaf b)) := by
  cases t with
  | leaf o => exact Or.inl ⟨o, rfl⟩
  | node q l r =>
      have hm : Nat.max (Tree.depth l) (Tree.depth r) ≤ 0 := by
        simp only [Tree.depth] at h
        omega
      have hl : Tree.depth l = 0 := by
        have := Nat.le_trans (Nat.le_max_left (Tree.depth l) (Tree.depth r)) hm
        omega
      have hr : Tree.depth r = 0 := by
        have := Nat.le_trans (Nat.le_max_right (Tree.depth l) (Tree.depth r)) hm
        omega
      obtain ⟨a, ha⟩ := depth_zero l hl
      obtain ⟨b, hb⟩ := depth_zero r hr
      exact Or.inr ⟨q, a, b, by rw [ha, hb]⟩

/-! ## The depth-`≤ 2` lower bound: at least two errors

Every deterministic tree of depth at most `2` errs on at least two of the eight
promised instances.  The proof splits the tree by the answer at the root: the
instances answering `false` follow the left subtree, those answering `true` the
right subtree.  Each of the two groups `{f promised : f q = b}` contains three
balanced and one constant function; a depth-`≤ 1` subtree errs on at least one
member of any such group (checked exhaustively below through the two group
sums), so the whole tree errs at least twice. -/

/-- The four promised instances answering `b` at query point `q`, as an explicit
summand-indexed list is unavailable in core; instead we read the bound directly
from the global `errTotal`, splitting via the root query.  The technical heart
is the exhaustive check in the final `decide`. -/
theorem errTotal_ge_two (T : Tree) (h : Tree.depth T ≤ 2) : 2 ≤ errTotal T := by
  cases T with
  | leaf o =>
      cases o <;> decide +kernel
  | node q L R =>
      have hm : Nat.max (Tree.depth L) (Tree.depth R) ≤ 1 := by
        simp only [Tree.depth] at h
        omega
      have hL : Tree.depth L ≤ 1 :=
        Nat.le_trans (Nat.le_max_left (Tree.depth L) (Tree.depth R)) hm
      have hR : Tree.depth R ≤ 1 :=
        Nat.le_trans (Nat.le_max_right (Tree.depth L) (Tree.depth R)) hm
      rcases depth_one L hL with ⟨lo, rfl⟩ | ⟨qL, aL, bL, rfl⟩
      · rcases depth_one R hR with ⟨ro, rfl⟩ | ⟨qR, aR, bR, rfl⟩
        · revert q
          refine fin4_cases ?_ ?_ ?_ ?_ <;>
            (cases lo <;> cases ro <;> decide +kernel)
        · revert q
          refine fin4_cases ?_ ?_ ?_ ?_ <;>
            (revert qR
             refine fin4_cases ?_ ?_ ?_ ?_ <;>
               (cases lo <;> cases aR <;> cases bR <;> decide +kernel))
      · rcases depth_one R hR with ⟨ro, rfl⟩ | ⟨qR, aR, bR, rfl⟩
        · revert q
          refine fin4_cases ?_ ?_ ?_ ?_ <;>
            (revert qL
             refine fin4_cases ?_ ?_ ?_ ?_ <;>
               (cases aL <;> cases bL <;> cases ro <;> decide +kernel))
        · revert q
          refine fin4_cases ?_ ?_ ?_ ?_ <;>
            (revert qL
             refine fin4_cases ?_ ?_ ?_ ?_ <;>
               (revert qR
                refine fin4_cases ?_ ?_ ?_ ?_ <;>
                  (cases aL <;> cases bL <;> cases aR <;> cases bR <;> decide +kernel)))

/-! ## Sum algebra for the mixture bounds -/

theorem sum8_zero : sum8 (fun _ => 0) = 0 := by decide +kernel

theorem sum4_zero : sum4p (fun _ => 0) = 0 := by decide +kernel

theorem sum8_add (a b : (Fin 4 → Bool) → Nat) :
    sum8 (fun f => a f + b f) = sum8 a + sum8 b := by
  simp only [sum8]
  omega

theorem sum4_add (a b : (Fin 4 → Bool) → Nat) :
    sum4p (fun f => a f + b f) = sum4p a + sum4p b := by
  simp only [sum4p]
  omega

theorem sum8_mul (c : Nat) (a : (Fin 4 → Bool) → Nat) :
    sum8 (fun f => c * a f) = c * sum8 a := by
  simp only [sum8, Nat.mul_add]

theorem sum4_mul (c : Nat) (a : (Fin 4 → Bool) → Nat) :
    sum4p (fun f => c * a f) = c * sum4p a := by
  simp only [sum4p, Nat.mul_add]

/-! ## Randomized algorithms as weighted finite families -/

/-- Weighted error numerator of a finite randomized algorithm on the instance
`f`: the sum of `weight · (error bit)` over the support.  The error itself is
`werr ts f / totW ts`. -/
def werr : List (Tree × Nat) → (Fin 4 → Bool) → Nat
  | [], _ => 0
  | (t, w) :: rest, f => w * errOn t f + werr rest f

/-- Total weight of a finite randomized algorithm. -/
def totW : List (Tree × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + totW rest

/-- Weighted sum of `errTotal` over the support; the numerator of the
uniform-prior error summed over the eight instances. -/
def wsum8 : List (Tree × Nat) → Nat
  | [] => 0
  | (t, w) :: rest => w * errTotal t + wsum8 rest

/-- Weighted sum of `errP4`; the numerator of the four-function prior error
summed over its four instances. -/
def wsum4 : List (Tree × Nat) → Nat
  | [] => 0
  | (t, w) :: rest => w * errP4 t + wsum4 rest

/-- Exchanging the order of summation: the total error over the eight
instances equals the weighted sum of per-tree error counts. -/
theorem sum8_werr (ts : List (Tree × Nat)) :
    sum8 (fun f => werr ts f) = wsum8 ts := by
  induction ts with
  | nil => simp [werr, wsum8, sum8_zero]
  | cons tp rest ih =>
      obtain ⟨t, w⟩ := tp
      simp only [werr, wsum8]
      rw [sum8_add, sum8_mul, ih]
      rfl

/-- The same exchange for the four-function prior. -/
theorem sum4_werr (ts : List (Tree × Nat)) :
    sum4p (fun f => werr ts f) = wsum4 ts := by
  induction ts with
  | nil => simp [werr, wsum4, sum4_zero]
  | cons tp rest ih =>
      obtain ⟨t, w⟩ := tp
      simp only [werr, wsum4]
      rw [sum4_add, sum4_mul, ih]
      rfl

/-- If every tree errs at least twice on the uniform prior, any weighting of
them has total prior error at least `2 · (total weight)`. -/
theorem wsum8_ge (ts : List (Tree × Nat))
    (h : ∀ tp ∈ ts, 2 ≤ errTotal tp.1) : 2 * totW ts ≤ wsum8 ts := by
  induction ts with
  | nil => simp [wsum8, totW]
  | cons tp rest ih =>
      obtain ⟨t, w⟩ := tp
      have hmem : 2 ≤ errTotal t := h (t, w) (by simp)
      have hrest : ∀ tp ∈ rest, 2 ≤ errTotal tp.1 := fun tp hp => h tp (by simp [hp])
      have ih' := ih hrest
      have h2w : 2 * w ≤ w * errTotal t := by
        rw [Nat.mul_comm 2 w]
        exact Nat.mul_le_mul_left w hmem
      simp only [wsum8, totW]
      rw [Nat.mul_add]
      exact Nat.add_le_add h2w ih'

/-- The same for the four-function prior. -/
theorem wsum4_ge (ts : List (Tree × Nat))
    (h : ∀ tp ∈ ts, 2 ≤ errP4 tp.1) : 2 * totW ts ≤ wsum4 ts := by
  induction ts with
  | nil => simp [wsum4, totW]
  | cons tp rest ih =>
      obtain ⟨t, w⟩ := tp
      have hmem : 2 ≤ errP4 t := h (t, w) (by simp)
      have hrest : ∀ tp ∈ rest, 2 ≤ errP4 tp.1 := fun tp hp => h tp (by simp [hp])
      have ih' := ih hrest
      have h2w : 2 * w ≤ w * errP4 t := by
        rw [Nat.mul_comm 2 w]
        exact Nat.mul_le_mul_left w hmem
      simp only [wsum4, totW]
      rw [Nat.mul_add]
      exact Nat.add_le_add h2w ih'

/-! ## Pigeonhole over the eight (resp. four) instances

If the total over the eight instances is at least `2D`, some instance carries
at least `D/4`; if the total over the four-function prior is at least `2D`, some
member carries at least `D/2`. -/

theorem pigeon8 (g : (Fin 4 → Bool) → Nat) (D : Nat) (_hD : 0 < D)
    (h : 2 * D ≤ sum8 g) : ∃ i : Fin 8, D ≤ 4 * g (pf i) := by
  by_cases hbig : D ≤ 4 * g (pf 0) ∨ D ≤ 4 * g (pf 1) ∨
      D ≤ 4 * g (pf 2) ∨ D ≤ 4 * g (pf 3) ∨ D ≤ 4 * g (pf 4) ∨
      D ≤ 4 * g (pf 5) ∨ D ≤ 4 * g (pf 6) ∨ D ≤ 4 * g (pf 7)
  · rcases hbig with h | h | h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
    · exact ⟨7, h⟩
  · have hcontra : False := by
      simp only [sum8] at h
      have h0 : ¬ D ≤ 4 * g (pf 0) := fun h' => hbig (Or.inl h')
      have h1 : ¬ D ≤ 4 * g (pf 1) := fun h' => hbig (Or.inr (Or.inl h'))
      have h2 : ¬ D ≤ 4 * g (pf 2) := fun h' => hbig (Or.inr (Or.inr (Or.inl h')))
      have h3 : ¬ D ≤ 4 * g (pf 3) :=
        fun h' => hbig (Or.inr (Or.inr (Or.inr (Or.inl h'))))
      have h4 : ¬ D ≤ 4 * g (pf 4) :=
        fun h' => hbig (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
      have h5 : ¬ D ≤ 4 * g (pf 5) :=
        fun h' => hbig (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
      have h6 : ¬ D ≤ 4 * g (pf 6) :=
        fun h' => hbig (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))
      have h7 : ¬ D ≤ 4 * g (pf 7) :=
        fun h' => hbig (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))))
      omega
    exact hcontra.elim

theorem pigeon4 (g : (Fin 4 → Bool) → Nat) (D : Nat) (_hD : 0 < D)
    (h : 2 * D ≤ sum4p g) :
    D ≤ 2 * g (pf 0) ∨ D ≤ 2 * g (pf 1) ∨
      D ≤ 2 * g (pf 6) ∨ D ≤ 2 * g (pf 7) := by
  by_cases hbig : D ≤ 2 * g (pf 0) ∨ D ≤ 2 * g (pf 1) ∨
      D ≤ 2 * g (pf 6) ∨ D ≤ 2 * g (pf 7)
  · exact hbig
  · have hcontra : False := by
      simp only [sum4p] at h
      have h0 : ¬ D ≤ 2 * g (pf 0) := fun h' => hbig (Or.inl h')
      have h1 : ¬ D ≤ 2 * g (pf 1) := fun h' => hbig (Or.inr (Or.inl h'))
      have h6 : ¬ D ≤ 2 * g (pf 6) := fun h' => hbig (Or.inr (Or.inr (Or.inl h')))
      have h7 : ¬ D ≤ 2 * g (pf 7) := fun h' => hbig (Or.inr (Or.inr (Or.inr h')))
      omega
    exact hcontra.elim

/-! ## The two-query lower bound (exact: `1/4`)

Every randomized algorithm using at most two queries has some promised function
on which its error is at least `1/4`.  This is the corrected, tight bound: it
replaces the (false) `1/3` lower bound, and `alg14` meets it. -/

theorem rand_lower_2 (ts : List (Tree × Nat)) (hD : 0 < totW ts)
    (hd : ∀ tp ∈ ts, Tree.depth tp.1 ≤ 2) :
    ∃ i : Fin 8, totW ts ≤ 4 * werr ts (pf i) := by
  have hbound : ∀ tp ∈ ts, 2 ≤ errTotal tp.1 := fun tp hp => errTotal_ge_two tp.1 (hd tp hp)
  have hge : 2 * totW ts ≤ wsum8 ts := wsum8_ge ts hbound
  have hswap : sum8 (fun f => werr ts f) = wsum8 ts := sum8_werr ts
  have h2 : 2 * totW ts ≤ sum8 (fun f => werr ts f) := by rw [hswap]; exact hge
  exact pigeon8 (fun f => werr ts f) (totW ts) hD h2

/-! ## The one-query lower bound (worst case: `1/2`)

Every randomized algorithm using at most one query has some promised function on
which its error is at least `1/2` (worst case over `f`).  The prior is uniform on
`{cF, 0011, 1100, cT}`; any depth-`≤ 1` tree errs on at least two of these. -/

theorem errP4_ge_two (t : Tree) (h : Tree.depth t ≤ 1) : 2 ≤ errP4 t := by
  rcases depth_one t h with ⟨o, rfl⟩ | ⟨q, a, b, rfl⟩
  · cases o <;> decide +kernel
  · revert q
    refine fin4_cases ?_ ?_ ?_ ?_ <;> (cases a <;> cases b <;> decide +kernel)

theorem rand_lower_1 (ts : List (Tree × Nat)) (hD : 0 < totW ts)
    (hd : ∀ tp ∈ ts, Tree.depth tp.1 ≤ 1) :
    totW ts ≤ 2 * werr ts (pf 0) ∨ totW ts ≤ 2 * werr ts (pf 1) ∨
      totW ts ≤ 2 * werr ts (pf 6) ∨ totW ts ≤ 2 * werr ts (pf 7) := by
  have hbound : ∀ tp ∈ ts, 2 ≤ errP4 tp.1 := fun tp hp => errP4_ge_two tp.1 (hd tp hp)
  have hge : 2 * totW ts ≤ wsum4 ts := wsum4_ge ts hbound
  have hswap : sum4p (fun f => werr ts f) = wsum4 ts := sum4_werr ts
  have h2 : 2 * totW ts ≤ sum4p (fun f => werr ts f) := by rw [hswap]; exact hge
  exact pigeon4 (fun f => werr ts f) (totW ts) hD h2

/-! ## The optimal two-query algorithm: error exactly `1/4`

Four deterministic trees, each with weight `1`.  Their error sets partition the
eight instances, so every instance is erred on by exactly one tree and the error
is exactly `1/4`.  This refutes the claim that two queries cannot beat `1/3`. -/

/-- First optimal tree: errs on `1010` and `cT`. -/
def t1 : Tree :=
  Tree.node 1 (Tree.node 3 (Tree.leaf false) (Tree.leaf true)) (Tree.leaf true)

/-- Second optimal tree: errs on `1001` and `1100`. -/
def t2 : Tree :=
  Tree.node 1 (Tree.node 2 (Tree.leaf false) (Tree.leaf true))
    (Tree.node 0 (Tree.leaf true) (Tree.leaf false))

/-- Third optimal tree: errs on `0101` and `0110`. -/
def t3 : Tree :=
  Tree.node 2 (Tree.node 0 (Tree.leaf false) (Tree.leaf true))
    (Tree.node 1 (Tree.leaf true) (Tree.leaf false))

/-- Fourth optimal tree: errs on `cF` and `0011`. -/
def t4 : Tree :=
  Tree.node 2 (Tree.leaf true) (Tree.node 3 (Tree.leaf true) (Tree.leaf false))

/-- The optimal two-query randomized algorithm. -/
def alg14 : List (Tree × Nat) := [(t1, 1), (t2, 1), (t3, 1), (t4, 1)]

theorem alg14_totW : totW alg14 = 4 := by decide +kernel

/-- Error numerator is exactly `1` on every promised instance: the error is
`1/4`. -/
theorem alg14_werr (i : Fin 8) : werr alg14 (pf i) = 1 :=
  fin8_cases (P := fun i => werr alg14 (pf i) = 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) i

/-- **Exact error of the optimal two-query algorithm:** `werr / totW = 1/4` on
every promised instance. -/
theorem alg14_exact (i : Fin 8) : 4 * werr alg14 (pf i) = totW alg14 := by
  rw [alg14_werr i, alg14_totW]

/-- The optimal algorithm is a legitimate two-query algorithm. -/
theorem alg14_depth : ∀ tp ∈ alg14, Tree.depth tp.1 ≤ 2 := by
  intro tp hmem
  simp only [alg14, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-! ## The textbook two-query algorithm: error exactly `1/3`

Querying two independent uniform points and answering "balanced" on differing
answers, and (on equal answers) "constant" with probability `2/3` and "balanced"
with probability `1/3`, has error exactly `1/3` on every promised instance.
This is the strategy named in the problem statement; it is valid but *not*
optimal (`1/4 < 1/3`, `alg14_exact`). -/

/-- The deterministic tree for a fixed pair `(p,q)` of queried points and a fixed
choice `eqGuess` on the "equal answers" branch: query `p`, then `q`; output
`true` (balanced) when the two answers differ, else `eqGuess`. -/
def coinTree (p q : Fin 4) (eqGuess : Bool) : Tree :=
  Tree.node p
    (Tree.node q (Tree.leaf eqGuess) (Tree.leaf true))
    (Tree.node q (Tree.leaf true) (Tree.leaf eqGuess))

/-- The sixteen ordered pairs of query points. -/
def pqPairs : List (Fin 4 × Fin 4) :=
  [0, 1, 2, 3].flatMap (fun p => [0, 1, 2, 3].map (fun q => (p, q)))

/-- The `1/3` algorithm: for each ordered pair, the "constant" coin (`2/3`) and
the "balanced" coin (`1/3`), using integer weights `2` and `1` over the common
denominator `48`. -/
def alg13 : List (Tree × Nat) :=
  pqPairs.flatMap
    (fun pq => [(coinTree pq.1 pq.2 false, 2), (coinTree pq.1 pq.2 true, 1)])

theorem alg13_totW : totW alg13 = 48 := by decide +kernel

/-- Error numerator on every promised instance is `16`, i.e. error `16/48 = 1/3`. -/
theorem alg13_werr (i : Fin 8) : werr alg13 (pf i) = 16 :=
  fin8_cases (P := fun i => werr alg13 (pf i) = 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) i

/-- **Exact error of the textbook two-query algorithm:** `3 · werr = totW`, i.e.
error exactly `1/3` on every promised instance. -/
theorem alg13_exact (i : Fin 8) : 3 * werr alg13 (pf i) = totW alg13 := by
  rw [alg13_werr i, alg13_totW]

/-- A bound on the depth of every coin tree. -/
theorem coinTree_depth (p q : Fin 4) (b : Bool) : Tree.depth (coinTree p q b) ≤ 2 := by
  simp only [coinTree, Tree.depth]
  decide

/-- The `1/3` algorithm is a legitimate two-query algorithm. -/
theorem alg13_depth : ∀ tp ∈ alg13, Tree.depth tp.1 ≤ 2 := by
  intro tp hmem
  simp only [alg13, List.mem_flatMap] at hmem
  obtain ⟨pq, -, htp⟩ := hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at htp
  rcases htp with rfl | rfl
  · exact coinTree_depth pq.1 pq.2 false
  · exact coinTree_depth pq.1 pq.2 true

/-! ## A matching one-query algorithm: error exactly `1/2`

Two complementary deterministic trees, each weight `1`: on any instance exactly
one of them errs, so the mixture errs with probability exactly `1/2`. -/

def alg1q : List (Tree × Nat) :=
  [(Tree.node 1 (Tree.leaf false) (Tree.leaf true), 1),
   (Tree.node 1 (Tree.leaf true) (Tree.leaf false), 1)]

theorem alg1q_totW : totW alg1q = 2 := by decide +kernel

theorem alg1q_werr (i : Fin 8) : werr alg1q (pf i) = 1 :=
  fin8_cases (P := fun i => werr alg1q (pf i) = 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) i

/-- **Exact error of the matching one-query algorithm:** `2 · werr = totW`, i.e.
error exactly `1/2` on every promised instance. -/
theorem alg1q_exact (i : Fin 8) : 2 * werr alg1q (pf i) = totW alg1q := by
  rw [alg1q_werr i, alg1q_totW]

theorem alg1q_depth : ∀ tp ∈ alg1q, Tree.depth tp.1 ≤ 1 := by
  intro tp hmem
  simp only [alg1q, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · decide +kernel
  · decide +kernel

/-! ## The uniform-prior one-query bound is only `1/4`

A zero-query (hence one-query) algorithm that always answers "balanced" errs
exactly on the two constant instances, so its uniform-prior error is `2/8 = 1/4`.
Thus the uniform-prior form of the `1/2` bound is false; only the worst-case
form (`rand_lower_1`) holds. -/

theorem leafTrue_uniform : errTotal (Tree.leaf true) = 2 := by decide +kernel

theorem leafTrue_depth : Tree.depth (Tree.leaf true) ≤ 1 := by decide

/-! ## Refuting the stated `1/3` lower bound

The claim "some function has error `≥ 1/3` for every two-query randomized
algorithm" is false: `alg14` has error exactly `1/4`, which is strictly below
`1/3`, on every promised instance. -/

theorem alg14_beats_third (i : Fin 8) : 3 * werr alg14 (pf i) < totW alg14 := by
  rw [alg14_werr i, alg14_totW]
  decide

/-- Two queries strictly beat error `1/3` on every promised instance: the
optimal `1/4` algorithm has `3 · werr = 3 < 4 = totW`. -/
theorem two_query_beats_third :
    (∀ i : Fin 8, 3 * werr alg14 (pf i) < totW alg14) ∧ totW alg14 = 4 :=
  ⟨alg14_beats_third, alg14_totW⟩

/-! ## Quantum comparison

The `DeutschJozsa.circuit` makes exactly one oracle call and decides the promise
with error `0`: outcome `00` has probability `1` exactly on the constant
instances.  We restate that here (reusing `DeutschJozsa`) and bundle it with the
classical bounded-error results. -/

/-- One quantum query decides the promise with error `0`. -/
theorem quantum_zero_error :
    OneOracleCall3 circuit ∧
      (∀ f : Fin 4 → Bool, isConstant f = true → probInput (circuit f) 0 = 1) ∧
      (∀ f : Fin 4 → Bool, isBalanced f = true → probInput (circuit f) 0 = 0) :=
  ⟨circuit_one_oracle, dj_constant_zero, dj_balanced_zero⟩

/-- **Bounded-error Deutsch–Jozsa at `n = 2`, quantum versus classical.**

* one quantum oracle call decides the promise with error `0`
  (`quantum_zero_error`);
* every randomized classical algorithm with at most one query has worst-case
  error at least `1/2` (`rand_lower_1`), matched by `alg1q_exact`;
* every randomized classical algorithm with at most two queries has some
  instance with error at least `1/4` (`rand_lower_2`), matched by
  `alg14_exact`;
* nevertheless two classical queries beat `1/3` (`two_query_beats_third`), so
  the bounded-error collapse stops at `1/4`, not `1/3`;
* exact classical decision still requires three queries
  (`classical_three_needed`, `classical_three_suffice`). -/
theorem quantum_vs_classical :
    OneOracleCall3 circuit ∧
      (∀ f : Fin 4 → Bool, isConstant f = true → probInput (circuit f) 0 = 1) ∧
      (∀ f : Fin 4 → Bool, isBalanced f = true → probInput (circuit f) 0 = 0) ∧
      (∀ ts : List (Tree × Nat), 0 < totW ts →
        (∀ tp ∈ ts, Tree.depth tp.1 ≤ 1) →
        totW ts ≤ 2 * werr ts (pf 0) ∨ totW ts ≤ 2 * werr ts (pf 1) ∨
          totW ts ≤ 2 * werr ts (pf 6) ∨ totW ts ≤ 2 * werr ts (pf 7)) ∧
      (∀ ts : List (Tree × Nat), 0 < totW ts →
        (∀ tp ∈ ts, Tree.depth tp.1 ≤ 2) →
        ∃ i : Fin 8, totW ts ≤ 4 * werr ts (pf i)) ∧
      (∀ i : Fin 8, 4 * werr alg14 (pf i) = totW alg14) ∧
      (∀ t : Tree, Tree.Correct t → 3 ≤ Tree.depth t) ∧
      (∃ t : Tree, Tree.Correct t ∧ Tree.depth t = 3) :=
  ⟨circuit_one_oracle, dj_constant_zero, dj_balanced_zero,
   rand_lower_1, rand_lower_2, alg14_exact,
   classical_three_needed, classical_three_suffice⟩

/-- The exact-error optimal two-query algorithm `alg14` is a legitimate
two-query randomized algorithm with error `1/4` on every promised instance. -/
theorem alg14_spec :
    (∀ tp ∈ alg14, Tree.depth tp.1 ≤ 2) ∧
      (∀ i : Fin 8, 4 * werr alg14 (pf i) = totW alg14) ∧ totW alg14 = 4 :=
  ⟨alg14_depth, alg14_exact, alg14_totW⟩

/-- The textbook `1/3` two-query algorithm: legitimate two queries with error
exactly `1/3` on every promised instance. -/
theorem alg13_spec :
    (∀ tp ∈ alg13, Tree.depth tp.1 ≤ 2) ∧
      (∀ i : Fin 8, 3 * werr alg13 (pf i) = totW alg13) ∧ totW alg13 = 48 :=
  ⟨alg13_depth, alg13_exact, alg13_totW⟩

/-- The matching one-query algorithm: error exactly `1/2` on every promised
instance. -/
theorem alg1q_spec :
    (∀ tp ∈ alg1q, Tree.depth tp.1 ≤ 1) ∧
      (∀ i : Fin 8, 2 * werr alg1q (pf i) = totW alg1q) ∧ totW alg1q = 2 :=
  ⟨alg1q_depth, alg1q_exact, alg1q_totW⟩

end DJBounded

end PVNP

/-! ### Axiom footprints -/

#print axioms PVNP.DJBounded.rand_lower_2
#print axioms PVNP.DJBounded.rand_lower_1
#print axioms PVNP.DJBounded.alg14_spec
#print axioms PVNP.DJBounded.alg13_spec
#print axioms PVNP.DJBounded.alg1q_spec
#print axioms PVNP.DJBounded.quantum_vs_classical
