/-
Range Avoidance: a finite formalisation, plus the asymptotic vocabulary of the
Jeřábek–Korten and Ren–Wang theorems.

This file is self-contained (pure Lean 4 core, no Mathlib, no new axioms).

The Range Avoidance problem asks, for a map `f : (Fin n → Bool) → (Fin m → Bool)`,
for a value `y : Fin m → Bool` outside the range of `f`.  Here the map is
represented by a vector of `m` fanout-free `Tseitin.Circuit`s (`CircuitVec m`),
evaluated componentwise by `evalVec` / `evalVecFin`.

Main definitions
----------------
* `CircuitVec m`, `evalVec`, `evalVecFin`, `CircuitVec.totalGates`.
* `Range f`, `AvoidSol f y`, `Avoid f`.
* `allAssign n` — an explicit list of all `2^n` assignments `Fin n → Bool`.
* `Eventually`, `InfinitelyOften` — the two asymptotic quantifiers.
* `HasCircuitSize`, `BoolFamily`, `InSIZE`, `RequiresSize` — circuit-size
  vocabulary (`SIZE` upper bounds and size lower bounds).
* `JKStatement`, `RWStatement` — the two literature theorems, stated abstractly
  (statements, not axioms; deliberately not proved here).

Main results (all proved)
-------------------------
* `allAssign_length`, `allAssign_complete` — the enumeration is correct.
* `allAssign_nodup` — the enumeration has no repetitions.
* `nodup_length_le_of_subset` — a nodup sublist is no longer than its container
  (finite counting lemma).
* `diagAssign_not_mem` — a list of fewer than `m` assignments misses one
  (constructive pigeonhole).
* `avoid_of_two_pow_lt` — if `m > 2^n` then `Avoid f` for every `f`, by the
  finite counting argument.
* `avoid_of_lt` — the sharp threshold: if `n < m` then `Avoid f` for every `f`.
* `avoid_of_lt_pred` — the PIT paper's instance `C : {0,1}^{L-1} → {0,1}^L`.
* `avoidSol_iff_not_range`.
* `avoid_mono` — `Avoid` is monotone when the output length is increased.
* `not_avoid_of_le` — if `m ≤ n` the projection is surjective, so `Avoid` fails;
  the counting hypothesis cannot be dropped throughout the region `m ≤ 2^n`.
  (The sharp threshold for non-forcing is `m ≤ n`; see the note on that
  theorem.)
-/

import PVNP.Tseitin

namespace PVNP

open Tseitin

/-! ## Circuit vectors and their semantics -/

/-- A map `(Fin n → Bool) → (Fin m → Bool)` represented by `m` fanout-free
circuits, one per output bit. -/
abbrev CircuitVec (m : Nat) : Type := Fin m → Circuit

/-- Evaluate every component circuit on a `Nat`-indexed input assignment. -/
def evalVec {m : Nat} (σ : Nat → Bool) (f : CircuitVec m) : Fin m → Bool :=
  fun i => Circuit.eval σ (f i)

namespace CircuitVec

/-- Sum of gate counts of a vector, by recursion on the number of outputs. -/
def totalGatesGo : (m : Nat) → CircuitVec m → Nat
  | 0, _ => 0
  | m + 1, f => (f 0).numGates + totalGatesGo m (fun i => f i.succ)

/-- Total number of non-input gates in a circuit vector. -/
def totalGates {m : Nat} (f : CircuitVec m) : Nat := totalGatesGo m f

end CircuitVec

/-- Read a `Fin n → Bool` assignment as a `Nat → Bool`, with `false` past `n`. -/
def assignNat {n : Nat} (x : Fin n → Bool) : Nat → Bool :=
  fun j => if h : j < n then x ⟨j, h⟩ else false

/-- Evaluate a circuit vector on a `Fin n → Bool` assignment. -/
def evalVecFin {n m : Nat} (x : Fin n → Bool) (f : CircuitVec m) : Fin m → Bool :=
  evalVec (assignNat x) f

/-! ## The Range Avoidance problem -/

/-- The range of a map `f : (Fin n → Bool) → (Fin m → Bool)`. -/
def Range {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) :
    (Fin m → Bool) → Prop :=
  fun y => ∃ x, f x = y

/-- `AvoidSol f y`: `y` lies outside the range of `f`. -/
def AvoidSol {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool))
    (y : Fin m → Bool) : Prop :=
  ∀ x, f x ≠ y

/-- The finite Range Avoidance problem: `f` misses at least one value. -/
def Avoid {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) : Prop :=
  ∃ y, AvoidSol f y

/-- `AvoidSol` is exactly "not in the range". -/
theorem avoidSol_iff_not_range {n m : Nat}
    (f : (Fin n → Bool) → (Fin m → Bool)) (y : Fin m → Bool) :
    AvoidSol f y ↔ ¬ Range f y := by
  constructor
  · rintro h ⟨x, hx⟩
    exact h x hx
  · intro h x hx
    exact h ⟨x, hx⟩

/-! ## Enumerating all assignments

`allAssign n` lists all `2^n` maps `Fin n → Bool`.  It is built by extending
each assignment on `n` inputs with both possible values on the `(n+1)`-st input. -/

/-- Extend `x : Fin n → Bool` by `b` in the last coordinate. -/
def snocAssign {n : Nat} (x : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else b

@[simp] theorem snocAssign_castSucc {n : Nat} (x : Fin n → Bool) (b : Bool)
    (j : Fin n) : snocAssign x b j.castSucc = x j := by
  unfold snocAssign
  show (if h : j.val < n then x ⟨j.val, h⟩ else b) = x j
  rw [dite_eq_left j.isLt]

@[simp] theorem snocAssign_last {n : Nat} (x : Fin n → Bool) (b : Bool) :
    snocAssign x b (Fin.last n) = b := by
  unfold snocAssign
  show (if h : n < n then x ⟨n, h⟩ else b) = b
  rw [dite_eq_right (Nat.lt_irrefl n)]

/-- Every `y : Fin (n+1) → Bool` is the extension of its restriction. -/
theorem snocAssign_eta {n : Nat} (y : Fin (n + 1) → Bool) :
    snocAssign (fun j => y j.castSucc) (y (Fin.last n)) = y := by
  funext i
  by_cases h : i = Fin.last n
  · subst h
    simp
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr h
    simp

/-- The extension maps `x ↦ snocAssign x b` are injective: the prefix is
recovered by restricting to `j.castSucc`. -/
theorem snocAssign_injective {n : Nat} (b : Bool) :
    Function.Injective (fun x : Fin n → Bool => snocAssign x b) := by
  intro x y h
  funext j
  have := congrFun h j.castSucc
  simpa using this

/-- An explicit list of all `2^n` assignments `Fin n → Bool`. -/
def allAssign : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 =>
      (allAssign n).map (fun x => snocAssign x false) ++
      (allAssign n).map (fun x => snocAssign x true)

@[simp] theorem allAssign_length (n : Nat) : (allAssign n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [allAssign, List.length_append, List.length_map, List.length_map,
        ih, Nat.pow_succ]
      omega

/-- Every assignment occurs in `allAssign n`. -/
theorem allAssign_complete : ∀ (n : Nat) (x : Fin n → Bool), x ∈ allAssign n
  | 0, x => by
      simp only [allAssign, List.mem_singleton]
      funext i
      exact Fin.elim0 i
  | n + 1, x => by
      rw [allAssign]
      have hx : (fun j => x j.castSucc) ∈ allAssign n := allAssign_complete n _
      have heta := snocAssign_eta x
      rw [← heta]
      cases hb : x (Fin.last n)
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, hx, rfl⟩))
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, hx, rfl⟩))

/-- Mapping an injective function over a nodup list preserves nodupness. -/
theorem nodup_map {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a b, f a = f b → a = b) (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) h

/-- **`allAssign` has no repetitions.**  The `succ` case concatenates the
`snoc … false` and `snoc … true` images; each is nodup by injectivity of `snoc`,
and the two are disjoint because they differ in the last coordinate. -/
theorem allAssign_nodup : (n : Nat) → (allAssign n).Nodup
  | 0 => by simp [allAssign]
  | n + 1 => by
      rw [allAssign, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact nodup_map (snocAssign_injective false) (allAssign_nodup n)
      · exact nodup_map (snocAssign_injective true) (allAssign_nodup n)
      · intro u hu v hv heq
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hu
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hv
        have hlast := congrFun heq (Fin.last n)
        simp only [snocAssign_last] at hlast
        cases hlast

/-- **Counting lemma.**  A nodup list all of whose elements occur in `xs` is no
longer than `xs`.  Induction on `ys`: if the head `b` occurs in `xs`, split `xs`
at an occurrence of `b` and apply the hypothesis to the tail of `ys`, which lives
in the concatenation of the two surrounding pieces (the head `b` is excluded by
nodupness). -/
theorem nodup_length_le_of_subset {α : Type} {xs ys : List α}
    (hnod : ys.Nodup) (hsub : ∀ y ∈ ys, y ∈ xs) : ys.length ≤ xs.length := by
  induction ys generalizing xs with
  | nil => simp
  | cons b rest ih =>
      obtain ⟨hnb, hnrest⟩ := List.nodup_cons.mp hnod
      obtain ⟨s, t, hsplit⟩ := List.append_of_mem (hsub b List.mem_cons_self)
      have hrest_sub : ∀ y ∈ rest, y ∈ s ++ t := by
        intro y hy
        have hyxs : y ∈ s ++ b :: t := by
          rw [← hsplit]
          exact hsub y (List.mem_cons_of_mem b hy)
        have hyne : y ≠ b := fun h => hnb (h ▸ hy)
        rcases List.mem_append.mp hyxs with hys | hybt
        · exact List.mem_append_left t hys
        · rcases List.mem_cons.mp hybt with hyb | hyt
          · exact absurd hyb hyne
          · exact List.mem_append_right s hyt
      have ih' := ih hnrest hrest_sub
      have hlen : (s ++ t).length + 1 = xs.length := by
        rw [hsplit]
        simp [List.length_append, List.length_cons]
        omega
      calc (b :: rest).length = rest.length + 1 := by simp
        _ ≤ (s ++ t).length + 1 := Nat.add_le_add_right ih' 1
        _ = xs.length := hlen

/-! ## The finite counting lemma -/

/-- A diagonal witness against a list of assignments: at coordinate `i` it is
the negation of the `i`-th list element, so it differs from every element that
has a coordinate `i` inside the output length. -/
def diagAssign {m : Nat} (ys : List (Fin m → Bool)) : Fin m → Bool :=
  fun j => if h : j.val < ys.length then !((ys[j.val]'h) j) else false

/-- **Constructive pigeonhole.**  If `ys` has fewer than `m` elements, then some
`y : Fin m → Bool` is not in `ys`: the diagonal witness differs from the `i`-th
element at coordinate `i`, which exists because `i < ys.length < m`. -/
theorem diagAssign_not_mem {m : Nat} (ys : List (Fin m → Bool))
    (h : ys.length < m) : diagAssign ys ∉ ys := by
  intro hmem
  obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp hmem
  have him : i < m := Nat.lt_trans hi h
  have hcoord : diagAssign ys ⟨i, him⟩ = !((ys[i]'hi) ⟨i, him⟩) := by
    unfold diagAssign
    rw [dite_eq_left hi]
  have hgt := congrFun hg ⟨i, him⟩
  rw [hcoord] at hgt
  exact absurd hgt (by cases (ys[i]'hi) ⟨i, him⟩ <;> simp)

/-- **Finite Range Avoidance.**  If `m > 2^n`, then every map
`f : (Fin n → Bool) → (Fin m → Bool)` misses some value.

The range of `f` has at most `2^n` elements, an explicit enumeration of the
domain; since `2^n < m`, the diagonal witness against the image list is outside
the range. -/
theorem avoid_of_two_pow_lt {n m : Nat} (hm : 2 ^ n < m)
    (f : (Fin n → Bool) → (Fin m → Bool)) : Avoid f := by
  let ys := (allAssign n).map f
  have hlen : ys.length = 2 ^ n := by
    simp [ys]
  have hlt : ys.length < m := by rw [hlen]; exact hm
  refine ⟨diagAssign ys, ?_⟩
  intro x hx
  have hmem : f x ∈ ys :=
    List.mem_map.mpr ⟨x, allAssign_complete n x, rfl⟩
  exact (diagAssign_not_mem ys hlt) (hx ▸ hmem)

/-- **Sharp finite Range Avoidance.**  If `n < m` then every map
`f : (Fin n → Bool) → (Fin m → Bool)` misses some value.  The image of the
domain is enumerated by `(allAssign n).map f`, hence has at most `2^n` elements;
the nodup codomain enumeration `allAssign m` has `2^m` elements, and `2^n < 2^m`.
If `f` were surjective, all `2^m` codomain points would lie in the image, giving
`2^m ≤ 2^n`, a contradiction. -/
theorem avoid_of_lt {n m : Nat} (h : n < m)
    (f : (Fin n → Bool) → (Fin m → Bool)) : Avoid f := by
  apply Classical.byContradiction
  intro hcon
  have hsurj : ∀ y : Fin m → Bool, y ∈ (allAssign n).map f := by
    intro y
    apply Classical.byContradiction
    intro hymem
    exact hcon ⟨y, fun x hx => hymem (hx ▸ List.mem_map.mpr ⟨x, allAssign_complete n x, rfl⟩)⟩
  have hle := nodup_length_le_of_subset (allAssign_nodup m) (fun y _ => hsurj y)
  simp only [allAssign_length, List.length_map] at hle
  have hlt : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by decide) h
  omega

/-- **The PIT paper's instance.**  A map `C : {0,1}^{L-1} → {0,1}^L` — domain
one bit shorter than the codomain — always has a value outside its range.
This is `avoid_of_lt` with `n = L - 1` and `m = L`. -/
theorem avoid_of_lt_pred {L : Nat} (hL : 0 < L)
    (C : (Fin (L - 1) → Bool) → (Fin L → Bool)) : Avoid C :=
  avoid_of_lt (Nat.sub_one_lt (Nat.ne_of_gt hL)) C

/-! ## Small consequences -/

/-- Pad a map from `Fin m → Bool` to `Fin m' → Bool` with `false`. -/
def padFun {n m m' : Nat} (_hm : m ≤ m')
    (f : (Fin n → Bool) → (Fin m → Bool)) : (Fin n → Bool) → (Fin m' → Bool) :=
  fun x j => if h : j.val < m then f x ⟨j.val, h⟩ else false

/-- **Monotonicity in the output length.**  A value avoided by `f` survives the
padding to a longer output, so `Avoid` is monotone in `m`. -/
theorem avoid_mono {n m m' : Nat} (hm : m ≤ m')
    {f : (Fin n → Bool) → (Fin m → Bool)} (h : Avoid f) :
    Avoid (padFun hm f) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨fun j => if h : j.val < m then y ⟨j.val, h⟩ else false, ?_⟩
  intro x hx
  refine hy x (funext (fun j => ?_))
  have him' : j.val < m' := Nat.lt_of_lt_of_le j.isLt hm
  have hcoord : (if h : j.val < m then f x ⟨j.val, h⟩ else false)
      = (if h : j.val < m then y ⟨j.val, h⟩ else false) :=
    congrFun hx ⟨j.val, him'⟩
  rw [dite_eq_left j.isLt, dite_eq_left j.isLt] at hcoord
  exact hcoord

/-- The projection onto the first `m` coordinates. -/
def projFun {n m : Nat} (hm : m ≤ n) : (Fin n → Bool) → (Fin m → Bool) :=
  fun x j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩

/-- Lift `y : Fin m → Bool` to `Fin n → Bool` by padding with `false`. -/
def liftFun {n m : Nat} (y : Fin m → Bool) : Fin n → Bool :=
  fun i => if h : i.val < m then y ⟨i.val, h⟩ else false

theorem projFun_liftFun {n m : Nat} (hm : m ≤ n) (y : Fin m → Bool) :
    projFun hm (liftFun y) = y := by
  funext j
  unfold projFun liftFun
  rw [dite_eq_left j.isLt]

/-- **The counting hypothesis is needed.**  If `m ≤ n`, the projection onto the
first `m` coordinates is surjective, so `Avoid` fails for it.  Hence `Avoid` is
not forced in the whole region `m ≤ 2^n` (indeed not for any `m ≤ n`).

The sharp threshold is `m ≤ n`: for `n < m` one has `2^n < 2^m`, so the range
(still of size at most `2^n`) is smaller than the codomain in every such case.
The lemma below records the half that can be refuted explicitly. -/
theorem not_avoid_of_le {n m : Nat} (hm : m ≤ n) :
    ∃ f : (Fin n → Bool) → (Fin m → Bool), ¬ Avoid f := by
  refine ⟨projFun hm, ?_⟩
  intro havoid
  obtain ⟨y, hy⟩ := havoid
  exact hy (liftFun y) (projFun_liftFun hm y)

/-! ## Asymptotic vocabulary

Everything in this section is a `Prop` definition; there are no axioms and no
new assumptions.  The numeric parameter is the input length `n`. -/

/-- A predicate on `Nat` holds eventually. -/
def Eventually (P : Nat → Prop) : Prop := ∃ N, ∀ n, N ≤ n → P n

/-- A predicate on `Nat` holds infinitely often. -/
def InfinitelyOften (P : Nat → Prop) : Prop := ∀ N, ∃ n, N ≤ n ∧ P n

/-- `f` has circuit size at most `s` (in gates). -/
def HasCircuitSize {m : Nat} (f : CircuitVec m) (s : Nat) : Prop :=
  CircuitVec.totalGates f ≤ s

/-- A Boolean-function family, one Boolean function on `n` inputs for each `n`. -/
abbrev BoolFamily : Type := (n : Nat) → (Fin n → Bool) → Bool

/-- `G ∈ SIZE(s)`: some circuit family with at most `s n` gates on `n` inputs
computes `G`. -/
def InSIZE (s : Nat → Nat) (G : BoolFamily) : Prop :=
  ∃ F : (n : Nat) → CircuitVec 1,
    (∀ n x, evalVecFin x (F n) 0 = G n x) ∧
    ∀ n, HasCircuitSize (F n) (s n)

/-- `RequiresSize s G`: every circuit family computing `G` uses at least `s n`
gates on `n` inputs.  This is a genuine size lower bound (quantified over all
families with the same input-output behaviour). -/
def RequiresSize (s : Nat → Nat) (G : BoolFamily) : Prop :=
  ∀ (F : (n : Nat) → CircuitVec 1),
    (∀ n x, evalVecFin x (F n) 0 = G n x) → ∀ n, s n ≤ CircuitVec.totalGates (F n)

/-- A near-maximum circuit-size bound: `2^n / (n+1)`.  The `+1` keeps the
expression total at `n = 0`; it matches the `2^n / n`-type bounds appearing in
the range-avoidance literature up to an inessential additive term. -/
def nearMax (n : Nat) : Nat := 2 ^ n / (n + 1)

/-- The abstract data of a range-avoidance/lower-bound correspondence.

The three complexity-theoretic fields are opaque `Prop`s: neither `FP^NP`, nor
`E^NP`, nor `E^{prMA}/1` is formalised in this development, so the class
membership and the two sides of the correspondence are parameters of the
schema rather than definitions. -/
structure RangeAvoidClass where
  /-- Range avoidance holds for the class. -/
  avoidance : Prop
  /-- The class's circuit lower bound, as a function of the target size. -/
  lowerBound : (Nat → Nat) → Prop
  /-- The class lies in `FP^NP`. -/
  inFP_NP : Prop
  /-- The class lies in `E^{prMA}/1`. -/
  inEPRMA : Prop

/-- **Jeřábek–Korten.**  For a class in `FP^NP`, range avoidance for the class
is equivalent to a circuit lower bound for `E^NP`.  Stated abstractly over
`RangeAvoidClass` with the exponential bound `n ↦ 2^n`.

This is a statement, not an axiom, and it is not proved here: the machine
classes on both sides are outside this development. -/
def JKStatement : Prop :=
  ∀ C : RangeAvoidClass, C.inFP_NP → (C.avoidance ↔ C.lowerBound (fun n => 2 ^ n))

/-- **Ren–Wang.**  For a class of functions in `E^{prMA}/1`, range avoidance is
equivalent to a *near-maximum* circuit lower bound (`n ↦ 2^n / (n+1)`) for
`E^{prMA}/1`.

This is a statement, not an axiom, and it is not proved here. -/
def RWStatement : Prop :=
  ∀ C : RangeAvoidClass, C.inEPRMA → (C.avoidance ↔ C.lowerBound nearMax)

end PVNP
