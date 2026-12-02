/-
Netlist (DAG) circuits: a Boolean-circuit syntax with fanout, the class
`PPoly`, and the embedding of the fanout-free formulas of `PVNP.Tseitin`
into netlists.

The formula syntax of `PVNP.Tseitin` (`Circuit`) is a tree: `and`/`or`/`not`
take sub-trees, so a shared sub-circuit is duplicated and the resulting
complexity class (`PVNP.PFormula`) is the class of polynomial-size *formulas*,
not P/poly.  This file supplies the netlist syntax of a genuine circuit family:
a list of gates, each referring to *earlier* gates by index, so the value of a
gate can be used any number of times (fanout).

**Representation and well-formedness.**  A netlist is a bare `List Gate`; the
indices in `and`/`or`/`not` are absolute positions in that list.  The
well-formedness condition ("every reference is to an earlier gate") is the
predicate `Netlist.WellFormed` (`WellFormedFrom 0`), and it is *not* enforced by
the syntax, so that evaluation is total.  Evaluation (`evalList`) is
left-to-right: the value of a gate is computed after all earlier gates, and a
reference to an index that is not yet available (out of range, including
forward and self references) evaluates to `false`:

  `Gate.and a b` evaluates to `vals.getD a false && vals.getD b false`.

On well-formed netlists this fallback is never taken.  `PPoly` requires
`WellFormed` (and at least one gate), so the class is the usual nonuniform
circuit class; the fallback only makes the syntax total.

Main results:
  * `evalList_length`                  (length of the value list)
  * `ofCircuit_numGates`, `ofCircuit_eval`, `ofCircuit_wellFormed`,
    `ofCircuit_inputsBelow`            (formula -> netlist translation is exact)
  * `PFormula_to_PPoly`                (P/formula ⊆ P/poly)
  * `PPoly_compl`, `PPoly_and`, `PPoly_or`  (closure)
  * `PPoly_firstBit`, `PPoly_allBits`  (the class is non-empty)

No `sorry`, no new `axiom`, no `native_decide`; imports are pure Lean 4 core.
-/
import PVNP.KarpLipton

namespace PVNP

open Tseitin

/-! ## Generic list-of-Bool helpers -/

theorem getD_append_left {xs ys : List Bool} {a : Nat} (h : a < xs.length) :
    (xs ++ ys).getD a false = xs.getD a false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right (xs ys : List Bool) (a : Nat) :
    (xs ++ ys).getD (xs.length + a) false = ys.getD a false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right xs.length a)]
  have hidx : (xs.length + a) - xs.length = a := by omega
  rw [hidx]

theorem getD_snoc (xs : List Bool) (v : Bool) :
    (xs ++ [v]).getD xs.length false = v := by
  simp

theorem getD_append_last (xs ys : List Bool) (h : 0 < ys.length) :
    (xs ++ ys).getD (xs.length + ys.length - 1) false = ys.getD (ys.length - 1) false := by
  have hidx : xs.length + ys.length - 1 = xs.length + (ys.length - 1) := by omega
  rw [hidx, getD_append_right]

/-- Sum of a list of naturals (a local copy, to avoid depending on the
`Std.LawfulLeftIdentity` instance for `List.sum`). -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_append (xs ys : List Nat) :
    sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_singleton (x : Nat) : sumNat [x] = x := by
  simp [sumNat]

/-! ## Gate syntax -/

/-- One netlist gate.  `inp i` reads input `i`; `const b` is a constant;
`and a b`, `or a b`, `not a` refer to the values of *earlier* gates by their
index in the enclosing netlist. -/
inductive Gate where
  | inp (i : Nat)
  | const (b : Bool)
  | and (a b : Nat)
  | or (a b : Nat)
  | not (a : Nat)
deriving DecidableEq, Repr

/-- A netlist is a list of gates, evaluated in order. -/
structure Netlist where
  gates : List Gate
deriving Repr

namespace Gate

/-- Number of non-input gates: `const`, `and`, `or`, `not` count; `inp` is free. -/
def numGates : Gate → Nat
  | inp _ => 0
  | const _ => 1
  | and _ _ => 1
  | or _ _ => 1
  | not _ => 1

/-- Evaluate a single gate against the values `vals` of the gates before it.
An out-of-range reference reads `false`. -/
def eval (vals : List Bool) (σ : Nat → Bool) : Gate → Bool
  | inp i => σ i
  | const b => b
  | and a b => vals.getD a false && vals.getD b false
  | or a b => vals.getD a false || vals.getD b false
  | not a => !(vals.getD a false)

/-- Shift every gate reference by `m`; inputs and constants are unchanged. -/
def shift (m : Nat) : Gate → Gate
  | inp i => inp i
  | const b => const b
  | and a b => and (a + m) (b + m)
  | or a b => or (a + m) (b + m)
  | not a => not (a + m)

/-- Every reference of `g` is to an index below `k`.  A gate sitting at
position `k` of a netlist is legal exactly when `g.WellFormedAt k`. -/
def WellFormedAt : Gate → Nat → Prop
  | inp _, _ => True
  | const _, _ => True
  | and a b, k => a < k ∧ b < k
  | or a b, k => a < k ∧ b < k
  | not a, k => a < k

/-- Every input variable mentioned by `g` is below `b`. -/
def inputsBelow (b : Nat) : Gate → Prop
  | inp i => i < b
  | const _ => True
  | and _ _ => True
  | or _ _ => True
  | not _ => True

theorem numGates_shift (g : Gate) (m : Nat) : (g.shift m).numGates = g.numGates := by
  cases g <;> rfl

theorem wellFormedAt_shift (g : Gate) (m k : Nat) :
    (g.shift m).WellFormedAt (m + k) ↔ g.WellFormedAt k := by
  cases g with
  | inp i => simp [shift, WellFormedAt]
  | const b => simp [shift, WellFormedAt]
  | and a b => simp only [shift, WellFormedAt]; constructor <;> omega
  | or a b => simp only [shift, WellFormedAt]; constructor <;> omega
  | not a => simp only [shift, WellFormedAt]; constructor <;> omega

theorem inputsBelow_shift (g : Gate) (m b : Nat) :
    (g.shift m).inputsBelow b ↔ g.inputsBelow b := by
  cases g with
  | inp i => simp [shift, inputsBelow]
  | const v => simp [shift, inputsBelow]
  | and a b => simp [shift, inputsBelow]
  | or a b => simp [shift, inputsBelow]
  | not a => simp [shift, inputsBelow]

/-- Shifting references by `m` is invisible to evaluation, provided the value
list is split as `vals₁ ++ vals₂` with `vals₁` of length exactly `m`. -/
theorem eval_shift (g : Gate) (m : Nat) (vals₁ vals₂ : List Bool) (σ : Nat → Bool)
    (h : vals₁.length = m) :
    Gate.eval (vals₁ ++ vals₂) σ (g.shift m) = Gate.eval vals₂ σ g := by
  cases g with
  | inp i => rfl
  | const b => rfl
  | and a b =>
      show ((vals₁ ++ vals₂).getD (a + m) false && (vals₁ ++ vals₂).getD (b + m) false)
        = (vals₂.getD a false && vals₂.getD b false)
      have ha : (vals₁ ++ vals₂).getD (a + m) false = vals₂.getD a false := by
        have hidx : a + m = vals₁.length + a := by rw [h]; omega
        rw [hidx, getD_append_right]
      have hb : (vals₁ ++ vals₂).getD (b + m) false = vals₂.getD b false := by
        have hidx : b + m = vals₁.length + b := by rw [h]; omega
        rw [hidx, getD_append_right]
      rw [ha, hb]
  | or a b =>
      show ((vals₁ ++ vals₂).getD (a + m) false || (vals₁ ++ vals₂).getD (b + m) false)
        = (vals₂.getD a false || vals₂.getD b false)
      have ha : (vals₁ ++ vals₂).getD (a + m) false = vals₂.getD a false := by
        have hidx : a + m = vals₁.length + a := by rw [h]; omega
        rw [hidx, getD_append_right]
      have hb : (vals₁ ++ vals₂).getD (b + m) false = vals₂.getD b false := by
        have hidx : b + m = vals₁.length + b := by rw [h]; omega
        rw [hidx, getD_append_right]
      rw [ha, hb]
  | not a =>
      show Bool.not ((vals₁ ++ vals₂).getD (a + m) false)
        = Bool.not (vals₂.getD a false)
      have ha : (vals₁ ++ vals₂).getD (a + m) false = vals₂.getD a false := by
        have hidx : a + m = vals₁.length + a := by rw [h]; omega
        rw [hidx, getD_append_right]
      rw [ha]

end Gate

/-! ## Netlist evaluation -/

namespace Netlist

/-- Evaluate the gates left to right, accumulating the value of each gate.
`evalListAux gs vals σ` starts from the values `vals` of the gates preceding
`gs` and returns `vals` extended by the values of the gates in `gs`. -/
def evalListAux : List Gate → List Bool → (Nat → Bool) → List Bool
  | [], vals, _ => vals
  | g :: gs, vals, σ => evalListAux gs (vals ++ [Gate.eval vals σ g]) σ

/-- The value of every gate of `gs`, in order. -/
def evalList (gs : List Gate) (σ : Nat → Bool) : List Bool := evalListAux gs [] σ

/-- The value of the netlist: the value of its last gate.  On the empty
netlist this is the fallback `false`. -/
def eval (N : Netlist) (σ : Nat → Bool) : Bool :=
  (evalList N.gates σ).getD (N.gates.length - 1) false

/-- Total number of gates other than inputs. -/
def numGates (N : Netlist) : Nat := sumNat (N.gates.map Gate.numGates)

/-- `WellFormedFrom k gs`: gate `j` of `gs` (sitting at absolute position
`k + j`) refers only to indices below `k + j`. -/
def WellFormedFrom (k : Nat) : List Gate → Prop
  | [] => True
  | g :: gs => g.WellFormedAt k ∧ WellFormedFrom (k + 1) gs

/-- Every reference of the netlist points to an earlier gate. -/
def WellFormed (N : Netlist) : Prop := WellFormedFrom 0 N.gates

/-- Every input variable read by the netlist is below `b`. -/
def inputsBelow (N : Netlist) (b : Nat) : Prop := ∀ g ∈ N.gates, g.inputsBelow b

theorem evalListAux_length (gs : List Gate) (vals : List Bool) (σ : Nat → Bool) :
    (evalListAux gs vals σ).length = gs.length + vals.length := by
  induction gs generalizing vals with
  | nil => simp [evalListAux]
  | cons g gs ih =>
      show (evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).length
        = (g :: gs).length + vals.length
      rw [ih]
      simp [List.length_append]
      omega

/-- The list of gate values has the same length as the list of gates. -/
theorem evalList_length (gs : List Gate) (σ : Nat → Bool) :
    (evalList gs σ).length = gs.length := by
  simp [evalList, evalListAux_length]

theorem evalListAux_append (xs ys : List Gate) (vals : List Bool) (σ : Nat → Bool) :
    evalListAux (xs ++ ys) vals σ = evalListAux ys (evalListAux xs vals σ) σ := by
  induction xs generalizing vals with
  | nil => simp [evalListAux]
  | cons g gs ih =>
      show evalListAux (gs ++ ys) (vals ++ [Gate.eval vals σ g]) σ
        = evalListAux ys (evalListAux gs (vals ++ [Gate.eval vals σ g]) σ) σ
      exact ih _

theorem evalList_append (gs hs : List Gate) (σ : Nat → Bool) :
    evalList (gs ++ hs) σ = evalListAux hs (evalList gs σ) σ :=
  evalListAux_append gs hs [] σ

theorem evalList_snoc (gs : List Gate) (g : Gate) (σ : Nat → Bool) :
    evalList (gs ++ [g]) σ = evalList gs σ ++ [Gate.eval (evalList gs σ) σ g] := by
  rw [evalList_append]
  rfl

theorem wellFormedFrom_append (xs ys : List Gate) (k : Nat) :
    WellFormedFrom k (xs ++ ys) ↔ WellFormedFrom k xs ∧ WellFormedFrom (k + xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [WellFormedFrom]
  | cons x xs ih =>
      simp only [List.cons_append, WellFormedFrom, List.length_cons]
      rw [ih (k + 1)]
      have hidx : k + (xs.length + 1) = k + 1 + xs.length := by omega
      rw [hidx]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem wellFormedFrom_singleton (k : Nat) (g : Gate) :
    WellFormedFrom k [g] ↔ g.WellFormedAt k := by
  simp [WellFormedFrom]

/-- Shifting a whole netlist by `m` preserves well-formedness up to the
offset `m`. -/
theorem wellFormedFrom_map_shift (gs : List Gate) (m k : Nat) :
    WellFormedFrom (m + k) (gs.map (Gate.shift m)) ↔ WellFormedFrom k gs := by
  induction gs generalizing k with
  | nil => simp [WellFormedFrom]
  | cons g gs ih =>
      have hg := Gate.wellFormedAt_shift g m k
      have hidx : m + k + 1 = m + (k + 1) := by omega
      simp only [List.map_cons, WellFormedFrom, hidx, ih (k + 1), hg]

/-- Shifted references see the same value when the accumulator is split at the
shift amount. -/
theorem evalListAux_map_shift (m : Nat) (gs : List Gate) (vals₁ vals₂ : List Bool)
    (σ : Nat → Bool) (h : vals₁.length = m) :
    evalListAux (gs.map (Gate.shift m)) (vals₁ ++ vals₂) σ
      = vals₁ ++ evalListAux gs vals₂ σ := by
  induction gs generalizing vals₂ with
  | nil => simp [evalListAux]
  | cons g gs ih =>
      show evalListAux (gs.map (Gate.shift m))
          ((vals₁ ++ vals₂) ++ [Gate.eval (vals₁ ++ vals₂) σ (g.shift m)]) σ
        = vals₁ ++ evalListAux gs (vals₂ ++ [Gate.eval vals₂ σ g]) σ
      rw [Gate.eval_shift g m vals₁ vals₂ σ h]
      rw [List.append_assoc]
      exact ih (vals₂ ++ [Gate.eval vals₂ σ g])

theorem map_numGates_shift (gs : List Gate) (m : Nat) :
    (gs.map (Gate.shift m)).map Gate.numGates = gs.map Gate.numGates := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ih, Gate.numGates_shift]

/-- Evaluation of the concatenated value list of `gs₁` and a shifted copy of
`gs₂`, followed by one extra gate `g` whose references are absolute positions
in the concatenation. -/
theorem evalList_composite (gs₁ gs₂ : List Gate) (g : Gate) (σ : Nat → Bool) :
    evalList (gs₁ ++ gs₂.map (Gate.shift gs₁.length) ++ [g]) σ
      = evalList gs₁ σ ++ evalList gs₂ σ
          ++ [Gate.eval (evalList gs₁ σ ++ evalList gs₂ σ) σ g] := by
  have hstep : evalListAux (gs₂.map (Gate.shift gs₁.length)) (evalList gs₁ σ) σ
      = evalList gs₁ σ ++ evalList gs₂ σ := by
    have hlen : (evalList gs₁ σ).length = gs₁.length := evalList_length gs₁ σ
    have h := evalListAux_map_shift gs₁.length gs₂ (evalList gs₁ σ) [] σ hlen
    rw [List.append_nil] at h
    simpa [evalList] using h
  rw [evalList_append]
  rw [evalList_append]
  rw [hstep]
  rfl

/-- `Netlist.eval` of the composite of `gs₁`, shifted `gs₂`, and a final gate. -/
theorem eval_composite (gs₁ gs₂ : List Gate) (g : Gate) (σ : Nat → Bool) :
    (⟨gs₁ ++ gs₂.map (Gate.shift gs₁.length) ++ [g]⟩ : Netlist).eval σ
      = Gate.eval (evalList gs₁ σ ++ evalList gs₂ σ) σ g := by
  show (evalList (gs₁ ++ gs₂.map (Gate.shift gs₁.length) ++ [g]) σ).getD
      ((gs₁ ++ gs₂.map (Gate.shift gs₁.length) ++ [g]).length - 1) false
    = Gate.eval (evalList gs₁ σ ++ evalList gs₂ σ) σ g
  rw [evalList_composite]
  have hlen : (gs₁ ++ gs₂.map (Gate.shift gs₁.length) ++ [g]).length
      = gs₁.length + gs₂.length + 1 := by
    simp [List.length_append]
    omega
  have hidx : (gs₁ ++ gs₂.map (Gate.shift gs₁.length) ++ [g]).length - 1
      = (evalList gs₁ σ ++ evalList gs₂ σ).length := by
    rw [hlen, List.length_append, evalList_length, evalList_length]
    omega
  rw [hidx]
  exact getD_snoc _ _

end Netlist

/-! ## Translation of fanout-free circuits into netlists

`emit C k` emits the nodes of `C` in post-order, starting at position `k`.
Every node of `C` becomes exactly one gate (an input node becomes `Gate.inp`),
so the output of a subtree rooted at `C` is the last gate it emits, at position
`k + C.size - 1`.  This is why `numGates (ofCircuit C) = C.numGates`: inputs
emit an `inp` gate, which is free. -/

/-- Emit the gates of `C` in post-order, starting at absolute position `k`.
References are absolute indices in the emitted list. -/
def emit : Circuit → Nat → List Gate
  | .inp i, _ => [Gate.inp i]
  | .and a b, k =>
      emit a k ++ emit b (k + a.size)
        ++ [Gate.and (k + a.size - 1) (k + a.size + b.size - 1)]
  | .or a b, k =>
      emit a k ++ emit b (k + a.size)
        ++ [Gate.or (k + a.size - 1) (k + a.size + b.size - 1)]
  | .not a, k => emit a k ++ [Gate.not (k + a.size - 1)]

/-- Netlist associated with a fanout-free circuit. -/
def ofCircuit (C : Circuit) : Netlist := ⟨emit C 0⟩

/-- Every circuit has at least one node. -/
theorem Circuit_size_pos (C : Circuit) : 0 < C.size := by
  induction C with
  | inp i => simp [Circuit.size]
  | and a b iha ihb => simp [Circuit.size]
  | or a b iha ihb => simp [Circuit.size]
  | not a ih => simp [Circuit.size]

theorem emit_length (C : Circuit) (k : Nat) : (emit C k).length = C.size := by
  induction C generalizing k with
  | inp i => rfl
  | and a b iha ihb =>
      change (emit a k ++ emit b (k + a.size)
        ++ [Gate.and (k + a.size - 1) (k + a.size + b.size - 1)]).length
        = (Circuit.and a b).size
      rw [List.length_append, List.length_append, iha k, ihb (k + a.size),
        List.length_singleton]
      simp [Circuit.size]
  | or a b iha ihb =>
      change (emit a k ++ emit b (k + a.size)
        ++ [Gate.or (k + a.size - 1) (k + a.size + b.size - 1)]).length
        = (Circuit.or a b).size
      rw [List.length_append, List.length_append, iha k, ihb (k + a.size),
        List.length_singleton]
      simp [Circuit.size]
  | not a ih =>
      change (emit a k ++ [Gate.not (k + a.size - 1)]).length = (Circuit.not a).size
      rw [List.length_append, ih k, List.length_singleton]
      simp [Circuit.size]

/-- The emitted netlist has exactly `C.numGates` non-input gates. -/
theorem emit_numGates (C : Circuit) (k : Nat) :
    sumNat ((emit C k).map Gate.numGates) = C.numGates := by
  induction C generalizing k with
  | inp i => rfl
  | and a b iha ihb =>
      change sumNat ((emit a k ++ emit b (k + a.size)
        ++ [Gate.and (k + a.size - 1) (k + a.size + b.size - 1)]).map Gate.numGates)
        = (Circuit.and a b).numGates
      rw [List.map_append, List.map_append, sumNat_append, sumNat_append,
        iha k, ihb (k + a.size)]
      simp [Circuit.numGates, sumNat, Gate.numGates]
  | or a b iha ihb =>
      change sumNat ((emit a k ++ emit b (k + a.size)
        ++ [Gate.or (k + a.size - 1) (k + a.size + b.size - 1)]).map Gate.numGates)
        = (Circuit.or a b).numGates
      rw [List.map_append, List.map_append, sumNat_append, sumNat_append,
        iha k, ihb (k + a.size)]
      simp [Circuit.numGates, sumNat, Gate.numGates]
  | not a ih =>
      change sumNat ((emit a k ++ [Gate.not (k + a.size - 1)]).map Gate.numGates)
        = (Circuit.not a).numGates
      rw [List.map_append, sumNat_append, ih k]
      simp [Circuit.numGates, sumNat, Gate.numGates]

/-- The translation preserves the input variables read. -/
theorem emit_inputsBelow (C : Circuit) (b : Nat)
    (hb : ∀ i, Circuit.InpMember i C → i < b) :
    ∀ (k : Nat) (g : Gate), g ∈ emit C k → g.inputsBelow b := by
  induction C with
  | inp i =>
      intro k g hg
      simp only [emit, List.mem_singleton] at hg
      subst hg
      exact hb i rfl
  | and a b iha ihb =>
      intro k g hg
      change g ∈ emit a k ++ emit b (k + a.size)
        ++ [Gate.and (k + a.size - 1) (k + a.size + b.size - 1)] at hg
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact iha (fun i hi => hb i (Or.inl hi)) k g hg
        · exact ihb (fun i hi => hb i (Or.inr hi)) (k + a.size) g hg
      · simp only [List.mem_singleton] at hg
        subst hg
        exact trivial
  | or a b iha ihb =>
      intro k g hg
      change g ∈ emit a k ++ emit b (k + a.size)
        ++ [Gate.or (k + a.size - 1) (k + a.size + b.size - 1)] at hg
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact iha (fun i hi => hb i (Or.inl hi)) k g hg
        · exact ihb (fun i hi => hb i (Or.inr hi)) (k + a.size) g hg
      · simp only [List.mem_singleton] at hg
        subst hg
        exact trivial
  | not a ih =>
      intro k g hg
      change g ∈ emit a k ++ [Gate.not (k + a.size - 1)] at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact ih (fun i hi => hb i hi) k g hg
      · simp only [List.mem_singleton] at hg
        subst hg
        exact trivial

/-- The translated netlist is well formed: every reference points backwards. -/
theorem emit_wellFormedFrom (C : Circuit) (k : Nat) :
    Netlist.WellFormedFrom k (emit C k) := by
  induction C generalizing k with
  | inp i =>
      change Netlist.WellFormedFrom k [Gate.inp i]
      rw [Netlist.wellFormedFrom_singleton]
      exact trivial
  | and a b iha ihb =>
      change Netlist.WellFormedFrom k (emit a k ++ emit b (k + a.size)
        ++ [Gate.and (k + a.size - 1) (k + a.size + b.size - 1)])
      rw [Netlist.wellFormedFrom_append]
      refine ⟨?_, ?_⟩
      · rw [Netlist.wellFormedFrom_append]
        refine ⟨iha k, ?_⟩
        rw [emit_length]
        exact ihb (k + a.size)
      · rw [List.length_append, emit_length, emit_length,
          Netlist.wellFormedFrom_singleton]
        show Gate.WellFormedAt
          (Gate.and (k + a.size - 1) (k + a.size + b.size - 1))
          (k + (a.size + b.size))
        simp only [Gate.WellFormedAt]
        have ha : 0 < a.size := Circuit_size_pos a
        have hb : 0 < b.size := Circuit_size_pos b
        omega
  | or a b iha ihb =>
      change Netlist.WellFormedFrom k (emit a k ++ emit b (k + a.size)
        ++ [Gate.or (k + a.size - 1) (k + a.size + b.size - 1)])
      rw [Netlist.wellFormedFrom_append]
      refine ⟨?_, ?_⟩
      · rw [Netlist.wellFormedFrom_append]
        refine ⟨iha k, ?_⟩
        rw [emit_length]
        exact ihb (k + a.size)
      · rw [List.length_append, emit_length, emit_length,
          Netlist.wellFormedFrom_singleton]
        show Gate.WellFormedAt
          (Gate.or (k + a.size - 1) (k + a.size + b.size - 1))
          (k + (a.size + b.size))
        simp only [Gate.WellFormedAt]
        have ha : 0 < a.size := Circuit_size_pos a
        have hb : 0 < b.size := Circuit_size_pos b
        omega
  | not a ih =>
      change Netlist.WellFormedFrom k (emit a k ++ [Gate.not (k + a.size - 1)])
      rw [Netlist.wellFormedFrom_append]
      refine ⟨ih k, ?_⟩
      rw [emit_length, Netlist.wellFormedFrom_singleton]
      show Gate.WellFormedAt (Gate.not (k + a.size - 1)) (k + a.size)
      simp only [Gate.WellFormedAt]
      have ha : 0 < a.size := Circuit_size_pos a
      omega

/-- The post-order list of node values of a formula. -/
def nodeVals (σ : Nat → Bool) : Circuit → List Bool
  | .inp i => [σ i]
  | .and a b => nodeVals σ a ++ nodeVals σ b ++ [Circuit.eval σ a && Circuit.eval σ b]
  | .or a b => nodeVals σ a ++ nodeVals σ b ++ [Circuit.eval σ a || Circuit.eval σ b]
  | .not a => nodeVals σ a ++ [!(Circuit.eval σ a)]

theorem nodeVals_length (σ : Nat → Bool) (C : Circuit) :
    (nodeVals σ C).length = C.size := by
  induction C with
  | inp i => rfl
  | and a b iha ihb =>
      simp [nodeVals, Circuit.size, iha, ihb, List.length_append]
      omega
  | or a b iha ihb =>
      simp [nodeVals, Circuit.size, iha, ihb, List.length_append]
      omega
  | not a ih =>
      simp [nodeVals, Circuit.size, ih]

theorem nodeVals_getD_last (σ : Nat → Bool) (C : Circuit) :
    (nodeVals σ C).getD (C.size - 1) false = Circuit.eval σ C := by
  induction C with
  | inp i => rfl
  | and a b iha ihb =>
      have ha := nodeVals_length σ a
      have hb := nodeVals_length σ b
      have hidx : (Circuit.and a b).size - 1
          = (nodeVals σ a ++ nodeVals σ b).length := by
        simp [Circuit.size, List.length_append, ha, hb]
      show ((nodeVals σ a ++ nodeVals σ b) ++ [Circuit.eval σ a && Circuit.eval σ b]).getD
          ((Circuit.and a b).size - 1) false = (Circuit.eval σ a && Circuit.eval σ b)
      rw [hidx, getD_snoc]
  | or a b iha ihb =>
      have ha := nodeVals_length σ a
      have hb := nodeVals_length σ b
      have hidx : (Circuit.or a b).size - 1
          = (nodeVals σ a ++ nodeVals σ b).length := by
        simp [Circuit.size, List.length_append, ha, hb]
      show ((nodeVals σ a ++ nodeVals σ b) ++ [Circuit.eval σ a || Circuit.eval σ b]).getD
          ((Circuit.or a b).size - 1) false = (Circuit.eval σ a || Circuit.eval σ b)
      rw [hidx, getD_snoc]
  | not a ih =>
      have ha := nodeVals_length σ a
      have hidx : (Circuit.not a).size - 1 = (nodeVals σ a).length := by
        simp [Circuit.size, ha]
      show (nodeVals σ a ++ [!(Circuit.eval σ a)]).getD
          ((Circuit.not a).size - 1) false = !(Circuit.eval σ a)
      rw [hidx, getD_snoc]

/-- Evaluating the emitted gates reproduces the post-order node values. -/
theorem evalListAux_emit (C : Circuit) (k : Nat) (vals : List Bool) (σ : Nat → Bool)
    (h : vals.length = k) :
    Netlist.evalListAux (emit C k) vals σ = vals ++ nodeVals σ C := by
  induction C generalizing k vals with
  | inp i =>
      show vals ++ [σ i] = vals ++ [σ i]
      rfl
  | and a b iha ihb =>
      have ha_len : (vals ++ nodeVals σ a).length = k + a.size := by
        simp [h, nodeVals_length]
      have hb_len : (vals ++ nodeVals σ a ++ nodeVals σ b).length
          = k + a.size + b.size := by
        simp [h, nodeVals_length, List.length_append]
        omega
      show Netlist.evalListAux (emit a k ++ emit b (k + a.size)
          ++ [Gate.and (k + a.size - 1) (k + a.size + b.size - 1)]) vals σ
        = vals ++ (nodeVals σ a ++ nodeVals σ b
            ++ [Circuit.eval σ a && Circuit.eval σ b])
      rw [Netlist.evalListAux_append, Netlist.evalListAux_append, iha k vals h,
        ihb (k + a.size) (vals ++ nodeVals σ a) ha_len]
      show (vals ++ nodeVals σ a ++ nodeVals σ b)
          ++ [Gate.eval (vals ++ nodeVals σ a ++ nodeVals σ b) σ
                (Gate.and (k + a.size - 1) (k + a.size + b.size - 1))]
        = vals ++ (nodeVals σ a ++ nodeVals σ b
            ++ [Circuit.eval σ a && Circuit.eval σ b])
      have hget1 : (vals ++ nodeVals σ a ++ nodeVals σ b).getD
            (k + a.size - 1) false = Circuit.eval σ a := by
        have hva : (nodeVals σ a).length = a.size := nodeVals_length σ a
        have hidx : k + a.size - 1 = vals.length + (a.size - 1) := by
          have hp : 0 < a.size := Circuit_size_pos a
          omega
        rw [hidx]
        rw [List.append_assoc, getD_append_right]
        rw [getD_append_left]
        · exact nodeVals_getD_last σ a
        · rw [hva]
          have hp : 0 < a.size := Circuit_size_pos a
          omega
      have hget2 : (vals ++ nodeVals σ a ++ nodeVals σ b).getD
            (k + a.size + b.size - 1) false = Circuit.eval σ b := by
        have hva : (nodeVals σ a).length = a.size := nodeVals_length σ a
        have hvb : (nodeVals σ b).length = b.size := nodeVals_length σ b
        have hidx : k + a.size + b.size - 1
            = (vals ++ nodeVals σ a).length + (nodeVals σ b).length - 1 := by
          rw [List.length_append, hva, hvb]
          omega
        rw [hidx]
        rw [getD_append_last _ _ (by rw [hvb]; exact Circuit_size_pos b)]
        rw [hvb, nodeVals_getD_last]
      show (vals ++ nodeVals σ a ++ nodeVals σ b)
          ++ [((vals ++ nodeVals σ a ++ nodeVals σ b).getD (k + a.size - 1) false
              && (vals ++ nodeVals σ a ++ nodeVals σ b).getD
                    (k + a.size + b.size - 1) false)]
        = vals ++ (nodeVals σ a ++ nodeVals σ b
            ++ [Circuit.eval σ a && Circuit.eval σ b])
      rw [hget1, hget2]
      simp only [List.append_assoc]
  | or a b iha ihb =>
      have ha_len : (vals ++ nodeVals σ a).length = k + a.size := by
        simp [h, nodeVals_length]
      have hb_len : (vals ++ nodeVals σ a ++ nodeVals σ b).length
          = k + a.size + b.size := by
        simp [h, nodeVals_length, List.length_append]
        omega
      show Netlist.evalListAux (emit a k ++ emit b (k + a.size)
          ++ [Gate.or (k + a.size - 1) (k + a.size + b.size - 1)]) vals σ
        = vals ++ (nodeVals σ a ++ nodeVals σ b
            ++ [Circuit.eval σ a || Circuit.eval σ b])
      rw [Netlist.evalListAux_append, Netlist.evalListAux_append, iha k vals h,
        ihb (k + a.size) (vals ++ nodeVals σ a) ha_len]
      show (vals ++ nodeVals σ a ++ nodeVals σ b)
          ++ [Gate.eval (vals ++ nodeVals σ a ++ nodeVals σ b) σ
                (Gate.or (k + a.size - 1) (k + a.size + b.size - 1))]
        = vals ++ (nodeVals σ a ++ nodeVals σ b
            ++ [Circuit.eval σ a || Circuit.eval σ b])
      have hget1 : (vals ++ nodeVals σ a ++ nodeVals σ b).getD
            (k + a.size - 1) false = Circuit.eval σ a := by
        have hva : (nodeVals σ a).length = a.size := nodeVals_length σ a
        have hidx : k + a.size - 1 = vals.length + (a.size - 1) := by
          have hp : 0 < a.size := Circuit_size_pos a
          omega
        rw [hidx]
        rw [List.append_assoc, getD_append_right]
        rw [getD_append_left]
        · exact nodeVals_getD_last σ a
        · rw [hva]
          have hp : 0 < a.size := Circuit_size_pos a
          omega
      have hget2 : (vals ++ nodeVals σ a ++ nodeVals σ b).getD
            (k + a.size + b.size - 1) false = Circuit.eval σ b := by
        have hva : (nodeVals σ a).length = a.size := nodeVals_length σ a
        have hvb : (nodeVals σ b).length = b.size := nodeVals_length σ b
        have hidx : k + a.size + b.size - 1
            = (vals ++ nodeVals σ a).length + (nodeVals σ b).length - 1 := by
          rw [List.length_append, hva, hvb]
          omega
        rw [hidx]
        rw [getD_append_last _ _ (by rw [hvb]; exact Circuit_size_pos b)]
        rw [hvb, nodeVals_getD_last]
      show (vals ++ nodeVals σ a ++ nodeVals σ b)
          ++ [((vals ++ nodeVals σ a ++ nodeVals σ b).getD (k + a.size - 1) false
              || (vals ++ nodeVals σ a ++ nodeVals σ b).getD
                    (k + a.size + b.size - 1) false)]
        = vals ++ (nodeVals σ a ++ nodeVals σ b
            ++ [Circuit.eval σ a || Circuit.eval σ b])
      rw [hget1, hget2]
      simp only [List.append_assoc]
  | not a ih =>
      have ha_len : (vals ++ nodeVals σ a).length = k + a.size := by
        simp [h, nodeVals_length]
      show Netlist.evalListAux (emit a k ++ [Gate.not (k + a.size - 1)]) vals σ
        = vals ++ (nodeVals σ a ++ [!(Circuit.eval σ a)])
      rw [Netlist.evalListAux_append, ih k vals h]
      show (vals ++ nodeVals σ a)
          ++ [Gate.eval (vals ++ nodeVals σ a) σ (Gate.not (k + a.size - 1))]
        = vals ++ (nodeVals σ a ++ [!(Circuit.eval σ a)])
      have hget : (vals ++ nodeVals σ a).getD (k + a.size - 1) false
          = Circuit.eval σ a := by
        have hva : (nodeVals σ a).length = a.size := nodeVals_length σ a
        have hidx : k + a.size - 1 = vals.length + (a.size - 1) := by
          have hp : 0 < a.size := Circuit_size_pos a
          omega
        rw [hidx, getD_append_right, nodeVals_getD_last]
      show (vals ++ nodeVals σ a)
          ++ [!(vals ++ nodeVals σ a).getD (k + a.size - 1) false]
        = vals ++ (nodeVals σ a ++ [!(Circuit.eval σ a)])
      rw [hget]
      simp only [List.append_assoc]

/-- Evaluating the whole translation reproduces the circuit value. -/
theorem evalList_emit (C : Circuit) (σ : Nat → Bool) :
    Netlist.evalList (emit C 0) σ = nodeVals σ C := by
  have h := evalListAux_emit C 0 [] σ rfl
  simpa [Netlist.evalList] using h

/-! ## Exactness of the translation -/

theorem ofCircuit_numGates (C : Circuit) : (ofCircuit C).numGates = C.numGates := by
  show sumNat ((emit C 0).map Gate.numGates) = C.numGates
  exact emit_numGates C 0

theorem ofCircuit_eval (C : Circuit) (σ : Nat → Bool) :
    (ofCircuit C).eval σ = Circuit.eval σ C := by
  show (Netlist.evalList (emit C 0) σ).getD ((emit C 0).length - 1) false
    = Circuit.eval σ C
  rw [evalList_emit, emit_length]
  exact nodeVals_getD_last σ C

theorem ofCircuit_wellFormed (C : Circuit) : (ofCircuit C).WellFormed := by
  show Netlist.WellFormedFrom 0 (emit C 0)
  exact emit_wellFormedFrom C 0

theorem ofCircuit_inputsBelow (C : Circuit) (b : Nat)
    (h : ∀ i, Circuit.InpMember i C → i < b) : (ofCircuit C).inputsBelow b := by
  intro g hg
  change g ∈ emit C 0 at hg
  exact emit_inputsBelow C b h 0 g hg

theorem ofCircuit_ne_nil (C : Circuit) : (ofCircuit C).gates ≠ [] := by
  have hlen : (ofCircuit C).gates.length = C.size := emit_length C 0
  have hpos : 0 < C.size := Circuit_size_pos C
  intro h
  rw [h] at hlen
  simp at hlen
  omega

/-! ## The class `PPoly` -/

/-- `PPoly L`: `L` is decided, on inputs of each length `n`, by a netlist with
at most `a * (n + 1) ^ d` non-input gates, reading only input variables below
`n + 1`.

Unlike `PVNP.PFormula`, the netlist has fanout: a gate whose index has already
been computed can be referenced by any number of later gates, so this is the
genuine nonuniform circuit class P/poly (in its circuit form), not the formula
class.  The netlist is required to be `WellFormed` (every reference is to an
earlier gate) and non-empty; `eval` is total, but the fallback `false` on
out-of-range references is never used on well-formed netlists.

The constant `true`/`false` is available directly through `Gate.const`, and the
input variable `n` is allowed (like `PFormula`), since a circuit over an `n`-bit
input may read the constant-false variable `n`. -/
def PPoly (L : Language) : Prop :=
  ∃ (a d : Nat), ∀ n : Nat, ∃ N : Netlist,
    N.gates ≠ [] ∧
    N.numGates ≤ a * (n + 1) ^ d ∧
    N.WellFormed ∧
    N.inputsBelow (n + 1) ∧
    ∀ x : BinStr, x.length = n → (L x ↔ N.eval (bitOf x) = true)

/-- `PPoly` respects logical equivalence of languages. -/
theorem PPoly_congr {L L' : Language} (h : ∀ x : BinStr, L x ↔ L' x) (hP : PPoly L) :
    PPoly L' := by
  obtain ⟨a, d, hF⟩ := hP
  refine ⟨a, d, fun n => ?_⟩
  obtain ⟨N, hne, hg, hwf, hinp, hc⟩ := hF n
  exact ⟨N, hne, hg, hwf, hinp, fun x hx => (h x).symm.trans (hc x hx)⟩

/-- Complement: append one `not` gate reading the old output. -/
theorem eval_build_not (N : Netlist) (σ : Nat → Bool) :
    (⟨N.gates ++ [Gate.not (N.gates.length - 1)]⟩ : Netlist).eval σ = !(N.eval σ) := by
  show (Netlist.evalList (N.gates ++ [Gate.not (N.gates.length - 1)]) σ).getD
      ((N.gates ++ [Gate.not (N.gates.length - 1)]).length - 1) false
    = !((Netlist.evalList N.gates σ).getD (N.gates.length - 1) false)
  rw [Netlist.evalList_snoc]
  have hlen : (N.gates ++ [Gate.not (N.gates.length - 1)]).length - 1
      = (Netlist.evalList N.gates σ).length := by
    simp [List.length_append, Netlist.evalList_length]
  rw [hlen, getD_snoc]
  rfl

/-- The output value of the composite of `N₁`, a shifted copy of `N₂`, and one
final gate `g` (with absolute references into the concatenated value list). -/
theorem eval_build_and (N₁ N₂ : Netlist) (σ : Nat → Bool)
    (h₁ : N₁.gates ≠ []) (h₂ : N₂.gates ≠ []) :
    (⟨N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
        ++ [Gate.and (N₁.gates.length - 1)
              (N₁.gates.length + N₂.gates.length - 1)]⟩ : Netlist).eval σ
      = (N₁.eval σ && N₂.eval σ) := by
  rw [Netlist.eval_composite]
  have hv₁ : (Netlist.evalList N₁.gates σ).length = N₁.gates.length :=
    Netlist.evalList_length N₁.gates σ
  have hv₂ : (Netlist.evalList N₂.gates σ).length = N₂.gates.length :=
    Netlist.evalList_length N₂.gates σ
  have hp₁ : 0 < N₁.gates.length := List.length_pos_iff.mpr h₁
  have hp₂ : 0 < N₂.gates.length := List.length_pos_iff.mpr h₂
  show ((Netlist.evalList N₁.gates σ ++ Netlist.evalList N₂.gates σ).getD
        (N₁.gates.length - 1) false
      && (Netlist.evalList N₁.gates σ ++ Netlist.evalList N₂.gates σ).getD
            (N₁.gates.length + N₂.gates.length - 1) false)
    = (N₁.eval σ && N₂.eval σ)
  have e₁ : (Netlist.evalList N₁.gates σ ++ Netlist.evalList N₂.gates σ).getD
        (N₁.gates.length - 1) false = N₁.eval σ := by
    have hidx : N₁.gates.length - 1 < (Netlist.evalList N₁.gates σ).length := by
      rw [hv₁]; omega
    rw [getD_append_left hidx]
    rfl
  have e₂ : (Netlist.evalList N₁.gates σ ++ Netlist.evalList N₂.gates σ).getD
        (N₁.gates.length + N₂.gates.length - 1) false = N₂.eval σ := by
    have hidx : N₁.gates.length + N₂.gates.length - 1
        = (Netlist.evalList N₁.gates σ).length
          + (Netlist.evalList N₂.gates σ).length - 1 := by rw [hv₁, hv₂]
    rw [hidx]
    rw [getD_append_last _ _ (by rw [hv₂]; exact hp₂)]
    rw [hv₂]
    rfl
  rw [e₁, e₂]

/-- The output value of the composite with a final `or` gate. -/
theorem eval_build_or (N₁ N₂ : Netlist) (σ : Nat → Bool)
    (h₁ : N₁.gates ≠ []) (h₂ : N₂.gates ≠ []) :
    (⟨N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
        ++ [Gate.or (N₁.gates.length - 1)
              (N₁.gates.length + N₂.gates.length - 1)]⟩ : Netlist).eval σ
      = (N₁.eval σ || N₂.eval σ) := by
  rw [Netlist.eval_composite]
  have hv₁ : (Netlist.evalList N₁.gates σ).length = N₁.gates.length :=
    Netlist.evalList_length N₁.gates σ
  have hv₂ : (Netlist.evalList N₂.gates σ).length = N₂.gates.length :=
    Netlist.evalList_length N₂.gates σ
  have hp₁ : 0 < N₁.gates.length := List.length_pos_iff.mpr h₁
  have hp₂ : 0 < N₂.gates.length := List.length_pos_iff.mpr h₂
  show ((Netlist.evalList N₁.gates σ ++ Netlist.evalList N₂.gates σ).getD
        (N₁.gates.length - 1) false
      || (Netlist.evalList N₁.gates σ ++ Netlist.evalList N₂.gates σ).getD
            (N₁.gates.length + N₂.gates.length - 1) false)
    = (N₁.eval σ || N₂.eval σ)
  have e₁ : (Netlist.evalList N₁.gates σ ++ Netlist.evalList N₂.gates σ).getD
        (N₁.gates.length - 1) false = N₁.eval σ := by
    have hidx : N₁.gates.length - 1 < (Netlist.evalList N₁.gates σ).length := by
      rw [hv₁]; omega
    rw [getD_append_left hidx]
    rfl
  have e₂ : (Netlist.evalList N₁.gates σ ++ Netlist.evalList N₂.gates σ).getD
        (N₁.gates.length + N₂.gates.length - 1) false = N₂.eval σ := by
    have hidx : N₁.gates.length + N₂.gates.length - 1
        = (Netlist.evalList N₁.gates σ).length
          + (Netlist.evalList N₂.gates σ).length - 1 := by rw [hv₁, hv₂]
    rw [hidx]
    rw [getD_append_last _ _ (by rw [hv₂]; exact hp₂)]
    rw [hv₂]
    rfl
  rw [e₁, e₂]

/-- `PPoly` is closed under complement. -/
theorem PPoly_compl {L : Language} (h : PPoly L) : PPoly (fun x => ¬ L x) := by
  obtain ⟨a, d, hF⟩ := h
  refine ⟨a + 1, d, fun n => ?_⟩
  obtain ⟨N, hne, hnum, hwf, hinp, hcorr⟩ := hF n
  refine ⟨⟨N.gates ++ [Gate.not (N.gates.length - 1)]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · show sumNat ((N.gates ++ [Gate.not (N.gates.length - 1)]).map Gate.numGates)
      ≤ (a + 1) * (n + 1) ^ d
    have hnumEq : sumNat ((N.gates ++ [Gate.not (N.gates.length - 1)]).map Gate.numGates)
        = N.numGates + 1 := by
      rw [List.map_append, sumNat_append]
      simp [sumNat, Gate.numGates, Netlist.numGates]
    rw [hnumEq]
    have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have hstep : a * (n + 1) ^ d + 1 ≤ a * (n + 1) ^ d + (n + 1) ^ d :=
      Nat.add_le_add_left h1 _
    have heq : a * (n + 1) ^ d + (n + 1) ^ d = (a + 1) * (n + 1) ^ d := by
      rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_right hnum 1) (heq ▸ hstep)
  · show Netlist.WellFormedFrom 0 (N.gates ++ [Gate.not (N.gates.length - 1)])
    rw [Netlist.wellFormedFrom_append]
    refine ⟨hwf, ?_⟩
    rw [Netlist.wellFormedFrom_singleton]
    show Gate.WellFormedAt (Gate.not (N.gates.length - 1)) (0 + N.gates.length)
    simp only [Gate.WellFormedAt]
    have hp : 0 < N.gates.length := List.length_pos_iff.mpr hne
    omega
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hinp g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      exact trivial
  · intro x hx
    have h := hcorr x hx
    rw [eval_build_not]
    cases hv : N.eval (bitOf x) with
    | true =>
        constructor
        · intro hL
          exact absurd (h.mpr hv) hL
        · intro hc
          exact False.elim (absurd hc Bool.false_ne_true)
    | false =>
        constructor
        · intro _
          rfl
        · intro _ hL
          have h' := h.mp hL
          rw [hv] at h'
          exact Bool.false_ne_true h'

/-- `PPoly` is closed under conjunction: concatenate the two netlists and add
one `and` gate over their outputs. -/
theorem PPoly_and {L₁ L₂ : Language} (h₁ : PPoly L₁) (h₂ : PPoly L₂) :
    PPoly (fun x => L₁ x ∧ L₂ x) := by
  obtain ⟨a₁, d₁, hF₁⟩ := h₁
  obtain ⟨a₂, d₂, hF₂⟩ := h₂
  refine ⟨a₁ + a₂ + 1, d₁ + d₂, fun n => ?_⟩
  obtain ⟨N₁, hne₁, hnum₁, hwf₁, hinp₁, hc₁⟩ := hF₁ n
  obtain ⟨N₂, hne₂, hnum₂, hwf₂, hinp₂, hc₂⟩ := hF₂ n
  refine ⟨⟨N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
      ++ [Gate.and (N₁.gates.length - 1)
            (N₁.gates.length + N₂.gates.length - 1)]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · have hnumEq : sumNat ((N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
        ++ [Gate.and (N₁.gates.length - 1)
              (N₁.gates.length + N₂.gates.length - 1)]).map Gate.numGates)
        = N₁.numGates + N₂.numGates + 1 := by
      rw [List.map_append, List.map_append, sumNat_append, sumNat_append,
        Netlist.map_numGates_shift]
      simp [sumNat, Gate.numGates, Netlist.numGates]
    show sumNat ((N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
        ++ [Gate.and (N₁.gates.length - 1)
              (N₁.gates.length + N₂.gates.length - 1)]).map Gate.numGates)
        ≤ (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂)
    rw [hnumEq]
    have hpos : 0 < n + 1 := Nat.succ_pos n
    have h₁' : (n + 1) ^ d₁ ≤ (n + 1) ^ (d₁ + d₂) :=
      Nat.pow_le_pow_right hpos (Nat.le_add_right d₁ d₂)
    have h₂' : (n + 1) ^ d₂ ≤ (n + 1) ^ (d₁ + d₂) :=
      Nat.pow_le_pow_right hpos (Nat.le_add_left d₂ d₁)
    have hm₁ : a₁ * (n + 1) ^ d₁ ≤ a₁ * (n + 1) ^ (d₁ + d₂) :=
      Nat.mul_le_mul_left a₁ h₁'
    have hm₂ : a₂ * (n + 1) ^ d₂ ≤ a₂ * (n + 1) ^ (d₁ + d₂) :=
      Nat.mul_le_mul_left a₂ h₂'
    have h1pow : 1 ≤ (n + 1) ^ (d₁ + d₂) := Nat.one_le_pow (d₁ + d₂) (n + 1) hpos
    have hs : N₁.numGates + N₂.numGates + 1
        ≤ (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1 := by
      have hsum : N₁.numGates + N₂.numGates ≤ a₁ * (n + 1) ^ (d₁ + d₂)
          + a₂ * (n + 1) ^ (d₁ + d₂) :=
        Nat.add_le_add (Nat.le_trans hnum₁ hm₁) (Nat.le_trans hnum₂ hm₂)
      calc N₁.numGates + N₂.numGates + 1
          ≤ (a₁ * (n + 1) ^ (d₁ + d₂) + a₂ * (n + 1) ^ (d₁ + d₂)) + 1 :=
            Nat.add_le_add_right hsum 1
        _ = (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1 := by rw [Nat.add_mul]
    have hfin : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1
        ≤ (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂) := by
      have hstep : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1
          ≤ (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + (n + 1) ^ (d₁ + d₂) :=
        Nat.add_le_add_left h1pow _
      have heq : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + (n + 1) ^ (d₁ + d₂)
          = (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂) := by
        rw [Nat.succ_mul]
      exact heq ▸ hstep
    exact Nat.le_trans hs hfin
  · show Netlist.WellFormedFrom 0 (N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
      ++ [Gate.and (N₁.gates.length - 1)
            (N₁.gates.length + N₂.gates.length - 1)])
    rw [Netlist.wellFormedFrom_append]
    refine ⟨?_, ?_⟩
    · rw [Netlist.wellFormedFrom_append]
      refine ⟨hwf₁, ?_⟩
      have := (Netlist.wellFormedFrom_map_shift N₂.gates N₁.gates.length 0).mpr hwf₂
      simpa using this
    · rw [List.length_append, List.length_map, Netlist.wellFormedFrom_singleton]
      show Gate.WellFormedAt
        (Gate.and (N₁.gates.length - 1)
          (N₁.gates.length + N₂.gates.length - 1))
        (0 + (N₁.gates.length + N₂.gates.length))
      simp only [Gate.WellFormedAt]
      have hp₁ : 0 < N₁.gates.length := List.length_pos_iff.mpr hne₁
      have hp₂ : 0 < N₂.gates.length := List.length_pos_iff.mpr hne₂
      omega
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact hinp₁ g hg
      · rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
        exact (Gate.inputsBelow_shift g' N₁.gates.length (n + 1)).mpr (hinp₂ g' hg')
    · simp only [List.mem_singleton] at hg
      subst hg
      exact trivial
  · intro x hx
    have h1 := hc₁ x hx
    have h2 := hc₂ x hx
    show (L₁ x ∧ L₂ x) ↔
      (⟨N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
        ++ [Gate.and (N₁.gates.length - 1)
              (N₁.gates.length + N₂.gates.length - 1)]⟩ : Netlist).eval (bitOf x) = true
    rw [eval_build_and N₁ N₂ (bitOf x) hne₁ hne₂]
    constructor
    · rintro ⟨p, q⟩
      rw [h1.mp p, h2.mp q]
      rfl
    · intro hboth
      rw [Bool.and_eq_true_iff] at hboth
      exact ⟨h1.mpr hboth.1, h2.mpr hboth.2⟩

/-- `PPoly` is closed under disjunction. -/
theorem PPoly_or {L₁ L₂ : Language} (h₁ : PPoly L₁) (h₂ : PPoly L₂) :
    PPoly (fun x => L₁ x ∨ L₂ x) := by
  obtain ⟨a₁, d₁, hF₁⟩ := h₁
  obtain ⟨a₂, d₂, hF₂⟩ := h₂
  refine ⟨a₁ + a₂ + 1, d₁ + d₂, fun n => ?_⟩
  obtain ⟨N₁, hne₁, hnum₁, hwf₁, hinp₁, hc₁⟩ := hF₁ n
  obtain ⟨N₂, hne₂, hnum₂, hwf₂, hinp₂, hc₂⟩ := hF₂ n
  refine ⟨⟨N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
      ++ [Gate.or (N₁.gates.length - 1)
            (N₁.gates.length + N₂.gates.length - 1)]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · have hnumEq : sumNat ((N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
        ++ [Gate.or (N₁.gates.length - 1)
              (N₁.gates.length + N₂.gates.length - 1)]).map Gate.numGates)
        = N₁.numGates + N₂.numGates + 1 := by
      rw [List.map_append, List.map_append, sumNat_append, sumNat_append,
        Netlist.map_numGates_shift]
      simp [sumNat, Gate.numGates, Netlist.numGates]
    show sumNat ((N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
        ++ [Gate.or (N₁.gates.length - 1)
              (N₁.gates.length + N₂.gates.length - 1)]).map Gate.numGates)
        ≤ (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂)
    rw [hnumEq]
    have hpos : 0 < n + 1 := Nat.succ_pos n
    have h₁' : (n + 1) ^ d₁ ≤ (n + 1) ^ (d₁ + d₂) :=
      Nat.pow_le_pow_right hpos (Nat.le_add_right d₁ d₂)
    have h₂' : (n + 1) ^ d₂ ≤ (n + 1) ^ (d₁ + d₂) :=
      Nat.pow_le_pow_right hpos (Nat.le_add_left d₂ d₁)
    have hm₁ : a₁ * (n + 1) ^ d₁ ≤ a₁ * (n + 1) ^ (d₁ + d₂) :=
      Nat.mul_le_mul_left a₁ h₁'
    have hm₂ : a₂ * (n + 1) ^ d₂ ≤ a₂ * (n + 1) ^ (d₁ + d₂) :=
      Nat.mul_le_mul_left a₂ h₂'
    have h1pow : 1 ≤ (n + 1) ^ (d₁ + d₂) := Nat.one_le_pow (d₁ + d₂) (n + 1) hpos
    have hs : N₁.numGates + N₂.numGates + 1
        ≤ (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1 := by
      have hsum : N₁.numGates + N₂.numGates ≤ a₁ * (n + 1) ^ (d₁ + d₂)
          + a₂ * (n + 1) ^ (d₁ + d₂) :=
        Nat.add_le_add (Nat.le_trans hnum₁ hm₁) (Nat.le_trans hnum₂ hm₂)
      calc N₁.numGates + N₂.numGates + 1
          ≤ (a₁ * (n + 1) ^ (d₁ + d₂) + a₂ * (n + 1) ^ (d₁ + d₂)) + 1 :=
            Nat.add_le_add_right hsum 1
        _ = (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1 := by rw [Nat.add_mul]
    have hfin : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1
        ≤ (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂) := by
      have hstep : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + 1
          ≤ (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + (n + 1) ^ (d₁ + d₂) :=
        Nat.add_le_add_left h1pow _
      have heq : (a₁ + a₂) * (n + 1) ^ (d₁ + d₂) + (n + 1) ^ (d₁ + d₂)
          = (a₁ + a₂ + 1) * (n + 1) ^ (d₁ + d₂) := by
        rw [Nat.succ_mul]
      exact heq ▸ hstep
    exact Nat.le_trans hs hfin
  · show Netlist.WellFormedFrom 0 (N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
      ++ [Gate.or (N₁.gates.length - 1)
            (N₁.gates.length + N₂.gates.length - 1)])
    rw [Netlist.wellFormedFrom_append]
    refine ⟨?_, ?_⟩
    · rw [Netlist.wellFormedFrom_append]
      refine ⟨hwf₁, ?_⟩
      have := (Netlist.wellFormedFrom_map_shift N₂.gates N₁.gates.length 0).mpr hwf₂
      simpa using this
    · rw [List.length_append, List.length_map, Netlist.wellFormedFrom_singleton]
      show Gate.WellFormedAt
        (Gate.or (N₁.gates.length - 1)
          (N₁.gates.length + N₂.gates.length - 1))
        (0 + (N₁.gates.length + N₂.gates.length))
      simp only [Gate.WellFormedAt]
      have hp₁ : 0 < N₁.gates.length := List.length_pos_iff.mpr hne₁
      have hp₂ : 0 < N₂.gates.length := List.length_pos_iff.mpr hne₂
      omega
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact hinp₁ g hg
      · rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
        exact (Gate.inputsBelow_shift g' N₁.gates.length (n + 1)).mpr (hinp₂ g' hg')
    · simp only [List.mem_singleton] at hg
      subst hg
      exact trivial
  · intro x hx
    have h1 := hc₁ x hx
    have h2 := hc₂ x hx
    show (L₁ x ∨ L₂ x) ↔
      (⟨N₁.gates ++ N₂.gates.map (Gate.shift N₁.gates.length)
        ++ [Gate.or (N₁.gates.length - 1)
              (N₁.gates.length + N₂.gates.length - 1)]⟩ : Netlist).eval (bitOf x) = true
    rw [eval_build_or N₁ N₂ (bitOf x) hne₁ hne₂]
    constructor
    · rintro (p | q)
      · rw [h1.mp p, Bool.or_eq_true_iff]; exact Or.inl rfl
      · rw [h2.mp q, Bool.or_eq_true_iff]; exact Or.inr rfl
    · intro hboth
      rw [Bool.or_eq_true_iff] at hboth
      rcases hboth with h | h
      · exact Or.inl (h1.mpr h)
      · exact Or.inr (h2.mpr h)

/-! ## The embedding P/formula ⊆ P/poly -/

/-- **Formula to netlist**: every polynomial-size formula family is a
polynomial-size netlist family, with the same gate count and the same value. -/
theorem PFormula_to_PPoly {L : Language} (h : PFormula L) : PPoly L := by
  obtain ⟨a, d, hF⟩ := h
  refine ⟨a, d, fun n => ?_⟩
  obtain ⟨C, hg, hr, hc⟩ := hF n
  exact ⟨ofCircuit C, ofCircuit_ne_nil C, by rw [ofCircuit_numGates]; exact hg,
    ofCircuit_wellFormed C, ofCircuit_inputsBelow C (n + 1) hr,
    fun x hx => by rw [ofCircuit_eval]; exact hc x hx⟩

/-! ## Non-vacuity: explicit netlist families -/

/-- One input gate decides `FirstBit` at every length. -/
theorem PPoly_firstBit : PPoly FirstBit := by
  refine ⟨1, 0, fun n => ?_⟩
  refine ⟨⟨[Gate.inp 0]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · show sumNat ([Gate.inp 0].map Gate.numGates) ≤ 1 * (n + 1) ^ 0
    simp [sumNat, Gate.numGates]
  · show Netlist.WellFormedFrom 0 [Gate.inp 0]
    rw [Netlist.wellFormedFrom_singleton]
    exact trivial
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    show (0 : Nat) < n + 1
    omega
  · intro x _
    show FirstBit x ↔ (⟨[Gate.inp 0]⟩ : Netlist).eval (bitOf x) = true
    rfl

/-- `AllBits` is in `PPoly`; via the embedding this also exercises the
translation of the `n + 2`-gate formula family `andAll`. -/
theorem PPoly_allBits : PPoly AllBits :=
  PFormula_to_PPoly PFormula_allBits

end PVNP

#print axioms PVNP.PPoly_compl
#print axioms PVNP.PPoly_and
#print axioms PVNP.PPoly_or
#print axioms PVNP.PPoly_firstBit
#print axioms PVNP.PPoly_allBits
#print axioms PVNP.PFormula_to_PPoly
#print axioms PVNP.ofCircuit_numGates
#print axioms PVNP.ofCircuit_eval
#print axioms PVNP.Netlist.evalList_length
