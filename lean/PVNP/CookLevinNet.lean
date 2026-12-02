/-
Cook–Levin for the netlist (DAG) circuit constructor.

The machine → circuit construction itself is `PVNP.PPTwoTape.tapeNetlist2`
(`polyTime2_to_PPoly`): a `PolyTime2` verifier's accepting run at a fixed
polynomial horizon becomes a netlist.  This file composes that netlist with the
verified Tseitin encoding `PVNP.TseitinNet.tseitinNet` into a complete
Cook–Levin reduction.

A point that has to be handled carefully: `tseitinNet N` leaves the *external
input variables* free (input `i` is variable `N.gates.length + i`).  Hence
`SAT (tseitinNet N)` alone means "there is some input assignment making `N`
accept", not "the netlist accepts on the intended input word".  Two equivalent
remedies are formalised here:

* pin the intended input bits with unit clauses (`pinInputs`, `pinnedCNF`), or
* substitute them by constants in the netlist (`Gate.fixInput`, `jointFixedNet`;
  and `Gate.fixPrefix`, `padFixedNet` when part of the inputs must stay free).

The second makes the literal statements `V x w = true ↔ SAT (tseitinNet (C x w))`
and `(∃ w, …) ↔ SAT (tseitinNet (Cpad x))` true with `C` a netlist.  The first
is what the bundled `CircVerifierNet` uses, since it keeps the witness variables
explicit.

Contents
--------
* `pinInputs`, `pinnedCNF`, `pinnedCNF_sat_iff` — input pinning by unit clauses.
* `tapeNetlist2_gates_ne`, `tapeNetlist2_inputsBelow'` — non-emptiness and the
  sharp input bound `n1 + n2` for `tapeNetlist2`.
* `jointNet`, `jointCNF`, `joint_sat_iff_acceptFn`, `joint_sat_iff` — item 1,
  pinned form; `jointFixedNet`, `joint_sat_iff_closed`, `joint_sat_iff_literal`
  — item 1, literal closed-netlist form.
* `joint_exists_sat_iff`, `joint_exists_sat_iff_literal` — item 2.
* `padNet`, `padCNF`, `padCNF_sat_iff`, `padded_sat_iff` — item 3, pinned form;
  `padFixedNet`, `padFixed_sat_iff`, `padded_sat_iff_closed`,
  `exists_padded_sat_iff_closed` — item 3, literal closed-netlist form, using
  the padding invariant `hpad`.
* `CircVerifierNet`, `CircVerifierNet.sat_iff`, `MachineToCircuitNet` — item 4.

No `sorry`, no new `axiom`, no `native_decide`.
-/
import PVNP.Complexity
import PVNP.CookLevin
import PVNP.TseitinNet
import PVNP.PPTwoTapeCircuit
import PVNP.MCSPDAG

namespace PVNP

open Tseitin
open TseitinNet
open PPTwoTape
open PPTapeCircuit.Expr

/-! ## Pinning the external inputs of a netlist CNF -/

/-- Unit clauses forcing external input `i` of `N` to the value `σ i`.
`tseitinNet N` gives input `i` the CNF variable `N.gates.length + i`. -/
def pinInputs (N : Netlist) (b : Nat) (σ : Nat → Bool) : CNF :=
  (List.range b).map (fun i => [Lit.mk (N.gates.length + i) (σ i)])

/-- `tseitinNet N` with the first `b` external inputs pinned to `σ`. -/
def pinnedCNF (N : Netlist) (b : Nat) (σ : Nat → Bool) : CNF :=
  tseitinNet N ++ pinInputs N b σ

theorem pinInputs_sat_iff (N : Netlist) (b : Nat) (σ s : Nat → Bool) :
    CNF.sat s (pinInputs N b σ) ↔ ∀ i, i < b → s (N.gates.length + i) = σ i := by
  unfold pinInputs
  constructor
  · intro h i hi
    have hc : [Lit.mk (N.gates.length + i) (σ i)] ∈
        (List.range b).map (fun i => [Lit.mk (N.gates.length + i) (σ i)]) := by
      rw [List.mem_map]
      exact ⟨i, by rw [List.mem_range]; exact hi, rfl⟩
    have hs := h _ hc
    rw [Clause.sat] at hs
    obtain ⟨l, hl, he⟩ := hs
    rw [List.mem_singleton] at hl
    subst hl
    simp only [Lit.eval] at he
    by_cases hσ : σ i
    · rw [ite_eq_left hσ] at he
      simpa [hσ] using he
    · rw [ite_eq_right hσ] at he
      have hfalse : s (N.gates.length + i) = false := by
        cases hb : s (N.gates.length + i) <;> simp [hb] at he ⊢
      rw [hfalse]
      simp [hσ]
  · intro h c hc
    rw [List.mem_map] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    rw [List.mem_range] at hi
    refine ⟨Lit.mk (N.gates.length + i) (σ i), by simp, ?_⟩
    simp only [Lit.eval, h i hi]
    cases σ i <;> rfl

/-- The canonical extension agrees with `σ` on all external inputs. -/
theorem netAssign_input (N : Netlist) (σ : Nat → Bool) (i : Nat) :
    netAssign N σ (N.gates.length + i) = σ i := by
  unfold netAssign
  rw [ite_eq_right (by omega)]
  congr 1
  omega

/-- Satisfiability of the pinned encoding: some assignment that agrees with
`σ` on the first `b` inputs makes the netlist accept. -/
theorem pinnedCNF_sat_iff (N : Netlist) (hne : N.gates ≠ []) (hwf : N.WellFormed)
    (b : Nat) (σ : Nat → Bool) :
    SAT (pinnedCNF N b σ) ↔
      ∃ τ : Nat → Bool, (∀ i, i < b → τ i = σ i) ∧ N.eval τ = true := by
  unfold pinnedCNF
  constructor
  · rintro ⟨s, hs⟩
    have hts : CNF.sat s (tseitinNet N) :=
      fun c hc => hs c (List.mem_append.mpr (Or.inl hc))
    have hpins : CNF.sat s (pinInputs N b σ) :=
      fun c hc => hs c (List.mem_append.mpr (Or.inr hc))
    refine ⟨fun i => s (N.gates.length + i), ?_, ?_⟩
    · intro i hi
      exact (pinInputs_sat_iff N b σ s).mp hpins i hi
    · exact tseitinNet_model_eval N hne hwf s hts
  · rintro ⟨τ, hagree, hev⟩
    refine ⟨netAssign N τ, ?_⟩
    intro c hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact (tseitinNet_sat N hne hwf τ).mpr hev c hc
    · exact (pinInputs_sat_iff N b σ (netAssign N τ)).mpr
        (fun i hi => by rw [netAssign_input]; exact hagree i hi) c hc

/-! ## Non-emptiness and a tight input bound for `tapeNetlist2` -/

theorem tapeNetlist2_gates_ne (M : Machine 2) (T n1 n2 : Nat) :
    (tapeNetlist2 M T n1 n2).gates ≠ [] := by
  intro h
  have hlen : (tapeNetlist2 M T n1 n2).gates.length = 0 := by rw [h]; rfl
  have hpos : 0 < (tapeNetlist2 M T n1 n2).gates.length := by
    unfold tapeNetlist2
    rw [List.length_append, List.length_append, initGates2_length]
    unfold regCount2
    have hQ := M.start.isLt
    omega
  omega

/-- The sharper input bound `n1 + n2` (the library states `n1 + n2 + 1`). -/
theorem tapeNetlist2_inputsBelow' (M : Machine 2) (T n1 n2 : Nat) :
    (tapeNetlist2 M T n1 n2).inputsBelow (n1 + n2) := by
  intro g hg
  unfold tapeNetlist2 at hg
  rw [List.mem_append] at hg
  rcases hg with hg | hg
  · rw [List.mem_append] at hg
    rcases hg with hg | hg
    · exact initGates2_inputsBelow M T (n1 + n2) g hg
    · exact buildLayers2_inputsBelow M T n1 n2 T (regCount2 M.Q T) (initOuts2 M T)
        (n1 + n2) (by omega) (by omega) g hg
  · unfold acceptGates2 at hg
    exact emitEnv_inputsBelow (acceptExpr2 M T) (buildAll2 M T n1 n2).2
      (regCount2 M.Q T + (buildAll2 M T n1 n2).1.length) (n1 + n2)
      (fun i hi => acceptExpr2_hasInpLt M T (n1 + n2) i hi) g hg

/-! ## Bit-of-append helpers -/

theorem bitOf_append_left (x w : BinStr) (i : Nat) (hi : i < x.length) :
    bitOf (x ++ w) i = bitOf x i := by
  rw [bitOf_eq_getD, bitOf_eq_getD, getD_append_left hi]

theorem bitOf_append_right (x w : BinStr) (i : Nat) :
    bitOf (x ++ w) (x.length + i) = bitOf w i := by
  rw [bitOf_eq_getD, bitOf_eq_getD, getD_append_right]

theorem bitOf_append_right' (x w : BinStr) (j : Nat) (hj : x.length ≤ j) :
    bitOf (x ++ w) j = bitOf w (j - x.length) := by
  rw [show j = x.length + (j - x.length) from by omega, bitOf_append_right]
  congr 1
  omega

/-! ## Item 1: the joint reduction -/

/-- The fixed polynomial horizon of the joint netlist. -/
def jointHorizon (c deg : Nat) (x w : BinStr) : Nat :=
  c * ((x.length + w.length) + 1) ^ deg

/-- The joint netlist `C x w`. -/
def jointNet (M : Machine 2) (c deg : Nat) (x w : BinStr) : Netlist :=
  tapeNetlist2 M (jointHorizon c deg x w) x.length w.length

/-- The two-input start tuple `(x, w)`. -/
def pairArgs (x w : BinStr) : Fin 2 → BinStr := fun i => if i = 0 then x else w

theorem pairArgs_zero (x w : BinStr) : pairArgs x w 0 = x := by simp [pairArgs]

theorem pairArgs_one (x w : BinStr) : pairArgs x w 1 = w := by simp [pairArgs]

/-- The machine's acceptance bit at the fixed horizon. -/
def acceptFn (M : Machine 2) (c deg : Nat) (x w : BinStr) : Bool :=
  M.accept (run M (jointHorizon c deg x w) (startCfg M (pairArgs x w))).state

/-- The pinned CNF of the joint netlist. -/
def jointCNF (M : Machine 2) (c deg : Nat) (x w : BinStr) : CNF :=
  pinnedCNF (jointNet M c deg x w) (x.length + w.length + 1) (bitOf (x ++ w))

theorem jointNet_gates_ne (M : Machine 2) (c deg : Nat) (x w : BinStr) :
    (jointNet M c deg x w).gates ≠ [] :=
  tapeNetlist2_gates_ne M _ _ _

/-- The joint netlist, evaluated on the intended input word, outputs the
machine's acceptance bit at the fixed horizon. -/
theorem jointNet_eval (M : Machine 2) (c deg : Nat) (x w : BinStr) :
    (jointNet M c deg x w).eval (bitOf (x ++ w)) = acceptFn M c deg x w := by
  unfold jointNet acceptFn jointHorizon
  have h := tapeNetlist2_eval_startCfg M (c * ((x.length + w.length) + 1) ^ deg)
    x.length w.length (pairArgs x w)
    (by rw [pairArgs_zero]) (by rw [pairArgs_one])
  rw [pairArgs_zero, pairArgs_one] at h
  exact h

/-- **Fixed-horizon correctness.**  If the absorbing machine halts within the
polynomial bound and outputs `V`, then its acceptance bit at the (possibly
larger) fixed horizon `c * (|x| + |w| + 1) ^ deg` is `V x w`. -/
theorem acceptFn_eq (M : Machine 2) (V : BinStr → BinStr → Bool) (c deg : Nat)
    (habs : Absorbing M)
    (hbound : ∀ args : Fin 2 → BinStr, ∃ t : Nat,
      t ≤ c * (((args 0).length + (args 1).length) + 1) ^ deg ∧
      M.isHalt (run M t (startCfg M args)).state = true ∧
      M.accept (run M t (startCfg M args)).state = V (args 0) (args 1))
    (x w : BinStr) : acceptFn M c deg x w = V x w := by
  obtain ⟨t, htle, hhalt, hacc⟩ := hbound (pairArgs x w)
  have hlen : ((pairArgs x w 0).length + (pairArgs x w 1).length)
      = x.length + w.length := by
    rw [pairArgs_zero, pairArgs_one]
  have htleT : t ≤ c * ((x.length + w.length) + 1) ^ deg := by
    have hh := htle
    rw [hlen] at hh
    exact hh
  have hTsplit : c * ((x.length + w.length) + 1) ^ deg
      = t + (c * ((x.length + w.length) + 1) ^ deg - t) :=
    (Nat.add_sub_of_le htleT).symm
  unfold acceptFn jointHorizon
  rw [hTsplit]
  rw [Absorbing.accept_stable habs (startCfg M (pairArgs x w)) t hhalt
        (c * ((x.length + w.length) + 1) ^ deg - t)]
  rw [pairArgs_zero, pairArgs_one] at hacc
  exact hacc

/-- **Item 1 (machine form).**  The machine's fixed-horizon acceptance bit is
equivalent to satisfiability of the pinned joint encoding. -/
theorem joint_sat_iff_acceptFn (M : Machine 2) (c deg : Nat) (x w : BinStr) :
    acceptFn M c deg x w = true ↔ SAT (jointCNF M c deg x w) := by
  have hne := jointNet_gates_ne M c deg x w
  have hwf := tapeNetlist2_wellFormed M (jointHorizon c deg x w) x.length w.length
  constructor
  · intro hv
    show SAT (pinnedCNF (jointNet M c deg x w) (x.length + w.length + 1) (bitOf (x ++ w)))
    exact (pinnedCNF_sat_iff (jointNet M c deg x w) hne hwf
      (x.length + w.length + 1) (bitOf (x ++ w))).mpr
      ⟨bitOf (x ++ w), (fun _ _ => rfl), by rw [jointNet_eval, hv]⟩
  · rintro hs
    have hs' : SAT (pinnedCNF (jointNet M c deg x w) (x.length + w.length + 1) (bitOf (x ++ w))) := hs
    obtain ⟨τ, hagree, hev⟩ :=
      (pinnedCNF_sat_iff (jointNet M c deg x w) hne hwf
        (x.length + w.length + 1) (bitOf (x ++ w))).mp hs'
    have hinp : (jointNet M c deg x w).inputsBelow (x.length + w.length + 1) :=
      tapeNetlist2_inputsBelow M _ _ _
    have hext : (jointNet M c deg x w).eval (bitOf (x ++ w))
        = (jointNet M c deg x w).eval τ :=
      Netlist.eval_ext_lt _ _ hinp _ _ (fun j hj => (hagree j hj).symm)
    rw [jointNet_eval] at hext
    rw [hext]
    exact hev

/-- **Item 1 (verifier form).**  For a polynomial-time verifier `V` there is a
CNF family on pairs `(x, w)` that is satisfiable exactly when `V x w = true`.
The family is `pinnedCNF` of `tapeNetlist2`; the unit clauses are recorded in
`pinnedCNF` and are exactly the input word `x ++ w`. -/
theorem joint_sat_iff (V : BinStr → BinStr → Bool) (h : PolyTime2 V) :
    ∃ C : BinStr → BinStr → CNF, ∀ x w, V x w = true ↔ SAT (C x w) := by
  obtain ⟨M, deg, c, habs, hbound⟩ := h
  exact ⟨jointCNF M c deg, fun x w => by
    rw [← acceptFn_eq M V c deg habs hbound x w]
    exact joint_sat_iff_acceptFn M c deg x w⟩

/-! ## Item 2: the existential-witness form -/

/-- **Item 2.**  Existential witnesses distribute over the pointwise
equivalence of item 1. -/
theorem joint_exists_sat_iff (V : BinStr → BinStr → Bool) (h : PolyTime2 V)
    (B : BinStr → Nat) :
    ∃ C : BinStr → BinStr → CNF, ∀ x : BinStr,
      ((∃ w : BinStr, w.length ≤ B x ∧ V x w = true) ↔
       ∃ w : BinStr, w.length ≤ B x ∧ SAT (C x w)) := by
  obtain ⟨C, hC⟩ := joint_sat_iff V h
  refine ⟨C, fun x => ?_⟩
  constructor
  · rintro ⟨w, hw, hv⟩
    exact ⟨w, hw, (hC x w).mp hv⟩
  · rintro ⟨w, hw, hs⟩
    exact ⟨w, hw, (hC x w).mpr hs⟩


/-! ## Item 3: the padded, `x`-only form -/

/-- The fixed polynomial horizon of the padded netlist. -/
def padHorizon (c deg : Nat) (B : BinStr → Nat) (x : BinStr) : Nat :=
  c * ((x.length + B x) + 1) ^ deg

/-- The padded netlist: input tape 1 holds `x`, input tape 2 has `B x` cells
available for the witness. -/
def padNet (M : Machine 2) (c deg : Nat) (B : BinStr → Nat) (x : BinStr) : Netlist :=
  tapeNetlist2 M (padHorizon c deg B x) x.length (B x)

/-- Only the `x`-block is pinned; the `B x` witness variables stay free. -/
def padCNF (M : Machine 2) (c deg : Nat) (B : BinStr → Nat) (x : BinStr) : CNF :=
  pinnedCNF (padNet M c deg B x) x.length (bitOf x)

/-- Read `m` bits of `τ` starting at position `n`. -/
def shiftDecode (τ : Nat → Bool) (n m : Nat) : BinStr :=
  (List.range m).map (fun j => τ (n + j))

theorem shiftDecode_length (τ : Nat → Bool) (n m : Nat) :
    (shiftDecode τ n m).length = m := by
  simp [shiftDecode]

theorem shiftDecode_getD (τ : Nat → Bool) (n m j : Nat) (hj : j < m) :
    (shiftDecode τ n m).getD j false = τ (n + j) := by
  unfold shiftDecode
  rw [PPTapeCircuit.Expr.range_map_getD]
  simp [hj]

theorem padNet_gates_ne (M : Machine 2) (c deg : Nat) (B : BinStr → Nat) (x : BinStr) :
    (padNet M c deg B x).gates ≠ [] :=
  tapeNetlist2_gates_ne M _ _ _

/-- Evaluation of the padded netlist on a length-`B x` witness. -/
theorem padNet_eval_bitOf (M : Machine 2) (c deg : Nat) (B : BinStr → Nat)
    (x w : BinStr) (hw : w.length = B x) :
    (padNet M c deg B x).eval (bitOf (x ++ w)) = acceptFn M c deg x w := by
  unfold padNet acceptFn padHorizon jointHorizon
  have h := tapeNetlist2_eval_startCfg M (c * ((x.length + B x) + 1) ^ deg)
    x.length (B x) (pairArgs x w)
    (by rw [pairArgs_zero]) (by rw [pairArgs_one, hw])
  rw [hw]
  rw [pairArgs_zero, pairArgs_one] at h
  exact h

/-- **Item 3, netlist form.**  Satisfiability of the padded encoding is
equivalent to the existence of an accepting witness of length exactly `B x`. -/
theorem padCNF_sat_iff (M : Machine 2) (c deg : Nat) (B : BinStr → Nat) (x : BinStr) :
    SAT (padCNF M c deg B x) ↔
      ∃ w : BinStr, w.length = B x ∧ acceptFn M c deg x w = true := by
  have hne := padNet_gates_ne M c deg B x
  have hwf := tapeNetlist2_wellFormed M (padHorizon c deg B x) x.length (B x)
  constructor
  · intro hs
    have hs' : SAT (pinnedCNF (padNet M c deg B x) x.length (bitOf x)) := hs
    obtain ⟨τ, hagree, hev⟩ :=
      (pinnedCNF_sat_iff (padNet M c deg B x) hne hwf x.length (bitOf x)).mp hs'
    refine ⟨shiftDecode τ x.length (B x), shiftDecode_length τ x.length (B x), ?_⟩
    have hbit : (padNet M c deg B x).eval (bitOf (x ++ shiftDecode τ x.length (B x)))
        = (padNet M c deg B x).eval τ := by
      apply Netlist.eval_ext_lt _ (x.length + B x)
        (tapeNetlist2_inputsBelow' M _ _ _) _ _
      intro j hj
      by_cases hjx : j < x.length
      · rw [bitOf_append_left x _ j hjx]
        exact (hagree j hjx).symm
      · have hj' : j - x.length < B x := by omega
        have hjeq : j = x.length + (j - x.length) := by omega
        rw [hjeq, bitOf_append_right, bitOf_eq_getD,
          shiftDecode_getD τ x.length (B x) (j - x.length) hj']
    rw [← padNet_eval_bitOf M c deg B x (shiftDecode τ x.length (B x))
      (shiftDecode_length τ x.length (B x))]
    rw [hbit]
    exact hev
  · rintro ⟨w, hw, hv⟩
    exact (pinnedCNF_sat_iff (padNet M c deg B x) hne hwf x.length (bitOf x)).mpr
      ⟨bitOf (x ++ w), (fun i hi => bitOf_append_left x w i hi),
        by rw [padNet_eval_bitOf M c deg B x w hw, hv]⟩

/-- **Item 3 (verifier form).**  Under the padding hypothesis `hpad` (the
verifier ignores trailing padding), the `x`-only CNF `padCNF` is satisfiable
exactly when some witness of length `≤ B x` is accepted. -/
theorem padded_sat_iff (V : BinStr → BinStr → Bool) (M : Machine 2) (c deg : Nat)
    (habs : Absorbing M)
    (hbound : ∀ args : Fin 2 → BinStr, ∃ t : Nat,
      t ≤ c * (((args 0).length + (args 1).length) + 1) ^ deg ∧
      M.isHalt (run M t (startCfg M args)).state = true ∧
      M.accept (run M t (startCfg M args)).state = V (args 0) (args 1))
    (B : BinStr → Nat)
    (hpad : ∀ x w pad : BinStr, w.length ≤ B x → V x (w ++ pad) = V x w)
    (x : BinStr) :
    (∃ w : BinStr, w.length ≤ B x ∧ V x w = true)
      ↔ SAT (padCNF M c deg B x) := by
  have hV : ∀ x w, V x w = acceptFn M c deg x w :=
    fun x w => (acceptFn_eq M V c deg habs hbound x w).symm
  rw [padCNF_sat_iff M c deg B x]
  constructor
  · rintro ⟨w, hle, hv⟩
    refine ⟨w ++ List.replicate (B x - w.length) false, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate]; omega
    · rw [← hV x (w ++ List.replicate (B x - w.length) false), hpad x w _ hle, hv]
  · rintro ⟨w, hw, hv⟩
    exact ⟨w, by omega, by rw [hV x w]; exact hv⟩

/-- **Item 3 (capstone).**  For a polynomial-time verifier that ignores
trailing padding, there is an `x`-only CNF family whose satisfiability is
exactly the existential witness condition. -/
theorem exists_padded_sat_iff (V : BinStr → BinStr → Bool) (h : PolyTime2 V)
    (B : BinStr → Nat)
    (hpad : ∀ x w pad : BinStr, w.length ≤ B x → V x (w ++ pad) = V x w) :
    ∃ C : BinStr → CNF, ∀ x : BinStr,
      ((∃ w : BinStr, w.length ≤ B x ∧ V x w = true) ↔ SAT (C x)) := by
  obtain ⟨M, deg, c, habs, hbound⟩ := h
  exact ⟨padCNF M c deg B,
    fun x => padded_sat_iff V M c deg habs hbound B hpad x⟩

/-! ## Item 4: a netlist circuit verifier and `MachineToCircuitNet` -/

/-- A verifier presented by a netlist family.  `netlist x w` is the circuit for
the pair `(x, w)`, `cnf x w` its pinned Tseitin encoding, and the fields record
well-formedness, the input bound, a polynomial gate bound, and correctness on
the intended input word. -/
structure CircVerifierNet where
  V : BinStr → BinStr → Bool
  netlist : BinStr → BinStr → Netlist
  cnf : BinStr → BinStr → CNF
  wellFormed : ∀ x w, (netlist x w).WellFormed
  nonempty : ∀ x w, (netlist x w).gates ≠ []
  inputsBelow : ∀ x w, (netlist x w).inputsBelow (x.length + w.length + 1)
  gates_poly : ∃ a d : Nat, ∀ x w,
    (netlist x w).numGates ≤ a * (((x.length + w.length) + 1)) ^ d
  correct : ∀ x w, (netlist x w).eval (bitOf (x ++ w)) = V x w
  cnf_eq : ∀ x w, cnf x w
    = pinnedCNF (netlist x w) (x.length + w.length + 1) (bitOf (x ++ w))

namespace CircVerifierNet

/-- The encoded CNF is satisfiable exactly when the verifier accepts. -/
theorem sat_iff (cv : CircVerifierNet) (x w : BinStr) :
    cv.V x w = true ↔ SAT (cv.cnf x w) := by
  rw [cv.cnf_eq x w]
  constructor
  · intro hv
    exact (pinnedCNF_sat_iff (cv.netlist x w) (cv.nonempty x w) (cv.wellFormed x w)
      (x.length + w.length + 1) (bitOf (x ++ w))).mpr
      ⟨bitOf (x ++ w), (fun _ _ => rfl), by rw [cv.correct x w]; exact hv⟩
  · rintro hs
    obtain ⟨τ, hagree, hev⟩ :=
      (pinnedCNF_sat_iff (cv.netlist x w) (cv.nonempty x w) (cv.wellFormed x w)
        (x.length + w.length + 1) (bitOf (x ++ w))).mp hs
    have hext : (cv.netlist x w).eval (bitOf (x ++ w)) = (cv.netlist x w).eval τ :=
      Netlist.eval_ext_lt _ _ (cv.inputsBelow x w) _ _ (fun j hj => (hagree j hj).symm)
    rw [cv.correct x w] at hext
    rw [hext]
    exact hev

end CircVerifierNet

/-- **Item 4.**  Every polynomial-time two-argument verifier is computed by a
netlist family whose pinned Tseitin encoding is satisfiable exactly on
acceptance. -/
theorem MachineToCircuitNet (V : BinStr → BinStr → Bool) (h : PolyTime2 V) :
    ∃ cv : CircVerifierNet,
      (∀ x w, cv.V x w = V x w) ∧
      (∀ x w, V x w = true ↔ SAT (cv.cnf x w)) := by
  obtain ⟨M, deg, c, habs, hbound⟩ := h
  obtain ⟨a, d, hsize⟩ := tapeNetlist2_numGates_poly M c deg
  refine ⟨{
    V := acceptFn M c deg
    netlist := jointNet M c deg
    cnf := jointCNF M c deg
    wellFormed := fun x w => tapeNetlist2_wellFormed M _ _ _
    nonempty := fun x w => jointNet_gates_ne M c deg x w
    inputsBelow := fun x w => tapeNetlist2_inputsBelow M _ _ _
    gates_poly := ⟨a, d, fun x w => hsize x.length w.length⟩
    correct := fun x w => jointNet_eval M c deg x w
    cnf_eq := fun x w => rfl }, ?_, ?_⟩
  · intro x w
    exact acceptFn_eq M V c deg habs hbound x w
  · intro x w
    rw [← acceptFn_eq M V c deg habs hbound x w]
    show acceptFn M c deg x w = true ↔ SAT (jointCNF M c deg x w)
    exact joint_sat_iff_acceptFn M c deg x w

/-! ## Item 1, closed-netlist form (`SAT (tseitinNet (C x w))` literally)

Substituting constants for the external inputs turns the joint netlist into a
netlist with no free inputs.  For that netlist `SAT (tseitinNet ·)` needs no
pinning and says exactly "the netlist evaluates to true". -/

namespace Gate

/-- Replace every input leaf by the constant `bs i`. -/
def fixInput (bs : Nat → Bool) : Gate → Gate
  | Gate.inp i => Gate.const (bs i)
  | Gate.const b => Gate.const b
  | Gate.and a b => Gate.and a b
  | Gate.or a b => Gate.or a b
  | Gate.not a => Gate.not a

theorem eval_fixInput (bs : Nat → Bool) (vals : List Bool) (σ : Nat → Bool) (g : Gate) :
    Gate.eval vals σ (Gate.fixInput bs g) = Gate.eval vals bs g := by
  cases g <;> rfl

theorem wellFormedAt_fixInput (bs : Nat → Bool) (g : Gate) (k : Nat) :
    (Gate.fixInput bs g).WellFormedAt k ↔ g.WellFormedAt k := by
  cases g <;> simp [Gate.fixInput, Gate.WellFormedAt]

end Gate

namespace Netlist

def fixInput (bs : Nat → Bool) (N : Netlist) : Netlist :=
  ⟨N.gates.map (Gate.fixInput bs)⟩

theorem evalListAux_fixInput (bs : Nat → Bool) (gs : List Gate) (vals : List Bool)
    (σ : Nat → Bool) :
    Netlist.evalListAux (gs.map (Gate.fixInput bs)) vals σ
      = Netlist.evalListAux gs vals bs := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, Netlist.evalListAux]
      rw [Gate.eval_fixInput]
      exact ih (vals ++ [Gate.eval vals bs g])

theorem eval_fixInput (bs : Nat → Bool) (N : Netlist) (σ : Nat → Bool) :
    (N.fixInput bs).eval σ = N.eval bs := by
  show (Netlist.evalListAux (N.gates.map (Gate.fixInput bs)) [] σ).getD
        ((N.gates.map (Gate.fixInput bs)).length - 1) false
      = (Netlist.evalListAux N.gates [] bs).getD (N.gates.length - 1) false
  rw [Netlist.evalListAux_fixInput, List.length_map]

theorem wellFormedFrom_fixInput (bs : Nat → Bool) :
    ∀ (k : Nat) (gs : List Gate),
      Netlist.WellFormedFrom k gs → Netlist.WellFormedFrom k (gs.map (Gate.fixInput bs)) := by
  intro k gs
  induction gs generalizing k with
  | nil => intro _; trivial
  | cons g gs ih =>
      intro h
      obtain ⟨h0, hs⟩ := h
      refine ⟨?_, ih (k + 1) hs⟩
      simpa [Gate.wellFormedAt_fixInput] using h0

theorem wellFormed_fixInput (bs : Nat → Bool) (N : Netlist) (h : N.WellFormed) :
    (N.fixInput bs).WellFormed := by
  unfold Netlist.WellFormed at *
  exact Netlist.wellFormedFrom_fixInput bs 0 N.gates h

theorem gates_fixInput_ne (bs : Nat → Bool) (N : Netlist) (h : N.gates ≠ []) :
    (N.fixInput bs).gates ≠ [] := by
  intro hnil
  apply h
  have hm : N.gates.map (Gate.fixInput bs) = [] := hnil
  rwa [List.map_eq_nil_iff] at hm

end Netlist

/-- The joint netlist with the input word `x ++ w` substituted as constants. -/
def jointFixedNet (M : Machine 2) (c deg : Nat) (x w : BinStr) : Netlist :=
  (jointNet M c deg x w).fixInput (bitOf (x ++ w))

theorem jointFixedNet_eval (M : Machine 2) (c deg : Nat) (x w : BinStr)
    (σ : Nat → Bool) :
    (jointFixedNet M c deg x w).eval σ = acceptFn M c deg x w := by
  unfold jointFixedNet
  rw [Netlist.eval_fixInput, jointNet_eval]

theorem jointFixedNet_wellFormed (M : Machine 2) (c deg : Nat) (x w : BinStr) :
    (jointFixedNet M c deg x w).WellFormed :=
  Netlist.wellFormed_fixInput _ _
    (tapeNetlist2_wellFormed M (jointHorizon c deg x w) x.length w.length)

theorem jointFixedNet_gates_ne (M : Machine 2) (c deg : Nat) (x w : BinStr) :
    (jointFixedNet M c deg x w).gates ≠ [] :=
  Netlist.gates_fixInput_ne _ _ (jointNet_gates_ne M c deg x w)

/-- **Item 1, literal netlist form.**  The closed netlist `C x w` (all inputs
substituted by the word `x ++ w`) satisfies `V x w = true` iff its Tseitin
encoding is satisfiable, with no pinning clauses. -/
theorem joint_sat_iff_closed (M : Machine 2) (c deg : Nat) (x w : BinStr) :
    acceptFn M c deg x w = true ↔ SAT (tseitinNet (jointFixedNet M c deg x w)) := by
  have hne := jointFixedNet_gates_ne M c deg x w
  have hwf := jointFixedNet_wellFormed M c deg x w
  constructor
  · intro hv
    exact ⟨netAssign (jointFixedNet M c deg x w) (fun _ => false),
      (tseitinNet_sat (jointFixedNet M c deg x w) hne hwf (fun _ => false)).mpr
        (by rw [jointFixedNet_eval, hv])⟩
  · rintro ⟨s, hs⟩
    have hev := tseitinNet_model_eval (jointFixedNet M c deg x w) hne hwf s hs
    rw [jointFixedNet_eval] at hev
    exact hev

/-- **Item 1 (literal, verifier form).** -/
theorem joint_sat_iff_literal (V : BinStr → BinStr → Bool) (h : PolyTime2 V) :
    ∃ C : BinStr → BinStr → Netlist,
      ∀ x w, V x w = true ↔ SAT (tseitinNet (C x w)) := by
  obtain ⟨M, deg, c, habs, hbound⟩ := h
  exact ⟨jointFixedNet M c deg, fun x w => by
    rw [← acceptFn_eq M V c deg habs hbound x w]
    exact joint_sat_iff_closed M c deg x w⟩

/-- **Item 2 (literal netlist form).** -/
theorem joint_exists_sat_iff_literal (V : BinStr → BinStr → Bool) (h : PolyTime2 V)
    (B : BinStr → Nat) :
    ∃ C : BinStr → BinStr → Netlist, ∀ x : BinStr,
      ((∃ w : BinStr, w.length ≤ B x ∧ V x w = true) ↔
       ∃ w : BinStr, w.length ≤ B x ∧ SAT (tseitinNet (C x w))) := by
  obtain ⟨C, hC⟩ := joint_sat_iff_literal V h
  refine ⟨C, fun x => ?_⟩
  constructor
  · rintro ⟨w, hw, hv⟩
    exact ⟨w, hw, (hC x w).mp hv⟩
  · rintro ⟨w, hw, hs⟩
    exact ⟨w, hw, (hC x w).mpr hs⟩

/-! ## Item 3, closed-netlist form (`SAT (tseitinNet (Cpad x))` literally) -/

namespace Gate

/-- Fix the first `n` inputs to `bs` and shift the remaining inputs down by
`n`, freeing them. -/
def fixPrefix (bs : Nat → Bool) (n : Nat) : Gate → Gate
  | Gate.inp i => if i < n then Gate.const (bs i) else Gate.inp (i - n)
  | Gate.const b => Gate.const b
  | Gate.and a b => Gate.and a b
  | Gate.or a b => Gate.or a b
  | Gate.not a => Gate.not a

theorem eval_fixPrefix (bs : Nat → Bool) (n : Nat) (vals : List Bool)
    (σ : Nat → Bool) (g : Gate) :
    Gate.eval vals σ (Gate.fixPrefix bs n g)
      = Gate.eval vals (fun i => if i < n then bs i else σ (i - n)) g := by
  cases g with
  | inp i => by_cases hi : i < n <;> simp [Gate.fixPrefix, Gate.eval, hi]
  | const b => rfl
  | and a b => rfl
  | or a b => rfl
  | not a => rfl

theorem wellFormedAt_fixPrefix (bs : Nat → Bool) (n : Nat) (g : Gate) (k : Nat) :
    (Gate.fixPrefix bs n g).WellFormedAt k ↔ g.WellFormedAt k := by
  cases g with
  | inp i => by_cases hi : i < n <;> simp [Gate.fixPrefix, Gate.WellFormedAt, hi]
  | const b => simp [Gate.fixPrefix, Gate.WellFormedAt]
  | and a b => simp [Gate.fixPrefix, Gate.WellFormedAt]
  | or a b => simp [Gate.fixPrefix, Gate.WellFormedAt]
  | not a => simp [Gate.fixPrefix, Gate.WellFormedAt]

end Gate

namespace Netlist

def fixPrefix (bs : Nat → Bool) (n : Nat) (N : Netlist) : Netlist :=
  ⟨N.gates.map (Gate.fixPrefix bs n)⟩

theorem evalListAux_fixPrefix (bs : Nat → Bool) (n : Nat) (gs : List Gate)
    (vals : List Bool) (σ : Nat → Bool) :
    Netlist.evalListAux (gs.map (Gate.fixPrefix bs n)) vals σ
      = Netlist.evalListAux gs vals (fun i => if i < n then bs i else σ (i - n)) := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, Netlist.evalListAux]
      rw [Gate.eval_fixPrefix]
      exact ih (vals ++ [Gate.eval vals
        (fun i => if i < n then bs i else σ (i - n)) g])

theorem eval_fixPrefix (bs : Nat → Bool) (n : Nat) (N : Netlist) (σ : Nat → Bool) :
    (N.fixPrefix bs n).eval σ
      = N.eval (fun i => if i < n then bs i else σ (i - n)) := by
  show (Netlist.evalListAux (N.gates.map (Gate.fixPrefix bs n)) [] σ).getD
        ((N.gates.map (Gate.fixPrefix bs n)).length - 1) false
      = (Netlist.evalListAux N.gates [] (fun i => if i < n then bs i else σ (i - n))).getD
          (N.gates.length - 1) false
  rw [Netlist.evalListAux_fixPrefix, List.length_map]

theorem wellFormedFrom_fixPrefix (bs : Nat → Bool) (n : Nat) :
    ∀ (k : Nat) (gs : List Gate),
      Netlist.WellFormedFrom k gs
        → Netlist.WellFormedFrom k (gs.map (Gate.fixPrefix bs n)) := by
  intro k gs
  induction gs generalizing k with
  | nil => intro _; trivial
  | cons g gs ih =>
      intro h
      obtain ⟨h0, hs⟩ := h
      refine ⟨?_, ih (k + 1) hs⟩
      simpa [Gate.wellFormedAt_fixPrefix] using h0

theorem wellFormed_fixPrefix (bs : Nat → Bool) (n : Nat) (N : Netlist)
    (h : N.WellFormed) : (N.fixPrefix bs n).WellFormed := by
  unfold Netlist.WellFormed at *
  exact Netlist.wellFormedFrom_fixPrefix bs n 0 N.gates h

theorem gates_fixPrefix_ne (bs : Nat → Bool) (n : Nat) (N : Netlist)
    (h : N.gates ≠ []) : (N.fixPrefix bs n).gates ≠ [] := by
  intro hnil
  apply h
  have hm : N.gates.map (Gate.fixPrefix bs n) = [] := hnil
  rwa [List.map_eq_nil_iff] at hm

end Netlist

/-- Read the first `n` bits of an assignment as a word. -/
theorem decode_getD (σ : Nat → Bool) (n j : Nat) (hj : j < n) :
    (decode σ n).getD j false = σ j := by
  unfold decode
  rw [PPTapeCircuit.Expr.range_map_getD]
  simp [hj]

/-- The padded netlist with the `x`-block substituted as constants and the
witness block shifted to the free inputs `0, …, B x - 1`. -/
def padFixedNet (M : Machine 2) (c deg : Nat) (B : BinStr → Nat) (x : BinStr) : Netlist :=
  (padNet M c deg B x).fixPrefix (bitOf x) x.length

theorem padFixedNet_eval (M : Machine 2) (c deg : Nat) (B : BinStr → Nat) (x : BinStr)
    (σ : Nat → Bool) :
    (padFixedNet M c deg B x).eval σ
      = (padNet M c deg B x).eval
          (fun i => if i < x.length then bitOf x i else σ (i - x.length)) := by
  unfold padFixedNet
  rw [Netlist.eval_fixPrefix]

theorem padFixedNet_wellFormed (M : Machine 2) (c deg : Nat) (B : BinStr → Nat)
    (x : BinStr) : (padFixedNet M c deg B x).WellFormed :=
  Netlist.wellFormed_fixPrefix _ _ _
    (tapeNetlist2_wellFormed M (padHorizon c deg B x) x.length (B x))

theorem padFixedNet_gates_ne (M : Machine 2) (c deg : Nat) (B : BinStr → Nat)
    (x : BinStr) : (padFixedNet M c deg B x).gates ≠ [] :=
  Netlist.gates_fixPrefix_ne _ _ _ (padNet_gates_ne M c deg B x)

/-- **Item 3, literal netlist form.**  The `x`-only closed-prefix netlist has
the same satisfiability as the pinned encoding: an accepting length-`B x`
witness exists. -/
theorem padFixed_sat_iff (M : Machine 2) (c deg : Nat) (B : BinStr → Nat) (x : BinStr) :
    SAT (tseitinNet (padFixedNet M c deg B x)) ↔
      ∃ w : BinStr, w.length = B x ∧ acceptFn M c deg x w = true := by
  have hne := padFixedNet_gates_ne M c deg B x
  have hwf := padFixedNet_wellFormed M c deg B x
  constructor
  · rintro ⟨s, hs⟩
    have hev := tseitinNet_model_eval (padFixedNet M c deg B x) hne hwf s hs
    rw [padFixedNet_eval] at hev
    refine ⟨decode (fun j => s ((padFixedNet M c deg B x).gates.length + j)) (B x),
      decode_length _ _, ?_⟩
    have hbit : (padNet M c deg B x).eval
          (fun i => if i < x.length then bitOf x i
            else s ((padFixedNet M c deg B x).gates.length + (i - x.length)))
        = (padNet M c deg B x).eval
            (bitOf (x ++ decode (fun j => s ((padFixedNet M c deg B x).gates.length + j)) (B x))) := by
      apply Netlist.eval_ext_lt _ (x.length + B x)
        (tapeNetlist2_inputsBelow' M _ _ _) _ _
      intro j hj
      by_cases hjx : j < x.length
      · rw [ite_eq_left hjx, bitOf_append_left x _ j hjx]
      · rw [ite_eq_right hjx, bitOf_append_right' x _ j (by omega), bitOf_eq_getD,
          decode_getD _ _ _ (by omega)]
    rw [hbit] at hev
    rw [padNet_eval_bitOf M c deg B x
      (decode (fun j => s ((padFixedNet M c deg B x).gates.length + j)) (B x))
      (decode_length _ _)] at hev
    exact hev
  · rintro ⟨w, hw, hv⟩
    refine ⟨netAssign (padFixedNet M c deg B x) (bitOf w), ?_⟩
    show CNF.sat (netAssign (padFixedNet M c deg B x) (bitOf w))
      (tseitinNet (padFixedNet M c deg B x))
    rw [tseitinNet_sat (padFixedNet M c deg B x) hne hwf (bitOf w)]
    rw [padFixedNet_eval]
    have hbit : (padNet M c deg B x).eval
          (fun i => if i < x.length then bitOf x i else bitOf w (i - x.length))
        = (padNet M c deg B x).eval (bitOf (x ++ w)) := by
      apply Netlist.eval_ext_lt _ (x.length + B x)
        (tapeNetlist2_inputsBelow' M _ _ _) _ _
      intro j hj
      by_cases hjx : j < x.length
      · rw [ite_eq_left hjx, bitOf_append_left x w j hjx]
      · rw [ite_eq_right hjx, bitOf_append_right' x w j (by omega)]
    rw [hbit, padNet_eval_bitOf M c deg B x w hw, hv]

/-- **Item 3 (literal, verifier form).** -/
theorem padded_sat_iff_closed (V : BinStr → BinStr → Bool) (M : Machine 2) (c deg : Nat)
    (habs : Absorbing M)
    (hbound : ∀ args : Fin 2 → BinStr, ∃ t : Nat,
      t ≤ c * (((args 0).length + (args 1).length) + 1) ^ deg ∧
      M.isHalt (run M t (startCfg M args)).state = true ∧
      M.accept (run M t (startCfg M args)).state = V (args 0) (args 1))
    (B : BinStr → Nat)
    (hpad : ∀ x w pad : BinStr, w.length ≤ B x → V x (w ++ pad) = V x w)
    (x : BinStr) :
    (∃ w : BinStr, w.length ≤ B x ∧ V x w = true)
      ↔ SAT (tseitinNet (padFixedNet M c deg B x)) := by
  have hV : ∀ x w, V x w = acceptFn M c deg x w :=
    fun x w => (acceptFn_eq M V c deg habs hbound x w).symm
  rw [padFixed_sat_iff M c deg B x]
  constructor
  · rintro ⟨w, hle, hv⟩
    refine ⟨w ++ List.replicate (B x - w.length) false, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate]; omega
    · rw [← hV x (w ++ List.replicate (B x - w.length) false), hpad x w _ hle, hv]
  · rintro ⟨w, hw, hv⟩
    exact ⟨w, by omega, by rw [hV x w]; exact hv⟩

/-- **Item 3 (literal capstone).** -/
theorem exists_padded_sat_iff_closed (V : BinStr → BinStr → Bool) (h : PolyTime2 V)
    (B : BinStr → Nat)
    (hpad : ∀ x w pad : BinStr, w.length ≤ B x → V x (w ++ pad) = V x w) :
    ∃ C : BinStr → Netlist, ∀ x : BinStr,
      ((∃ w : BinStr, w.length ≤ B x ∧ V x w = true) ↔ SAT (tseitinNet (C x))) := by
  obtain ⟨M, deg, c, habs, hbound⟩ := h
  exact ⟨padFixedNet M c deg B,
    fun x => padded_sat_iff_closed V M c deg habs hbound B hpad x⟩

/-! ## Axiom footprints -/

#print axioms pinInputs_sat_iff
#print axioms pinnedCNF_sat_iff
#print axioms jointNet_eval
#print axioms acceptFn_eq
#print axioms joint_sat_iff_acceptFn
#print axioms joint_sat_iff
#print axioms joint_exists_sat_iff
#print axioms padCNF_sat_iff
#print axioms padded_sat_iff
#print axioms exists_padded_sat_iff
#print axioms CircVerifierNet.sat_iff
#print axioms MachineToCircuitNet
#print axioms jointFixedNet_eval
#print axioms joint_sat_iff_closed
#print axioms joint_sat_iff_literal
#print axioms joint_exists_sat_iff_literal
#print axioms padFixed_sat_iff
#print axioms padded_sat_iff_closed
#print axioms exists_padded_sat_iff_closed

end PVNP
