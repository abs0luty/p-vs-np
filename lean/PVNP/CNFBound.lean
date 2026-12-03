/-
Polynomial *total* gate-list length of the Cook–Levin netlist, and the resulting
unconditional `CNFPolySize` for the `InNP` CNF family.

`tapeNetlist2_numGates_poly` bounds `numGates`, i.e. the non-input gates.
`tseitinNet` emits a clause block for *every* gate, including the `Gate.inp`
leaves, and `witnessLenCNF` also pays a factor `B x + 1` for the disjunction.
This file supplies the missing ingredient: a polynomial bound on
`(tapeNetlist2 M T n1 n2).gates.length` (input leaves included).

The construction emits, per layer, `stepVec2Expr` with a fixed number of gates
plus input leaves, and there are `T` layers.  The key structural fact is
`Expr.emitEnv_gateCount`: the candidate gates emitted for an expression `e` are
exactly `e.weight + e.inpCount`, where `weight` counts non-input gates and
`inpCount` counts `inp` leaves.  Since `inpCount e ≤ (N+1) * (weight e + 1)`
for every `N`, the emitted length is `O((N+2) * weight)`.  With `T` layers this
gives `O(T^2 * (n1+n2))`, hence a polynomial once `T = c * (n1+n2+1)^deg`.

Main results:

* `tapeNetlist2_gatesLength_poly` — the missing polynomial bound
  `∃ a d, 1 ≤ d ∧ ∀ n1 n2, gatesLength (tapeNetlist2 M (c*(n1+n2+1)^deg) n1 n2)
   ≤ a * (n1+n2+1)^d`, with `d = 6 * max deg 1 + 1`.
* `witnessLenCNF_polySize` — `CNFPolySize (witnessLenCNF M cT degT B)` for the
  `InNP` witness bound `B x = cW * (|x|+1)^degW`.
* `cookLevin_net_karp_conditional_polySize` — the equivalence together with
  `CNFPolySize`, leaving only `CNFMapPolyTime` open.

No `sorry`, no `axiom`, no `native_decide`.
-/

import PVNP.CookLevinLang

namespace PVNP

open Tseitin
open TseitinNet
open PPTapeCircuit

/-- Length of the gate list of a netlist, counting `Gate.inp` leaves. -/
def gatesLength (N : Netlist) : Nat := N.gates.length

/-! ## Counting emitted gates of an expression -/

namespace PPTapeCircuit
namespace Expr

/-- Number of `inp` leaves of an expression. -/
def inpCount : Expr → Nat
  | inp _ => 1
  | reg _ => 0
  | cf _ => 0
  | and a b => inpCount a + inpCount b
  | or a b => inpCount a + inpCount b
  | not a => inpCount a

/-- Number of gates `emitEnv` emits: non-input gates plus input leaves. -/
def gateCount : Expr → Nat
  | inp _ => 1
  | reg _ => 0
  | cf _ => 1
  | and a b => gateCount a + gateCount b + 1
  | or a b => gateCount a + gateCount b + 1
  | not a => gateCount a + 1

theorem gateCount_eq (e : Expr) : e.gateCount = e.weight + e.inpCount := by
  induction e with
  | inp i => rfl
  | reg j => rfl
  | cf b => rfl
  | and a b iha ihb => simp only [gateCount, weight, inpCount, iha, ihb]; omega
  | or a b iha ihb => simp only [gateCount, weight, inpCount, iha, ihb]; omega
  | not a iha => simp only [gateCount, weight, inpCount, iha]; omega

/-- The emitted gate list has exactly `gateCount` gates. -/
theorem emitEnv_gateCount (e : Expr) (env : List Nat) (k : Nat) :
    (e.emitEnv env k).1.length = e.gateCount := by
  induction e generalizing k with
  | inp i => simp [emitEnv, gateCount]
  | reg j => simp [emitEnv, gateCount]
  | cf b => simp [emitEnv, gateCount]
  | and a b iha ihb =>
      dsimp only [emitEnv]
      generalize hra_def : emitEnv a env k = ra
      generalize hrb_def : emitEnv b env (k + ra.1.length) = rb
      have h1 : ra.1.length = a.gateCount := by
        have := iha k; rw [hra_def] at this; exact this
      have h2 : rb.1.length = b.gateCount := by
        have := ihb (k + ra.1.length); rw [hrb_def] at this; exact this
      simp only [List.length_append, List.length_singleton]
      rw [h1, h2]
      show a.gateCount + b.gateCount + 1 = a.gateCount + b.gateCount + 1
      rfl
  | or a b iha ihb =>
      dsimp only [emitEnv]
      generalize hra_def : emitEnv a env k = ra
      generalize hrb_def : emitEnv b env (k + ra.1.length) = rb
      have h1 : ra.1.length = a.gateCount := by
        have := iha k; rw [hra_def] at this; exact this
      have h2 : rb.1.length = b.gateCount := by
        have := ihb (k + ra.1.length); rw [hrb_def] at this; exact this
      simp only [List.length_append, List.length_singleton]
      rw [h1, h2]
      show a.gateCount + b.gateCount + 1 = a.gateCount + b.gateCount + 1
      rfl
  | not a iha =>
      dsimp only [emitEnv]
      generalize hra_def : emitEnv a env k = ra
      have h1 : ra.1.length = a.gateCount := by
        have := iha k; rw [hra_def] at this; exact this
      simp only [List.length_append, List.length_singleton]
      rw [h1]
      show a.gateCount + 1 = a.gateCount + 1
      rfl

/-- Input leaves are bounded by non-input gates times the input count. -/
theorem inpCount_le (e : Expr) (N : Nat) :
    e.inpCount ≤ (N + 1) * (e.weight + 1) := by
  induction e with
  | inp i => simp [inpCount, weight]
  | reg j => simp [inpCount, weight]
  | cf b => simp [inpCount, weight]
  | and a b iha ihb =>
      simp only [inpCount, weight]
      calc a.inpCount + b.inpCount
          ≤ (N + 1) * (a.weight + 1) + (N + 1) * (b.weight + 1) :=
            Nat.add_le_add iha ihb
        _ = (N + 1) * ((a.weight + 1) + (b.weight + 1)) :=
            (Nat.mul_add (N + 1) (a.weight + 1) (b.weight + 1)).symm
        _ = (N + 1) * (a.weight + b.weight + 1 + 1) := by
            congr 1; omega
  | or a b iha ihb =>
      simp only [inpCount, weight]
      calc a.inpCount + b.inpCount
          ≤ (N + 1) * (a.weight + 1) + (N + 1) * (b.weight + 1) :=
            Nat.add_le_add iha ihb
        _ = (N + 1) * ((a.weight + 1) + (b.weight + 1)) :=
            (Nat.mul_add (N + 1) (a.weight + 1) (b.weight + 1)).symm
        _ = (N + 1) * (a.weight + b.weight + 1 + 1) := by
            congr 1; omega
  | not a iha =>
      simp only [inpCount, weight]
      calc a.inpCount ≤ (N + 1) * (a.weight + 1) := iha
        _ ≤ (N + 1) * (a.weight + 1 + 1) :=
            Nat.mul_le_mul_left (N + 1) (by omega)

/-- Emitted gate count is bounded by the weight. -/
theorem gateCount_le (e : Expr) (N : Nat) :
    e.gateCount ≤ (N + 2) * (e.weight + 1) := by
  rw [gateCount_eq]
  have h := inpCount_le e N
  have h1 : e.weight + e.inpCount ≤ e.weight + (N + 1) * (e.weight + 1) :=
    Nat.add_le_add_left h _
  have h2 : e.weight + (N + 1) * (e.weight + 1) ≤ (N + 2) * (e.weight + 1) := by
    have heq : e.weight + (N + 1) * (e.weight + 1) + 1 = (N + 2) * (e.weight + 1) := by
      rw [Nat.mul_add (N + 1) e.weight 1, Nat.mul_add (N + 2) e.weight 1]
      rw [show N + 2 = (N + 1) + 1 from by omega]
      rw [Nat.add_mul (N + 1) 1 e.weight, Nat.one_mul]
      omega
    omega
  exact Nat.le_trans h1 h2

/-- `emitAll` emits exactly the sum of `gateCount` over its expressions. -/
theorem emitAll_gateCount (es : List Expr) (env : List Nat) (k : Nat) :
    (emitAll es env k).1.length = sumNat (es.map Expr.gateCount) := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih =>
      dsimp only [emitAll]
      rw [List.length_append]
      rw [Expr.emitEnv_gateCount e env k]
      rw [ih (k + e.gateCount)]
      simp only [List.map_cons, sumNat]

end Expr
end PPTapeCircuit

namespace PPTwoTape

open PPTapeCircuit.Expr

/-- `buildLayers2` emits `fuel` layers, each contributing the sum of the
`gateCount`s of `stepVec2Expr`. -/
theorem buildLayers2_gatesLength (M : Machine 2) (T n1 n2 : Nat) :
    ∀ (fuel k : Nat) (env : List Nat),
      (buildLayers2 M T n1 n2 fuel k env).1.length
        = fuel * sumNat ((stepVec2Expr M T n1 n2).map Expr.gateCount) := by
  intro fuel
  induction fuel with
  | zero => intro k env; simp [buildLayers2]
  | succ fuel ih =>
      intro k env
      dsimp only [buildLayers2]
      rw [List.length_append]
      rw [emitAll_gateCount (stepVec2Expr M T n1 n2) env k]
      rw [ih (k + sumNat ((stepVec2Expr M T n1 n2).map Expr.gateCount))
            (emitAll (stepVec2Expr M T n1 n2) env k).2]
      rw [Nat.succ_mul, Nat.add_comm]

/-- Exact gate-list length of `tapeNetlist2`. -/
theorem tapeNetlist2_gatesLength_eq (M : Machine 2) (T n1 n2 : Nat) :
    gatesLength (tapeNetlist2 M T n1 n2)
      = regCount2 M.Q T
        + T * sumNat ((stepVec2Expr M T n1 n2).map Expr.gateCount)
        + (acceptExpr2 M T).gateCount := by
  unfold gatesLength tapeNetlist2
  rw [List.length_append, List.length_append,
      initGates2_length, buildAll2, buildLayers2_gatesLength, acceptGates2,
      Expr.emitEnv_gateCount]

/-- One layer of `stepVec2Expr` contributes `O((n1+n2) * K^3)` gates. -/
theorem layerGateCount_le (M : Machine 2) (T n1 n2 : Nat) :
    sumNat ((stepVec2Expr M T n1 n2).map Expr.gateCount)
      ≤ regCount2 M.Q T
        * ((n1 + n2 + 2)
            * (4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) + 1)) := by
  unfold stepVec2Expr
  rw [List.map_map]
  have h := sumNat_map_le (List.range (regCount2 M.Q T))
    (fun j => (stepAt2Expr M T n1 n2 j).gateCount)
    ((n1 + n2 + 2)
      * (4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) + 1))
    (fun j _hj => ?_)
  · rw [List.length_range] at h; exact h
  · calc (stepAt2Expr M T n1 n2 j).gateCount
        ≤ (n1 + n2 + 2) * ((stepAt2Expr M T n1 n2 j).weight + 1) :=
          Expr.gateCount_le _ (n1 + n2)
      _ ≤ (n1 + n2 + 2)
            * (4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) + 1) := by
          apply Nat.mul_le_mul_left
          have := stepAt2_weight_le M T n1 n2 j
          omega

/-- The accept expression contributes `O((n1+n2) * K)` gates. -/
theorem acceptGateCount_le (M : Machine 2) (T n1 n2 : Nat) :
    (acceptExpr2 M T).gateCount ≤ (n1 + n2 + 2) * (6 * (M.Q + T + 2) + 1) := by
  calc (acceptExpr2 M T).gateCount
      ≤ (n1 + n2 + 2) * ((acceptExpr2 M T).weight + 1) :=
        Expr.gateCount_le _ (n1 + n2)
    _ ≤ (n1 + n2 + 2) * (6 * (M.Q + T + 2) + 1) := by
        apply Nat.mul_le_mul_left
        have := acceptExpr2_weight_le M T
        omega

/-- Total gate-list length in terms of `K = M.Q + T + 2`. -/
theorem tapeNetlist2_gatesLength_le (M : Machine 2) (T n1 n2 : Nat) :
    gatesLength (tapeNetlist2 M T n1 n2)
      ≤ 9 * (M.Q + T + 2)
        + T * (9 * (M.Q + T + 2))
            * ((n1 + n2 + 2)
                * (4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) + 1))
        + (n1 + n2 + 2) * (6 * (M.Q + T + 2) + 1) := by
  rw [tapeNetlist2_gatesLength_eq]
  have hR : regCount2 M.Q T ≤ 9 * (M.Q + T + 2) := by unfold regCount2; omega
  have hL := layerGateCount_le M T n1 n2
  have hA := acceptGateCount_le M T n1 n2
  let B := (n1 + n2 + 2)
      * (4000 * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))) + 1)
  have hsum : sumNat ((stepVec2Expr M T n1 n2).map Expr.gateCount)
      ≤ regCount2 M.Q T * B := hL
  have h2 : T * sumNat ((stepVec2Expr M T n1 n2).map Expr.gateCount)
      ≤ (T * (9 * (M.Q + T + 2))) * B := by
    calc T * sumNat ((stepVec2Expr M T n1 n2).map Expr.gateCount)
        ≤ T * (regCount2 M.Q T * B) := Nat.mul_le_mul_left T hsum
      _ = (T * regCount2 M.Q T) * B := (Nat.mul_assoc T (regCount2 M.Q T) B).symm
      _ ≤ (T * (9 * (M.Q + T + 2))) * B :=
          Nat.mul_le_mul_right B (Nat.mul_le_mul_left T hR)
  dsimp only [B] at hsum h2
  omega

/-- Abstract arithmetic: an expression bounded by the three-term estimate is
bounded by `5 · 10^6 · K^6 · N1`, provided `T ≤ K` and `N+2 ≤ 2·N1`. -/
private theorem gatesLength_bound_k6 (K T N N1 g : Nat)
    (hK1 : 1 ≤ K) (hT : T ≤ K) (hN1 : 0 < N1) (hNN : N + 2 ≤ 2 * N1)
    (hg : g ≤ 9 * K + T * (9 * K) * ((N + 2) * (4000 * (K * (K * K)) + 1))
              + (N + 2) * (6 * K + 1)) :
    g ≤ 5000000 * (K * (K * (K * (K * (K * K))))) * N1 := by
  have h5pos : 0 < K * (K * (K * (K * K))) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega)
      (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))))
  have hKle6 : K ≤ K * (K * (K * (K * (K * K)))) :=
    Nat.le_mul_of_pos_right K h5pos
  have h56 : K * (K * (K * (K * K))) ≤ K * (K * (K * (K * (K * K)))) := by
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact Nat.le_mul_of_pos_left (K * K) (by omega)
  have hB : 4000 * (K * (K * K)) + 1 ≤ 4001 * (K * (K * K)) := by
    have hcube : 0 < K * (K * K) :=
      Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    omega
  have hN2 : N + 2 ≤ 2 * N1 := hNN
  have hterm1 : 9 * K ≤ 72018 * N1 * (K * (K * (K * (K * (K * K))))) := by
    have h1 : 9 * K ≤ 9 * (K * (K * (K * (K * (K * K))))) :=
      Nat.mul_le_mul_left 9 hKle6
    have hc : 9 ≤ 72018 * N1 := by
      have : 9 ≤ 72018 := by omega
      exact Nat.le_trans this (Nat.le_mul_of_pos_right 72018 hN1)
    have h2 : 9 * (K * (K * (K * (K * (K * K)))))
        ≤ 72018 * N1 * (K * (K * (K * (K * (K * K))))) :=
      Nat.mul_le_mul_right _ hc
    exact Nat.le_trans h1 h2
  have hterm2 :
      T * (9 * K) * ((N + 2) * (4000 * (K * (K * K)) + 1))
        ≤ 72018 * N1 * (K * (K * (K * (K * (K * K))))) := by
    have hinner : (N + 2) * (4000 * (K * (K * K)) + 1)
        ≤ (2 * N1) * (4001 * (K * (K * K))) :=
      Nat.mul_le_mul hN2 hB
    have hstep : T * (9 * K) * ((N + 2) * (4000 * (K * (K * K)) + 1))
        ≤ K * (9 * K) * ((2 * N1) * (4001 * (K * (K * K)))) :=
      Nat.mul_le_mul (Nat.mul_le_mul hT (Nat.le_refl (9 * K))) hinner
    have heq : K * (9 * K) * ((2 * N1) * (4001 * (K * (K * K))))
        = (9 * 2 * 4001) * N1 * (K * (K * (K * (K * K)))) := by ac_rfl
    have h72018 : (9 * 2 * 4001 : Nat) = 72018 := by decide
    calc T * (9 * K) * ((N + 2) * (4000 * (K * (K * K)) + 1))
        ≤ K * (9 * K) * ((2 * N1) * (4001 * (K * (K * K)))) := hstep
      _ = (9 * 2 * 4001) * N1 * (K * (K * (K * (K * K)))) := heq
      _ = 72018 * N1 * (K * (K * (K * (K * K)))) := by rw [h72018]
      _ ≤ 72018 * N1 * (K * (K * (K * (K * (K * K))))) :=
          Nat.mul_le_mul_left (72018 * N1) h56
  have hterm3 : (N + 2) * (6 * K + 1)
      ≤ 72018 * N1 * (K * (K * (K * (K * (K * K))))) := by
    have hC : 6 * K + 1 ≤ 7 * K := by omega
    have hstep : (N + 2) * (6 * K + 1) ≤ (2 * N1) * (7 * K) :=
      Nat.mul_le_mul hN2 hC
    have heq : (2 * N1) * (7 * K) = 14 * N1 * K := by ac_rfl
    calc (N + 2) * (6 * K + 1)
        ≤ (2 * N1) * (7 * K) := hstep
      _ = 14 * N1 * K := heq
      _ ≤ 14 * N1 * (K * (K * (K * (K * (K * K))))) :=
          Nat.mul_le_mul_left (14 * N1) hKle6
      _ ≤ 72018 * N1 * (K * (K * (K * (K * (K * K))))) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          omega
  have hsum := Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3
  calc g
      ≤ 9 * K + T * (9 * K) * ((N + 2) * (4000 * (K * (K * K)) + 1))
          + (N + 2) * (6 * K + 1) := hg
    _ ≤ 72018 * N1 * (K * (K * (K * (K * (K * K)))))
          + 72018 * N1 * (K * (K * (K * (K * (K * K)))))
          + 72018 * N1 * (K * (K * (K * (K * (K * K))))) := hsum
    _ = 3 * (72018 * N1 * (K * (K * (K * (K * (K * K)))))) := by omega
    _ ≤ 5000000 * (K * (K * (K * (K * (K * K))))) * N1 := by
        have h72018 : 3 * 72018 ≤ 5000000 := by omega
        calc 3 * (72018 * N1 * (K * (K * (K * (K * (K * K))))))
            = (3 * 72018) * N1 * (K * (K * (K * (K * (K * K))))) := by ac_rfl
          _ ≤ 5000000 * N1 * (K * (K * (K * (K * (K * K))))) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N1 h72018)
          _ = 5000000 * (K * (K * (K * (K * (K * K))))) * N1 := by ac_rfl

/-- Coarse bound: `5 · 10^6 · K^6 · (n1+n2+1)`. -/
theorem tapeNetlist2_gatesLength_k6 (M : Machine 2) (T n1 n2 : Nat) :
    gatesLength (tapeNetlist2 M T n1 n2)
      ≤ 5000000
        * ((M.Q + T + 2) * ((M.Q + T + 2) * ((M.Q + T + 2)
            * ((M.Q + T + 2) * ((M.Q + T + 2) * (M.Q + T + 2))))))
        * (n1 + n2 + 1) :=
  gatesLength_bound_k6 (M.Q + T + 2) T (n1 + n2) (n1 + n2 + 1)
    (tapeNetlist2 M T n1 n2).gates.length
    (by omega) (by omega) (by omega) (by omega)
    (tapeNetlist2_gatesLength_le M T n1 n2)

/-- **The missing polynomial bound.**  `tapeNetlist2` at horizon
`T = c * (n1+n2+1)^deg` has polynomially many gates *including* `inp` leaves,
with exponent `6 * max deg 1 + 1`. -/
theorem tapeNetlist2_gatesLength_poly (M : Machine 2) (c deg : Nat) :
    ∃ a d : Nat, 1 ≤ d ∧ ∀ n1 n2 : Nat,
      gatesLength (tapeNetlist2 M (c * (n1 + n2 + 1) ^ deg) n1 n2)
        ≤ a * (n1 + n2 + 1) ^ d := by
  refine ⟨5000000 * (27 * (M.Q + c + 2)) ^ 6, 6 * Nat.max deg 1 + 1,
    by omega, fun n1 n2 => ?_⟩
  have hb := tapeNetlist2_gatesLength_k6 M (c * (n1 + n2 + 1) ^ deg) n1 n2
  have hK6eq : ((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
        * ((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
        * ((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
        * ((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
        * ((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
        * (M.Q + c * (n1 + n2 + 1) ^ deg + 2))))))
      = (M.Q + c * (n1 + n2 + 1) ^ deg + 2) ^ 6 := by
    rw [show (M.Q + c * (n1 + n2 + 1) ^ deg + 2) ^ 6
          = (((((M.Q + c * (n1 + n2 + 1) ^ deg + 2)
              * (M.Q + c * (n1 + n2 + 1) ^ deg + 2))
              * (M.Q + c * (n1 + n2 + 1) ^ deg + 2))
              * (M.Q + c * (n1 + n2 + 1) ^ deg + 2))
              * (M.Q + c * (n1 + n2 + 1) ^ deg + 2))
              * (M.Q + c * (n1 + n2 + 1) ^ deg + 2) from by
      simp [Nat.pow_succ]]
    ac_rfl
  rw [hK6eq] at hb
  have hdeg : deg ≤ Nat.max deg 1 := Nat.le_max_left _ _
  have hNpos : 0 < n1 + n2 + 1 := by omega
  have hN1 : 1 ≤ (n1 + n2 + 1) ^ Nat.max deg 1 := Nat.one_le_pow _ _ hNpos
  have hE : 1 ≤ 9 * (M.Q + c + 2) := by omega
  have h1 : M.Q ≤ 9 * (M.Q + c + 2) * (n1 + n2 + 1) ^ Nat.max deg 1 := by
    have : M.Q ≤ 9 * (M.Q + c + 2) := by omega
    exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  have h2 : c * (n1 + n2 + 1) ^ deg
      ≤ 9 * (M.Q + c + 2) * (n1 + n2 + 1) ^ Nat.max deg 1 := by
    have hp : (n1 + n2 + 1) ^ deg ≤ (n1 + n2 + 1) ^ Nat.max deg 1 :=
      Nat.pow_le_pow_right hNpos hdeg
    have hc : c ≤ 9 * (M.Q + c + 2) := by omega
    exact Nat.mul_le_mul hc hp
  have h3 : 2 ≤ 9 * (M.Q + c + 2) * (n1 + n2 + 1) ^ Nat.max deg 1 := by
    have : 2 ≤ 9 * (M.Q + c + 2) := by omega
    exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  have hKle : M.Q + c * (n1 + n2 + 1) ^ deg + 2
      ≤ ((27 * (M.Q + c + 2)) * (n1 + n2 + 1) ^ Nat.max deg 1) := by
    have : M.Q + c * (n1 + n2 + 1) ^ deg + 2
        ≤ 3 * (9 * (M.Q + c + 2) * (n1 + n2 + 1) ^ Nat.max deg 1) := by omega
    rw [show 3 * (9 * (M.Q + c + 2) * (n1 + n2 + 1) ^ Nat.max deg 1)
          = (27 * (M.Q + c + 2)) * (n1 + n2 + 1) ^ Nat.max deg 1 from by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]] at this
    exact this
  have hpow : (M.Q + c * (n1 + n2 + 1) ^ deg + 2) ^ 6
      ≤ ((27 * (M.Q + c + 2)) * (n1 + n2 + 1) ^ Nat.max deg 1) ^ 6 :=
    Nat.pow_le_pow_left hKle 6
  have hsplit : ((27 * (M.Q + c + 2)) * (n1 + n2 + 1) ^ Nat.max deg 1) ^ 6
      = (27 * (M.Q + c + 2)) ^ 6 * ((n1 + n2 + 1) ^ Nat.max deg 1) ^ 6 :=
    Nat.mul_pow _ _ 6
  have hnn : ((n1 + n2 + 1) ^ Nat.max deg 1) ^ 6
      = (n1 + n2 + 1) ^ (6 * Nat.max deg 1) := by
    rw [← Nat.pow_mul]
    congr 1
    omega
  rw [hsplit, hnn] at hpow
  calc gatesLength (tapeNetlist2 M (c * (n1 + n2 + 1) ^ deg) n1 n2)
      ≤ 5000000 * (M.Q + c * (n1 + n2 + 1) ^ deg + 2) ^ 6
          * (n1 + n2 + 1) := hb
    _ ≤ 5000000
          * ((27 * (M.Q + c + 2)) ^ 6 * (n1 + n2 + 1) ^ (6 * Nat.max deg 1))
          * (n1 + n2 + 1) :=
        Nat.mul_le_mul_right (n1 + n2 + 1) (Nat.mul_le_mul_left 5000000 hpow)
    _ = (5000000 * (27 * (M.Q + c + 2)) ^ 6)
          * ((n1 + n2 + 1) ^ (6 * Nat.max deg 1) * (n1 + n2 + 1)) := by ac_rfl
    _ = (5000000 * (27 * (M.Q + c + 2)) ^ 6)
          * (n1 + n2 + 1) ^ (6 * Nat.max deg 1 + 1) := by
        rw [← Nat.pow_succ]

end PPTwoTape

/-! ## From gate lists to CNF size -/

open PPTwoTape

/-- `shiftCNF` preserves the number of clauses. -/
theorem shiftCNF_length (k : Nat) (C : CNF) : (shiftCNF k C).length = C.length := by
  simp [shiftCNF]

/-- `guardedClauses` preserves the number of clauses. -/
theorem guardedClauses_length (i m : Nat) (C : CNF) :
    (guardedClauses i m C).length = C.length := by
  simp [guardedClauses, shiftCNF]

/-- A disjunction of CNFs has at most `1 + #disjuncts * B` clauses when each
disjunct has at most `B`. -/
theorem orCNF_length_le (ds : List CNF) (B : Nat)
    (hB : ∀ C ∈ ds, C.length ≤ B) : (orCNF ds).length ≤ 1 + ds.length * B := by
  unfold orCNF
  rw [List.length_append]
  have h1 : ([(List.range ds.length).map (fun i => ⟨i, true⟩)] : CNF).length = 1 := rfl
  have h2 : ((List.range ds.length).flatMap (fun i =>
        match ds[i]? with
        | some C => guardedClauses i ds.length C
        | none => [])).length ≤ ds.length * B := by
    have h := flatMap_length_le (List.range ds.length)
      (fun i => match ds[i]? with
        | some C => guardedClauses i ds.length C
        | none => []) B ?_
    · rw [List.length_range] at h; exact h
    · intro i _hi
      cases hh : ds[i]? with
      | none => simp
      | some C =>
          rw [guardedClauses_length]
          exact hB C (List.mem_of_getElem? hh)
  rw [h1]
  exact Nat.add_le_add_left h2 1

/-- Gate-list bound transported to `padNet`, uniform in the witness length. -/
theorem padNet_gatesLength_le (M : Machine 2) (c deg : Nat) :
    ∃ a d : Nat, 1 ≤ d ∧ ∀ (x : BinStr) (ℓ : Nat),
      gatesLength (padNet M c deg (fun _ => ℓ) x) ≤ a * (x.length + ℓ + 1) ^ d := by
  obtain ⟨a, d, hd, h⟩ := tapeNetlist2_gatesLength_poly M c deg
  refine ⟨a, d, hd, fun x ℓ => ?_⟩
  have := h x.length ℓ
  simpa [padNet, padHorizon, gatesLength] using this

/-- Clause bound of one exact-length encoding, using the gate-list bound. -/
theorem exactWitnessCNF_length_le' (M : Machine 2) (cT degT : Nat) (a d : Nat)
    (hg : ∀ (x : BinStr) (ℓ : Nat),
      gatesLength (padNet M cT degT (fun _ => ℓ) x) ≤ a * (x.length + ℓ + 1) ^ d)
    (x : BinStr) (ℓ : Nat) :
    (exactWitnessCNF M cT degT x ℓ).length
      ≤ 3 * (a * (x.length + ℓ + 1) ^ d) + 1 + x.length := by
  have h := exactWitnessCNF_length_le M cT degT x ℓ
  have hgl := hg x ℓ
  have hgl' : (padNet M cT degT (fun _ => ℓ) x).gates.length ≤ a * (x.length + ℓ + 1) ^ d := by
    simpa [gatesLength] using hgl
  omega

/-- `1 + X·P ≤ (1+X)·P` when `P ≥ 1`. -/
private theorem one_add_mul_le (X P : Nat) (hP : 1 ≤ P) :
    1 + X * P ≤ (1 + X) * P := by
  have h := Nat.add_le_add_right hP (X * P)
  have he : P + X * P = (1 + X) * P := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [he] at h
  exact h

/-- Arithmetic core of the CNF size bound: with `Bx = cW·(L+1)^degW`, the
selector-guarded disjunction of `Bx+1` disjuncts, each of size
`3·a·(L+Bx+1)^d + 1 + L`, is bounded polynomially in `L`. -/
private theorem witnessCNF_size_bound (L Bx a d cW degW : Nat)
    (hBx : Bx = cW * (L + 1) ^ degW) (hd : 1 ≤ d) :
    1 + (Bx + 1) * (3 * (a * (L + Bx + 1) ^ d) + 1 + L)
      ≤ (1 + (cW + 1) * (3 * a * (cW + 2) ^ d + 1))
          * (L + 1) ^ (Nat.max degW 1 + d * Nat.max degW 1) := by
  subst hBx
  have hNpos : 0 < L + 1 := by omega
  have hdegW : degW ≤ Nat.max degW 1 := Nat.le_max_left _ _
  have hp : (L + 1) ^ degW ≤ (L + 1) ^ Nat.max degW 1 :=
    Nat.pow_le_pow_right hNpos hdegW
  have h1N : (1 : Nat) ≤ (L + 1) ^ Nat.max degW 1 := Nat.one_le_pow _ _ hNpos
  have hBxle : cW * (L + 1) ^ degW + 1 ≤ (cW + 1) * (L + 1) ^ Nat.max degW 1 := by
    have : cW * (L + 1) ^ degW + 1
        ≤ cW * (L + 1) ^ Nat.max degW 1 + 1 * (L + 1) ^ Nat.max degW 1 :=
      Nat.add_le_add (Nat.mul_le_mul_left cW hp) (by simpa using h1N)
    rw [← Nat.add_mul] at this
    simpa using this
  have hNle : L + 1 ≤ (L + 1) ^ Nat.max degW 1 := by
    have : (L + 1) ^ 1 ≤ (L + 1) ^ Nat.max degW 1 :=
      Nat.pow_le_pow_right hNpos (Nat.le_max_right degW 1)
    simpa using this
  have hbase : L + cW * (L + 1) ^ degW + 1
      ≤ (cW + 2) * (L + 1) ^ Nat.max degW 1 := by
    have hL : L ≤ (L + 1) ^ Nat.max degW 1 := Nat.le_trans (by omega) hNle
    have : L + cW * (L + 1) ^ degW + 1
        ≤ (L + 1) ^ Nat.max degW 1 + cW * (L + 1) ^ Nat.max degW 1
          + (L + 1) ^ Nat.max degW 1 :=
      Nat.add_le_add (Nat.add_le_add hL (Nat.mul_le_mul_left cW hp)) h1N
    have hsum : (L + 1) ^ Nat.max degW 1 + cW * (L + 1) ^ Nat.max degW 1
          + (L + 1) ^ Nat.max degW 1
        = (cW + 2) * (L + 1) ^ Nat.max degW 1 := by
      rw [Nat.add_mul, Nat.two_mul]
      ac_rfl
    exact hsum ▸ this
  have hinner : 3 * (a * (L + cW * (L + 1) ^ degW + 1) ^ d) + 1 + L
      ≤ (3 * a * (cW + 2) ^ d + 1) * (L + 1) ^ (d * Nat.max degW 1) := by
    have hpow : (L + cW * (L + 1) ^ degW + 1) ^ d
        ≤ ((cW + 2) * (L + 1) ^ Nat.max degW 1) ^ d :=
      Nat.pow_le_pow_left hbase d
    have hsplit : ((cW + 2) * (L + 1) ^ Nat.max degW 1) ^ d
        = (cW + 2) ^ d * ((L + 1) ^ Nat.max degW 1) ^ d := Nat.mul_pow _ _ d
    have hpowmul : ((L + 1) ^ Nat.max degW 1) ^ d
        = (L + 1) ^ (Nat.max degW 1 * d) := by rw [← Nat.pow_mul]
    have h3 : 3 * (a * (L + cW * (L + 1) ^ degW + 1) ^ d)
        ≤ (3 * a * (cW + 2) ^ d) * (L + 1) ^ (d * Nat.max degW 1) := by
      have hle : 3 * (a * (L + cW * (L + 1) ^ degW + 1) ^ d)
          ≤ 3 * (a * (((cW + 2) * (L + 1) ^ Nat.max degW 1) ^ d)) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left a hpow)
      rw [hsplit, hpowmul] at hle
      calc 3 * (a * (L + cW * (L + 1) ^ degW + 1) ^ d)
          ≤ 3 * (a * ((cW + 2) ^ d * (L + 1) ^ (Nat.max degW 1 * d))) := hle
        _ = (3 * a * (cW + 2) ^ d) * (L + 1) ^ (d * Nat.max degW 1) := by
            rw [Nat.mul_comm (Nat.max degW 1) d]
            ac_rfl
    have hrest : 1 + L ≤ (L + 1) ^ (d * Nat.max degW 1) := by
      have hdmax : 1 ≤ d * Nat.max degW 1 := by
        have := Nat.mul_le_mul hd (Nat.le_max_right degW 1)
        simpa using this
      have : L + 1 ≤ (L + 1) ^ (d * Nat.max degW 1) := by
        have : (L + 1) ^ 1 ≤ (L + 1) ^ (d * Nat.max degW 1) :=
          Nat.pow_le_pow_right hNpos hdmax
        simpa using this
      omega
    calc 3 * (a * (L + cW * (L + 1) ^ degW + 1) ^ d) + 1 + L
        = 3 * (a * (L + cW * (L + 1) ^ degW + 1) ^ d) + (1 + L) := by omega
      _ ≤ (3 * a * (cW + 2) ^ d) * (L + 1) ^ (d * Nat.max degW 1)
            + (L + 1) ^ (d * Nat.max degW 1) := Nat.add_le_add h3 hrest
      _ = (3 * a * (cW + 2) ^ d + 1) * (L + 1) ^ (d * Nat.max degW 1) := by
          rw [Nat.add_mul, Nat.one_mul]
  have hprod : (cW * (L + 1) ^ degW + 1)
        * (3 * (a * (L + cW * (L + 1) ^ degW + 1) ^ d) + 1 + L)
      ≤ ((cW + 1) * (L + 1) ^ Nat.max degW 1)
          * ((3 * a * (cW + 2) ^ d + 1) * (L + 1) ^ (d * Nat.max degW 1)) :=
    Nat.mul_le_mul hBxle hinner
  have hNpow : (L + 1) ^ Nat.max degW 1 * (L + 1) ^ (d * Nat.max degW 1)
      = (L + 1) ^ (Nat.max degW 1 + d * Nat.max degW 1) :=
    (Nat.pow_add (L + 1) (Nat.max degW 1) (d * Nat.max degW 1)).symm
  have honeP : (1 : Nat) ≤ (L + 1) ^ (Nat.max degW 1 + d * Nat.max degW 1) :=
    Nat.one_le_pow _ _ hNpos
  have hbig : 1 + (cW * (L + 1) ^ degW + 1)
        * (3 * (a * (L + cW * (L + 1) ^ degW + 1) ^ d) + 1 + L)
      ≤ 1 + ((cW + 1) * (3 * a * (cW + 2) ^ d + 1))
          * (L + 1) ^ (Nat.max degW 1 + d * Nat.max degW 1) := by
    apply Nat.add_le_add_left
    calc (cW * (L + 1) ^ degW + 1)
          * (3 * (a * (L + cW * (L + 1) ^ degW + 1) ^ d) + 1 + L)
        ≤ ((cW + 1) * (L + 1) ^ Nat.max degW 1)
            * ((3 * a * (cW + 2) ^ d + 1) * (L + 1) ^ (d * Nat.max degW 1)) := hprod
      _ = ((cW + 1) * (3 * a * (cW + 2) ^ d + 1))
            * ((L + 1) ^ Nat.max degW 1 * (L + 1) ^ (d * Nat.max degW 1)) := by ac_rfl
      _ = ((cW + 1) * (3 * a * (cW + 2) ^ d + 1))
            * (L + 1) ^ (Nat.max degW 1 + d * Nat.max degW 1) := by rw [hNpow]
  have hfin : 1 + ((cW + 1) * (3 * a * (cW + 2) ^ d + 1))
        * (L + 1) ^ (Nat.max degW 1 + d * Nat.max degW 1)
      ≤ (1 + (cW + 1) * (3 * a * (cW + 2) ^ d + 1))
          * (L + 1) ^ (Nat.max degW 1 + d * Nat.max degW 1) :=
    one_add_mul_le ((cW + 1) * (3 * a * (cW + 2) ^ d + 1)) _ honeP
  exact Nat.le_trans hbig hfin

/-- **`CNFPolySize` for the `InNP` witness-length family.**  The exponent is
`max degW 1 + (6 * max degT 1 + 1) * max degW 1`. -/
theorem witnessLenCNF_polySize (M : Machine 2) (cT degT cW degW : Nat) :
    CNFPolySize (witnessLenCNF M cT degT (witnessBound cW degW)) := by
  obtain ⟨a, d, hd, hg⟩ := padNet_gatesLength_le M cT degT
  refine ⟨1 + (cW + 1) * (3 * a * (cW + 2) ^ d + 1),
    Nat.max degW 1 + d * Nat.max degW 1, fun x => ?_⟩
  have hdisj : ∀ C ∈ (List.range (witnessBound cW degW x + 1)).map
        (fun ℓ => exactWitnessCNF M cT degT x ℓ),
      C.length ≤ 3 * (a * (x.length + witnessBound cW degW x + 1) ^ d) + 1 + x.length := by
    intro C hC
    rw [List.mem_map] at hC
    obtain ⟨ℓ, hℓ, rfl⟩ := hC
    rw [List.mem_range] at hℓ
    have h1 := exactWitnessCNF_length_le' M cT degT a d hg x ℓ
    have hℓle : ℓ + 1 ≤ witnessBound cW degW x + 1 :=
      Nat.succ_le_succ (Nat.lt_succ_iff.mp hℓ)
    have hle : x.length + ℓ + 1 ≤ x.length + witnessBound cW degW x + 1 := by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact Nat.add_le_add_left hℓle x.length
    have hp : (x.length + ℓ + 1) ^ d ≤ (x.length + witnessBound cW degW x + 1) ^ d :=
      Nat.pow_le_pow_left hle d
    have hmono : a * (x.length + ℓ + 1) ^ d
        ≤ a * (x.length + witnessBound cW degW x + 1) ^ d :=
      Nat.mul_le_mul_left a hp
    have h3 : 3 * (a * (x.length + ℓ + 1) ^ d)
        ≤ 3 * (a * (x.length + witnessBound cW degW x + 1) ^ d) :=
      Nat.mul_le_mul_left 3 hmono
    have hbound : 3 * (a * (x.length + ℓ + 1) ^ d) + 1 + x.length
        ≤ 3 * (a * (x.length + witnessBound cW degW x + 1) ^ d) + 1 + x.length :=
      Nat.add_le_add (Nat.add_le_add h3 (Nat.le_refl 1)) (Nat.le_refl x.length)
    exact Nat.le_trans h1 hbound
  unfold witnessLenCNF
  have hor := orCNF_length_le
    ((List.range (witnessBound cW degW x + 1)).map (fun ℓ => exactWitnessCNF M cT degT x ℓ))
    (3 * (a * (x.length + witnessBound cW degW x + 1) ^ d) + 1 + x.length) hdisj
  rw [List.length_map, List.length_range] at hor
  exact Nat.le_trans hor
    (witnessCNF_size_bound x.length (witnessBound cW degW x) a d cW degW rfl hd)

/-- `CNFPolySize` for the explicit `InNP` family. -/
theorem verifierCNF_polySize (M : Machine 2) (cT degT cW degW : Nat) :
    CNFPolySize (verifierCNF M cT degT cW degW) :=
  witnessLenCNF_polySize M cT degT cW degW

/-- **Strengthened capstone.**  The explicit family satisfies the equivalence
and `CNFPolySize` unconditionally; only `CNFMapPolyTime` remains open. -/
theorem cookLevin_net_karp_conditional_polySize (L : Language) (h : InNP L) :
    ∃ cnf : BinStr → CNF, (∀ x, L x ↔ SAT (cnf x)) ∧ CNFPolySize cnf ∧
      (CNFMapPolyTime cnf → KarpReductionCNF L) := by
  obtain ⟨V, hV, degW, cW, hmem⟩ := h
  obtain ⟨M, degT, cT, habs, hbound⟩ := hV
  refine ⟨verifierCNF M cT degT cW degW, verifierCNF_sat_iff habs hbound L hmem,
    verifierCNF_polySize M cT degT cW degW, ?_⟩
  intro hcomp
  exact karpReductionCNF_of L _ (verifierCNF_sat_iff habs hbound L hmem) hcomp
    (verifierCNF_polySize M cT degT cW degW)

/-! ## Axiom footprints -/

#print axioms PPTapeCircuit.Expr.emitEnv_gateCount
#print axioms PPTapeCircuit.Expr.gateCount_le
#print axioms PPTwoTape.tapeNetlist2_gatesLength_poly
#print axioms orCNF_length_le
#print axioms witnessLenCNF_polySize
#print axioms cookLevin_net_karp_conditional_polySize

end PVNP
