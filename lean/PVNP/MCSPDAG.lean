/-
Minimum Circuit Size Problem over fanout netlists.

`PVNP.MCSP` states the minimum-size problem for the fanout-free formula
syntax `Tseitin.Circuit`, so it is the minimum-*formula*-size problem, not the
standard MCSP, which quantifies over general (fanout) circuits.  This file
restates the problem over the netlist syntax of `PVNP.CircuitDAG`
(`Gate`/`Netlist`), whose gates refer to earlier gates by index and may be
reused any number of times.

Main definitions and results
----------------------------
* `MCSPDAG n s tt` — there is a well-formed, non-empty netlist with
  `numGates ≤ s`, all inputs `< n`, computing `tt` on every assignment.
* `mcspDAG_mono` — monotonicity in the gate bound `s`.
* `mcspDAG_zero_iff` — with zero inputs the answer is exactly `0 < s`:
  netlists have `Gate.const`, so constant functions *are* computable, in
  contrast with `mcsp_zero_false` for formulas.
* `mcspDAG_lookup_upper` — `6 * 2^n` gates suffice for any truth table.
* `mcsp_to_mcspDAG` — formulas are netlists (`ofCircuit`), so
  `MCSP n s tt → MCSPDAG n s tt`.
* `MCSPDAGToMCSP_refuted` — the converse is **not proved**, and in fact false:
  the constant-true truth table is computed by the one-gate netlist
  `[const true]`, but by no one-gate formula.

The non-empty condition on the netlist mirrors `PPoly` (`PVNP.CircuitDAG`) and
the fact that `Circuit` is inherently non-empty; `Netlist.eval` is total but
its empty-list fallback is `false`, and we do not want the empty netlist to
compute the constant-false function for free.

Encoding, verifier, and membership in NP
----------------------------------------
The second half ports the `PVNP.MCSP` codec skeleton to netlists:

* `encG` / `encGs` / `encN` and the parsers `parseG` / `parseN` /
  `decodeNetlist`, with round trip `decodeNetlist_enc`;
* `mcspDAG_iff_witness` (witness form) and the concrete verifier
  `mcspDAGVerify` (`Decidable` checks plus `tableEqN`), with
  `mcspDAGLang_iff_verify` proving that membership is exactly existence of a
  verifying witness;
* `mcspDAG_inNP_of_verifier`, conditional on the named obligations
  `MCSPDAGVerifierPolyTime` (a `Machine 2` evaluator for `mcspDAGVerify`) and
  `MCSPDAGShortWitness` (a polynomial witness-length bound).

The second obligation is genuinely needed for netlists: input gates are free
in `numGates`, so a single instance has arbitrarily long witnesses
(`[inp 0, inp 0, …]`).  Unlike the formula case (where `encC_length` bounds the
encoding by `numGates`), obtaining a short witness requires a
canonicalisation that deletes unreferenced input gates; that construction is
not formalised here, and no unconditional machine proof is claimed.

No `sorry`, no new `axiom`, no `native_decide`; imports are pure Lean 4 core.
-/
import PVNP.MCSP
import PVNP.CircuitDAG

namespace PVNP

open Tseitin

/-! ## The predicate -/

/-- **Minimum Circuit Size Problem over netlists.**  There is a non-empty,
well-formed netlist with at most `s` non-input gates, reading only inputs
`< n`, whose value on every assignment equals the truth table `tt` (indexed by
`numOf`). -/
def MCSPDAG (n s : Nat) (tt : BinStr) : Prop :=
  ∃ N : Netlist,
    N.gates ≠ [] ∧
    N.WellFormed ∧
    N.numGates ≤ s ∧
    N.inputsBelow n ∧
    ∀ σ : Nat → Bool, N.eval σ = bitOf tt (numOf n σ)

/-- MCSP over netlists is monotone in the gate bound. -/
theorem mcspDAG_mono {n s s' : Nat} {tt : BinStr} (hss : s ≤ s') :
    MCSPDAG n s tt → MCSPDAG n s' tt := by
  rintro ⟨N, hne, hwf, hg, hinp, he⟩
  exact ⟨N, hne, hwf, Nat.le_trans hg hss, hinp, he⟩

/-! ## Zero inputs: the constant gates matter -/

/-- The value of a one-gate netlist. -/
theorem Netlist.eval_singleton (g : Gate) (σ : Nat → Bool) :
    (⟨[g]⟩ : Netlist).eval σ = Gate.eval [] σ g := by
  show (Netlist.evalList [g] σ).getD (1 - 1) false = Gate.eval [] σ g
  rw [show [g] = [] ++ [g] from rfl]
  rw [Netlist.evalList_snoc]
  simp [Netlist.evalList, Netlist.evalListAux]

/-- A gate that is legal at position `0` and reads no inputs costs one gate:
it must be a constant. -/
theorem Gate.numGates_eq_one_of_wellFormedAt_zero {g : Gate}
    (hwf : g.WellFormedAt 0) (hinp : g.inputsBelow 0) : g.numGates = 1 := by
  cases g with
  | inp i =>
      simp only [Gate.inputsBelow] at hinp
      omega
  | const b => rfl
  | and a b =>
      simp only [Gate.WellFormedAt] at hwf
      obtain ⟨ha, hb⟩ := hwf
      omega
  | or a b =>
      simp only [Gate.WellFormedAt] at hwf
      obtain ⟨ha, hb⟩ := hwf
      omega
  | not a =>
      simp only [Gate.WellFormedAt] at hwf
      omega

/-- **Zero inputs.**  With no input variables available, a non-empty netlist
must start with a constant gate (references must point backwards and no input
is legal), so exactly one gate is needed and one gate always suffices. -/
theorem mcspDAG_zero_iff (s : Nat) (tt : BinStr) :
    MCSPDAG 0 s tt ↔ 0 < s := by
  constructor
  · rintro ⟨N, hne, hwf, hg, hinp, _he⟩
    cases hgs : N.gates with
    | nil => exact absurd hgs hne
    | cons g gs =>
        have hwf' : Netlist.WellFormedFrom 0 (g :: gs) := by
          rw [← hgs]
          exact hwf
        have hinp0 : g.inputsBelow 0 := hinp g (by rw [hgs]; exact List.mem_cons_self ..)
        have hnum : g.numGates = 1 :=
          Gate.numGates_eq_one_of_wellFormedAt_zero hwf'.1 hinp0
        have hN : N.numGates = 1 + sumNat (gs.map Gate.numGates) := by
          show sumNat (N.gates.map Gate.numGates) = 1 + sumNat (gs.map Gate.numGates)
          rw [hgs, List.map_cons, hnum]
          simp [sumNat]
        omega
  · intro hs
    refine ⟨⟨[Gate.const (bitOf tt 0)]⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · show Netlist.WellFormedFrom 0 [Gate.const (bitOf tt 0)]
      rw [Netlist.wellFormedFrom_singleton]
      exact trivial
    · show sumNat ([Gate.const (bitOf tt 0)].map Gate.numGates) ≤ s
      simp [sumNat, Gate.numGates]
      omega
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact trivial
    · intro σ
      show (⟨[Gate.const (bitOf tt 0)]⟩ : Netlist).eval σ = bitOf tt (numOf 0 σ)
      rw [Netlist.eval_singleton]
      rfl

/-- **Formulas are netlists.**  `MCSP` implies `MCSPDAG` with the same gate
bound: `ofCircuit` preserves the gate count, the value, the input range, and
yields a well-formed non-empty netlist. -/
theorem mcsp_to_mcspDAG {n s : Nat} {tt : BinStr} (h : MCSP n s tt) :
    MCSPDAG n s tt := by
  obtain ⟨C, hg, hi, he⟩ := h
  exact ⟨ofCircuit C, ofCircuit_ne_nil C, ofCircuit_wellFormed C,
    by rw [ofCircuit_numGates]; exact hg,
    ofCircuit_inputsBelow C n hi,
    fun σ => by rw [ofCircuit_eval]; exact he σ⟩

/-! ## The lookup upper bound -/

/-- **Trivial upper bound.**  For `n > 0` a netlist with `6 * 2^n` gates
computes any truth table on `n` inputs, via the lookup formula of
`mcsp_lookup_upper` and the embedding `ofCircuit`. -/
theorem mcspDAG_lookup_upper (n : Nat) (hn : 0 < n) (tt : BinStr) :
    MCSPDAG n (6 * 2 ^ n) tt :=
  mcsp_to_mcspDAG (mcsp_lookup_upper n hn (6 * 2 ^ n) tt)

/-! ## The converse is not proved, and is false

`MCSPDAGToMCSP` names the converse direction.  We do **not** prove it.  In
fact it is refuted by the constant-true function: it is computed by the
one-gate netlist `[const true]`, but no one-gate formula computes it (a
one-gate formula is `inp i`, `not (inp i)`, `and (inp i) (inp j)` or
`or (inp i) (inp j)`, none of which is constantly true), so
`MCSP 1 1 [true, true]` is false. -/

/-- The converse direction.  Deliberately not proved; refuted below. -/
def MCSPDAGToMCSP : Prop :=
  ∀ (n s : Nat) (tt : BinStr), MCSPDAG n s tt → MCSP n s tt

/-- A circuit with no gates is a single input. -/
theorem Circuit.numGates_eq_zero {C : Circuit} (h : C.numGates = 0) :
    ∃ i, C = .inp i := by
  cases C with
  | inp i => exact ⟨i, rfl⟩
  | and a b =>
      simp only [Circuit.numGates] at h
      exfalso
      omega
  | or a b =>
      simp only [Circuit.numGates] at h
      exfalso
      omega
  | not a =>
      simp only [Circuit.numGates] at h
      exfalso
      omega

/-- The constant-true function has a one-gate netlist. -/
theorem mcspDAG_one_const : MCSPDAG 1 1 [true, true] := by
  refine ⟨⟨[Gate.const true]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · show Netlist.WellFormedFrom 0 [Gate.const true]
    rw [Netlist.wellFormedFrom_singleton]
    exact trivial
  · show sumNat ([Gate.const true].map Gate.numGates) ≤ 1
    simp [sumNat, Gate.numGates]
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact trivial
  · intro σ
    show (⟨[Gate.const true]⟩ : Netlist).eval σ = bitOf [true, true] (numOf 1 σ)
    rw [Netlist.eval_singleton]
    cases h : σ 0 <;> simp [Gate.eval, numOf, h, bitOf]

/-- But no one-gate formula computes the constant-true function. -/
theorem mcsp_one_not : ¬ MCSP 1 1 [true, true] := by
  rintro ⟨C, hg, _hi, he⟩
  cases C with
  | inp i =>
      have h := he (fun _ => false)
      simp [Circuit.eval, numOf, bitOf] at h
  | not a =>
      have ha0 : a.numGates = 0 := by
        simp only [Circuit.numGates] at hg
        omega
      obtain ⟨i, rfl⟩ := Circuit.numGates_eq_zero ha0
      have h := he (fun _ => true)
      simp [Circuit.eval, numOf, bitOf] at h
  | and a b =>
      have ha0 : a.numGates = 0 := by
        simp only [Circuit.numGates] at hg
        omega
      have hb0 : b.numGates = 0 := by
        simp only [Circuit.numGates] at hg
        omega
      obtain ⟨i, rfl⟩ := Circuit.numGates_eq_zero ha0
      obtain ⟨j, rfl⟩ := Circuit.numGates_eq_zero hb0
      have h := he (fun _ => false)
      simp [Circuit.eval, numOf, bitOf] at h
  | or a b =>
      have ha0 : a.numGates = 0 := by
        simp only [Circuit.numGates] at hg
        omega
      have hb0 : b.numGates = 0 := by
        simp only [Circuit.numGates] at hg
        omega
      obtain ⟨i, rfl⟩ := Circuit.numGates_eq_zero ha0
      obtain ⟨j, rfl⟩ := Circuit.numGates_eq_zero hb0
      have h := he (fun _ => false)
      simp [Circuit.eval, numOf, bitOf] at h

/-- **The converse is false.**  Netlists are strictly more expressive at a
fixed gate budget: constants and fanout are not properties of the formula
syntax. -/
theorem MCSPDAGToMCSP_refuted : ¬ MCSPDAGToMCSP := by
  intro H
  exact mcsp_one_not (H 1 1 [true, true] mcspDAG_one_const)

/-! ## A binary netlist codec

Gates are encoded in prefix notation:
* `inp i`   ↦ `false false` then the unary index `i`;
* `const b` ↦ `false true b`;
* `not a`   ↦ `true false` then the unary index `a`;
* `and a b` ↦ `true true false` then the unary indices `a`, `b`;
* `or a b`  ↦ `true true true` then the unary indices `a`, `b`.

A netlist is the concatenation of its gate codes, with no length field: the
parser consumes gates until the string ends.  `parseG` is structural (`takeUnary`
does the index work) and consumes at least two bits per gate, so `parseN` is
fuelled by the string length. -/

/-- Binary encoding of a single gate. -/
def encG : Gate → BinStr
  | .inp i => false :: false :: encNat i
  | .const b => [false, true, b]
  | .not a => true :: false :: encNat a
  | .and a b => true :: true :: false :: (encNat a ++ encNat b)
  | .or a b => true :: true :: true :: (encNat a ++ encNat b)

/-- Encoding of a list of gates. -/
def encGs : List Gate → BinStr
  | [] => []
  | g :: gs => encG g ++ encGs gs

/-- Binary encoding of a netlist. -/
def encN (N : Netlist) : BinStr := encGs N.gates

theorem encG_ne_nil (g : Gate) : encG g ≠ [] := by
  cases g <;> simp [encG]

/-- Parse one gate. -/
def parseG : BinStr → Option (Gate × BinStr)
  | [] => none
  | false :: false :: rest =>
      let p := takeUnary rest
      some (.inp p.1, p.2)
  | false :: true :: b :: rest => some (.const b, rest)
  | true :: false :: rest =>
      let p := takeUnary rest
      some (.not p.1, p.2)
  | true :: true :: false :: rest =>
      let p := takeUnary rest
      let q := takeUnary p.2
      some (.and p.1 q.1, q.2)
  | true :: true :: true :: rest =>
      let p := takeUnary rest
      let q := takeUnary p.2
      some (.or p.1 q.1, q.2)
  | _ => none

/-- The parser inverts the gate encoder. -/
theorem parseG_enc (g : Gate) (rest : BinStr) :
    parseG (encG g ++ rest) = some (g, rest) := by
  cases g with
  | inp i =>
      have h : encG (.inp i) ++ rest = false :: false :: (encNat i ++ rest) := rfl
      rw [h]
      simp only [parseG]
      rw [takeUnary_encNat]
  | const b =>
      have h : encG (.const b) ++ rest = false :: true :: b :: rest := rfl
      rw [h]
      simp only [parseG]
  | not a =>
      have h : encG (.not a) ++ rest = true :: false :: (encNat a ++ rest) := rfl
      rw [h]
      simp only [parseG]
      rw [takeUnary_encNat]
  | and a b =>
      have h : encG (.and a b) ++ rest
          = true :: true :: false :: (encNat a ++ (encNat b ++ rest)) := by
        simp [encG, List.append_assoc]
      rw [h]
      simp only [parseG]
      rw [takeUnary_encNat]
      dsimp only
      rw [takeUnary_encNat]
  | or a b =>
      have h : encG (.or a b) ++ rest
          = true :: true :: true :: (encNat a ++ (encNat b ++ rest)) := by
        simp [encG, List.append_assoc]
      rw [h]
      simp only [parseG]
      rw [takeUnary_encNat]
      dsimp only
      rw [takeUnary_encNat]

/-- Fuelled parser for a list of gates. -/
def parseN : Nat → BinStr → Option (List Gate × BinStr)
  | 0, [] => some ([], [])
  | 0, _ :: _ => none
  | _ + 1, [] => some ([], [])
  | f + 1, b :: rest =>
      match parseG (b :: rest) with
      | none => none
      | some (g, r) =>
          match parseN f r with
          | none => none
          | some p => some (g :: p.1, p.2)

/-- A successful parse is stable under increasing the fuel. -/
theorem parseN_mono : ∀ (f : Nat) (bs : BinStr) (p : List Gate × BinStr),
    parseN f bs = some p → ∀ f', f ≤ f' → parseN f' bs = some p := by
  intro f
  induction f with
  | zero =>
      intro bs p h f' hf
      cases f' with
      | zero => exact h
      | succ f' =>
          cases bs with
          | nil => simpa [parseN] using h
          | cons b rest => simp [parseN] at h
  | succ f ih =>
      intro bs p h f' hf
      cases f' with
      | zero => omega
      | succ f' =>
          have hle : f ≤ f' := by omega
          cases bs with
          | nil => simpa [parseN] using h
          | cons b rest =>
              cases hp : parseG (b :: rest) with
              | none => simp [parseN, hp] at h
              | some q =>
                  obtain ⟨g, r⟩ := q
                  cases hr : parseN f r with
                  | none => simp [parseN, hp, hr] at h
                  | some q2 =>
                      obtain ⟨gs, r'⟩ := q2
                      simp only [parseN, hp, hr] at h ⊢
                      rw [ih r (gs, r') hr f' hle]
                      exact h

/-- One parsing step, expressed through `parseG`. -/
theorem parseN_cons (f : Nat) (bs : BinStr) (g : Gate) (r : BinStr)
    (h : parseG bs = some (g, r)) :
    parseN (f + 1) bs = (parseN f r).map (fun p => (g :: p.1, p.2)) := by
  cases bs with
  | nil => simp [parseG] at h
  | cons b rest =>
      simp only [parseN, h]
      cases parseN f r with
      | none => rfl
      | some p =>
          obtain ⟨gs, r'⟩ := p
          rfl

/-- Parse an encoded gate list from scratch. -/
theorem parseN_enc_aux : ∀ (gs : List Gate),
    parseN ((encGs gs).length + 1) (encGs gs) = some (gs, []) := by
  intro gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      have hlen : (encGs (g :: gs)).length + 1
          = ((encG g).length + (encGs gs).length) + 1 := by
        simp [encGs, List.length_append]
      rw [hlen]
      have hcons : encGs (g :: gs) = encG g ++ encGs gs := rfl
      rw [hcons]
      rw [parseN_cons ((encG g).length + (encGs gs).length) (encG g ++ encGs gs)
        g (encGs gs) (parseG_enc g (encGs gs))]
      have hmono := parseN_mono ((encGs gs).length + 1) (encGs gs) (gs, []) ih
        ((encG g).length + (encGs gs).length)
        (by have := List.length_pos_iff.mpr (encG_ne_nil g); omega)
      rw [hmono]
      rfl

/-- Decode a netlist, using the whole input as fuel. -/
def decodeNetlist (w : BinStr) : Option Netlist :=
  (parseN (w.length + 1) w).map (fun p => (⟨p.1⟩ : Netlist))

/-- The decoder inverts the encoder. -/
theorem decodeNetlist_enc (N : Netlist) : decodeNetlist (encN N) = some N := by
  unfold decodeNetlist encN
  rw [parseN_enc_aux N.gates]
  rfl

/-! ## Boolean checkers: well-formedness and input range -/

/-- Boolean check that a gate at position `k` refers only backwards. -/
def gateWFAtB : Gate → Nat → Bool
  | .inp _, _ => true
  | .const _, _ => true
  | .and a b, k => decide (a < k) && decide (b < k)
  | .or a b, k => decide (a < k) && decide (b < k)
  | .not a, k => decide (a < k)

/-- Boolean check of `WellFormedFrom`. -/
def wellFormedFromB : Nat → List Gate → Bool
  | _, [] => true
  | k, g :: gs => gateWFAtB g k && wellFormedFromB (k + 1) gs

/-- Boolean check of `Netlist.WellFormed`. -/
def wellFormedB (N : Netlist) : Bool := wellFormedFromB 0 N.gates

theorem gateWFAtB_correct (g : Gate) (k : Nat) :
    gateWFAtB g k = true ↔ g.WellFormedAt k := by
  cases g with
  | inp i => simp [gateWFAtB, Gate.WellFormedAt]
  | const b => simp [gateWFAtB, Gate.WellFormedAt]
  | and a b =>
      simp [gateWFAtB, Gate.WellFormedAt, Bool.and_eq_true, decide_eq_true_eq]
  | or a b =>
      simp [gateWFAtB, Gate.WellFormedAt, Bool.and_eq_true, decide_eq_true_eq]
  | not a => simp [gateWFAtB, Gate.WellFormedAt, decide_eq_true_eq]

theorem wellFormedFromB_correct (k : Nat) (gs : List Gate) :
    wellFormedFromB k gs = true ↔ Netlist.WellFormedFrom k gs := by
  induction gs generalizing k with
  | nil => simp [wellFormedFromB, Netlist.WellFormedFrom]
  | cons g gs ih =>
      simp only [wellFormedFromB, Netlist.WellFormedFrom, Bool.and_eq_true]
      rw [gateWFAtB_correct, ih (k + 1)]

theorem wellFormedB_correct (N : Netlist) :
    wellFormedB N = true ↔ N.WellFormed :=
  wellFormedFromB_correct 0 N.gates

/-- Boolean check of `Gate.inputsBelow`. -/
def gateInputsLtB (n : Nat) : Gate → Bool
  | .inp i => decide (i < n)
  | _ => true

/-- Boolean check of `Netlist.inputsBelow`. -/
def inputsLtN (n : Nat) (N : Netlist) : Bool := N.gates.all (gateInputsLtB n)

theorem inputsLtN_correct (n : Nat) (N : Netlist) :
    inputsLtN n N = true ↔ N.inputsBelow n := by
  unfold inputsLtN Netlist.inputsBelow
  rw [List.all_eq_true]
  constructor
  · intro h g hg
    have := h g hg
    cases g with
    | inp i => simpa [gateInputsLtB, Gate.inputsBelow, decide_eq_true_eq] using this
    | const b => trivial
    | and a b => trivial
    | or a b => trivial
    | not a => trivial
  · intro h g hg
    have := h g hg
    cases g with
    | inp i => simpa [gateInputsLtB, Gate.inputsBelow, decide_eq_true_eq] using this
    | const b => rfl
    | and a b => rfl
    | or a b => rfl
    | not a => rfl

/-! ## Evaluation depends only on the input prefix -/

theorem Gate.eval_congr_lt (g : Gate) (vals : List Bool) (n : Nat) (σ τ : Nat → Bool)
    (hg : g.inputsBelow n) (hστ : ∀ j, j < n → σ j = τ j) :
    Gate.eval vals σ g = Gate.eval vals τ g := by
  cases g with
  | inp i =>
      have hi : i < n := hg
      simp [Gate.eval, hστ i hi]
  | const b => rfl
  | and a b => rfl
  | or a b => rfl
  | not a => rfl

theorem Netlist.evalListAux_congr_lt (gs : List Gate) (vals : List Bool) (n : Nat)
    (σ τ : Nat → Bool) (hinp : ∀ g ∈ gs, g.inputsBelow n)
    (hστ : ∀ j, j < n → σ j = τ j) :
    Netlist.evalListAux gs vals σ = Netlist.evalListAux gs vals τ := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      show Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ
          = Netlist.evalListAux gs (vals ++ [Gate.eval vals τ g]) τ
      have hg : g.inputsBelow n := hinp g List.mem_cons_self
      have he : Gate.eval vals σ g = Gate.eval vals τ g :=
        Gate.eval_congr_lt g vals n σ τ hg hστ
      rw [he]
      exact ih (vals ++ [Gate.eval vals τ g])
        (fun g' hg' => hinp g' (List.mem_cons_of_mem g hg'))

/-- A netlist reading only inputs `< n` evaluates independently of the bits
`n, n+1, …`. -/
theorem Netlist.eval_ext_lt (N : Netlist) (n : Nat) (hinp : N.inputsBelow n)
    (σ τ : Nat → Bool) (h : ∀ j, j < n → σ j = τ j) : N.eval σ = N.eval τ := by
  have he := Netlist.evalListAux_congr_lt N.gates [] n σ τ hinp h
  show (Netlist.evalList N.gates σ).getD (N.gates.length - 1) false
      = (Netlist.evalList N.gates τ).getD (N.gates.length - 1) false
  simp only [Netlist.evalList]
  rw [he]

/-! ## A Boolean checker for the truth table -/

/-- Recursively check a netlist against a truth-table function on `n` inputs,
splitting on variable `n` at level `n+1`. -/
def tableEqN : Nat → (Nat → Bool) → (Nat → Bool) → Netlist → Bool
  | 0, y, tt, N => decide (N.eval y = tt 0)
  | n + 1, y, tt, N =>
      tableEqN n (fun j => if j = n then false else y j) tt N &&
      tableEqN n (fun j => if j = n then true else y j) (fun i => tt (2 ^ n + i)) N

/-- `tableEqN n y tt N` holds exactly when `N` agrees with the truth-table
function `tt` on every assignment agreeing with `y` above `n`. -/
theorem tableEqN_correct (n : Nat) (y tt : Nat → Bool) (N : Netlist) :
    tableEqN n y tt N = true ↔
      ∀ σ : Nat → Bool, (∀ j, n ≤ j → σ j = y j) →
        N.eval σ = tt (numOf n σ) := by
  induction n generalizing y tt with
  | zero =>
      simp only [tableEqN, decide_eq_true_eq]
      constructor
      · intro h σ hagree
        have hσ : σ = y := funext (fun j => hagree j (Nat.zero_le j))
        rw [hσ]
        simpa [numOf] using h
      · intro h
        exact h y (fun j _ => rfl)
  | succ n ih =>
      have hA := ih (fun j => if j = n then false else y j) tt
      have hB := ih (fun j => if j = n then true else y j) (fun i => tt (2 ^ n + i))
      show (tableEqN n (fun j => if j = n then false else y j) tt N &&
            tableEqN n (fun j => if j = n then true else y j)
              (fun i => tt (2 ^ n + i)) N) = true ↔
          ∀ σ : Nat → Bool, (∀ j, n + 1 ≤ j → σ j = y j) →
            N.eval σ = tt (numOf (n + 1) σ)
      rw [Bool.and_eq_true, hA, hB]
      constructor
      · rintro ⟨hlo, hhi⟩ σ hagree
        cases hb : σ n with
        | true =>
            have hagree1 : ∀ j, n ≤ j → σ j = (fun j => if j = n then true else y j) j := by
              intro j hj
              by_cases hjn : j = n
              · subst hjn; simp [hb]
              · have hjn' : n + 1 ≤ j := by omega
                have h := hagree j hjn'
                simp [hjn, h]
            have he := hhi σ hagree1
            rw [he]
            have hnum : numOf (n + 1) σ = 2 ^ n + numOf n σ := by
              rw [numOf]; simp [hb]; try omega
            rw [hnum]
        | false =>
            have hagree0 : ∀ j, n ≤ j → σ j = (fun j => if j = n then false else y j) j := by
              intro j hj
              by_cases hjn : j = n
              · subst hjn; simp [hb]
              · have hjn' : n + 1 ≤ j := by omega
                have h := hagree j hjn'
                simp [hjn, h]
            have he := hlo σ hagree0
            rw [he]
            have hnum : numOf (n + 1) σ = numOf n σ := by
              rw [numOf, hb]; simp
            rw [hnum]
      · intro H
        constructor
        · intro σ hagree
          have hσn : σ n = false := by
            have := hagree n (Nat.le_refl n)
            simpa using this
          have hagreeY : ∀ j, n + 1 ≤ j → σ j = y j := by
            intro j hj
            have h1 := hagree j (by omega)
            have hjn : j ≠ n := by omega
            simpa [hjn] using h1
          have he := H σ hagreeY
          rw [he]
          have hnum : numOf (n + 1) σ = numOf n σ := by rw [numOf, hσn]; simp
          rw [hnum]
        · intro σ hagree
          have hσn : σ n = true := by
            have := hagree n (Nat.le_refl n)
            simpa using this
          have hagreeY : ∀ j, n + 1 ≤ j → σ j = y j := by
            intro j hj
            have h1 := hagree j (by omega)
            have hjn : j ≠ n := by omega
            simpa [hjn] using h1
          have he := H σ hagreeY
          rw [he]
          have hnum : numOf (n + 1) σ = 2 ^ n + numOf n σ := by
            rw [numOf]; simp [hσn]; try omega
          rw [hnum]

/-- When the netlist reads only inputs `< n`, `tableEqN` at the all-`false`
prefix is equivalent to agreeing with the truth table on every assignment. -/
theorem tableEqN_iff (n : Nat) (tt : BinStr) (N : Netlist) (hi : N.inputsBelow n) :
    tableEqN n (fun _ => false) (bitOf tt) N = true ↔
      ∀ σ : Nat → Bool, N.eval σ = bitOf tt (numOf n σ) := by
  have h := tableEqN_correct n (fun _ => false) (bitOf tt) N
  constructor
  · intro ht σ
    let σ' : Nat → Bool := fun j => if j < n then σ j else false
    have hagree : ∀ j, n ≤ j → σ' j = (fun _ : Nat => false) j := by
      intro j hj; simp [σ']; omega
    have h1 := h.mp ht σ' hagree
    have h2 : N.eval σ = N.eval σ' :=
      Netlist.eval_ext_lt N n hi σ σ' (by intro j hj; simp [σ', hj])
    have h3 : numOf n σ' = numOf n σ :=
      numOf_congr n σ' σ (by intro j hj; simp [σ', hj])
    rw [h2, h1, h3]
  · intro H
    exact h.mpr (fun σ _ => H σ)

/-! ## The language and its concrete verifier -/

/-- The language of encoded MCSPDAG instances (with a canonical length-`2^n`
truth table). -/
def MCSPDAGLang (x : BinStr) : Prop :=
  ∃ n s tt, decInst x = some (n, s, tt) ∧ tt.length = 2 ^ n ∧ MCSPDAG n s tt

/-- The concrete verifier: decode the instance and witness, check the gate
bound, non-emptiness, well-formedness, the input range, and the truth table. -/
def mcspDAGVerify (x w : BinStr) : Bool :=
  match decInst x, decodeNetlist w with
  | some (n, s, tt), some N =>
      decide (tt.length = 2 ^ n) && decide (N.gates ≠ []) &&
        decide (N.numGates ≤ s) && wellFormedB N && inputsLtN n N &&
        tableEqN n (fun _ => false) (bitOf tt) N
  | _, _ => false

theorem mcspDAGVerify_eq_true_iff (x w : BinStr) (n s : Nat) (tt : BinStr) (N : Netlist)
    (hx : decInst x = some (n, s, tt)) (hw : decodeNetlist w = some N) :
    mcspDAGVerify x w = true ↔
      tt.length = 2 ^ n ∧ N.gates ≠ [] ∧ N.numGates ≤ s ∧
        wellFormedB N = true ∧ inputsLtN n N = true ∧
        tableEqN n (fun _ => false) (bitOf tt) N = true := by
  simp [mcspDAGVerify, hx, hw, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **Witness-encoding formulation.**  `MCSPDAG` holds iff some binary string
codes a netlist that meets the gate bound, is non-empty and well formed, reads
only inputs `< n`, and computes the truth table. -/
theorem mcspDAG_iff_witness (n s : Nat) (tt : BinStr) :
    MCSPDAG n s tt ↔
      ∃ (w : BinStr) (N : Netlist),
        decodeNetlist w = some N ∧ N.gates ≠ [] ∧ N.WellFormed ∧ N.numGates ≤ s ∧
          N.inputsBelow n ∧ ∀ σ : Nat → Bool, N.eval σ = bitOf tt (numOf n σ) := by
  constructor
  · rintro ⟨N, hne, hwf, hg, hinp, he⟩
    exact ⟨encN N, N, decodeNetlist_enc N, hne, hwf, hg, hinp, he⟩
  · rintro ⟨_w, N, _hdec, hne, hwf, hg, hinp, he⟩
    exact ⟨N, hne, hwf, hg, hinp, he⟩

/-- Membership is exactly the unbounded witness condition of `mcspDAGVerify`. -/
theorem mcspDAGLang_iff_verify (x : BinStr) :
    MCSPDAGLang x ↔ ∃ w, mcspDAGVerify x w = true := by
  constructor
  · rintro ⟨n, s, tt, hx, hlen, N, hne, hwf, hg, hinp, he⟩
    refine ⟨encN N, ?_⟩
    exact (mcspDAGVerify_eq_true_iff x (encN N) n s tt N hx (decodeNetlist_enc N)).mpr
      ⟨hlen, hne, hg, (wellFormedB_correct N).mpr hwf,
        (inputsLtN_correct n N).mpr hinp, (tableEqN_iff n tt N hinp).mpr he⟩
  · rintro ⟨w, hw⟩
    cases hx : decInst x with
    | none =>
        unfold mcspDAGVerify at hw
        rw [hx] at hw
        simp at hw
    | some p =>
        obtain ⟨n, s, tt⟩ := p
        cases hc : decodeNetlist w with
        | none =>
            unfold mcspDAGVerify at hw
            rw [hx, hc] at hw
            simp at hw
        | some N =>
            obtain ⟨hlen, hne, hg, hwf, hinp, htab⟩ :=
              (mcspDAGVerify_eq_true_iff x w n s tt N hx hc).mp hw
            have hi : N.inputsBelow n := (inputsLtN_correct n N).mp hinp
            exact ⟨n, s, tt, hx, hlen, N, hne, (wellFormedB_correct N).mp hwf,
              hg, hi, (tableEqN_iff n tt N hi).mp htab⟩

/-! ## Membership in NP, conditional on two named obligations

Unlike the formula case, a polynomial witness-length bound is *not* a theorem
of the codec: `numGates` counts only non-input gates, so a witness may contain
arbitrarily many free input gates (e.g. `[inp 0, inp 0, …]`), and the encoding
of such a netlist is unbounded even though the instance is fixed.  Producing a
short witness requires deleting unreferenced input gates and renumbering
references; we do not formalise that canonicalisation, so we name the bound as
an obligation and prove `InNP` conditionally. -/

/-- The machine obligation: `mcspDAGVerify` is computable in polynomial time. -/
def MCSPDAGVerifierPolyTime : Prop := PolyTime2 mcspDAGVerify

/-- The combinatorial obligation: every satisfiable instance has a witness of
polynomial length.  This needs a pruned-netlist canonicalisation, not
formalised here. -/
def MCSPDAGShortWitness : Prop :=
  ∀ x : BinStr, MCSPDAGLang x →
    ∃ w : BinStr, w.length ≤ 50 * (x.length + 1) ^ 2 ∧ mcspDAGVerify x w = true

/-- **`MCSPDAG ∈ NP`, conditional on the verifier machine and the short-witness
bound.**  No unconditional machine proof is claimed. -/
theorem mcspDAG_inNP_of_verifier (h : MCSPDAGVerifierPolyTime)
    (hb : MCSPDAGShortWitness) : InNP MCSPDAGLang := by
  refine ⟨mcspDAGVerify, h, 2, 50, ?_⟩
  intro x
  constructor
  · intro hL
    exact hb x hL
  · rintro ⟨w, _hwlen, hw⟩
    exact (mcspDAGLang_iff_verify x).mpr ⟨w, hw⟩

/-! ## Sanity checks -/

/-- The negation function, now as a netlist, via the formula embedding. -/
example : MCSPDAG 1 1 [true, false] := by
  refine mcsp_to_mcspDAG ?_
  refine ⟨.not (.inp 0), by simp [Circuit.numGates], ?_, ?_⟩
  · intro i hi
    simp only [Circuit.InpMember] at hi
    omega
  · intro σ
    cases h : σ 0 <;> simp [numOf, bitOf, Circuit.eval, h]

example : ¬ MCSPDAG 0 0 [] := by
  rw [mcspDAG_zero_iff]
  omega

/-! ## Axiom footprints -/

#print axioms mcspDAG_mono
#print axioms mcspDAG_zero_iff
#print axioms mcspDAG_lookup_upper
#print axioms mcsp_to_mcspDAG
#print axioms MCSPDAGToMCSP_refuted
#print axioms decodeNetlist_enc
#print axioms parseN_enc_aux
#print axioms mcspDAG_iff_witness
#print axioms wellFormedB_correct
#print axioms inputsLtN_correct
#print axioms tableEqN_correct
#print axioms tableEqN_iff
#print axioms mcspDAGVerify_eq_true_iff
#print axioms mcspDAGLang_iff_verify
#print axioms mcspDAG_inNP_of_verifier

end PVNP
