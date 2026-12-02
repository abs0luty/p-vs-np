/-
Local verification for MCSP.

The verifier `mcspVerify` of `PVNP.MCSP` (and `mcspDAGVerify` of
`PVNP.MCSPDAG`) has to decode a circuit and then *evaluate* it on `2^n`
assignments.  Realising that evaluation as a `Machine 2` is the interpreter
obligation isolated there as `MCSPVerifierPolyTime`.  This file presents a
different, purely local certificate for the same language.

Certificate format
------------------
A honest witness has three parts:

  `encNat L ++ (encC C ++ table)`

where `L = (encC C).length`, `encC C` is the prefix circuit code of
`PVNP.MCSP`, and `table` is a flat binary string of `2^n * M` bits, `M` being
the number of nodes of `C`.  The bit at position `a * M + j` is the claimed
value of node `j` of `C` on the assignment whose index is `a`.

The verifier decodes `(n, s, tt)` from the instance, reads `L`, parses exactly
one circuit `C` from the next `L + 1` bits, and then checks, for every
assignment index `a < 2^n` and every gate `j < M`, that

  * the stored value of gate `j` is the AND/OR/NOT (or constant/input) of the
    stored values of its two child gates (whose indices are part of the gate
    code), and
  * the stored value of the output gate equals bit `a` of the truth table.

Every check is a fixed local computation: it reads one gate code (whose
references are unary-coded and bounded by the witness) and at most two entries
of the value table.  There is no interpreter: the whole `2^n`-point truth
table is supplied by the certificate, and the verifier only checks consistency
between adjacent entries.  The value table is determined by those local
equations (`evalList_of_local`), so a passing certificate is a genuine
computation trace.

Main results
------------
* `mcspLocal_iff_witness` — for a canonical instance, `MCSPLocal n s tt` holds
  iff a certificate of length `≤ 50 * (|x| + 1)^2` is accepted.
* `mcspLocalLang_iff_verify` — the same at the level of the encoded language.
* `mcspLocal_inNP_of_verifier` — `MCSPLocalLang ∈ NP`, conditional on the
  single named machine obligation `PolyTime2 mcspLocalVerify`.

No `sorry`, no new `axiom`, no `native_decide`; imports are pure Lean 4 core.
-/
import PVNP.MCSPDAG

namespace PVNP

open Tseitin

/-! ## Assignments from indices -/

/-- The input assignment of index `a`: input `j < n` is bit `j` of `a`. -/
def assignOf (n a : Nat) : Nat → Bool := fun j => if j < n then Nat.testBit a j else false

theorem testBit_add_two_pow (x n j : Nat) (hx : x < 2 ^ n) (hj : j < n) :
    (x + 2 ^ n).testBit j = x.testBit j := by
  rw [show x + 2 ^ n = 2 ^ n * 1 + x by rw [Nat.mul_one]; exact Nat.add_comm _ _]
  rw [Nat.testBit_two_pow_mul_add (a := 1) hx j]
  simp [hj]

theorem testBit_add_two_pow_self (x n : Nat) (hx : x < 2 ^ n) :
    (x + 2 ^ n).testBit n = true := by
  rw [show x + 2 ^ n = 2 ^ n * 1 + x by rw [Nat.mul_one]; exact Nat.add_comm _ _]
  rw [Nat.testBit_two_pow_mul_add (a := 1) hx n]
  simp

/-- `numOf` inverts `assignOf` on the first `n` bits.  This is the only fact
needed to compare the certificate's assignment with an arbitrary one. -/
theorem numOf_testBit_lt (n j : Nat) (σ : Nat → Bool) (hj : j < n) :
    (numOf n σ).testBit j = σ j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
      rw [numOf]
      cases hσ : σ n
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        by_cases hjn : j = n
        · rw [hjn, Nat.testBit_lt_two_pow (numOf_lt n σ), hσ]
        · exact ih j (by omega)
      · simp only [ite_true]
        by_cases hjn : j = n
        · rw [hjn, testBit_add_two_pow_self _ _ (numOf_lt n σ), hσ]
        · rw [testBit_add_two_pow _ _ _ (numOf_lt n σ) (by omega)]
          exact ih j (by omega)

/-! ## Local determinism of gate values

The lemmas below say that a list of gate values satisfying the local equations
is exactly the evaluation list of the netlist.  This is what makes the local
certificate sound: no global interpreter is needed, only the local equations. -/

theorem getD_eq_getElem (L : List Bool) (j : Nat) (hj : j < L.length) :
    L.getD j false = L[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

theorem gateList_getD_getElem (gs : List Gate) (j : Nat) (hj : j < gs.length) :
    gs.getD j (Gate.const false) = gs.get ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

theorem map_getD_range (L : List Bool) (j : Nat) (hj : j ≤ L.length) :
    (List.range j).map (fun k => L.getD k false) = L.take j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hjl : j < L.length := by omega
      rw [List.range_succ, List.map_append]
      simp only [List.map_singleton]
      rw [ih (by omega)]
      rw [List.take_succ_eq_append_getElem hjl, getD_eq_getElem L j hjl]

theorem evalListAux_getD_prefix (gs : List Gate) (vals : List Bool) (σ : Nat → Bool)
    (i : Nat) (hi : i < vals.length) :
    (Netlist.evalListAux gs vals σ).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => simp [Netlist.evalListAux]
  | cons g gs ih =>
      show (Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).getD i false
        = vals.getD i false
      have hi' : i < (vals ++ [Gate.eval vals σ g]).length := by simp; omega
      rw [ih (vals ++ [Gate.eval vals σ g]) hi']
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
        ← List.getD_eq_getElem?_getD]

theorem evalListAux_take_prefix (gs : List Gate) (vals : List Bool) (σ : Nat → Bool)
    (k : Nat) (hk : k ≤ vals.length) :
    (Netlist.evalListAux gs vals σ).take k = vals.take k := by
  induction gs generalizing vals with
  | nil => simp [Netlist.evalListAux]
  | cons g gs ih =>
      show (Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).take k = vals.take k
      have hk' : k ≤ (vals ++ [Gate.eval vals σ g]).length := by simp; omega
      rw [ih (vals ++ [Gate.eval vals σ g]) hk']
      rw [List.take_append_of_le_length hk]

/-- The value at absolute position `k` of an evaluation list is the local
computation on the preceding values. -/
theorem evalListAux_getD_eq (gs : List Gate) (vals : List Bool) (σ : Nat → Bool) (k : Nat)
    (hk1 : vals.length ≤ k) (hk2 : k < vals.length + gs.length) :
    (Netlist.evalListAux gs vals σ).getD k false
      = Gate.eval ((Netlist.evalListAux gs vals σ).take k) σ
          (gs.getD (k - vals.length) (Gate.const false)) := by
  induction gs generalizing vals k with
  | nil => simp at hk2; omega
  | cons g gs ih =>
      show (Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).getD k false
        = Gate.eval ((Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).take k) σ
            ((g :: gs).getD (k - vals.length) (Gate.const false))
      by_cases hk : k = vals.length
      · subst hk
        have hprefix : (Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).getD vals.length false
            = Gate.eval vals σ g := by
          have hi : vals.length < (vals ++ [Gate.eval vals σ g]).length := by simp
          rw [evalListAux_getD_prefix gs (vals ++ [Gate.eval vals σ g]) σ vals.length hi]
          rw [getD_snoc]
        rw [hprefix]
        have htake : (Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).take vals.length
            = vals := by
          rw [evalListAux_take_prefix gs (vals ++ [Gate.eval vals σ g]) σ vals.length (by simp)]
          rw [List.take_append_of_le_length (Nat.le_refl vals.length)]
          simp
        rw [htake]
        simp
      · have hkgt : vals.length < k := Nat.lt_of_le_of_ne hk1 (Ne.symm hk)
        have hk1' : (vals ++ [Gate.eval vals σ g]).length ≤ k := by simp; omega
        have hk2' : k < (vals ++ [Gate.eval vals σ g]).length + gs.length := by
          simp only [List.length_append, List.length_cons] at hk2 ⊢
          omega
        rw [ih (vals ++ [Gate.eval vals σ g]) k hk1' hk2']
        congr 1
        rw [show k - vals.length = (k - vals.length - 1) + 1 by omega,
          List.getD_cons_succ]
        congr 1
        simp only [List.length_append, List.length_singleton]
        omega

/-- Local form of the evaluation list: the value of gate `j` is the gate
operation applied to the prefix of values before `j`. -/
theorem evalList_getD_take (gs : List Gate) (σ : Nat → Bool)
    (j : Nat) (hj : j < gs.length) :
    (Netlist.evalList gs σ).getD j false
      = Gate.eval ((Netlist.evalList gs σ).take j) σ (gs.getD j (Gate.const false)) := by
  have h := evalListAux_getD_eq gs [] σ j (by simp) (by simpa using hj)
  simpa [Netlist.evalList] using h

/-- **Determinism.**  A value list satisfying the local equations for every
gate is exactly the evaluation list. -/
theorem evalListAux_of_local (gs : List Gate) (σ : Nat → Bool) (vals : List Bool) (l : Nat)
    (hlen : vals.length = l + gs.length)
    (h : ∀ j (_hj : j < gs.length),
        vals.getD (l + j) false
          = Gate.eval (vals.take (l + j)) σ (gs.getD j (Gate.const false))) :
    vals = Netlist.evalListAux gs (vals.take l) σ := by
  induction gs generalizing l vals with
  | nil =>
      simp only [List.length_nil, Nat.add_zero] at hlen
      rw [Netlist.evalListAux]
      rw [List.take_of_length_le (by omega)]
  | cons g gs ih =>
      have h0 := h 0 (Nat.zero_lt_succ gs.length)
      simp only [Nat.add_zero, List.getD_cons_zero] at h0
      have hlen' : vals.length = (l + 1) + gs.length := by
        simp only [List.length_cons] at hlen; omega
      have hl : l < vals.length := by omega
      have htake : vals.take (l + 1) = vals.take l ++ [Gate.eval (vals.take l) σ g] := by
        rw [List.take_succ_eq_append_getElem hl, ← getD_eq_getElem vals l hl, h0]
      rw [Netlist.evalListAux, ← htake]
      apply ih vals (l + 1) hlen'
      intro j hj
      have hj' : j + 1 < (g :: gs).length := by simp; omega
      have hjj := h (j + 1) hj'
      simp only [List.getD_cons_succ] at hjj
      have hidx : (l + 1) + j = l + (j + 1) := by omega
      rw [hidx]
      exact hjj

theorem evalList_of_local (gs : List Gate) (σ : Nat → Bool) (vals : List Bool)
    (hlen : vals.length = gs.length)
    (h : ∀ j (_hj : j < gs.length),
        vals.getD j false = Gate.eval (vals.take j) σ (gs.getD j (Gate.const false))) :
    vals = Netlist.evalList gs σ := by
  have h0 : vals.length = 0 + gs.length := by simpa using hlen
  have hh : ∀ j (hj : j < gs.length),
      vals.getD (0 + j) false
        = Gate.eval (vals.take (0 + j)) σ (gs.getD j (Gate.const false)) := by
    intro j hj; simpa using h j hj
  have := evalListAux_of_local gs σ vals 0 h0 hh
  simpa [Netlist.evalList] using this

/-! ## The local check -/

/-- The `a`-th block of the value table, of width `M` (the gate count). -/
def valBlock (table : BinStr) (M a : Nat) : List Bool :=
  (List.range M).map (fun j => bitOf table (a * M + j))

/-- All gate equations for one assignment. -/
def gateOK (gs : List Gate) (vals : List Bool) (σ : Nat → Bool) : Bool :=
  (List.range gs.length).all (fun j =>
    vals.getD j false == Gate.eval (vals.take j) σ (gs.getD j (Gate.const false)))

/-- The gate equations and the output equation for assignment index `a`. -/
def assignOK (n : Nat) (gs : List Gate) (table : BinStr) (tt : BinStr) (a : Nat) : Bool :=
  let σ := assignOf n a
  let M := gs.length
  let vals := valBlock table M a
  gateOK gs vals σ && (vals.getD (M - 1) false == bitOf tt (numOf n σ))

/-- The complete local check: all assignments and all gates. -/
def localCheck (n : Nat) (gs : List Gate) (table : BinStr) (tt : BinStr) : Bool :=
  (List.range (2 ^ n)).all (fun a => assignOK n gs table tt a)

/-- The honest value table for a netlist: block `a` is the evaluation list
under assignment `a`. -/
def localTable (n : Nat) (gs : List Gate) : BinStr :=
  (List.range (2 ^ n * gs.length)).map
    (fun k => (Netlist.evalList gs (assignOf n (k / gs.length))).getD (k % gs.length) false)

theorem localTable_length (n : Nat) (gs : List Gate) :
    (localTable n gs).length = 2 ^ n * gs.length := by
  simp [localTable]

theorem valBlock_length (table : BinStr) (M a : Nat) :
    (valBlock table M a).length = M := by
  simp [valBlock]

theorem bitOf_localTable (n M a j : Nat) (gs : List Gate) (hM : gs.length = M)
    (hMpos : 0 < M) (ha : a < 2 ^ n) (hj : j < M) :
    bitOf (localTable n gs) (a * M + j)
      = (Netlist.evalList gs (assignOf n a)).getD j false := by
  have hk : a * M + j < 2 ^ n * M := by
    have h1 : a + 1 ≤ 2 ^ n := Nat.succ_le_of_lt ha
    have h2 : (a + 1) * M ≤ 2 ^ n * M := Nat.mul_le_mul_right M h1
    have h3 : a * M + j < (a + 1) * M := by
      rw [Nat.succ_mul]; omega
    exact Nat.lt_of_lt_of_le h3 h2
  have hdiv : (a * M + j) / M = a := by
    rw [Nat.mul_comm a M, Nat.mul_add_div hMpos a j, Nat.div_eq_of_lt hj]
    omega
  have hmod : (a * M + j) % M = j :=
    Nat.mul_add_mod_of_lt (a := a) (b := M) (c := j) hj
  unfold bitOf localTable
  rw [hM]
  rw [List.getElem?_map, List.getElem?_range hk]
  simp only [Option.map_some, Option.getD_some, hdiv, hmod]

theorem valBlock_localTable (n M a : Nat) (gs : List Gate) (hM : gs.length = M)
    (ha : a < 2 ^ n) :
    valBlock (localTable n gs) M a = Netlist.evalList gs (assignOf n a) := by
  unfold valBlock
  rw [show (List.range M).map (fun j => bitOf (localTable n gs) (a * M + j))
        = (List.range M).map (fun j => (Netlist.evalList gs (assignOf n a)).getD j false) from ?_]
  · rw [map_getD_range (Netlist.evalList gs (assignOf n a)) M
        (by rw [Netlist.evalList_length]; omega)]
    rw [List.take_of_length_le (by rw [Netlist.evalList_length]; omega)]
  · apply List.map_congr_left
    intro j hj
    have hj' : j < M := List.mem_range.mp hj
    exact bitOf_localTable n M a j gs hM (Nat.lt_of_le_of_lt (Nat.zero_le j) hj') ha hj'

/-! ## Local checks characterise the truth table -/

theorem localCheck_sound (n : Nat) (tt : BinStr) (C : Circuit) (table : BinStr)
    (hinp : ∀ i, Circuit.InpMember i C → i < n)
    (hlocal : localCheck n (ofCircuit C).gates table tt = true) :
    ∀ σ, Circuit.eval σ C = bitOf tt (numOf n σ) := by
  intro σ
  let a := numOf n σ
  have ha : a < 2 ^ n := numOf_lt n σ
  let gs := (ofCircuit C).gates
  let M := gs.length
  let σa := assignOf n a
  have hassign : ∀ j, j < n → σa j = σ j := by
    intro j hj
    simp [σa, a, assignOf, hj, numOf_testBit_lt n j σ hj]
  have hall := List.all_eq_true.mp hlocal
  have ha_mem : a ∈ List.range (2 ^ n) := List.mem_range.mpr ha
  have hassignOK := hall a ha_mem
  rw [assignOK, Bool.and_eq_true] at hassignOK
  obtain ⟨hgate, hout⟩ := hassignOK
  have hout_true : (valBlock table M a).getD (M - 1) false
      = bitOf tt (numOf n σa) := by
    have := hout
    simpa [σa] using this
  have hgates : ∀ j (hj : j < gs.length),
      (valBlock table M a).getD j false
        = Gate.eval ((valBlock table M a).take j) σa (gs.getD j (Gate.const false)) := by
    intro j hj
    have hmem : j ∈ List.range gs.length := List.mem_range.mpr hj
    have h := List.all_eq_true.mp hgate j hmem
    simpa [σa] using h
  have hvals : valBlock table M a = Netlist.evalList gs σa := by
    apply evalList_of_local gs σa (valBlock table M a)
    · rw [valBlock_length, show gs.length = M from rfl]
    · intro j hj
      exact hgates j hj
  have hN : (ofCircuit C).eval σa = bitOf tt (numOf n σa) := by
    show (Netlist.evalList gs σa).getD (gs.length - 1) false = bitOf tt (numOf n σa)
    rw [← hvals]
    exact hout_true
  have hext : (ofCircuit C).eval σ = (ofCircuit C).eval σa :=
    Netlist.eval_ext_lt (ofCircuit C) n (ofCircuit_inputsBelow C n hinp) σ σa
      (fun j hj => (hassign j hj).symm)
  have hnum : numOf n σa = numOf n σ :=
    numOf_congr n σa σ hassign
  rw [← ofCircuit_eval C σ, hext, hN, hnum]

theorem localCheck_complete (n : Nat) (tt : BinStr) (C : Circuit)
    (heval : ∀ σ, Circuit.eval σ C = bitOf tt (numOf n σ)) :
    localCheck n (ofCircuit C).gates (localTable n (ofCircuit C).gates) tt = true := by
  unfold localCheck
  apply List.all_eq_true.mpr
  intro a ha
  have ha' : a < 2 ^ n := List.mem_range.mp ha
  unfold assignOK
  rw [Bool.and_eq_true]
  constructor
  · unfold gateOK
    apply List.all_eq_true.mpr
    intro j hj
    have hj' : j < (ofCircuit C).gates.length := List.mem_range.mp hj
    rw [valBlock_localTable n (ofCircuit C).gates.length a (ofCircuit C).gates rfl ha']
    rw [evalList_getD_take (ofCircuit C).gates (assignOf n a) j hj']
    simp
  · rw [valBlock_localTable n (ofCircuit C).gates.length a (ofCircuit C).gates rfl ha']
    have hN : (Netlist.evalList (ofCircuit C).gates (assignOf n a)).getD
        ((ofCircuit C).gates.length - 1) false
        = bitOf tt (numOf n (assignOf n a)) := by
      show (ofCircuit C).eval (assignOf n a) = bitOf tt (numOf n (assignOf n a))
      rw [ofCircuit_eval]
      exact heval (assignOf n a)
    rw [hN]
    simp

/-! ## Parsing the certificate -/

/-- Parse exactly `k` gates, returning the remaining value table. -/
def takeGates : Nat → BinStr → Option (List Gate × BinStr)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
      match parseG bs with
      | none => none
      | some (g, rest) =>
          match takeGates k rest with
          | none => none
          | some (gs, r) => some (g :: gs, r)

theorem takeGates_enc (gs : List Gate) (rest : BinStr) :
    takeGates gs.length (encGs gs ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      rw [show encGs (g :: gs) ++ rest = encG g ++ (encGs gs ++ rest) by
        simp [encGs, List.append_assoc]]
      rw [show (g :: gs).length = gs.length + 1 from rfl]
      simp only [takeGates]
      rw [parseG_enc g (encGs gs ++ rest)]
      dsimp only
      rw [ih]

/-! ## The verifier -/

/-- The local verifier.  The witness is `encNat L ++ encC C ++ table`; the
verifier parses the circuit and then checks the value table locally. -/
def mcspLocalVerify (x w : BinStr) : Bool :=
  match decInst x with
  | none => false
  | some (n, s, tt) =>
      match takeUnary w with
      | (L, r) =>
          match parseC (L + 1) r with
          | none => false
          | some (C, table) =>
              decide (tt.length = 2 ^ n) && decide (C.numGates ≤ s) &&
                inputsLt n C && localCheck n (ofCircuit C).gates table tt

theorem mcspLocalVerify_eq_true_iff (x w : BinStr) (n s : Nat) (tt : BinStr)
    (L : Nat) (r : BinStr) (C : Circuit) (table : BinStr)
    (hx : decInst x = some (n, s, tt)) (hw : takeUnary w = (L, r))
    (hc : parseC (L + 1) r = some (C, table)) :
    mcspLocalVerify x w = true ↔
      tt.length = 2 ^ n ∧ C.numGates ≤ s ∧ inputsLt n C = true ∧
        localCheck n (ofCircuit C).gates table tt = true := by
  simp [mcspLocalVerify, hx, hw, hc, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The honest witness for a circuit. -/
def localWitness (n : Nat) (C : Circuit) : BinStr :=
  encNat (encC C).length ++ (encC C ++ localTable n (ofCircuit C).gates)

theorem localWitness_takeUnary (n : Nat) (C : Circuit) :
    takeUnary (localWitness n C)
      = ((encC C).length, encC C ++ localTable n (ofCircuit C).gates) := by
  unfold localWitness
  rw [takeUnary_encNat]

theorem localWitness_parseC (n : Nat) (C : Circuit) :
    parseC ((encC C).length + 1) (encC C ++ localTable n (ofCircuit C).gates)
      = some (C, localTable n (ofCircuit C).gates) :=
  parseC_enc C _

/-! ## The polynomial witness bound -/

theorem Circuit.size_le_two_numGates_add_one (C : Circuit) :
    C.size ≤ 2 * C.numGates + 1 := by
  induction C with
  | inp i => simp [Circuit.size, Circuit.numGates]
  | and a b iha ihb => simp [Circuit.size, Circuit.numGates]; omega
  | or a b iha ihb => simp [Circuit.size, Circuit.numGates]; omega
  | not a ih => simp [Circuit.size, Circuit.numGates]; omega

/-- The honest witness has length `2L + 1 + 2^n * M`, where `L` is the circuit
code length and `M ≤ 2s + 1` its node count.  Both are polynomial in `|x|`. -/
theorem localWitness_length (x : BinStr) (n s : Nat) (tt : BinStr) (C : Circuit)
    (hx : decInst x = some (n, s, tt)) (hlen : tt.length = 2 ^ n)
    (hg : C.numGates ≤ s) (hi : ∀ i, Circuit.InpMember i C → i < n) :
    (localWitness n C).length ≤ 50 * (x.length + 1) ^ 2 := by
  obtain ⟨_hnx, hsx, httx⟩ := decInst_spec x n s tt hx
  have hMX : (ofCircuit C).gates.length = C.size := emit_length C 0
  have hMle : (ofCircuit C).gates.length ≤ 2 * C.numGates + 1 := by
    rw [hMX]; exact Circuit.size_le_two_numGates_add_one C
  have hMleX : (ofCircuit C).gates.length ≤ 2 * x.length + 1 := by
    have : C.numGates ≤ x.length := Nat.le_trans hg hsx
    omega
  have hLbound : (encC C).length ≤ (n + 3) * (C.numGates + 1) + 3 * C.numGates :=
    encC_length C n hi
  have hLle : (encC C).length ≤ (x.length + 3) * (x.length + 1) + 3 * x.length := by
    have hn3 : n + 3 ≤ x.length + 3 := by omega
    have hg1 : C.numGates + 1 ≤ x.length + 1 := by omega
    have h1 := Nat.mul_le_mul hn3 hg1
    have h2 : 3 * C.numGates ≤ 3 * x.length :=
      Nat.mul_le_mul_left 3 (Nat.le_trans hg hsx)
    omega
  have hpow : 2 ^ n ≤ x.length := by
    rw [← hlen]; exact httx
  calc
    (localWitness n C).length
        = 2 * (encC C).length + 1 + 2 ^ n * (ofCircuit C).gates.length := by
          unfold localWitness
          simp only [List.length_append, localTable_length, encNat,
            List.length_replicate, List.length_singleton]
          omega
    _ ≤ 2 * ((x.length + 3) * (x.length + 1) + 3 * x.length) + 1
          + x.length * (2 * x.length + 1) := by
          apply Nat.add_le_add
          · apply Nat.add_le_add
            · exact Nat.mul_le_mul_left 2 hLle
            · exact Nat.le_refl 1
          · exact Nat.mul_le_mul hpow hMleX
    _ ≤ 50 * (x.length + 1) ^ 2 := by grind

/-! ## The equivalence -/

/-- **Completeness of the local verifier.**  A circuit of the right size yields
an accepted certificate of polynomial length. -/
theorem mcspLocal_verify_of_mcsp (x : BinStr) (n s : Nat) (tt : BinStr) (C : Circuit)
    (hx : decInst x = some (n, s, tt)) (hlen : tt.length = 2 ^ n)
    (hg : C.numGates ≤ s) (hi : ∀ i, Circuit.InpMember i C → i < n)
    (he : ∀ σ, Circuit.eval σ C = bitOf tt (numOf n σ)) :
    ∃ w, w.length ≤ 50 * (x.length + 1) ^ 2 ∧ mcspLocalVerify x w = true := by
  refine ⟨localWitness n C, localWitness_length x n s tt C hx hlen hg hi, ?_⟩
  have hcheck := localCheck_complete n tt C he
  have hinp : inputsLt n C = true := (inputsLt_correct n C).mpr hi
  unfold mcspLocalVerify
  rw [hx]
  dsimp only
  rw [localWitness_takeUnary n C]
  rw [localWitness_parseC n C]
  simp [hlen, hg, hinp, hcheck]

/-- **Soundness of the local verifier.**  An accepted certificate proves that
its circuit computes the truth table; the local equations reconstruct the
evaluation trace. -/
theorem mcspLocal_verify_spec (x : BinStr) (n s : Nat) (tt : BinStr)
    (hx : decInst x = some (n, s, tt)) (w : BinStr)
    (hv : mcspLocalVerify x w = true) :
    tt.length = 2 ^ n ∧ MCSP n s tt := by
  cases ht : takeUnary w with
  | mk L r =>
      cases hp : parseC (L + 1) r with
      | none =>
          simp [mcspLocalVerify, hx, ht, hp] at hv
      | some p =>
          obtain ⟨C, table⟩ := p
          obtain ⟨hlen, hg, hinp, hloc⟩ :=
            (mcspLocalVerify_eq_true_iff x w n s tt L r C table hx ht hp).mp hv
          have hi : ∀ i, Circuit.InpMember i C → i < n := (inputsLt_correct n C).mp hinp
          exact ⟨hlen, C, hg, hi, localCheck_sound n tt C table hi hloc⟩

theorem mcsp_of_mcspLocal_verify (x : BinStr) (n s : Nat) (tt : BinStr)
    (hx : decInst x = some (n, s, tt)) (w : BinStr)
    (hv : mcspLocalVerify x w = true) : MCSP n s tt :=
  (mcspLocal_verify_spec x n s tt hx w hv).2

/-- The canonical predicate: the truth table has the right length and a formula
of size `≤ s` computes it.  This is `MCSP` restricted to canonical instances. -/
def MCSPLocal (n s : Nat) (tt : BinStr) : Prop := tt.length = 2 ^ n ∧ MCSP n s tt

/-- **The local witness form of MCSP.**  `MCSPLocal n s tt` holds iff the
encoded instance accepts a certificate of length `≤ 50 * (|inst| + 1)^2`. -/
theorem mcspLocal_iff_witness (n s : Nat) (tt : BinStr) :
    MCSPLocal n s tt ↔
      ∃ w, w.length ≤ 50 * ((encInst n s tt).length + 1) ^ 2 ∧
        mcspLocalVerify (encInst n s tt) w = true := by
  constructor
  · rintro ⟨hlen, C, hg, hi, he⟩
    exact mcspLocal_verify_of_mcsp (encInst n s tt) n s tt C (decInst_enc n s tt) hlen hg hi he
  · rintro ⟨w, _hwlen, hv⟩
    exact mcspLocal_verify_spec (encInst n s tt) n s tt (decInst_enc n s tt) w hv

/-- The encoded language of local MCSP instances. -/
def MCSPLocalLang (x : BinStr) : Prop :=
  ∃ n s tt, decInst x = some (n, s, tt) ∧ MCSPLocal n s tt

theorem mcspLocalLang_iff_verify (x : BinStr) :
    MCSPLocalLang x ↔
      ∃ w, w.length ≤ 50 * (x.length + 1) ^ 2 ∧ mcspLocalVerify x w = true := by
  constructor
  · rintro ⟨n, s, tt, hx, hlen, C, hg, hi, he⟩
    exact mcspLocal_verify_of_mcsp x n s tt C hx hlen hg hi he
  · rintro ⟨w, _hwlen, hv⟩
    cases hx : decInst x with
    | none =>
        unfold mcspLocalVerify at hv
        rw [hx] at hv
        simp at hv
    | some p =>
        obtain ⟨n, s, tt⟩ := p
        obtain ⟨hlen, hC⟩ := mcspLocal_verify_spec x n s tt hx w hv
        exact ⟨n, s, tt, hx, hlen, hC⟩

/-! ## Membership in NP, conditional on the machine -/

/-- The machine obligation: `mcspLocalVerify` is computable in polynomial time.
Unlike `MCSPVerifierPolyTime` (an interpreter over `2^n` inputs), this only
requires a machine that reads a gate code and a bounded window of the value
table, checks one local Boolean equation, and moves to the next block. -/
def MCSPLocalVerifierPolyTime : Prop := PolyTime2 mcspLocalVerify

/-- **`MCSPLocalLang ∈ NP`, conditional on the local verifier machine.**  The
polynomial witness bound is a theorem (`localWitness_length`). -/
theorem mcspLocal_inNP_of_verifier (h : MCSPLocalVerifierPolyTime) : InNP MCSPLocalLang := by
  refine ⟨mcspLocalVerify, h, 2, 50, ?_⟩
  intro x
  exact mcspLocalLang_iff_verify x

/-! ## Axiom footprints -/

#print axioms numOf_testBit_lt
#print axioms evalList_of_local
#print axioms valBlock_localTable
#print axioms localCheck_sound
#print axioms localCheck_complete
#print axioms takeGates_enc
#print axioms mcspLocal_verify_of_mcsp
#print axioms mcspLocal_verify_spec
#print axioms mcspLocal_iff_witness
#print axioms mcspLocalLang_iff_verify
#print axioms mcspLocal_inNP_of_verifier

end PVNP
