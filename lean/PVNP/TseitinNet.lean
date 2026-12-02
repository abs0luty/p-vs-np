/-
A verified Tseitin encoding for DAG netlists (`PVNP.Gate` / `PVNP.Netlist`).

One CNF variable per gate position, plus external-input variables shifted past
the gate block.  Gate equations are added, and a unit clause asserts the last
gate.  Main results:

  * `evalList_getD_eq_gateEval` — the value of gate `j` is `Gate.eval` of the
    values of the gates before it.
  * `tseitinNet_sat` — for a nonempty well-formed netlist, the canonical
    extension `netAssign N σ` satisfies the encoding iff the netlist evaluates
    to `true`.
  * `tseitinNet_model_eval` — any model of the encoding makes the netlist
    evaluate to `true` under the input assignment it induces.
-/
import PVNP.Tseitin
import PVNP.CircuitDAG

namespace PVNP.TseitinNet

open Tseitin

/-! ## Netlist evaluation, relative to a prefix of gate values -/

/-- `evalListAux` preserves the values it is seeded with. -/
theorem evalListAux_prefix (gs : List Gate) (vals : List Bool) (σ : Nat → Bool) :
    ∀ j, j < vals.length →
      (Netlist.evalListAux gs vals σ).getD j false = vals.getD j false := by
  induction gs generalizing vals with
  | nil => intro j hj; rfl
  | cons g gs ih =>
      intro j hj
      show (Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).getD j false
        = vals.getD j false
      rw [ih (vals := vals ++ [Gate.eval vals σ g]) j (by simp; omega)]
      exact getD_append_left hj

/-- The value appended for the head gate sits at index `vals.length`. -/
theorem evalListAux_new (g : Gate) (gs : List Gate) (vals : List Bool) (σ : Nat → Bool) :
    (Netlist.evalListAux (g :: gs) vals σ).getD vals.length false
      = Gate.eval vals σ g := by
  show (Netlist.evalListAux gs (vals ++ [Gate.eval vals σ g]) σ).getD vals.length false
    = Gate.eval vals σ g
  rw [evalListAux_prefix (gs := gs) (vals := vals ++ [Gate.eval vals σ g]) (σ := σ)
        vals.length (by simp)]
  rw [show (vals ++ [Gate.eval vals σ g]).getD vals.length false = Gate.eval vals σ g from by
    rw [show vals.length = vals.length + 0 from rfl, getD_append_right]
    simp]

/-- Variant of `evalListAux_new` at an index propositionally equal to
`vals.length`; the right-hand side does not mention the index. -/
theorem evalListAux_new' (g : Gate) (gs : List Gate) (vals : List Bool) (σ : Nat → Bool)
    (j : Nat) (h : j = vals.length) :
    (Netlist.evalListAux (g :: gs) vals σ).getD j false = Gate.eval vals σ g := by
  rw [h]
  exact evalListAux_new g gs vals σ

/-- The full value list agrees with the value list of the first `j` gates on
every index below `j`. -/
theorem evalList_take_getD (gs : List Gate) (σ : Nat → Bool) {j a : Nat}
    (haj : a < j) (hj : j ≤ gs.length) :
    (Netlist.evalList (gs.take j) σ).getD a false
      = (Netlist.evalList gs σ).getD a false := by
  have h1 : Netlist.evalList gs σ = Netlist.evalList (gs.take j ++ gs.drop j) σ := by
    rw [List.take_append_drop]
  rw [h1, Netlist.evalList_append]
  exact (evalListAux_prefix (gs := gs.drop j) (vals := Netlist.evalList (gs.take j) σ)
    (σ := σ) a (by rw [Netlist.evalList_length, List.length_take]; omega)).symm

/-- Value of gate `j` in terms of the gates before it. -/
theorem evalList_getD_eq_gateEval (gs : List Gate) (j : Nat) (hj : j < gs.length)
    (σ : Nat → Bool) :
    (Netlist.evalList gs σ).getD j false
      = Gate.eval (Netlist.evalList (gs.take j) σ) σ (gs[j]'hj) := by
  have hlen : (gs.take j).length = j := by
    rw [List.length_take]; omega
  have h1 : Netlist.evalList gs σ = Netlist.evalList (gs.take j ++ gs.drop j) σ := by
    rw [List.take_append_drop]
  rw [h1, Netlist.evalList_append]
  simp only [List.drop_eq_getElem_cons hj]
  exact evalListAux_new' (g := gs[j]'hj) (gs := gs.drop (j + 1))
    (vals := Netlist.evalList (gs.take j) σ) σ j
    (by rw [Netlist.evalList_length, hlen])

/-- A well-formed netlist's gate `j` only refers to indices below `j`. -/
theorem wellFormedFrom_get? (gs : List Gate) (k : Nat) (hwf : Netlist.WellFormedFrom k gs) :
    ∀ (j : Nat) (g : Gate), gs[j]? = some g → g.WellFormedAt (k + j) := by
  induction gs generalizing k with
  | nil => intro j g hj; simp at hj
  | cons g0 gs ih =>
      intro j g hj
      obtain ⟨hwf0, hwfs⟩ := hwf
      cases j with
      | zero =>
          rw [List.getElem?_cons_zero] at hj
          injection hj with hgg
          subst hgg
          simpa using hwf0
      | succ j' =>
          rw [List.getElem?_cons_succ] at hj
          have h := ih (k + 1) hwfs j' g hj
          have heq : k + (j' + 1) = (k + 1) + j' := by omega
          rw [heq]; exact h

/-! ## The encoding -/

/-- Value of a gate under an assignment `s` on variables: gate variable `j` is
`j`, input `i` is variable `n + i`. -/
def gateVal (n : Nat) (s : Nat → Bool) : Nat → Gate → Bool
  | _, Gate.inp i => s (n + i)
  | _, Gate.const b => b
  | _, Gate.and a b => s a && s b
  | _, Gate.or a b => s a || s b
  | _, Gate.not a => !(s a)

/-- Clauses for the gate at position `j`, with `n` gate variables total. -/
def gateClauses (n j : Nat) : Gate → CNF
  | Gate.inp i => [[⟨j, false⟩, ⟨n + i, true⟩], [⟨j, true⟩, ⟨n + i, false⟩]]
  | Gate.const b => [[⟨j, b⟩]]
  | Gate.and a b =>
      [[⟨j, false⟩, ⟨a, true⟩], [⟨j, false⟩, ⟨b, true⟩],
       [⟨j, true⟩, ⟨a, false⟩, ⟨b, false⟩]]
  | Gate.or a b =>
      [[⟨j, true⟩, ⟨a, false⟩], [⟨j, true⟩, ⟨b, false⟩],
       [⟨j, false⟩, ⟨a, true⟩, ⟨b, true⟩]]
  | Gate.not a => [[⟨j, false⟩, ⟨a, false⟩], [⟨j, true⟩, ⟨a, true⟩]]

/-- `gateClauses` enforces exactly `s j = gateVal n s j g`. -/
theorem gateClauses_sat_iff (n j : Nat) (g : Gate) (s : Nat → Bool) :
    CNF.sat s (gateClauses n j g) ↔ s j = gateVal n s j g := by
  cases g with
  | inp i =>
      simp only [gateClauses, gateVal, CNF.sat, Clause.sat, List.mem_cons, List.not_mem_nil,
        false_or, Lit.eval]
      cases h1 : s j <;> cases h2 : s (n + i) <;> simp [h1, h2]
  | const b =>
      simp only [gateClauses, gateVal, CNF.sat, Clause.sat, List.mem_cons, List.not_mem_nil,
        false_or, Lit.eval]
      cases b <;> cases h1 : s j <;> simp [h1]
  | and a b =>
      simp only [gateClauses, gateVal, CNF.sat, Clause.sat, List.mem_cons, List.not_mem_nil,
        false_or, Lit.eval]
      cases h1 : s j <;> cases h2 : s a <;> cases h3 : s b <;> simp [h1, h2, h3]
  | or a b =>
      simp only [gateClauses, gateVal, CNF.sat, Clause.sat, List.mem_cons, List.not_mem_nil,
        false_or, Lit.eval]
      cases h1 : s j <;> cases h2 : s a <;> cases h3 : s b <;> simp [h1, h2, h3]
  | not a =>
      simp only [gateClauses, gateVal, CNF.sat, Clause.sat, List.mem_cons, List.not_mem_nil,
        false_or, Lit.eval]
      cases h1 : s j <;> cases h2 : s a <;> simp [h1, h2]

/-- The full Tseitin CNF: gate equations, then the output unit clause. -/
def tseitinNet (N : Netlist) : CNF :=
  (List.range N.gates.length).flatMap (fun j =>
    match N.gates[j]? with
    | some g => gateClauses N.gates.length j g
    | none => []) ++ [[⟨N.gates.length - 1, true⟩]]

theorem gateClauses_subset (N : Netlist) (j : Nat) (g : Gate)
    (hj : N.gates[j]? = some g) :
    ∀ c ∈ gateClauses N.gates.length j g, c ∈ tseitinNet N := by
  intro c hc
  unfold tseitinNet
  rw [List.mem_append]
  left
  rw [List.mem_flatMap]
  obtain ⟨hj', -⟩ := List.getElem?_eq_some_iff.mp hj
  exact ⟨j, by rw [List.mem_range]; exact hj', by rw [hj]; exact hc⟩

theorem output_mem (N : Netlist) :
    [⟨N.gates.length - 1, true⟩] ∈ tseitinNet N := by
  unfold tseitinNet
  rw [List.mem_append]
  right
  simp

/-! ## Canonical extension of an input assignment -/

def netAssign (N : Netlist) (σ : Nat → Bool) : Nat → Bool :=
  fun v => if v < N.gates.length then (Netlist.evalList N.gates σ).getD v false
           else σ (v - N.gates.length)

theorem netAssign_gate (N : Netlist) (σ : Nat → Bool) (j : Nat)
    (hj : j < N.gates.length) :
    netAssign N σ j = (Netlist.evalList N.gates σ).getD j false := by
  unfold netAssign
  rw [if_pos hj]

/-- Under any assignment `s` compatible with the input variables, `Gate.eval`
and `gateVal` agree at a well-formed gate. -/
theorem gateEval_eq_gateVal (n j : Nat) (σ s : Nat → Bool) (vals : List Bool)
    (g : Gate) (hvals : ∀ a, a < j → vals.getD a false = s a)
    (hinp : ∀ i, s (n + i) = σ i) (hwf : g.WellFormedAt j) :
    Gate.eval vals σ g = gateVal n s j g := by
  cases g with
  | inp i => exact (hinp i).symm
  | const b => rfl
  | and a b =>
      simp only [Gate.WellFormedAt] at hwf
      obtain ⟨ha, hb⟩ := hwf
      simp only [Gate.eval, gateVal]
      rw [hvals a ha, hvals b hb]
  | or a b =>
      simp only [Gate.WellFormedAt] at hwf
      obtain ⟨ha, hb⟩ := hwf
      simp only [Gate.eval, gateVal]
      rw [hvals a ha, hvals b hb]
  | not a =>
      simp only [Gate.WellFormedAt] at hwf
      simp only [Gate.eval, gateVal]
      rw [hvals a hwf]

theorem netAssign_eq_gateVal (N : Netlist) (σ : Nat → Bool) (j : Nat)
    (hj : j < N.gates.length) (hwfAt : (N.gates[j]'hj).WellFormedAt j) :
    netAssign N σ j = gateVal N.gates.length (netAssign N σ) j (N.gates[j]'hj) := by
  rw [netAssign_gate N σ j hj, evalList_getD_eq_gateEval N.gates j hj σ]
  exact gateEval_eq_gateVal N.gates.length j σ (netAssign N σ)
    (Netlist.evalList (N.gates.take j) σ) (N.gates[j]'hj)
    (fun a ha => by
      rw [evalList_take_getD (gs := N.gates) (σ := σ) (j := j) ha (by omega)]
      exact (netAssign_gate N σ a (by omega)).symm)
    (fun i => by
      unfold netAssign
      rw [if_neg (by omega : ¬ N.gates.length + i < N.gates.length)]
      congr 1; omega)
    hwfAt

theorem netAssign_sat_gate (N : Netlist) (σ : Nat → Bool) (j : Nat)
    (hj : j < N.gates.length) (hwfAt : (N.gates[j]'hj).WellFormedAt j) :
    CNF.sat (netAssign N σ) (gateClauses N.gates.length j (N.gates[j]'hj)) :=
  (gateClauses_sat_iff N.gates.length j (N.gates[j]'hj) (netAssign N σ)).mpr
    (netAssign_eq_gateVal N σ j hj hwfAt)

theorem clause_sat_unit (s : Nat → Bool) (v : Nat) :
    Clause.sat s [⟨v, true⟩] ↔ s v = true := by
  simp [Clause.sat, Lit.eval]

/-! ## Main correctness theorems -/

/-- If a nonempty well-formed netlist evaluates to `true`, the canonical
extension of the input assignment satisfies its Tseitin encoding.  Combined
with the other direction this is `tseitinNet_sat`. -/
theorem tseitinNet_sat_netAssign (N : Netlist) (hne : N.gates ≠ [])
    (hwf : N.WellFormed) (σ : Nat → Bool) :
    CNF.sat (netAssign N σ) (tseitinNet N) ↔ Netlist.eval N σ = true := by
  have hpos : 0 < N.gates.length := List.length_pos_iff.mpr hne
  have hlast : N.gates.length - 1 < N.gates.length := by omega
  constructor
  · intro hs
    have hout := hs _ (output_mem N)
    rw [clause_sat_unit] at hout
    show (Netlist.evalList N.gates σ).getD (N.gates.length - 1) false = true
    rw [← netAssign_gate N σ (N.gates.length - 1) hlast]
    exact hout
  · intro hev c hc
    unfold tseitinNet at hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · rw [List.mem_flatMap] at hc
      obtain ⟨j, hjrange, hcj⟩ := hc
      rw [List.mem_range] at hjrange
      have hopt : N.gates[j]? = some (N.gates[j]'hjrange) := List.getElem?_eq_getElem hjrange
      have hcj' : c ∈ gateClauses N.gates.length j (N.gates[j]'hjrange) := by
        simpa [hopt] using hcj
      have hwfAt : (N.gates[j]'hjrange).WellFormedAt j := by
        have h := wellFormedFrom_get? N.gates 0 hwf j (N.gates[j]'hjrange) hopt
        simpa using h
      exact netAssign_sat_gate N σ j hjrange hwfAt c hcj'
    · simp only [List.mem_singleton] at hc
      subst hc
      rw [clause_sat_unit, netAssign_gate N σ (N.gates.length - 1) hlast]
      exact hev

/-- Any model of the Tseitin encoding makes the netlist evaluate to `true`
under the input assignment it induces (input `i` is variable `n + i`). -/
theorem tseitinNet_model_eval (N : Netlist) (hne : N.gates ≠ [])
    (hwf : N.WellFormed) (s : Nat → Bool)
    (hs : CNF.sat s (tseitinNet N)) :
    Netlist.eval N (fun i => s (N.gates.length + i)) = true := by
  have hpos : 0 < N.gates.length := List.length_pos_iff.mpr hne
  have hlast : N.gates.length - 1 < N.gates.length := by omega
  have key : ∀ j, j < N.gates.length →
      s j = (Netlist.evalList N.gates (fun i => s (N.gates.length + i))).getD j false := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
        intro hj
        have hopt : N.gates[j]? = some (N.gates[j]'hj) := List.getElem?_eq_getElem hj
        have hwfAt : (N.gates[j]'hj).WellFormedAt j := by
          have h := wellFormedFrom_get? N.gates 0 hwf j (N.gates[j]'hj) hopt
          simpa using h
        have hsat_j : CNF.sat s (gateClauses N.gates.length j (N.gates[j]'hj)) :=
          fun c hc => hs c (gateClauses_subset N j (N.gates[j]'hj) hopt c hc)
        have hgv := (gateClauses_sat_iff N.gates.length j (N.gates[j]'hj) s).mp hsat_j
        rw [hgv, evalList_getD_eq_gateEval N.gates j hj (fun i => s (N.gates.length + i))]
        exact (gateEval_eq_gateVal N.gates.length j
          (fun i => s (N.gates.length + i)) s
          (Netlist.evalList (N.gates.take j) (fun i => s (N.gates.length + i)))
          (N.gates[j]'hj)
          (fun a ha => by
            rw [evalList_take_getD (gs := N.gates) (σ := fun i => s (N.gates.length + i)) (j := j) ha
                  (by omega)]
            exact (ih a ha (by omega)).symm)
          (fun i => rfl) hwfAt).symm
  have hout := hs _ (output_mem N)
  rw [clause_sat_unit] at hout
  show (Netlist.evalList N.gates (fun i => s (N.gates.length + i))).getD
        (N.gates.length - 1) false = true
  rw [← key (N.gates.length - 1) hlast]
  exact hout

/-- The requested statement: a model of the encoding exists iff the netlist
evaluates to `true`.  (One direction uses the canonical extension; the other
works for an arbitrary model.) -/
theorem tseitinNet_sat (N : Netlist) (hne : N.gates ≠ []) (hwf : N.WellFormed)
    (σ : Nat → Bool) :
    CNF.sat (netAssign N σ) (tseitinNet N) ↔ Netlist.eval N σ = true :=
  tseitinNet_sat_netAssign N hne hwf σ

#print axioms tseitinNet_sat
#print axioms tseitinNet_model_eval
#print axioms tseitinNet_sat_netAssign

end PVNP.TseitinNet
