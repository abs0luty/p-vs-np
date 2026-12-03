/-
Serialising CNF formulas to binary strings, with a verified decoder, and a
`Machine 1` that emits the serialisation of a small input-dependent CNF family
directly on its work tape.

Layout (prefix-free, two-bit tags):

    formula start  `11`      clause start `10`
    literal start  `01`      terminator   `00`

    literal  := 01 polarity (1^var 0)
    clause   := 10 literal* 00
    formula  := 11 clause* 00

`decCNF_encCNF` proves the roundtrip `decCNF (encCNF C) = C` for every CNF.

`emitMachine` copies nothing but emits, for each input bit `b`, the eight-bit
block of the unit clause `[[⟨0, b⟩]]`, bracketed by the formula tags.  The run
is computed exactly in `run_emit_aux`, and `emitMachine_polyTime` proves
`PVNP.CNFMapPolyTime unitBitCNF`.  See the header of the file in the report for
where the general `witnessLenCNF` construction stops.

No `sorry`, no new `axiom`, no `native_decide`.
-/
import PVNP.CookLevinLang

namespace PVNP

open Tseitin

open Tseitin

def encLit (l : Lit) : BinStr :=
  [false, true] ++ [l.pos] ++ (List.replicate l.var true ++ [false])

def parseUnary : BinStr → Nat × BinStr
  | [] => (0, [])
  | true :: r => let p := parseUnary r; (p.1 + 1, p.2)
  | false :: r => (0, r)

theorem parseUnary_snd_length_le : ∀ bs : BinStr, (parseUnary bs).2.length ≤ bs.length
  | [] => by simp [parseUnary]
  | true :: r => by
      have ih := parseUnary_snd_length_le r
      simp only [parseUnary, List.length_cons]
      omega
  | false :: r => by simp [parseUnary]

theorem parseUnary_replicate (n : Nat) (rest : BinStr) :
    parseUnary (List.replicate n true ++ false :: rest) = (n, rest) := by
  induction n with
  | zero => simp [parseUnary]
  | succ n ih =>
      rw [List.replicate_succ]
      simp only [List.cons_append, parseUnary]
      rw [ih]

def parseLit (bs : BinStr) : Option (Lit × BinStr) :=
  match bs with
  | false :: true :: p :: r => let pr := parseUnary r; some (Lit.mk pr.1 p, pr.2)
  | _ => none

theorem parseLit_snd_length_lt (bs : BinStr) (l : Lit) (r : BinStr)
    (h : parseLit bs = some (l, r)) : r.length < bs.length := by
  unfold parseLit at h
  split at h
  · rename_i p rest
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have := parseUnary_snd_length_le rest
    simp only [List.length_cons] at this ⊢
    omega
  · simp at h

theorem parseLit_encLit (l : Lit) (rest : BinStr) :
    parseLit (encLit l ++ rest) = some (l, rest) := by
  unfold encLit parseLit
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [parseUnary_replicate]

def parseLits : BinStr → Option (List Lit × BinStr)
  | false :: false :: r => some ([], r)
  | false :: true :: r =>
      match h : parseLit (false :: true :: r) with
      | some (l, r') =>
          match parseLits r' with
          | some (ls, r'') => some (l :: ls, r'')
          | none => none
      | none => none
  | _ => none
termination_by bs => bs.length
decreasing_by exact parseLit_snd_length_lt (false :: true :: r) l r' h


theorem parseLits_snd_length_lt (bs : BinStr) :
    ∀ (ls : List Lit) (r : BinStr), parseLits bs = some (ls, r) → r.length < bs.length := by
  have H : ∀ n, ∀ (bs' : BinStr), bs'.length = n →
      ∀ (ls : List Lit) (r : BinStr), parseLits bs' = some (ls, r) → r.length < bs'.length := by
    intro n
    refine Nat.strongRecOn (motive := fun n => ∀ (bs' : BinStr), bs'.length = n →
      ∀ (ls : List Lit) (r : BinStr), parseLits bs' = some (ls, r) →
        r.length < bs'.length) n ?_
    intro m ih bs' hlen ls r h
    cases bs' with
    | nil => simp [parseLits] at h
    | cons b t =>
        cases b with
        | true => simp [parseLits] at h
        | false =>
            cases t with
            | nil => simp [parseLits] at h
            | cons b2 t2 =>
                cases b2 with
                | false =>
                    simp only [parseLits] at h
                    obtain ⟨rfl, rfl⟩ := h
                    simp only [List.length_cons]; omega
                | true =>
                    cases hpl : parseLit (false :: true :: t2) with
                    | none =>
                        have hdef : parseLits (false :: true :: t2) = none := by
                          rw [parseLits, hpl]
                        rw [hdef] at h; simp at h
                    | some p =>
                        obtain ⟨l, r'⟩ := p
                        cases hpr : parseLits r' with
                        | none =>
                            have hdef : parseLits (false :: true :: t2) = none := by
                              rw [parseLits, hpl]; simp only [hpr]
                            rw [hdef] at h; simp at h
                        | some q =>
                            have hdef : parseLits (false :: true :: t2) = some (l :: q.1, q.2) := by
                              rw [parseLits, hpl]; simp only [hpr]
                            rw [hdef] at h
                            obtain ⟨rfl, rfl⟩ := Option.some.inj h
                            have h1 : r'.length < (false :: true :: t2).length :=
                              parseLit_snd_length_lt _ l r' hpl
                            have h2 := ih r'.length (by omega) r' rfl q.1 q.2 hpr
                            omega
  exact H bs.length bs rfl

theorem parseLits_encLits (ls : List Lit) (rest : BinStr) :
    parseLits (ls.flatMap encLit ++ ([false, false] ++ rest)) = some (ls, rest) := by
  induction ls with
  | nil =>
      show parseLits (false :: false :: rest) = some ([], rest)
      simp only [parseLits]
  | cons l ls ih =>
      simp only [List.flatMap_cons, List.append_assoc]
      have hinput : encLit l ++ (ls.flatMap encLit ++ ([false, false] ++ rest))
          = false :: true :: ((l.pos :: (List.replicate l.var true ++ [false]))
              ++ (ls.flatMap encLit ++ ([false, false] ++ rest))) := by
        unfold encLit
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [hinput]
      rw [parseLits]
      have hp : parseLit (false :: true :: ((l.pos :: (List.replicate l.var true ++ [false]))
              ++ (ls.flatMap encLit ++ ([false, false] ++ rest))))
            = some (l, ls.flatMap encLit ++ ([false, false] ++ rest)) := by
        have := parseLit_encLit l (ls.flatMap encLit ++ ([false, false] ++ rest))
        simpa [encLit, List.cons_append, List.nil_append, List.append_assoc] using this
      rw [hp]
      simp only [ih]

/-! clauses -/
def encClause (c : Clause) : BinStr :=
  [true, false] ++ (c.flatMap encLit ++ [false, false])

def parseClause : BinStr → Option (Clause × BinStr)
  | true :: false :: r => parseLits r
  | _ => none

theorem parseClause_snd_length_lt (bs : BinStr) (c : Clause) (r : BinStr)
    (h : parseClause bs = some (c, r)) : r.length < bs.length := by
  unfold parseClause at h
  split at h
  · rename_i r0
    have := parseLits_snd_length_lt r0 c r h
    simp only [List.length_cons] at this ⊢
    omega
  · simp at h

theorem parseClause_encClause (c : Clause) (rest : BinStr) :
    parseClause (encClause c ++ rest) = some (c, rest) := by
  have hinput : encClause c ++ rest
      = true :: false :: (c.flatMap encLit ++ ([false, false] ++ rest)) := by
    unfold encClause
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [hinput]
  show parseLits (c.flatMap encLit ++ ([false, false] ++ rest)) = some (c, rest)
  rw [parseLits_encLits]

/-! formulas -/
def parseClauses : BinStr → Option (CNF × BinStr)
  | false :: false :: r => some ([], r)
  | true :: false :: r =>
      match h : parseClause (true :: false :: r) with
      | some (c, r') =>
          match parseClauses r' with
          | some (Cs, r'') => some (c :: Cs, r'')
          | none => none
      | none => none
  | _ => none
termination_by bs => bs.length
decreasing_by exact parseClause_snd_length_lt (true :: false :: r) c r' h


theorem parseClauses_snd_length_lt (bs : BinStr) :
    ∀ (Cs : CNF) (r : BinStr), parseClauses bs = some (Cs, r) → r.length < bs.length := by
  have H : ∀ n, ∀ (bs' : BinStr), bs'.length = n →
      ∀ (Cs : CNF) (r : BinStr), parseClauses bs' = some (Cs, r) → r.length < bs'.length := by
    intro n
    refine Nat.strongRecOn (motive := fun n => ∀ (bs' : BinStr), bs'.length = n →
      ∀ (Cs : CNF) (r : BinStr), parseClauses bs' = some (Cs, r) →
        r.length < bs'.length) n ?_
    intro m ih bs' hlen Cs r h
    cases bs' with
    | nil => simp [parseClauses] at h
    | cons b t =>
        cases b with
        | false =>
            cases t with
            | nil => simp [parseClauses] at h
            | cons b2 t2 =>
                cases b2 with
                | false =>
                    simp only [parseClauses] at h
                    obtain ⟨rfl, rfl⟩ := h
                    simp only [List.length_cons]; omega
                | true => simp [parseClauses] at h
        | true =>
            cases t with
            | nil => simp [parseClauses] at h
            | cons b2 t2 =>
                cases b2 with
                | true => simp [parseClauses] at h
                | false =>
                    cases hpc : parseClause (true :: false :: t2) with
                    | none =>
                        have hdef : parseClauses (true :: false :: t2) = none := by
                          rw [parseClauses, hpc]
                        rw [hdef] at h; simp at h
                    | some p =>
                        obtain ⟨c, r'⟩ := p
                        cases hpr : parseClauses r' with
                        | none =>
                            have hdef : parseClauses (true :: false :: t2) = none := by
                              rw [parseClauses, hpc]; simp only [hpr]
                            rw [hdef] at h; simp at h
                        | some q =>
                            have hdef : parseClauses (true :: false :: t2) = some (c :: q.1, q.2) := by
                              rw [parseClauses, hpc]; simp only [hpr]
                            rw [hdef] at h
                            obtain ⟨rfl, rfl⟩ := Option.some.inj h
                            have h1 : r'.length < (true :: false :: t2).length :=
                              parseClause_snd_length_lt _ c r' hpc
                            have h2 := ih r'.length (by omega) r' rfl q.1 q.2 hpr
                            omega
  exact H bs.length bs rfl

theorem parseClauses_encClauses (Cs : CNF) (rest : BinStr) :
    parseClauses (Cs.flatMap encClause ++ ([false, false] ++ rest)) = some (Cs, rest) := by
  induction Cs with
  | nil =>
      show parseClauses (false :: false :: rest) = some ([], rest)
      simp only [parseClauses]
  | cons c Cs ih =>
      simp only [List.flatMap_cons, List.append_assoc]
      have hinput : encClause c ++ (Cs.flatMap encClause ++ ([false, false] ++ rest))
          = true :: false :: ((c.flatMap encLit ++ [false, false])
              ++ (Cs.flatMap encClause ++ ([false, false] ++ rest))) := by
        unfold encClause
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [hinput]
      rw [parseClauses]
      have hp : parseClause (true :: false :: ((c.flatMap encLit ++ [false, false])
              ++ (Cs.flatMap encClause ++ ([false, false] ++ rest))))
            = some (c, Cs.flatMap encClause ++ ([false, false] ++ rest)) := by
        have := parseClause_encClause c (Cs.flatMap encClause ++ ([false, false] ++ rest))
        simpa [encClause, List.cons_append, List.nil_append, List.append_assoc] using this
      rw [hp]
      simp only [ih]

def encCNF (C : CNF) : BinStr :=
  [true, true] ++ (C.flatMap encClause ++ [false, false])

def decCNF (bs : BinStr) : CNF :=
  match bs with
  | true :: true :: r =>
      match parseClauses r with
      | some (Cs, _) => Cs
      | none => []
  | _ => []

theorem decCNF_encCNF (C : CNF) : decCNF (encCNF C) = C := by
  have hinput : encCNF C = true :: true :: (C.flatMap encClause ++ ([false, false] ++ [])) := by
    unfold encCNF
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [hinput]
  show (match parseClauses (C.flatMap encClause ++ ([false, false] ++ [])) with
        | some (Cs, _) => Cs
        | none => []) = C
  rw [parseClauses_encClauses]

/-- The eight-bit block emitted for one input bit: the encoding of the unit
clause `[[⟨0, b⟩]]`. -/
def unitBlock (b : Bool) : BinStr :=
  [true, false, false, true, b, false, false, false]

/-- One unit clause `[[⟨0, b⟩]]` per input bit, all on variable `0`. -/
def unitBitCNF (x : BinStr) : CNF :=
  x.map (fun b => [Lit.mk 0 b])

theorem encClause_unit (b : Bool) : encClause [Lit.mk 0 b] = unitBlock b := by
  simp [encClause, encLit, unitBlock]

theorem encCNF_unitBitCNF (x : BinStr) :
    encCNF (unitBitCNF x) = [true, true] ++ x.flatMap unitBlock ++ [false, false] := by
  unfold encCNF unitBitCNF
  rw [List.flatMap_map]
  rw [show (fun b => encClause [Lit.mk 0 b]) = unitBlock from by
    funext b; exact encClause_unit b]
  rw [List.append_assoc]




def st (n : Nat) (h : n < 12) : Fin 12 := ⟨n, h⟩

def emitMachine : Machine 1 where
  Q := 12
  start := st 0 (by decide)
  isHalt := fun q => decide (q.val = 11)
  accept := fun _ => true
  step := fun q σ w =>
    match q.val with
    | 0 => (st 1 (by decide), true, Dir.R, fun _ => Dir.N)
    | 1 => (st 2 (by decide), true, Dir.R, fun _ => Dir.N)
    | 2 => if (σ 0).isSome then (st 3 (by decide), true, Dir.R, fun _ => Dir.N)
           else (st 10 (by decide), false, Dir.R, fun _ => Dir.N)
    | 3 => (st 4 (by decide), false, Dir.R, fun _ => Dir.N)
    | 4 => (st 5 (by decide), false, Dir.R, fun _ => Dir.N)
    | 5 => (st 6 (by decide), true, Dir.R, fun _ => Dir.N)
    | 6 => (st 7 (by decide), (σ 0).getD false, Dir.R, fun _ => Dir.N)
    | 7 => (st 8 (by decide), false, Dir.R, fun _ => Dir.N)
    | 8 => (st 9 (by decide), false, Dir.R, fun _ => Dir.N)
    | 9 => (st 2 (by decide), false, Dir.R, fun _ => Dir.R)
    | 10 => (st 11 (by decide), false, Dir.N, fun _ => Dir.N)
    | _ => (st 11 (by decide), false, Dir.N, fun _ => Dir.N)

theorem emitMachine_absorbing : Absorbing emitMachine := by
  intro q σ w h
  have hq : q.val = 11 := of_decide_eq_true h
  have hqfin : q = st 11 (by decide) := by
    apply Fin.ext
    rw [hq]
    rfl
  subst hqfin
  simp [emitMachine, st]

theorem tape_R (L : List Bool) (b : Bool) :
    Tape.move (Tape.write (⟨L, false, []⟩ : Tape) b) Dir.R = ⟨b :: L, false, []⟩ := by
  simp [Tape.move, Tape.write, Tape.moveR]

theorem tape_N (L : List Bool) (b : Bool) :
    Tape.move (Tape.write (⟨L, false, []⟩ : Tape) b) Dir.N = ⟨L, b, []⟩ := by
  simp [Tape.move, Tape.write]

theorem intape_read_append_cons (pre rest : BinStr) (b : Bool) :
    InTape.read ⟨pre ++ b :: rest, pre.length⟩ = some b := by
  unfold InTape.read
  rw [List.getElem?_append_right (by simp)]
  simp

-- try one step
example (pre rest : BinStr) (b : Bool) (L : List Bool) :
    stepCfg emitMachine
      { state := st 2 (by decide), inputs := fun _ => ⟨pre ++ b :: rest, pre.length⟩,
        work := ⟨L, false, []⟩ }
    = { state := st 3 (by decide), inputs := fun _ => ⟨pre ++ b :: rest, pre.length⟩,
        work := ⟨true :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ b :: rest, pre.length⟩ : InTape) = some b :=
    intape_read_append_cons pre rest b
  unfold stepCfg
  simp only [emitMachine, st]
  rw [hr]
  rfl


theorem step_from2 (pre rest : BinStr) (b : Bool) (L : List Bool) :
    stepCfg emitMachine
      { state := st 2 (by decide), inputs := fun _ => ⟨pre ++ b :: rest, pre.length⟩,
        work := ⟨L, false, []⟩ }
    = { state := st 3 (by decide), inputs := fun _ => ⟨pre ++ b :: rest, pre.length⟩,
        work := ⟨true :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ b :: rest, pre.length⟩ : InTape) = some b :=
    intape_read_append_cons pre rest b
  unfold stepCfg
  simp only [emitMachine, st]
  rw [hr]
  rfl

theorem step_from3 (it : InTape) (L : List Bool) :
    stepCfg emitMachine
      { state := st 3 (by decide), inputs := fun _ => it, work := ⟨L, false, []⟩ }
    = { state := st 4 (by decide), inputs := fun _ => it, work := ⟨false :: L, false, []⟩ } := rfl

theorem step_from4 (it : InTape) (L : List Bool) :
    stepCfg emitMachine
      { state := st 4 (by decide), inputs := fun _ => it, work := ⟨L, false, []⟩ }
    = { state := st 5 (by decide), inputs := fun _ => it, work := ⟨false :: L, false, []⟩ } := rfl

theorem step_from5 (it : InTape) (L : List Bool) :
    stepCfg emitMachine
      { state := st 5 (by decide), inputs := fun _ => it, work := ⟨L, false, []⟩ }
    = { state := st 6 (by decide), inputs := fun _ => it, work := ⟨true :: L, false, []⟩ } := rfl

theorem step_from6 (pre rest : BinStr) (b : Bool) (L : List Bool) :
    stepCfg emitMachine
      { state := st 6 (by decide), inputs := fun _ => ⟨pre ++ b :: rest, pre.length⟩,
        work := ⟨L, false, []⟩ }
    = { state := st 7 (by decide), inputs := fun _ => ⟨pre ++ b :: rest, pre.length⟩,
        work := ⟨b :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre ++ b :: rest, pre.length⟩ : InTape) = some b :=
    intape_read_append_cons pre rest b
  unfold stepCfg
  simp only [emitMachine, st]
  rw [hr]
  rfl

theorem step_from7 (it : InTape) (L : List Bool) :
    stepCfg emitMachine
      { state := st 7 (by decide), inputs := fun _ => it, work := ⟨L, false, []⟩ }
    = { state := st 8 (by decide), inputs := fun _ => it, work := ⟨false :: L, false, []⟩ } := rfl

theorem step_from8 (it : InTape) (L : List Bool) :
    stepCfg emitMachine
      { state := st 8 (by decide), inputs := fun _ => it, work := ⟨L, false, []⟩ }
    = { state := st 9 (by decide), inputs := fun _ => it, work := ⟨false :: L, false, []⟩ } := rfl

theorem step_from9 (it : InTape) (L : List Bool) :
    stepCfg emitMachine
      { state := st 9 (by decide), inputs := fun _ => it, work := ⟨L, false, []⟩ }
    = { state := st 2 (by decide), inputs := fun _ => it.move Dir.R,
        work := ⟨false :: L, false, []⟩ } := rfl


theorem run_add_steps (M : Machine 1) (a b : Nat) (c : Config 1 M) :
    run M (a + b) c = run M b (run M a c) := by
  induction b with
  | zero => simp [run]
  | succ b ih =>
      rw [Nat.add_succ, run, ih, run]

theorem intape_read_length (pre : BinStr) :
    InTape.read (⟨pre, pre.length⟩ : InTape) = none := by
  unfold InTape.read
  exact List.getElem?_eq_none_iff.mpr (Nat.le_refl _)

def bitsEnc (x : BinStr) : BinStr := x.flatMap unitBlock

theorem run_block (pre rest : BinStr) (b : Bool) (L : List Bool) :
    run emitMachine 8
      { state := st 2 (by decide), inputs := fun _ => ⟨pre ++ b :: rest, pre.length⟩,
        work := ⟨L, false, []⟩ }
    = { state := st 2 (by decide), inputs := fun _ => ⟨pre ++ b :: rest, pre.length + 1⟩,
        work := ⟨(unitBlock b).reverse ++ L, false, []⟩ } := by
  simp only [run]
  rw [step_from2, step_from3, step_from4, step_from5, step_from6, step_from7, step_from8]
  rw [step_from9]
  rfl

theorem step_from2_none (pre : BinStr) (L : List Bool) :
    stepCfg emitMachine
      { state := st 2 (by decide), inputs := fun _ => ⟨pre, pre.length⟩,
        work := ⟨L, false, []⟩ }
    = { state := st 10 (by decide), inputs := fun _ => ⟨pre, pre.length⟩,
        work := ⟨false :: L, false, []⟩ } := by
  have hr : InTape.read (⟨pre, pre.length⟩ : InTape) = none := intape_read_length pre
  unfold stepCfg
  simp only [emitMachine, st]
  rw [hr]
  rfl

theorem step_from10 (it : InTape) (L : List Bool) :
    stepCfg emitMachine
      { state := st 10 (by decide), inputs := fun _ => it, work := ⟨L, false, []⟩ }
    = { state := st 11 (by decide), inputs := fun _ => it, work := ⟨L, false, []⟩ } := rfl

theorem run_emit_aux (emitted : List Bool) (pre rest : BinStr) :
    (run emitMachine (8 * rest.length + 2)
      { state := st 2 (by decide), inputs := fun _ => ⟨pre ++ rest, pre.length⟩,
        work := ⟨emitted.reverse, false, []⟩ }).state = st 11 (by decide) ∧
    Tape.content (run emitMachine (8 * rest.length + 2)
      { state := st 2 (by decide), inputs := fun _ => ⟨pre ++ rest, pre.length⟩,
        work := ⟨emitted.reverse, false, []⟩ }).work
      = emitted ++ bitsEnc rest ++ [false, false] := by
  induction rest generalizing pre emitted with
  | nil =>
      simp only [List.append_nil, List.flatMap_nil, List.length_nil, Nat.mul_zero, Nat.zero_add]
      simp only [run]
      rw [step_from2_none, step_from10]
      refine ⟨rfl, ?_⟩
      simp only [bitsEnc, List.flatMap_nil, Tape.content, List.reverse_cons, List.reverse_nil,
        List.reverse_reverse, List.nil_append, List.append_nil, List.singleton_append,
        List.append_assoc]
  | cons b rest ih =>
      rw [show 8 * (b :: rest).length + 2 = 8 + (8 * rest.length + 2) by
        simp only [List.length_cons]; omega]
      rw [run_add_steps, run_block]
      rw [show (pre ++ b :: rest) = (pre ++ [b]) ++ rest by simp,
          show pre.length + 1 = (pre ++ [b]).length by simp,
          ← List.reverse_append]
      simpa only [bitsEnc, List.flatMap_cons, List.append_assoc] using ih (emitted ++ unitBlock b) (pre ++ [b])

theorem step_from0 (x : BinStr) :
    stepCfg emitMachine (startCfg emitMachine (fun _ : Fin 1 => x))
    = { state := st 1 (by decide), inputs := fun _ => (⟨x, 0⟩ : InTape),
        work := ⟨[true], false, []⟩ } := rfl

theorem step_from1 (x : BinStr) :
    stepCfg emitMachine
      { state := st 1 (by decide), inputs := fun _ => (⟨x, 0⟩ : InTape),
        work := ⟨[true], false, []⟩ }
    = { state := st 2 (by decide), inputs := fun _ => (⟨x, 0⟩ : InTape),
        work := ⟨[true, true], false, []⟩ } := rfl

theorem emitMachine_run (x : BinStr) :
    (run emitMachine (8 * x.length + 4) (startCfg emitMachine (fun _ : Fin 1 => x))).state
        = st 11 (by decide) ∧
    Tape.content (run emitMachine (8 * x.length + 4)
      (startCfg emitMachine (fun _ : Fin 1 => x))).work = encCNF (unitBitCNF x) := by
  have h4 : 8 * x.length + 4 = 2 + (8 * x.length + 2) := by omega
  rw [h4, run_add_steps]
  simp only [run]
  rw [step_from0, step_from1]
  have haux := run_emit_aux [true, true] [] x
  simp only [List.nil_append, List.reverse_cons, List.reverse_nil] at haux
  rw [encCNF_unitBitCNF]
  exact haux

theorem polyTimeWord_unitBitCNF : PolyTimeWord (fun x => encCNF (unitBitCNF x)) := by
  refine ⟨emitMachine, 1, 10, emitMachine_absorbing, fun x => ⟨8 * x.length + 4, ?_, ?_, ?_⟩⟩
  · simp only [Nat.pow_one]; omega
  · have hs := (emitMachine_run x).1
    rw [hs]
    rfl
  · exact (emitMachine_run x).2

theorem cnfMapPolyTime_unitBitCNF : CNFMapPolyTime unitBitCNF :=
  ⟨encCNF, polyTimeWord_unitBitCNF⟩

/-! ## The residual obligation for `witnessLenCNF` -/

/-- The exact missing ingredient for the general Cook–Levin family: a `Machine 1`
that, on input `x`, writes the serialisation `encCNF (witnessLenCNF M cT degT B x)`
on its work tape in polynomial time.  Building it requires (i) a machine-level
compiler from the two-tape verifier `M` to a bit emitter, i.e. a machine that
emits the gate list of `tapeNetlist2 M (padHorizon c degT B x) x.length (B x)`,
(ii) a counter that enumerates `ℓ = 0, …, B x` on the single work tape, and
(iii) the selector/disjunction layer of `orCNF` (fresh selector per disjunct,
`(¬yᵢ ∨ c)` for each clause `c`) with the `pinInputs` block.  None of these is
built here. -/
def EmitsWitnessLenCNF (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat) : Prop :=
  PolyTimeWord (fun x => encCNF (witnessLenCNF M cT degT B x))

/-- The named residual obligation is exactly enough to discharge
`CNFMapPolyTime`: take the serialiser to be `encCNF`. -/
theorem cnfMapPolyTime_of_emits (M : Machine 2) (cT degT : Nat) (B : BinStr → Nat)
    (h : EmitsWitnessLenCNF M cT degT B) :
    CNFMapPolyTime (witnessLenCNF M cT degT B) :=
  ⟨encCNF, h⟩




/-! ## Axiom footprints -/

#print axioms decCNF_encCNF
#print axioms encCNF_unitBitCNF
#print axioms emitMachine_absorbing
#print axioms run_emit_aux
#print axioms emitMachine_run
#print axioms polyTimeWord_unitBitCNF
#print axioms cnfMapPolyTime_unitBitCNF
#print axioms cnfMapPolyTime_of_emits

end PVNP
