/-
Arity representation and the structural scan.

This file continues `PVNP/GateParse.lean`.  The arity stack of `runToks` only ever
holds the values `1` and `2`: `pushArity` pushes `1` or `2`, and `consume` turns
`2` into `1` or pops a `1`.  So one bit per slot suffices, with

  `1 ↦ false`,  `2 ↦ true`.

Part 1 settles that representation: `aritiesToBits` maps a stack to bits,
`consumeBitStack` / `pushBitStack` are the bit operations, and
`consume_bits` / `pushArity_bits` prove that they commute with
`consume` / `pushArity` on well-formed stacks (`StackOk`: every entry is `1` or
`2`).  `runToks_eq_runPend` then shows the whole stack run is captured by a
single nonnegative counter, `sumStack` = the sum of the entries = the number of
unfilled slots, and `runPend_one_iff` identifies the verdict with `runToks`.

Part 2 builds the scan machine `scanM` that reads one staged token per cell from
two input tapes (tape 0: "arity nonzero"; tape 1: "arity two") and drives the
slot counter on the work tape, rejecting on underflow and accepting iff the
counter is zero at the end.  Proved: `scanM_absorbing`, `scanM_init_step`, the
per-token cycle `scanM_token`, `scanM_underflow`/`scanM_underflow1`/`scanM_underflow2`,
`scanM_end`, and the staged-bit alignment `arityNZ_getElem?` /
`arityTwo_getElem?`.  The iteration `scanM_verdict_gen` proves the full-list
verdict `ScanMachineVerdict`, and `scanM_verdict_eq_runToks` identifies the
machine's acceptance with `runToks ts [1] = some []`.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateParse`.
-/
import PVNP.GateParse

namespace PVNP

/-! ## 1. One bit per arity slot -/

/-- Bit encoding of an arity value: `1 ↦ false`, `2 ↦ true`. -/
def arityBit : Nat → Bool
  | 1 => false
  | _ => true

/-- A stack is well formed when every entry is `1` or `2`. -/
def StackOk (s : List Nat) : Prop := ∀ a ∈ s, a = 1 ∨ a = 2

theorem StackOk_nil : StackOk [] := by intro a ha; simp at ha

theorem StackOk_one : StackOk [1] := by
  intro a ha
  simp only [List.mem_singleton] at ha
  exact Or.inl ha

/-- The bit image of a stack. -/
def aritiesToBits (s : List Nat) : List Bool := s.map arityBit

/-- Consume one slot in the bit representation.  A `true` slot (arity `2`)
becomes `false` (arity `1`); a `false` slot (arity `1`) is popped. -/
def consumeBitStack : List Bool → List Bool
  | []            => []
  | false :: rest => rest
  | true :: rest  => false :: rest

/-- Push a slot with the given arity in the bit representation. -/
def pushBitStack (s : List Bool) (a : Nat) : List Bool :=
  if a = 0 then s else (if a = 1 then false else true) :: s

/-- Sum of the entries: the number of unfilled slots. -/
def sumStack : List Nat → Nat
  | []      => 0
  | a :: as => a + sumStack as

/-- **Consumption commutes with the bit encoding.** -/
theorem consume_bits (s : List Nat) (hok : StackOk s) :
    aritiesToBits (consume s) = consumeBitStack (aritiesToBits s) := by
  rcases s with _ | ⟨b, bs⟩
  · rfl
  · have hb := hok b List.mem_cons_self
    rcases hb with rfl | rfl
    · rfl
    · show aritiesToBits (consume (2 :: bs)) = consumeBitStack (aritiesToBits (2 :: bs))
      have hcons : consume (2 :: bs) = 1 :: bs := rfl
      rw [hcons]
      rfl

/-- **Pushing commutes with the bit encoding.** -/
theorem pushArity_bits (s : List Nat) (a : Nat)
    (ha : a = 0 ∨ a = 1 ∨ a = 2) :
    aritiesToBits (pushArity s a) = pushBitStack (aritiesToBits s) a := by
  rcases ha with rfl | rfl | rfl <;>
    simp [pushArity, pushBitStack, aritiesToBits, arityBit]

/-- Consumption preserves well-formedness. -/
theorem StackOk_consume (s : List Nat) (hok : StackOk s) : StackOk (consume s) := by
  intro a ha
  rcases s with _ | ⟨b, bs⟩
  · simp [consume] at ha
  · have hb := hok b List.mem_cons_self
    rcases hb with rfl | rfl
    · have hmem : a ∈ bs := by simpa [consume] using ha
      exact hok a (List.mem_cons_of_mem _ hmem)
    · have hcons : consume (2 :: bs) = 1 :: bs := rfl
      rw [hcons] at ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact Or.inl rfl
      · exact hok a (List.mem_cons_of_mem _ hmem)

theorem tokArity_cases (t : UCTok) :
    tokArity t = 0 ∨ tokArity t = 1 ∨ tokArity t = 2 := by
  cases t <;> simp [tokArity]

/-- Pushing preserves well-formedness. -/
theorem StackOk_pushArity (s : List Nat) (a : Nat)
    (ha : a = 0 ∨ a = 1 ∨ a = 2) (hok : StackOk s) : StackOk (pushArity s a) := by
  intro x hx
  rcases ha with rfl | rfl | rfl
  · simpa [pushArity] using hok x hx
  · have hp : pushArity s 1 = 1 :: s := by simp [pushArity]
    rw [hp] at hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Or.inl rfl
    · exact hok x hmem
  · have hp : pushArity s 2 = 2 :: s := by simp [pushArity]
    rw [hp] at hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Or.inr rfl
    · exact hok x hmem

/-- `stepTok` preserves well-formedness. -/
theorem StackOk_stepTok (s : List Nat) (t : UCTok) (s' : List Nat)
    (hok : StackOk s) (h : stepTok s t = some s') : StackOk s' := by
  rcases s with _ | ⟨b, bs⟩
  · simp [stepTok] at h
  · have hb := hok b List.mem_cons_self
    have hb0 : b ≠ 0 := by rcases hb with rfl | rfl <;> decide
    rw [stepTok_cons b bs t hb0] at h
    injection h with h'
    rw [← h']
    exact StackOk_pushArity _ _ (tokArity_cases t) (StackOk_consume _ hok)

/-- `runToks` preserves well-formedness. -/
theorem runToks_stackOk (ts : List UCTok) (s : List Nat) :
    StackOk s → ∀ s', runToks ts s = some s' → StackOk s' := by
  induction ts generalizing s with
  | nil =>
      intro hok s' h
      simp only [runToks, Option.some.injEq] at h
      rw [← h]; exact hok
  | cons t ts ih =>
      intro hok s' h
      simp only [runToks] at h
      cases hst : stepTok s t with
      | none => rw [hst] at h; simp at h
      | some s1 =>
          rw [hst] at h
          exact ih s1 (StackOk_stepTok s t s1 hok hst) s' h

/-- The sum of a well-formed empty-sum stack is empty. -/
theorem eq_nil_of_sum_zero (s : List Nat) (hok : StackOk s) (h : sumStack s = 0) :
    s = [] := by
  rcases s with _ | ⟨a, as⟩
  · rfl
  · exfalso
    have ha := hok a List.mem_cons_self
    rcases ha with ha | ha <;> subst ha <;> simp [sumStack] at h

/-- Consumption decreases the slot count by one. -/
theorem sum_consume (s : List Nat) (hok : StackOk s) (hne : s ≠ []) :
    sumStack (consume s) = sumStack s - 1 := by
  rcases s with _ | ⟨b, bs⟩
  · exact absurd rfl hne
  · have hb := hok b List.mem_cons_self
    rcases hb with rfl | rfl
    · show sumStack bs = sumStack (1 :: bs) - 1
      simp [sumStack]
    · show sumStack (1 :: bs) = sumStack (2 :: bs) - 1
      simp [sumStack]

/-- Pushing adds the arity to the slot count. -/
theorem sum_pushArity (s : List Nat) (a : Nat) :
    sumStack (pushArity s a) = sumStack s + a := by
  by_cases ha : a = 0
  · simp [pushArity, ha]
  · have hp : pushArity s a = a :: s := by simp [pushArity, ha]
    rw [hp]
    show a + sumStack s = sumStack s + a
    omega

/-- The slot counter step. -/
def stepPend (p : Nat) (t : UCTok) : Option Nat :=
  if p = 0 then none else some (p - 1 + tokArity t)

/-- The slot counter over a token list. -/
def runPend : List UCTok → Nat → Option Nat
  | [], p => some p
  | t :: ts, p =>
      match stepPend p t with
      | some p' => runPend ts p'
      | none    => none

/-- One token step acts on the sum exactly as the slot counter does. -/
theorem sum_stepTok (s : List Nat) (t : UCTok) (hok : StackOk s) (hne : s ≠ []) :
    (stepTok s t).map sumStack = stepPend (sumStack s) t := by
  rcases s with _ | ⟨b, bs⟩
  · exact absurd rfl hne
  · have hb := hok b List.mem_cons_self
    have hb0 : b ≠ 0 := by rcases hb with rfl | rfl <;> decide
    rw [stepTok_cons b bs t hb0]
    simp only [Option.map_some]
    rw [sum_pushArity, sum_consume (b :: bs) hok (by simp)]
    unfold stepPend
    have hpos : sumStack (b :: bs) ≠ 0 := by
      rcases hb with rfl | rfl <;> simp [sumStack]
    rw [if_neg hpos]

/-- **The stack run and the slot counter run have the same image.** -/
theorem runToks_eq_runPend (ts : List UCTok) (s : List Nat) (hok : StackOk s) :
    (runToks ts s).map sumStack = runPend ts (sumStack s) := by
  induction ts generalizing s with
  | nil => simp [runToks, runPend]
  | cons t ts ih =>
      simp only [runToks, runPend]
      by_cases hne : s = []
      · subst hne
        simp [stepTok, stepPend, sumStack]
      · cases hst : stepTok s t with
        | none =>
            have hpend : stepPend (sumStack s) t = none := by
              rw [← sum_stepTok s t hok hne, hst]
              rfl
            simp [hst, hpend]
        | some s' =>
            have hok' : StackOk s' := StackOk_stepTok s t s' hok hst
            have hpend : stepPend (sumStack s) t = some (sumStack s') := by
              rw [← sum_stepTok s t hok hne, hst]
              rfl
            simp only [hst, hpend, Option.map_some]
            exact ih s' hok'

/-- **The verdict of the slot counter is the verdict of the stack.** -/
theorem runPend_one_iff (ts : List UCTok) :
    runPend ts 1 = some 0 ↔ runToks ts [1] = some [] := by
  have h := runToks_eq_runPend ts [1] StackOk_one
  simp only [sumStack] at h
  constructor
  · intro hp
    cases hr : runToks ts [1] with
    | none =>
        rw [hr] at h
        rw [hp] at h
        simp at h
    | some s =>
        rw [hr] at h
        simp only [Option.map_some] at h
        have h2 : some (sumStack s) = some 0 := h.trans hp
        have hsum : sumStack s = 0 := by injection h2
        have hok := runToks_stackOk ts [1] StackOk_one s hr
        have hs : s = [] := eq_nil_of_sum_zero s hok hsum
        rw [hs]
  · intro hr
    rw [hr] at h
    simp only [Option.map_some, sumStack] at h
    exact h.symm


/-! ## 2. The structural scan machine

The machine reads one staged token per cell from two input tapes (tape 0: "arity
is nonzero", tape 1: "arity is two") and maintains the slot counter on the work
tape: the number of `true` cells strictly left of the work head is the number of
unfilled slots.  `arityBit`/`aritiesToBits` above identify this with the arity
stack.  States: `0` initialise to one slot; `1` read; `2,3,4` decrement for
arity `0,1,2`; `11,12,13` check the decremented cell (underflow detection);
`5,6,7` increment once / twice; `8` final move-left; `14` final check; `9,10`
halt accept / reject. -/

/-- The arity value recorded by the two staged bits. -/
def tokArityB (b0 b1 : Bool) : Nat :=
  if b0 then (if b1 then 2 else 1) else 0

/-- The two staged bits decode to the token's arity. -/
theorem tokArityB_decide (t : UCTok) :
    tokArityB (decide (0 < tokArity t)) (decide (tokArity t = 2)) = tokArity t := by
  rcases tokArity_cases t with h | h | h <;> rw [h] <;> simp [tokArityB]

/-- Number of steps of one token cycle for the staged bits (valid path). -/
def tokStepsB (b0 b1 : Bool) : Nat :=
  if b0 then (if b1 then 5 else 4) else 3

/-- The scan transition. -/
def scanStep (q : Fin 15) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 15 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 => (1, true, Dir.R, fun _ => Dir.N)
  | 1 =>
      match σ 0 with
      | none => (8, false, Dir.N, fun _ => Dir.N)
      | some false => (2, false, Dir.N, fun _ => Dir.R)
      | some true =>
          match σ 1 with
          | some true => (4, false, Dir.N, fun _ => Dir.R)
          | some false => (3, false, Dir.N, fun _ => Dir.R)
          | none => (10, false, Dir.N, fun _ => Dir.N)
  | 2 => (11, false, Dir.L, fun _ => Dir.N)
  | 3 => (12, false, Dir.L, fun _ => Dir.N)
  | 4 => (13, false, Dir.L, fun _ => Dir.N)
  | 5 => (1, true, Dir.R, fun _ => Dir.N)
  | 6 => (7, true, Dir.R, fun _ => Dir.N)
  | 7 => (1, true, Dir.R, fun _ => Dir.N)
  | 8 => (14, false, Dir.L, fun _ => Dir.N)
  | 9 => (q, false, Dir.N, fun _ => Dir.N)
  | 10 => (q, false, Dir.N, fun _ => Dir.N)
  | 11 => (if w then (1 : Fin 15) else (10 : Fin 15), false, Dir.N, fun _ => Dir.N)
  | 12 => (if w then (5 : Fin 15) else (10 : Fin 15), false, Dir.N, fun _ => Dir.N)
  | 13 => (if w then (6 : Fin 15) else (10 : Fin 15), false, Dir.N, fun _ => Dir.N)
  | 14 => (if w then (10 : Fin 15) else (9 : Fin 15), false, Dir.N, fun _ => Dir.N)
  | _ => (q, false, Dir.N, fun _ => Dir.N)

/-- The structural scan machine. -/
abbrev scanM : Machine 2 where
  Q      := 15
  start  := (0 : Fin 15)
  isHalt q := decide (q.val = 9 ∨ q.val = 10)
  accept q := decide (q.val = 9)
  step q σ w := scanStep q σ w

theorem scanM_absorbing : Absorbing scanM := by
  intro q σ w hq
  have hq' : q.val = 9 ∨ q.val = 10 := by
    have := hq; simp only [scanM, decide_eq_true_eq] at this; exact this
  rcases hq' with h | h
  · have hq9 : q = (9 : Fin 15) := Fin.ext h
    subst hq9
    show (scanStep (9 : Fin 15) σ w).1 = (9 : Fin 15)
    rfl
  · have hq10 : q = (10 : Fin 15) := Fin.ext h
    subst hq10
    show (scanStep (10 : Fin 15) σ w).1 = (10 : Fin 15)
    rfl

/-- **Initialisation.**  One slot is written and the head moves right, so the
counter starts at one. -/
theorem scanM_init_step (c : Config 2 scanM) (hc : c.state = 0) :
    (stepCfg scanM c).state = (1 : Fin 15) ∧
    (stepCfg scanM c).work.left = true :: c.work.left ∧
    (stepCfg scanM c).inputs = c.inputs := by
  have hstep : scanStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((1 : Fin 15), true, Dir.R, fun _ => Dir.N) := by
    rw [hc]; simp [scanM, scanStep]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepCfg]; rw [hstep]
  · simp only [stepCfg]; rw [hstep]
    simp [Tape.move, Tape.moveR, Tape.write]
  · simp only [stepCfg]; rw [hstep]
    funext i; rfl

/-- **Underflow.**  From the read state, an empty counter, and an arity-zero
token at the head, the machine reaches a halting reject state in three steps. -/
theorem scanM_underflow (c : Config 2 scanM) (hc : c.state = 1)
    (hw : c.work.left = [])
    (h0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some false) :
    (run scanM 3 c).state = (10 : Fin 15) ∧
      scanM.accept (run scanM 3 c).state = false := by
  have hs1 : scanStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((2 : Fin 15), false, Dir.N, fun _ => Dir.R) := by
    rw [hc]; simp [scanM, scanStep, h0]
  have hc1 : (run scanM 1 c).state = (2 : Fin 15) := by
    show (stepCfg scanM c).state = (2 : Fin 15)
    simp only [stepCfg]; rw [hs1]
  have hw1 : (run scanM 1 c).work.left = [] := by
    show (stepCfg scanM c).work.left = []
    simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hs2 : scanStep (run scanM 1 c).state
      (fun i => InTape.read ((run scanM 1 c).inputs i)) (run scanM 1 c).work.cell
      = ((11 : Fin 15), false, Dir.L, fun _ => Dir.N) := by
    rw [hc1]; rfl
  have hc2 : (run scanM 2 c).state = (11 : Fin 15) := by
    show (stepCfg scanM (run scanM 1 c)).state = (11 : Fin 15)
    simp only [stepCfg]; rw [hs2]
  have hw2 : (run scanM 2 c).work.left = [] := by
    show (stepCfg scanM (run scanM 1 c)).work.left = []
    simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.moveL, Tape.write, hw1]
  have hcell2 : (run scanM 2 c).work.cell = false := by
    show (stepCfg scanM (run scanM 1 c)).work.cell = false
    simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.moveL, Tape.write, hw1]
  have hs3 : scanStep (run scanM 2 c).state
      (fun i => InTape.read ((run scanM 2 c).inputs i)) (run scanM 2 c).work.cell
      = ((10 : Fin 15), false, Dir.N, fun _ => Dir.N) := by
    rw [hc2, hcell2]; rfl
  refine ⟨?_, ?_⟩
  · show (run scanM 3 c).state = (10 : Fin 15)
    show (stepCfg scanM (run scanM 2 c)).state = (10 : Fin 15)
    simp only [stepCfg]; rw [hs3]
  · show scanM.accept (run scanM 3 c).state = false
    have hstate : (stepCfg scanM (run scanM 2 c)).state = (10 : Fin 15) := by
      simp only [stepCfg]; rw [hs3]
    show scanM.accept (stepCfg scanM (run scanM 2 c)).state = false
    rw [hstate]
    decide

/-- **Underflow, arity one.**  Read state, empty counter, staged bits `true`,
`false`: reject in three steps. -/
theorem scanM_underflow1 (c : Config 2 scanM) (hc : c.state = 1)
    (hw : c.work.left = [])
    (h0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some true)
    (h1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some false) :
    (run scanM 3 c).state = (10 : Fin 15) ∧
      scanM.accept (run scanM 3 c).state = false := by
  have hs1 : scanStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((3 : Fin 15), false, Dir.N, fun _ => Dir.R) := by
    rw [hc]; simp [scanM, scanStep, h0, h1]
  have hc1 : (run scanM 1 c).state = (3 : Fin 15) := by
    show (stepCfg scanM c).state = (3 : Fin 15)
    simp only [stepCfg]; rw [hs1]
  have hw1 : (run scanM 1 c).work.left = [] := by
    show (stepCfg scanM c).work.left = []
    simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hs2 : scanStep (run scanM 1 c).state
      (fun i => InTape.read ((run scanM 1 c).inputs i)) (run scanM 1 c).work.cell
      = ((12 : Fin 15), false, Dir.L, fun _ => Dir.N) := by
    rw [hc1]; rfl
  have hc2 : (run scanM 2 c).state = (12 : Fin 15) := by
    show (stepCfg scanM (run scanM 1 c)).state = (12 : Fin 15)
    simp only [stepCfg]; rw [hs2]
  have hcell2 : (run scanM 2 c).work.cell = false := by
    show (stepCfg scanM (run scanM 1 c)).work.cell = false
    simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.moveL, Tape.write, hw1]
  have hs3 : scanStep (run scanM 2 c).state
      (fun i => InTape.read ((run scanM 2 c).inputs i)) (run scanM 2 c).work.cell
      = ((10 : Fin 15), false, Dir.N, fun _ => Dir.N) := by
    rw [hc2, hcell2]; rfl
  refine ⟨?_, ?_⟩
  · show (run scanM 3 c).state = (10 : Fin 15)
    have hstate : (stepCfg scanM (run scanM 2 c)).state = (10 : Fin 15) := by
      simp only [stepCfg]; rw [hs3]
    show (stepCfg scanM (run scanM 2 c)).state = (10 : Fin 15)
    exact hstate
  · show scanM.accept (run scanM 3 c).state = false
    have hstate : (stepCfg scanM (run scanM 2 c)).state = (10 : Fin 15) := by
      simp only [stepCfg]; rw [hs3]
    show scanM.accept (stepCfg scanM (run scanM 2 c)).state = false
    rw [hstate]; decide

/-- **Underflow, arity two.**  Read state, empty counter, staged bits `true`,
`true`: reject in three steps. -/
theorem scanM_underflow2 (c : Config 2 scanM) (hc : c.state = 1)
    (hw : c.work.left = [])
    (h0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some true)
    (h1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true) :
    (run scanM 3 c).state = (10 : Fin 15) ∧
      scanM.accept (run scanM 3 c).state = false := by
  have hs1 : scanStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((4 : Fin 15), false, Dir.N, fun _ => Dir.R) := by
    rw [hc]; simp [scanM, scanStep, h0, h1]
  have hc1 : (run scanM 1 c).state = (4 : Fin 15) := by
    show (stepCfg scanM c).state = (4 : Fin 15)
    simp only [stepCfg]; rw [hs1]
  have hw1 : (run scanM 1 c).work.left = [] := by
    show (stepCfg scanM c).work.left = []
    simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hs2 : scanStep (run scanM 1 c).state
      (fun i => InTape.read ((run scanM 1 c).inputs i)) (run scanM 1 c).work.cell
      = ((13 : Fin 15), false, Dir.L, fun _ => Dir.N) := by
    rw [hc1]; rfl
  have hc2 : (run scanM 2 c).state = (13 : Fin 15) := by
    show (stepCfg scanM (run scanM 1 c)).state = (13 : Fin 15)
    simp only [stepCfg]; rw [hs2]
  have hcell2 : (run scanM 2 c).work.cell = false := by
    show (stepCfg scanM (run scanM 1 c)).work.cell = false
    simp only [stepCfg]; rw [hs2]
    simp [Tape.move, Tape.moveL, Tape.write, hw1]
  have hs3 : scanStep (run scanM 2 c).state
      (fun i => InTape.read ((run scanM 2 c).inputs i)) (run scanM 2 c).work.cell
      = ((10 : Fin 15), false, Dir.N, fun _ => Dir.N) := by
    rw [hc2, hcell2]; rfl
  refine ⟨?_, ?_⟩
  · show (run scanM 3 c).state = (10 : Fin 15)
    have hstate : (stepCfg scanM (run scanM 2 c)).state = (10 : Fin 15) := by
      simp only [stepCfg]; rw [hs3]
    show (stepCfg scanM (run scanM 2 c)).state = (10 : Fin 15)
    exact hstate
  · show scanM.accept (run scanM 3 c).state = false
    have hstate : (stepCfg scanM (run scanM 2 c)).state = (10 : Fin 15) := by
      simp only [stepCfg]; rw [hs3]
    show scanM.accept (stepCfg scanM (run scanM 2 c)).state = false
    rw [hstate]; decide

/-- **The final phase.**  From the read state with the counter `p` and the input
exhausted, three steps reach accept iff `p = 0`. -/
theorem scanM_end (c : Config 2 scanM) (hc : c.state = 1)
    (h0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = none)
    (p : Nat) (hw : c.work.left = List.replicate p true) :
    (run scanM 3 c).state
      = (if p = 0 then (9 : Fin 15) else (10 : Fin 15)) := by
  have hs1 : scanStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((8 : Fin 15), false, Dir.N, fun _ => Dir.N) := by
    rw [hc]; simp [scanM, scanStep, h0]
  have hc1 : (run scanM 1 c).state = (8 : Fin 15) := by
    show (stepCfg scanM c).state = (8 : Fin 15)
    simp only [stepCfg]; rw [hs1]
  have hw1 : (run scanM 1 c).work.left = List.replicate p true := by
    show (stepCfg scanM c).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hs2 : scanStep (run scanM 1 c).state
      (fun i => InTape.read ((run scanM 1 c).inputs i)) (run scanM 1 c).work.cell
      = ((14 : Fin 15), false, Dir.L, fun _ => Dir.N) := by
    rw [hc1]; rfl
  have hc2 : (run scanM 2 c).state = (14 : Fin 15) := by
    show (stepCfg scanM (run scanM 1 c)).state = (14 : Fin 15)
    simp only [stepCfg]; rw [hs2]
  have hcell2 : (run scanM 2 c).work.cell = decide (0 < p) := by
    show (stepCfg scanM (run scanM 1 c)).work.cell = decide (0 < p)
    simp only [stepCfg]; rw [hs2]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw1]
    exact replicate_true_headD p
  by_cases hp : p = 0
  · have hw0 : (run scanM 2 c).work.cell = false := by
      rw [hcell2, hp]; rfl
    have hs3 : scanStep (run scanM 2 c).state
        (fun i => InTape.read ((run scanM 2 c).inputs i)) (run scanM 2 c).work.cell
        = ((9 : Fin 15), false, Dir.N, fun _ => Dir.N) := by
      rw [hc2, hw0]; rfl
    rw [if_pos hp]
    show (scanStep (run scanM 2 c).state
      (fun i => InTape.read ((run scanM 2 c).inputs i)) (run scanM 2 c).work.cell).1 = (9 : Fin 15)
    rw [hs3]
  · have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    have hw1' : (run scanM 2 c).work.cell = true := by
      rw [hcell2]; simp [hp0]
    have hs3 : scanStep (run scanM 2 c).state
        (fun i => InTape.read ((run scanM 2 c).inputs i)) (run scanM 2 c).work.cell
        = ((10 : Fin 15), false, Dir.N, fun _ => Dir.N) := by
      rw [hc2, hw1']; rfl
    rw [if_neg hp]
    show (scanStep (run scanM 2 c).state
      (fun i => InTape.read ((run scanM 2 c).inputs i)) (run scanM 2 c).work.cell).1 = (10 : Fin 15)
    rw [hs3]


/-- One arity-zero token: read, decrement, check, back to the read state. -/
theorem scanM_token0 (c : Config 2 scanM) (hc : c.state = 1) (p : Nat) (hp : 1 ≤ p)
    (hw : c.work.left = List.replicate p true)
    (h0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some false) :
    (run scanM 3 c).state = (1 : Fin 15) ∧
    (run scanM 3 c).inputs = (fun i => InTape.move (c.inputs i) Dir.R) ∧
    (run scanM 3 c).work.left = List.replicate (p - 1) true := by
  have hs1 : scanStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((2 : Fin 15), false, Dir.N, fun _ => Dir.R) := by
    rw [hc]; simp [scanM, scanStep, h0]
  have hc1 : (run scanM 1 c).state = (2 : Fin 15) := by
    show (stepCfg scanM c).state = _
    simp only [stepCfg]; rw [hs1]
  have hw1 : (run scanM 1 c).work.left = List.replicate p true := by
    show (stepCfg scanM c).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hi1 : (run scanM 1 c).inputs = (fun i => InTape.move (c.inputs i) Dir.R) := by
    show (stepCfg scanM c).inputs = _
    simp only [stepCfg]; rw [hs1]
  have hs2 : scanStep (run scanM 1 c).state
      (fun i => InTape.read ((run scanM 1 c).inputs i)) (run scanM 1 c).work.cell
      = ((11 : Fin 15), false, Dir.L, fun _ => Dir.N) := by
    rw [hc1]; rfl
  have hc2 : (run scanM 2 c).state = (11 : Fin 15) := by
    show (stepCfg scanM (run scanM 1 c)).state = _
    simp only [stepCfg]; rw [hs2]
  have hw2 : (run scanM 2 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanM (run scanM 1 c)).work.left = _
    simp only [stepCfg]; rw [hs2]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw1, replicate_true_tail]
  have hcell2 : (run scanM 2 c).work.cell = true := by
    show (stepCfg scanM (run scanM 1 c)).work.cell = true
    simp only [stepCfg]; rw [hs2]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw1, replicate_true_headD]
    simp [show 0 < p by omega]
  have hs3 : scanStep (run scanM 2 c).state
      (fun i => InTape.read ((run scanM 2 c).inputs i)) (run scanM 2 c).work.cell
      = ((1 : Fin 15), false, Dir.N, fun _ => Dir.N) := by
    rw [hc2, hcell2]; rfl
  have hc3 : (run scanM 3 c).state = (1 : Fin 15) := by
    show (stepCfg scanM (run scanM 2 c)).state = _
    simp only [stepCfg]; rw [hs3]
  have hw3 : (run scanM 3 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanM (run scanM 2 c)).work.left = _
    simp only [stepCfg]; rw [hs3]
    simp [Tape.move, Tape.write, hw2]
  have hi2 : (run scanM 2 c).inputs = (run scanM 1 c).inputs := by
    show (stepCfg scanM (run scanM 1 c)).inputs = _
    simp only [stepCfg]; rw [hs2]; rfl
  have hi3 : (run scanM 3 c).inputs = (fun i => InTape.move (c.inputs i) Dir.R) := by
    show (stepCfg scanM (run scanM 2 c)).inputs = _
    simp only [stepCfg]; rw [hs3]
    rw [hi2, hi1]
    funext i
    simp [InTape.move]
  exact ⟨hc3, hi3, hw3⟩

/-- One arity-one token: the counter is unchanged. -/
theorem scanM_token1 (c : Config 2 scanM) (hc : c.state = 1) (p : Nat) (hp : 1 ≤ p)
    (hw : c.work.left = List.replicate p true)
    (h0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some true)
    (h1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some false) :
    (run scanM 4 c).state = (1 : Fin 15) ∧
    (run scanM 4 c).inputs = (fun i => InTape.move (c.inputs i) Dir.R) ∧
    (run scanM 4 c).work.left = List.replicate p true := by
  have hs1 : scanStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((3 : Fin 15), false, Dir.N, fun _ => Dir.R) := by
    rw [hc]; simp [scanM, scanStep, h0, h1]
  have hc1 : (run scanM 1 c).state = (3 : Fin 15) := by
    show (stepCfg scanM c).state = _
    simp only [stepCfg]; rw [hs1]
  have hw1 : (run scanM 1 c).work.left = List.replicate p true := by
    show (stepCfg scanM c).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hi1 : (run scanM 1 c).inputs = (fun i => InTape.move (c.inputs i) Dir.R) := by
    show (stepCfg scanM c).inputs = _
    simp only [stepCfg]; rw [hs1]
  have hs2 : scanStep (run scanM 1 c).state
      (fun i => InTape.read ((run scanM 1 c).inputs i)) (run scanM 1 c).work.cell
      = ((12 : Fin 15), false, Dir.L, fun _ => Dir.N) := by
    rw [hc1]; rfl
  have hc2 : (run scanM 2 c).state = (12 : Fin 15) := by
    show (stepCfg scanM (run scanM 1 c)).state = _
    simp only [stepCfg]; rw [hs2]
  have hw2 : (run scanM 2 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanM (run scanM 1 c)).work.left = _
    simp only [stepCfg]; rw [hs2]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw1, replicate_true_tail]
  have hcell2 : (run scanM 2 c).work.cell = true := by
    show (stepCfg scanM (run scanM 1 c)).work.cell = true
    simp only [stepCfg]; rw [hs2]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw1, replicate_true_headD]
    simp [show 0 < p by omega]
  have hs3 : scanStep (run scanM 2 c).state
      (fun i => InTape.read ((run scanM 2 c).inputs i)) (run scanM 2 c).work.cell
      = ((5 : Fin 15), false, Dir.N, fun _ => Dir.N) := by
    rw [hc2, hcell2]; rfl
  have hc3 : (run scanM 3 c).state = (5 : Fin 15) := by
    show (stepCfg scanM (run scanM 2 c)).state = _
    simp only [stepCfg]; rw [hs3]
  have hw3 : (run scanM 3 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanM (run scanM 2 c)).work.left = _
    simp only [stepCfg]; rw [hs3]
    simp [Tape.move, Tape.write, hw2]
  have hs4 : scanStep (run scanM 3 c).state
      (fun i => InTape.read ((run scanM 3 c).inputs i)) (run scanM 3 c).work.cell
      = ((1 : Fin 15), true, Dir.R, fun _ => Dir.N) := by
    rw [hc3]; rfl
  have hc4 : (run scanM 4 c).state = (1 : Fin 15) := by
    show (stepCfg scanM (run scanM 3 c)).state = _
    simp only [stepCfg]; rw [hs4]
  have hw4 : (run scanM 4 c).work.left = List.replicate p true := by
    show (stepCfg scanM (run scanM 3 c)).work.left = _
    simp only [stepCfg]; rw [hs4]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw3, show p = (p - 1) + 1 by omega, List.replicate_succ]
    rfl
  have hi2 : (run scanM 2 c).inputs = (run scanM 1 c).inputs := by
    show (stepCfg scanM (run scanM 1 c)).inputs = _
    simp only [stepCfg]; rw [hs2]
    funext i; rfl
  have hi3 : (run scanM 3 c).inputs = (run scanM 2 c).inputs := by
    show (stepCfg scanM (run scanM 2 c)).inputs = _
    simp only [stepCfg]; rw [hs3]
    funext i; rfl
  have hi4 : (run scanM 4 c).inputs = (fun i => InTape.move (c.inputs i) Dir.R) := by
    show (stepCfg scanM (run scanM 3 c)).inputs = _
    simp only [stepCfg]; rw [hs4]
    rw [hi3, hi2, hi1]
    funext i; simp [InTape.move]
  exact ⟨hc4, hi4, hw4⟩

/-- One arity-two token: the counter grows by one. -/
theorem scanM_token2 (c : Config 2 scanM) (hc : c.state = 1) (p : Nat) (hp : 1 ≤ p)
    (hw : c.work.left = List.replicate p true)
    (h0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some true)
    (h1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true) :
    (run scanM 5 c).state = (1 : Fin 15) ∧
    (run scanM 5 c).inputs = (fun i => InTape.move (c.inputs i) Dir.R) ∧
    (run scanM 5 c).work.left = List.replicate (p + 1) true := by
  have hs1 : scanStep c.state (fun i => InTape.read (c.inputs i)) c.work.cell
      = ((4 : Fin 15), false, Dir.N, fun _ => Dir.R) := by
    rw [hc]; simp [scanM, scanStep, h0, h1]
  have hc1 : (run scanM 1 c).state = (4 : Fin 15) := by
    show (stepCfg scanM c).state = _
    simp only [stepCfg]; rw [hs1]
  have hw1 : (run scanM 1 c).work.left = List.replicate p true := by
    show (stepCfg scanM c).work.left = _
    simp only [stepCfg]; rw [hs1]
    simp [Tape.move, Tape.write, hw]
  have hi1 : (run scanM 1 c).inputs = (fun i => InTape.move (c.inputs i) Dir.R) := by
    show (stepCfg scanM c).inputs = _
    simp only [stepCfg]; rw [hs1]
  have hs2 : scanStep (run scanM 1 c).state
      (fun i => InTape.read ((run scanM 1 c).inputs i)) (run scanM 1 c).work.cell
      = ((13 : Fin 15), false, Dir.L, fun _ => Dir.N) := by
    rw [hc1]; rfl
  have hc2 : (run scanM 2 c).state = (13 : Fin 15) := by
    show (stepCfg scanM (run scanM 1 c)).state = _
    simp only [stepCfg]; rw [hs2]
  have hw2 : (run scanM 2 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanM (run scanM 1 c)).work.left = _
    simp only [stepCfg]; rw [hs2]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw1, replicate_true_tail]
  have hcell2 : (run scanM 2 c).work.cell = true := by
    show (stepCfg scanM (run scanM 1 c)).work.cell = true
    simp only [stepCfg]; rw [hs2]
    simp only [Tape.move, Tape.moveL, Tape.write]
    rw [hw1, replicate_true_headD]
    simp [show 0 < p by omega]
  have hs3 : scanStep (run scanM 2 c).state
      (fun i => InTape.read ((run scanM 2 c).inputs i)) (run scanM 2 c).work.cell
      = ((6 : Fin 15), false, Dir.N, fun _ => Dir.N) := by
    rw [hc2, hcell2]; rfl
  have hc3 : (run scanM 3 c).state = (6 : Fin 15) := by
    show (stepCfg scanM (run scanM 2 c)).state = _
    simp only [stepCfg]; rw [hs3]
  have hw3 : (run scanM 3 c).work.left = List.replicate (p - 1) true := by
    show (stepCfg scanM (run scanM 2 c)).work.left = _
    simp only [stepCfg]; rw [hs3]
    simp [Tape.move, Tape.write, hw2]
  have hs4 : scanStep (run scanM 3 c).state
      (fun i => InTape.read ((run scanM 3 c).inputs i)) (run scanM 3 c).work.cell
      = ((7 : Fin 15), true, Dir.R, fun _ => Dir.N) := by
    rw [hc3]; rfl
  have hc4 : (run scanM 4 c).state = (7 : Fin 15) := by
    show (stepCfg scanM (run scanM 3 c)).state = _
    simp only [stepCfg]; rw [hs4]
  have hw4 : (run scanM 4 c).work.left = List.replicate p true := by
    show (stepCfg scanM (run scanM 3 c)).work.left = _
    simp only [stepCfg]; rw [hs4]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw3, show p = (p - 1) + 1 by omega, List.replicate_succ]
    rfl
  have hs5 : scanStep (run scanM 4 c).state
      (fun i => InTape.read ((run scanM 4 c).inputs i)) (run scanM 4 c).work.cell
      = ((1 : Fin 15), true, Dir.R, fun _ => Dir.N) := by
    rw [hc4]; rfl
  have hc5 : (run scanM 5 c).state = (1 : Fin 15) := by
    show (stepCfg scanM (run scanM 4 c)).state = _
    simp only [stepCfg]; rw [hs5]
  have hw5 : (run scanM 5 c).work.left = List.replicate (p + 1) true := by
    show (stepCfg scanM (run scanM 4 c)).work.left = _
    simp only [stepCfg]; rw [hs5]
    simp only [Tape.move, Tape.moveR, Tape.write]
    rw [hw4, show p + 1 = p + 1 by rfl, List.replicate_succ]
  have hi2 : (run scanM 2 c).inputs = (run scanM 1 c).inputs := by
    show (stepCfg scanM (run scanM 1 c)).inputs = _
    simp only [stepCfg]; rw [hs2]
    funext i; rfl
  have hi3 : (run scanM 3 c).inputs = (run scanM 2 c).inputs := by
    show (stepCfg scanM (run scanM 2 c)).inputs = _
    simp only [stepCfg]; rw [hs3]
    funext i; rfl
  have hi4 : (run scanM 4 c).inputs = (run scanM 3 c).inputs := by
    show (stepCfg scanM (run scanM 3 c)).inputs = _
    simp only [stepCfg]; rw [hs4]
    funext i; rfl
  have hi5 : (run scanM 5 c).inputs = (fun i => InTape.move (c.inputs i) Dir.R) := by
    show (stepCfg scanM (run scanM 4 c)).inputs = _
    simp only [stepCfg]; rw [hs5]
    rw [hi4, hi3, hi2, hi1]
    funext i; simp [InTape.move]
  exact ⟨hc5, hi5, hw5⟩

/-- **The per-token cycle.**  From the read state with a positive counter, one
staged token advances both input heads by one and updates the counter by
`p - 1 + tokArityB b0 b1`, returning to the read state.  This is the machine-level
counterpart of one step of `runPend`. -/
theorem scanM_token (c : Config 2 scanM) (hc : c.state = 1) (p : Nat) (hp : 1 ≤ p)
    (hw : c.work.left = List.replicate p true) (b0 b1 : Bool)
    (h0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some b0)
    (h1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some b1) :
    (run scanM (tokStepsB b0 b1) c).state = (1 : Fin 15) ∧
    (run scanM (tokStepsB b0 b1) c).inputs = (fun i => InTape.move (c.inputs i) Dir.R) ∧
    (run scanM (tokStepsB b0 b1) c).work.left
      = List.replicate (p - 1 + tokArityB b0 b1) true := by
  cases b0 with
  | false =>
      have h := scanM_token0 c hc p hp hw h0
      refine ⟨?_, ?_, ?_⟩
      · simpa [tokStepsB] using h.1
      · simpa [tokStepsB] using h.2.1
      · rw [show p - 1 + tokArityB false b1 = p - 1 from by
              cases b1 <;> simp [tokArityB]]
        exact h.2.2
  | true =>
      cases b1 with
      | false =>
          have h := scanM_token1 c hc p hp hw h0 h1
          refine ⟨?_, ?_, ?_⟩
          · simpa [tokStepsB] using h.1
          · simpa [tokStepsB] using h.2.1
          · rw [show p - 1 + tokArityB true false = p from by
                  simp [tokArityB]; omega]
            exact h.2.2
      | true =>
          have h := scanM_token2 c hc p hp hw h0 h1
          refine ⟨?_, ?_, ?_⟩
          · simpa [tokStepsB] using h.1
          · simpa [tokStepsB] using h.2.1
          · rw [show p - 1 + tokArityB true true = p + 1 from by
                  simp [tokArityB]; omega]
            exact h.2.2

/-! ### Pure verdict functions for the scan -/

/-- The staged bit 0 of a token ("arity nonzero"). -/
def bitAZ (t : UCTok) : Bool := decide (0 < tokArity t)

/-- The staged bit 1 of a token ("arity two"). -/
def bitTwo (t : UCTok) : Bool := decide (tokArity t = 2)

/-- Steps of one token cycle. -/
def stepsB (t : UCTok) : Nat := tokStepsB (bitAZ t) (bitTwo t)

/-- Steps of a whole token list. -/
def stepsRest (ts : List UCTok) : Nat := (ts.map stepsB).sum

/-- The verdict the scan machine computes, read directly off the token list. -/
def machineVerdict : List UCTok → Nat → Bool
  | [], p => decide (p = 0)
  | t :: ts, p => if p = 0 then false else machineVerdict ts (p - 1 + tokArity t)

theorem stepsRest_cons (t : UCTok) (ts : List UCTok) :
    stepsRest (t :: ts) = stepsB t + stepsRest ts := by
  simp [stepsRest]

/-- **The machine's token-level verdict is the slot-counter verdict.** -/
theorem machineVerdict_eq (ts : List UCTok) :
    ∀ p, machineVerdict ts p = decide (runPend ts p = some 0) := by
  intro p
  induction ts generalizing p with
  | nil => simp [machineVerdict, runPend]
  | cons t ts ih =>
      by_cases hp : p = 0
      · subst hp
        simp [machineVerdict, runPend, stepPend]
      · simp [machineVerdict, runPend, stepPend, hp, ih]

/-- **The iteration invariant.**  From the read state at input position `k`, with
counter `p`, if the two staged tapes realise the token list `rest` from that
position (bits `bitAZ` / `bitTwo`, and tape 0 reads `none` after the list), then
the machine's accept bit after `stepsRest rest + 3` steps is
`machineVerdict rest p`. -/
theorem scanM_verdict_gen (rest : List UCTok) :
    ∀ (p k : Nat) (m0 m1 : BinStr) (c : Config 2 scanM),
      c.state = 1 →
      c.inputs 0 = (⟨m0, k⟩ : InTape) →
      c.inputs 1 = (⟨m1, k⟩ : InTape) →
      c.work.left = List.replicate p true →
      (∀ j, j < rest.length → m0[k + j]? = (rest[j]?).map bitAZ) →
      (∀ j, j < rest.length → m1[k + j]? = (rest[j]?).map bitTwo) →
      m0[k + rest.length]? = none →
      scanM.accept (run scanM (stepsRest rest + 3) c).state = machineVerdict rest p := by
  induction rest with
  | nil =>
      intro p k m0 m1 c hc hi0 hi1 hw _ _ hend
      have h0none : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = none := by
        show InTape.read (c.inputs 0) = none
        rw [hi0]
        show m0[k]? = none
        simpa using hend
      show scanM.accept (run scanM (0 + 3) c).state = machineVerdict [] p
      rw [scanM_end c hc h0none p hw]
      by_cases hp : p = 0
      · rw [if_pos hp]
        show scanM.accept (9 : Fin 15) = machineVerdict [] p
        have h1 : scanM.accept (9 : Fin 15) = true := by decide
        have h2 : machineVerdict [] p = true := by
          rw [show machineVerdict [] p = decide (p = 0) from rfl]
          simp [hp]
        rw [h1, h2]
      · rw [if_neg hp]
        show scanM.accept (10 : Fin 15) = machineVerdict [] p
        have h1 : scanM.accept (10 : Fin 15) = false := by decide
        have h2 : machineVerdict [] p = false := by
          rw [show machineVerdict [] p = decide (p = 0) from rfl]
          simp [hp]
        rw [h1, h2]
  | cons t ts ih =>
      intro p k m0 m1 c hc hi0 hi1 hw h0 h1 hend
      have h0k : m0[k]? = some (bitAZ t) := by
        have := h0 0 (by simp)
        simpa using this
      have h1k : m1[k]? = some (bitTwo t) := by
        have := h1 0 (by simp)
        simpa using this
      have hread0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some (bitAZ t) := by
        show InTape.read (c.inputs 0) = some (bitAZ t)
        rw [hi0]; exact h0k
      have hread1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some (bitTwo t) := by
        show InTape.read (c.inputs 1) = some (bitTwo t)
        rw [hi1]; exact h1k
      by_cases hp : p = 0
      · -- underflow
        have hleft : c.work.left = [] := by rw [hw, hp]; rfl
        have hst3 : (run scanM 3 c).state = (10 : Fin 15) := by
          cases hA : bitAZ t <;> cases hB : bitTwo t
          · exact (scanM_underflow c hc hleft (by simpa [hA] using hread0)).1
          · exact (scanM_underflow c hc hleft (by simpa [hA] using hread0)).1
          · exact (scanM_underflow1 c hc hleft (by simpa [hA] using hread0) (by simpa [hB] using hread1)).1
          · exact (scanM_underflow2 c hc hleft (by simpa [hA] using hread0) (by simpa [hB] using hread1)).1
        have hacc3 : scanM.accept (run scanM 3 c).state = false := by
          cases hA : bitAZ t <;> cases hB : bitTwo t
          · exact (scanM_underflow c hc hleft (by simpa [hA] using hread0)).2
          · exact (scanM_underflow c hc hleft (by simpa [hA] using hread0)).2
          · exact (scanM_underflow1 c hc hleft (by simpa [hA] using hread0) (by simpa [hB] using hread1)).2
          · exact (scanM_underflow2 c hc hleft (by simpa [hA] using hread0) (by simpa [hB] using hread1)).2
        have hhalt : scanM.isHalt (run scanM 3 c).state = true := by
          rw [hst3]; decide
        show scanM.accept (run scanM (stepsRest (t :: ts) + 3) c).state = machineVerdict (t :: ts) p
        rw [hp]
        show scanM.accept (run scanM (stepsRest (t :: ts) + 3) c).state = machineVerdict (t :: ts) 0
        rw [show machineVerdict (t :: ts) 0 = false by simp [machineVerdict]]
        rw [show stepsRest (t :: ts) + 3 = 3 + stepsRest (t :: ts) by omega]
        rw [Absorbing.accept_stable scanM_absorbing c 3 hhalt (stepsRest (t :: ts))]
        exact hacc3
      · -- one positive cycle
        have hpk : 1 ≤ p := Nat.pos_of_ne_zero hp
        have htok := scanM_token c hc p hpk hw (bitAZ t) (bitTwo t) hread0 hread1
        have hc' : (run scanM (stepsB t) c).state = (1 : Fin 15) := htok.1
        have hi0' : (run scanM (stepsB t) c).inputs 0 = (⟨m0, k + 1⟩ : InTape) := by
          simp only [stepsB]
          rw [htok.2.1]
          show InTape.move (c.inputs 0) Dir.R = (⟨m0, k + 1⟩ : InTape)
          rw [hi0]; rfl
        have hi1' : (run scanM (stepsB t) c).inputs 1 = (⟨m1, k + 1⟩ : InTape) := by
          simp only [stepsB]
          rw [htok.2.1]
          show InTape.move (c.inputs 1) Dir.R = (⟨m1, k + 1⟩ : InTape)
          rw [hi1]; rfl
        have hw' : (run scanM (stepsB t) c).work.left
            = List.replicate (p - 1 + tokArity t) true := by
          simp only [stepsB]
          rw [htok.2.2]
          simp only [bitAZ, bitTwo, tokArityB_decide]
        have h0' : ∀ j, j < ts.length → m0[(k + 1) + j]? = (ts[j]?).map bitAZ := by
          intro j hj
          have h := h0 (j + 1) (by simp only [List.length_cons]; omega)
          rw [show k + (j + 1) = (k + 1) + j by omega] at h
          rwa [List.getElem?_cons_succ] at h
        have h1' : ∀ j, j < ts.length → m1[(k + 1) + j]? = (ts[j]?).map bitTwo := by
          intro j hj
          have h := h1 (j + 1) (by simp only [List.length_cons]; omega)
          rw [show k + (j + 1) = (k + 1) + j by omega] at h
          rwa [List.getElem?_cons_succ] at h
        have hend' : m0[(k + 1) + ts.length]? = none := by
          rw [show (k + 1) + ts.length = k + (t :: ts).length by
                simp only [List.length_cons]; omega]
          exact hend
        have hIH := ih (p - 1 + tokArity t) (k + 1) m0 m1 (run scanM (stepsB t) c)
          hc' hi0' hi1' hw' h0' h1' hend'
        show scanM.accept (run scanM (stepsRest (t :: ts) + 3) c).state = machineVerdict (t :: ts) p
        rw [show machineVerdict (t :: ts) p = machineVerdict ts (p - 1 + tokArity t) by
              simp only [machineVerdict, if_neg hp]]
        rw [stepsRest_cons, Nat.add_assoc, run_add]
        exact hIH

/-! ### Staged token masks and the full verdict -/

/-- Tape 0 of the staged region: one bit per token, "arity is nonzero". -/
def arityNZ (ts : List UCTok) : BinStr := ts.map (fun t => decide (0 < tokArity t))

/-- Tape 1 of the staged region: one bit per token, "arity is two". -/
def arityTwo (ts : List UCTok) : BinStr := ts.map (fun t => decide (tokArity t = 2))

/-- Reading the staged mask at position `k` gives the `k`-th token's bit. -/
theorem arityNZ_getElem? (ts : List UCTok) (k : Nat) :
    (arityNZ ts)[k]? = (ts[k]?).map (fun t => decide (0 < tokArity t)) := by
  simp [arityNZ, List.getElem?_map]

theorem arityTwo_getElem? (ts : List UCTok) (k : Nat) :
    (arityTwo ts)[k]? = (ts[k]?).map (fun t => decide (tokArity t = 2)) := by
  simp [arityTwo, List.getElem?_map]


/-- **The scan's acceptance at the horizon.**  On a staged token list, after
`stepsRest ts + 1 + 3` steps the accept bit is exactly `decide (runPend ts 1 = some 0)`.  The halting
state is established per branch but is not exported as a conjunct.
The proof is `scanM_verdict_gen`: initialisation puts one slot, the induction of
`scanM_verdict_gen` applies `scanM_token` per token and `scanM_end` at the end,
and underflow is handled by `scanM_underflow`, `scanM_underflow1`,
`scanM_underflow2`. -/
theorem ScanMachineVerdict :
    ∀ ts : List UCTok,
      scanM.accept
        (run scanM (stepsRest ts + 1 + 3)
          (startCfg scanM (fun i => if i = 0 then arityNZ ts else arityTwo ts))).state
        = decide (runPend ts 1 = some 0) := by
  intro ts
  let f : Fin 2 → BinStr := fun i => if i = 0 then arityNZ ts else arityTwo ts
  have hinit := scanM_init_step (startCfg scanM f) rfl
  have hc1 : (run scanM 1 (startCfg scanM f)).state = (1 : Fin 15) := hinit.1
  have hi1 : (run scanM 1 (startCfg scanM f)).inputs = (startCfg scanM f).inputs := hinit.2.2
  have hw1 : (run scanM 1 (startCfg scanM f)).work.left = List.replicate 1 true := by
    rw [show run scanM 1 (startCfg scanM f) = stepCfg scanM (startCfg scanM f) from rfl,
      hinit.2.1]
    rfl
  have hleft0 : (run scanM 1 (startCfg scanM f)).inputs 0 = (⟨arityNZ ts, 0⟩ : InTape) := by
    rw [hi1]; rfl
  have hleft1 : (run scanM 1 (startCfg scanM f)).inputs 1 = (⟨arityTwo ts, 0⟩ : InTape) := by
    rw [hi1]; rfl
  have h0 : ∀ j, j < ts.length → (arityNZ ts)[0 + j]? = (ts[j]?).map bitAZ := by
    intro j hj
    rw [show 0 + j = j by omega, arityNZ_getElem?]
    rfl
  have h1m : ∀ j, j < ts.length → (arityTwo ts)[0 + j]? = (ts[j]?).map bitTwo := by
    intro j hj
    rw [show 0 + j = j by omega, arityTwo_getElem?]
    rfl
  have hend : (arityNZ ts)[0 + ts.length]? = none := by
    rw [show 0 + ts.length = ts.length by omega]
    exact List.getElem?_eq_none (by simp [arityNZ])
  have hgen := scanM_verdict_gen ts 1 0 (arityNZ ts) (arityTwo ts)
    (run scanM 1 (startCfg scanM f)) hc1 hleft0 hleft1 hw1 h0 h1m hend
  rw [machineVerdict_eq ts 1] at hgen
  rw [show stepsRest ts + 1 + 3 = 1 + (stepsRest ts + 3) by omega, run_add]
  exact hgen

/-- **Machine verdict is the stack verdict.**  Acceptance of the scan is exactly
`runToks ts [1] = some []`. -/
theorem scanM_verdict_eq_runToks (ts : List UCTok) :
    scanM.accept
      (run scanM (stepsRest ts + 1 + 3)
        (startCfg scanM (fun i => if i = 0 then arityNZ ts else arityTwo ts))).state
      = decide (runToks ts [1] = some []) := by
  rw [ScanMachineVerdict ts]
  have hiff := runPend_one_iff ts
  by_cases h : runPend ts 1 = some 0
  · have h' : runToks ts [1] = some [] := hiff.mp h
    simp [h, h']
  · have h' : ¬ (runToks ts [1] = some []) := fun hh => h (hiff.mpr hh)
    simp [h, h']

/-- The one-slot initialisation, specialized to the staged start. -/
theorem scanM_start_one (ts : List UCTok) :
    (run scanM 1 (startCfg scanM (fun i => if i = 0 then arityNZ ts else arityTwo ts))).state = (1 : Fin 15) ∧
    (run scanM 1 (startCfg scanM (fun i => if i = 0 then arityNZ ts else arityTwo ts))).work.left = [true] := by
  have h := scanM_init_step (startCfg scanM (fun i => if i = 0 then arityNZ ts else arityTwo ts)) rfl
  refine ⟨h.1, ?_⟩
  show (stepCfg scanM (startCfg scanM (fun i => if i = 0 then arityNZ ts else arityTwo ts))).work.left = [true]
  rw [h.2.1]
  rfl

/-! ### Axiom footprints -/

#print axioms consume_bits
#print axioms pushArity_bits
#print axioms StackOk_consume
#print axioms StackOk_pushArity
#print axioms runToks_stackOk
#print axioms sum_stepTok
#print axioms runToks_eq_runPend
#print axioms runPend_one_iff
#print axioms scanM_absorbing
#print axioms scanM_init_step
#print axioms scanM_underflow
#print axioms scanM_underflow1
#print axioms scanM_underflow2
#print axioms scanM_end
#print axioms scanM_start_one
#print axioms scanM_token0
#print axioms scanM_token1
#print axioms scanM_token2
#print axioms scanM_token
#print axioms scanM_verdict_gen
#print axioms ScanMachineVerdict
#print axioms scanM_verdict_eq_runToks
#print axioms machineVerdict_eq
#print axioms stepsRest_cons
#print axioms arityNZ_getElem?
#print axioms arityTwo_getElem?
#print axioms tokArityB_decide

end PVNP
