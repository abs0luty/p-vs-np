/-
The circuit parser: stack discipline, tokenisation, and the gate-count folds.

This file continues `PVNP/GateMachine.lean`.  It addresses step 3 of that
file's gap list — parsing the prefix circuit code `encC` — in three parts.

**A. Stack discipline.**  `stackM op` is a `Machine 2` that performs one
push / pop / peek on a pushdown stack stored on the work tape.  The stack is the
list of cells strictly left of the work head (head-first); the head cell is
scratch.  Push writes the symbol and moves right; pop moves left and clears; peek
moves left, reads, and moves right, restoring the tape exactly.  The run lemmas
are exact and the halting/accept convention is explicit.

**B. Tokenisation.**  `UCTok` is the token alphabet of `encC` (input with unary
index, not, and, or).  `encTokList C` is the token sequence of `C`, and
`encC_eq_encToks` proves that the bit encoding is exactly the concatenation of
the token bit patterns.  `countGate` and `allInpOK` are the two local folds:
`numGates_eq_countGate` and `inputsLt_eq_allInpOK` identify the gate bound and
the input-range check with folds over the token list.  The arity stack
(`consume`, `pushArity`, `runToks`) is proved correct on every token sequence
(`runToks_encTokList`): consuming a complete term from any positive stack leaves
exactly one slot consumed, which is the stack state a recursive-descent parse
produces.  `parseToks` is that recursive descent at token level, and
`parseToks_encTokList` inverts the encoding; `parseC_parseToks_agree` records
that the bit-level `parseC` and the token-level descent agree on encoded
circuits.

**C. The gate-stage reduction.**  `gateTokenFn` computes the gate stage through
the token folds, and `gateTokenFn_eq` proves it equals `restOKGateFn`.
`GateTokenScanClean M` and `GateTokenScanEngine` are the precise remaining
machine obligation, and `RestOKGateClean_of_tokenScan` shows that a clean engine
for `gateTokenFn` yields `RestOKGateClean`.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.GateMachine`.
-/
import PVNP.GateMachine

namespace PVNP

open Tseitin

/-! ## A. Stack discipline on the work tape -/

/-- The three stack primitives.  `push b` writes `b` at the top, `pop` removes
the top symbol (and reports it through the control), `peek` reports the top
without changing the stack. -/
inductive StackOp where
  | push (b : Bool)
  | pop
  | peek

/-- The transition of the stack machine.  States: `0` perform the primitive,
`1` read the exposed symbol (pop / peek), `2` halt-accept, `3` halt-reject.  The
`2`/`3` split records the bit read at the top: accept iff it was `true`. -/
def stackStep (op : StackOp) (q : Fin 4) (_σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 4 × Bool × Dir × (Fin 2 → Dir) :=
  if q.val = 0 then
    match op with
    | .push b => ((2 : Fin 4), b, Dir.R, fun _ => Dir.N)
    | .pop    => ((1 : Fin 4), false, Dir.L, fun _ => Dir.N)
    | .peek   => ((1 : Fin 4), w, Dir.L, fun _ => Dir.N)
  else if q.val = 1 then
    match op with
    | .push _ => ((2 : Fin 4), false, Dir.N, fun _ => Dir.N)
    | .pop    => (if w then (2 : Fin 4) else (3 : Fin 4), false, Dir.N, fun _ => Dir.N)
    | .peek   => (if w then (2 : Fin 4) else (3 : Fin 4), w, Dir.R, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

/-- The stack machine for a single primitive. -/
abbrev stackM (op : StackOp) : Machine 2 where
  Q      := 4
  start  := (0 : Fin 4)
  isHalt q := decide (q.val = 2 ∨ q.val = 3)
  accept q := decide (q.val = 2)
  step q σ w := stackStep op q σ w

theorem stackM_absorbing (op : StackOp) : Absorbing (stackM op) := by
  intro q σ w hq
  have hq' : q.val = 2 ∨ q.val = 3 := by
    have := hq; simp only [stackM, decide_eq_true_eq] at this; exact this
  have h0 : ¬ (q.val = 0) := by omega
  have h1 : ¬ (q.val = 1) := by omega
  show (stackStep op q σ w).1 = q
  unfold stackStep
  rw [if_neg h0, if_neg h1]

/-- Machine-level step description for the push primitive. -/
theorem stepCfg_push (b : Bool) (c : Config 2 (stackM (StackOp.push b)))
    (hc : c.state = 0) :
    stepCfg (stackM (StackOp.push b)) c =
      { state := (2 : Fin 4)
        inputs := fun i => InTape.move (c.inputs i) Dir.N
        work := Tape.move (Tape.write c.work b) Dir.R } := by
  unfold stepCfg
  rw [hc]
  simp [stackM, stackStep]

/-- Machine-level step description for the pop primitive. -/
theorem stepCfg_pop (c : Config 2 (stackM StackOp.pop)) (hc : c.state = 0) :
    stepCfg (stackM StackOp.pop) c =
      { state := (1 : Fin 4)
        inputs := fun i => InTape.move (c.inputs i) Dir.N
        work := Tape.move (Tape.write c.work false) Dir.L } := by
  unfold stepCfg
  rw [hc]
  simp [stackM, stackStep]

/-- Machine-level step description for the peek primitive. -/
theorem stepCfg_peek (c : Config 2 (stackM StackOp.peek)) (hc : c.state = 0) :
    stepCfg (stackM StackOp.peek) c =
      { state := (1 : Fin 4)
        inputs := fun i => InTape.move (c.inputs i) Dir.N
        work := Tape.move (Tape.write c.work c.work.cell) Dir.L } := by
  unfold stepCfg
  rw [hc]
  simp [stackM, stackStep]

/-- The read step at state `1` for pop. -/
theorem stepCfg_pop_read (c : Config 2 (stackM StackOp.pop)) (hc : c.state = 1) :
    stepCfg (stackM StackOp.pop) c =
      { state := (if c.work.cell then (2 : Fin 4) else (3 : Fin 4))
        inputs := fun i => InTape.move (c.inputs i) Dir.N
        work := Tape.write c.work false } := by
  unfold stepCfg
  rw [hc]
  simp [stackM, stackStep]
  rfl

/-- The read step at state `1` for peek.  It writes the symbol back and moves
right, restoring the tape. -/
theorem stepCfg_peek_read (c : Config 2 (stackM StackOp.peek)) (hc : c.state = 1) :
    stepCfg (stackM StackOp.peek) c =
      { state := (if c.work.cell then (2 : Fin 4) else (3 : Fin 4))
        inputs := fun i => InTape.move (c.inputs i) Dir.N
        work := Tape.move (Tape.write c.work c.work.cell) Dir.R } := by
  unfold stepCfg
  rw [hc]
  simp [stackM, stackStep]

/-- **Push.**  From the start state, one step pushes `b` onto the stack (the
list left of the head).  The machine halts accepting; inputs are untouched. -/
theorem stackM_push_run (b : Bool) (c : Config 2 (stackM (StackOp.push b)))
    (hc : c.state = 0) :
    (run (stackM (StackOp.push b)) 1 c).state = (2 : Fin 4) ∧
    (run (stackM (StackOp.push b)) 1 c).work.left = b :: c.work.left ∧
    (run (stackM (StackOp.push b)) 1 c).work.cell = c.work.right.headD false ∧
    (run (stackM (StackOp.push b)) 1 c).inputs = c.inputs := by
  have h := stepCfg_push b c hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show run (stackM (StackOp.push b)) 1 c = stepCfg (stackM (StackOp.push b)) c from rfl, h]
  · rw [show run (stackM (StackOp.push b)) 1 c = stepCfg (stackM (StackOp.push b)) c from rfl, h]
    simp [Tape.move, Tape.moveR, Tape.write]
  · rw [show run (stackM (StackOp.push b)) 1 c = stepCfg (stackM (StackOp.push b)) c from rfl, h]
    simp [Tape.move, Tape.moveR, Tape.write]
  · rw [show run (stackM (StackOp.push b)) 1 c = stepCfg (stackM (StackOp.push b)) c from rfl, h]
    funext i
    rfl

/-- **Pop.**  From the start state, two steps remove the top symbol.  The
control after step one is `1` and the exposed cell is the popped symbol; after
step two the control is `2` (accept) exactly when the popped symbol was `true`,
and the head cell is cleared. -/
theorem stackM_pop_run (c : Config 2 (stackM StackOp.pop)) (hc : c.state = 0) :
    (run (stackM StackOp.pop) 1 c).state = (1 : Fin 4) ∧
    (run (stackM StackOp.pop) 1 c).work.cell = c.work.left.headD false ∧
    (run (stackM StackOp.pop) 2 c).state
        = (if c.work.left.headD false then (2 : Fin 4) else (3 : Fin 4)) ∧
    (run (stackM StackOp.pop) 2 c).work.left = c.work.left.tail ∧
    (run (stackM StackOp.pop) 2 c).work.cell = false ∧
    (run (stackM StackOp.pop) 2 c).inputs = c.inputs := by
  have h1 := stepCfg_pop c hc
  have hstate1 : (run (stackM StackOp.pop) 1 c).state = (1 : Fin 4) := by
    rw [show run (stackM StackOp.pop) 1 c = stepCfg (stackM StackOp.pop) c from rfl, h1]
  have hcell1 : (run (stackM StackOp.pop) 1 c).work.cell = c.work.left.headD false := by
    rw [show run (stackM StackOp.pop) 1 c = stepCfg (stackM StackOp.pop) c from rfl, h1]
    simp [Tape.move, Tape.moveL, Tape.write]
  have h2 := stepCfg_pop_read (run (stackM StackOp.pop) 1 c) hstate1
  have hrun2 : run (stackM StackOp.pop) 2 c = stepCfg (stackM StackOp.pop) (run (stackM StackOp.pop) 1 c) := rfl
  refine ⟨hstate1, hcell1, ?_, ?_, ?_, ?_⟩
  · rw [hrun2, h2]
    simp only [hcell1]
  · rw [hrun2, h2]
    rw [show run (stackM StackOp.pop) 1 c = stepCfg (stackM StackOp.pop) c from rfl, h1]
    simp [Tape.move, Tape.moveL, Tape.write]
  · rw [hrun2, h2]; rfl
  · rw [hrun2, h2]
    rw [show run (stackM StackOp.pop) 1 c = stepCfg (stackM StackOp.pop) c from rfl, h1]
    funext i
    rfl

/-- A nonempty list is its head followed by its tail. -/
theorem cons_headD_tail {l : List Bool} (h : l ≠ []) :
    l.headD false :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as => rfl

/-- **Peek.**  From the start state, two steps report the top symbol (control
`2` iff it was `true`) and, on a nonempty stack, restore the work tape exactly. -/
theorem stackM_peek_run (c : Config 2 (stackM StackOp.peek)) (hc : c.state = 0)
    (hne : c.work.left ≠ []) :
    (run (stackM StackOp.peek) 1 c).state = (1 : Fin 4) ∧
    (run (stackM StackOp.peek) 1 c).work.cell = c.work.left.headD false ∧
    (run (stackM StackOp.peek) 2 c).state
        = (if c.work.left.headD false then (2 : Fin 4) else (3 : Fin 4)) ∧
    (run (stackM StackOp.peek) 2 c).work = c.work ∧
    (run (stackM StackOp.peek) 2 c).inputs = c.inputs := by
  have h1 := stepCfg_peek c hc
  have hstate1 : (run (stackM StackOp.peek) 1 c).state = (1 : Fin 4) := by
    rw [show run (stackM StackOp.peek) 1 c = stepCfg (stackM StackOp.peek) c from rfl, h1]
  have hcell1 : (run (stackM StackOp.peek) 1 c).work.cell = c.work.left.headD false := by
    rw [show run (stackM StackOp.peek) 1 c = stepCfg (stackM StackOp.peek) c from rfl, h1]
    simp [Tape.move, Tape.moveL, Tape.write]
  have h2 := stepCfg_peek_read (run (stackM StackOp.peek) 1 c) hstate1
  have hrun2 : run (stackM StackOp.peek) 2 c = stepCfg (stackM StackOp.peek) (run (stackM StackOp.peek) 1 c) := rfl
  refine ⟨hstate1, hcell1, ?_, ?_, ?_⟩
  · rw [hrun2, h2]
    simp only [hcell1]
  · rw [hrun2, h2]
    rw [show run (stackM StackOp.peek) 1 c = stepCfg (stackM StackOp.peek) c from rfl, h1]
    simp only [Tape.move, Tape.moveL, Tape.moveR, Tape.write]
    rw [cons_headD_tail hne]
    rfl
  · rw [hrun2, h2]
    rw [show run (stackM StackOp.peek) 1 c = stepCfg (stackM StackOp.peek) c from rfl, h1]
    funext i
    rfl

/-! ## B. Tokenisation of the prefix circuit code -/

/-- The token alphabet of `encC`: an input with its unary index, and the three
gate tags. -/
inductive UCTok where
  | inp (i : Nat)
  | not
  | and
  | or

/-- Arity (number of children) of a token. -/
def tokArity : UCTok → Nat
  | .inp _ => 0
  | .not    => 1
  | .and    => 2
  | .or     => 2

/-- The bit pattern of one token, exactly the prefix `encC` sees. -/
def tokBits : UCTok → BinStr
  | .inp i => false :: encNat i
  | .not   => [true, false]
  | .and   => [true, true, false]
  | .or    => [true, true, true]

/-- The token sequence of a circuit, in prefix order. -/
def encTokList : Circuit → List UCTok
  | .inp i  => [.inp i]
  | .not a  => .not :: encTokList a
  | .and a b => .and :: (encTokList a ++ encTokList b)
  | .or a b  => .or :: (encTokList a ++ encTokList b)

/-- Concatenation of the token bit patterns. -/
def encToks : List UCTok → BinStr
  | []      => []
  | t :: ts => tokBits t ++ encToks ts

theorem encToks_append (xs ys : List UCTok) :
    encToks (xs ++ ys) = encToks xs ++ encToks ys := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simp [encToks, ih, List.append_assoc]

/-- **The encoding is the token concatenation.** -/
theorem encC_eq_encToks (C : Circuit) : encC C = encToks (encTokList C) := by
  induction C with
  | inp i => simp [encC, encTokList, encToks, tokBits]
  | not a ih => simp [encC, encTokList, encToks, tokBits, ih]
  | and a b iha ihb =>
      simp [encC, encTokList, encToks, tokBits, iha, ihb, encToks_append, List.append_assoc]
  | or a b iha ihb =>
      simp [encC, encTokList, encToks, tokBits, iha, ihb, encToks_append, List.append_assoc]

/-- A token is a gate when it is not an input. -/
def tokIsGate : UCTok → Bool
  | .inp _ => false
  | _      => true

/-- Number of gate tokens. -/
def countGate : List UCTok → Nat
  | []      => 0
  | t :: ts => (if tokIsGate t then 1 else 0) + countGate ts

theorem countGate_append (xs ys : List UCTok) :
    countGate (xs ++ ys) = countGate xs + countGate ys := by
  induction xs with
  | nil => simp [countGate]
  | cons t ts ih => simp [countGate, ih, Nat.add_assoc]

/-- **The gate count is the number of gate tokens.** -/
theorem numGates_eq_countGate (C : Circuit) :
    C.numGates = countGate (encTokList C) := by
  induction C with
  | inp i => rfl
  | not a ih => simp [Circuit.numGates, encTokList, countGate, tokIsGate, ih]; omega
  | and a b iha ihb =>
      simp [Circuit.numGates, encTokList, countGate, tokIsGate, countGate_append, iha, ihb]
      omega
  | or a b iha ihb =>
      simp [Circuit.numGates, encTokList, countGate, tokIsGate, countGate_append, iha, ihb]
      omega

/-- The input-range predicate on one token. -/
def tokInpOK (n : Nat) : UCTok → Bool
  | .inp i => decide (i < n)
  | _      => true

/-- Bool-valued `List.all` distributes over append. -/
theorem all_append_bool {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs ++ ys).all p = (xs.all p && ys.all p) := by
  induction xs with
  | nil => simp
  | cons t ts ih => simp only [List.cons_append, List.all_cons, ih, Bool.and_assoc]

/-- The input-range predicate on a token list. -/
def allInpOK (n : Nat) (l : List UCTok) : Bool := l.all (tokInpOK n)

theorem allInpOK_append (n : Nat) (xs ys : List UCTok) :
    allInpOK n (xs ++ ys) = (allInpOK n xs && allInpOK n ys) := by
  induction xs with
  | nil => simp [allInpOK]
  | cons t ts ih =>
      simp only [List.cons_append, allInpOK, List.all_cons, all_append_bool, Bool.and_assoc]

/-- **The input-range check is the conjunction of the token checks.** -/
theorem inputsLt_eq_allInpOK (n : Nat) (C : Circuit) :
    inputsLt n C = allInpOK n (encTokList C) := by
  induction C with
  | inp i => simp [inputsLt, encTokList, allInpOK, tokInpOK]
  | not a ih => simp [inputsLt, encTokList, allInpOK, tokInpOK, ih]
  | and a b iha ihb =>
      simp [inputsLt, encTokList, allInpOK, tokInpOK, all_append_bool, Bool.and_assoc, iha, ihb]
  | or a b iha ihb =>
      simp [inputsLt, encTokList, allInpOK, tokInpOK, all_append_bool, Bool.and_assoc, iha, ihb]

/-! ### The arity stack

The stack holds, innermost node first, the number of children still to come for
each node whose token has been read.  A token first consumes one child slot of
the innermost node (`consume`: decrement, and pop a node that reaches zero), then
pushes its own arity unless it is a leaf.  The invariant is that no zero remains
on the stack: a node is popped the moment it is complete. -/

/-- Consume one child slot of the top node. -/
def consume : List Nat → List Nat
  | []            => []
  | 0 :: rest     => rest
  | 1 :: rest     => rest
  | (h + 2) :: rest => (h + 1) :: rest

/-- Push a node with `a` children (nothing for a leaf). -/
def pushArity (s : List Nat) (a : Nat) : List Nat :=
  if a = 0 then s else a :: s

/-- One token on the arity stack. -/
def stepTok (s : List Nat) (t : UCTok) : Option (List Nat) :=
  match s with
  | [] => none
  | h :: rest =>
      if h = 0 then none
      else some (pushArity (consume (h :: rest)) (tokArity t))

/-- Run a token sequence on the arity stack. -/
def runToks : List UCTok → List Nat → Option (List Nat)
  | [], s => some s
  | t :: ts, s =>
      match stepTok s t with
      | some s' => runToks ts s'
      | none    => none

theorem consume_cons_two (h : Nat) (rest : List Nat) :
    consume ((h + 2) :: rest) = (h + 1) :: rest := rfl

theorem consume_cons_one (rest : List Nat) : consume (1 :: rest) = rest := rfl

theorem consume_cons_two' (rest : List Nat) : consume (2 :: rest) = 1 :: rest := rfl

theorem pushArity_zero (s : List Nat) : pushArity s 0 = s := by simp [pushArity]

theorem pushArity_succ (s : List Nat) (a : Nat) :
    pushArity s (a + 1) = (a + 1) :: s := by simp [pushArity]

theorem stepTok_cons (h : Nat) (rest : List Nat) (t : UCTok) (hh : h ≠ 0) :
    stepTok (h :: rest) t = some (pushArity (consume (h :: rest)) (tokArity t)) := by
  cases h with
  | zero => exact absurd rfl hh
  | succ h => simp [stepTok]

/-- Composition of token runs. -/
theorem runToks_append (xs ys : List UCTok) (s : List Nat) :
    runToks (xs ++ ys) s = (runToks xs s).bind (fun s' => runToks ys s') := by
  induction xs generalizing s with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.cons_append, runToks]
      cases h : stepTok s t with
      | none => rfl
      | some s' => exact ih s'

/-- Consuming a complete term from a positive stack consumes exactly one slot:
the stack returns to `consume (h :: rest)`, which is `(h-1) :: rest` when
`h ≥ 2` and `rest` when `h = 1`.  This is the arity-stack content of a
recursive-descent parse. -/
theorem runToks_encTokList (C : Circuit) :
    ∀ (h : Nat) (rest : List Nat), 1 ≤ h →
      runToks (encTokList C) (h :: rest) = some (consume (h :: rest)) := by
  induction C with
  | inp i =>
      intro h rest hh
      have hne : h ≠ 0 := by omega
      simp only [encTokList, runToks, stepTok_cons h rest (.inp i) hne, tokArity,
        pushArity_zero]
  | not a ih =>
      intro h rest hh
      have hne : h ≠ 0 := by omega
      have h1 : 1 ≤ 1 := Nat.le_refl 1
      simp only [encTokList, runToks, stepTok_cons h rest .not hne, tokArity]
      rw [pushArity_succ]
      -- now run a on (1 :: consume (h::rest))
      rw [ih 1 (consume (h :: rest)) h1]
      -- consume (1 :: consume (h::rest)) = consume (h::rest)
      rfl
  | and a b iha ihb =>
      intro h rest hh
      have hne : h ≠ 0 := by omega
      simp only [encTokList, runToks, stepTok_cons h rest .and hne, tokArity]
      rw [pushArity_succ]
      rw [runToks_append (encTokList a) (encTokList b) (2 :: consume (h :: rest))]
      rw [iha 2 (consume (h :: rest)) (by omega)]
      simp only [Option.bind_some, Nat.zero_add]
      rw [consume_cons_two']
      rw [ihb 1 (consume (h :: rest)) (Nat.le_refl 1)]
      rw [consume_cons_one]
  | or a b iha ihb =>
      intro h rest hh
      have hne : h ≠ 0 := by omega
      simp only [encTokList, runToks, stepTok_cons h rest .or hne, tokArity]
      rw [pushArity_succ]
      rw [runToks_append (encTokList a) (encTokList b) (2 :: consume (h :: rest))]
      rw [iha 2 (consume (h :: rest)) (by omega)]
      simp only [Option.bind_some, Nat.zero_add]
      rw [consume_cons_two']
      rw [ihb 1 (consume (h :: rest)) (Nat.le_refl 1)]
      rw [consume_cons_one]

/-- **The whole circuit is one complete term.** -/
theorem runToks_encTokList_nil (C : Circuit) :
    runToks (encTokList C) [1] = some [] := by
  have h := runToks_encTokList C 1 [] (Nat.le_refl 1)
  simpa [consume] using h

/-! ### Recursive descent on tokens -/

/-- A fueled recursive-descent parser over the token alphabet, mirroring
`parseC`. -/
def parseToks : Nat → List UCTok → Option (Circuit × List UCTok)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, .inp i :: rest => some (.inp i, rest)
  | f + 1, .not :: rest =>
      match parseToks f rest with
      | none => none
      | some (a, r) => some (.not a, r)
  | f + 1, .and :: rest =>
      match parseToks f rest with
      | none => none
      | some (a, r1) =>
          match parseToks f r1 with
          | none => none
          | some (b, r2) => some (.and a b, r2)
  | f + 1, .or :: rest =>
      match parseToks f rest with
      | none => none
      | some (a, r1) =>
          match parseToks f r1 with
          | none => none
          | some (b, r2) => some (.or a b, r2)

/-- Shape lemmas for `parseToks`, by definitional reduction. -/
theorem parseToks_inp (f i : Nat) (rest : List UCTok) :
    parseToks (f + 1) (.inp i :: rest) = some (.inp i, rest) := rfl

theorem parseToks_not (f : Nat) (rest : List UCTok) :
    parseToks (f + 1) (.not :: rest) =
      (match parseToks f rest with
       | none => none
       | some (a, r) => some (.not a, r)) := rfl

theorem parseToks_and (f : Nat) (rest : List UCTok) :
    parseToks (f + 1) (.and :: rest) =
      (match parseToks f rest with
       | none => none
       | some (a, r1) =>
           match parseToks f r1 with
           | none => none
           | some (b, r2) => some (.and a b, r2)) := rfl

theorem parseToks_or (f : Nat) (rest : List UCTok) :
    parseToks (f + 1) (.or :: rest) =
      (match parseToks f rest with
       | none => none
       | some (a, r1) =>
           match parseToks f r1 with
           | none => none
           | some (b, r2) => some (.or a b, r2)) := rfl

/-- **The token-level descent inverts the encoding**, in the strengthened form
with any fuel at least the token count plus one.  The extra fuel is what the
binary nodes need for their two subterms. -/
theorem parseToks_encTokList_ge (C : Circuit) :
    ∀ (fuel : Nat) (rest : List UCTok), (encTokList C).length + 1 ≤ fuel →
      parseToks fuel (encTokList C ++ rest) = some (C, rest) := by
  induction C with
  | inp i =>
      intro fuel rest hfuel
      rcases fuel with _ | f
      · omega
      show parseToks (f + 1) (.inp i :: rest) = some (.inp i, rest)
      rw [parseToks_inp]
  | not a ih =>
      intro fuel rest hfuel
      rcases fuel with _ | f
      · omega
      have h1 : (encTokList a).length + 1 ≤ f := by
        simp only [encTokList, List.length_cons] at hfuel
        omega
      show parseToks (f + 1) (.not :: (encTokList a ++ rest)) = some (.not a, rest)
      rw [parseToks_not]
      simp only [ih f rest h1]
  | and a b iha ihb =>
      intro fuel rest hfuel
      rcases fuel with _ | f
      · omega
      have h1 : (encTokList a).length + 1 ≤ f := by
        simp only [encTokList, List.length_append, List.length_cons] at hfuel
        omega
      have h2 : (encTokList b).length + 1 ≤ f := by
        simp only [encTokList, List.length_append, List.length_cons] at hfuel
        omega
      show parseToks (f + 1) (.and :: ((encTokList a ++ encTokList b) ++ rest))
            = some (.and a b, rest)
      rw [parseToks_and, List.append_assoc]
      simp only [iha f (encTokList b ++ rest) h1, ihb f rest h2]
  | or a b iha ihb =>
      intro fuel rest hfuel
      rcases fuel with _ | f
      · omega
      have h1 : (encTokList a).length + 1 ≤ f := by
        simp only [encTokList, List.length_append, List.length_cons] at hfuel
        omega
      have h2 : (encTokList b).length + 1 ≤ f := by
        simp only [encTokList, List.length_append, List.length_cons] at hfuel
        omega
      show parseToks (f + 1) (.or :: ((encTokList a ++ encTokList b) ++ rest))
            = some (.or a b, rest)
      rw [parseToks_or, List.append_assoc]
      simp only [iha f (encTokList b ++ rest) h1, ihb f rest h2]

/-- **The descent at the minimal fuel.** -/
theorem parseToks_encTokList (C : Circuit) (rest : List UCTok) :
    parseToks ((encTokList C).length + 1) (encTokList C ++ rest) = some (C, rest) :=
  parseToks_encTokList_ge C _ rest (Nat.le_refl _)

/-- **`parseC` and the token descent agree on encoded circuits.**  The bit-level
parser and the token-level recursive descent both recover `C` and the rest after
the encoding. -/
theorem parseC_parseToks_agree (C : Circuit) :
    parseC ((encC C).length + 1) (encC C) = some (C, []) ∧
      parseToks ((encTokList C).length + 1) (encTokList C) = some (C, []) :=
  ⟨by simpa using parseC_enc C [], by simpa using parseToks_encTokList C []⟩


/-! ## C. The gate-stage reduction to the token scan -/

/-- The gate stage computed through the token folds: decode the instance,
consume the witness header, parse `C`, then check the gate count and the input
indices as folds over the token list. -/
def gateTokenFn (x w : BinStr) : Bool :=
  match decInst x with
  | none => false
  | some (n, s, _tt) =>
      match takeUnary w with
      | (L, r) =>
          match parseC (L + 1) r with
          | none => false
          | some (C, _table) =>
              decide (countGate (encTokList C) ≤ s) && allInpOK n (encTokList C)

/-- **The token-level gate test equals the gate stage.**  Replacing the two
tree traversals by token folds changes nothing. -/
theorem gateTokenFn_eq (x w : BinStr) : gateTokenFn x w = restOKGateFn x w := by
  unfold gateTokenFn restOKGateFn
  cases hx : decInst x with
  | none => simp [hx]
  | some p =>
      obtain ⟨n, s, tt⟩ := p
      cases hw : takeUnary w with
      | mk L r =>
          cases hp : parseC (L + 1) r with
          | none => simp [hx, hw, hp]
          | some q =>
              obtain ⟨C, table⟩ := q
              simp [hx, hw, hp, numGates_eq_countGate, inputsLt_eq_allInpOK]

/-- On the honest witness the token-level test is exactly the two scans. -/
theorem gateTokenFn_localWitness (n s : Nat) (tt : BinStr) (C : Circuit) :
    gateTokenFn (encInst n s tt) (localWitness n C)
      = (decide (C.numGates ≤ s) && inputsLt n C) := by
  rw [gateTokenFn_eq, restOKGateFn_localWitness]

/-- **The exact remaining machine obligation.**  A `Machine 2` that is a clean
run for the token-level gate test.  This is the scan engine whose intended
implementation is `hdrCountM` → stack parse of the `L + 1`-bit circuit block →
gate-count and input-index folds → `rewindEraseM`. -/
def GateTokenScanClean (M : Machine 2) : Prop :=
  CleanRun M len2 (fun a : Fin 2 → BinStr => gateTokenFn (a 0) (a 1))

/-- There exists a clean-run machine for the token-level gate test. -/
def GateTokenScanEngine : Prop := ∃ M : Machine 2, GateTokenScanClean M

/-- **A clean token-scan engine yields the gate stage.**  This is the last step
of the assembly that does not need a new machine: the computand is already
`restOKGateFn` by `gateTokenFn_eq`. -/
theorem RestOKGateClean_of_tokenScan (M : Machine 2) (h : GateTokenScanClean M) :
    RestOKGateClean M := by
  have hfun : (fun a : Fin 2 → BinStr => gateTokenFn (a 0) (a 1))
      = (fun a : Fin 2 → BinStr => restOKGateFn (a 0) (a 1)) := by
    funext a
    exact gateTokenFn_eq (a 0) (a 1)
  unfold GateTokenScanClean at h
  unfold RestOKGateClean
  rw [← hfun]
  exact h

/-- **The assembly lemma (conditional).**  If the token-scan engine exists, some
`Mg` satisfies `RestOKGateClean`. -/
theorem RestOKGateClean_of_engine (h : GateTokenScanEngine) :
    ∃ Mg : Machine 2, RestOKGateClean Mg := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, RestOKGateClean_of_tokenScan M hM⟩

/-! ### What remains

The proved chain is:

* `encC_eq_encToks` — the circuit bits are the concatenation of the token
  patterns;
* `numGates_eq_countGate`, `inputsLt_eq_allInpOK` — the two checks are token
  folds;
* `runToks_encTokList` — the arity stack consumes a complete term from any
  positive stack, leaving exactly one slot consumed;
* `parseToks_encTokList_ge`, `parseC_parseToks_agree` — the token-level descent
  and the bit-level `parseC` both invert the encoding;
* `gateTokenFn_eq` — the token-level test is exactly `restOKGateFn`;
* `stackM_push_run`, `stackM_pop_run`, `stackM_peek_run` — the tape stack
  primitives;
* `rewindEraseM_cleanCfg` (GateMachine) — the final rewind/erase.

The one unproved link is the monolithic `Machine 2` that walks the instance and
witness bits, tokenises the circuit block, drives the arity stack, accumulates
the gate count and the input-index conjunction, then rewinds.  That is exactly
`GateTokenScanEngine`, and `RestOKGateClean_of_engine` turns it into
`RestOKGateClean`.  The sub-obligations of that machine are the tape stack
above (A), the token correspondence (B), the counter `hdrCountM`, the unary
gate-budget comparison `unaryCmpM`, and the cleanup `rewindEraseM`.
-/

/-! ### Axiom footprints -/

#print axioms stackM_push_run
#print axioms stackM_pop_run
#print axioms stackM_peek_run
#print axioms encC_eq_encToks
#print axioms encToks_append
#print axioms numGates_eq_countGate
#print axioms inputsLt_eq_allInpOK
#print axioms runToks_encTokList
#print axioms runToks_encTokList_nil
#print axioms parseToks_encTokList
#print axioms parseC_parseToks_agree
#print axioms gateTokenFn_eq
#print axioms gateTokenFn_localWitness
#print axioms RestOKGateClean_of_tokenScan
#print axioms RestOKGateClean_of_engine

end PVNP
