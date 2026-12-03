/-
The gate stage of the MCSP local verifier: reusable machine components.

`PVNP/RestOKParse.lean` isolates the gate-stage obligation

  `RestOKGateClean Mg`  :=  `CleanRun Mg len2 (fun a => restOKGateFn (a 0) (a 1))`

where `restOKGateFn` must (1) decode `x = encInst n s tt`, (2) consume the unary
length `L` of the witness, (3) parse `C` from the next `L + 1` bits, (4) check
`C.numGates ≤ s` and `inputsLt n C`, and (5) leave a clean configuration (blank
work tape, all input heads at `0`).

A full assembly is a large parser (the prefix code `encC` needs a stack), and is
not attempted here.  What this file does deliver, all fully proved, is the
machine-toolkit the assembly needs:

* `WritesOnlyFalse` / `allFalse_run_of_writesOnlyFalse` — any machine whose
  transitions write `false` keeps an all-false work tape all-false, at every
  horizon.  This is the clean-tape half of the cleanup obligation.
* `counterMachine` — a bounded counter: a `Machine 2` with `k + 1` states that
  performs exactly `k` steps of a fixed write/move pattern and then halts.  Its
  three instances are `moveLeftM k` (both input heads move left `k` cells),
  `eraseM k` (work head moves left `k` writing `false`), and `rewindEraseM k`
  (both at once).  `rewindEraseM` is the rewind-and-erase wrapper: from
  position `≤ k` on each input tape and an all-false work tape it ends with
  every input head at `0` and the work tape still all-false, in exactly `k`
  steps — the linear-distance cleanup `CleanRun` demands.
* `unaryCmpM` — the scan-and-compare engine for two unary blocks: it decides
  `(takeUnary w).1 ≤ (takeUnary x).1`, where the counts are the runs of `true`s
  from position `0` on the two input tapes.  It is proved to be a *clean run*
  (`unaryCmpM_cleanRun`): within `2 * min(counts) + 2` steps it halts, accepts
  exactly the comparison verdict, never halts earlier, and leaves the work tape
  all-false with both input heads at `0`.  This is the arithmetic core of the
  gate bound `C.numGates ≤ s`, once the gate count and the budget have been
  laid out in unary.

The honest gap list for the full `RestOKGateClean` is at the end of the file.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.RestOKParse`.
-/
import PVNP.RestOKParse

namespace PVNP

open Tseitin

/-! ## Work tapes that only ever receive `false` -/

/-- A machine is **false-writing** when every transition writes `false` on the
work tape.  All the cleanup wrappers below have this property, which is enough
to preserve semantic blankness at every horizon. -/
def WritesOnlyFalse {k : Nat} (M : Machine k) : Prop :=
  ∀ (q : Fin M.Q) (σ : Fin k → Option Bool) (w : Bool), (M.step q σ w).2.1 = false

/-- One false-writing step preserves an all-false work tape. -/
theorem allFalse_stepCfg_of_writesOnlyFalse {k : Nat} (M : Machine k)
    (hM : WritesOnlyFalse M) (c : Config k M) (h : Tape.AllFalse c.work) :
    Tape.AllFalse (stepCfg M c).work := by
  simp only [stepCfg]
  rw [hM c.state (fun i => InTape.read (c.inputs i)) c.work.cell]
  exact Tape.allFalse_move (Tape.write c.work false) (Tape.allFalse_write c.work h) _

/-- **A false-writing run keeps the work tape all-false.** -/
theorem allFalse_run_of_writesOnlyFalse {k : Nat} (M : Machine k)
    (hM : WritesOnlyFalse M) (t : Nat) (c : Config k M) (h : Tape.AllFalse c.work) :
    Tape.AllFalse (run M t c).work := by
  induction t with
  | zero => exact h
  | succ n ih =>
      show Tape.AllFalse (stepCfg M (run M n c)).work
      exact allFalse_stepCfg_of_writesOnlyFalse M hM _ ih

/-! ## Iterated head motion

`InTape.moveIter t d n` moves the head `n` times in direction `d`.  Moving left
saturates at `0`, so the position after `n` left moves is `pos - n` (`0` once
`n ≥ pos`).  This is the arithmetic behind every "rewind to `0` in `pos` steps"
statement. -/

namespace InTape

/-- Move the head `n` times in direction `d`. -/
def moveIter (t : InTape) (d : Dir) : Nat → InTape
  | 0 => t
  | n + 1 => (t.moveIter d n).move d

/-- Moving only changes the position, never the data. -/
theorem moveIter_data (t : InTape) (d : Dir) (n : Nat) : (t.moveIter d n).data = t.data := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (InTape.move (t.moveIter d n) d).data = t.data
      cases d with
      | L => simp only [InTape.move, InTape.moveL, ih]
      | R => simp only [InTape.move, InTape.moveR, ih]
      | N => simp only [InTape.move, ih]

/-- Left motion by `n` saturates: position `pos - n`. -/
theorem moveIter_L_pos (t : InTape) (n : Nat) :
    (t.moveIter Dir.L n).pos = t.pos - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (InTape.move (t.moveIter Dir.L n) Dir.L).pos = t.pos - (n + 1)
      simp only [InTape.move, InTape.moveL]
      rw [ih]
      omega

/-- Right motion by `n`: position `pos + n`. -/
theorem moveIter_R_pos (t : InTape) (n : Nat) :
    (t.moveIter Dir.R n).pos = t.pos + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (InTape.move (t.moveIter Dir.R n) Dir.R).pos = t.pos + (n + 1)
      simp only [InTape.move, InTape.moveR]
      rw [ih]
      omega

end InTape

/-! ## The bounded counter machine

`counterMachine k wdir idirs` has states `0, …, k`: state `i` means "`i` steps
performed".  While `i < k` it writes `false`, moves the work head `wdir`, moves
the input heads `idirs`, and increments; at `i = k` it halts and is absorbing.
It is the shared skeleton of the rewinding wrappers. -/

/-- The transition of the bounded counter. -/
def counterStep (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir)
    (q : Fin (k + 1)) (_σ : Fin 2 → Option Bool) (_w : Bool) :
    Fin (k + 1) × Bool × Dir × (Fin 2 → Dir) :=
  if h : q.val < k then (⟨q.val + 1, by omega⟩, false, wdir, idirs)
  else (q, false, Dir.N, fun _ => Dir.N)

/-- A bounded counter machine: `k` fixed steps of a fixed pattern, then halt. -/
def counterMachine (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir) : Machine 2 where
  Q      := k + 1
  start  := ⟨0, by omega⟩
  isHalt q := decide (q.val = k)
  accept _ := true
  step q σ w := counterStep k wdir idirs q σ w

theorem counterMachine_writesOnlyFalse (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir) :
    WritesOnlyFalse (counterMachine k wdir idirs) := by
  intro q σ w
  show (counterStep k wdir idirs q σ w).2.1 = false
  unfold counterStep
  split <;> rfl

/-- The counter halts exactly at its top state. -/
theorem counterMachine_isHalt_iff {k : Nat} {wdir : Dir} {idirs : Fin 2 → Dir}
    (q : Fin (counterMachine k wdir idirs).Q) :
    (counterMachine k wdir idirs).isHalt q = true ↔ q.val = k := by
  simp [counterMachine]

theorem counterMachine_isHalt_false {k : Nat} {wdir : Dir} {idirs : Fin 2 → Dir}
    (q : Fin (counterMachine k wdir idirs).Q) (h : q.val ≠ k) :
    (counterMachine k wdir idirs).isHalt q = false := by
  simp [counterMachine, h]

/-- The counter is absorbing: its only halting state is the top state, where the
transition is the identity on the control. -/
theorem counterMachine_absorbing (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir) :
    Absorbing (counterMachine k wdir idirs) := by
  intro q σ w hq
  have hqk : q.val = k := (counterMachine_isHalt_iff q).mp hq
  show (counterStep k wdir idirs q σ w).1 = q
  unfold counterStep
  rw [dif_neg (by omega)]

theorem counterStep_state_of_lt (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir)
    (q : Fin (k + 1)) (σ : Fin 2 → Option Bool) (w : Bool) (hq : q.val < k) :
    (counterStep k wdir idirs q σ w).1 = ⟨q.val + 1, by omega⟩ := by
  unfold counterStep
  rw [dif_pos hq]

theorem counterStep_inputs (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir)
    (q : Fin (k + 1)) (σ : Fin 2 → Option Bool) (w : Bool) (hq : q.val < k) :
    (counterStep k wdir idirs q σ w).2.2.2 = idirs := by
  unfold counterStep
  rw [dif_pos hq]

/-- A machine-level step lemma: while the counter has not reached the top, the
state value advances by one. -/
theorem counterMachine_step_state_val (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir)
    (c : Config 2 (counterMachine k wdir idirs)) (hq : c.state.val < k) :
    ((counterMachine k wdir idirs).step c.state
        (fun i => InTape.read (c.inputs i)) c.work.cell).1.val = c.state.val + 1 := by
  show (counterStep k wdir idirs c.state (fun i => InTape.read (c.inputs i)) c.work.cell).1.val
    = c.state.val + 1
  rw [counterStep_state_of_lt k wdir idirs c.state _ _ hq]

/-- A machine-level step lemma: the input-head motions are the fixed vector. -/
theorem counterMachine_step_inputs (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir)
    (c : Config 2 (counterMachine k wdir idirs)) (hq : c.state.val < k) :
    ((counterMachine k wdir idirs).step c.state
        (fun i => InTape.read (c.inputs i)) c.work.cell).2.2.2 = idirs := by
  show (counterStep k wdir idirs c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.2.2
    = idirs
  exact counterStep_inputs k wdir idirs c.state _ _ hq

/-- **The counter's state after `t ≤ k` steps is `t`** (read by its value, which
is all that halting depends on). -/
theorem counterMachine_run_state_val (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir)
    (c : Config 2 (counterMachine k wdir idirs)) (hc : c.state.val = 0) :
    ∀ (t : Nat), t ≤ k → ((run (counterMachine k wdir idirs) t c).state).val = t := by
  intro t
  induction t with
  | zero => intro _; exact hc
  | succ n ih =>
      intro ht
      have hnk : n ≤ k := by omega
      have hn0 := ih hnk
      show ((counterMachine k wdir idirs).step
          ((run (counterMachine k wdir idirs) n c).state) _ _).1.val = n + 1
      rw [counterMachine_step_state_val k wdir idirs
        (run (counterMachine k wdir idirs) n c) (by omega), hn0]

/-- **The counter's input heads after `t ≤ k` steps** have moved `t` times in
their assigned directions. -/
theorem counterMachine_run_inputs (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir)
    (c : Config 2 (counterMachine k wdir idirs)) (hc : c.state.val = 0) :
    ∀ (t : Nat), t ≤ k →
      ∀ i, (run (counterMachine k wdir idirs) t c).inputs i
        = (c.inputs i).moveIter (idirs i) t := by
  intro t
  induction t with
  | zero => intro _ i; rfl
  | succ n ih =>
      intro ht i
      have hnk : n ≤ k := by omega
      have hnval := counterMachine_run_state_val k wdir idirs c hc n hnk
      show (stepCfg (counterMachine k wdir idirs)
            (run (counterMachine k wdir idirs) n c)).inputs i = _
      simp only [stepCfg]
      rw [counterMachine_step_inputs k wdir idirs
        (run (counterMachine k wdir idirs) n c) (by rw [hnval]; omega)]
      rw [ih hnk i]
      rfl

/-- **The counter halts at step `k`.** -/
theorem counterMachine_halt_run (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir)
    (c : Config 2 (counterMachine k wdir idirs)) (hc : c.state.val = 0) :
    (counterMachine k wdir idirs).isHalt
      (run (counterMachine k wdir idirs) k c).state = true := by
  have h := counterMachine_run_state_val k wdir idirs c hc k (Nat.le_refl k)
  rw [counterMachine_isHalt_iff]
  exact h

/-- **The counter has not halted before step `k`.** -/
theorem counterMachine_first (k : Nat) (wdir : Dir) (idirs : Fin 2 → Dir)
    (c : Config 2 (counterMachine k wdir idirs)) (hc : c.state.val = 0) :
    ∀ s : Nat, s < k →
      (counterMachine k wdir idirs).isHalt
        (run (counterMachine k wdir idirs) s c).state = false := by
  intro s hs
  apply counterMachine_isHalt_false
  rw [counterMachine_run_state_val k wdir idirs c hc s (by omega)]
  omega

/-- **Rewind both input heads to `0` in `k` steps**, when each starts at
position `≤ k`. -/
theorem counterMachine_heads_zero_L (k : Nat) (wdir : Dir)
    (c : Config 2 (counterMachine k wdir (fun _ => Dir.L)))
    (hc : c.state.val = 0)
    (hpos : ∀ i, (c.inputs i).pos ≤ k) :
    ∀ i, ((run (counterMachine k wdir (fun _ => Dir.L)) k c).inputs i).pos = 0 := by
  intro i
  rw [counterMachine_run_inputs k wdir (fun _ => Dir.L) c hc k (Nat.le_refl k) i,
    InTape.moveIter_L_pos]
  have := hpos i
  omega

/-! ### The three wrappers -/

/-- Move both input heads left `k` cells (bounded counter, no work writes). -/
abbrev moveLeftM (k : Nat) : Machine 2 := counterMachine k Dir.N (fun _ => Dir.L)

/-- Erase the work tape's rightward extent: `k` steps of `false` + left. -/
abbrev eraseM (k : Nat) : Machine 2 := counterMachine k Dir.L (fun _ => Dir.N)

/-- The rewind-and-erase wrapper: both input heads left `k` cells and the work
head left `k` cells writing `false`, in exactly `k` steps. -/
abbrev rewindEraseM (k : Nat) : Machine 2 := counterMachine k Dir.L (fun _ => Dir.L)

/-- **The cleanup wrapper's contract.**  From a configuration whose input heads
sit at positions `≤ k`, `rewindEraseM k` reaches, in exactly `k` steps, a
configuration whose input heads are all at `0`, whose work tape is still
all-false (provided it started all-false), and whose control is the halting top
state.  This is the linear-distance rewind/erase guarantee. -/
theorem rewindEraseM_cleanCfg (k : Nat) (c : Config 2 (rewindEraseM k))
    (hc : c.state.val = 0) (hwork : Tape.AllFalse c.work)
    (hpos : ∀ i, (c.inputs i).pos ≤ k) :
    Tape.AllFalse (run (rewindEraseM k) k c).work ∧
      (∀ i, ((run (rewindEraseM k) k c).inputs i).pos = 0) ∧
      (rewindEraseM k).isHalt (run (rewindEraseM k) k c).state = true := by
  refine ⟨?_, ?_, ?_⟩
  · exact allFalse_run_of_writesOnlyFalse _ (counterMachine_writesOnlyFalse _ _ _) k c hwork
  · exact counterMachine_heads_zero_L k Dir.L c hc hpos
  · exact counterMachine_halt_run k Dir.L (fun _ => Dir.L) c hc

/-! ## Small facts about `List.replicate` -/

theorem replicate_true_tail (m : Nat) :
    (List.replicate m true).tail = List.replicate (m - 1) true := by
  cases m with
  | zero => rfl
  | succ n => rfl

theorem replicate_true_headD (m : Nat) :
    (List.replicate m true).headD false = decide (0 < m) := by
  cases m with
  | zero => rfl
  | succ n => rfl

theorem replicate_true_head?_getD (m : Nat) :
    (List.replicate m true).head?.getD false = decide (0 < m) := by
  cases m with
  | zero => rfl
  | succ n => rfl

/-! ## The unary comparator

The machine reads two unary blocks (runs of `true`s from position `0` on input
tapes `0` and `1`) and decides

  `(takeUnary x).1 ≥ (takeUnary w).1`,  i.e. `(takeUnary w).1 ≤ (takeUnary x).1`.

It scans both heads right in lockstep while both read `true`, recording on the
work tape one `true` per scanned cell (so that it can find its way back without
a left-end marker).  When a run ends it enters a rewind state that remembers the
verdict, walks the work tape back to the left end clearing the recorded `true`s,
drags both input heads back to `0`, and halts.

States: `0` scan, `1` rewind-after-accept, `2` rewind-after-reject,
`3` halt-accept, `4` halt-reject. -/

/-- The transition of the comparator. -/
def ucStep (q : Fin 6) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 6 × Bool × Dir × (Fin 2 → Dir) :=
  if q.val = 0 then
    match σ 1 with
    | some true =>
        match σ 0 with
        | some true => ((0 : Fin 6), true, Dir.R, fun _ => Dir.R)
        | _ => ((2 : Fin 6), false, Dir.L, fun _ => Dir.N)
    | _ => ((1 : Fin 6), false, Dir.L, fun _ => Dir.N)
  else if q.val = 1 then
    if w then ((1 : Fin 6), false, Dir.L, fun _ => Dir.L)
    else ((3 : Fin 6), false, Dir.N, fun _ => Dir.N)
  else if q.val = 2 then
    if w then ((2 : Fin 6), false, Dir.L, fun _ => Dir.L)
    else ((4 : Fin 6), false, Dir.N, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

/-- The unary comparator. -/
abbrev unaryCmpM : Machine 2 where
  Q      := 6
  start  := (0 : Fin 6)
  isHalt q := decide (q.val = 3 ∨ q.val = 4)
  accept q := decide (q.val = 3)
  step q σ w := ucStep q σ w

/-! ### Step lemmas -/

theorem ucStep_scan (σ : Fin 2 → Option Bool) (w : Bool)
    (h0 : σ 0 = some true) (h1 : σ 1 = some true) :
    ucStep (0 : Fin 6) σ w = ((0 : Fin 6), true, Dir.R, fun _ => Dir.R) := by
  simp [ucStep, h0, h1]

theorem ucStep_acceptEnd (σ : Fin 2 → Option Bool) (w : Bool)
    (h1 : σ 1 ≠ some true) :
    ucStep (0 : Fin 6) σ w = ((1 : Fin 6), false, Dir.L, fun _ => Dir.N) := by
  unfold ucStep
  rw [if_pos (by decide : (0 : Fin 6).val = 0)]
  cases h : σ 1 with
  | none => rfl
  | some b =>
      cases b with
      | false => rfl
      | true => exact absurd h h1

theorem ucStep_rejectEnd (σ : Fin 2 → Option Bool) (w : Bool)
    (h0 : σ 0 ≠ some true) (h1 : σ 1 = some true) :
    ucStep (0 : Fin 6) σ w = ((2 : Fin 6), false, Dir.L, fun _ => Dir.N) := by
  unfold ucStep
  rw [if_pos (by decide : (0 : Fin 6).val = 0), h1]
  cases h : σ 0 with
  | none => rfl
  | some b =>
      cases b with
      | false => rfl
      | true => exact absurd h h0

theorem ucStep_rewind_A_true (σ : Fin 2 → Option Bool) :
    ucStep (1 : Fin 6) σ true = ((1 : Fin 6), false, Dir.L, fun _ => Dir.L) := by
  simp [ucStep]

theorem ucStep_rewind_A_false (σ : Fin 2 → Option Bool) :
    ucStep (1 : Fin 6) σ false = ((3 : Fin 6), false, Dir.N, fun _ => Dir.N) := by
  simp [ucStep]

theorem ucStep_rewind_R_true (σ : Fin 2 → Option Bool) :
    ucStep (2 : Fin 6) σ true = ((2 : Fin 6), false, Dir.L, fun _ => Dir.L) := by
  simp [ucStep]

theorem ucStep_rewind_R_false (σ : Fin 2 → Option Bool) :
    ucStep (2 : Fin 6) σ false = ((4 : Fin 6), false, Dir.N, fun _ => Dir.N) := by
  simp [ucStep]

/-- The rewind state for a remembered verdict. -/
def RwState (b : Bool) : Fin 6 := if b then 1 else 2

/-- The halting state for a remembered verdict. -/
def HaltState (b : Bool) : Fin 6 := if b then 3 else 4

theorem ucStep_rw_true (b : Bool) (σ : Fin 2 → Option Bool) :
    ucStep (RwState b) σ true = (RwState b, false, Dir.L, fun _ => Dir.L) := by
  cases b with
  | false => exact ucStep_rewind_R_true σ
  | true => exact ucStep_rewind_A_true σ

theorem ucStep_rw_false (b : Bool) (σ : Fin 2 → Option Bool) :
    ucStep (RwState b) σ false = (HaltState b, false, Dir.N, fun _ => Dir.N) := by
  cases b with
  | false => exact ucStep_rewind_R_false σ
  | true => exact ucStep_rewind_A_false σ

theorem unaryCmpM_isHalt_haltState (b : Bool) : unaryCmpM.isHalt (HaltState b) = true := by
  cases b <;> decide

theorem unaryCmpM_accept_haltState (b : Bool) : unaryCmpM.accept (HaltState b) = b := by
  cases b <;> decide

theorem unaryCmpM_isHalt_scan : unaryCmpM.isHalt (0 : Fin 6) = false := by
  decide

theorem unaryCmpM_isHalt_rwState (b : Bool) : unaryCmpM.isHalt (RwState b) = false := by
  cases b <;> decide

theorem unaryCmpM_absorbing : Absorbing unaryCmpM := by
  intro q σ w hq
  have hqval : q.val = 3 ∨ q.val = 4 := by
    have := hq
    simp only [unaryCmpM, decide_eq_true_eq] at this
    exact this
  have h0 : ¬ (q.val = 0) := by omega
  have h1 : ¬ (q.val = 1) := by omega
  have h2 : ¬ (q.val = 2) := by omega
  show (ucStep q σ w).1 = q
  unfold ucStep
  rw [if_neg h0, if_neg h1, if_neg h2]

theorem tpair_apply_zero (x w : BinStr) : tpair x w 0 = x := rfl
theorem tpair_apply_one (x w : BinStr) : tpair x w 1 = w := by simp [tpair]

/-! ### The scan phase -/

/-- The scan-phase invariant: at time `t`, both heads are at position `t`, the
control is scanning, and the work tape holds exactly `t` recorded `true`s. -/
def ScanInv2 (x w : BinStr) (t : Nat) (c : Config 2 unaryCmpM) : Prop :=
  c.state = (0 : Fin 6) ∧ c.inputs 0 = ⟨x, t⟩ ∧ c.inputs 1 = ⟨w, t⟩ ∧
    c.work = ⟨List.replicate t true, false, []⟩

theorem ScanInv2_start (x w : BinStr) :
    ScanInv2 x w 0 (startCfg unaryCmpM (tpair x w)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rfl
  · simp [startCfg, tpair]
  · rfl

theorem ScanInv2_step (x w : BinStr) (t : Nat) (c : Config 2 unaryCmpM)
    (ht : t < Nat.min (takeUnary x).1 (takeUnary w).1) (h : ScanInv2 x w t c) :
    ScanInv2 x w (t + 1) (stepCfg unaryCmpM c) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := h
  have htx : t < (takeUnary x).1 := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have htw : t < (takeUnary w).1 := Nat.lt_of_lt_of_le ht (Nat.min_le_right _ _)
  have hxr : x[t]? = some true := getElem?_takeUnary_true x t htx
  have hwr : w[t]? = some true := getElem?_takeUnary_true w t htw
  have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 = some true := by
    show InTape.read (c.inputs 0) = some true
    rw [hi0]; exact hxr
  have hr1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true
    rw [hi1]; exact hwr
  have hstep : ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell
      = ((0 : Fin 6), true, Dir.R, fun _ => Dir.R) := by
    rw [hst]
    exact ucStep_scan (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell hr0 hr1
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).1
      = (0 : Fin 6)
    rw [hstep]
  · show InTape.move (c.inputs 0)
        ((ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 0)
        = ⟨x, t + 1⟩
    rw [hstep]
    show InTape.move (c.inputs 0) Dir.R = ⟨x, t + 1⟩
    rw [hi0]; rfl
  · show InTape.move (c.inputs 1)
        ((ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 1)
        = ⟨w, t + 1⟩
    rw [hstep]
    show InTape.move (c.inputs 1) Dir.R = ⟨w, t + 1⟩
    rw [hi1]; rfl
  · show (stepCfg unaryCmpM c).work = ⟨List.replicate (t + 1) true, false, []⟩
    simp only [stepCfg]
    rw [hstep, hw]
    rfl

theorem ScanInv2_run (x w : BinStr) :
    ∀ t, t ≤ Nat.min (takeUnary x).1 (takeUnary w).1 →
      ScanInv2 x w t (run unaryCmpM t (startCfg unaryCmpM (tpair x w))) := by
  intro t
  induction t with
  | zero => intro _; exact ScanInv2_start x w
  | succ n ih =>
      intro hn
      exact ScanInv2_step x w n _ (by omega) (ih (by omega))

/-! ### The rewind phase -/

/-- The rewind invariant.  At rewind step `r ≤ m`, the control remembers the
verdict, both input heads sit at `m - r`, and the work tape holds the `m - r`
not-yet-cleared `true`s to the left, the current cell (`true` iff anything
remains), and the `r + 1` cleared cells to the right. -/
def RwInv (x w : BinStr) (m : Nat) (b : Bool) (r : Nat) (c : Config 2 unaryCmpM) : Prop :=
  c.state = RwState b ∧ c.inputs 0 = ⟨x, m - r⟩ ∧ c.inputs 1 = ⟨w, m - r⟩ ∧
    c.work = ⟨List.replicate (m - r - 1) true, decide (0 < m - r),
      List.replicate (r + 1) false⟩

/-- The scan-end step enters the rewind phase, remembering the verdict. -/
theorem RwInv_base (x w : BinStr) (m : Nat) (c : Config 2 unaryCmpM)
    (hm : m = Nat.min (takeUnary x).1 (takeUnary w).1) (h : ScanInv2 x w m c) :
    RwInv x w m (decide ((takeUnary w).1 ≤ (takeUnary x).1)) 0 (stepCfg unaryCmpM c) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := h
  by_cases hle : (takeUnary w).1 ≤ (takeUnary x).1
  · have hmin : m = (takeUnary w).1 := by rw [hm]; exact Nat.min_eq_right hle
    have hwr : w[m]? ≠ some true := by rw [hmin]; exact getElem?_takeUnary_count_ne w
    have hr1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 ≠ some true := by
      show InTape.read (c.inputs 1) ≠ some true
      rw [hi1]; exact hwr
    have hstep : ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell
        = ((1 : Fin 6), false, Dir.L, fun _ => Dir.N) := by
      rw [hst]
      exact ucStep_acceptEnd (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell hr1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).1
        = RwState (decide ((takeUnary w).1 ≤ (takeUnary x).1))
      rw [hstep]
      simp [RwState, hle]
    · show InTape.move (c.inputs 0)
          ((ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 0)
          = ⟨x, m - 0⟩
      rw [hstep]
      show InTape.move (c.inputs 0) Dir.N = ⟨x, m - 0⟩
      rw [hi0]; rfl
    · show InTape.move (c.inputs 1)
          ((ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 1)
          = ⟨w, m - 0⟩
      rw [hstep]
      show InTape.move (c.inputs 1) Dir.N = ⟨w, m - 0⟩
      rw [hi1]; rfl
    · show (stepCfg unaryCmpM c).work = ⟨List.replicate (m - 0 - 1) true, decide (0 < m - 0),
        List.replicate (0 + 1) false⟩
      simp only [stepCfg]
      rw [hstep, hw]
      simp [Tape.move, Tape.moveL, Tape.write, replicate_true_tail,
        replicate_true_headD, replicate_true_head?_getD]
  · have hlt : (takeUnary x).1 < (takeUnary w).1 := by omega
    have hmin : m = (takeUnary x).1 := by rw [hm]; exact Nat.min_eq_left (Nat.le_of_lt hlt)
    have hxr : x[m]? ≠ some true := by rw [hmin]; exact getElem?_takeUnary_count_ne x
    have hwr : w[m]? = some true := by
      rw [hmin]
      exact getElem?_takeUnary_true w _ hlt
    have hr0 : (fun i : Fin 2 => InTape.read (c.inputs i)) 0 ≠ some true := by
      show InTape.read (c.inputs 0) ≠ some true
      rw [hi0]; exact hxr
    have hr1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
      show InTape.read (c.inputs 1) = some true
      rw [hi1]; exact hwr
    have hstep : ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell
        = ((2 : Fin 6), false, Dir.L, fun _ => Dir.N) := by
      rw [hst]
      exact ucStep_rejectEnd (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell hr0 hr1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).1
        = RwState (decide ((takeUnary w).1 ≤ (takeUnary x).1))
      rw [hstep]
      simp [RwState, hle]
    · show InTape.move (c.inputs 0)
          ((ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 0)
          = ⟨x, m - 0⟩
      rw [hstep]
      show InTape.move (c.inputs 0) Dir.N = ⟨x, m - 0⟩
      rw [hi0]; rfl
    · show InTape.move (c.inputs 1)
          ((ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 1)
          = ⟨w, m - 0⟩
      rw [hstep]
      show InTape.move (c.inputs 1) Dir.N = ⟨w, m - 0⟩
      rw [hi1]; rfl
    · show (stepCfg unaryCmpM c).work = ⟨List.replicate (m - 0 - 1) true, decide (0 < m - 0),
        List.replicate (0 + 1) false⟩
      simp only [stepCfg]
      rw [hstep, hw]
      simp [Tape.move, Tape.moveL, Tape.write, replicate_true_tail,
        replicate_true_headD, replicate_true_head?_getD]

/-- One rewind step clears the current `true` and moves both heads left. -/
theorem RwInv_step (x w : BinStr) (m r : Nat) (b : Bool) (c : Config 2 unaryCmpM)
    (hr : r < m) (h : RwInv x w m b r c) :
    RwInv x w m b (r + 1) (stepCfg unaryCmpM c) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := h
  have hcell : c.work.cell = true := by
    rw [hw]
    simp only [decide_eq_true_eq]
    omega
  have hstep : ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell
      = (RwState b, false, Dir.L, fun _ => Dir.L) := by
    rw [hst, hcell]
    exact ucStep_rw_true b _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).1
      = RwState b
    rw [hstep]
  · show InTape.move (c.inputs 0)
        ((ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 0)
        = ⟨x, m - (r + 1)⟩
    rw [hstep]
    show InTape.move (c.inputs 0) Dir.L = ⟨x, m - (r + 1)⟩
    rw [hi0]; rfl
  · show InTape.move (c.inputs 1)
        ((ucStep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell).2.2.2 1)
        = ⟨w, m - (r + 1)⟩
    rw [hstep]
    show InTape.move (c.inputs 1) Dir.L = ⟨w, m - (r + 1)⟩
    rw [hi1]; rfl
  · show (stepCfg unaryCmpM c).work = ⟨List.replicate (m - (r + 1) - 1) true,
        decide (0 < m - (r + 1)), List.replicate ((r + 1) + 1) false⟩
    simp only [stepCfg]
    rw [hstep, hw]
    simp only [Tape.move, Tape.moveL, Tape.write, replicate_true_tail, replicate_true_headD]
    have h1 : m - r - 1 - 1 = m - (r + 1) - 1 := by omega
    have h2 : decide (0 < m - r - 1) = decide (0 < m - (r + 1)) := by
      by_cases hp : r + 1 < m
      · have a1 : 0 < m - r - 1 := by omega
        have a2 : 0 < m - (r + 1) := by omega
        rw [decide_eq_true a1, decide_eq_true a2]
      · have a1 : ¬ (0 < m - r - 1) := by omega
        have a2 : ¬ (0 < m - (r + 1)) := by omega
        rw [decide_eq_false a1, decide_eq_false a2]
    rw [h1, h2]
    rfl

theorem RwInv_run (x w : BinStr) (m : Nat) (b : Bool) (c0 : Config 2 unaryCmpM)
    (hbase : RwInv x w m b 0 c0) :
    ∀ r, r ≤ m → RwInv x w m b r (run unaryCmpM r c0) := by
  intro r
  induction r with
  | zero => intro _; exact hbase
  | succ n ih =>
      intro hn
      show RwInv x w m b (n + 1) (stepCfg unaryCmpM (run unaryCmpM n c0))
      exact RwInv_step x w m n b _ (by omega) (ih (by omega))

theorem RwInv_run_at (x w : BinStr) (m : Nat)
    (hm : m = Nat.min (takeUnary x).1 (takeUnary w).1) :
    ∀ r, r ≤ m →
      RwInv x w m (decide ((takeUnary w).1 ≤ (takeUnary x).1)) r
        (run unaryCmpM (m + 1 + r) (startCfg unaryCmpM (tpair x w))) := by
  intro r hr
  have hbase : RwInv x w m (decide ((takeUnary w).1 ≤ (takeUnary x).1)) 0
      (run unaryCmpM (m + 1) (startCfg unaryCmpM (tpair x w))) :=
    RwInv_base x w m _ hm (ScanInv2_run x w m (by rw [hm]; exact Nat.le_refl _))
  have h := RwInv_run x w m _ _ hbase r hr
  rw [show m + 1 + r = (m + 1) + r from rfl, run_add]
  exact h

/-! ### The final configuration -/

theorem replicate_false_allFalse (n : Nat) :
    Tape.AllFalse (⟨[], false, List.replicate n false⟩ : Tape) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro b hb; simp at hb
  · intro b hb
    exact (List.mem_replicate.mp hb).2

/-- **The comparator's final configuration.**  At time `2 * m + 2` it is in the
halting state matching the verdict, the work tape is all-false, and both input
heads are at `0`. -/
theorem unaryCmpM_final (x w : BinStr) (m : Nat)
    (hm : m = Nat.min (takeUnary x).1 (takeUnary w).1) :
    (run unaryCmpM (2 * m + 2) (startCfg unaryCmpM (tpair x w))).state
        = HaltState (decide ((takeUnary w).1 ≤ (takeUnary x).1)) ∧
      Tape.AllFalse (run unaryCmpM (2 * m + 2) (startCfg unaryCmpM (tpair x w))).work ∧
      (∀ i, ((run unaryCmpM (2 * m + 2) (startCfg unaryCmpM (tpair x w))).inputs i).pos = 0) := by
  have hinv := RwInv_run_at x w m hm m (Nat.le_refl m)
  obtain ⟨hst, hi0, hi1, hw⟩ := hinv
  have hcell : (run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).work.cell = false := by
    rw [hw]; simp
  have hstep : ucStep (run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).state
        (fun i => InTape.read ((run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).inputs i))
        (run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).work.cell
      = (HaltState (decide ((takeUnary w).1 ≤ (takeUnary x).1)), false, Dir.N, fun _ => Dir.N) := by
    rw [hst, hcell]
    exact ucStep_rw_false _ _
  have htime : 2 * m + 2 = (m + 1 + m) + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [htime]
    show (ucStep (run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).state
        (fun i => InTape.read ((run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).inputs i))
        (run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).work.cell).1
      = HaltState (decide ((takeUnary w).1 ≤ (takeUnary x).1))
    rw [hstep]
  · rw [htime]
    show Tape.AllFalse (Tape.move (Tape.write
      (run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).work
      (ucStep (run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).state
        (fun i => InTape.read ((run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).inputs i))
        (run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).work.cell).2.1)
      (ucStep (run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).state
        (fun i => InTape.read ((run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).inputs i))
        (run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).work.cell).2.2.1)
    rw [hstep, hw]
    rw [show m - m - 1 = 0 by omega]
    exact replicate_false_allFalse (m + 1)
  · rw [htime]
    intro i
    show ((stepCfg unaryCmpM (run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w)))).inputs i).pos = 0
    simp only [stepCfg]
    rw [hstep]
    show ((run unaryCmpM (m + 1 + m) (startCfg unaryCmpM (tpair x w))).inputs i).pos = 0
    have hi : i = 0 ∨ i = 1 := by
      rcases Nat.eq_zero_or_pos i.val with h | h
      · left; exact Fin.ext (by omega)
      · right; exact Fin.ext (by omega)
    rcases hi with rfl | rfl
    · rw [hi0]; simp
    · rw [hi1]; simp

theorem unaryCmpM_halt_run (x w : BinStr) (m : Nat)
    (hm : m = Nat.min (takeUnary x).1 (takeUnary w).1) :
    unaryCmpM.isHalt (run unaryCmpM (2 * m + 2) (startCfg unaryCmpM (tpair x w))).state = true := by
  obtain ⟨hst, _, _⟩ := unaryCmpM_final x w m hm
  rw [hst]
  exact unaryCmpM_isHalt_haltState _

theorem unaryCmpM_accept_run (x w : BinStr) (m : Nat)
    (hm : m = Nat.min (takeUnary x).1 (takeUnary w).1) :
    unaryCmpM.accept (run unaryCmpM (2 * m + 2) (startCfg unaryCmpM (tpair x w))).state
      = decide ((takeUnary w).1 ≤ (takeUnary x).1) := by
  obtain ⟨hst, _, _⟩ := unaryCmpM_final x w m hm
  rw [hst]
  exact unaryCmpM_accept_haltState _

theorem unaryCmpM_clean (x w : BinStr) (m : Nat)
    (hm : m = Nat.min (takeUnary x).1 (takeUnary w).1) :
    CleanCfg (run unaryCmpM (2 * m + 2) (startCfg unaryCmpM (tpair x w))) := by
  obtain ⟨_, hwork, hpos⟩ := unaryCmpM_final x w m hm
  exact ⟨hwork, hpos⟩

theorem unaryCmpM_first (x w : BinStr) (m : Nat)
    (hm : m = Nat.min (takeUnary x).1 (takeUnary w).1) :
    ∀ s, s < 2 * m + 2 →
      unaryCmpM.isHalt (run unaryCmpM s (startCfg unaryCmpM (tpair x w))).state = false := by
  intro s hs
  by_cases hle : s ≤ m
  · have hinv := ScanInv2_run x w s (by rw [← hm]; exact hle)
    rw [hinv.1]
    exact unaryCmpM_isHalt_scan
  · have hsge : m + 1 ≤ s := by omega
    obtain ⟨r, hr⟩ : ∃ r, s = m + 1 + r := ⟨s - (m + 1), by omega⟩
    have hrle : r ≤ m := by omega
    have hinv := RwInv_run_at x w m hm r hrle
    rw [hr, hinv.1]
    exact unaryCmpM_isHalt_rwState _

/-- **The unary comparator is a clean run.**  It decides the budget comparison
`(takeUnary w).1 ≤ (takeUnary x).1` in `2 * min + 2 ≤ 2 * (|x| + |w| + 1)`
steps, never halts earlier, and leaves a clean configuration. -/
theorem unaryCmpM_cleanRun :
    CleanRun unaryCmpM len2
      (fun a : Fin 2 → BinStr => decide ((takeUnary (a 1)).1 ≤ (takeUnary (a 0)).1)) := by
  refine ⟨1, 2, unaryCmpM_absorbing, ?_⟩
  intro args
  have hargs : args = tpair (args 0) (args 1) := (tpair_eta args).symm
  rw [hargs]
  refine ⟨2 * Nat.min (takeUnary (args 0)).1 (takeUnary (args 1)).1 + 2, ?_, ?_, ?_, ?_, ?_⟩
  · -- time bound
    show 2 * Nat.min (takeUnary (args 0)).1 (takeUnary (args 1)).1 + 2
      ≤ 2 * (len2 (tpair (args 0) (args 1)) + 1) ^ 1
    simp only [len2, tpair_apply_zero, tpair_apply_one]
    rw [Nat.pow_one]
    have h1 : Nat.min (takeUnary (args 0)).1 (takeUnary (args 1)).1 ≤ (args 0).length :=
      Nat.le_trans (Nat.min_le_left _ _) (takeUnary_fst_le (args 0))
    have h2 : Nat.min (takeUnary (args 0)).1 (takeUnary (args 1)).1 ≤ (args 1).length :=
      Nat.le_trans (Nat.min_le_right _ _) (takeUnary_fst_le (args 1))
    omega
  · exact unaryCmpM_halt_run (args 0) (args 1) _ rfl
  · rw [unaryCmpM_accept_run (args 0) (args 1) _ rfl]
    simp [tpair]
  · exact unaryCmpM_first (args 0) (args 1) _ rfl
  · exact unaryCmpM_clean (args 0) (args 1) _ rfl

/-- The comparator, as a `PolyTime2` decision procedure. -/
theorem unaryCmpM_polyTime2 :
    PolyTime2 (fun x w => decide ((takeUnary w).1 ≤ (takeUnary x).1)) := by
  have h := unaryCmpM_cleanRun.toPolyTimeK
  simpa [PolyTime2, len2] using h

/-- **The gate-bound core.**  When the gate count `g` and the budget `s` sit as
unary blocks at the fronts of the two input tapes, the comparator accepts exactly
when `s ≤ g` — the `C.numGates ≤ s` test of the gate stage. -/
theorem unaryCmpM_accept_encNat (g s : Nat) (rx rw : BinStr) :
    unaryCmpM.accept
      (run unaryCmpM (2 * Nat.min g s + 2)
        (startCfg unaryCmpM (tpair (encNat g ++ rx) (encNat s ++ rw)))).state
      = decide (s ≤ g) := by
  have hm : Nat.min g s
      = Nat.min (takeUnary (encNat g ++ rx)).1 (takeUnary (encNat s ++ rw)).1 := by
    simp only [takeUnary_encNat]
  rw [unaryCmpM_accept_run (encNat g ++ rx) (encNat s ++ rw) (Nat.min g s) hm]
  simp only [takeUnary_encNat]

/-! ## The gate-stage interface

`RestOKParse.restOKGateFn_localWitness` reduces the gate stage on the honest
witness to the two scans.  The theorem below restates that reduction, and
`RestOKGateClean.toPolyTime2` records that any clean-run gate engine is a
`PolyTime2` decision procedure for `restOKGateFn` — the remaining input to
`MCSPLocalCorePolyTime_of_parts`. -/

/-- On the honest witness the gate stage is exactly the two Boolean scans. -/
theorem restOKGateFn_honest_true_iff (n s : Nat) (tt : BinStr) (C : Circuit) :
    restOKGateFn (encInst n s tt) (localWitness n C) = true ↔
      C.numGates ≤ s ∧ inputsLt n C = true := by
  rw [restOKGateFn_localWitness]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- **A clean-run gate engine is polynomial time.**  This turns any future
`RestOKGateClean Mg` into the `PolyTime2` half of the MCSP gate obligation. -/
theorem RestOKGateClean.toPolyTime2 {M : Machine 2} (h : RestOKGateClean M) :
    PolyTime2 (fun x w => restOKGateFn x w) := by
  have h' := h.toPolyTimeK
  simpa [PolyTime2, len2] using h'

/-! ## What remains for `RestOKGateClean`

The file proves the machine-toolkit above.  The full gate engine still needs a
parser, which is a stack machine on the single work tape; the exact gap list is:

1. **Decode the instance.**  Scan input `0` through `encNat n ++ encNat s ++ tt`
   (`decInst`), recording `n` and `s` in unary and locating the truth table —
   a two-block unary scan (cf. `unaryCmpM` and `hdrCountM`) followed by a
   copy/skip phase.
2. **Consume the witness header.**  Read the unary `L` on input `1`
   (`takeUnary`), leaving a counter for the next phase (`hdrCountM` is the bare
   scan; it needs a rewind/erase wrapper, which `rewindEraseM` supplies).
3. **Parse `C` from the next `L + 1` bits** (`parseC`).  This is the genuinely
   hard step: `encC` is a prefix code with binary/unary tags, so recovering the
   tree needs a pushdown store.  On one work tape that means a stack encoding
   (a depth counter plus cells), and the correctness invariant is the fueled
   parser `parseC`'s recursion.
4. **Check `C.numGates ≤ s`.**  Count the parsed nodes into a unary work block
   and compare with the unary `s` block — exactly the comparison `unaryCmpM`
   proves, transplanted to a work-tape block.
5. **Check `inputsLt n C`.**  Another structural fold over the parsed tree,
   simultaneously checking every `inp i` against `n`.
6. **Clean up.**  Run `rewindEraseM k` with `k ≥` the maximum head excursion;
   by `rewindEraseM_cleanCfg` this restores both input heads to `0` and leaves
   the work tape all-false, and `counterMachine_first` gives the first-halt
   obligation of `CleanRun`.

Steps 1–2 and 4–6 are built from the components here (bounded counters,
unary comparison, rewind/erase); step 3 is the outstanding parser, which is why
`RestOKGateClean Mg` is not claimed for an explicit `Mg` in this file. -/

/-! ### Axiom footprints -/

#print axioms allFalse_run_of_writesOnlyFalse
#print axioms counterMachine_absorbing
#print axioms rewindEraseM_cleanCfg
#print axioms unaryCmpM_absorbing
#print axioms ScanInv2_run
#print axioms unaryCmpM_cleanRun
#print axioms unaryCmpM_polyTime2
#print axioms unaryCmpM_accept_encNat
#print axioms restOKGateFn_honest_true_iff
#print axioms RestOKGateClean.toPolyTime2

end PVNP
