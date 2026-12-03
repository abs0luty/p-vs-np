/-
Clean-run machines and their composition.

`PVNP/MCSPLocalMachine.lean` isolates the fact that `PolyTime2` is not closed
under `&&` as stated: a hypothesis machine may rely on a blank work tape and on
the input heads sitting at `0`, but the model of `PVNP/Complexity.lean` has no
rewind and no clear-the-tape primitive.  A machine that scans its input
left-to-right ends with the input head past the last cell and an arbitrary work
tape, so it cannot be followed by another machine that expects to start from
scratch.

This file supplies the missing ingredient and the composition theorem.

Design (option (a) of the task): a *clean run* predicate
---------------------------------------------------------
`CleanRun M len f` says that `M`, an absorbing machine, decides `f` on every
input tuple within a polynomial number of steps, and that at the *first*
halting time `t`

* the verdict is `f args`,
* the work tape is literally `Tape.blank`, and
* every input head is back at position `0`.

The predicate folds the "reset" into the hypothesis on `M`: a clean-run machine
is responsible for leaving a clean-start configuration behind.  Consequently
the sequencer below needs *no* clearing gadget — the tape is already blank at
the handoff — only a one-step state handoff.  This is the honest reading of
option (a): a reset primitive that clears an arbitrary tape is not expressible
in this model (the machine cannot detect the left end of the work tape), so the
tape-clearing obligation must be met by the component machines themselves.

The sequencer
-------------
`seqM M1 M2` runs `M1` until its first halting state, then hands off to `M2`.
It remembers `M1`'s verdict bit in the control: `M2`'s whole state space is
duplicated, once for "`M1` accepted" and once for "`M1` rejected".  The
duplicated copy still performs `M2`'s transitions, so both copies halt at the
same time and in a clean configuration, but the rejecting copy never accepts.
The result is the conjunction `fun args => f args && g args`, and — because
both factors end clean — `CleanRun` is closed under this composition.  Iterating
the theorem sequences any finite pipeline of clean-run stages.

Main results
------------
* `CleanRun` — the predicate.
* `CleanRun.toPolyTimeK` — a clean run is in particular polynomial time.
* `CleanRun.mono` — relaxation of the length measure.
* `CleanRun.lift12` — a clean `Machine 1` lifts to a clean `Machine 2`.
* `seqM` — the sequencer.
* `CleanRun.comp` — closure of `CleanRun` under sequencing, with time bound
  `t1 + 1 + t2` and computand `f && g`.
* `CleanRun.comp_polyTimeK` — the `PolyTimeK` corollary.

No `sorry`, no `axiom`, no `native_decide`; imports are Lean 4 core plus
`PVNP.Complexity`.
-/
import PVNP.Complexity

namespace PVNP

/-! ### Running for a sum of steps -/

/-- Iterating a run splits at a sum: `run M (a + b) c = run M b (run M a c)`. -/
theorem run_add {k : Nat} (M : Machine k) (a b : Nat) (c : Config k M) :
    run M (a + b) c = run M b (run M a c) := by
  induction b with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, run, ih, run]

/-! ### Input tapes never change their data -/

/-- Moving an input head only changes the position, never the data. -/
theorem InTape.move_data (t : InTape) (d : Dir) : (t.move d).data = t.data := by
  cases d <;> rfl

/-- One step never changes the data of an input tape. -/
theorem stepCfg_inputs_data {k : Nat} (M : Machine k) (c : Config k M) (i : Fin k) :
    ((stepCfg M c).inputs i).data = (c.inputs i).data := by
  simp only [stepCfg]
  exact InTape.move_data _ _

/-- A run never changes the data of an input tape. -/
theorem run_inputs_data {k : Nat} (M : Machine k) (t : Nat) (c : Config k M)
    (i : Fin k) : ((run M t c).inputs i).data = (c.inputs i).data := by
  induction t with
  | zero => rfl
  | succ n ih =>
      show ((stepCfg M (run M n c)).inputs i).data = (c.inputs i).data
      rw [stepCfg_inputs_data, ih]

/-! ### Clean configurations and clean runs -/

/-- A configuration is **clean** when the work tape is the canonical blank tape
and every input head sits at position `0`.  This is exactly the shape of
`startCfg`, apart from the control state. -/
def CleanCfg {k : Nat} {M : Machine k} (c : Config k M) : Prop :=
  c.work = Tape.blank ∧ ∀ i : Fin k, (c.inputs i).pos = 0

/-- The initial configuration is clean. -/
theorem CleanCfg.startCfg {k : Nat} (M : Machine k) (args : Fin k → BinStr) :
    CleanCfg (startCfg M args) := by
  refine ⟨rfl, ?_⟩
  intro i
  rfl

/-- **A clean run.**  `M` decides `f` within `c * (len args + 1) ^ deg` steps,
and at its *first* halting time the verdict is `f args`, the work tape is blank
and all heads are back at `0`.  The first-halting condition is what lets the
sequencer hand off exactly once, at the moment the tape is known to be clean. -/
def CleanRun {k : Nat} (M : Machine k) (len : (Fin k → BinStr) → Nat)
    (f : (Fin k → BinStr) → Bool) : Prop :=
  ∃ (deg c : Nat), Absorbing M ∧
    ∀ args : Fin k → BinStr,
      ∃ t : Nat,
        t ≤ c * (len args + 1) ^ deg ∧
        M.isHalt (run M t (startCfg M args)).state = true ∧
        M.accept (run M t (startCfg M args)).state = f args ∧
        (∀ s : Nat, s < t → M.isHalt (run M s (startCfg M args)).state = false) ∧
        CleanCfg (run M t (startCfg M args))

/-- A clean run is a polynomial-time decision procedure. -/
theorem CleanRun.toPolyTimeK {k : Nat} {M : Machine k} {len : (Fin k → BinStr) → Nat}
    {f : (Fin k → BinStr) → Bool} (h : CleanRun M len f) : PolyTimeK len f := by
  obtain ⟨deg, c, hAbs, hb⟩ := h
  refine ⟨M, deg, c, hAbs, ?_⟩
  intro args
  obtain ⟨t, ht, hhalt, hacc, -, -⟩ := hb args
  exact ⟨t, ht, hhalt, hacc⟩

/-- A clean run with respect to `len` is a clean run with respect to any larger
length measure. -/
theorem CleanRun.mono {k : Nat} {M : Machine k} {len len' : (Fin k → BinStr) → Nat}
    {f : (Fin k → BinStr) → Bool} (h : CleanRun M len f)
    (hle : ∀ args, len args ≤ len' args) : CleanRun M len' f := by
  obtain ⟨deg, c, hAbs, hb⟩ := h
  refine ⟨deg, c, hAbs, ?_⟩
  intro args
  obtain ⟨t, ht, hhalt, hacc, hfirst, hclean⟩ := hb args
  refine ⟨t, ?_, hhalt, hacc, hfirst, hclean⟩
  have h1 : len args + 1 ≤ len' args + 1 := Nat.succ_le_succ (hle args)
  have h2 : (len args + 1) ^ deg ≤ (len' args + 1) ^ deg := Nat.pow_le_pow_left h1 deg
  exact Nat.le_trans ht (Nat.mul_le_mul_left c h2)

/-! ### Lifting a clean one-input machine to two inputs

`lift12` (from `PVNP/Complexity.lean`) adds an ignored second input tape.  The
lifted machine keeps the same control and work tape and never moves input `1`,
so a clean run lifts to a clean run. -/

/-- The lifted step never moves input head `1`. -/
theorem lift12_step_dir1 (M : Machine 1) (q : Fin M.Q) (σ : Fin 2 → Option Bool)
    (w : Bool) : ((PVNP.lift12 M).step q σ w).2.2.2 1 = Dir.N := by
  simp only [PVNP.lift12]
  show (if ((1 : Fin 2) = 0) then (M.step q (fun _ => σ 0) w).2.2.2 0 else Dir.N) = Dir.N
  exact ite_eq_right (by decide : ¬ ((1 : Fin 2) = 0))

/-- One `PVNP.lift12` step leaves input tape `1` untouched. -/
theorem lift12_inputs1_step (M : Machine 1) (c : Config 2 (PVNP.lift12 M)) :
    (stepCfg (PVNP.lift12 M) c).inputs 1 = c.inputs 1 := by
  show (c.inputs 1).move
    (((PVNP.lift12 M).step c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.2.2 1)
    = c.inputs 1
  have hdir :
      ((PVNP.lift12 M).step c.state (fun i => InTape.read (c.inputs i)) c.work.cell).2.2.2 1
        = Dir.N :=
    lift12_step_dir1 M c.state (fun i => InTape.read (c.inputs i)) c.work.cell
  rw [hdir]
  rfl

/-- The second input tape of a `PVNP.lift12` run is untouched. -/
theorem lift12_input1 (M : Machine 1) (args : Fin 2 → BinStr) :
    ∀ t : Nat,
      (run (PVNP.lift12 M) t (startCfg (PVNP.lift12 M) args)).inputs 1 = ⟨args 1, 0⟩ := by
  intro t
  induction t with
  | zero => rfl
  | succ n ih =>
      show (stepCfg (PVNP.lift12 M)
        (run (PVNP.lift12 M) n (startCfg (PVNP.lift12 M) args))).inputs 1 = ⟨args 1, 0⟩
      rw [lift12_inputs1_step]
      exact ih

/-- **`CleanRun` lifts along `PVNP.lift12`.**  The length measure becomes the one
of the first input; the ignored input contributes nothing. -/
theorem CleanRun.lift12 {M : Machine 1} {len : (Fin 1 → BinStr) → Nat}
    {f : (Fin 1 → BinStr) → Bool} (h : CleanRun M len f) :
    CleanRun (PVNP.lift12 M) (fun a : Fin 2 → BinStr => len (fun _ => a 0))
      (fun a : Fin 2 → BinStr => f (fun _ => a 0)) := by
  obtain ⟨deg, c, hAbs, hb⟩ := h
  refine ⟨deg, c, Absorbing.lift12 hAbs, ?_⟩
  intro args
  obtain ⟨t, ht, hhalt, hacc, hfirst, hclean⟩ := hb (fun _ : Fin 1 => args 0)
  refine ⟨t, ht, ?_, ?_, ?_, ?_⟩
  · show M.isHalt (run (PVNP.lift12 M) t (startCfg (PVNP.lift12 M) args)).state = true
    rw [lift12_run_state]
    exact hhalt
  · show M.accept (run (PVNP.lift12 M) t (startCfg (PVNP.lift12 M) args)).state
      = f (fun _ : Fin 1 => args 0)
    rw [lift12_run_state]
    exact hacc
  · intro s hs
    show M.isHalt (run (PVNP.lift12 M) s (startCfg (PVNP.lift12 M) args)).state = false
    rw [lift12_run_state]
    exact hfirst s hs
  · -- clean
    obtain ⟨hw, hpos⟩ := hclean
    have hL := LAgree.run M args t
    obtain ⟨_hst, hLw, hLi⟩ := hL
    refine ⟨?_, ?_⟩
    · show (run (PVNP.lift12 M) t (startCfg (PVNP.lift12 M) args)).work = Tape.blank
      rw [hLw]
      exact hw
    · intro i
      have hcases : i = 0 ∨ i = 1 := by
        have := i.isLt
        rcases Nat.eq_zero_or_pos i.val with h0 | hposn
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by omega)
      rcases hcases with rfl | rfl
      · show ((run (PVNP.lift12 M) t (startCfg (PVNP.lift12 M) args)).inputs 0).pos = 0
        rw [hLi]
        exact hpos 0
      · show ((run (PVNP.lift12 M) t (startCfg (PVNP.lift12 M) args)).inputs 1).pos = 0
        rw [lift12_input1]

/-! ### A concrete clean-run machine

`acceptNowM` is the one-state machine that halts immediately, accepting, without
touching anything.  It is the unit of sequencing and certifies that `CleanRun`
is inhabited. -/

/-- The machine that halts at once and accepts. -/
def acceptNowM (k : Nat) : Machine k where
  Q      := 1
  start  := 0
  isHalt _ := true
  accept _ := true
  step q _ _ := (q, false, Dir.N, fun _ => Dir.N)

theorem acceptNowM_absorbing (k : Nat) : Absorbing (acceptNowM k) := by
  intro q σ w _
  rfl

/-- `acceptNowM` is a clean run of the constant-`true` function at horizon `0`. -/
theorem acceptNowM_cleanRun (k : Nat) (len : (Fin k → BinStr) → Nat) :
    CleanRun (acceptNowM k) len (fun _ => true) := by
  refine ⟨0, 0, acceptNowM_absorbing k, ?_⟩
  intro args
  refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rfl
  · rfl
  · intro s hs
    omega
  · exact CleanCfg.startCfg _ _

/-! ### The sequencer machine

`seqM M1 M2` runs `M1` until its first halting state and then hands off to `M2`.
The control of `M2` is duplicated, once for each value of `M1`'s verdict bit, and
both copies run `M2`'s transitions; only the "accepted" copy can accept.  Thus
the composed machine halts at the same horizon whichever way `M1` decided, and
its verdict is `f && g`. -/

variable {k : Nat}

/-- Left injection of an `M1` state into the composed control. -/
abbrev seqInl (M1 M2 : Machine k) (q : Fin M1.Q) : Fin (M1.Q + 2 * M2.Q) :=
  ⟨q.val, by have := q.isLt; omega⟩

/-- Offset of the `M2` block in the composed control: the first copy (rejected
handoff) sits immediately after the `M1` block, the second one after it.  A
`Bool` pattern match, so it computes definitionally. -/
abbrev seqOff (M2 : Machine k) : Bool → Nat
  | false => 0
  | true  => M2.Q

@[simp] theorem seqOff_false (M2 : Machine k) : seqOff M2 false = 0 := rfl
@[simp] theorem seqOff_true (M2 : Machine k) : seqOff M2 true = M2.Q := rfl

/-- Right injection: `b` is the remembered `M1` verdict. -/
abbrev seqInr (M1 M2 : Machine k) (b : Bool) (q : Fin M2.Q) : Fin (M1.Q + 2 * M2.Q) :=
  ⟨M1.Q + seqOff M2 b + q.val, by
    have := q.isLt
    cases b <;> simp [seqOff] <;> omega⟩

@[simp] theorem seqInl_val (M1 M2 : Machine k) (q : Fin M1.Q) :
    (seqInl M1 M2 q).val = q.val := rfl

@[simp] theorem seqInr_val_false (M1 M2 : Machine k) (q : Fin M2.Q) :
    (seqInr M1 M2 false q).val = M1.Q + q.val := rfl

@[simp] theorem seqInr_val_true (M1 M2 : Machine k) (q : Fin M2.Q) :
    (seqInr M1 M2 true q).val = M1.Q + M2.Q + q.val := rfl

/-! #### The transition, halting and acceptance predicates -/

/-- Halting of the sequencer: never in the `M1` block, `M2`'s own halting
predicate in either `M2` block (the copied blocks run identically). -/
def seqIsHalt (M1 M2 : Machine k) (q : Fin (M1.Q + 2 * M2.Q)) : Bool :=
  if _h : q.val < M1.Q then false
  else if h2 : q.val < M1.Q + M2.Q then
    M2.isHalt ⟨q.val - M1.Q, by omega⟩
  else
    M2.isHalt ⟨q.val - (M1.Q + M2.Q), by omega⟩

/-- Acceptance: only the copy reached through an accepting `M1` verdict can
accept. -/
def seqAccept (M1 M2 : Machine k) (q : Fin (M1.Q + 2 * M2.Q)) : Bool :=
  if _h : q.val < M1.Q then false
  else if _h2 : q.val < M1.Q + M2.Q then false
  else M2.accept ⟨q.val - (M1.Q + M2.Q), by omega⟩

/-- The transition.  In the `M1` block it follows `M1`; at an `M1` halting state
it hands off to the `M2` block selected by `M1`'s verdict.  In an `M2` block it
follows `M2`. -/
def seqStep (M1 M2 : Machine k) (q : Fin (M1.Q + 2 * M2.Q))
    (σ : Fin k → Option Bool) (w : Bool) :
    Fin (M1.Q + 2 * M2.Q) × Bool × Dir × (Fin k → Dir) :=
  if h : q.val < M1.Q then
    let q1 : Fin M1.Q := ⟨q.val, h⟩
    if M1.isHalt q1 then
      (seqInr M1 M2 (M1.accept q1) M2.start, false, Dir.N, fun _ => Dir.N)
    else
      let s := M1.step q1 σ w
      (seqInl M1 M2 s.1, s.2.1, s.2.2.1, s.2.2.2)
  else if h2 : q.val < M1.Q + M2.Q then
    let q2 : Fin M2.Q := ⟨q.val - M1.Q, by omega⟩
    let s := M2.step q2 σ w
    (seqInr M1 M2 false s.1, s.2.1, s.2.2.1, s.2.2.2)
  else
    let q2 : Fin M2.Q := ⟨q.val - (M1.Q + M2.Q), by omega⟩
    let s := M2.step q2 σ w
    (seqInr M1 M2 true s.1, s.2.1, s.2.2.1, s.2.2.2)

/-- **The sequencer.** -/
def seqM (M1 M2 : Machine k) : Machine k where
  Q      := M1.Q + 2 * M2.Q
  start  := seqInl M1 M2 M1.start
  isHalt := seqIsHalt M1 M2
  accept := seqAccept M1 M2
  step   := seqStep M1 M2

@[simp] theorem seqM_Q (M1 M2 : Machine k) : (seqM M1 M2).Q = M1.Q + 2 * M2.Q := rfl
@[simp] theorem seqM_start (M1 M2 : Machine k) :
    (seqM M1 M2).start = seqInl M1 M2 M1.start := rfl
@[simp] theorem seqM_isHalt_def (M1 M2 : Machine k) :
    (seqM M1 M2).isHalt = seqIsHalt M1 M2 := rfl
@[simp] theorem seqM_accept_def (M1 M2 : Machine k) :
    (seqM M1 M2).accept = seqAccept M1 M2 := rfl
@[simp] theorem seqM_step_def (M1 M2 : Machine k) :
    (seqM M1 M2).step = seqStep M1 M2 := rfl

/-- Application-level versions of the field equations, so that rewrites do not
have to transport the (definitionally equal) state types. -/
theorem seqM_isHalt_apply (M1 M2 : Machine k) (q : Fin (seqM M1 M2).Q) :
    (seqM M1 M2).isHalt q = seqIsHalt M1 M2 q := rfl

theorem seqM_accept_apply (M1 M2 : Machine k) (q : Fin (seqM M1 M2).Q) :
    (seqM M1 M2).accept q = seqAccept M1 M2 q := rfl

theorem seqM_step_apply (M1 M2 : Machine k) (q : Fin (seqM M1 M2).Q)
    (σ : Fin k → Option Bool) (w : Bool) :
    (seqM M1 M2).step q σ w = seqStep M1 M2 q σ w := rfl

/-! #### Facts about the two `M2` blocks -/

theorem seqInr_false_lt1 (M1 M2 : Machine k) (q : Fin M2.Q) :
    ¬ ((seqInr M1 M2 false q).val < M1.Q) := by
  dsimp only
  rw [seqOff_false]
  omega

theorem seqInr_false_lt2 (M1 M2 : Machine k) (q : Fin M2.Q) :
    (seqInr M1 M2 false q).val < M1.Q + M2.Q := by
  dsimp only
  rw [seqOff_false]
  omega

theorem seqInr_true_lt1 (M1 M2 : Machine k) (q : Fin M2.Q) :
    ¬ ((seqInr M1 M2 true q).val < M1.Q) := by
  dsimp only
  rw [seqOff_true]
  omega

theorem seqInr_true_lt2 (M1 M2 : Machine k) (q : Fin M2.Q) :
    ¬ ((seqInr M1 M2 true q).val < M1.Q + M2.Q) := by
  dsimp only
  rw [seqOff_true]
  omega

/-- Every composed state is an `M1` state, a rejected-handoff `M2` state, or an
accepted-handoff `M2` state. -/
theorem seq_cases (M1 M2 : Machine k) (q : Fin (M1.Q + 2 * M2.Q)) :
    (∃ q1 : Fin M1.Q, q = seqInl M1 M2 q1) ∨
    (∃ q2 : Fin M2.Q, q = seqInr M1 M2 false q2) ∨
    (∃ q2 : Fin M2.Q, q = seqInr M1 M2 true q2) := by
  by_cases h1 : q.val < M1.Q
  · left
    refine ⟨⟨q.val, h1⟩, ?_⟩
    apply Fin.ext
    rfl
  · by_cases h2 : q.val < M1.Q + M2.Q
    · right; left
      refine ⟨⟨q.val - M1.Q, by omega⟩, ?_⟩
      apply Fin.ext
      dsimp only
      rw [seqOff_false, Nat.add_zero, Nat.add_sub_cancel' (by omega : M1.Q ≤ q.val)]
    · right; right
      refine ⟨⟨q.val - (M1.Q + M2.Q), by omega⟩, ?_⟩
      apply Fin.ext
      dsimp only
      rw [seqOff_true, Nat.add_sub_cancel' (by omega : M1.Q + M2.Q ≤ q.val)]

/-! #### Value lemmas for the transition on each block -/

theorem seqIsHalt_inl (M1 M2 : Machine k) (q : Fin M1.Q) :
    seqIsHalt M1 M2 (seqInl M1 M2 q) = false := by
  unfold seqIsHalt
  rw [dite_eq_left q.isLt]

theorem seqIsHalt_inr_false (M1 M2 : Machine k) (q : Fin M2.Q) :
    seqIsHalt M1 M2 (seqInr M1 M2 false q) = M2.isHalt q := by
  unfold seqIsHalt
  rw [dite_eq_right (seqInr_false_lt1 M1 M2 q)]
  rw [dite_eq_left (seqInr_false_lt2 M1 M2 q)]
  have hfin : (⟨(seqInr M1 M2 false q).val - M1.Q, by rw [seqInr_val_false]; omega⟩ : Fin M2.Q) = q := by
    apply Fin.ext
    dsimp only
    rw [seqOff_false]
    omega
  rw [hfin]

theorem seqIsHalt_inr_true (M1 M2 : Machine k) (q : Fin M2.Q) :
    seqIsHalt M1 M2 (seqInr M1 M2 true q) = M2.isHalt q := by
  unfold seqIsHalt
  rw [dite_eq_right (seqInr_true_lt1 M1 M2 q)]
  rw [dite_eq_right (seqInr_true_lt2 M1 M2 q)]
  have hfin : (⟨(seqInr M1 M2 true q).val - (M1.Q + M2.Q), by rw [seqInr_val_true]; omega⟩ : Fin M2.Q) = q := by
    apply Fin.ext
    dsimp only
    rw [seqOff_true]
    omega
  rw [hfin]

theorem seqIsHalt_inr (M1 M2 : Machine k) (b : Bool) (q : Fin M2.Q) :
    seqIsHalt M1 M2 (seqInr M1 M2 b q) = M2.isHalt q := by
  cases b
  · exact seqIsHalt_inr_false M1 M2 q
  · exact seqIsHalt_inr_true M1 M2 q

theorem seqAccept_inl (M1 M2 : Machine k) (q : Fin M1.Q) :
    seqAccept M1 M2 (seqInl M1 M2 q) = false := by
  unfold seqAccept
  rw [dite_eq_left q.isLt]

theorem seqAccept_inr (M1 M2 : Machine k) (b : Bool) (q : Fin M2.Q) :
    seqAccept M1 M2 (seqInr M1 M2 b q) = (b && M2.accept q) := by
  cases b
  · unfold seqAccept
    rw [dite_eq_right (seqInr_false_lt1 M1 M2 q)]
    rw [dite_eq_left (seqInr_false_lt2 M1 M2 q)]
    rfl
  · unfold seqAccept
    rw [dite_eq_right (seqInr_true_lt1 M1 M2 q)]
    rw [dite_eq_right (seqInr_true_lt2 M1 M2 q)]
    have hfin : (⟨(seqInr M1 M2 true q).val - (M1.Q + M2.Q), by rw [seqInr_val_true]; omega⟩ : Fin M2.Q) = q := by
      apply Fin.ext
      dsimp only
      rw [seqOff_true]
      omega
    rw [hfin]
    rfl

theorem seqStep_inl (M1 M2 : Machine k) (q : Fin M1.Q)
    (σ : Fin k → Option Bool) (w : Bool) (hq : M1.isHalt q = false) :
    seqStep M1 M2 (seqInl M1 M2 q) σ w =
      (let s := M1.step q σ w
       (seqInl M1 M2 s.1, s.2.1, s.2.2.1, s.2.2.2)) := by
  unfold seqStep
  rw [dite_eq_left q.isLt]
  dsimp only
  rw [show M1.isHalt (⟨q.val, q.isLt⟩ : Fin M1.Q) = false from hq]
  rfl

theorem seqStep_handoff (M1 M2 : Machine k) (q : Fin M1.Q)
    (σ : Fin k → Option Bool) (w : Bool) (hq : M1.isHalt q = true) :
    seqStep M1 M2 (seqInl M1 M2 q) σ w =
      (seqInr M1 M2 (M1.accept q) M2.start, false, Dir.N, fun _ => Dir.N) := by
  unfold seqStep
  rw [dite_eq_left q.isLt]
  dsimp only
  rw [show M1.isHalt (⟨q.val, q.isLt⟩ : Fin M1.Q) = true from hq]
  rfl

theorem seqStep_inr_false (M1 M2 : Machine k) (q : Fin M2.Q)
    (σ : Fin k → Option Bool) (w : Bool) :
    seqStep M1 M2 (seqInr M1 M2 false q) σ w =
      (let s := M2.step q σ w
       (seqInr M1 M2 false s.1, s.2.1, s.2.2.1, s.2.2.2)) := by
  unfold seqStep
  rw [dite_eq_right (seqInr_false_lt1 M1 M2 q)]
  rw [dite_eq_left (seqInr_false_lt2 M1 M2 q)]
  have hfin : (⟨(seqInr M1 M2 false q).val - M1.Q, by rw [seqInr_val_false]; omega⟩ : Fin M2.Q) = q := by
    apply Fin.ext
    dsimp only
    rw [seqOff_false]
    omega
  rw [hfin]

theorem seqStep_inr_true (M1 M2 : Machine k) (q : Fin M2.Q)
    (σ : Fin k → Option Bool) (w : Bool) :
    seqStep M1 M2 (seqInr M1 M2 true q) σ w =
      (let s := M2.step q σ w
       (seqInr M1 M2 true s.1, s.2.1, s.2.2.1, s.2.2.2)) := by
  unfold seqStep
  rw [dite_eq_right (seqInr_true_lt1 M1 M2 q)]
  rw [dite_eq_right (seqInr_true_lt2 M1 M2 q)]
  have hfin : (⟨(seqInr M1 M2 true q).val - (M1.Q + M2.Q), by rw [seqInr_val_true]; omega⟩ : Fin M2.Q) = q := by
    apply Fin.ext
    dsimp only
    rw [seqOff_true]
    omega
  rw [hfin]

theorem seqStep_inr (M1 M2 : Machine k) (b : Bool) (q : Fin M2.Q)
    (σ : Fin k → Option Bool) (w : Bool) :
    seqStep M1 M2 (seqInr M1 M2 b q) σ w =
      (let s := M2.step q σ w
       (seqInr M1 M2 b s.1, s.2.1, s.2.2.1, s.2.2.2)) := by
  cases b
  · exact seqStep_inr_false M1 M2 q σ w
  · exact seqStep_inr_true M1 M2 q σ w

/-- The sequencer is absorbing whenever both parts are. -/
theorem seqM_absorbing (M1 M2 : Machine k) (_h1 : Absorbing M1) (h2 : Absorbing M2) :
    Absorbing (seqM M1 M2) := by
  intro q σ w hq
  simp only [seqM_isHalt_def, seqM_step_def] at hq ⊢
  rcases seq_cases M1 M2 q with ⟨q1, rfl⟩ | ⟨q2, rfl⟩ | ⟨q2, rfl⟩
  · rw [seqIsHalt_inl] at hq
    exact absurd hq (by decide)
  · rw [seqIsHalt_inr] at hq
    rw [seqStep_inr]
    dsimp only
    rw [h2 q2 σ w hq]
  · rw [seqIsHalt_inr] at hq
    rw [seqStep_inr]
    dsimp only
    rw [h2 q2 σ w hq]

/-! #### Simulation of each block -/

/-- The composed configuration agrees with the underlying `M1` configuration. -/
def Sim1 (M1 M2 : Machine k) (c1 : Config k M1) (c : Config k (seqM M1 M2)) : Prop :=
  c.state = seqInl M1 M2 c1.state ∧ c.work = c1.work ∧ c.inputs = c1.inputs

/-- The composed configuration agrees with the underlying `M2` configuration,
in the block selected by `b`. -/
def Sim2 (M1 M2 : Machine k) (b : Bool) (c2 : Config k M2)
    (c : Config k (seqM M1 M2)) : Prop :=
  c.state = seqInr M1 M2 b c2.state ∧ c.work = c2.work ∧ c.inputs = c2.inputs

theorem sim1_start (M1 M2 : Machine k) (args : Fin k → BinStr) :
    Sim1 M1 M2 (startCfg M1 args) (startCfg (seqM M1 M2) args) := by
  refine ⟨rfl, rfl, rfl⟩

theorem sim1_step (M1 M2 : Machine k) (c1 : Config k M1) (c : Config k (seqM M1 M2))
    (h : Sim1 M1 M2 c1 c) (hnh : M1.isHalt c1.state = false) :
    Sim1 M1 M2 (stepCfg M1 c1) (stepCfg (seqM M1 M2) c) := by
  obtain ⟨hs, hw, hi⟩ := h
  have hσ : (fun i : Fin k => InTape.read (c.inputs i))
      = (fun i : Fin k => InTape.read (c1.inputs i)) := by rw [hi]
  have hcell : c.work.cell = c1.work.cell := by rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_inl M1 M2 c1.state (fun i => InTape.read (c1.inputs i)) c.work.cell hnh, hw]
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_inl M1 M2 c1.state (fun i => InTape.read (c1.inputs i)) c.work.cell hnh, hw]
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_inl M1 M2 c1.state (fun i => InTape.read (c1.inputs i)) c.work.cell hnh, hi, hw]

/-- At an `M1` halting state with a blank work tape, the sequencer hands off to
the block selected by `M1`'s verdict, leaves the clean configuration intact and
does not move any input head. -/
theorem sim1_handoff (M1 M2 : Machine k) (c1 : Config k M1) (c : Config k (seqM M1 M2))
    (h : Sim1 M1 M2 c1 c) (hh : M1.isHalt c1.state = true)
    (hclean : c.work = Tape.blank) :
    (stepCfg (seqM M1 M2) c).state = seqInr M1 M2 (M1.accept c1.state) M2.start ∧
    (stepCfg (seqM M1 M2) c).work = Tape.blank ∧
    (stepCfg (seqM M1 M2) c).inputs = c.inputs := by
  obtain ⟨hs, hw, hi⟩ := h
  have hσ : (fun i : Fin k => InTape.read (c.inputs i))
      = (fun i : Fin k => InTape.read (c1.inputs i)) := by rw [hi]
  have hcell : c.work.cell = false := by rw [hclean]; rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_handoff M1 M2 c1.state (fun i => InTape.read (c1.inputs i)) c.work.cell hh]
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_handoff M1 M2 c1.state (fun i => InTape.read (c1.inputs i)) c.work.cell hh,
      hclean]
    rfl
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_handoff M1 M2 c1.state (fun i => InTape.read (c1.inputs i)) c.work.cell hh]
    funext i
    rfl

theorem sim2_step (M1 M2 : Machine k) (b : Bool) (c2 : Config k M2)
    (c : Config k (seqM M1 M2)) (h : Sim2 M1 M2 b c2 c) :
    Sim2 M1 M2 b (stepCfg M2 c2) (stepCfg (seqM M1 M2) c) := by
  obtain ⟨hs, hw, hi⟩ := h
  have hσ : (fun i : Fin k => InTape.read (c.inputs i))
      = (fun i : Fin k => InTape.read (c2.inputs i)) := by rw [hi]
  have hcell : c.work.cell = c2.work.cell := by rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_inr M1 M2 b c2.state (fun i => InTape.read (c2.inputs i)) c.work.cell, hw]
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_inr M1 M2 b c2.state (fun i => InTape.read (c2.inputs i)) c.work.cell, hw]
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_inr M1 M2 b c2.state (fun i => InTape.read (c2.inputs i)) c.work.cell, hi, hw]

/-- The `M1` block is simulated up to the first halting time. -/
theorem sim1_run (M1 M2 : Machine k) (args : Fin k → BinStr) (t1 : Nat)
    (hfirst : ∀ s : Nat, s < t1 → M1.isHalt (run M1 s (startCfg M1 args)).state = false) :
    ∀ s : Nat, s ≤ t1 →
      Sim1 M1 M2 (run M1 s (startCfg M1 args)) (run (seqM M1 M2) s (startCfg (seqM M1 M2) args)) := by
  intro s
  induction s with
  | zero => intro _; exact sim1_start M1 M2 args
  | succ n ih =>
      intro hs
      exact sim1_step M1 M2 _ _ (ih (by omega)) (hfirst n (by omega))

/-- An input-tape vector with all heads at `0` and the given data is the one of
`startCfg`. -/
theorem inputs_eq_startCfg {k : Nat} {M : Machine k} (args : Fin k → BinStr)
    (c : Config k M) (hpos : ∀ i, (c.inputs i).pos = 0)
    (hdata : ∀ i, (c.inputs i).data = args i) :
    c.inputs = fun i => ⟨args i, 0⟩ := by
  funext i
  have hp := hpos i
  have hd := hdata i
  cases hci : c.inputs i
  rw [hci] at hd hp
  simp only [InTape.mk.injEq] at hd hp ⊢
  exact ⟨hd, hp⟩

/-- At time `t1 + 1` the sequencer is in the `M2` block matching `startCfg M2`,
with the `M1` verdict remembered. -/
theorem seqM_base2 (M1 M2 : Machine k) (args : Fin k → BinStr) (t1 : Nat)
    (hfirst : ∀ s : Nat, s < t1 → M1.isHalt (run M1 s (startCfg M1 args)).state = false)
    (hhalt : M1.isHalt (run M1 t1 (startCfg M1 args)).state = true)
    (hclean : CleanCfg (run M1 t1 (startCfg M1 args))) :
    Sim2 M1 M2 (M1.accept (run M1 t1 (startCfg M1 args)).state) (startCfg M2 args)
      (run (seqM M1 M2) (t1 + 1) (startCfg (seqM M1 M2) args)) := by
  have hsim := sim1_run M1 M2 args t1 hfirst t1 (Nat.le_refl t1)
  have hcleanSeq : (run (seqM M1 M2) t1 (startCfg (seqM M1 M2) args)).work = Tape.blank := by
    rw [hsim.2.1]
    exact hclean.1
  have hhand := sim1_handoff M1 M2 _ _ hsim hhalt hcleanSeq
  refine ⟨?_, ?_, ?_⟩
  · show (run (seqM M1 M2) (t1 + 1) (startCfg (seqM M1 M2) args)).state
      = seqInr M1 M2 (M1.accept (run M1 t1 (startCfg M1 args)).state) M2.start
    show (stepCfg (seqM M1 M2)
      (run (seqM M1 M2) t1 (startCfg (seqM M1 M2) args))).state = _
    exact hhand.1
  · show (run (seqM M1 M2) (t1 + 1) (startCfg (seqM M1 M2) args)).work = Tape.blank
    show (stepCfg (seqM M1 M2)
      (run (seqM M1 M2) t1 (startCfg (seqM M1 M2) args))).work = Tape.blank
    exact hhand.2.1
  · show (run (seqM M1 M2) (t1 + 1) (startCfg (seqM M1 M2) args)).inputs
      = (fun i : Fin k => ⟨args i, 0⟩)
    show (stepCfg (seqM M1 M2)
      (run (seqM M1 M2) t1 (startCfg (seqM M1 M2) args))).inputs
      = (fun i : Fin k => ⟨args i, 0⟩)
    rw [hhand.2.2, hsim.2.2]
    exact inputs_eq_startCfg args _ (fun i => hclean.2 i) (fun i => by
      rw [run_inputs_data]
      rfl)

/-- From the handoff on, the `M2` block is simulated exactly. -/
theorem sim2_run (M1 M2 : Machine k) (b : Bool) (args : Fin k → BinStr)
    (c0 : Config k (seqM M1 M2)) (hbase : Sim2 M1 M2 b (startCfg M2 args) c0) :
    ∀ s : Nat, Sim2 M1 M2 b (run M2 s (startCfg M2 args)) (run (seqM M1 M2) s c0) := by
  intro s
  induction s with
  | zero => exact hbase
  | succ n ih => exact sim2_step M1 M2 b _ _ ih

/-- The final state of the composed run is the `M2` block state, with `M1`'s
verdict remembered. -/
theorem seqM_run_final (M1 M2 : Machine k) (args : Fin k → BinStr) (t1 t2 : Nat)
    (hfirst : ∀ s : Nat, s < t1 → M1.isHalt (run M1 s (startCfg M1 args)).state = false)
    (hhalt : M1.isHalt (run M1 t1 (startCfg M1 args)).state = true)
    (hclean : CleanCfg (run M1 t1 (startCfg M1 args))) :
    (run (seqM M1 M2) (t1 + 1 + t2) (startCfg (seqM M1 M2) args)).state
      = seqInr M1 M2 (M1.accept (run M1 t1 (startCfg M1 args)).state)
          (run M2 t2 (startCfg M2 args)).state := by
  have hbase := seqM_base2 M1 M2 args t1 hfirst hhalt hclean
  have hsim := sim2_run M1 M2 (M1.accept (run M1 t1 (startCfg M1 args)).state) args
    (run (seqM M1 M2) (t1 + 1) (startCfg (seqM M1 M2) args)) hbase t2
  rw [show t1 + 1 + t2 = (t1 + 1) + t2 from rfl, run_add]
  exact hsim.1

/-- The composed run halts at the horizon when `M2` does. -/
theorem seqM_run_halt (M1 M2 : Machine k) (args : Fin k → BinStr) (t1 t2 : Nat)
    (hfirst : ∀ s : Nat, s < t1 → M1.isHalt (run M1 s (startCfg M1 args)).state = false)
    (hhalt : M1.isHalt (run M1 t1 (startCfg M1 args)).state = true)
    (hclean : CleanCfg (run M1 t1 (startCfg M1 args)))
    (h2halt : M2.isHalt (run M2 t2 (startCfg M2 args)).state = true) :
    (seqM M1 M2).isHalt
      (run (seqM M1 M2) (t1 + 1 + t2) (startCfg (seqM M1 M2) args)).state = true := by
  rw [seqM_run_final M1 M2 args t1 t2 hfirst hhalt hclean, seqM_isHalt_def, seqIsHalt_inr]
  exact h2halt

/-- The verdict of the composed run is the conjunction of the two verdicts. -/
theorem seqM_run_accept (M1 M2 : Machine k) (args : Fin k → BinStr) (t1 t2 : Nat)
    (hfirst : ∀ s : Nat, s < t1 → M1.isHalt (run M1 s (startCfg M1 args)).state = false)
    (hhalt : M1.isHalt (run M1 t1 (startCfg M1 args)).state = true)
    (hclean : CleanCfg (run M1 t1 (startCfg M1 args))) :
    (seqM M1 M2).accept
      (run (seqM M1 M2) (t1 + 1 + t2) (startCfg (seqM M1 M2) args)).state
      = (M1.accept (run M1 t1 (startCfg M1 args)).state
          && M2.accept (run M2 t2 (startCfg M2 args)).state) := by
  rw [seqM_run_final M1 M2 args t1 t2 hfirst hhalt hclean, seqM_accept_def, seqAccept_inr]

/-- The composed run halts for the first time at the horizon. -/
theorem seqM_run_first (M1 M2 : Machine k) (args : Fin k → BinStr) (t1 t2 : Nat)
    (h1first : ∀ s : Nat, s < t1 → M1.isHalt (run M1 s (startCfg M1 args)).state = false)
    (h1halt : M1.isHalt (run M1 t1 (startCfg M1 args)).state = true)
    (h1clean : CleanCfg (run M1 t1 (startCfg M1 args)))
    (h2first : ∀ s : Nat, s < t2 → M2.isHalt (run M2 s (startCfg M2 args)).state = false) :
    ∀ s : Nat, s < t1 + 1 + t2 →
      (seqM M1 M2).isHalt (run (seqM M1 M2) s (startCfg (seqM M1 M2) args)).state = false := by
  intro s hs
  by_cases hle : s ≤ t1
  · have hsim := sim1_run M1 M2 args t1 h1first s hle
    rw [hsim.1, seqM_isHalt_def, seqIsHalt_inl]
  · have hge : t1 + 1 ≤ s := by omega
    obtain ⟨r, hr⟩ : ∃ r, s = t1 + 1 + r := ⟨s - (t1 + 1), by omega⟩
    have hrlt : r < t2 := by omega
    rw [hr, run_add]
    have hbase := seqM_base2 M1 M2 args t1 h1first h1halt h1clean
    have hsim := sim2_run M1 M2 (M1.accept (run M1 t1 (startCfg M1 args)).state) args
      (run (seqM M1 M2) (t1 + 1) (startCfg (seqM M1 M2) args)) hbase r
    rw [hsim.1, seqM_isHalt_def, seqIsHalt_inr]
    exact h2first r hrlt

/-- The composed run ends in a clean configuration when both do. -/
theorem seqM_run_clean (M1 M2 : Machine k) (args : Fin k → BinStr) (t1 t2 : Nat)
    (hfirst : ∀ s : Nat, s < t1 → M1.isHalt (run M1 s (startCfg M1 args)).state = false)
    (hhalt : M1.isHalt (run M1 t1 (startCfg M1 args)).state = true)
    (h1clean : CleanCfg (run M1 t1 (startCfg M1 args)))
    (h2clean : CleanCfg (run M2 t2 (startCfg M2 args))) :
    CleanCfg (run (seqM M1 M2) (t1 + 1 + t2) (startCfg (seqM M1 M2) args)) := by
  have hbase := seqM_base2 M1 M2 args t1 hfirst hhalt h1clean
  have hsim := sim2_run M1 M2 (M1.accept (run M1 t1 (startCfg M1 args)).state) args
    (run (seqM M1 M2) (t1 + 1) (startCfg (seqM M1 M2) args)) hbase t2
  rw [show t1 + 1 + t2 = (t1 + 1) + t2 from rfl, run_add]
  obtain ⟨_hst, hwk, hinp⟩ := hsim
  refine ⟨?_, ?_⟩
  · rw [hwk]; exact h2clean.1
  · intro i
    rw [hinp]
    exact h2clean.2 i

/-! ### Closure of `CleanRun` under sequencing -/

/-- **Composition of clean runs.**  Running a clean `M1`, then the clean `M2`,
computes `f && g` within the sum of the two time bounds, and the composed
machine is again a clean run. -/
theorem CleanRun.comp {M1 M2 : Machine k} {len : (Fin k → BinStr) → Nat}
    {f g : (Fin k → BinStr) → Bool} (h1 : CleanRun M1 len f) (h2 : CleanRun M2 len g) :
    CleanRun (seqM M1 M2) len (fun args => f args && g args) := by
  obtain ⟨deg1, c1, hAbs1, hb1⟩ := h1
  obtain ⟨deg2, c2, hAbs2, hb2⟩ := h2
  refine ⟨max deg1 deg2, c1 + c2 + 1, seqM_absorbing M1 M2 hAbs1 hAbs2, ?_⟩
  intro args
  obtain ⟨t1, ht1, hhalt1, hacc1, hfirst1, hclean1⟩ := hb1 args
  obtain ⟨t2, ht2, hhalt2, hacc2, hfirst2, hclean2⟩ := hb2 args
  refine ⟨t1 + 1 + t2, ?_, ?_, ?_, ?_, ?_⟩
  · -- the time bound: the sum of the two, absorbed into one monomial
    let L := (len args + 1) ^ max deg1 deg2
    have hLpos : 0 < len args + 1 := Nat.zero_lt_succ _
    have hp1 : (len args + 1) ^ deg1 ≤ L :=
      Nat.pow_le_pow_right hLpos (Nat.le_max_left _ _)
    have hp2 : (len args + 1) ^ deg2 ≤ L :=
      Nat.pow_le_pow_right hLpos (Nat.le_max_right _ _)
    have h1' : t1 ≤ c1 * L := Nat.le_trans ht1 (Nat.mul_le_mul_left c1 hp1)
    have h2' : t2 ≤ c2 * L := Nat.le_trans ht2 (Nat.mul_le_mul_left c2 hp2)
    have hone : 1 ≤ L := Nat.one_le_pow _ _ hLpos
    have hsum : (t1 + 1) + t2 ≤ (c1 * L + 1) + c2 * L :=
      Nat.add_le_add (Nat.add_le_add h1' (Nat.le_refl 1)) h2'
    have hineq : (c1 * L + 1) + c2 * L ≤ (c1 * L + L) + c2 * L :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hone) (Nat.le_refl _)
    have heq : (c1 * L + L) + c2 * L = (c1 + c2 + 1) * L := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.le_trans hsum (Nat.le_trans hineq (Nat.le_of_eq heq))
  · -- halts
    exact seqM_run_halt M1 M2 args t1 t2 hfirst1 hhalt1 hclean1 hhalt2
  · -- accepts with `f && g`
    rw [seqM_run_accept M1 M2 args t1 t2 hfirst1 hhalt1 hclean1, hacc1, hacc2]
  · -- first halts at the horizon
    exact seqM_run_first M1 M2 args t1 t2 hfirst1 hhalt1 hclean1 hfirst2
  · -- ends clean
    exact seqM_run_clean M1 M2 args t1 t2 hfirst1 hhalt1 hclean1 hclean2

/-- The polynomial-time consequence of clean-run composition. -/
theorem CleanRun.comp_polyTimeK {M1 M2 : Machine k} {len : (Fin k → BinStr) → Nat}
    {f g : (Fin k → BinStr) → Bool} (h1 : CleanRun M1 len f) (h2 : CleanRun M2 len g) :
    PolyTimeK len (fun args => f args && g args) :=
  (CleanRun.comp h1 h2).toPolyTimeK

/-! ### Axiom footprints -/

#print axioms run_add
#print axioms CleanRun.toPolyTimeK
#print axioms CleanRun.mono
#print axioms CleanRun.lift12
#print axioms acceptNowM_cleanRun
#print axioms seqM_absorbing
#print axioms CleanRun.comp
#print axioms CleanRun.comp_polyTimeK

end PVNP
