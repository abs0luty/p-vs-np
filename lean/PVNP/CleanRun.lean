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
* every work-tape cell is `false` (the zipper shape is irrelevant), and
* every input head is back at position `0`.

The predicate folds the "reset" into the hypothesis on `M`: a clean-run machine
is responsible for leaving a clean-start configuration behind.  Consequently
the sequencer below needs *no* clearing gadget — every work-tape cell is already
`false` at the handoff — only a one-step state handoff.  This is the honest reading of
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
* `Tape.AllFalse` / `Tape.Agree` — semantic blankness and equality of tapes up
  to the zipper representation.
* `run_agree` — a machine cannot distinguish two `Tape.Agree` work tapes, so the
  run from an all-false tape matches the run from `Tape.blank`.
* `CleanCfg.of_blank` — exact `Tape.blank` cleanliness is a special case of the
  semantic notion (`CleanCfg.startCfg` is consequently still available).
* `CleanRun` — the predicate.
* `CleanRun.toPolyTimeK` — a clean run is in particular polynomial time.
* `moveCleanM_cleanRun` — a concrete clean run whose work head moves; the old
  exact-blank condition could never have such a witness.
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

/-! ### Semantic blankness of the work tape

`Tape` is a zipper: `moveR` conses the old cell onto `left` and drops the head of
`right`, and `moveL` is dual.  Hence `left.length + right.length` never
decreases (it grows when the head moves off an end), so `Tape.blank` — the
zipper with both lists empty — is **unreachable once the work head has moved**.
Requiring `c.work = Tape.blank` would therefore exclude every machine that
touches its work tape.

The right notion is semantic: a work tape is blank when every cell is `false`,
whatever the zipper shape.  Two such tapes are also indistinguishable to a
machine when compared up to the zipper representation (`Tape.Agree`: same cell
and the same value at every offset on either side).  `Tape.agree_stepTape`
shows this relation is preserved by any step, and `run_agree` lifts it to whole
runs: a machine's state and input tapes are the same from any two `Agree` work
tapes. -/

namespace Tape

/-- Value at offset `n` to the left of the head (`n = 0` is the adjacent cell),
`false` past the stored prefix. -/
def relLeft (t : Tape) (n : Nat) : Bool := (t.left[n]?).getD false

/-- Value at offset `n` to the right of the head, `false` past the stored
suffix. -/
def relRight (t : Tape) (n : Nat) : Bool := (t.right[n]?).getD false

/-- **A blank work tape**: every stored cell is `false`.  (Cells past the stored
lists read `false` by definition, so this really is "all cells false".) -/
def AllFalse (t : Tape) : Prop :=
  t.cell = false ∧ (∀ b ∈ t.left, b = false) ∧ (∀ b ∈ t.right, b = false)

/-- Two work tapes are **equivalent** when they agree on the head cell and at
every offset on both sides — the same tape in different zipper shapes. -/
def Agree (t1 t2 : Tape) : Prop :=
  t1.cell = t2.cell ∧
    (∀ n, relLeft t1 n = relLeft t2 n) ∧
    (∀ n, relRight t1 n = relRight t2 n)

/-- The work-tape half of `stepCfg`: write `b`, then move in direction `d`. -/
def stepTape (t : Tape) (b : Bool) (d : Dir) : Tape := Tape.move (Tape.write t b) d

theorem allFalse_blank : AllFalse blank :=
  ⟨rfl, fun b hb => absurd hb List.not_mem_nil, fun b hb => absurd hb List.not_mem_nil⟩

/-- Exact blankness implies semantic blankness. -/
theorem allFalse_of_eq_blank {t : Tape} (h : t = blank) : AllFalse t := by
  rw [h]; exact allFalse_blank

theorem headD_false {l : List Bool} (h : ∀ b ∈ l, b = false) : l.headD false = false := by
  cases l with
  | nil => rfl
  | cons a as => exact h a List.mem_cons_self

theorem headD_eq_relLeft (t : Tape) : t.left.headD false = relLeft t 0 := by
  unfold relLeft
  cases t.left <;> rfl
theorem headD_eq_relRight (t : Tape) : t.right.headD false = relRight t 0 := by
  unfold relRight
  cases t.right <;> rfl

theorem allFalse_relLeft (t : Tape) (h : AllFalse t) (n : Nat) : relLeft t n = false := by
  unfold relLeft
  cases hg : t.left[n]? with
  | none => rfl
  | some b => exact h.2.1 b (List.mem_of_getElem? hg)

theorem allFalse_relRight (t : Tape) (h : AllFalse t) (n : Nat) : relRight t n = false := by
  unfold relRight
  cases hg : t.right[n]? with
  | none => rfl
  | some b => exact h.2.2 b (List.mem_of_getElem? hg)

/-- Writing `false` preserves blankness. -/
theorem allFalse_write (t : Tape) (h : AllFalse t) : AllFalse (t.write false) := by
  obtain ⟨_, hl, hr⟩ := h
  exact ⟨rfl, hl, hr⟩

/-- Moving the work head preserves blankness (moves only shift stored `false`s,
and the cell behind an end is `false`). -/
theorem allFalse_move (t : Tape) (h : AllFalse t) (d : Dir) : AllFalse (t.move d) := by
  obtain ⟨hc, hl, hr⟩ := h
  cases d
  · refine ⟨?_, ?_, ?_⟩
    · show t.left.headD false = false
      exact headD_false hl
    · intro b hb
      exact hl b (List.mem_of_mem_tail hb)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hc
      · exact hr b hb
  · refine ⟨?_, ?_, ?_⟩
    · show t.right.headD false = false
      exact headD_false hr
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hc
      · exact hl b hb
    · intro b hb
      exact hr b (List.mem_of_mem_tail hb)
  · exact ⟨hc, hl, hr⟩

/-- An all-false tape is `Agree` with `Tape.blank`. -/
theorem agree_blank_of_allFalse (t : Tape) (h : AllFalse t) : Agree t blank := by
  refine ⟨h.1, ?_, ?_⟩
  · intro n
    rw [allFalse_relLeft t h n]
    rfl
  · intro n
    rw [allFalse_relRight t h n]
    rfl

theorem agree_refl (t : Tape) : Agree t t := ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem agree_symm {t1 t2 : Tape} (h : Agree t1 t2) : Agree t2 t1 :=
  ⟨h.1.symm, fun n => (h.2.1 n).symm, fun n => (h.2.2 n).symm⟩

/-- If one tape of an `Agree` pair is blank, so is the other. -/
theorem agree_allFalse_left {t1 t2 : Tape} (h : Agree t1 t2) (h2 : AllFalse t2) :
    AllFalse t1 := by
  obtain ⟨hc12, hl, hr⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hc12]; exact h2.1
  · intro b hb
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
    have hthis : relLeft t1 i = b := by unfold relLeft; rw [hi]; rfl
    rw [← hthis, hl i]
    exact allFalse_relLeft t2 h2 i
  · intro b hb
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
    have hthis : relRight t1 i = b := by unfold relRight; rw [hi]; rfl
    rw [← hthis, hr i]
    exact allFalse_relRight t2 h2 i

/-- **One step preserves tape equivalence.** -/
theorem agree_stepTape {t1 t2 : Tape} (h : Agree t1 t2) (b : Bool) (d : Dir) :
    Agree (stepTape t1 b d) (stepTape t2 b d) := by
  obtain ⟨hc, hl, hr⟩ := h
  have hcw : (Tape.write t1 b).cell = (Tape.write t2 b).cell := rfl
  have hlw : ∀ n, relLeft (Tape.write t1 b) n = relLeft (Tape.write t2 b) n := hl
  have hrw : ∀ n, relRight (Tape.write t1 b) n = relRight (Tape.write t2 b) n := hr
  cases d
  · show Agree (Tape.moveL (Tape.write t1 b)) (Tape.moveL (Tape.write t2 b))
    refine ⟨?_, ?_, ?_⟩
    · show (Tape.write t1 b).left.headD false = (Tape.write t2 b).left.headD false
      rw [headD_eq_relLeft, headD_eq_relLeft]
      exact hlw 0
    · intro n
      simpa only [Tape.moveL, relLeft, List.getElem?_tail] using hlw (n + 1)
    · intro n
      cases n with
      | zero =>
          show (Tape.write t1 b).cell = (Tape.write t2 b).cell
          exact hcw
      | succ k => simpa only [Tape.moveL, relRight, List.getElem?_cons_succ] using hrw k
  · show Agree (Tape.moveR (Tape.write t1 b)) (Tape.moveR (Tape.write t2 b))
    refine ⟨?_, ?_, ?_⟩
    · show (Tape.write t1 b).right.headD false = (Tape.write t2 b).right.headD false
      rw [headD_eq_relRight, headD_eq_relRight]
      exact hrw 0
    · intro n
      cases n with
      | zero =>
          show (Tape.write t1 b).cell = (Tape.write t2 b).cell
          exact hcw
      | succ k => simpa only [Tape.moveR, relLeft, List.getElem?_cons_succ] using hlw k
    · intro n
      simpa only [Tape.moveR, relRight, List.getElem?_tail] using hrw (n + 1)
  · exact ⟨hcw, hlw, hrw⟩

end Tape

/-- **One step cannot distinguish `Agree` work tapes.** -/
theorem stepCfg_agree {k : Nat} (M : Machine k) (c1 c2 : Config k M)
    (hstate : c1.state = c2.state) (hinputs : c1.inputs = c2.inputs)
    (hwork : Tape.Agree c1.work c2.work) :
    (stepCfg M c1).state = (stepCfg M c2).state ∧
    (stepCfg M c1).inputs = (stepCfg M c2).inputs ∧
    Tape.Agree (stepCfg M c1).work (stepCfg M c2).work := by
  have hσ : (fun i : Fin k => InTape.read (c1.inputs i))
      = (fun i : Fin k => InTape.read (c2.inputs i)) := by rw [hinputs]
  have hcell : c1.work.cell = c2.work.cell := hwork.1
  have hstep : M.step c1.state (fun i : Fin k => InTape.read (c1.inputs i)) c1.work.cell
      = M.step c2.state (fun i : Fin k => InTape.read (c2.inputs i)) c2.work.cell := by
    rw [hstate, hσ, hcell]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepCfg]; rw [hstep]
  · simp only [stepCfg]; rw [hstep, hinputs]
  · simp only [stepCfg]; rw [hstep]
    exact Tape.agree_stepTape hwork _ _

/-- **A machine cannot distinguish `Agree` work tapes.**  Runs from two
configurations with the same input tapes and `Agree` work tapes have the same
state and the same input tapes at every time. -/
theorem run_agree {k : Nat} (M : Machine k) (t : Nat) :
    ∀ c1 c2 : Config k M, c1.state = c2.state → c1.inputs = c2.inputs →
      Tape.Agree c1.work c2.work →
      (run M t c1).state = (run M t c2).state ∧
      (run M t c1).inputs = (run M t c2).inputs ∧
      Tape.Agree (run M t c1).work (run M t c2).work := by
  induction t with
  | zero => intro c1 c2 hst hi hw; exact ⟨hst, hi, hw⟩
  | succ n ih =>
      intro c1 c2 hst hi hw
      obtain ⟨hst', hinp, hwk⟩ := ih c1 c2 hst hi hw
      exact stepCfg_agree M _ _ hst' hinp hwk

/-- **The blank start can be replaced by any all-false work tape.**  A run from
an all-false tape has the same state — hence the same halting and acceptance
bits — as the run from `Tape.blank`. -/
theorem run_agree_blank_of_allFalse {k : Nat} (M : Machine k) (t : Nat)
    (args : Fin k → BinStr) (w : Tape) (hw : Tape.AllFalse w) :
    (run M t { startCfg M args with work := w }).state
      = (run M t (startCfg M args)).state := by
  have h := run_agree M t { startCfg M args with work := w } (startCfg M args)
    rfl rfl (Tape.agree_blank_of_allFalse w hw)
  exact h.1

/-! ### Clean configurations and clean runs -/

/-- A configuration is **clean** when every work-tape cell is `false` and every
input head sits at `0`.  This is the semantic version of "starts like
`startCfg`"; see the section above for why exact equality with `Tape.blank` is
unattainable. -/
def CleanCfg {k : Nat} {M : Machine k} (c : Config k M) : Prop :=
  Tape.AllFalse c.work ∧ ∀ i : Fin k, (c.inputs i).pos = 0

/-- Exact blankness is a special case of (semantic) cleanliness. -/
theorem CleanCfg.of_blank {k : Nat} {M : Machine k} (c : Config k M)
    (hw : c.work = Tape.blank) (hpos : ∀ i : Fin k, (c.inputs i).pos = 0) :
    CleanCfg c := by
  refine ⟨?_, hpos⟩
  rw [hw]
  exact Tape.allFalse_blank

/-- The initial configuration is clean. -/
theorem CleanCfg.startCfg {k : Nat} (M : Machine k) (args : Fin k → BinStr) :
    CleanCfg (startCfg M args) :=
  ⟨Tape.allFalse_blank, fun _ => rfl⟩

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
    obtain ⟨haf, hpos⟩ := hclean
    have hL := LAgree.run M args t
    obtain ⟨_hst, hLw, hLi⟩ := hL
    refine ⟨?_, ?_⟩
    · show Tape.AllFalse (run (PVNP.lift12 M) t (startCfg (PVNP.lift12 M) args)).work
      rw [hLw]
      exact haf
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

/-! ### Non-vacuity: moved work heads and semantic blankness

The old exact-blank condition is unreachable after a work-head move; the
semantic one is not.  `moved_blank_ne_blank` records the former obstruction and
`moveCleanM` is a concrete clean-run machine whose work head moves, so it could
never have been a witness for the old predicate.
-/

/-- Moving the work head off the end of `Tape.blank` produces a non-blank
zipper, even though every cell is still `false`. -/
theorem moved_blank_ne_blank :
    Tape.move (Tape.write Tape.blank false) Dir.R ≠ Tape.blank := by
  intro h
  have hleft := congrArg (fun t : Tape => t.left.length) h
  simp only [Tape.move, Tape.moveR, Tape.write, Tape.blank, List.length_cons,
    List.length_nil] at hleft
  omega

/-- The same moved tape is semantically blank. -/
theorem moved_blank_allFalse :
    Tape.AllFalse (Tape.move (Tape.write Tape.blank false) Dir.R) :=
  Tape.allFalse_move _ (Tape.allFalse_write _ Tape.allFalse_blank) Dir.R

/-- A two-state machine whose work head moves once to the right (writing
`false`) and then halts accepting.  The final work tape is
`{ left := [false], cell := false, right := [] }`, not `Tape.blank`, but blank
in the semantic sense.  Its input head never moves. -/
def moveCleanM : Machine 1 where
  Q      := 2
  start  := 0
  isHalt q := decide (q = (1 : Fin 2))
  accept _ := true
  step q _ _ :=
    if q = (0 : Fin 2) then ((1 : Fin 2), false, Dir.R, fun _ => Dir.N)
    else (q, false, Dir.N, fun _ => Dir.N)

theorem moveCleanM_absorbing : Absorbing moveCleanM := by
  intro q σ w hq
  have hq1 : q = (1 : Fin 2) := by
    have h := hq
    simp [moveCleanM] at h
    exact h
  rw [hq1]
  show (moveCleanM.step (1 : Fin 2) σ w).1 = (1 : Fin 2)
  unfold moveCleanM
  simp

/-- The first (and only) step: state `1`, work tape `{ left := [false], … }`,
input head still at `0`. -/
theorem moveCleanM_run1 (args : Fin 1 → BinStr) :
    (run moveCleanM 1 (startCfg moveCleanM args)).state = (1 : Fin 2) ∧
    (run moveCleanM 1 (startCfg moveCleanM args)).work
      = ({ left := [false], cell := false, right := [] } : Tape) ∧
    (run moveCleanM 1 (startCfg moveCleanM args)).inputs
      = (fun i : Fin 1 => ⟨args i, 0⟩) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [run, stepCfg, moveCleanM, startCfg, Tape.blank, Tape.write,
      Tape.move, Tape.moveR, InTape.move] <;>
    simp

/-- `moveCleanM` is a clean run, with horizon `1`.  This is a machine that moves
its work head, so it is a witness that the semantic definition is not vacuous. -/
theorem moveCleanM_cleanRun (len : (Fin 1 → BinStr) → Nat) :
    CleanRun moveCleanM (fun _ => 0) (fun _ => true) := by
  refine ⟨0, 1, moveCleanM_absorbing, ?_⟩
  intro args
  obtain ⟨hst, hwk, hinp⟩ := moveCleanM_run1 args
  refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [hst]; rfl
  · rw [hst]; rfl
  · intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    show moveCleanM.isHalt (startCfg moveCleanM args).state = false
    show moveCleanM.isHalt (0 : Fin 2) = false
    decide
  · refine ⟨?_, ?_⟩
    · rw [hwk]
      refine ⟨rfl, ?_, ?_⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        exact hb
      · intro b hb
        exact absurd hb List.not_mem_nil
    · intro i
      rw [hinp]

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
  c.state = seqInr M1 M2 b c2.state ∧ Tape.Agree c.work c2.work ∧ c.inputs = c2.inputs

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

/-- At an `M1` halting state with a blank (all-false) work tape, the sequencer
hands off to the block selected by `M1`'s verdict, keeps the work tape blank and
does not move any input head. -/
theorem sim1_handoff (M1 M2 : Machine k) (c1 : Config k M1) (c : Config k (seqM M1 M2))
    (h : Sim1 M1 M2 c1 c) (hh : M1.isHalt c1.state = true)
    (hclean : Tape.AllFalse c.work) :
    (stepCfg (seqM M1 M2) c).state = seqInr M1 M2 (M1.accept c1.state) M2.start ∧
    Tape.AllFalse (stepCfg (seqM M1 M2) c).work ∧
    (stepCfg (seqM M1 M2) c).inputs = c.inputs := by
  obtain ⟨hs, hw, hi⟩ := h
  have hσ : (fun i : Fin k => InTape.read (c.inputs i))
      = (fun i : Fin k => InTape.read (c1.inputs i)) := by rw [hi]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_handoff M1 M2 c1.state (fun i => InTape.read (c1.inputs i)) c.work.cell hh]
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_handoff M1 M2 c1.state (fun i => InTape.read (c1.inputs i)) c.work.cell hh]
    exact Tape.allFalse_move (Tape.write c.work false) (Tape.allFalse_write c.work hclean) Dir.N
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
  have hcell : c.work.cell = c2.work.cell := hw.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_inr M1 M2 b c2.state (fun i => InTape.read (c2.inputs i)) c.work.cell, hcell]
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_inr M1 M2 b c2.state (fun i => InTape.read (c2.inputs i)) c.work.cell, hcell]
    exact Tape.agree_stepTape hw _ _
  · simp only [stepCfg]
    rw [seqM_step_apply, hs, hσ,
      seqStep_inr M1 M2 b c2.state (fun i => InTape.read (c2.inputs i)) c.work.cell, hcell, hi]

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
  have hcleanSeq : Tape.AllFalse (run (seqM M1 M2) t1 (startCfg (seqM M1 M2) args)).work := by
    rw [hsim.2.1]
    exact hclean.1
  have hhand := sim1_handoff M1 M2 _ _ hsim hhalt hcleanSeq
  refine ⟨?_, ?_, ?_⟩
  · show (run (seqM M1 M2) (t1 + 1) (startCfg (seqM M1 M2) args)).state
      = seqInr M1 M2 (M1.accept (run M1 t1 (startCfg M1 args)).state) M2.start
    show (stepCfg (seqM M1 M2)
      (run (seqM M1 M2) t1 (startCfg (seqM M1 M2) args))).state = _
    exact hhand.1
  · show Tape.Agree (run (seqM M1 M2) (t1 + 1) (startCfg (seqM M1 M2) args)).work
      Tape.blank
    show Tape.Agree (stepCfg (seqM M1 M2)
      (run (seqM M1 M2) t1 (startCfg (seqM M1 M2) args))).work Tape.blank
    exact Tape.agree_blank_of_allFalse _ hhand.2.1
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
  · exact Tape.agree_allFalse_left hwk h2clean.1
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
#print axioms Tape.agree_stepTape
#print axioms stepCfg_agree
#print axioms run_agree
#print axioms run_agree_blank_of_allFalse
#print axioms moved_blank_ne_blank
#print axioms moveCleanM_cleanRun
#print axioms CleanRun.comp
#print axioms CleanRun.comp_polyTimeK

end PVNP
