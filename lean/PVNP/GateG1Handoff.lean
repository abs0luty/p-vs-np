/-
The tape handoff from the unary-header phase to the parse phase.

`PVNP/GateG1Machine.lean` ends the header phase with the work tape

    work = ⟨List.replicate L true, false, []⟩,   L = (takeUnary w).1,

i.e. `L` `true` cells strictly *left* of the work head.  The parse phase
(`PVNP/GateG1Parse.lean`) starts from `restWork L []`, the canonical shape

    work ≈ ⟨[], true, true^(2L-1)⟩   (a depth budget of `2*L` cells).

This file builds the missing piece, `g1HoM`, a `Machine 2` that turns the
header's end tape into (a tape `Agree`-equivalent to) `restWork L []`, leaving
both input tape heads untouched, and proves an exact run lemma.

Algorithm
---------
The one-tape machine has to (i) find the left end of the emitted `true` run —
which it can, because moving left at the leftmost cell exposes the blank `false`
beyond it — and (ii) *double* the unary count `L` into `2*L`.  It does both with
a bouncing loop:

* a **prelude** walks left to the left end and back, so that the `false` blank
  just left of the run becomes part of the work tape (this makes the loop
  invariant uniform: the left part is always `replicate a true ++ Lf` with `Lf`
  all-`false`);
* each **round** (with `a` source `true`s left and `b` budget `true`s written)
  erases the leftmost source `true` and appends two `true`s at the right end of
  the budget, returning the head to the middle `false`; so `(a, b) ↦ (a-1, b+2)`;
* a **finalize** step moves one cell right, onto the first budget `true`.

After `L` rounds the tape has `2*L` budget `true`s and no source `true`s, and the
finalize step makes it `Agree` to `restWork L []`.

The run lemma `g1HoM_run` states the exact step count `3*L^2 + 15*L + 7`.

No `sorry`, no `axiom`, no `native_decide`.
-/
import PVNP.GateG1Parse
import PVNP.GateMachine

namespace PVNP

open Tseitin

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

/-! ## Control states of the handoff phase -/

abbrev hp0  : Fin 19 := 15 -- prelude: step left off the middle `false`
abbrev hp1  : Fin 19 := 16 -- prelude: scan left to the left end of the source run
abbrev hp2  : Fin 19 := 17 -- prelude: step right onto the leftmost source `true`
abbrev hp3  : Fin 19 := 18 -- prelude: scan right back to the middle `false`
abbrev hckL : Fin 19 := 0  -- at the middle `false`, start of a round
abbrev hckR : Fin 19 := 1  -- one cell left of the middle, decide "sources left?"
abbrev hrd  : Fin 19 := 2  -- back at the middle, step right into the budget
abbrev hgoR : Fin 19 := 3  -- scan right over the budget `true`s
abbrev hsec : Fin 19 := 4  -- write the second new budget `true`
abbrev hrt1 : Fin 19 := 5  -- step left onto the budget
abbrev hrt  : Fin 19 := 6  -- scan left back to the middle `false`
abbrev her1 : Fin 19 := 7  -- step left into the source run
abbrev hers : Fin 19 := 8  -- scan left to the left end of the source run
abbrev her2 : Fin 19 := 9  -- step right onto the leftmost source `true`
abbrev hew  : Fin 19 := 10 -- erase the leftmost source `true`
abbrev hrr1 : Fin 19 := 11 -- step right off the erased cell
abbrev hrr  : Fin 19 := 12 -- scan right back to the middle `false`
abbrev hfin : Fin 19 := 13 -- finalize: step right onto the first budget `true`
abbrev hdon : Fin 19 := 14 -- halting state

/-- State/write/move part of the handoff transition (input tapes never move). -/
def hoTri (q : Fin 19) (w : Bool) : Fin 19 × Bool × Dir :=
  match q.val with
  | 0  => (hckR, false, Dir.L)
  | 1  => if w then (hrd, w, Dir.R) else (hfin, w, Dir.R)
  | 2  => (hgoR, false, Dir.R)
  | 3  => if w then (hgoR, w, Dir.R) else (hsec, true, Dir.R)
  | 4  => (hrt1, true, Dir.R)
  | 5  => (hrt, false, Dir.L)
  | 6  => if w then (hrt, w, Dir.L) else (her1, w, Dir.N)
  | 7  => (hers, false, Dir.L)
  | 8  => if w then (hers, w, Dir.L) else (her2, w, Dir.N)
  | 9  => (hew, false, Dir.R)
  | 10 => (hrr1, false, Dir.N)
  | 11 => (hrr, false, Dir.R)
  | 12 => if w then (hrr, w, Dir.R) else (hckL, w, Dir.N)
  | 13 => (hdon, false, Dir.R)
  | 15 => (hp1, false, Dir.L)
  | 16 => if w then (hp1, w, Dir.L) else (hp2, w, Dir.N)
  | 17 => (hp3, false, Dir.R)
  | 18 => if w then (hp3, w, Dir.R) else (hckL, w, Dir.N)
  | _  => (hdon, false, Dir.N)

/-- Transition of the handoff machine.  Input tapes are never moved. -/
def hoStep (q : Fin 19) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 19 × Bool × Dir × (Fin 2 → Dir) :=
  let t := hoTri q w
  (t.1, t.2.1, t.2.2, fun _ => Dir.N)

/-- The handoff phase machine. -/
abbrev g1HoM : Machine 2 where
  Q      := 19
  start  := hp0
  isHalt q := decide (q.val = 14)
  accept q := decide (q.val = 14)
  step q σ w := hoStep q σ w

theorem g1HoM_absorbing : Absorbing g1HoM := by
  intro q σ w hq
  have hq' : q.val = 14 := by
    have := hq; simp only [decide_eq_true_eq] at this; exact this
  have hq14 : q = hdon := Fin.ext (by rw [hq']; rfl)
  rw [hq14]
  show (hoStep hdon σ w).1 = hdon
  rfl

/-! ## `List` predicates and small helpers -/

/-- A list is all-`false` (blanks). -/
def hoAllF (l : List Bool) : Prop := ∀ x ∈ l, x = false

theorem hoAllF_nil : hoAllF [] := by intro x hx; simp at hx

theorem hoAllF_cons_false {l : List Bool} (h : hoAllF l) : hoAllF (false :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · rfl
  · exact h x hx

theorem hoAllF_tail {l : List Bool} (h : hoAllF l) : hoAllF l.tail := by
  intro x hx
  exact h x (List.mem_of_mem_tail hx)

theorem hoAllF_headD {l : List Bool} (h : hoAllF l) : l.headD false = false := by
  cases l with
  | nil => rfl
  | cons a as => exact h a List.mem_cons_self

theorem hoAllF_replicate : ∀ n : Nat, hoAllF (List.replicate n false)
  | 0 => hoAllF_nil
  | n + 1 => by
      rw [List.replicate_succ]
      exact hoAllF_cons_false (hoAllF_replicate n)

theorem hoAllF_append {a b : List Bool} (ha : hoAllF a) (hb : hoAllF b) :
    hoAllF (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

/-- Any `false`-tail is all-`false`. -/
theorem hoAllF_replicate_append {n : Nat} {l : List Bool} (h : hoAllF l) :
    hoAllF (List.replicate n false ++ l) :=
  hoAllF_append (hoAllF_replicate n) h

/-! ## A generic step-unfolding for the handoff machine -/

theorem ho_stepCfg (c : Config 2 g1HoM) (q' : Fin 19) (b : Bool) (d : Dir)
    (hs : g1HoM.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell
            = (q', b, d, fun _ => Dir.N)) :
    stepCfg g1HoM c
      = { state := q', inputs := c.inputs, work := Tape.move (Tape.write c.work b) d } := by
  unfold stepCfg
  rw [hs]
  refine Config.ext rfl ?_ rfl
  funext i
  exact InTape.move_Nt (c.inputs i)

/-! ## Step-level transition facts -/

theorem ho_ckL_t (c : Config 2 g1HoM) (hs : c.state = hckL) :
    stepCfg g1HoM c
      = { state := hckR, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.L } := by
  apply ho_stepCfg
  rw [hs]; rfl

theorem ho_ckR_t (c : Config 2 g1HoM) (hs : c.state = hckR) (h : c.work.cell = true) :
    stepCfg g1HoM c
      = { state := hrd, inputs := c.inputs,
          work := Tape.move (Tape.write c.work true) Dir.R } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_ckR_f (c : Config 2 g1HoM) (hs : c.state = hckR) (h : c.work.cell = false) :
    stepCfg g1HoM c
      = { state := hfin, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.R } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_rd_t (c : Config 2 g1HoM) (hs : c.state = hrd) :
    stepCfg g1HoM c
      = { state := hgoR, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.R } := by
  apply ho_stepCfg
  rw [hs]; rfl

theorem ho_goR_t (c : Config 2 g1HoM) (hs : c.state = hgoR) (h : c.work.cell = true) :
    stepCfg g1HoM c
      = { state := hgoR, inputs := c.inputs,
          work := Tape.move (Tape.write c.work true) Dir.R } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_goR_f (c : Config 2 g1HoM) (hs : c.state = hgoR) (h : c.work.cell = false) :
    stepCfg g1HoM c
      = { state := hsec, inputs := c.inputs,
          work := Tape.move (Tape.write c.work true) Dir.R } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_sec_t (c : Config 2 g1HoM) (hs : c.state = hsec) :
    stepCfg g1HoM c
      = { state := hrt1, inputs := c.inputs,
          work := Tape.move (Tape.write c.work true) Dir.R } := by
  apply ho_stepCfg
  rw [hs]; rfl

theorem ho_rt1_t (c : Config 2 g1HoM) (hs : c.state = hrt1) :
    stepCfg g1HoM c
      = { state := hrt, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.L } := by
  apply ho_stepCfg
  rw [hs]; rfl

theorem ho_rt_t (c : Config 2 g1HoM) (hs : c.state = hrt) (h : c.work.cell = true) :
    stepCfg g1HoM c
      = { state := hrt, inputs := c.inputs,
          work := Tape.move (Tape.write c.work true) Dir.L } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_rt_f (c : Config 2 g1HoM) (hs : c.state = hrt) (h : c.work.cell = false) :
    stepCfg g1HoM c
      = { state := her1, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.N } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_er1_t (c : Config 2 g1HoM) (hs : c.state = her1) :
    stepCfg g1HoM c
      = { state := hers, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.L } := by
  apply ho_stepCfg
  rw [hs]; rfl

theorem ho_ers_t (c : Config 2 g1HoM) (hs : c.state = hers) (h : c.work.cell = true) :
    stepCfg g1HoM c
      = { state := hers, inputs := c.inputs,
          work := Tape.move (Tape.write c.work true) Dir.L } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_ers_f (c : Config 2 g1HoM) (hs : c.state = hers) (h : c.work.cell = false) :
    stepCfg g1HoM c
      = { state := her2, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.N } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_er2_t (c : Config 2 g1HoM) (hs : c.state = her2) :
    stepCfg g1HoM c
      = { state := hew, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.R } := by
  apply ho_stepCfg
  rw [hs]; rfl

theorem ho_ew_t (c : Config 2 g1HoM) (hs : c.state = hew) :
    stepCfg g1HoM c
      = { state := hrr1, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.N } := by
  apply ho_stepCfg
  rw [hs]; rfl

theorem ho_rr1_t (c : Config 2 g1HoM) (hs : c.state = hrr1) :
    stepCfg g1HoM c
      = { state := hrr, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.R } := by
  apply ho_stepCfg
  rw [hs]; rfl

theorem ho_rr_t (c : Config 2 g1HoM) (hs : c.state = hrr) (h : c.work.cell = true) :
    stepCfg g1HoM c
      = { state := hrr, inputs := c.inputs,
          work := Tape.move (Tape.write c.work true) Dir.R } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_rr_f (c : Config 2 g1HoM) (hs : c.state = hrr) (h : c.work.cell = false) :
    stepCfg g1HoM c
      = { state := hckL, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.N } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_fin_t (c : Config 2 g1HoM) (hs : c.state = hfin) :
    stepCfg g1HoM c
      = { state := hdon, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.R } := by
  apply ho_stepCfg
  rw [hs]; rfl

/-! ## Prelude step facts -/

theorem ho_hp0_t (c : Config 2 g1HoM) (hs : c.state = hp0) :
    stepCfg g1HoM c
      = { state := hp1, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.L } := by
  apply ho_stepCfg
  rw [hs]; rfl

theorem ho_hp1_t (c : Config 2 g1HoM) (hs : c.state = hp1) (h : c.work.cell = true) :
    stepCfg g1HoM c
      = { state := hp1, inputs := c.inputs,
          work := Tape.move (Tape.write c.work true) Dir.L } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_hp1_f (c : Config 2 g1HoM) (hs : c.state = hp1) (h : c.work.cell = false) :
    stepCfg g1HoM c
      = { state := hp2, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.N } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_hp2_t (c : Config 2 g1HoM) (hs : c.state = hp2) :
    stepCfg g1HoM c
      = { state := hp3, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.R } := by
  apply ho_stepCfg
  rw [hs]; rfl

theorem ho_hp3_t (c : Config 2 g1HoM) (hs : c.state = hp3) (h : c.work.cell = true) :
    stepCfg g1HoM c
      = { state := hp3, inputs := c.inputs,
          work := Tape.move (Tape.write c.work true) Dir.R } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

theorem ho_hp3_f (c : Config 2 g1HoM) (hs : c.state = hp3) (h : c.work.cell = false) :
    stepCfg g1HoM c
      = { state := hckL, inputs := c.inputs,
          work := Tape.move (Tape.write c.work false) Dir.N } := by
  apply ho_stepCfg
  rw [hs, h]; rfl

/-! ## Input tapes are never moved -/

theorem ho_dirs (q : Fin 19) (σ : Fin 2 → Option Bool) (w : Bool) (i : Fin 2) :
    (hoStep q σ w).2.2.2 i = Dir.N := rfl

theorem ho_step_inputs (c : Config 2 g1HoM) :
    (stepCfg g1HoM c).inputs = c.inputs := by
  simp only [stepCfg, ho_dirs, InTape.move_Nt]

theorem ho_run_inputs (t : Nat) (c : Config 2 g1HoM) :
    (run g1HoM t c).inputs = c.inputs := by
  induction t with
  | zero => rfl
  | succ n ih =>
      show (stepCfg g1HoM (run g1HoM n c)).inputs = c.inputs
      rw [ho_step_inputs, ih]

/-! ## Left scan (move left while the cell is `true`) -/

/-- Shifting a scanned `true` past the accumulated `true`s. -/
theorem replicate_cons_shift (k : Nat) (R : List Bool) :
    List.replicate k true ++ (true :: R) = true :: (List.replicate k true ++ R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append]
      rw [ih]

/-- A general one-step `Config` equality helper. -/
theorem ho_run1_of_stepCfg (c c' : Config 2 g1HoM) (h : stepCfg g1HoM c = c') :
    run g1HoM 1 c = c' := h

/-- The left scan of `hp1`: from `k` `true`s immediately left of a head on `true`,
the machine walks to the left end and halts in `hp2` with the `k+1` scanned `true`s
piled on the right. -/
theorem ho_hp1_scan : ∀ (k : Nat) (R0 : List Bool) (c : Config 2 g1HoM),
    c.state = hp1 → c.work = ⟨List.replicate k true, true, R0⟩ →
    run g1HoM (k + 2) c
      = { state := hp2, inputs := c.inputs,
          work := ⟨[], false, List.replicate (k + 1) true ++ R0⟩ } := by
  intro k
  induction k with
  | zero =>
      intro R0 c hs hw
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hp1, inputs := c.inputs, work := ⟨[], false, true :: R0⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_hp1_t c hs hcell, Tape.move_write_L, hw]
        rfl
      have h2 : stepCfg g1HoM { state := hp1, inputs := c.inputs, work := ⟨[], false, true :: R0⟩ }
          = { state := hp2, inputs := c.inputs, work := ⟨[], false, true :: R0⟩ } := by
        rw [ho_hp1_f _ rfl rfl, Tape.move_N]
        rfl
      calc run g1HoM (0 + 2) c
          = run g1HoM 1 (run g1HoM 1 c) := run_add g1HoM 1 1 c
        _ = run g1HoM 1 { state := hp1, inputs := c.inputs, work := ⟨[], false, true :: R0⟩ } := by
              rw [h1]
        _ = _ := h2
  | succ k ih =>
      intro R0 c hs hw
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hp1, inputs := c.inputs,
              work := ⟨List.replicate k true, true, true :: R0⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_hp1_t c hs hcell, Tape.move_write_L, hw]
        refine Config.ext rfl rfl ?_
        simp only [replicate_true_tail, replicate_true_headD]
        rw [show k + 1 - 1 = k from by omega]
        simp
      have hIH := ih (true :: R0)
        { state := hp1, inputs := c.inputs, work := ⟨List.replicate k true, true, true :: R0⟩ }
        rfl rfl
      calc run g1HoM (k + 1 + 2) c
          = run g1HoM (1 + (k + 2)) c := by rw [show k + 1 + 2 = 1 + (k + 2) from by omega]
        _ = run g1HoM (k + 2) (run g1HoM 1 c) := run_add g1HoM 1 (k + 2) c
        _ = run g1HoM (k + 2)
              { state := hp1, inputs := c.inputs, work := ⟨List.replicate k true, true, true :: R0⟩ } := by
              rw [h1]
        _ = _ := by
              simpa [List.replicate_succ, List.append_assoc, List.cons_append,
                replicate_cons_shift] using hIH

/-! ## Right scan (move right while the cell is `true`) -/

/-- The right scan of `hp3`: walks back to the middle `false`. -/
theorem ho_hp3_scan : ∀ (k : Nat) (L0 R0 : List Bool) (c : Config 2 g1HoM),
    c.state = hp3 → c.work = ⟨L0, true, List.replicate k true ++ R0⟩ → hoAllF R0 →
    run g1HoM (k + 2) c
      = { state := hckL, inputs := c.inputs,
          work := ⟨List.replicate (k + 1) true ++ L0, false, R0.tail⟩ } := by
  intro k
  induction k with
  | zero =>
      intro L0 R0 c hs hw hR
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hp3, inputs := c.inputs, work := ⟨true :: L0, false, R0.tail⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_hp3_t c hs hcell, Tape.move_write_R, hw]
        simp only [List.replicate_zero, List.nil_append]
        rw [hoAllF_headD hR]
      have h2 : stepCfg g1HoM { state := hp3, inputs := c.inputs, work := ⟨true :: L0, false, R0.tail⟩ }
          = { state := hckL, inputs := c.inputs, work := ⟨true :: L0, false, R0.tail⟩ } := by
        rw [ho_hp3_f _ rfl rfl, Tape.move_N]
        rfl
      calc run g1HoM (0 + 2) c
          = run g1HoM 1 (run g1HoM 1 c) := run_add g1HoM 1 1 c
        _ = run g1HoM 1 { state := hp3, inputs := c.inputs, work := ⟨true :: L0, false, R0.tail⟩ } := by
              rw [h1]
        _ = _ := h2
  | succ k ih =>
      intro L0 R0 c hs hw hR
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hp3, inputs := c.inputs,
              work := ⟨true :: L0, true, List.replicate k true ++ R0⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_hp3_t c hs hcell, Tape.move_write_R, hw]
        simp [List.replicate_succ, List.cons_append]
      have hIH := ih (true :: L0) R0
        { state := hp3, inputs := c.inputs, work := ⟨true :: L0, true, List.replicate k true ++ R0⟩ }
        rfl rfl hR
      calc run g1HoM (k + 1 + 2) c
          = run g1HoM (1 + (k + 2)) c := by rw [show k + 1 + 2 = 1 + (k + 2) from by omega]
        _ = run g1HoM (k + 2) (run g1HoM 1 c) := run_add g1HoM 1 (k + 2) c
        _ = run g1HoM (k + 2)
              { state := hp3, inputs := c.inputs, work := ⟨true :: L0, true, List.replicate k true ++ R0⟩ } := by
              rw [h1]
        _ = _ := by
              simpa [List.replicate_succ, List.append_assoc, List.cons_append,
                replicate_cons_shift] using hIH

/-- The right scan of `hgoR`: skips the budget `true`s and writes the first new one. -/
theorem ho_goR_scan : ∀ (k : Nat) (L0 Rf : List Bool) (c : Config 2 g1HoM),
    c.state = hgoR → c.work = ⟨L0, true, List.replicate k true ++ Rf⟩ → hoAllF Rf →
    run g1HoM (k + 2) c
      = { state := hsec, inputs := c.inputs,
          work := ⟨List.replicate (k + 2) true ++ L0, false, Rf.tail.tail⟩ } := by
  intro k
  induction k with
  | zero =>
      intro L0 Rf c hs hw hR
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hgoR, inputs := c.inputs, work := ⟨true :: L0, false, Rf.tail⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_goR_t c hs hcell, Tape.move_write_R, hw]
        simp only [List.replicate_zero, List.nil_append]
        rw [hoAllF_headD hR]
      have h2 : stepCfg g1HoM { state := hgoR, inputs := c.inputs, work := ⟨true :: L0, false, Rf.tail⟩ }
          = { state := hsec, inputs := c.inputs, work := ⟨true :: true :: L0, false, Rf.tail.tail⟩ } := by
        rw [ho_goR_f _ rfl rfl, Tape.move_write_R]
        simp only [List.replicate_zero, List.nil_append]
        rw [hoAllF_headD (hoAllF_tail hR)]
      calc run g1HoM (0 + 2) c
          = run g1HoM 1 (run g1HoM 1 c) := run_add g1HoM 1 1 c
        _ = run g1HoM 1 { state := hgoR, inputs := c.inputs, work := ⟨true :: L0, false, Rf.tail⟩ } := by
              rw [h1]
        _ = _ := h2
  | succ k ih =>
      intro L0 Rf c hs hw hR
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hgoR, inputs := c.inputs,
              work := ⟨true :: L0, true, List.replicate k true ++ Rf⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_goR_t c hs hcell, Tape.move_write_R, hw]
        simp [List.replicate_succ, List.cons_append]
      have hIH := ih (true :: L0) Rf
        { state := hgoR, inputs := c.inputs, work := ⟨true :: L0, true, List.replicate k true ++ Rf⟩ }
        rfl rfl hR
      calc run g1HoM (k + 1 + 2) c
          = run g1HoM (1 + (k + 2)) c := by rw [show k + 1 + 2 = 1 + (k + 2) from by omega]
        _ = run g1HoM (k + 2) (run g1HoM 1 c) := run_add g1HoM 1 (k + 2) c
        _ = run g1HoM (k + 2)
              { state := hgoR, inputs := c.inputs, work := ⟨true :: L0, true, List.replicate k true ++ Rf⟩ } := by
              rw [h1]
        _ = _ := by
              simpa [List.replicate_succ, List.append_assoc, List.cons_append,
                replicate_cons_shift] using hIH

/-- The left scan of `hrt` (return to the middle after writing the budget). -/
theorem ho_hrt_scan : ∀ (k : Nat) (L0 R0 : List Bool) (c : Config 2 g1HoM),
    c.state = hrt → c.work = ⟨List.replicate k true ++ L0, true, R0⟩ →
    L0.headD false = false →
    run g1HoM (k + 2) c
      = { state := her1, inputs := c.inputs,
          work := ⟨L0.tail, false, List.replicate (k + 1) true ++ R0⟩ } := by
  intro k
  induction k with
  | zero =>
      intro L0 R0 c hs hw hL
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hrt, inputs := c.inputs, work := ⟨L0.tail, false, true :: R0⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_rt_t c hs hcell, Tape.move_write_L, hw]
        simp only [List.replicate_zero, List.nil_append]
        rw [hL]
      have h2 : stepCfg g1HoM { state := hrt, inputs := c.inputs, work := ⟨L0.tail, false, true :: R0⟩ }
          = { state := her1, inputs := c.inputs, work := ⟨L0.tail, false, true :: R0⟩ } := by
        rw [ho_rt_f _ rfl rfl, Tape.move_N]
        rfl
      calc run g1HoM (0 + 2) c
          = run g1HoM 1 (run g1HoM 1 c) := run_add g1HoM 1 1 c
        _ = run g1HoM 1 { state := hrt, inputs := c.inputs, work := ⟨L0.tail, false, true :: R0⟩ } := by
              rw [h1]
        _ = _ := h2
  | succ k ih =>
      intro L0 R0 c hs hw hL
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hrt, inputs := c.inputs,
              work := ⟨List.replicate k true ++ L0, true, true :: R0⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_rt_t c hs hcell, Tape.move_write_L, hw]
        simp [List.replicate_succ, List.cons_append]
      have hIH := ih L0 (true :: R0)
        { state := hrt, inputs := c.inputs, work := ⟨List.replicate k true ++ L0, true, true :: R0⟩ }
        rfl rfl hL
      calc run g1HoM (k + 1 + 2) c
          = run g1HoM (1 + (k + 2)) c := by rw [show k + 1 + 2 = 1 + (k + 2) from by omega]
        _ = run g1HoM (k + 2) (run g1HoM 1 c) := run_add g1HoM 1 (k + 2) c
        _ = run g1HoM (k + 2)
              { state := hrt, inputs := c.inputs, work := ⟨List.replicate k true ++ L0, true, true :: R0⟩ } := by
              rw [h1]
        _ = _ := by
              simpa [List.replicate_succ, List.append_assoc, List.cons_append,
                replicate_cons_shift] using hIH

/-- The left scan of `hers` (walk to the left end of the source run). -/
theorem ho_hers_scan : ∀ (k : Nat) (L0 R0 : List Bool) (c : Config 2 g1HoM),
    c.state = hers → c.work = ⟨List.replicate k true ++ L0, true, R0⟩ →
    L0.headD false = false →
    run g1HoM (k + 2) c
      = { state := her2, inputs := c.inputs,
          work := ⟨L0.tail, false, List.replicate (k + 1) true ++ R0⟩ } := by
  intro k
  induction k with
  | zero =>
      intro L0 R0 c hs hw hL
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hers, inputs := c.inputs, work := ⟨L0.tail, false, true :: R0⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_ers_t c hs hcell, Tape.move_write_L, hw]
        simp only [List.replicate_zero, List.nil_append]
        rw [hL]
      have h2 : stepCfg g1HoM { state := hers, inputs := c.inputs, work := ⟨L0.tail, false, true :: R0⟩ }
          = { state := her2, inputs := c.inputs, work := ⟨L0.tail, false, true :: R0⟩ } := by
        rw [ho_ers_f _ rfl rfl, Tape.move_N]
        rfl
      calc run g1HoM (0 + 2) c
          = run g1HoM 1 (run g1HoM 1 c) := run_add g1HoM 1 1 c
        _ = run g1HoM 1 { state := hers, inputs := c.inputs, work := ⟨L0.tail, false, true :: R0⟩ } := by
              rw [h1]
        _ = _ := h2
  | succ k ih =>
      intro L0 R0 c hs hw hL
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hers, inputs := c.inputs,
              work := ⟨List.replicate k true ++ L0, true, true :: R0⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_ers_t c hs hcell, Tape.move_write_L, hw]
        simp [List.replicate_succ, List.cons_append]
      have hIH := ih L0 (true :: R0)
        { state := hers, inputs := c.inputs, work := ⟨List.replicate k true ++ L0, true, true :: R0⟩ }
        rfl rfl hL
      calc run g1HoM (k + 1 + 2) c
          = run g1HoM (1 + (k + 2)) c := by rw [show k + 1 + 2 = 1 + (k + 2) from by omega]
        _ = run g1HoM (k + 2) (run g1HoM 1 c) := run_add g1HoM 1 (k + 2) c
        _ = run g1HoM (k + 2)
              { state := hers, inputs := c.inputs, work := ⟨List.replicate k true ++ L0, true, true :: R0⟩ } := by
              rw [h1]
        _ = _ := by
              simpa [List.replicate_succ, List.append_assoc, List.cons_append,
                replicate_cons_shift] using hIH

/-- The right scan of `hrr` (return to the middle from the source run). -/
theorem ho_hrr_scan : ∀ (k : Nat) (L0 R0 : List Bool) (c : Config 2 g1HoM),
    c.state = hrr → c.work = ⟨L0, true, List.replicate k true ++ R0⟩ → R0.headD false = false →
    run g1HoM (k + 2) c
      = { state := hckL, inputs := c.inputs,
          work := ⟨List.replicate (k + 1) true ++ L0, false, R0.tail⟩ } := by
  intro k
  induction k with
  | zero =>
      intro L0 R0 c hs hw hR
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hrr, inputs := c.inputs, work := ⟨true :: L0, false, R0.tail⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_rr_t c hs hcell, Tape.move_write_R, hw]
        simp only [List.replicate_zero, List.nil_append]
        rw [hR]
      have h2 : stepCfg g1HoM { state := hrr, inputs := c.inputs, work := ⟨true :: L0, false, R0.tail⟩ }
          = { state := hckL, inputs := c.inputs, work := ⟨true :: L0, false, R0.tail⟩ } := by
        rw [ho_rr_f _ rfl rfl, Tape.move_N]
        rfl
      calc run g1HoM (0 + 2) c
          = run g1HoM 1 (run g1HoM 1 c) := run_add g1HoM 1 1 c
        _ = run g1HoM 1 { state := hrr, inputs := c.inputs, work := ⟨true :: L0, false, R0.tail⟩ } := by
              rw [h1]
        _ = _ := h2
  | succ k ih =>
      intro L0 R0 c hs hw hR
      have hcell : c.work.cell = true := by rw [hw]
      have h1 : run g1HoM 1 c
          = { state := hrr, inputs := c.inputs,
              work := ⟨true :: L0, true, List.replicate k true ++ R0⟩ } := by
        show stepCfg g1HoM c = _
        rw [ho_rr_t c hs hcell, Tape.move_write_R, hw]
        simp [List.replicate_succ, List.cons_append]
      have hIH := ih (true :: L0) R0
        { state := hrr, inputs := c.inputs, work := ⟨true :: L0, true, List.replicate k true ++ R0⟩ }
        rfl rfl hR
      calc run g1HoM (k + 1 + 2) c
          = run g1HoM (1 + (k + 2)) c := by rw [show k + 1 + 2 = 1 + (k + 2) from by omega]
        _ = run g1HoM (k + 2) (run g1HoM 1 c) := run_add g1HoM 1 (k + 2) c
        _ = run g1HoM (k + 2)
              { state := hrr, inputs := c.inputs, work := ⟨true :: L0, true, List.replicate k true ++ R0⟩ } := by
              rw [h1]
        _ = _ := by
              simpa [List.replicate_succ, List.append_assoc, List.cons_append,
                replicate_cons_shift] using hIH

/-! ## Round blocks -/

/-- The `ckL → ckR → rd → goR` opening of a round (3 steps). -/
theorem ho_ck_block (a b : Nat) (Lf Rf : List Bool) (c : Config 2 g1HoM)
    (hs : c.state = hckL)
    (hw : c.work = ⟨List.replicate (a + 1) true ++ Lf, false, List.replicate b true ++ Rf⟩) :
    run g1HoM 3 c
      = { state := hgoR, inputs := c.inputs,
          work := ⟨false :: List.replicate (a + 1) true ++ Lf,
                   (List.replicate b true ++ Rf).headD false,
                   (List.replicate b true ++ Rf).tail⟩ } := by
  have h1 : run g1HoM 1 c
      = ({ state := hckR, inputs := c.inputs, work := ⟨List.replicate a true ++ Lf, true, false :: List.replicate b true ++ Rf⟩ } : Config 2 g1HoM) := by
    show stepCfg g1HoM c = _
    rw [ho_ckL_t c hs, Tape.move_write_L, hw]
    rfl
  have h2 : run g1HoM 1 ({ state := hckR, inputs := c.inputs, work := ⟨List.replicate a true ++ Lf, true, false :: List.replicate b true ++ Rf⟩ } : Config 2 g1HoM)
      = ({ state := hrd, inputs := c.inputs, work := ⟨List.replicate (a + 1) true ++ Lf, false, List.replicate b true ++ Rf⟩ } : Config 2 g1HoM) := by
    show stepCfg g1HoM _ = _
    rw [ho_ckR_t _ rfl rfl, Tape.move_write_R]
    rfl
  have h3 : stepCfg g1HoM ({ state := hrd, inputs := c.inputs, work := ⟨List.replicate (a + 1) true ++ Lf, false, List.replicate b true ++ Rf⟩ } : Config 2 g1HoM)
      = { state := hgoR, inputs := c.inputs,
          work := ⟨false :: List.replicate (a + 1) true ++ Lf,
                   (List.replicate b true ++ Rf).headD false,
                   (List.replicate b true ++ Rf).tail⟩ } := by
    rw [ho_rd_t _ rfl, Tape.move_write_R]
    rfl
  rw [show (3 : Nat) = (1 + 1) + 1 from rfl]
  rw [run_add g1HoM (1 + 1) 1 c]
  rw [run_add g1HoM 1 1 c]
  rw [h1]
  rw [h2]
  exact h3

/-- The `goR → hsec` scan block of a round (`b+1` steps). -/
theorem ho_rblock (b : Nat) (G Rf : List Bool) (c : Config 2 g1HoM)
    (hs : c.state = hgoR) (hRf : hoAllF Rf)
    (hw : c.work = ⟨G, (List.replicate b true ++ Rf).headD false,
                     (List.replicate b true ++ Rf).tail⟩) :
    run g1HoM (b + 1) c
      = { state := hsec, inputs := c.inputs,
          work := ⟨List.replicate (b + 1) true ++ G, false, Rf.tail.tail⟩ } := by
  cases b with
  | zero =>
      have hcell : c.work.cell = false := by
        rw [hw]; simp only [List.replicate_zero, List.nil_append]; exact hoAllF_headD hRf
      show run g1HoM (0 + 1) c = _
      show stepCfg g1HoM c = _
      rw [ho_goR_f c hs hcell, Tape.move_write_R, hw]
      simp only [List.replicate_zero, List.nil_append]
      rw [hoAllF_headD (hoAllF_tail hRf)]
      rfl
  | succ b' =>
      have hcell : c.work.cell = true := by
        rw [hw]; simp only [List.replicate_succ, List.cons_append, List.headD_cons]
      have hrun := ho_goR_scan b' G Rf c hs (by rw [hw]; simp [List.replicate_succ, List.cons_append]) hRf
      rw [show b' + 1 + 1 = b' + 1 + 1 from rfl] at *
      simpa only [List.replicate_succ, List.cons_append] using hrun


/-- Sequencing two `run`s. -/
theorem ho_run_chain (n m : Nat) (c c1 c2 : Config 2 g1HoM)
    (h1 : run g1HoM n c = c1) (h2 : run g1HoM m c1 = c2) :
    run g1HoM (n + m) c = c2 := by
  rw [run_add g1HoM n m c, h1]; exact h2

/-- **One doubling round.**  From the middle `false` with `a+1` source `true`s on
the left and `b` budget `true`s on the right, `2*(a+1) + 2*b + 14` steps erase the
leftmost source `true` and append two budget `true`s, returning to the middle
`false`. -/
theorem hoRound (a b : Nat) (Lf Rf : List Bool) (c : Config 2 g1HoM)
    (hLf : hoAllF Lf) (hRf : hoAllF Rf)
    (hs : c.state = hckL)
    (hw : c.work = ⟨List.replicate (a + 1) true ++ Lf, false, List.replicate b true ++ Rf⟩) :
    run g1HoM (2 * (a + 1) + 2 * b + 14) c
      = { state := hckL, inputs := c.inputs,
          work := ⟨List.replicate a true ++ (false :: false :: Lf.tail), false,
                   List.replicate (b + 2) true ++ false :: Rf.tail.tail.tail⟩ } := by
  let G : List Bool := false :: List.replicate (a + 1) true ++ Lf
  let Rf2 : List Bool := Rf.tail.tail
  let R0 : List Bool := false :: List.replicate (b + 2) true ++ false :: Rf2.tail
  have hG : G.tail = List.replicate (a + 1) true ++ Lf := rfl
  have hRf2 : hoAllF Rf2 := hoAllF_tail (hoAllF_tail hRf)
  have hR0 : R0.headD false = false := by rw [show R0 = false :: (List.replicate (b + 2) true ++ false :: Rf2.tail) from rfl]; rfl
  let c1 : Config 2 g1HoM := { state := hgoR, inputs := c.inputs, work := ⟨G, (List.replicate b true ++ Rf).headD false, (List.replicate b true ++ Rf).tail⟩ }
  let c2 : Config 2 g1HoM := { state := hsec, inputs := c.inputs, work := ⟨List.replicate (b + 1) true ++ G, false, Rf2⟩ }
  let c3 : Config 2 g1HoM := { state := hrt1, inputs := c.inputs, work := ⟨List.replicate (b + 2) true ++ G, false, Rf2.tail⟩ }
  let c4 : Config 2 g1HoM := { state := hrt, inputs := c.inputs, work := ⟨List.replicate (b + 1) true ++ G, true, false :: Rf2.tail⟩ }
  let c5 : Config 2 g1HoM := { state := her1, inputs := c.inputs, work := ⟨G.tail, false, List.replicate (b + 2) true ++ false :: Rf2.tail⟩ }
  let c6 : Config 2 g1HoM := { state := hers, inputs := c.inputs, work := ⟨List.replicate a true ++ Lf, true, false :: List.replicate (b + 2) true ++ false :: Rf2.tail⟩ }
  let c7 : Config 2 g1HoM := { state := her2, inputs := c.inputs, work := ⟨Lf.tail, false, List.replicate (a + 1) true ++ R0⟩ }
  let c8 : Config 2 g1HoM := { state := hew, inputs := c.inputs, work := ⟨false :: Lf.tail, true, List.replicate a true ++ R0⟩ }
  let c9 : Config 2 g1HoM := { state := hrr1, inputs := c.inputs, work := ⟨false :: Lf.tail, false, List.replicate a true ++ R0⟩ }
  let c10 : Config 2 g1HoM := { state := hrr, inputs := c.inputs, work := ⟨false :: false :: Lf.tail, (List.replicate a true ++ R0).headD false, (List.replicate a true ++ R0).tail⟩ }
  let cE : Config 2 g1HoM := { state := hckL, inputs := c.inputs, work := ⟨List.replicate a true ++ (false :: false :: Lf.tail), false, R0.tail⟩ }
  have e1 : run g1HoM 3 c = c1 := by
    simpa only [c1, G] using ho_ck_block a b Lf Rf c hs hw
  have e2 : run g1HoM (b + 1) c1 = c2 := by
    simpa only [c2, c1, Rf2] using ho_rblock b G Rf c1 rfl hRf rfl
  have e3 : run g1HoM 1 c2 = c3 := by
    show stepCfg g1HoM c2 = c3
    rw [ho_sec_t c2 rfl, Tape.move_write_R]
    simp only [c2, c3, List.replicate_succ, List.cons_append, List.headD_cons]
    rw [hoAllF_headD hRf2]
  have e4 : run g1HoM 1 c3 = c4 := by
    show stepCfg g1HoM c3 = c4
    rw [ho_rt1_t c3 rfl, Tape.move_write_L]
    simp only [c3, c4, List.replicate_succ, List.cons_append, List.headD_cons]
    rfl
  have e5 : run g1HoM (b + 3) c4 = c5 := by
    simpa only [c5, c4, G, List.replicate_succ] using ho_hrt_scan (b + 1) G (false :: Rf2.tail) c4 rfl rfl (by rw [show G.headD false = false from rfl])
  have e6 : run g1HoM 1 c5 = c6 := by
    show stepCfg g1HoM c5 = c6
    rw [ho_er1_t c5 rfl, Tape.move_write_L]
    simp only [c5, c6, hG, List.replicate_succ, List.cons_append, List.headD_cons]
    rfl
  have e7 : run g1HoM (a + 2) c6 = c7 := by
    simpa only [c7, c6] using ho_hers_scan a Lf R0 c6 rfl rfl (hoAllF_headD hLf)
  have e8 : run g1HoM 1 c7 = c8 := by
    show stepCfg g1HoM c7 = c8
    rw [ho_er2_t c7 rfl, Tape.move_write_R]
    dsimp only [c7, c8]
    rfl
  have e9 : run g1HoM 1 c8 = c9 := by
    show stepCfg g1HoM c8 = c9
    rw [ho_ew_t c8 rfl, Tape.move_N]
    simp only [c8, c9, Tape.write, R0]
  have e10 : run g1HoM 1 c9 = c10 := by
    show stepCfg g1HoM c9 = c10
    rw [ho_rr1_t c9 rfl, Tape.move_write_R]
  have e11 : run g1HoM (a + 1) c10 = cE := by
    cases a with
    | zero =>
        show stepCfg g1HoM c10 = cE
        rw [ho_rr_f c10 rfl (by dsimp only [c10]; rw [List.replicate_zero, List.nil_append]; exact hR0), Tape.move_N]
        simp only [c10, cE, Tape.write, List.replicate_zero, List.nil_append]
    | succ a' =>
        simpa only [cE, c10, List.replicate_succ] using
          ho_hrr_scan a' (false :: false :: Lf.tail) R0 c10 rfl rfl hR0
  have s1 := ho_run_chain 3 (b + 1) c c1 c2 e1 e2
  have s2 := ho_run_chain (3 + (b + 1)) 1 c c2 c3 s1 e3
  have s3 := ho_run_chain (3 + (b + 1) + 1) 1 c c3 c4 s2 e4
  have s4 := ho_run_chain (3 + (b + 1) + 1 + 1) (b + 3) c c4 c5 s3 e5
  have s5 := ho_run_chain (3 + (b + 1) + 1 + 1 + (b + 3)) 1 c c5 c6 s4 e6
  have s6 := ho_run_chain (3 + (b + 1) + 1 + 1 + (b + 3) + 1) (a + 2) c c6 c7 s5 e7
  have s7 := ho_run_chain (3 + (b + 1) + 1 + 1 + (b + 3) + 1 + (a + 2)) 1 c c7 c8 s6 e8
  have s8 := ho_run_chain (3 + (b + 1) + 1 + 1 + (b + 3) + 1 + (a + 2) + 1) 1 c c8 c9 s7 e9
  have s9 := ho_run_chain (3 + (b + 1) + 1 + 1 + (b + 3) + 1 + (a + 2) + 1 + 1) 1 c c9 c10 s8 e10
  have s10 := ho_run_chain (3 + (b + 1) + 1 + 1 + (b + 3) + 1 + (a + 2) + 1 + 1 + 1) (a + 1) c c10 cE s9 e11
  rw [show 2 * (a + 1) + 2 * b + 14
        = 3 + (b + 1) + 1 + 1 + (b + 3) + 1 + (a + 2) + 1 + 1 + 1 + (a + 1) from by omega]
  exact s10


/-! ## List-index helpers for the final `Agree` -/

theorem hoAllF_getD (l : List Bool) (h : hoAllF l) (n : Nat) : (l[n]?).getD false = false := by
  cases hg : l[n]? with
  | none => rfl
  | some b => exact h b (List.mem_of_getElem? hg)

theorem getElem?_replicate_append (k n : Nat) (A : List Bool) :
    (List.replicate k true ++ A)[n]? = if n < k then some true else A[n - k]? := by
  by_cases h : n < k
  · rw [if_pos h, List.getElem?_append_left (by rw [List.length_replicate]; exact h), List.getElem?_replicate]
    simp [h]
  · rw [if_neg h, List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]

/-- Offsets of `replicate k true ++ A` and `replicate k true ++ B` agree when the
tails are all-`false`. -/
theorem getD_replicate_append_agree (k : Nat) {A B : List Bool}
    (hA : hoAllF A) (hB : hoAllF B) (n : Nat) :
    (List.replicate k true ++ A)[n]?.getD false
      = (List.replicate k true ++ B)[n]?.getD false := by
  rw [getElem?_replicate_append, getElem?_replicate_append]
  by_cases h : n < k
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, hoAllF_getD A hA, hoAllF_getD B hB]



/-! ## Prelude -/

theorem ho_prelude (L : Nat) (c : Config 2 g1HoM)
    (hs : c.state = hp0) (hw : c.work = ⟨List.replicate L true, false, []⟩) :
    run g1HoM (2 * L + 4) c
      = { state := hckL, inputs := c.inputs,
          work := ⟨List.replicate L true ++ [false], false, []⟩ } := by
  cases L with
  | zero =>
      let z0 : Config 2 g1HoM := { state := hp1, inputs := c.inputs, work := ⟨[], false, [false]⟩ }
      let z1 : Config 2 g1HoM := { state := hp2, inputs := c.inputs, work := ⟨[], false, [false]⟩ }
      let z2 : Config 2 g1HoM := { state := hp3, inputs := c.inputs, work := ⟨[false], false, []⟩ }
      let z3 : Config 2 g1HoM := { state := hckL, inputs := c.inputs, work := ⟨[false], false, []⟩ }
      have e0 : run g1HoM 1 c = z0 := by
        show stepCfg g1HoM c = z0
        rw [ho_hp0_t c hs, Tape.move_write_L, hw]
        rfl
      have e1 : run g1HoM 1 z0 = z1 := by
        show stepCfg g1HoM z0 = z1
        rw [ho_hp1_f z0 rfl rfl, Tape.move_N]
        rfl
      have e2 : run g1HoM 1 z1 = z2 := by
        show stepCfg g1HoM z1 = z2
        rw [ho_hp2_t z1 rfl, Tape.move_write_R]
        rfl
      have e3 : run g1HoM 1 z2 = z3 := by
        show stepCfg g1HoM z2 = z3
        rw [ho_hp3_f z2 rfl rfl, Tape.move_N]
        rfl
      have s1 := ho_run_chain 1 1 c z0 z1 e0 e1
      have s2 := ho_run_chain (1 + 1) 1 c z1 z2 s1 e2
      have s3 := ho_run_chain (1 + 1 + 1) 1 c z2 z3 s2 e3
      rw [show 2 * 0 + 4 = (1 + 1 + 1) + 1 from rfl]
      simpa only [z3, List.replicate_zero, List.nil_append] using s3
  | succ L' =>
      let p1 : Config 2 g1HoM := { state := hp1, inputs := c.inputs, work := ⟨List.replicate L' true, true, [false]⟩ }
      let p2 : Config 2 g1HoM := { state := hp2, inputs := c.inputs, work := ⟨[], false, List.replicate (L' + 1) true ++ [false]⟩ }
      let p3 : Config 2 g1HoM := { state := hp3, inputs := c.inputs, work := ⟨[false], true, List.replicate L' true ++ [false]⟩ }
      let p4 : Config 2 g1HoM := { state := hckL, inputs := c.inputs, work := ⟨List.replicate (L' + 1) true ++ [false], false, []⟩ }
      have e0 : run g1HoM 1 c = p1 := by
        show stepCfg g1HoM c = p1
        rw [ho_hp0_t c hs, Tape.move_write_L, hw]
        rfl
      have e1 : run g1HoM (L' + 2) p1 = p2 := by
        simpa only [p2, p1] using ho_hp1_scan L' [false] p1 rfl rfl
      have e2 : run g1HoM 1 p2 = p3 := by
        show stepCfg g1HoM p2 = p3
        rw [ho_hp2_t p2 rfl, Tape.move_write_R]
        rfl
      have e3 : run g1HoM (L' + 2) p3 = p4 := by
        simpa only [p4, p3, List.tail_cons] using ho_hp3_scan L' [false] [false] p3 rfl rfl (hoAllF_cons_false hoAllF_nil)
      have s1 := ho_run_chain 1 (L' + 2) c p1 p2 e0 e1
      have s2 := ho_run_chain (1 + (L' + 2)) 1 c p2 p3 s1 e2
      have s3 := ho_run_chain (1 + (L' + 2) + 1) (L' + 2) c p3 p4 s2 e3
      rw [show 2 * (L' + 1) + 4 = (1 + (L' + 2) + 1) + (L' + 2) from by omega]
      exact s3


/-! ## The doubling loop -/

/-- Total step count of `n` doubling rounds beginning at budget `b`. -/
def hoRSteps : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, b => (2 * (n + 1) + 2 * b + 14) + hoRSteps n (b + 2)

/-- `n` rounds of doubling, from `n` source `true`s and budget `b0`. -/
theorem hoLoop : ∀ (n b0 : Nat) (Lf Rf : List Bool) (c : Config 2 g1HoM),
    c.state = hckL → hoAllF Lf → hoAllF Rf →
    c.work = ⟨List.replicate n true ++ Lf, false, List.replicate b0 true ++ Rf⟩ →
    ∃ Lf' Rf', hoAllF Lf' ∧ hoAllF Rf' ∧
      run g1HoM (hoRSteps n b0) c
        = { state := hckL, inputs := c.inputs,
            work := ⟨Lf', false, List.replicate (b0 + 2 * n) true ++ Rf'⟩ } := by
  intro n
  induction n with
  | zero =>
      intro b0 Lf Rf c hs hLf hRf hw
      refine ⟨Lf, Rf, hLf, hRf, ?_⟩
      show c = _
      exact Config.ext hs rfl hw
  | succ n ih =>
      intro b0 Lf Rf c hs hLf hRf hw
      have hr := hoRound n b0 Lf Rf c hLf hRf hs hw
      let Lf1 : List Bool := false :: false :: Lf.tail
      let Rf1 : List Bool := false :: Rf.tail.tail.tail
      have hLf1 : hoAllF Lf1 := hoAllF_cons_false (hoAllF_cons_false (hoAllF_tail hLf))
      have hRf1 : hoAllF Rf1 := hoAllF_cons_false (hoAllF_tail (hoAllF_tail (hoAllF_tail hRf)))
      let c1 : Config 2 g1HoM := { state := hckL, inputs := c.inputs, work := ⟨List.replicate n true ++ Lf1, false, List.replicate (b0 + 2) true ++ Rf1⟩ }
      have e1 : run g1HoM (2 * (n + 1) + 2 * b0 + 14) c = c1 := by
        rw [hr]
      obtain ⟨Lf', Rf', hLf', hRf', hrun⟩ := ih (b0 + 2) Lf1 Rf1 c1 rfl hLf1 hRf1 rfl
      refine ⟨Lf', Rf', hLf', hRf', ?_⟩
      rw [show hoRSteps (n + 1) b0 = (2 * (n + 1) + 2 * b0 + 14) + hoRSteps n (b0 + 2) from rfl]
      rw [run_add g1HoM (2 * (n + 1) + 2 * b0 + 14) (hoRSteps n (b0 + 2)) c, e1]
      rw [show (b0 + 2 * (n + 1)) = ((b0 + 2) + 2 * n) from by omega]
      exact hrun


/-! ## Finalize and the full handoff run -/

theorem tail_replicate_append_true (m : Nat) (Rf : List Bool) (hm : 1 ≤ m) :
    (List.replicate m true ++ Rf).tail = List.replicate (m - 1) true ++ Rf := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rfl

theorem headD_replicate_append_true (m : Nat) (Rf : List Bool) (hm : 1 ≤ m) :
    (List.replicate m true ++ Rf).headD false = true := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rfl

/-- The finalize path: `ckL → ckR → hfin → hdon` in three steps, leaving a work
tape `Agree` to `restWork L []`. -/
theorem ho_finalize (L : Nat) (Lf Rf : List Bool) (c : Config 2 g1HoM)
    (hLf : hoAllF Lf) (hRf : hoAllF Rf)
    (hs : c.state = hckL) (hw : c.work = ⟨Lf, false, List.replicate (2 * L) true ++ Rf⟩) :
    (run g1HoM 3 c).state = hdon ∧ (run g1HoM 3 c).inputs = c.inputs ∧
      Tape.Agree (run g1HoM 3 c).work (restWork L []) := by
  let d1 : Config 2 g1HoM := { state := hckR, inputs := c.inputs, work := ⟨Lf.tail, false, false :: List.replicate (2 * L) true ++ Rf⟩ }
  let d2 : Config 2 g1HoM := { state := hfin, inputs := c.inputs, work := ⟨false :: Lf.tail, false, List.replicate (2 * L) true ++ Rf⟩ }
  let d3 : Config 2 g1HoM := { state := hdon, inputs := c.inputs, work := ⟨false :: false :: Lf.tail, (List.replicate (2 * L) true ++ Rf).headD false, (List.replicate (2 * L) true ++ Rf).tail⟩ }
  have e1 : run g1HoM 1 c = d1 := by
    show stepCfg g1HoM c = d1
    rw [ho_ckL_t c hs, Tape.move_write_L, hw, hoAllF_headD hLf]
    rfl
  have e2 : run g1HoM 1 d1 = d2 := by
    show stepCfg g1HoM d1 = d2
    rw [ho_ckR_f d1 rfl rfl, Tape.move_write_R]
    rfl
  have e3 : run g1HoM 1 d2 = d3 := by
    show stepCfg g1HoM d2 = d3
    rw [ho_fin_t d2 rfl, Tape.move_write_R]
  have s1 := ho_run_chain 1 1 c d1 d2 e1 e2
  have s2 := ho_run_chain (1 + 1) 1 c d2 d3 s1 e3
  have hrun : run g1HoM 3 c = d3 := by
    rw [show (3 : Nat) = (1 + 1) + 1 from rfl]; exact s2
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun]
  · rw [hrun]
  · rw [hrun]
    show Tape.Agree d3.work (restWork L [])
    cases L with
    | zero =>
        have hcell : d3.work.cell = (restWork 0 []).cell := by
          show (List.replicate (2 * 0) true ++ Rf).headD false = false
          rw [show List.replicate 0 true ++ Rf = Rf from rfl, hoAllF_headD hRf]
        refine ⟨hcell, ?_, ?_⟩
        · intro n
          show (d3.work.left[n]?).getD false = (([] : List Bool)[n]?).getD false
          rw [show d3.work.left = false :: false :: Lf.tail from rfl]
          rw [hoAllF_getD (false :: false :: Lf.tail) (hoAllF_cons_false (hoAllF_cons_false (hoAllF_tail hLf))) n]
          rfl
        · intro n
          show (d3.work.right[n]?).getD false = (([] : List Bool)[n]?).getD false
          rw [show d3.work.right = (List.replicate (2 * 0) true ++ Rf).tail from rfl]
          rw [show List.replicate 0 true ++ Rf = Rf from rfl,
              hoAllF_getD (Rf.tail) (hoAllF_tail hRf) n]
          rfl
    | succ L' =>
        refine ⟨?_, ?_, ?_⟩
        · show (List.replicate (2 * (L' + 1)) true ++ Rf).headD false
              = (restWork (L' + 1) []).cell
          rw [headD_replicate_append_true (2 * (L' + 1)) Rf (by omega)]
          rw [show (restWork (L' + 1) []).cell = true from rfl]
        · intro n
          show (d3.work.left[n]?).getD false = ((restWork (L' + 1) []).left[n]?).getD false
          rw [show d3.work.left = false :: false :: Lf.tail from rfl]
          rw [hoAllF_getD (false :: false :: Lf.tail) (hoAllF_cons_false (hoAllF_cons_false (hoAllF_tail hLf))) n]
          rw [show (restWork (L' + 1) []).left = ([] : List Bool) from rfl]
          rfl
        · intro n
          show (d3.work.right[n]?).getD false = ((restWork (L' + 1) []).right[n]?).getD false
          rw [show d3.work.right = List.replicate (2 * (L' + 1) - 1) true ++ Rf from
            tail_replicate_append_true (2 * (L' + 1)) Rf (by omega)]
          rw [show (restWork (L' + 1) []).right = List.replicate (2 * (L' + 1) - 1) true ++ [false] from rfl]
          exact getD_replicate_append_agree (2 * (L' + 1) - 1) hRf (hoAllF_cons_false hoAllF_nil) n

/-- **The full handoff run.**  From the header's end tape (`L` `true`s on the
work tape, input tape `1` at position `L + 1`), `g1HoM` reaches its halt state
with a work tape `Agree` to `restWork L []` in `2*L + 4 + hoRSteps L 0 + 3`
steps, leaving both input tapes untouched. -/
theorem g1HoM_run (x w : BinStr) :
    let L := (takeUnary w).1
    let c0 : Config 2 g1HoM := { state := hp0, inputs := fun j => if j = 0 then ⟨x, 0⟩ else ⟨w, L + 1⟩, work := ⟨List.replicate L true, false, []⟩ }
    (run g1HoM (2 * L + 4 + hoRSteps L 0 + 3) c0).state = hdon ∧
      (run g1HoM (2 * L + 4 + hoRSteps L 0 + 3) c0).inputs = c0.inputs ∧
      Tape.Agree (run g1HoM (2 * L + 4 + hoRSteps L 0 + 3) c0).work (restWork L []) := by
  intro L c0
  let p4 : Config 2 g1HoM := { state := hckL, inputs := c0.inputs, work := ⟨List.replicate L true ++ [false], false, []⟩ }
  have e1 : run g1HoM (2 * L + 4) c0 = p4 := by
    have := ho_prelude L c0 rfl rfl
    simpa only [p4] using this
  obtain ⟨Lf', Rf', hLf', hRf', hloop⟩ :=
    hoLoop L 0 [false] [] p4 rfl (hoAllF_cons_false hoAllF_nil) hoAllF_nil rfl
  let cL : Config 2 g1HoM := { state := hckL, inputs := p4.inputs, work := ⟨Lf', false, List.replicate (2 * L) true ++ Rf'⟩ }
  have eL : run g1HoM (hoRSteps L 0) p4 = cL := by
    simpa only [cL, Nat.zero_add] using hloop
  have s1 := ho_run_chain (2 * L + 4) (hoRSteps L 0) c0 p4 cL e1 eL
  have hwL : cL.work = ⟨Lf', false, List.replicate (2 * L) true ++ Rf'⟩ := rfl
  have efin := ho_finalize L Lf' Rf' cL hLf' hRf' rfl hwL
  rw [show 2 * L + 4 + hoRSteps L 0 + 3 = ((2 * L + 4) + (hoRSteps L 0)) + 3 from rfl]
  rw [run_add g1HoM ((2 * L + 4) + (hoRSteps L 0)) 3 c0, s1]
  exact efin


/-! ## The composite machine: header → handoff → parse

The three phases share one work tape and one finite control.  States `0,1,2` are
the header (scan / header-ok / unterminated-reject); states `3 … 21` embed
`g1HoM` (offset `3`); states `22 … 41` embed `g1ParseM` (offset `22`).  State `1`
bridges into the handoff at `hp0` (embedded `18`), and the handoff's halt state
(embedded `17`) bridges into the parse start `sP0` (embedded `22`), both echoing
the tape symbol and moving no head. -/

abbrev mScan : Fin 42 := 0
abbrev mOk   : Fin 42 := 1
abbrev mRej  : Fin 42 := 2

/-- Embed a handoff state. -/
def embHo (j : Fin 19) : Fin 42 := ⟨3 + j.val, by have := j.isLt; omega⟩
/-- Embed a parse state. -/
def embPs (p : Fin 20) : Fin 42 := ⟨22 + p.val, by have := p.isLt; omega⟩

theorem embHo_hp0 : embHo hp0 = 18 := rfl
theorem embHo_hdon : embHo hdon = 17 := rfl
theorem embPs_sP0 : embPs sP0 = 22 := rfl
theorem embPs_sAcc : embPs sAcc = 36 := rfl
theorem embPs_sRej : embPs sRej = 37 := rfl

/-- Transition of the composite machine. -/
def g1Mstep (q : Fin 42) (σ : Fin 2 → Option Bool) (w : Bool) :
    Fin 42 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 =>
      match σ 1 with
      | some true  => ((mScan), true, Dir.R, fun j => if j = 1 then Dir.R else Dir.N)
      | some false => ((mOk), false, Dir.N, fun j => if j = 1 then Dir.R else Dir.N)
      | none       => ((mRej), false, Dir.N, fun _ => Dir.N)
  | 1  => (18, w, Dir.N, fun _ => Dir.N)
  | 2  => (mRej, false, Dir.N, fun _ => Dir.N)
  | 17 => (22, w, Dir.N, fun _ => Dir.N)
  | _  =>
      if h : q.val < 22 then
        let j : Fin 19 := ⟨q.val - 3, by have := q.isLt; omega⟩
        let s := hoStep j σ w
        (embHo s.1, s.2.1, s.2.2.1, s.2.2.2)
      else
        let p : Fin 20 := ⟨q.val - 22, by have := q.isLt; omega⟩
        let s := g1ParseStep p σ w
        (embPs s.1, s.2.1, s.2.2.1, s.2.2.2)

/-- The composite machine. -/
abbrev g1M : Machine 2 where
  Q      := 42
  start  := mScan
  isHalt q := decide (q.val = 2 ∨ q.val = 36 ∨ q.val = 37)
  accept q := decide (q.val = 36)
  step q σ w := g1Mstep q σ w

/-! ### The header phase of `g1M` -/

/-- Invariant of the header scan of `g1M`. -/
def hdrMInv (x w : BinStr) (t : Nat) (c : Config 2 g1M) : Prop :=
  c.state = mScan ∧ c.inputs 0 = ⟨x, 0⟩ ∧ c.inputs 1 = ⟨w, t⟩ ∧
    c.work = ⟨List.replicate t true, false, []⟩

theorem hdrMInv_start (x w : BinStr) :
    hdrMInv x w 0 (startCfg g1M (fun j => if j = 0 then x else w)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rfl

theorem g1Mstep_hdr_true (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = some true) :
    g1Mstep mScan σ w
      = ((mScan), true, Dir.R, fun j => if j = 1 then Dir.R else Dir.N) := by
  unfold g1Mstep; simp [mScan, h]

theorem g1Mstep_hdr_false (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = some false) :
    g1Mstep mScan σ w
      = ((mOk), false, Dir.N, fun j => if j = 1 then Dir.R else Dir.N) := by
  unfold g1Mstep; simp [mScan, h]

theorem g1Mstep_hdr_none (σ : Fin 2 → Option Bool) (w : Bool) (h : σ 1 = none) :
    g1Mstep mScan σ w
      = ((mRej), false, Dir.N, fun _ => Dir.N) := by
  unfold g1Mstep; simp [mScan, h]

theorem hdrMInv_step (x w : BinStr) (t : Nat) (c : Config 2 g1M)
    (ht : t < (takeUnary w).1) (h : hdrMInv x w t c) :
    hdrMInv x w (t + 1) (stepCfg g1M c) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := h
  have hwr : w[t]? = some true := getElem?_takeUnary_true w t ht
  have hr1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true
    rw [hi1]; exact hwr
  have hstep : g1Mstep c.state (fun i : Fin 2 => InTape.read (c.inputs i)) c.work.cell
      = ((mScan), true, Dir.R, fun j => if j = 1 then Dir.R else Dir.N) := by
    rw [hst]; exact g1Mstep_hdr_true _ _ hr1
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (g1Mstep c.state (fun i => InTape.read (c.inputs i)) c.work.cell).1 = _
    rw [hstep]
  · show InTape.move (c.inputs 0) ((g1Mstep c.state _ _).2.2.2 0) = ⟨x, 0⟩
    rw [hstep]; show InTape.move (c.inputs 0) Dir.N = ⟨x, 0⟩; rw [hi0]; rfl
  · show InTape.move (c.inputs 1) ((g1Mstep c.state _ _).2.2.2 1) = ⟨w, t + 1⟩
    rw [hstep]; show InTape.move (c.inputs 1) Dir.R = ⟨w, t + 1⟩; rw [hi1]; rfl
  · show (stepCfg g1M c).work = ⟨List.replicate (t + 1) true, false, []⟩
    simp only [stepCfg]
    rw [hstep, hw, List.replicate_succ]
    rfl

theorem g1M_run_inv (x w : BinStr) :
    ∀ t, t ≤ (takeUnary w).1 →
      hdrMInv x w t (run g1M t (startCfg g1M (fun j => if j = 0 then x else w))) := by
  intro t
  induction t with
  | zero => intro _; exact hdrMInv_start x w
  | succ n ih => intro hn; exact hdrMInv_step x w n _ (by omega) (ih (by omega))

/-- The configuration of `g1M` after `L + 1` header steps. -/
abbrev hdrRunP (x w : BinStr) : Config 2 g1M :=
  run g1M ((takeUnary w).1 + 1) (startCfg g1M (fun j => if j = 0 then x else w))

theorem g1M_stepCfg (c : Config 2 g1M) (q' : Fin 42) (b : Bool) (d : Dir) (dirs : Fin 2 → Dir)
    (hs : g1M.step c.state (fun i => InTape.read (c.inputs i)) c.work.cell = (q', b, d, dirs)) :
    stepCfg g1M c
      = { state := q', inputs := fun i => InTape.move (c.inputs i) (dirs i),
          work := Tape.move (Tape.write c.work b) d } := by
  unfold stepCfg
  rw [hs]

/-- The header phase of `g1M`: after `L + 1` steps the header has scanned `L`
`true`s; the control is `mOk` on a terminated header, `mRej` when the witness is
all `true`. -/
theorem g1M_hdr_run (x w : BinStr) :
    (hdrRunP x w).work = ⟨List.replicate (takeUnary w).1 true, false, []⟩ ∧
    ((w[(takeUnary w).1]? = some false → (hdrRunP x w).state = mOk)) ∧
    ((w[(takeUnary w).1]? = none → (hdrRunP x w).state = mRej)) ∧
    ((w[(takeUnary w).1]? = some false → (hdrRunP x w).inputs 1 = ⟨w, (takeUnary w).1 + 1⟩)) := by
  let s0 : Fin 2 → BinStr := fun j => if j = 0 then x else w
  let cL : Config 2 g1M := run g1M (takeUnary w).1 (startCfg g1M s0)
  have hpre : hdrMInv x w (takeUnary w).1 cL := g1M_run_inv x w (takeUnary w).1 (Nat.le_refl _)
  obtain ⟨hst, hi0, hi1, hw⟩ := hpre
  have hne : w[(takeUnary w).1]? ≠ some true := getElem?_takeUnary_count_ne w
  have hread1 : InTape.read (cL.inputs 1) = w[(takeUnary w).1]? := by rw [hi1]; rfl
  have hrσ : (fun i => InTape.read (cL.inputs i)) 1 = w[(takeUnary w).1]? := by
    show InTape.read (cL.inputs 1) = _; exact hread1
  have hcell : cL.work.cell = false := by rw [hw]
  have hlast : hdrRunP x w = stepCfg g1M cL := by
    show run g1M ((takeUnary w).1 + 1) (startCfg g1M s0) = stepCfg g1M cL
    rw [show (takeUnary w).1 + 1 = (takeUnary w).1 + 1 from rfl,
        run_add g1M (takeUnary w).1 1 (startCfg g1M s0)]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlast]
    cases hb : w[(takeUnary w).1]? with
    | none =>
        rw [g1M_stepCfg cL mRej false Dir.N (fun _ => Dir.N) (by
              rw [hst]; exact g1Mstep_hdr_none (fun i => InTape.read (cL.inputs i)) cL.work.cell (by rw [hread1]; exact hb))]
        show Tape.move (Tape.write cL.work false) Dir.N = ⟨List.replicate (takeUnary w).1 true, false, []⟩
        rw [Tape.move_N, show Tape.write cL.work false = cL.work from by rw [hw]; rfl, hw]
    | some b => cases b with
        | true => exact absurd hb hne
        | false =>
            rw [g1M_stepCfg cL mOk false Dir.N (fun j => if j = 1 then Dir.R else Dir.N) (by
                  rw [hst]; exact g1Mstep_hdr_false (fun i => InTape.read (cL.inputs i)) cL.work.cell (by rw [hread1]; exact hb))]
            show Tape.move (Tape.write cL.work false) Dir.N = ⟨List.replicate (takeUnary w).1 true, false, []⟩
            rw [Tape.move_N, show Tape.write cL.work false = cL.work from by rw [hw]; rfl, hw]
  · intro hb
    rw [hlast, g1M_stepCfg cL mOk false Dir.N (fun j => if j = 1 then Dir.R else Dir.N) (by
          rw [hst]; exact g1Mstep_hdr_false (fun i => InTape.read (cL.inputs i)) cL.work.cell (by rw [hread1]; exact hb))]
  · intro hb
    rw [hlast, g1M_stepCfg cL mRej false Dir.N (fun _ => Dir.N) (by
          rw [hst]; exact g1Mstep_hdr_none (fun i => InTape.read (cL.inputs i)) cL.work.cell (by rw [hread1]; exact hb))]
  · intro hb
    rw [hlast, g1M_stepCfg cL mOk false Dir.N (fun j => if j = 1 then Dir.R else Dir.N) (by
          rw [hst]; exact g1Mstep_hdr_false (fun i => InTape.read (cL.inputs i)) cL.work.cell (by rw [hread1]; exact hb))]
    show InTape.move (cL.inputs 1) Dir.R = ⟨w, (takeUnary w).1 + 1⟩
    rw [hi1]; rfl

/-- **The all-`true` reject path.**  When the witness has no terminating `false`
the header halts in the reject state and never accepts. -/
theorem g1M_reject_all_true (x w : BinStr) (hb : w[(takeUnary w).1]? = none) :
    g1M.isHalt (hdrRunP x w).state = true ∧ g1M.accept (hdrRunP x w).state = false := by
  obtain ⟨_, _, hrej, _⟩ := g1M_hdr_run x w
  have hs : (hdrRunP x w).state = mRej := hrej hb
  refine ⟨?_, ?_⟩
  · rw [hs]; rfl
  · rw [hs]; rfl


/-! ### The composite machine is absorbing -/

theorem g1Mstep_36 (σ : Fin 2 → Option Bool) (w : Bool) :
    (g1Mstep (36 : Fin 42) σ w).1 = 36 := rfl

theorem g1Mstep_37 (σ : Fin 2 → Option Bool) (w : Bool) :
    (g1Mstep (37 : Fin 42) σ w).1 = 37 := rfl

theorem g1M_absorbing : Absorbing g1M := by
  intro q σ w hq
  simp only [g1M, decide_eq_true_eq] at hq
  rcases hq with h | h | h
  · have hq2 : q = mRej := Fin.ext (by rw [h]; rfl)
    rw [hq2]; show (g1Mstep mRej σ w).1 = mRej; rfl
  · have hq36 : q = (36 : Fin 42) := Fin.ext (by rw [h]; rfl)
    rw [hq36]; exact g1Mstep_36 σ w
  · have hq37 : q = (37 : Fin 42) := Fin.ext (by rw [h]; rfl)
    rw [hq37]; exact g1Mstep_37 σ w

/-! ### The `G1` clean-run target

`G1CleanTarget M` (defined in `PVNP/GateValidate.lean`) is the clean-run
obligation for the `G1` phase machine: on input `(x, w)`, `M` runs in polynomial
time, halts for the first time with verdict `G1 x w`, and leaves a clean
configuration (all work cells `false`, all input heads at `0`).  It is stated as
`CleanRun M len2 (fun a => G1 (a 0) (a 1))`. -/

/-! ### What is proved here, and the exact remaining gap

A complete `G1` machine would be `seqM g1M (rewindEraseM k)` for a suitable `k`,
or `g1M` followed by a fixed linear rewind/erase.  The pieces assembled in this
file are:

* `g1HoM` and `g1HoM_run` — the handoff phase, with its exact run: from the
  header's end tape it doubles the unary budget into `restWork L []` (`Agree`)
  in `2*L + 4 + hoRSteps L 0 + 3` steps, leaving the input tapes untouched.
  This is the handoff gap recorded at the end of `PVNP/GateG1Parse.lean`.
* `g1M` — the single `Machine 2` realising header → handoff → parse on one state
  space, and `g1M_absorbing`.
* `g1M_hdr_run` — its header phase (`L + 1` steps, `L = (takeUnary w).1`,
  ending in `mOk` on a terminated header and `mRej` otherwise).
* `g1M_reject_all_true` — the all-`true` reject path: `mRej` halts and rejects.

The two remaining obligations, stated precisely:

1. **Handoff → parse inside `g1M`.**  From `hdrRunP x w` with a terminated header
   (`w[L]? = some false`), the composite runs the handoff and then the parse.
   The handoff sub-run agrees with `g1HoM` on every state except `hdon` (embedded
   `17`, the bridge into the parse start `sP0`, embedded `22`); the missing
   lemma is that `g1HoM` does not visit `hdon` before its final step (a
   first-halt / state-range fact), which then gives, via `run_agree`,
       accept (run g1M (hdrSteps + hoSteps + parseSteps) start) = G1 x w.
   The non-reject, non-accept parts (state, inputs, work `Agree` at the parse
   start) are already isolated in `g1HoM_run` and `g1ParseM_run_after_header_G1`.

2. **Cleanup and the polynomial bound.**  `rewindEraseM_cleanCfg` supplies the
   linear rewind-and-erase from an all-`false` work tape and bounded input
   positions (`counterMachine_first` gives its first-halt).  The remaining work
   is (a) erasing the parse phase's leftover budget to all-`false` and (b) the
   quadratic-in-`L` time bound `2*L + 4 + hoRSteps L 0 + 3 ≤ c * (len2 args + 1)^deg`
   (this project is Mathlib-free, so no `nlinarith`/`ring` is available and the
   bound must be proved by induction).  With those, `G1CleanTarget (seqM g1M …)`
   follows by `CleanRun.comp`.

Neither obligation is faked: `G1CleanTarget` is stated, and the sub-results it
needs are proved above. -/


/-! ### Axiom footprints -/

#print axioms g1HoM_absorbing
#print axioms hoRound
#print axioms hoLoop
#print axioms ho_finalize
#print axioms g1HoM_run
#print axioms g1M_absorbing
#print axioms g1M_hdr_run
#print axioms g1M_reject_all_true

end PVNP
