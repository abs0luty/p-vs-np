/-
Explicit machine phases for the local MCSP check.

`PVNP/RestOKParse.lean` isolates the local-check obligation

  `RestOKLocalClean Ml := CleanRun Ml len2 (fun a => restOKLocalFn (a 0) (a 1))`

and states its exact invariant `localCheck_eq_forall`: a passing run must confirm,
for every block `a < 2^n` and every gate `j < gs.length`, that the table bit at
`a * M + j` equals the gate equation on the earlier bits of block `a`
(`localIterOK`), and that the output bit `outOK` holds.  The gate list `gs` and
the table both sit on the witness tape `w = encNat L ++ encC C ++ table`.

The full `Machine 2` for `restOKLocalFn` must decode `x`, parse `C` out of `w`,
random-access the table, evaluate every gate on every block, and finally return
the work tape and both input heads to a clean state.  That composite machine is
not built here; this file delivers the reusable, fully verified *phases* that the
composition needs and pins each of them down by an exact run lemma.

What is proved here (unconditionally, no `sorry` / `axiom` / `native_decide`)
------------------------------------------------------------------------------
* `seekM` — the random-access primitive of phase (a): it advances the work head
  across a unary counter (a run of `true`s to the right of the head), landing on
  the terminating `false`.  `seekM_run` gives the exact final work tape.
* `clearM` — the rewind/erase primitive of phase (d): it overwrites a run of
  `true`s with `false` and halts on the terminating `false`.
  `clearM_run` is exact and `clearM_allFalse` shows the erased region is
  semantically blank (`Tape.AllFalse`), which is precisely the `CleanCfg`
  requirement at a phase handoff.
* `eqCleanM` — the atomic comparator of phase (b): a *clean* machine that reads
  the first bit of each input tape and accepts exactly when they are equal.
  `eqCleanM_cleanRun` proves `CleanRun eqCleanM len2 (fun a => decide (bitOf (a 0) 0 = bitOf (a 1) 0))`
  — a genuine `CleanRun`, with both input heads never moved and the work tape
  left blank, so it composes directly with `seqM`.
* `eqCleanM_decides_localIterOK` / `eqCleanM_decides_outOK` — the exact bridge
  from this atomic machine to the specification predicates: if tape `0`'s first
  bit is the table bit and tape `1`'s first bit is the gate-equation (resp.
  output-equation) value, then `eqCleanM` accepts iff `localIterOK` (resp.
  `outOK`) holds.

Remaining gap
-------------
The composite `restOKLocalFn` machine is *not* constructed.  Concretely it would
need, none of which is formalised here:
  1. a decoder that recovers `(n, s, tt)` from tape `0` and `(L, C, table)` from
     tape `1`, including the gate-evaluation order `gs = (ofCircuit C).gates`;
  2. a multiplication/positioning phase that turns the unary block and gate
     indices `a`, `j` into the table offset `a * M + j` and seeks the witness
     head there (the unary-counter arithmetic `a * M + j`, not just the seek);
  3. a gate evaluator that, given the gate code `gs[j]` and the earlier block
     bits, computes `Gate.eval ((valBlock table M a).take j) (assignOf n a)
     (gs.getD j _)` on the work tape (child lookups require counted left-moves);
  4. the two nested loops `a < 2^n`, `j < M`, with the `outOK` check at the end
     of each block, staged through the counter machines of this file;
  5. a global cleanup that returns *both* directions of the work tape to `false`
     and both input heads to `0` (the single-run `clearM` cleans one region).
The atomic comparator (`eqCleanM`) and the two work-tape primitives are the
parts that are genuinely finished, exactly and unconditionally.

No `sorry`, no `axiom`, no `native_decide`; imports are `PVNP.RestOKParse`.
-/
import PVNP.RestOKParse

namespace PVNP

open Tseitin

/-! ## A work-tape rewind primitive: advance across a unary counter

`work = ⟨L, true, replicate k true ++ false :: R⟩` puts the head on the first
`true` of a run of `k + 1` `true`s followed by a `false`.  `seekM` walks right
across the run, writing each `true` back (it is a read, not an erase), and
halts on the first `false`.  This is the reusable "position the work head by a
unary count" step: given the count written as a unary run, the head advances
exactly across it. -/

/-- Transition of the seek machine: `0` scans, `1` halts. -/
def seekStep (q : Fin 2) (w : Bool) : Fin 2 × Bool × Dir × (Fin 2 → Dir) :=
  if q = (0 : Fin 2) then
    if w then (0, true, Dir.R, fun _ => Dir.N)
    else (1, false, Dir.N, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

/-- The work-tape seek machine.  It never reads or moves an input head. -/
abbrev seekM : Machine 2 where
  Q      := 2
  start  := 0
  isHalt q := decide (q = (1 : Fin 2))
  accept _ := true
  step q _ w := seekStep q w

theorem seekStep_scan (w : Bool) (hw : w = true) :
    seekStep (0 : Fin 2) w = (0, true, Dir.R, fun _ => Dir.N) := by
  subst hw; simp [seekStep]

theorem seekStep_halt (w : Bool) (hw : w = false) :
    seekStep (0 : Fin 2) w = (1, false, Dir.N, fun _ => Dir.N) := by
  subst hw; simp [seekStep]

theorem seekStep_one (w : Bool) :
    seekStep (1 : Fin 2) w = (1, false, Dir.N, fun _ => Dir.N) := by
  simp [seekStep]

/-- The scanning configuration: state `0`, head on the first `true` of the run. -/
def seekS (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) : Config 2 seekM :=
  { state := 0, inputs := ι, work := ⟨L, true, List.replicate k true ++ false :: R⟩ }

/-- The configuration that has just stepped onto the terminating `false`. -/
def seekF (ι : Fin 2 → InTape) (L R : List Bool) : Config 2 seekM :=
  { state := 0, inputs := ι, work := ⟨L, false, R⟩ }

/-- The halted configuration. -/
def seekH (ι : Fin 2 → InTape) (L R : List Bool) : Config 2 seekM :=
  { state := 1, inputs := ι, work := ⟨L, false, R⟩ }

/-- The target of the seek run. -/
def seekTarget (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) : Config 2 seekM :=
  { state := 1, inputs := ι,
    work := ⟨List.replicate (k + 1) true ++ L, false, R⟩ }

theorem seekM_step_succ (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) :
    stepCfg seekM (seekS ι L R (k + 1)) = seekS ι (true :: L) R k := by
  simp [seekS, stepCfg, seekM, seekStep, Tape.write, Tape.move, Tape.moveR,
    InTape.move, List.replicate_succ]

theorem seekM_step_zero (ι : Fin 2 → InTape) (L R : List Bool) :
    stepCfg seekM (seekS ι L R 0) = seekF ι (true :: L) R := by
  simp [seekS, seekF, stepCfg, seekM, seekStep, Tape.write, Tape.move, Tape.moveR,
    InTape.move, List.replicate_zero]

theorem seekM_step_halt (ι : Fin 2 → InTape) (L R : List Bool) :
    stepCfg seekM (seekF ι L R) = seekH ι L R := by
  simp [seekF, seekH, stepCfg, seekM, seekStep, Tape.write, Tape.move, InTape.move]

/-- **Exact run of the seek machine.**  From the scanning configuration with a
run of `k + 1` `true`s, after `k + 2` steps the machine is halted with the head
on the terminating `false`, all `true`s preserved to the left, and the input
tapes unchanged. -/
theorem seekM_run (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) :
    run seekM (k + 2) (seekS ι L R k) = seekTarget ι L R k := by
  induction k generalizing L with
  | zero =>
      show run seekM (0 + 2) (seekS ι L R 0) = seekTarget ι L R 0
      rw [show 0 + 2 = 1 + 1 from rfl, run_add]
      show run seekM 1 (run seekM 1 (seekS ι L R 0)) = seekTarget ι L R 0
      rw [show run seekM 1 (seekS ι L R 0) = stepCfg seekM (seekS ι L R 0) from rfl,
        seekM_step_zero]
      rw [show run seekM 1 (seekF ι (true :: L) R) = stepCfg seekM (seekF ι (true :: L) R) from rfl,
        seekM_step_halt]
      show seekH ι (true :: L) R = seekTarget ι L R 0
      simp [seekH, seekTarget, List.replicate_succ]
  | succ k ih =>
      show run seekM ((k + 1) + 2) (seekS ι L R (k + 1)) = seekTarget ι L R (k + 1)
      rw [show (k + 1) + 2 = 1 + (k + 2) by omega, run_add]
      rw [show run seekM 1 (seekS ι L R (k + 1)) = stepCfg seekM (seekS ι L R (k + 1)) from rfl,
        seekM_step_succ]
      rw [ih (true :: L)]
      show seekTarget ι (true :: L) R k = seekTarget ι L R (k + 1)
      simp only [seekTarget]
      have hrep : List.replicate (k + 1 + 1) true = List.replicate (k + 1) true ++ [true] :=
        List.replicate_succ' (n := k + 1) (a := true)
      rw [hrep, List.append_assoc, List.singleton_append]

/-- The seek run is halting. -/
theorem seekM_halt (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) :
    seekM.isHalt (run seekM (k + 2) (seekS ι L R k)).state = true := by
  rw [seekM_run]; rfl

/-- The seek run leaves the input tapes untouched (all input heads stay put). -/
theorem seekM_inputs (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) :
    (run seekM (k + 2) (seekS ι L R k)).inputs = ι := by
  rw [seekM_run]; rfl

theorem seekM_absorbing : Absorbing seekM := by
  intro q σ w hq
  have hq1 : q = (1 : Fin 2) := by
    have := hq; unfold seekM at this; exact of_decide_eq_true this
  subst hq1
  show (seekStep (1 : Fin 2) w).1 = 1
  rw [seekStep_one]

/-! ## A work-tape erase primitive: clear a unary run to the right

`clearM` overwrites a run of `true`s with `false` (walking right) and halts on
the terminating `false`.  It is the single-region cleanup used at a phase
handoff: when every other cell is already `false`, the result satisfies
`Tape.AllFalse`, i.e. the work-tape half of `CleanCfg`. -/

/-- Transition of the erase machine: `0` scans, `1` halts. -/
def clearStep (q : Fin 2) (w : Bool) : Fin 2 × Bool × Dir × (Fin 2 → Dir) :=
  if q = (0 : Fin 2) then
    if w then (0, false, Dir.R, fun _ => Dir.N)
    else (1, false, Dir.N, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

/-- The work-tape erase machine. -/
abbrev clearM : Machine 2 where
  Q      := 2
  start  := 0
  isHalt q := decide (q = (1 : Fin 2))
  accept _ := true
  step q _ w := clearStep q w

theorem clearStep_scan (w : Bool) (hw : w = true) :
    clearStep (0 : Fin 2) w = (0, false, Dir.R, fun _ => Dir.N) := by
  subst hw; simp [clearStep]

theorem clearStep_halt (w : Bool) (hw : w = false) :
    clearStep (0 : Fin 2) w = (1, false, Dir.N, fun _ => Dir.N) := by
  subst hw; simp [clearStep]

theorem clearStep_one (w : Bool) :
    clearStep (1 : Fin 2) w = (1, false, Dir.N, fun _ => Dir.N) := by
  simp [clearStep]

/-- The clearing configuration: state `0`, head on the first `true` of the run. -/
def clearS (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) : Config 2 clearM :=
  { state := 0, inputs := ι, work := ⟨L, true, List.replicate k true ++ false :: R⟩ }

/-- The configuration that has stepped onto the terminating `false`. -/
def clearF (ι : Fin 2 → InTape) (L R : List Bool) : Config 2 clearM :=
  { state := 0, inputs := ι, work := ⟨L, false, R⟩ }

/-- The halted configuration. -/
def clearH (ι : Fin 2 → InTape) (L R : List Bool) : Config 2 clearM :=
  { state := 1, inputs := ι, work := ⟨L, false, R⟩ }

/-- The target of the erase run. -/
def clearTarget (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) : Config 2 clearM :=
  { state := 1, inputs := ι,
    work := ⟨List.replicate (k + 1) false ++ L, false, R⟩ }

theorem clearM_step_succ (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) :
    stepCfg clearM (clearS ι L R (k + 1)) = clearS ι (false :: L) R k := by
  simp [clearS, stepCfg, clearM, clearStep, Tape.write, Tape.move, Tape.moveR,
    InTape.move, List.replicate_succ]

theorem clearM_step_zero (ι : Fin 2 → InTape) (L R : List Bool) :
    stepCfg clearM (clearS ι L R 0) = clearF ι (false :: L) R := by
  simp [clearS, clearF, stepCfg, clearM, clearStep, Tape.write, Tape.move, Tape.moveR,
    InTape.move, List.replicate_zero]

theorem clearM_step_halt (ι : Fin 2 → InTape) (L R : List Bool) :
    stepCfg clearM (clearF ι L R) = clearH ι L R := by
  simp [clearF, clearH, stepCfg, clearM, clearStep, Tape.write, Tape.move, InTape.move]

/-- **Exact run of the erase machine.**  From the clearing configuration with a
run of `k + 1` `true`s, after `k + 2` steps the machine is halted with the run
overwritten by `false`s, the head on the terminating `false`, and the input
tapes unchanged. -/
theorem clearM_run (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) :
    run clearM (k + 2) (clearS ι L R k) = clearTarget ι L R k := by
  induction k generalizing L with
  | zero =>
      show run clearM (0 + 2) (clearS ι L R 0) = clearTarget ι L R 0
      rw [show 0 + 2 = 1 + 1 from rfl, run_add]
      show run clearM 1 (run clearM 1 (clearS ι L R 0)) = clearTarget ι L R 0
      rw [show run clearM 1 (clearS ι L R 0) = stepCfg clearM (clearS ι L R 0) from rfl,
        clearM_step_zero]
      rw [show run clearM 1 (clearF ι (false :: L) R)
            = stepCfg clearM (clearF ι (false :: L) R) from rfl, clearM_step_halt]
      show clearH ι (false :: L) R = clearTarget ι L R 0
      simp [clearH, clearTarget, List.replicate_succ]
  | succ k ih =>
      show run clearM ((k + 1) + 2) (clearS ι L R (k + 1)) = clearTarget ι L R (k + 1)
      rw [show (k + 1) + 2 = 1 + (k + 2) by omega, run_add]
      rw [show run clearM 1 (clearS ι L R (k + 1)) = stepCfg clearM (clearS ι L R (k + 1)) from rfl,
        clearM_step_succ]
      rw [ih (false :: L)]
      show clearTarget ι (false :: L) R k = clearTarget ι L R (k + 1)
      simp only [clearTarget]
      have hrep : List.replicate (k + 1 + 1) false = List.replicate (k + 1) false ++ [false] :=
        List.replicate_succ' (n := k + 1) (a := false)
      rw [hrep, List.append_assoc, List.singleton_append]

/-- The erase run is halting. -/
theorem clearM_halt (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) :
    clearM.isHalt (run clearM (k + 2) (clearS ι L R k)).state = true := by
  rw [clearM_run]; simp [clearTarget, clearM]

/-- The erase run leaves the input tapes untouched. -/
theorem clearM_inputs (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat) :
    (run clearM (k + 2) (clearS ι L R k)).inputs = ι := by
  rw [clearM_run]; simp [clearTarget]

/-- **The erased region is semantically blank.**  If the surrounding stored
cells are all `false`, the halted work tape satisfies `Tape.AllFalse` — the
work-tape half of `CleanCfg`.  This is the cleanup guarantee that lets an erase
phase hand its result to the next clean-run component. -/
theorem clearM_allFalse (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat)
    (hL : ∀ b ∈ L, b = false) (hR : ∀ b ∈ R, b = false) :
    Tape.AllFalse (run clearM (k + 2) (clearS ι L R k)).work := by
  rw [clearM_run]
  simp only [clearTarget]
  refine ⟨rfl, ?_, ?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact (List.mem_replicate.mp hb).2
    · exact hL b hb
  · exact hR

/-- **A clean handoff after erasing.**  If the surrounding stored cells are all
`false` and the input heads are at `0`, the halted erase run is a `CleanCfg` —
the exact state a `CleanRun` component must leave behind. -/
theorem clearM_cleanCfg (ι : Fin 2 → InTape) (L R : List Bool) (k : Nat)
    (hL : ∀ b ∈ L, b = false) (hR : ∀ b ∈ R, b = false)
    (hpos : ∀ i, (ι i).pos = 0) :
    CleanCfg (run clearM (k + 2) (clearS ι L R k)) := by
  refine ⟨clearM_allFalse ι L R k hL hR, ?_⟩
  intro i
  rw [clearM_inputs]
  exact hpos i

theorem clearM_absorbing : Absorbing clearM := by
  intro q σ w hq
  have hq1 : q = (1 : Fin 2) := by
    have := hq; unfold clearM at this; exact of_decide_eq_true this
  subst hq1
  show (clearStep (1 : Fin 2) w).1 = 1
  rw [clearStep_one]

/-! ## The atomic comparator: two single-bit input tapes

`eqCleanM` reads the first bit of each input tape and accepts exactly when they
are equal.  It never moves a head and never writes a `true`, so from `startCfg`
it is *clean*: both input heads stay at `0` and the work tape stays blank.
This is the atomic "compare the stored table bit with the evaluated gate bit"
step of phase (b), packaged as a `CleanRun`. -/

/-- Transition of the comparator.  `0` reads, `1` accepts, `2` rejects. -/
def eqStep (q : Fin 3) (σ : Fin 2 → Option Bool) : Fin 3 × Bool × Dir × (Fin 2 → Dir) :=
  if q = (0 : Fin 3) then
    if (σ 0).getD false = (σ 1).getD false then
      (1, false, Dir.N, fun _ => Dir.N)
    else
      (2, false, Dir.N, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

/-- The single-bit comparator machine. -/
abbrev eqCleanM : Machine 2 where
  Q      := 3
  start  := 0
  isHalt q := decide (q = (1 : Fin 3) ∨ q = (2 : Fin 3))
  accept q := decide (q = (1 : Fin 3))
  step q σ _ := eqStep q σ

theorem eqCleanM_absorbing : Absorbing eqCleanM := by
  intro q σ w hq
  have hq' : q = (1 : Fin 3) ∨ q = (2 : Fin 3) := by
    have := hq; unfold eqCleanM at this; exact of_decide_eq_true this
  rcases hq' with h | h
  · subst h; show (eqStep (1 : Fin 3) σ).1 = 1; simp [eqStep]
  · subst h; show (eqStep (2 : Fin 3) σ).1 = 2; simp [eqStep]

/-- The target of the comparator's single step. -/
def eqTarget (a0 a1 : BinStr) : Config 2 eqCleanM :=
  { state := (if bitOf a0 0 = bitOf a1 0 then (1 : Fin 3) else (2 : Fin 3)),
    inputs := (fun i => ⟨tpair a0 a1 i, 0⟩),
    work := Tape.blank }

/-- **One step of the comparator.**  From `startCfg` the machine reads the two
head bits, moves into accept/reject, does not move a head and does not write. -/
theorem eqCleanM_run1 (a0 a1 : BinStr) :
    run eqCleanM 1 (startCfg eqCleanM (tpair a0 a1)) = eqTarget a0 a1 := by
  show stepCfg eqCleanM (startCfg eqCleanM (tpair a0 a1)) = eqTarget a0 a1
  by_cases hc : a0[0]?.getD false = a1[0]?.getD false
  · simp [eqTarget, stepCfg, eqCleanM, eqStep, startCfg, Tape.write, Tape.move,
      InTape.move, InTape.read, tpair, bitOf, hc, Tape.blank]
  · simp [eqTarget, stepCfg, eqCleanM, eqStep, startCfg, Tape.write, Tape.move,
      InTape.move, InTape.read, tpair, bitOf, hc, Tape.blank]

/-- **Correctness of the comparator.**  It accepts exactly when the first bits
of the two tapes are equal. -/
theorem eqCleanM_accept_run (a0 a1 : BinStr) :
    eqCleanM.accept (run eqCleanM 1 (startCfg eqCleanM (tpair a0 a1))).state
      = decide (bitOf a0 0 = bitOf a1 0) := by
  rw [eqCleanM_run1]
  simp only [eqTarget]
  by_cases h : bitOf a0 0 = bitOf a1 0 <;> simp [h]

/-- The comparator halts after its single step. -/
theorem eqCleanM_halt_run (a0 a1 : BinStr) :
    eqCleanM.isHalt (run eqCleanM 1 (startCfg eqCleanM (tpair a0 a1))).state = true := by
  rw [eqCleanM_run1]
  simp only [eqTarget]
  by_cases h : bitOf a0 0 = bitOf a1 0 <;> simp [h]

/-- **The comparator is a clean run.**  It decides first-bit equality within one
step, leaves both input heads at `0` and the work tape blank. -/
theorem eqCleanM_cleanRun :
    CleanRun eqCleanM len2
      (fun a : Fin 2 → BinStr => decide (bitOf (a 0) 0 = bitOf (a 1) 0)) := by
  refine ⟨0, 1, eqCleanM_absorbing, ?_⟩
  intro args
  refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩
  · -- time bound: 1 ≤ 1 * (len2 args + 1) ^ 0
    simp
  · -- halts
    have := eqCleanM_halt_run (args 0) (args 1)
    rw [← tpair_eta args]; exact this
  · -- verdict
    have := eqCleanM_accept_run (args 0) (args 1)
    rw [← tpair_eta args]; exact this
  · -- first halts at step 1
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    show eqCleanM.isHalt (startCfg eqCleanM args).state = false
    show eqCleanM.isHalt (0 : Fin 3) = false
    decide
  · -- clean
    have h : run eqCleanM 1 (startCfg eqCleanM (tpair (args 0) (args 1)))
        = eqTarget (args 0) (args 1) := eqCleanM_run1 (args 0) (args 1)
    rw [← tpair_eta args, h]
    refine ⟨Tape.allFalse_blank, ?_⟩
    intro i
    simp [eqTarget]

/-! ## The bridges to the specification predicates

The local check reads one table bit and compares it with a gate equation
(`localIterOK`) or with the output bit (`outOK`).  `eqCleanM` is exactly that
comparison once the two bits are staged as the first bits of the two input
tapes.  These two lemmas are the machine-level form of the per-gate and
per-block obligations recorded by `localCheck_eq_forall`. -/

/-- Boolean `==` is `decide` of equality, so the comparator's `decide` verdict
matches the `==` used in the specifications. -/
theorem bool_beq_eq_decide (x y : Bool) : (x == y) = decide (x = y) := by
  cases x <;> cases y <;> rfl

/-- **The comparator decides `localIterOK`.**  If tape `0`'s first bit is the
stored table value at `a * M + j` and tape `1`'s first bit is the gate equation
on the earlier bits of block `a`, then `eqCleanM` accepts iff `localIterOK`
holds. -/
theorem eqCleanM_decides_localIterOK (n : Nat) (gs : List Gate) (table : BinStr)
    (a j : Nat) (a0 a1 : BinStr)
    (h0 : bitOf a0 0 = (valBlock table gs.length a).getD j false)
    (h1 : bitOf a1 0
            = Gate.eval ((valBlock table gs.length a).take j) (assignOf n a)
                (gs.getD j (Gate.const false))) :
    eqCleanM.accept (run eqCleanM 1 (startCfg eqCleanM (tpair a0 a1))).state
      = localIterOK n gs table a j := by
  rw [eqCleanM_accept_run, h0, h1]
  show decide (_ = _) = _
  unfold localIterOK
  rw [bool_beq_eq_decide]

/-- **The comparator decides `outOK`.**  If tape `0`'s first bit is the stored
output value of block `a` and tape `1`'s first bit is the truth-table bit for
its assignment, then `eqCleanM` accepts iff `outOK` holds. -/
theorem eqCleanM_decides_outOK (n : Nat) (gs : List Gate) (table tt : BinStr)
    (a : Nat) (a0 a1 : BinStr)
    (h0 : bitOf a0 0 = (valBlock table gs.length a).getD (gs.length - 1) false)
    (h1 : bitOf a1 0 = bitOf tt (numOf n (assignOf n a))) :
    eqCleanM.accept (run eqCleanM 1 (startCfg eqCleanM (tpair a0 a1))).state
      = outOK n gs table tt a := by
  rw [eqCleanM_accept_run, h0, h1]
  show decide (_ = _) = _
  unfold outOK
  rw [bool_beq_eq_decide]

/-! ## The residual composite obligation, stated precisely

The composite local-check machine is the object this file does not build.  Its
existence is recorded as a `Prop` so the remaining work is a single named
statement, not an axiom and not a `sorry`.  `RestOKLocalClean` unfolds to exactly
this shape (`CleanRun` on `restOKLocalFn`). -/

/-- The composite local-check machine obligation: a clean `Machine 2` deciding
`restOKLocalFn`.  This is the statement whose construction is deferred; the
phases above are the verified parts it is assembled from. -/
def LocalCheckMachineExists : Prop := ∃ Ml : Machine 2, RestOKLocalClean Ml

/-- The obligation is exactly "the local stage is a clean run". -/
theorem localCheckMachineExists_iff :
    LocalCheckMachineExists ↔ ∃ Ml : Machine 2,
      CleanRun Ml len2 (fun a : Fin 2 → BinStr => restOKLocalFn (a 0) (a 1)) :=
  Iff.rfl

/-! ### Axiom footprints -/

#print axioms seekM_run
#print axioms seekM_inputs
#print axioms seekM_absorbing
#print axioms clearM_run
#print axioms clearM_allFalse
#print axioms clearM_cleanCfg
#print axioms clearM_absorbing
#print axioms eqCleanM_absorbing
#print axioms eqCleanM_cleanRun
#print axioms eqCleanM_decides_localIterOK
#print axioms eqCleanM_decides_outOK
#print axioms localCheckMachineExists_iff

end PVNP
