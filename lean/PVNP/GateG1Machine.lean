/-
Building blocks toward the `G1` phase machine.

This file develops:
* a remainder-only parser `parseGo` (the same recursion as `parseC`, without
  carrying the parsed circuit), and its exact agreement with `parseC`;
* the rewrite of `G1` in terms of `parseGo`;
* the *frames/depth algorithm* `St`/`step` — the exact arity-frame + depth-budget
  algorithm a tape machine runs — and its full correctness against `parseGo`
  (`step_parse_lemma`, `framesDecide`, `G1_eq_step`);
* a verified unary-header phase machine `g1HdrM` that consumes the witness
  header `takeUnary` on input tape `1`, records the unary count on the work
  tape, consumes the terminating `false`, and rejects an unterminated header;
* the precise remaining obligation: the *tape encoding* realizing `St`/`step`
  on the zipper work tape (the multi-step macros documented below), together
  with the `CleanRun` assembly over `g1HdrM` and `rewindEraseM`.

No `sorry`, no `axiom`, no `native_decide`.
-/
import PVNP.GateG1
import PVNP.GateRewind
import PVNP.GateMachine

namespace PVNP

open Tseitin

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## `parseGo`: the remainder-only parser

`parseC` threads the parsed circuit `C` through its recursion; every decision
it makes (success/failure and the remainder) is independent of `C`.  The parser
below drops `C` and returns only the remainder, which is exactly what a
left-to-right machine must track.  `parseGo_eq_snd` proves the agreement.
-/

/-- The remainder returned by a successful `parseC`, as a standalone parser. -/
def parseGo : Nat → BinStr → Option BinStr
  | 0, _ => none
  | f + 1, [] => none
  | _ + 1, false :: rest => some (takeUnary rest).2
  | f + 1, true :: false :: rest => parseGo f rest
  | f + 1, true :: true :: false :: rest =>
      match parseGo f rest with
      | none => none
      | some r1 => parseGo f r1
  | f + 1, true :: true :: true :: rest =>
      match parseGo f rest with
      | none => none
      | some r1 => parseGo f r1
  | _ + 1, true :: [] => none
  | _ + 1, true :: true :: [] => none

/-- `parseGo` is the second projection of `parseC`. -/
theorem parseGo_eq_snd : ∀ (F : Nat) (bs : BinStr),
    parseGo F bs = (parseC F bs).map Prod.snd := by
  intro F
  induction F with
  | zero => intro bs; rfl
  | succ f ih =>
      intro bs
      cases bs with
      | nil => rfl
      | cons b rest =>
          cases b with
          | false => rfl
          | true =>
              cases rest with
              | nil => rfl
              | cons b2 rest2 =>
                  cases b2 with
                  | false =>
                      simp only [parseGo, parseC]
                      cases h : parseC f rest2 with
                      | none => rw [ih rest2, h]
                      | some q => obtain ⟨a, r⟩ := q; rw [ih rest2, h]; rfl
                  | true =>
                      cases rest2 with
                      | nil => rfl
                      | cons b3 rest3 =>
                          cases b3 with
                          | false =>
                              simp only [parseGo, parseC]
                              cases h : parseC f rest3 with
                              | none => rw [ih rest3, h]; rfl
                              | some q =>
                                  obtain ⟨a, r1⟩ := q
                                  rw [ih rest3, h]
                                  simp only [Option.map]
                                  rw [ih r1]
                                  cases h2 : parseC f r1 with
                                  | none => rfl
                                  | some q2 => obtain ⟨b, r2⟩ := q2; rfl
                          | true =>
                              simp only [parseGo, parseC]
                              cases h : parseC f rest3 with
                              | none => rw [ih rest3, h]; rfl
                              | some q =>
                                  obtain ⟨a, r1⟩ := q
                                  rw [ih rest3, h]
                                  simp only [Option.map]
                                  rw [ih r1]
                                  cases h2 : parseC f r1 with
                                  | none => rfl
                                  | some q2 => obtain ⟨b, r2⟩ := q2; rfl

/-- `parseGo` succeeds exactly when `parseC` does. -/
theorem parseGo_some_iff (F : Nat) (bs : BinStr) :
    (parseGo F bs).isSome = (parseC F bs).isSome := by
  rw [parseGo_eq_snd]
  cases parseC F bs with
  | none => rfl
  | some q => rfl

/-- **`G1` as a `parseGo` decision.** -/
theorem G1_eq_parseGo (x w : BinStr) :
    G1 x w = (parseGo ((takeUnary w).1 + 1) (takeUnary w).2).isSome := by
  rw [G1_eq_parseC, parseGo_some_iff]

/-! ## The frames/depth algorithm

`St`/`step` are the exact algorithm the physical machine runs, lifted to a pure
state: `parse bs frames` is reading the next token of `bs` with `frames` the open
gates (`true` = the gate still owes a second child), and `compl frames rr`
resumes after a child completed, with remainder `rr`.  A gate may be entered only
while `frames.length < L` (depth budget `L`, matching `parseC`'s fuel `L + 1`);
a leaf accepts on the spot with the permissive `takeUnary` remainder (prefix
acceptance, trailing bits ignored, runaway `inp` index accepted).

`step_parse_lemma` is the generalized correctness invariant (the state
`(bs, frames)` parses exactly `parseGo (L + 1 - frames.length) bs` and then
resumes `compl frames`), and `framesDecide` is the top-level consequence: the
algorithm decides `parseGo (L+1) block`.  `G1_eq_step` composes this with
`G1_eq_parseGo`.
-/

theorem parseGo_suffix_len {F : Nat} {bs : BinStr} {r : BinStr}
    (h : parseGo F bs = some r) : r.length ≤ bs.length := by
  rw [parseGo_eq_snd] at h
  cases hc : parseC F bs with
  | none => rw [hc] at h; simp at h
  | some q =>
      obtain ⟨C, r'⟩ := q
      rw [hc] at h
      simp only [Option.map, Option.some.injEq] at h
      subst h
      exact RawParse_suffix_len (parseC_some_raw F bs C r' hc)

inductive St where
  | parse (bs : BinStr) (frames : List Bool)
  | compl (frames : List Bool) (rr : BinStr)

def step : Nat → St → Bool
  | L, .parse [] _ => false
  | L, .parse (false :: rest) frames => step L (.compl frames (takeUnary rest).2)
  | L, .parse [true] _ => false
  | L, .parse (true :: false :: rest) frames =>
      if frames.length < L then step L (.parse rest (false :: frames)) else false
  | L, .parse (true :: true :: []) _ => false
  | L, .parse (true :: true :: false :: rest) frames =>
      if frames.length < L then step L (.parse rest (true :: frames)) else false
  | L, .parse (true :: true :: true :: rest) frames =>
      if frames.length < L then step L (.parse rest (true :: frames)) else false
  | L, .compl [] _ => true
  | L, .compl (true :: rest) rr => step L (.parse rr (false :: rest))
  | L, .compl (false :: rest) rr => step L (.compl rest rr)
termination_by L s => match s with
  | .parse bs frames => (bs.length, frames.length)
  | .compl frames rr => (rr.length, frames.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals (first | (have h := takeUnary_len_le rest; omega) | omega)

example (L : Nat) (frames : List Bool) : step L (.parse [] frames) = false := by
  simp only [step]

example (L : Nat) (rest : List Bool) (frames : List Bool) :
    step L (.parse (false :: rest) frames) = step L (.compl frames (takeUnary rest).2) := by
  simp only [step]

example (L : Nat) (frames : List Bool) :
    step L (.compl [] frames) = true := by
  simp only [step]

example (L : Nat) (rest : List Bool) (rr : BinStr) :
    step L (.compl (true :: rest) rr) = step L (.parse rr (false :: rest)) := by
  simp only [step]

example (L : Nat) (rest : List Bool) (rr : BinStr) :
    step L (.compl (false :: rest) rr) = step L (.compl rest rr) := by
  simp only [step]

theorem step_compl_true (L : Nat) (rest : List Bool) (rr : BinStr) :
    step L (.compl (true :: rest) rr) = step L (.parse rr (false :: rest)) := by
  simp only [step]

theorem step_compl_false (L : Nat) (rest : List Bool) (rr : BinStr) :
    step L (.compl (false :: rest) rr) = step L (.compl rest rr) := by
  simp only [step]

theorem step_compl_nil (L : Nat) (rr : BinStr) : step L (.compl [] rr) = true := by
  simp only [step]

theorem len_false_frames (L : Nat) (frames : List Bool) :
    L + 1 - (false :: frames).length = L - frames.length := by
  simp only [List.length_cons]; omega

theorem len_true_frames (L : Nat) (frames : List Bool) :
    L + 1 - (true :: frames).length = L - frames.length := by
  simp only [List.length_cons]; omega

theorem step_parse_lemma : ∀ (bs : BinStr) (L : Nat) (frames : List Bool),
    frames.length ≤ L →
    step L (.parse bs frames)
      = (match parseGo (L + 1 - frames.length) bs with
         | none => false
         | some rr => step L (.compl frames rr)) := by
  have main : ∀ (n : Nat), ∀ (bs : BinStr), bs.length = n →
      ∀ (L : Nat) (frames : List Bool), frames.length ≤ L →
      step L (.parse bs frames)
        = (match parseGo (L + 1 - frames.length) bs with
           | none => false
           | some rr => step L (.compl frames rr)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro bs hbn L frames hf
        cases bs with
        | nil =>
            rw [show step L (.parse [] frames) = false from by simp only [step]]
            rcases hF : L + 1 - frames.length with _ | f <;> simp [parseGo]
        | cons b rest =>
            cases b with
            | false =>
                rw [show step L (.parse (false :: rest) frames)
                      = step L (.compl frames (takeUnary rest).2) from by simp only [step]]
                have hF : L + 1 - frames.length = (L - frames.length) + 1 := by omega
                rw [hF]
                simp only [parseGo]
            | true =>
                cases rest with
                | nil =>
                    rw [show step L (.parse [true] frames) = false from by simp only [step]]
                    rcases hF : L + 1 - frames.length with _ | f <;> simp [parseGo]
                | cons b2 rest2 =>
                    cases b2 with
                    | false =>
                        rw [show step L (.parse (true :: false :: rest2) frames)
                              = (if frames.length < L
                                  then step L (.parse rest2 (false :: frames)) else false)
                              from by simp only [step]]
                        by_cases hlt : frames.length < L
                        · rw [if_pos hlt]
                          have hF : L + 1 - frames.length = (L - frames.length) + 1 := by omega
                          rw [hF]
                          simp only [parseGo]
                          have hlen : rest2.length < n := by
                            have : (true :: false :: rest2).length = n := hbn
                            simp only [List.length_cons] at this; omega
                          have hIH := ih rest2.length hlen rest2 rfl L (false :: frames) (by
                            simp only [List.length_cons]; omega)
                          rw [len_false_frames L frames] at hIH
                          rw [hIH]
                          cases h : parseGo (L - frames.length) rest2 with
                          | none => rfl
                          | some rr => simp only [step_compl_false]
                        · rw [if_neg hlt]
                          have hF : L + 1 - frames.length = 1 := by omega
                          rw [hF]
                          simp only [parseGo]
                    | true =>
                        cases rest2 with
                        | nil =>
                            rw [show step L (.parse (true :: true :: []) frames) = false from by simp only [step]]
                            rcases hF : L + 1 - frames.length with _ | f <;> simp [parseGo]
                        | cons b3 rest3 =>
                            cases b3 with
                            | false =>
                                rw [show step L (.parse (true :: true :: false :: rest3) frames)
                                      = (if frames.length < L
                                          then step L (.parse rest3 (true :: frames)) else false)
                                      from by simp only [step]]
                                by_cases hlt : frames.length < L
                                · rw [if_pos hlt]
                                  have hF : L + 1 - frames.length = (L - frames.length) + 1 := by omega
                                  rw [hF]
                                  simp only [parseGo]
                                  have hlen : rest3.length < n := by
                                    have : (true :: true :: false :: rest3).length = n := hbn
                                    simp only [List.length_cons] at this; omega
                                  have hIH := ih rest3.length hlen rest3 rfl L (true :: frames) (by
                                    simp only [List.length_cons]; omega)
                                  rw [len_true_frames L frames] at hIH
                                  rw [hIH]
                                  cases h1 : parseGo (L - frames.length) rest3 with
                                  | none => rfl
                                  | some r1 =>
                                      simp only [step_compl_true]
                                      have hr1 : r1.length < n := by
                                        have hs := parseGo_suffix_len h1
                                        have : (true :: true :: false :: rest3).length = n := hbn
                                        simp only [List.length_cons] at hs this
                                        omega
                                      have hIH2 := ih r1.length hr1 r1 rfl L (false :: frames) (by
                                        simp only [List.length_cons]; omega)
                                      rw [len_false_frames L frames] at hIH2
                                      rw [hIH2]
                                      cases h2 : parseGo (L - frames.length) r1 with
                                      | none => rfl
                                      | some r2 => simp only [step_compl_false]
                                · rw [if_neg hlt]
                                  have hF : L + 1 - frames.length = 1 := by omega
                                  rw [hF]
                                  simp only [parseGo]
                            | true =>
                                rw [show step L (.parse (true :: true :: true :: rest3) frames)
                                      = (if frames.length < L
                                          then step L (.parse rest3 (true :: frames)) else false)
                                      from by simp only [step]]
                                by_cases hlt : frames.length < L
                                · rw [if_pos hlt]
                                  have hF : L + 1 - frames.length = (L - frames.length) + 1 := by omega
                                  rw [hF]
                                  simp only [parseGo]
                                  have hlen : rest3.length < n := by
                                    have : (true :: true :: true :: rest3).length = n := hbn
                                    simp only [List.length_cons] at this; omega
                                  have hIH := ih rest3.length hlen rest3 rfl L (true :: frames) (by
                                    simp only [List.length_cons]; omega)
                                  rw [len_true_frames L frames] at hIH
                                  rw [hIH]
                                  cases h1 : parseGo (L - frames.length) rest3 with
                                  | none => rfl
                                  | some r1 =>
                                      simp only [step_compl_true]
                                      have hr1 : r1.length < n := by
                                        have hs := parseGo_suffix_len h1
                                        have : (true :: true :: true :: rest3).length = n := hbn
                                        simp only [List.length_cons] at hs this
                                        omega
                                      have hIH2 := ih r1.length hr1 r1 rfl L (false :: frames) (by
                                        simp only [List.length_cons]; omega)
                                      rw [len_false_frames L frames] at hIH2
                                      rw [hIH2]
                                      cases h2 : parseGo (L - frames.length) r1 with
                                      | none => rfl
                                      | some r2 => simp only [step_compl_false]
                                · rw [if_neg hlt]
                                  have hF : L + 1 - frames.length = 1 := by omega
                                  rw [hF]
                                  simp only [parseGo]
  exact fun bs L frames hf => main bs.length bs rfl L frames hf


theorem framesDecide (L : Nat) (bs : BinStr) :
    step L (.parse bs []) = (parseGo (L + 1) bs).isSome := by
  have h := step_parse_lemma bs L [] (by simp)
  simp only [List.length_nil] at h
  rw [h]
  have h0 : L + 1 - 0 = L + 1 := by omega
  rw [h0]
  cases hb : parseGo (L + 1) bs with
  | none => rfl
  | some rr => simp only [Option.isSome, step_compl_nil]

/-- **The frames/depth algorithm decides `G1`.** -/
theorem G1_eq_step (x w : BinStr) :
    G1 x w = step ((takeUnary w).1) (.parse (takeUnary w).2 []) := by
  rw [G1_eq_parseGo, framesDecide]

/-! ## The unary-header phase machine

`g1HdrM` is the first phase of the `G1` machine: it scans the leading unary
header of the witness on input tape `1`, writes one `true` per scanned header
symbol onto the work tape, then (i) consumes the terminating `false` and enters
state `1` at the start of the circuit block, or (ii) rejects in state `2` when
the header is unterminated (all `true`s).  This exactly implements the
`takeUnary` split: an unterminated header gives the empty block, which
`parseC _ [] = none` rejects.

Tape `0` is ignored, the work tape is erased only implicitly (the cleanup phase
erases it), and states `1`, `2` are halting.
-/

/-- Transition of the header scanner.  State `0` scans; `1` = header ok (block
starts after the consumed terminator); `2` = unterminated-header reject. -/
def g1HdrStep (q : Fin 3) (σ : Fin 2 → Option Bool) :
    Fin 3 × Bool × Dir × (Fin 2 → Dir) :=
  match q.val with
  | 0 =>
      match σ 1 with
      | some true =>
          ((0 : Fin 3), true, Dir.R, fun j => if j = 1 then Dir.R else Dir.N)
      | some false =>
          ((1 : Fin 3), false, Dir.N, fun j => if j = 1 then Dir.R else Dir.N)
      | none =>
          ((2 : Fin 3), false, Dir.N, fun _ => Dir.N)
  | _ => (q, false, Dir.N, fun _ => Dir.N)

/-- The header-scan machine. -/
abbrev g1HdrM : Machine 2 where
  Q      := 3
  start  := (0 : Fin 3)
  isHalt q := decide (q.val = 1 ∨ q.val = 2)
  accept q := decide (q.val = 1)
  step q σ _ := g1HdrStep q σ

theorem g1HdrM_absorbing : Absorbing g1HdrM := by
  intro q σ w hq
  have hq' : q.val = 1 ∨ q.val = 2 := by
    have := hq; simp only [g1HdrM, decide_eq_true_eq] at this; exact this
  have h0 : q.val ≠ 0 := by omega
  show (g1HdrStep q σ).1 = q
  unfold g1HdrStep
  split
  · omega
  · rfl

/-- Invariant of the header scan after `t` scanned `true`s. -/
def HdrInv (x w : BinStr) (t : Nat) (c : Config 2 g1HdrM) : Prop :=
  c.state = (0 : Fin 3) ∧ c.inputs 0 = ⟨x, 0⟩ ∧ c.inputs 1 = ⟨w, t⟩ ∧
    c.work = ⟨List.replicate t true, false, []⟩

theorem HdrInv_start (x w : BinStr) :
    HdrInv x w 0 (startCfg g1HdrM (fun j => if j = 0 then x else w)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rfl

theorem HdrInv_step (x w : BinStr) (t : Nat) (c : Config 2 g1HdrM)
    (ht : t < (takeUnary w).1) (h : HdrInv x w t c) :
    HdrInv x w (t + 1) (stepCfg g1HdrM c) := by
  obtain ⟨hst, hi0, hi1, hw⟩ := h
  have hwr : w[t]? = some true := getElem?_takeUnary_true w t ht
  have hr1 : (fun i : Fin 2 => InTape.read (c.inputs i)) 1 = some true := by
    show InTape.read (c.inputs 1) = some true
    rw [hi1]; exact hwr
  have hstep : g1HdrStep c.state (fun i : Fin 2 => InTape.read (c.inputs i))
      = (0, true, Dir.R, fun j => if j = 1 then Dir.R else Dir.N) := by
    rw [hst]
    show g1HdrStep (0 : Fin 3) _ = _
    simp [g1HdrStep, hr1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (g1HdrStep c.state (fun i : Fin 2 => InTape.read (c.inputs i))).1 = _
    rw [hstep]
  · show InTape.move (c.inputs 0)
        ((g1HdrStep c.state (fun i : Fin 2 => InTape.read (c.inputs i))).2.2.2 0)
        = ⟨x, 0⟩
    rw [hstep]
    show InTape.move (c.inputs 0) Dir.N = ⟨x, 0⟩
    rw [hi0]; rfl
  · show InTape.move (c.inputs 1)
        ((g1HdrStep c.state (fun i : Fin 2 => InTape.read (c.inputs i))).2.2.2 1)
        = ⟨w, t + 1⟩
    rw [hstep]
    show InTape.move (c.inputs 1) Dir.R = ⟨w, t + 1⟩
    rw [hi1]; rfl
  · show (stepCfg g1HdrM c).work = ⟨List.replicate (t + 1) true, false, []⟩
    simp only [stepCfg]
    rw [hstep, hw, List.replicate_succ]
    rfl

theorem g1HdrM_run_inv (x w : BinStr) :
    ∀ t, t ≤ (takeUnary w).1 →
      HdrInv x w t (run g1HdrM t (startCfg g1HdrM (fun j => if j = 0 then x else w))) := by
  intro t
  induction t with
  | zero => intro _; exact HdrInv_start x w
  | succ n ih =>
      intro hn
      exact HdrInv_step x w n _ (by omega) (ih (by omega))

/-- The start configuration of the header machine on `(x, w)`. -/
abbrev hdrStart (x w : BinStr) : Config 2 g1HdrM :=
  startCfg g1HdrM (fun j => if j = 0 then x else w)

/-- The configuration after scanning the `L` header `true`s (before the
terminator step). -/
abbrev hdrPre (x w : BinStr) : Config 2 g1HdrM := run g1HdrM ((takeUnary w).1) (hdrStart x w)

/-- The configuration after `L + 1` steps (after the terminator step). -/
abbrev hdrRun (x w : BinStr) : Config 2 g1HdrM := run g1HdrM ((takeUnary w).1 + 1) (hdrStart x w)

theorem hdrRun_eq (x w : BinStr) : hdrRun x w = stepCfg g1HdrM (hdrPre x w) := rfl

theorem g1HdrStep_zero_true (σ : Fin 2 → Option Bool) (h : σ 1 = some true) :
    g1HdrStep (0 : Fin 3) σ
      = ((0 : Fin 3), true, Dir.R, fun j => if j = 1 then Dir.R else Dir.N) := by
  simp [g1HdrStep, h]

theorem g1HdrStep_zero_false (σ : Fin 2 → Option Bool) (h : σ 1 = some false) :
    g1HdrStep (0 : Fin 3) σ
      = ((1 : Fin 3), false, Dir.N, fun j => if j = 1 then Dir.R else Dir.N) := by
  simp [g1HdrStep, h]

theorem g1HdrStep_zero_none (σ : Fin 2 → Option Bool) (h : σ 1 = none) :
    g1HdrStep (0 : Fin 3) σ
      = ((2 : Fin 3), false, Dir.N, fun _ => Dir.N) := by
  simp [g1HdrStep, h]

/-- **The header phase.**  After `L + 1` steps (`L = (takeUnary w).1`) the
machine is in a halting state with `L` `true`s on the work tape.  When the header
is terminated by `false` it halts in state `1`; when the witness is all `true`s
it halts in the reject state `2`. -/
theorem g1HdrM_run (x w : BinStr) :
    (hdrRun x w).work = ⟨List.replicate (takeUnary w).1 true, false, []⟩ ∧
    g1HdrM.isHalt (hdrRun x w).state = true ∧
    (w[(takeUnary w).1]? = some false → (hdrRun x w).state = (1 : Fin 3)) ∧
    (w[(takeUnary w).1]? = none → (hdrRun x w).state = (2 : Fin 3)) := by
  have hpre : HdrInv x w (takeUnary w).1 (hdrPre x w) :=
    g1HdrM_run_inv x w (takeUnary w).1 (Nat.le_refl _)
  obtain ⟨hst, hi0, hi1, hw⟩ := hpre
  have hne : w[(takeUnary w).1]? ≠ some true := getElem?_takeUnary_count_ne w
  have hread : InTape.read ((hdrPre x w).inputs 1) = w[(takeUnary w).1]? := by
    rw [hi1]; rfl
  have hwork : (hdrRun x w).work = ⟨List.replicate (takeUnary w).1 true, false, []⟩ := by
    rw [hdrRun_eq]
    simp only [stepCfg]
    rw [hst]
    cases hb : w[(takeUnary w).1]? with
    | none =>
        rw [g1HdrStep_zero_none _ (by simp only [hread, hb])]
        simp [hw, Tape.write, Tape.move]
    | some b => cases b with
        | true => exact absurd hb hne
        | false =>
            rw [g1HdrStep_zero_false _ (by simp only [hread, hb])]
            simp [hw, Tape.write, Tape.move]
  have hstate : (hdrRun x w).state
      = (match w[(takeUnary w).1]? with
         | some true => (0 : Fin 3) | some false => (1 : Fin 3) | none => (2 : Fin 3)) := by
    rw [hdrRun_eq]
    simp only [stepCfg]
    rw [hst]
    cases hb : w[(takeUnary w).1]? with
    | none => rw [g1HdrStep_zero_none _ (by simp only [hread, hb])]
    | some b => cases b with
        | true => rw [g1HdrStep_zero_true _ (by simp only [hread, hb])]
        | false => rw [g1HdrStep_zero_false _ (by simp only [hread, hb])]
  refine ⟨hwork, ?_, ?_, ?_⟩
  · show g1HdrM.isHalt (hdrRun x w).state = true
    rw [hstate]
    cases hb : w[(takeUnary w).1]? with
    | none => decide
    | some b => cases b with
        | true => exact absurd hb hne
        | false => decide
  · intro hb
    show (hdrRun x w).state = (1 : Fin 3)
    rw [hstate]; simp [hb]
  · intro hb
    show (hdrRun x w).state = (2 : Fin 3)
    rw [hstate]; simp [hb]

/-- The header phase's effect on input tape `1`: on a terminated header it stops
just past the `false` terminator (position `L+1`); on an unterminated header it
stops at the end (position `L`). -/
theorem g1HdrM_run_inputs (x w : BinStr) :
    (w[(takeUnary w).1]? = some false →
      (hdrRun x w).inputs 1 = ⟨w, (takeUnary w).1 + 1⟩) ∧
    (w[(takeUnary w).1]? = none →
      (hdrRun x w).inputs 1 = ⟨w, (takeUnary w).1⟩) := by
  have hpre : HdrInv x w (takeUnary w).1 (hdrPre x w) :=
    g1HdrM_run_inv x w (takeUnary w).1 (Nat.le_refl _)
  obtain ⟨hst, hi0, hi1, hw⟩ := hpre
  have hread : InTape.read ((hdrPre x w).inputs 1) = w[(takeUnary w).1]? := by
    rw [hi1]; rfl
  refine ⟨?_, ?_⟩
  · intro hb
    rw [hdrRun_eq]
    simp only [stepCfg]
    rw [hst, g1HdrStep_zero_false _ (by simp only [hread, hb])]
    show InTape.move ((hdrPre x w).inputs 1) Dir.R = ⟨w, (takeUnary w).1 + 1⟩
    rw [hi1]; rfl
  · intro hb
    rw [hdrRun_eq]
    simp only [stepCfg]
    rw [hst, g1HdrStep_zero_none _ (by simp only [hread, hb])]
    show InTape.move ((hdrPre x w).inputs 1) Dir.N = ⟨w, (takeUnary w).1⟩
    rw [hi1]; rfl

/-! ### Axiom footprints (header phase) -/

#print axioms parseGo_suffix_len
#print axioms step_parse_lemma
#print axioms framesDecide
#print axioms G1_eq_step
#print axioms g1HdrM_absorbing
#print axioms g1HdrM_run
#print axioms g1HdrM_run_inputs

/-! ### Axiom footprints (pure) -/

#print axioms parseGo_eq_snd
#print axioms parseGo_some_iff
#print axioms G1_eq_parseGo

end PVNP
