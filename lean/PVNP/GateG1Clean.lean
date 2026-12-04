/-
What the `G1` parse phase leaves on the tapes, and the clean-up machines.

This file records the *exact* residual configuration of `g1ParseM` at a halt
(not proved to be the first), describing the work tape and the input-tape heads
as functions of the parsed term, and builds the bounded work-tape sweep that
`CleanRun` demands.

Main results:

* `accWork L` — the work tape of an **accepting** halt: the empty stack, the full
  depth budget `2*L`, with the head two cells left of the budget start (the two
  peeks of the `compl` phase).
* `ParseHalt` — the residual-shape predicate: at a halt the control is `sRej`
  with work tape `restWork L frames` (`frames` the open-gate stack at rejection)
  or `sAcc` with work tape `accWork L`; in either case input tape `1` is
  `⟨w, p + q⟩` for the number `q` of consumed bits.
* `g1ParseM_simulates_cfg` — the strengthened simulation theorem returning the
  halting configuration, not just the halting time and verdict.  It is the
  configuration-level refinement of `g1ParseM_simulates`.
* `g1ParseM_residual` — the residual statement from `parseStart`: the work head
  stays within `2*L + 2` cells on the left and `2*L + 1` on the right, and input
  `1` ends at a position at most `w.length`.

No `sorry`, no `axiom`, no `native_decide`; imports `PVNP.GateG1Handoff`.
-/
import PVNP.GateG1Handoff

namespace PVNP

open Tseitin

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

/-! ## The accepting-halt work tape -/

/-- The work tape at an accepting halt: `compl` peeks left twice from the empty
stack, so the head sits two cells left of the budget start. -/
def accWork (L : Nat) : Tape :=
  ⟨[], false, false :: (restWork L []).cell :: (restWork L []).right⟩

/-- Two left peeks from `restWork L []` give `accWork L`. -/
theorem moveL2_restWork_nil (L : Nat) :
    Tape.move (Tape.move (restWork L []) Dir.L) Dir.L = accWork L := rfl

/-- The residual-shape predicate at a parse halt (for the call at input position
`p` on witness `w` and budget `L`).  The reject case carries the stack `frames`
at the point of rejection (bounded by `L`); both cases record the consumed
count `q` and the position bound `p + q ≤ |w|`. -/
def ParseHalt (L : Nat) (w : BinStr) (p : Nat) (cf : Config 2 g1ParseM) : Prop :=
  (∃ (frames : List Bool) (q : Nat),
      cf.state = sRej ∧ cf.work = restWork L frames ∧ cf.inputs 1 = ⟨w, p + q⟩ ∧
      frames.length ≤ L ∧ p + q ≤ w.length) ∨
  (∃ (q : Nat),
      cf.state = sAcc ∧ cf.work = accWork L ∧ cf.inputs 1 = ⟨w, p + q⟩ ∧
      p + q ≤ w.length)

/-- Shifting the entry position of a residual shape: from entry `p'` to entry
`p ≤ p'`.  The consumed count absorbs the difference. -/
theorem ParseHalt_shift {L : Nat} {w : BinStr} {p p' : Nat} {cf : Config 2 g1ParseM}
    (h : ParseHalt L w p' cf) (hle : p ≤ p') : ParseHalt L w p cf := by
  rcases h with ⟨frames, q, hst, hw, hin, hb, hpos⟩ | ⟨q, hst, hw, hin, hpos⟩
  · refine Or.inl ⟨frames, (p' - p) + q, hst, hw, ?_, hb, ?_⟩
    · rw [hin]; congr 1; omega
    · have he : p + ((p' - p) + q) = p' + q := by omega
      rw [he]; exact hpos
  · refine Or.inr ⟨(p' - p) + q, hst, hw, ?_, ?_⟩
    · rw [hin]; congr 1; omega
    · have he : p + ((p' - p) + q) = p' + q := by omega
      rw [he]; exact hpos

/-! ### Position arithmetic helpers -/

/-- A consumed-prefix drop gives the length difference. -/
theorem len_sub_of_drop {w r : BinStr} {p : Nat} (h : w.drop p = r) :
    w.length - p = r.length := by
  have hh := List.length_drop (i := p) (l := w)
  rw [h] at hh
  exact hh.symm

/-- Reading a symbol implies the head is before the end. -/
theorem pos_lt_of_drop_cons {w : BinStr} {p : Nat} {b : Bool} {r : BinStr}
    (h : w.drop p = b :: r) : p < w.length := by
  have hh : w[p]? = some b := drop_head_of h
  rw [List.getElem?_eq_some_iff] at hh
  rcases hh with ⟨hlt, _⟩
  exact hlt

/-- A leaf consumes at most the remaining witness. -/
theorem leafConsumed_le (r : BinStr) : leafConsumed r ≤ r.length := by
  unfold leafConsumed
  exact Nat.sub_le _ _


/-! ## Terminal macro configurations

Each of the six terminal `step` cases of the parser is unfolded to its exact
final configuration: the control is `sRej` (or `sAcc`), the work tape is the
rest shape of the frame stack (or the accepting `accWork`), and the input head
has advanced by the number of bits the macro consumes. -/

/-- Empty input at `sP0`: one step to `sRej`, work tape unchanged. -/
theorem run_parse_nil_cfg (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool)
    (c : Config 2 g1ParseM) (hP : PInv L w p [] frames c) :
    run g1ParseM 1 c = { state := sRej, inputs := c.inputs, work := restWork L frames } := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr : InTape.read (c.inputs 1) = none := read_none_of_drop c w p hin hdrop
  rw [show run g1ParseM 1 c = stepCfg g1ParseM c from rfl, stepCfg_P0_none c hs hr, hwork]

/-- Single `true` at `sP0`: two steps to `sRej`, head advanced one. -/
theorem run_parse_true_nil_cfg (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool)
    (c : Config 2 g1ParseM) (hP : PInv L w p [true] frames c) :
    run g1ParseM 2 c = { state := sRej, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := restWork L frames } := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr : InTape.read (c.inputs 1) = some true := read_of_drop c w p hin (by rw [hdrop])
  have e1 : stepCfg g1ParseM c
      = { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := restWork L frames } := by
    rw [stepCfg_P0_true c hs w p hin hr, hwork]
  have hdrop1 : w.drop (p + 1) = ([] : BinStr) := drop_succ_of hdrop
  have hr2 : InTape.read (({ state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := restWork L frames } : Config 2 g1ParseM).inputs 1) = none := by
    apply read_none_of_drop _ w (p + 1) (by show upd1 c.inputs ⟨w, p + 1⟩ 1 = _; exact upd1_1 _ _)
    exact hdrop1
  rw [show run g1ParseM 2 c = stepCfg g1ParseM (stepCfg g1ParseM c) from rfl, e1,
    stepCfg_P2_none _ rfl hr2]

/-- Two `true`s at `sP0`: three steps to `sRej`, head advanced two. -/
theorem run_parse_true_true_nil_cfg (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool)
    (c : Config 2 g1ParseM) (hP : PInv L w p [true, true] frames c) :
    run g1ParseM 3 c = { state := sRej, inputs := upd1 (upd1 c.inputs ⟨w, p + 1⟩) ⟨w, p + 2⟩, work := restWork L frames } := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr1 : InTape.read (c.inputs 1) = some true := read_of_drop c w p hin (by rw [hdrop])
  have e1 : stepCfg g1ParseM c
      = { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := restWork L frames } := by
    rw [stepCfg_P0_true c hs w p hin hr1, hwork]
  let c1 : Config 2 g1ParseM := { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := restWork L frames }
  have hin1 : c1.inputs 1 = ⟨w, p + 1⟩ := by
    show upd1 c.inputs ⟨w, p + 1⟩ 1 = _; exact upd1_1 _ _
  have hdrop1 : w.drop (p + 1) = [true] := drop_succ_of hdrop
  have hr2 : InTape.read (c1.inputs 1) = some true := read_of_drop c1 w (p + 1) hin1 (by rw [hdrop1])
  have e2 : stepCfg g1ParseM c1
      = { state := sP3, inputs := upd1 c1.inputs ⟨w, p + 2⟩, work := restWork L frames } := by
    rw [stepCfg_P2_true c1 rfl w (p + 1) hin1 hr2]
  let c2 : Config 2 g1ParseM := { state := sP3, inputs := upd1 c1.inputs ⟨w, p + 2⟩, work := restWork L frames }
  have hin2 : c2.inputs 1 = ⟨w, p + 2⟩ := by
    show upd1 c1.inputs ⟨w, p + 2⟩ 1 = _; exact upd1_1 _ _
  have hdrop2 : w.drop (p + 2) = ([] : BinStr) := drop_succ_of hdrop1
  have hr3 : InTape.read (c2.inputs 1) = none := read_none_of_drop c2 w (p + 2) hin2 hdrop2
  rw [show run g1ParseM 3 c
      = stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c)) from rfl, e1, e2,
    stepCfg_P3_none c2 rfl hr3]

/-- A `true,false` prefix with a full stack: three steps to `sRej`, head advanced two. -/
theorem run_parse_not_rej_cfg (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool)
    (c : Config 2 g1ParseM) (rest : BinStr)
    (hP : PInv L w p (true :: false :: rest) frames c) (hge : L ≤ frames.length) :
    run g1ParseM 3 c = { state := sRej, inputs := upd1 (upd1 c.inputs ⟨w, p + 1⟩) ⟨w, p + 2⟩, work := restWork L frames } := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr1 : InTape.read (c.inputs 1) = some true := read_of_drop c w p hin (by rw [hdrop])
  have e1 : stepCfg g1ParseM c
      = { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := restWork L frames } := by
    rw [stepCfg_P0_true c hs w p hin hr1, hwork]
  let c1 : Config 2 g1ParseM := { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := restWork L frames }
  have hin1 : c1.inputs 1 = ⟨w, p + 1⟩ := by
    show upd1 c.inputs ⟨w, p + 1⟩ 1 = _; exact upd1_1 _ _
  have hdrop1 : w.drop (p + 1) = false :: rest := drop_succ_of hdrop
  have hr2 : InTape.read (c1.inputs 1) = some false := read_of_drop c1 w (p + 1) hin1 (by rw [hdrop1])
  have e2 : stepCfg g1ParseM c1
      = { state := sChkF, inputs := upd1 c1.inputs ⟨w, p + 2⟩, work := restWork L frames } := by
    rw [stepCfg_P2_false c1 rfl w (p + 1) hin1 hr2]
  let c2 : Config 2 g1ParseM := { state := sChkF, inputs := upd1 c1.inputs ⟨w, p + 2⟩, work := restWork L frames }
  have hc2w : c2.work = restWork L frames := rfl
  have hcell : c2.work.cell = false := by
    rw [hc2w, restWork_cell]; exact decide_eq_false_iff_not.mpr (by omega)
  rw [show run g1ParseM 3 c
      = stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c)) from rfl, e1, e2,
    stepCfg_ChkF_false c2 rfl hcell]

/-- A `true,true,_` gate prefix with a full stack: four steps to `sRej`, head advanced three. -/
theorem run_parse_gate_rej_cfg (L : Nat) (w : BinStr) (p : Nat) (frames : List Bool)
    (c : Config 2 g1ParseM) (b3 : Bool) (rest : BinStr)
    (hP : PInv L w p (true :: true :: b3 :: rest) frames c) (hge : L ≤ frames.length) :
    run g1ParseM 4 c = { state := sRej, inputs := upd1 (upd1 (upd1 c.inputs ⟨w, p + 1⟩) ⟨w, p + 2⟩) ⟨w, p + 3⟩, work := restWork L frames } := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hP
  have hr1 : InTape.read (c.inputs 1) = some true := read_of_drop c w p hin (by rw [hdrop])
  have e1 : stepCfg g1ParseM c
      = { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := restWork L frames } := by
    rw [stepCfg_P0_true c hs w p hin hr1, hwork]
  let c1 : Config 2 g1ParseM := { state := sP2, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := restWork L frames }
  have hin1 : c1.inputs 1 = ⟨w, p + 1⟩ := by
    show upd1 c.inputs ⟨w, p + 1⟩ 1 = _; exact upd1_1 _ _
  have hdrop1 : w.drop (p + 1) = true :: b3 :: rest := drop_succ_of hdrop
  have hr2 : InTape.read (c1.inputs 1) = some true := read_of_drop c1 w (p + 1) hin1 (by rw [hdrop1])
  have e2 : stepCfg g1ParseM c1
      = { state := sP3, inputs := upd1 c1.inputs ⟨w, p + 2⟩, work := restWork L frames } := by
    rw [stepCfg_P2_true c1 rfl w (p + 1) hin1 hr2]
  let c2 : Config 2 g1ParseM := { state := sP3, inputs := upd1 c1.inputs ⟨w, p + 2⟩, work := restWork L frames }
  have hin2 : c2.inputs 1 = ⟨w, p + 2⟩ := by
    show upd1 c1.inputs ⟨w, p + 2⟩ 1 = _; exact upd1_1 _ _
  have hdrop2 : w.drop (p + 2) = b3 :: rest := drop_succ_of hdrop1
  have hr3 : InTape.read (c2.inputs 1) = some b3 := read_of_drop c2 w (p + 2) hin2 (by rw [hdrop2])
  have e3 : stepCfg g1ParseM c2
      = { state := sChkT, inputs := upd1 c2.inputs ⟨w, p + 3⟩, work := restWork L frames } := by
    rw [stepCfg_P3_some c2 rfl w (p + 2) hin2 b3 hr3]
  let c3 : Config 2 g1ParseM := { state := sChkT, inputs := upd1 c2.inputs ⟨w, p + 3⟩, work := restWork L frames }
  have hc3w : c3.work = restWork L frames := rfl
  have hcell : c3.work.cell = false := by
    rw [hc3w, restWork_cell]; exact decide_eq_false_iff_not.mpr (by omega)
  rw [show run g1ParseM 4 c
      = stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c))) from rfl,
    e1, e2, e3, stepCfg_ChkT_false c3 rfl hcell]

/-- The accepting terminal: two left peeks from the empty stack, three steps to
`sAcc`, work tape `accWork L`, input unmoved. -/
theorem run_compl_nil_cfg (L : Nat) (w : BinStr) (p : Nat) (rr : BinStr)
    (c : Config 2 g1ParseM) (hC : CInv L w p rr [] c) :
    run g1ParseM 3 c = { state := sAcc, inputs := c.inputs, work := accWork L } := by
  obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hC
  let c1 : Config 2 g1ParseM := { state := sC1, inputs := c.inputs, work := Tape.move c.work Dir.L }
  have e1 : stepCfg g1ParseM c = c1 := stepCfg_C0 c hs
  have hcell1 : c1.work.cell = false := by
    show (Tape.move c.work Dir.L).cell = false
    rw [hwork]; exact cell_moveL_nil L
  let c2 : Config 2 g1ParseM := { state := sC2f, inputs := c.inputs, work := Tape.move c1.work Dir.L }
  have e2 : stepCfg g1ParseM c1 = c2 := stepCfg_C1_false c1 rfl hcell1
  have hcell2 : c2.work.cell = false := by
    show (Tape.move (Tape.move c.work Dir.L) Dir.L).cell = false
    rw [hwork]; exact cell_moveL2_nil L
  have e3 : stepCfg g1ParseM c2
      = { state := sAcc, inputs := c.inputs, work := Tape.move (Tape.move c.work Dir.L) Dir.L } :=
    stepCfg_C2f_false c2 rfl hcell2
  rw [show run g1ParseM 3 c
      = stepCfg g1ParseM (stepCfg g1ParseM (stepCfg g1ParseM c)) from rfl, e1, e2, e3, hwork,
    moveL2_restWork_nil L]

/-! ## The strengthened simulation -/

/-- **Configuration-level simulation.**  From a configuration encoding the pure
state `s` at witness position `p ≤ |w|`, the machine reaches a halting
configuration with verdict `step L s`, input tape `0` unchanged, and the
residual shape `ParseHalt`: on acceptance the empty-stack `accWork L`, on
rejection `restWork L frames` with the stack `frames` at the point of
rejection; in both cases input `1` reads `w` and sits `q` cells past the entry
position `p`, with `p + q ≤ |w|`. -/
theorem g1ParseM_simulates_cfg : ∀ (n : Nat) (L : Nat) (w : BinStr) (p : Nat) (s : St)
    (c : Config 2 g1ParseM), fuel L s ≤ n → G1Enc L w p s c → p ≤ w.length →
    ∃ (t : Nat) (cf : Config 2 g1ParseM),
      run g1ParseM t c = cf ∧ g1ParseM.isHalt cf.state = true ∧
      g1ParseM.accept cf.state = step L s ∧ cf.inputs 0 = c.inputs 0 ∧
      ParseHalt L w p cf := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L w p s c hle hc hp
    cases s with
    | parse bs frames =>
      obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hc
      cases bs with
      | nil =>
          let hc' : Config 2 g1ParseM := { state := sRej, inputs := c.inputs, work := restWork L frames }
          have hrun : run g1ParseM 1 c = hc' :=
            run_parse_nil_cfg L w p frames c ⟨hs, hin, hdrop, hwork, hbound⟩
          refine ⟨1, hc', hrun, ?_, ?_, ?_, ?_⟩
          · show g1ParseM.isHalt sRej = true; exact g1ParseM_isHalt_rej
          · show g1ParseM.accept sRej = step L (.parse [] frames)
            rw [g1ParseM_accept_rej, show step L (.parse [] frames) = false from by simp only [step]]
          · rfl
          · refine Or.inl ⟨frames, 0, rfl, rfl, ?_, hbound, ?_⟩
            · show c.inputs 1 = ⟨w, p + 0⟩; rw [hin, Nat.add_zero]
            · rw [Nat.add_zero]; exact hp
      | cons b rest =>
        cases b with
        | false =>
            have hlen : w.length - p = rest.length + 1 := by
              have h := len_sub_of_drop hdrop; simp only [List.length_cons] at h; omega
            have hp_sub : p + 1 + leafConsumed rest ≤ w.length := by
              have := leafConsumed_le rest; omega
            have hfuel : fuel L (.compl frames (takeUnary rest).2) < n := by
              have h0 : fuel L (.compl frames (takeUnary rest).2)
                  < fuel L (.parse (false :: rest) frames) := by
                simp only [fuel, List.length_cons]
                exact fuel_leaf_lt L rest (takeUnary rest).2 frames (takeUnary_len_le rest)
              omega
            obtain ⟨tc, cf, heq, hh, ha, hi0, hres⟩ :=
              ih (fuel L (.compl frames (takeUnary rest).2)) hfuel
                L w (p + 1 + leafConsumed rest) (.compl frames (takeUnary rest).2)
                (run g1ParseM ((takeUnary rest).1 + 2) c) (Nat.le_refl _)
                (run_leaf L w p frames c rest ⟨hs, hin, hdrop, hwork, hbound⟩) hp_sub
            refine ⟨((takeUnary rest).1 + 2) + tc, cf, ?_, ?_, ?_, ?_, ?_⟩
            · rw [run_add]; exact heq
            · exact hh
            · rw [ha]
              rw [show step L (.compl frames (takeUnary rest).2)
                    = step L (.parse (false :: rest) frames) from by simp only [step]]
            · rw [hi0, g1ParseM_inputs0]
            · exact ParseHalt_shift hres (by omega)
        | true =>
          cases rest with
          | nil =>
              let hc' : Config 2 g1ParseM :=
                { state := sRej, inputs := upd1 c.inputs ⟨w, p + 1⟩, work := restWork L frames }
              have hrun : run g1ParseM 2 c = hc' :=
                run_parse_true_nil_cfg L w p frames c ⟨hs, hin, hdrop, hwork, hbound⟩
              have hlen : w.length - p = 1 := by
                have h := len_sub_of_drop hdrop; simp only [List.length_cons, List.length_nil] at h; omega
              refine ⟨2, hc', hrun, ?_, ?_, ?_, ?_⟩
              · show g1ParseM.isHalt sRej = true; exact g1ParseM_isHalt_rej
              · show g1ParseM.accept sRej = step L (.parse [true] frames)
                rw [g1ParseM_accept_rej, show step L (.parse [true] frames) = false from by simp only [step]]
              · show (upd1 c.inputs ⟨w, p + 1⟩) 0 = c.inputs 0
                exact upd1_0 _ _
              · refine Or.inl ⟨frames, 1, rfl, rfl, ?_, hbound, ?_⟩
                · show upd1 c.inputs ⟨w, p + 1⟩ 1 = ⟨w, p + 1⟩; rw [upd1_1]
                · omega
          | cons b2 rest2 =>
            cases b2 with
            | false =>
                by_cases hlt : frames.length < L
                · have hlen : w.length - p = rest2.length + 2 := by
                    have h := len_sub_of_drop hdrop; simp only [List.length_cons] at h; omega
                  have hp_sub : p + 2 ≤ w.length := by omega
                  have hfuel : fuel L (.parse rest2 (false :: frames)) < n := by
                    have h0 : fuel L (.parse rest2 (false :: frames))
                        < fuel L (.parse (true :: false :: rest2) frames) := by
                      show rest2.length * (L + 2) + (frames.length + 1)
                        < (true :: false :: rest2).length * (L + 2) + frames.length
                      exact fuel_gate_lt L rest2 frames 2 (by omega)
                    omega
                  obtain ⟨tc, cf, heq, hh, ha, hi0, hres⟩ :=
                    ih (fuel L (.parse rest2 (false :: frames))) hfuel
                      L w (p + 2) (.parse rest2 (false :: frames)) (run g1ParseM 4 c)
                      (Nat.le_refl _)
                      (run_parse_not_ok L w p frames c rest2
                        ⟨hs, hin, hdrop, hwork, hbound⟩ hlt) hp_sub
                  refine ⟨4 + tc, cf, ?_, ?_, ?_, ?_, ?_⟩
                  · rw [run_add]; exact heq
                  · exact hh
                  · rw [ha, step_parse_not L rest2 frames, if_pos hlt]
                  · rw [hi0, g1ParseM_inputs0]
                  · exact ParseHalt_shift hres (by omega)
                · have hge : L ≤ frames.length := by omega
                  let hc' : Config 2 g1ParseM :=
                    { state := sRej, inputs := upd1 (upd1 c.inputs ⟨w, p + 1⟩) ⟨w, p + 2⟩,
                      work := restWork L frames }
                  have hrun : run g1ParseM 3 c = hc' :=
                    run_parse_not_rej_cfg L w p frames c rest2
                      ⟨hs, hin, hdrop, hwork, hbound⟩ hge
                  have hlen : w.length - p = rest2.length + 2 := by
                    have h := len_sub_of_drop hdrop; simp only [List.length_cons] at h; omega
                  refine ⟨3, hc', hrun, ?_, ?_, ?_, ?_⟩
                  · show g1ParseM.isHalt sRej = true; exact g1ParseM_isHalt_rej
                  · show g1ParseM.accept sRej = step L (.parse (true :: false :: rest2) frames)
                    rw [g1ParseM_accept_rej, step_parse_not L rest2 frames, if_neg hlt]
                  · show (upd1 (upd1 c.inputs ⟨w, p + 1⟩) ⟨w, p + 2⟩) 0 = c.inputs 0
                    rw [upd1_0, upd1_0]
                  · refine Or.inl ⟨frames, 2, rfl, rfl, ?_, hbound, ?_⟩
                    · rfl
                    · omega
            | true =>
              cases rest2 with
              | nil =>
                  let hc' : Config 2 g1ParseM :=
                    { state := sRej,
                      inputs := upd1 (upd1 c.inputs ⟨w, p + 1⟩) ⟨w, p + 2⟩,
                      work := restWork L frames }
                  have hrun : run g1ParseM 3 c = hc' :=
                    run_parse_true_true_nil_cfg L w p frames c ⟨hs, hin, hdrop, hwork, hbound⟩
                  have hlen : w.length - p = 2 := by
                    have h := len_sub_of_drop hdrop
                    simp only [List.length_cons, List.length_nil] at h; omega
                  refine ⟨3, hc', hrun, ?_, ?_, ?_, ?_⟩
                  · show g1ParseM.isHalt sRej = true; exact g1ParseM_isHalt_rej
                  · show g1ParseM.accept sRej = step L (.parse [true, true] frames)
                    rw [g1ParseM_accept_rej,
                      show step L (.parse [true, true] frames) = false from by simp only [step]]
                  · show (upd1 (upd1 c.inputs ⟨w, p + 1⟩) ⟨w, p + 2⟩) 0 = c.inputs 0
                    rw [upd1_0, upd1_0]
                  · refine Or.inl ⟨frames, 2, rfl, rfl, ?_, hbound, ?_⟩
                    · rfl
                    · omega
              | cons b3 rest3 =>
                  by_cases hlt : frames.length < L
                  · have hlen : w.length - p = rest3.length + 3 := by
                      have h := len_sub_of_drop hdrop; simp only [List.length_cons] at h; omega
                    have hp_sub : p + 3 ≤ w.length := by omega
                    have hfuel : fuel L (.parse rest3 (true :: frames)) < n := by
                      have h0 : fuel L (.parse rest3 (true :: frames))
                          < fuel L (.parse (true :: true :: b3 :: rest3) frames) := by
                        show rest3.length * (L + 2) + (frames.length + 1)
                          < (true :: true :: b3 :: rest3).length * (L + 2) + frames.length
                        exact fuel_gate_lt L rest3 frames 3 (by omega)
                      omega
                    obtain ⟨tc, cf, heq, hh, ha, hi0, hres⟩ :=
                      ih (fuel L (.parse rest3 (true :: frames))) hfuel
                        L w (p + 3) (.parse rest3 (true :: frames)) (run g1ParseM 5 c)
                        (Nat.le_refl _)
                        (run_parse_gate_ok L w p frames c b3 rest3
                          ⟨hs, hin, hdrop, hwork, hbound⟩ hlt) hp_sub
                    refine ⟨5 + tc, cf, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [run_add]; exact heq
                    · exact hh
                    · rw [ha, step_parse_ttb L b3 rest3 frames, if_pos hlt]
                    · rw [hi0, g1ParseM_inputs0]
                    · exact ParseHalt_shift hres (by omega)
                  · have hge : L ≤ frames.length := by omega
                    let hc' : Config 2 g1ParseM :=
                      { state := sRej,
                        inputs := upd1 (upd1 (upd1 c.inputs ⟨w, p + 1⟩) ⟨w, p + 2⟩) ⟨w, p + 3⟩,
                        work := restWork L frames }
                    have hrun : run g1ParseM 4 c = hc' :=
                      run_parse_gate_rej_cfg L w p frames c b3 rest3
                        ⟨hs, hin, hdrop, hwork, hbound⟩ hge
                    have hlen : w.length - p = rest3.length + 3 := by
                      have h := len_sub_of_drop hdrop; simp only [List.length_cons] at h; omega
                    refine ⟨4, hc', hrun, ?_, ?_, ?_, ?_⟩
                    · show g1ParseM.isHalt sRej = true; exact g1ParseM_isHalt_rej
                    · show g1ParseM.accept sRej = step L (.parse (true :: true :: b3 :: rest3) frames)
                      rw [g1ParseM_accept_rej, step_parse_ttb L b3 rest3 frames, if_neg hlt]
                    · show (upd1 (upd1 (upd1 c.inputs ⟨w, p + 1⟩) ⟨w, p + 2⟩) ⟨w, p + 3⟩) 0
                        = c.inputs 0
                      rw [upd1_0, upd1_0, upd1_0]
                    · refine Or.inl ⟨frames, 3, rfl, rfl, ?_, hbound, ?_⟩
                      · rfl
                      · omega
    | compl frames rr =>
      obtain ⟨hs, hin, hdrop, hwork, hbound⟩ := hc
      cases frames with
      | nil =>
          let hc' : Config 2 g1ParseM := { state := sAcc, inputs := c.inputs, work := accWork L }
          have hrun : run g1ParseM 3 c = hc' :=
            run_compl_nil_cfg L w p rr c ⟨hs, hin, hdrop, hwork, hbound⟩
          refine ⟨3, hc', hrun, ?_, ?_, ?_, ?_⟩
          · show g1ParseM.isHalt sAcc = true; exact g1ParseM_isHalt_acc
          · show g1ParseM.accept sAcc = step L (.compl [] rr)
            rw [g1ParseM_accept_acc, step_compl_nil]
          · rfl
          · refine Or.inr ⟨0, rfl, rfl, ?_, ?_⟩
            · show c.inputs 1 = ⟨w, p + 0⟩; rw [hin, Nat.add_zero]
            · rw [Nat.add_zero]; exact hp
      | cons f rest =>
        cases f with
        | true =>
            have hfuel : fuel L (.parse rr (false :: rest)) < n := by
              have h0 : fuel L (.parse rr (false :: rest)) < fuel L (.compl (true :: rest) rr) := by
                simp only [fuel, List.length_cons]
                exact fuel_compl_true_lt L rest rr
              omega
            obtain ⟨tc, cf, heq, hh, ha, hi0, hres⟩ :=
              ih (fuel L (.parse rr (false :: rest))) hfuel
                L w p (.parse rr (false :: rest)) (run g1ParseM 6 c) (Nat.le_refl _)
                (run_compl_true L w p rr rest c ⟨hs, hin, hdrop, hwork, hbound⟩) hp
            refine ⟨6 + tc, cf, ?_, ?_, ?_, ?_, ?_⟩
            · rw [run_add]; exact heq
            · exact hh
            · rw [ha, step_compl_true]
            · rw [hi0, g1ParseM_inputs0]
            · exact hres
        | false =>
            have hfuel : fuel L (.compl rest rr) < n := by
              have h0 : fuel L (.compl rest rr) < fuel L (.compl (false :: rest) rr) := by
                simp only [fuel, List.length_cons]
                exact fuel_compl_false_lt L rest rr
              omega
            obtain ⟨tc, cf, heq, hh, ha, hi0, hres⟩ :=
              ih (fuel L (.compl rest rr)) hfuel
                L w p (.compl rest rr) (run g1ParseM 6 c) (Nat.le_refl _)
                (run_compl_false L w p rr rest c ⟨hs, hin, hdrop, hwork, hbound⟩) hp
            refine ⟨6 + tc, cf, ?_, ?_, ?_, ?_, ?_⟩
            · rw [run_add]; exact heq
            · exact hh
            · rw [ha, step_compl_false]
            · rw [hi0, g1ParseM_inputs0]
            · exact hres


/-! ## Bounds on the residual tape and head position -/

/-- A work tape whose stored cells all lie within `k` of the head.  Cells past
the stored lists read `false`, so this is exactly "all non-false cells are
within `[-k, k]`". -/
def TapeWin (k : Nat) (t : Tape) : Prop :=
  t.left.length ≤ k ∧ t.right.length ≤ k

theorem framesFlat_length : ∀ fs : List Bool, (framesFlat fs).length = 2 * fs.length
  | [] => rfl
  | f :: fs => by
      rw [framesFlat_cons]
      simp only [List.length_cons]
      have h := framesFlat_length fs
      omega

theorem budget_tail_length (n : Nat) : (budget n).tail.length = n := by
  unfold budget
  simp

theorem restWork_win (L : Nat) (frames : List Bool) (hb : frames.length ≤ L) :
    TapeWin (2 * L + 2) (restWork L frames) := by
  have hleft : (restWork L frames).left.length = 2 * frames.length := by
    show (framesFlat frames).length = _
    rw [framesFlat_length]
  have hright : (restWork L frames).right.length = 2 * (L - frames.length) := by
    show (budget (2 * (L - frames.length))).tail.length = _
    rw [budget_tail_length]
  have hL : 2 * (L - frames.length) ≤ 2 * L := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
  refine ⟨?_, ?_⟩
  · rw [hleft]; omega
  · rw [hright]; omega

theorem accWork_win (L : Nat) : TapeWin (2 * L + 2) (accWork L) := by
  have hright : (accWork L).right.length = 2 + (restWork L []).right.length := by
    show (false :: (restWork L []).cell :: (restWork L []).right).length = _
    simp only [List.length_cons]
    omega
  have hrr : (restWork L []).right.length = 2 * L := by
    show (budget (2 * (L - 0))).tail.length = _
    rw [budget_tail_length]; omega
  refine ⟨?_, ?_⟩
  · show ([] : List Bool).length ≤ _; simp
  · rw [hright, hrr]; omega

/-- **The residual work tape lies in the `2L + 2` window.** -/
theorem ParseHalt_work_win {L : Nat} {w : BinStr} {p : Nat} {cf : Config 2 g1ParseM}
    (h : ParseHalt L w p cf) : TapeWin (2 * L + 2) cf.work := by
  rcases h with ⟨frames, q, hst, hw, hin, hb, hpos⟩ | ⟨q, hst, hw, hin, hpos⟩
  · rw [hw]; exact restWork_win L frames hb
  · rw [hw]; exact accWork_win L

/-- **The residual input-1 head lies within the witness.** -/
theorem ParseHalt_input_pos {L : Nat} {w : BinStr} {p : Nat} {cf : Config 2 g1ParseM}
    (h : ParseHalt L w p cf) :
    (cf.inputs 1).data = w ∧ (cf.inputs 1).pos ≤ w.length := by
  rcases h with ⟨frames, q, hst, hw, hin, hb, hpos⟩ | ⟨q, hst, hw, hin, hpos⟩
  · rw [hin]; exact ⟨rfl, by omega⟩
  · rw [hin]; exact ⟨rfl, by omega⟩

/-! ## The bounded sweep machine

`sweepWinM k` performs `k + 1` left moves writing `false`, followed by `2k + 2`
right moves writing `false`: a single sweep that clears the window `[-k, k]`
around the head and leaves the head on a blank cell to the right, with the whole
work tape `false`.  It never moves an input head. -/

/-- Move the tape `n` cells left, writing `false` at every cell passed. -/
def shiftL : Tape → Nat → Tape
  | t, 0 => t
  | t, n + 1 => Tape.move (Tape.write (shiftL t n) false) Dir.L

/-- Move the tape `n` cells right, writing `false` at every cell passed. -/
def shiftR : Tape → Nat → Tape
  | t, 0 => t
  | t, n + 1 => Tape.move (Tape.write (shiftR t n) false) Dir.R

theorem shiftL_left (t : Tape) (n : Nat) : (shiftL t n).left = t.left.drop n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (Tape.move (Tape.write (shiftL t n) false) Dir.L).left = t.left.drop (n + 1)
      rw [show (Tape.move (Tape.write (shiftL t n) false) Dir.L).left
          = (shiftL t n).left.tail from rfl, ih, List.tail_drop]

theorem shiftL_right (t : Tape) (n : Nat) :
    (shiftL t n).right = List.replicate n false ++ t.right := by
  induction n with
  | zero => simp [shiftL]
  | succ n ih =>
      show (Tape.move (Tape.write (shiftL t n) false) Dir.L).right
          = List.replicate (n + 1) false ++ t.right
      rw [show (Tape.move (Tape.write (shiftL t n) false) Dir.L).right
          = false :: (shiftL t n).right from rfl, ih, List.replicate_succ]
      rfl

theorem shiftL_cell_succ (t : Tape) (n : Nat) :
    (shiftL t (n + 1)).cell = (t.left.drop n).headD false := by
  show (Tape.move (Tape.write (shiftL t n) false) Dir.L).cell = _
  rw [show (Tape.move (Tape.write (shiftL t n) false) Dir.L).cell
      = (shiftL t n).left.headD false from rfl, shiftL_left]

theorem shiftR_left (t : Tape) (n : Nat) :
    (shiftR t n).left = List.replicate n false ++ t.left := by
  induction n with
  | zero => simp [shiftR]
  | succ n ih =>
      show (Tape.move (Tape.write (shiftR t n) false) Dir.R).left
          = List.replicate (n + 1) false ++ t.left
      rw [show (Tape.move (Tape.write (shiftR t n) false) Dir.R).left
          = false :: (shiftR t n).left from rfl, ih, List.replicate_succ]
      rfl

theorem shiftR_right (t : Tape) (n : Nat) : (shiftR t n).right = t.right.drop n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (Tape.move (Tape.write (shiftR t n) false) Dir.R).right = t.right.drop (n + 1)
      rw [show (Tape.move (Tape.write (shiftR t n) false) Dir.R).right
          = (shiftR t n).right.tail from rfl, ih, List.tail_drop]

theorem shiftR_cell_succ (t : Tape) (n : Nat) :
    (shiftR t (n + 1)).cell = (t.right.drop n).headD false := by
  show (Tape.move (Tape.write (shiftR t n) false) Dir.R).cell = _
  rw [show (Tape.move (Tape.write (shiftR t n) false) Dir.R).cell
      = (shiftR t n).right.headD false from rfl, shiftR_right]

/-- Transition of the sweep: `k+1` left, then right until `3k+3`, then halt. -/
def sweepStep (k : Nat) (q : Fin (3 * k + 4)) (_σ : Fin 2 → Option Bool) (_w : Bool) :
    Fin (3 * k + 4) × Bool × Dir × (Fin 2 → Dir) :=
  if h : q.val < k + 1 then ((⟨q.val + 1, by omega⟩ : Fin (3 * k + 4)), false, Dir.L, fun _ => Dir.N)
  else if h2 : q.val < 3 * k + 3 then ((⟨q.val + 1, by omega⟩ : Fin (3 * k + 4)), false, Dir.R, fun _ => Dir.N)
  else (q, false, Dir.N, fun _ => Dir.N)

/-- The bounded sweep machine. -/
def sweepWinM (k : Nat) : Machine 2 where
  Q      := 3 * k + 4
  start  := ⟨0, by omega⟩
  isHalt q := decide (q.val = 3 * k + 3)
  accept _ := true
  step q σ w := sweepStep k q σ w

theorem sweepWinM_step_left (k : Nat) (q : Fin (3 * k + 4)) (σ : Fin 2 → Option Bool)
    (w : Bool) (hq : q.val < k + 1) :
    (sweepWinM k).step q σ w
      = ((⟨q.val + 1, by omega⟩ : Fin (3 * k + 4)), false, Dir.L, fun _ => Dir.N) := by
  show sweepStep k q σ w = ((⟨q.val + 1, by omega⟩ : Fin (3 * k + 4)), false, Dir.L, fun _ => Dir.N)
  unfold sweepStep; rw [dif_pos hq]

theorem sweepWinM_step_right (k : Nat) (q : Fin (3 * k + 4)) (σ : Fin 2 → Option Bool)
    (w : Bool) (hq : k + 1 ≤ q.val) (hq2 : q.val < 3 * k + 3) :
    (sweepWinM k).step q σ w
      = ((⟨q.val + 1, by omega⟩ : Fin (3 * k + 4)), false, Dir.R, fun _ => Dir.N) := by
  show sweepStep k q σ w = ((⟨q.val + 1, by omega⟩ : Fin (3 * k + 4)), false, Dir.R, fun _ => Dir.N)
  unfold sweepStep
  rw [dif_neg (by omega : ¬ q.val < k + 1), dif_pos hq2]

theorem sweepWinM_step_halt (k : Nat) (q : Fin (3 * k + 4)) (σ : Fin 2 → Option Bool)
    (w : Bool) (hq : 3 * k + 3 ≤ q.val) :
    (sweepWinM k).step q σ w = (q, false, Dir.N, fun _ => Dir.N) := by
  show sweepStep k q σ w = (q, false, Dir.N, fun _ => Dir.N)
  unfold sweepStep
  rw [dif_neg (by omega : ¬ q.val < k + 1), dif_neg (by omega : ¬ q.val < 3 * k + 3)]

theorem sweepWinM_absorbing (k : Nat) : Absorbing (sweepWinM k) := by
  intro q σ w hq
  simp only [sweepWinM, decide_eq_true_eq] at hq
  have hq' : 3 * k + 3 ≤ q.val := by rw [hq]; omega
  rw [show (sweepWinM k).step q σ w = (q, false, Dir.N, fun _ => Dir.N) from
    sweepWinM_step_halt k q σ w hq']

/-- The sweep's control after `t ≤ 3k+3` steps is `t`. -/
theorem sweepWinM_state_val (k : Nat) (c : Config 2 (sweepWinM k)) (hc : c.state.val = 0) :
    ∀ t : Nat, t ≤ 3 * k + 3 → ((run (sweepWinM k) t c).state).val = t := by
  intro t
  induction t with
  | zero => intro _; exact hc
  | succ n ih =>
      intro ht
      have hn : ((run (sweepWinM k) n c).state).val = n := ih (by omega)
      by_cases hk : n < k + 1
      · have hstep := sweepWinM_step_left k ((run (sweepWinM k) n c).state)
          (fun i => InTape.read ((run (sweepWinM k) n c).inputs i)) ((run (sweepWinM k) n c).work.cell)
          (by rw [hn]; exact hk)
        show (stepCfg (sweepWinM k) (run (sweepWinM k) n c)).state.val = n + 1
        simp only [stepCfg]
        rw [hstep]
        show (run (sweepWinM k) n c).state.val + 1 = n + 1
        rw [hn]
      · have hstep := sweepWinM_step_right k ((run (sweepWinM k) n c).state)
          (fun i => InTape.read ((run (sweepWinM k) n c).inputs i)) ((run (sweepWinM k) n c).work.cell)
          (by rw [hn]; omega) (by rw [hn]; omega)
        show (stepCfg (sweepWinM k) (run (sweepWinM k) n c)).state.val = n + 1
        simp only [stepCfg]
        rw [hstep]
        show (run (sweepWinM k) n c).state.val + 1 = n + 1
        rw [hn]

/-- The sweep's work tape after `t ≤ k+1` left steps. -/
theorem sweepWinM_left_work (k : Nat) (c : Config 2 (sweepWinM k)) (hc : c.state.val = 0) :
    ∀ t : Nat, t ≤ k + 1 → (run (sweepWinM k) t c).work = shiftL c.work t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ n ih =>
      intro ht
      have hn : (run (sweepWinM k) n c).work = shiftL c.work n := ih (by omega)
      have hval : ((run (sweepWinM k) n c).state).val = n := sweepWinM_state_val k c hc n (by omega)
      have hstep := sweepWinM_step_left k ((run (sweepWinM k) n c).state)
        (fun i => InTape.read ((run (sweepWinM k) n c).inputs i)) ((run (sweepWinM k) n c).work.cell)
        (by rw [hval]; omega)
      show (stepCfg (sweepWinM k) (run (sweepWinM k) n c)).work = shiftL c.work (n + 1)
      simp only [stepCfg]
      rw [hstep, hn]
      rfl

/-- The sweep's work tape after `k+1+t ≤ 3k+3` steps. -/
theorem sweepWinM_right_work (k : Nat) (c : Config 2 (sweepWinM k)) (hc : c.state.val = 0) :
    ∀ t : Nat, (k + 1) + t ≤ 3 * k + 3 →
      (run (sweepWinM k) ((k + 1) + t) c).work = shiftR (shiftL c.work (k + 1)) t := by
  intro t
  induction t with
  | zero =>
      intro _
      rw [Nat.add_zero]
      exact sweepWinM_left_work k c hc (k + 1) (Nat.le_refl _)
  | succ n ih =>
      intro ht
      have hn : (run (sweepWinM k) ((k + 1) + n) c).work = shiftR (shiftL c.work (k + 1)) n :=
        ih (by omega)
      have hval : ((run (sweepWinM k) ((k + 1) + n) c).state).val = (k + 1) + n :=
        sweepWinM_state_val k c hc ((k + 1) + n) (by omega)
      have hstep := sweepWinM_step_right k ((run (sweepWinM k) ((k + 1) + n) c).state)
        (fun i => InTape.read ((run (sweepWinM k) ((k + 1) + n) c).inputs i))
        ((run (sweepWinM k) ((k + 1) + n) c).work.cell)
        (by rw [hval]; omega) (by rw [hval]; omega)
      show (run (sweepWinM k) ((k + 1) + (n + 1)) c).work
          = shiftR (shiftL c.work (k + 1)) (n + 1)
      rw [show (k + 1) + (n + 1) = ((k + 1) + n) + 1 from by omega,
          show run (sweepWinM k) (((k + 1) + n) + 1) c
            = stepCfg (sweepWinM k) (run (sweepWinM k) ((k + 1) + n) c) from rfl]
      simp only [stepCfg]
      rw [hstep, hn]
      rfl

/-- **The sweep clears the window.**  If every stored cell of `t` is within `k`
of the head, then after exactly `3k+3` steps the work tape is all `false`. -/
theorem sweepWinM_allFalse (k : Nat) (c : Config 2 (sweepWinM k)) (hc : c.state.val = 0)
    (hwin : TapeWin k c.work) :
    Tape.AllFalse (run (sweepWinM k) (3 * k + 3) c).work := by
  have hrun := sweepWinM_right_work k c hc (2 * k + 2) (by omega)
  rw [show 3 * k + 3 = (k + 1) + (2 * k + 2) from by omega, hrun]
  obtain ⟨hl, hr⟩ := hwin
  have hldrop : c.work.left.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
  have hs_right_len : (shiftL c.work (k + 1)).right.length ≤ 2 * k + 1 := by
    rw [shiftL_right]
    simp only [List.length_append, List.length_replicate]
    omega
  have hleft2 : (shiftR (shiftL c.work (k + 1)) (2 * k + 2)).left
      = List.replicate (2 * k + 2) false := by
    rw [shiftR_left, shiftL_left, hldrop, List.append_nil]
  have hright2 : (shiftR (shiftL c.work (k + 1)) (2 * k + 2)).right = [] := by
    rw [shiftR_right]
    exact List.drop_eq_nil_of_le (by omega)
  have hcell2 : (shiftR (shiftL c.work (k + 1)) (2 * k + 2)).cell = false := by
    have h := shiftR_cell_succ (shiftL c.work (k + 1)) (2 * k + 1)
    rw [show 2 * k + 2 = (2 * k + 1) + 1 from by omega, h]
    rw [show (shiftL c.work (k + 1)).right.drop (2 * k + 1) = []
        from List.drop_eq_nil_of_le (by omega)]
    rfl
  refine ⟨hcell2, ?_, ?_⟩
  · rw [hleft2]; intro b hb
    rcases List.mem_replicate.mp hb with ⟨_, hb'⟩; rw [hb']
  · rw [hright2]; intro b hb; simp at hb

/-- The sweep never moves an input head. -/
theorem sweepWinM_inputs (k : Nat) (c : Config 2 (sweepWinM k)) :
    ∀ t i, (run (sweepWinM k) t c).inputs i = c.inputs i := by
  intro t
  induction t with
  | zero => intro i; rfl
  | succ n ih =>
      intro i
      by_cases hk : ((run (sweepWinM k) n c).state).val < k + 1
      · have hstep := sweepWinM_step_left k ((run (sweepWinM k) n c).state)
          (fun j => InTape.read ((run (sweepWinM k) n c).inputs j)) ((run (sweepWinM k) n c).work.cell) hk
        show (stepCfg (sweepWinM k) (run (sweepWinM k) n c)).inputs i = c.inputs i
        simp only [stepCfg]
        rw [hstep]
        show InTape.move ((run (sweepWinM k) n c).inputs i) Dir.N = c.inputs i
        rw [InTape.move_Nt]; exact ih i
      · by_cases hk2 : ((run (sweepWinM k) n c).state).val < 3 * k + 3
        · have hstep := sweepWinM_step_right k ((run (sweepWinM k) n c).state)
            (fun j => InTape.read ((run (sweepWinM k) n c).inputs j)) ((run (sweepWinM k) n c).work.cell)
            (by omega) hk2
          show (stepCfg (sweepWinM k) (run (sweepWinM k) n c)).inputs i = c.inputs i
          simp only [stepCfg]
          rw [hstep]
          show InTape.move ((run (sweepWinM k) n c).inputs i) Dir.N = c.inputs i
          rw [InTape.move_Nt]; exact ih i
        · have hstep := sweepWinM_step_halt k ((run (sweepWinM k) n c).state)
            (fun j => InTape.read ((run (sweepWinM k) n c).inputs j)) ((run (sweepWinM k) n c).work.cell)
            (by omega)
          show (stepCfg (sweepWinM k) (run (sweepWinM k) n c)).inputs i = c.inputs i
          simp only [stepCfg]
          rw [hstep]
          show InTape.move ((run (sweepWinM k) n c).inputs i) Dir.N = c.inputs i
          rw [InTape.move_Nt]; exact ih i

theorem sweepWinM_halt (k : Nat) (c : Config 2 (sweepWinM k)) (hc : c.state.val = 0) :
    (sweepWinM k).isHalt (run (sweepWinM k) (3 * k + 3) c).state = true := by
  have := sweepWinM_state_val k c hc (3 * k + 3) (Nat.le_refl _)
  show decide (((run (sweepWinM k) (3 * k + 3) c).state).val = 3 * k + 3) = true
  rw [this]; exact decide_eq_true_iff.mpr rfl

theorem sweepWinM_first (k : Nat) (c : Config 2 (sweepWinM k)) (hc : c.state.val = 0) :
    ∀ s : Nat, s < 3 * k + 3 →
      (sweepWinM k).isHalt (run (sweepWinM k) s c).state = false := by
  intro s hs
  have := sweepWinM_state_val k c hc s (by omega)
  show decide (((run (sweepWinM k) s c).state).val = 3 * k + 3) = false
  rw [this]
  exact decide_eq_false_iff_not.mpr (by omega)


/-! ## The residual from `parseStart` -/

/-- **Exact residual of the parse from its start configuration.**  Started with
tape `1` at `p` on `w` and the full budget `restWork L []`, the machine halts at
`ParseHalt L w p` with verdict `step L (.parse (w.drop p) [])`, and input `0`
(x) unchanged. -/
theorem g1ParseM_residual (x w : BinStr) (L p : Nat) (hp : p ≤ w.length) :
    ∃ (t : Nat) (cf : Config 2 g1ParseM),
      run g1ParseM t (parseStart x w L p) = cf ∧ g1ParseM.isHalt cf.state = true ∧
      g1ParseM.accept cf.state = step L (.parse (w.drop p) []) ∧
      cf.inputs 0 = ⟨x, 0⟩ ∧ ParseHalt L w p cf := by
  have hin : (parseStart x w L p).inputs 1 = ⟨w, p⟩ := by
    show (if (1 : Fin 2) = 0 then (⟨x, 0⟩ : InTape) else ⟨w, p⟩) = ⟨w, p⟩
    rw [if_neg (by decide : ¬ ((1 : Fin 2) = 0))]
  have hc : G1Enc L w p (.parse (w.drop p) []) (parseStart x w L p) :=
    ⟨rfl, hin, rfl, rfl, by simp⟩
  obtain ⟨t, cf, hrun, hh, ha, hi0, hres⟩ :=
    g1ParseM_simulates_cfg (fuel L (.parse (w.drop p) [])) L w p _ _
      (Nat.le_refl _) hc hp
  refine ⟨t, cf, hrun, hh, ha, ?_, hres⟩
  rw [hi0]
  show (if (0 : Fin 2) = 0 then (⟨x, 0⟩ : InTape) else ⟨w, p⟩) = ⟨x, 0⟩
  rw [if_pos rfl]

/-! ## The sweep as a clean run, and the exact remaining gap

`sweepWinM k` is a genuine `CleanRun` (of the constant-`true` function) from the
blank start, but its clearing contract only covers the window `[-k, k]` with `k`
*built into the machine*.  The parse residual's window is `2L + 2`, which is
input-dependent, so a single fixed `sweepWinM k` cannot clear it for all `L`.
That, and the input-1 rewind, are the residual obligations (see below). -/

/-- The sweep is a clean run of the constant-`true` function: from `startCfg`
its window is already blank, and it stays clean while halting for the first
time. -/
theorem sweepWinM_cleanRun (k : Nat) (len : (Fin 2 → BinStr) → Nat) :
    CleanRun (sweepWinM k) len (fun _ => true) := by
  refine ⟨0, 3 * k + 3, sweepWinM_absorbing k, ?_⟩
  intro args
  refine ⟨3 * k + 3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.pow_zero, Nat.mul_one]
    omega
  · exact sweepWinM_halt k _ rfl
  · show (sweepWinM k).accept _ = true; rfl
  · exact sweepWinM_first k _ rfl
  · have hwin : TapeWin k (startCfg (sweepWinM k) args).work := by
      show TapeWin k Tape.blank
      refine ⟨?_, ?_⟩ <;> simp [Tape.blank]
    refine ⟨sweepWinM_allFalse k _ rfl hwin, ?_⟩
    intro i
    rw [sweepWinM_inputs]
    show ((fun j : Fin 2 => (⟨args j, 0⟩ : InTape)) i).pos = 0
    rfl

/-! ### What is proved here, and the exact remaining gap

**Proved (all without `sorry`/`axiom`/`native_decide`):**

* `g1ParseM_simulates_cfg` (Task 1): the parse phase reaches, at *some* halting
  time, a configuration whose control is `sRej` (with work tape `restWork L
  frames`, `frames` the open-gate stack at rejection, `|frames| ≤ L`) or `sAcc`
  (with work tape `accWork L`, the empty stack with the full `2L` budget, head
  two cells left of the budget start); input `1` still reads `w`, its position
  is `p + q` with `p + q ≤ |w|`, and input `0` is untouched.
* `ParseHalt_work_win`, `ParseHalt_input_pos`: the residual work tape lies in the
  window `[-2L-2, 2L+2]` around the halt head, and the input-1 head position is
  at most `w.length`.
* `g1ParseM_residual`: the same, stated from `parseStart x w L p`.
* `sweepWinM`, `shiftL`/`shiftR` and their run lemmas (Task 2, work tape): a
  fixed `Machine 2` that performs `k+1` left writes then `2k+2` right writes,
  with `sweepWinM_allFalse` (it clears any tape whose stored cells lie in
  `[-k, k]`), `sweepWinM_inputs` (inputs untouched), `sweepWinM_halt`,
  `sweepWinM_absorbing`, `sweepWinM_first` (first halt at `3k+3`), and
  `sweepWinM_cleanRun`.
* `ParseHalt_shift`: the entry-position shift needed to thread `ParseHalt`
  through the parse recursion.

**The exact remaining gap toward `G1CleanTarget`:**

1. **First halt of the parse and of `g1M`.**  `g1ParseM_simulates_cfg` returns
   *a* halting time, not the *first*.  A first-halt strengthening needs, per
   terminal macro, the safety of the intermediate states (`sLeaf`, `sP2`,
   `sChkF`, `sC1`, `sC2f`, ...), and per non-terminal macro the composition with
   the recursive first-halt — the direct analogue of `g1HoM_first`.  With it,
   `g1M`'s own first halt on the terminated-header path follows from the
   decomposition in `g1M_hdr_accept` (header states non-halting by definition,
   `g1HoM_first` for the handoff, then the parse).  This is not proved here.
2. **An input-independent eraser.**  `sweepWinM k` clears the `[-k, k]` window
   for a fixed `k`; the residual window `2L+2` depends on the input.  A
   self-terminating sweep must find the extent from the tape.  The residual has
   a `false` budget sentinel on the right and an alternating marker layout on
   the left (`framesFlat`), so two local detectors work: (i) on the left, "two
   consecutive falses" identifies the blank region because the stack strictly
   alternates `true`/`f`; (ii) on the right, "first false after a true" stops at
   the budget sentinel (with the `sAcc` layout handled by its fixed two-cell
   prefix).  `shiftL_right`/`shiftR_work` are exactly the shape lemmas such a
   proof needs.  Not built here.
3. **Rewinding input 1.**  An input head cannot detect position `0`, so the
   unary count must be emitted during the run ("above a false marker") or the
   final position measured from position `0`.  `rewindTo0M 1`
   (`PVNP/GateRewind.lean`) consumes such a count `replicate k true` in
   `work.left` and, when the head is at `p ≤ k`, lands it at `0`
   (`rewindTo0M_pos_zero`).  Emitting a count at least the final position during
   the parse is not implemented here.
4. Consequently `G1CleanTarget` is **not** claimed.  Nothing is faked: no
   `CleanRun` of a `G1`-deciding machine is asserted, and every theorem above is
   fully proved. -/

/-! ### Axiom footprints -/

#print axioms g1ParseM_simulates_cfg
#print axioms g1ParseM_residual
#print axioms ParseHalt_shift
#print axioms ParseHalt_work_win
#print axioms ParseHalt_input_pos
#print axioms sweepWinM_allFalse
#print axioms sweepWinM_inputs
#print axioms sweepWinM_halt
#print axioms sweepWinM_absorbing
#print axioms sweepWinM_first
#print axioms sweepWinM_cleanRun


/-! ### Budget-block helpers for the edge eraser

The input-independent eraser (obligation (1) of the follow-up) reads the budget
sentinel and the marker layout.  These are the head-of-a-dropped-budget facts it
needs; they are proved here so the eraser's scan loops can use them directly. -/

/-- `accWork L` as an explicit triple with the budget block. -/
theorem accWork_eq (L : Nat) : accWork L = ⟨[], false, false :: budget (2 * L)⟩ := by
  unfold accWork restWork g1mkWork
  simp only [List.length_nil, Nat.sub_zero]
  rw [budget_headD_cons]

/-- Inside the budget block, the cell `k` places to the right is `true`. -/
theorem budget_drop_headD_lt (n k : Nat) (hk : k < n) :
    ((budget n).drop k).headD false = true := by
  unfold budget
  rw [List.drop_append, List.drop_replicate]
  simp only [List.length_replicate]
  have hkn : k - n = 0 := by omega
  rw [hkn, List.drop_zero]
  obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
  rw [hm, List.replicate_succ]
  rfl

/-- The budget's sentinel: `n` places to the right of the block head is `false`. -/
theorem budget_drop_headD_eq (n : Nat) : ((budget n).drop n).headD false = false := by
  unfold budget
  rw [List.drop_append, List.drop_replicate]
  simp only [List.length_replicate]
  have hnn : n - n = 0 := by omega
  rw [hnn, List.replicate_zero, List.nil_append]
  rfl

/-! ### Axiom footprints for the eraser helpers -/

#print axioms accWork_eq
#print axioms budget_drop_headD_lt
#print axioms budget_drop_headD_eq


end PVNP
